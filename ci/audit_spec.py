#!/usr/bin/env python3
#
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Dual-polar specification adequacy audit (`0`-TCB).

Standalone stdlib-only (`python3 -I` compatible) checker implementing:

1. Full `#4527` dual-polar `--suite` and single-case Receipt v3 workflow:
   - Baseline verification and strict SHA-256 spec/proof/flag locking.
   - Precondition non-vacuity (`AuditSpecNvClaim.claim` over `Init` +
     `Trusted.*` + `Captured.program` + locked spec).
   - Pole A clean `proof_failed` Receipt v3 envelope validation.
   - Pole B kernel-replayed `¬ Expected.claim` refutation forbidding leaked
     compiled proof `.olean` artifacts.
2. Standalone `Anneal.Diag.ConcreteRefuteV2026` dual-polar modes:
   - `--positive-witness`: `Coins`-style positive concrete witness checking
     (`ConcreteAdmitWitness`, `PreInhabited`, `StatefulPreInhabited`,
     `CratePreInhabited`, `NonVacuousPre`, `NonVacuousStatefulPre`).
   - `--negative-refute`: `BMC-Agent`-style negative concrete refutation and
     counterexample realism checking (`ConcreteRefuteWitness` with
     `MutantBacked` + `GenuineFault` + non-vacuous postcondition check,
     `DualPolarWitness.StronglyPostAdequate`, `AmbientFrameRefuteWitness`,
     `AmbientFrameNonVacuousExactOn`, and `¬ Claim.holds` /
     `¬ StatefulClaim.holds` / `¬ TotalClaim.holds` / `¬ CrateClaim.holds` /
     `¬ BodySatisfiesEntry` / `¬ EnvelopeTheorem` / `¬ Expected.claim`).
   - `--check-dropped-contracts`: fail-closed `kani#5238` dropped/trivial
     contract-clause and `veil#226` ambient-state-blindness auditing against
     lowered manifests and comment/string-stripped Lean obligation sources.

Untrusted user Lean modules are linted as defense in depth, elaborated only
inside a `bwrap` jail (`--unshare-all`, `--clearenv`, `--cap-drop ALL`,
read-only toolchain/lib/source binds, fresh writable output dir), and checked
by an out-of-process `lean --run` inspector (`loadExts := false`,
`trustLevel := 0`) that authenticates sysroot modules, enforces namespace and
direct-import isolation, rejects `Lean.*`/`Lake.*` closure leaks, and replays
the entire dependency closure through `Lean.Kernel.Environment.replay`.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import hashlib
import json
import math
import os
from pathlib import Path
import re
import secrets
import shutil
import stat
import subprocess
import sys
import tempfile
from typing import Any, Callable, Protocol, Sequence
import unicodedata


SCHEMA_VERSION = 1
RECEIPT_SCHEMA_VERSION = 3
ALLOWED_FOUNDATION_AXIOMS = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)
PURE_CONCRETE_REFUTE_AXIOMS = frozenset({"propext"})
CONSTRUCTIVE_AXIOMS = frozenset({"propext", "Quot.sound"})

VALID_SANDBOXES: tuple[str, ...] = ("linux_bwrap", "linux_landlock_seccomp")
ACTIONS_ENV_TOKENS: tuple[str, ...] = (
    "ACTIONS_CACHE_URL",
    "ACTIONS_RESULTS_URL",
    "ACTIONS_RUNTIME_TOKEN",
    "ACTIONS_RUNTIME_URL",
)
ACTIONS_OIDC_TOKENS: tuple[str, ...] = (
    "ACTIONS_ID_TOKEN_REQUEST_URL",
    "ACTIONS_ID_TOKEN_REQUEST_TOKEN",
)
DEFAULT_TOOL_ENV_SPECS: dict[str, tuple[tuple[str, ...], str | None]] = {
    "cli": (("ANNEAL_CLI", "ANNEAL_TEST_CARGO_ANNEAL"), None),
    "capture": (("ANNEAL_CAPTURE",), "bin/anneal-rustc-capture"),
    "sysroot": (("ANNEAL_SYSROOT", "ANNEAL_TEST_RUST_SYSROOT"), "rust"),
    "lean": (("ANNEAL_LEAN",), "lean/bin/lean"),
}

# Untainted passing status per `scope.kind`.
CLEAN_VERIFIED_STATUS = {
    "crate": "crate_verified",
    "selected_unit": "selected_unit_verified",
}
PASSING_STATUSES = frozenset(
    {
        "crate_verified",
        "selected_unit_verified",
        "tainted_crate_verified",
        "tainted_selected_unit_verified",
    }
)
CRASH_MASQUERADE_MARKERS = (
    "runtime.maxrecdepth",
    "maxrecdepth",
    "deterministic timeout",
    "(deterministic) timeout",
    "maxheartbeats",
    "maximum number of heartbeats",
    "heartbeat_limit_exceeded",
    "recursion_depth_exceeded",
    "(kernel)",
    "stack overflow",
    "thread 'main' panicked",
    "panicked at",
)
LEAN_COMPILE_INFRA_MARKERS = (
    "runtime.maxrecdepth",
    "maxrecdepth",
    "deterministic timeout",
    "(deterministic) timeout",
    "maxheartbeats",
    "maximum number of heartbeats",
    "heartbeat_limit_exceeded",
    "recursion_depth_exceeded",
    "stack overflow",
    "thread 'main' panicked",
    "panicked at",
    "bwrap:",
    "out of memory",
    "excessive memory",
)
# Non-semantic Lean exit-`1` diagnostics (missing imports, unresolved names or
# tactics, parse errors, visibility errors, and `-DwarningAsError=true` linter
# rejections). Marked `is_infrastructure=True` so broken witnesses never count
# as `pre_vacuous` or `vacuous_spec_false_kill` on negative suite cases.
LEAN_COMPILE_NONSEMANTIC_MARKERS = (
    "unknown module prefix",
    "bad import",
    "object file '",
    "cannot find .olean",
    "cannot import",
    "lean.unknownidentifier",
    "unknown identifier",
    "unknown constant",
    "unknown namespace",
    "lean.invalidfield",
    "invalid field",
    "unknown tactic",
    "ambiguous, possible interpretations",
    "unexpected token",
    "expected token",
    "expected term",
    "expected command",
    "unexpected end of input",
    "unknown command",
    "this linter can be disabled with",
    "set_option linter.",
    "[linter.",
    "declaration uses `sorry`",
    "uses 'sorry'",
    "private declaration",
    "has not been exposed",
    "unused universe parameter",
)
LEAN_IDENT_RE = re.compile(
    r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
)
CASE_NAME_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.-]*")
INSPECTOR_LINE_PREFIX = "AUDIT_SPEC_AXIOMS:"
WITNESS_INSPECTOR_LINE_PREFIX = "AUDIT_SPEC_WITNESS:"
INSPECTOR_SEMANTIC_TAG = "AUDIT_SEMANTIC_REJECT:"
# Lean's tokenizer only treats these characters as whitespace.
LEAN_WHITESPACE = " \t\r\n"
# User modules may only import the exported target modules and the bundled
# `Trusted` / `Anneal` libraries.
USER_IMPORT_PREFIXES = ("Trusted", "Anneal")
USER_IMPORT_EXACT = frozenset({"Expected", "Captured"})
# Matched against the code after the header, so `import` and `prelude` here
# only catch misplaced header keywords. Prefix operators such as `!` and `.`
# are deliberately excluded from the lookbehind so `!by_elab`, `!sorry`, and
# `_root_.sorry` are caught.
BANNED_USER_KEYWORDS_RE = re.compile(
    r"(?<![A-Za-z0-9_'])"
    r"(macro|macro_rules|syntax|declare_syntax_cat|elab|elab_rules|"
    r"initialize|builtin_initialize|meta|run_cmd|run_elab|run_meta|run_tac|"
    r"by_elab|notation|infix|infixl|infixr|prefix|postfix|axiom|opaque|"
    r"unsafe|partial|attribute|set_option|import|prelude|native_decide|"
    r"decide!|bv_decide|rfl'|grind|sleep|include_str|dbg_trace|sorry|admit|"
    r"extern|implemented_by|export)"
    r"(?![A-Za-z0-9_'!?])"
)
# Banned even when namespace-qualified (for example `Lean.reduceBool`).
BANNED_USER_IDENTS_RE = re.compile(
    r"(?<![A-Za-z0-9_'])"
    r"(ofReduceBool|ofReduceNat|reduceBool|reduceNat|trustCompiler|"
    r"skipKernelTC|addDecl|sorryAx|unsafeIO|unsafeBaseIO|unsafeEIO|unsafeCast|"
    r"dbgTrace|dbgTraceVal|dbgTraceIfShared|dbgStackTrace|dbgStackTraceIf|"
    r"dbgSleep|lean_dbg_trace|lean_dbg_trace_if_shared|lean_dbg_stack_trace|"
    r"lean_dbg_sleep|loadDynlib|loadPlugin|lean_load_dynlib|lean_load_plugin|"
    r"lean_dynlib_load|lean_dynlib_get|lean_dynlib_symbol_run_as_init|"
    r"includeStr)"
    r"(?![A-Za-z0-9_'])"
)
# Banned tactic configuration flags (`decide +native`, `decide +kernel`,
# `decide (config := { native := true })`).
BANNED_USER_TACTIC_FLAGS_RE = re.compile(
    r"\+\s*(native|kernel)(?![A-Za-z0-9_'])"
    r"|(?<![A-Za-z0-9_'])(config|native|kernel)\s*:=(?!=)"
)
BANNED_USER_HASH_COMMAND_RE = re.compile(r"#[A-Za-z_]")
BANNED_USER_ATTRIBUTE_RE = re.compile(
    r"(?<![A-Za-z0-9_'.])"
    r"(extern|implemented_by|init|builtin_init|builtin_[A-Za-z0-9_]*|export|"
    r"csimp|macro|command_elab|term_elab|tactic|env_linter)"
    r"(?![A-Za-z0-9_'])"
)

CONCRETE_REFUTE_MODULE = "Anneal.Diag.ConcreteRefuteV2026"
LEGACY_CONCRETE_REFUTE_MODULE = "Anneal.Diag.ConcreteRefute"
TOOLCHAIN_MODULE_ROOTS = frozenset({"Init", "Std", "Lean"})
# Compiled outputs copied from a sandbox output directory into the stage.
LEAN_OUTPUT_SUFFIXES = (
    ".olean",
    ".olean.server",
    ".olean.private",
    ".ir",
    ".ir.sig",
    ".ilean",
)
COMPILED_PROOF_SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean")
# Verdicts that show the specification is inadequate. Only these satisfy a
# suite case with `expect_adequate: false`; setup and infrastructure failures
# (`baseline_failed`, `spec_unlocked`, `crash_masquerade`, `*_error`, ...)
# never do.
SEMANTIC_INADEQUATE = frozenset(
    {"vacuous_spec_false_kill", "pre_vacuous", "mutant_verified"}
)
ARTIFACT_MARKER = ".audit-spec-case"
SUITE_ROOT_KEYS = frozenset({"cases", "schema_version", "description"})
SUITE_CASE_KEYS = frozenset(
    {
        "name",
        "baseline_request",
        "mutant_request",
        "pole_b",
        "pole_b_decl",
        "nonvacuity",
        "nonvacuity_decl",
        "expect_adequate",
        "description",
    }
)

# `compilation` keys locating the (possibly mutated) program. Every other key
# changes semantics and must match the baseline.
COMPILATION_PROGRAM_KEYS = frozenset({"source_root", "crate_root", "source_files"})
COMPILATION_DEFAULTS: dict[str, Any] = {
    "crate_type": "lib",
    "panic": "unwind",
    "overflow_checks": False,
    "edition": "2024",
    "target": "x86_64-unknown-linux-gnu",
    "cfg": [],
    "env": {},
    "stdlib_crate": None,
}
DEFAULT_SPECIFICATION = "Spec.specs"
DEFAULT_THEOREM = "Proof.verify"
AUTHORED_ROLES = ("specification", "proof")
PROOF_SOURCE_KEYS = frozenset({"module", "path", "role"})

POSITIVE_KINDS = (
    "auto",
    "admit",
    "pre_inhabited",
    "stateful_pre",
    "crate_pre",
)
NEGATIVE_KINDS = (
    "auto",
    "refute",
    "dual_polar_strong",
    "ambient_frame",
    "not_claim",
    "not_stateful",
    "not_total",
    "not_crate",
    "not_envelope",
)
# Per-matched-kind allowed axiom budgets for standalone witness modes.
WITNESS_KIND_ALLOWED_AXIOMS: dict[str, frozenset[str]] = {
    "admit": PURE_CONCRETE_REFUTE_AXIOMS,
    "pre_inhabited": PURE_CONCRETE_REFUTE_AXIOMS,
    "stateful_pre": PURE_CONCRETE_REFUTE_AXIOMS,
    "crate_pre": PURE_CONCRETE_REFUTE_AXIOMS,
    "refute": PURE_CONCRETE_REFUTE_AXIOMS,
    "dual_polar_strong": PURE_CONCRETE_REFUTE_AXIOMS,
    "ambient_frame": PURE_CONCRETE_REFUTE_AXIOMS,
    "not_crate": PURE_CONCRETE_REFUTE_AXIOMS,
    "not_envelope": PURE_CONCRETE_REFUTE_AXIOMS,
    "not_claim": CONSTRUCTIVE_AXIOMS,
    "not_stateful": CONSTRUCTIVE_AXIOMS,
    "not_total": ALLOWED_FOUNDATION_AXIOMS,
    "not_expected": ALLOWED_FOUNDATION_AXIOMS,
}

CONTRACT_CLAUSE_KINDS = frozenset(
    {"loop_invariant", "postcondition", "precondition", "ambient_frame"}
)
CONTRACT_METADATA_ROOT_KEYS = frozenset(
    {"schema_version", "items", "obligation_root"}
)
CONTRACT_ITEM_REQUIRED_KEYS = frozenset(
    {"item", "obligation_file", "declared_clauses", "lowered_clauses"}
)
CONTRACT_ITEM_OPTIONAL_KEYS = frozenset(
    {
        "claim_decl",
        "is_stateful",
        "mutates_memory",
        "postcondition_expr",
        "ambient_frame_decl",
    }
)
CONTRACT_CLAUSE_ALLOWED_KEYS = frozenset({"id", "kind", "lean_symbol", "expr"})
OBLIGATION_FORBIDDEN_TOKENS_RE = re.compile(
    r"(?<![A-Za-z0-9_'])"
    r"(sorry|admit|sorryAx|axiom|opaque|unsafe|partial|native_decide|"
    r"skipKernelTC|ofReduceBool|ofReduceNat|trustCompiler)"
    r"(?![A-Za-z0-9_'])"
)
AMBIENT_FRAME_ANCHOR_RE = re.compile(
    r"\b(AmbientFrameNonVacuousExactOn|AmbientFrameExactOn|"
    r"AmbientFrameRefuteWitness)\b"
)
MEMORY_PROJECTION_RE = re.compile(
    r"\b(callerLocals|globals|borrows|nextTag|nextProtector|exposedAllocIds|"
    r"Memory|AmbientFrameNonVacuousExactOn|AmbientFrameExactOn|"
    r"AmbientFrameRefuteWitness)\b"
)

BWRAP_CANDIDATES = (Path("/usr/bin/bwrap"), Path("/bin/bwrap"))
_BWRAP_BASE_MOUNTS = (
    "--tmpfs", "/",
    "--dev", "/dev",
    "--proc", "/proc",
    "--tmpfs", "/tmp",
    # Not all of `/usr`: home directories may live under `/usr/local`.
    "--ro-bind", "/usr/lib", "/usr/lib",
    "--ro-bind-try", "/usr/lib64", "/usr/lib64",
    "--ro-bind", "/usr/bin", "/usr/bin",
    "--ro-bind-try", "/bin", "/bin",
    "--ro-bind-try", "/lib", "/lib",
    "--ro-bind-try", "/lib64", "/lib64",
    "--ro-bind-try", "/etc/ld.so.cache", "/etc/ld.so.cache",
    "--ro-bind-try", "/nix/store", "/nix/store",
)

# Runs in its own sandboxed `lean --run` process. It imports only compiled
# `.olean` files (toolchain first on the search path, `loadExts := false`,
# `level := .private`), so no user source is elaborated and no `[init]`
# callbacks run while the checked theorem's type, origin, and axiom closure are
# computed. Every non-sysroot constant in the closure is checked against Lean's
# reserved/kernel-accelerated namespaces, non-sysroot axioms/quotients/opaques
# are rejected, `Lean.*`/`Lake.*` closure dependencies are forbidden (with
# `Lean.Order.*` permitted only strictly behind `Trusted.ITree.Diverges` for
# `TotalClaim` / `Expected.claim`), direct user imports of `Lean.*`/`Lake.*`
# are rejected from `.olean` `ModuleData.imports`, and the whole closure is
# replayed through the kernel in a fresh environment (`unsafe` and `partial`
# constants are rejected and never omitted).
AXIOM_INSPECTOR_SRC = """\
import Lean
open Lean

def auditReservedKernelRoots : List Name :=
  [`Nat, `String, `Char, `Bool, `Int, `Int8, `Int16, `Int32, `Int64, `ISize,
   `UInt8, `UInt16, `UInt32, `UInt64, `USize, `BitVec, `Float, `Float32,
   `ByteArray, `Subarray, `Array, `List, `Option, `Sum, `Prod, `Fin, `Subtype,
   `Eq, `HEq, `Quot, `Classical, `Lean, `Init, `Std, `Lake, `LeanExport,
   `LeanIR, `System, `IO, `Task, `Thunk, `Unit, `PUnit, `Empty, `PEmpty, `True,
   `False, `And, `Or, `Not, `Iff, `Exists, `Sigma, `PSigma, `Decidable,
   `Nonempty, `Ordering, `Rat, `Except, `EStateM, `StateM]

def auditKernelAcceleratedNames : List Name :=
  [`Nat.zero, `Nat.succ, `Nat.add, `Nat.sub, `Nat.mul, `Nat.pow, `Nat.gcd,
   `Nat.mod, `Nat.div, `Nat.beq, `Nat.ble, `Nat.land, `Nat.lor, `Nat.xor,
   `Nat.shiftLeft, `Nat.shiftRight, `String.ofList]

def auditHasCompoundName : Name → Bool
  | .str .anonymous _ | .num .anonymous _ | .anonymous => false
  | _ => true

def auditCollectAllMatchers (env : Environment) : NameSet := Id.run do
  let mut matchers : NameSet := {}
  for modIdx in Array.range env.header.moduleData.size do
    for entry in
        Lean.Meta.Match.Extension.extension.getModuleEntries env modIdx do
      matchers := matchers.insert entry.name
  return matchers

partial def auditIsUpstreamHelperRoot (env : Environment)
    (allMatchers : NameSet) (isOrigin : Name → Bool) (n userN : Name) : Bool :=
  if auditHasCompoundName userN && isOrigin userN then
    true
  else
    match n, userN with
    | .str rawParent _, .str userParent "splitter" =>
      (allMatchers.contains rawParent || allMatchers.contains userParent) &&
        auditIsUpstreamHelperRoot env allMatchers isOrigin rawParent userParent
    | .str rawParent _, .str userParent _ =>
      let isKnownSparse :=
        (Lean.Meta.getSparseCasesOnInfoCore env n).isSome ||
          (Lean.Meta.getSparseCasesOnInfoCore env userN).isSome
      let isKnownMatcher :=
        allMatchers.contains n || allMatchers.contains userN
      (isKnownSparse || isKnownMatcher) &&
        auditIsUpstreamHelperRoot env allMatchers isOrigin rawParent userParent
    | _, _ => false

def auditIsCompilerHelper (env : Environment) (allMatchers : NameSet)
    (isOrigin : Name → Bool) (ci : ConstantInfo) : Bool :=
  let n := ci.name
  let userN := privateToUserName n
  let hasParent := auditIsUpstreamHelperRoot env allMatchers isOrigin
  match ci, n, userN with
  | .thmInfo _, .str rawParent _, .str userParent suffix =>
    ((Lean.isReservedName env n || Lean.isReservedName env userN) &&
      hasParent rawParent userParent) ||
    ((allMatchers.contains rawParent || allMatchers.contains userParent) &&
      (suffix == "splitter" || Lean.Meta.isEqnReservedNameSuffix suffix ||
        Lean.Meta.Match.isCongrEqnReservedNameSuffix suffix) &&
      hasParent rawParent userParent)
  | .defnInfo _, .str rawParent _, .str userParent suffix =>
    isPrivateName n &&
      if suffix == "splitter" then
        (allMatchers.contains rawParent || allMatchers.contains userParent) &&
          hasParent rawParent userParent
      else if (Lean.Meta.getSparseCasesOnInfoCore env n).isSome ||
          (Lean.Meta.getSparseCasesOnInfoCore env userN).isSome then
        hasParent rawParent userParent
      else
        false
  | _, _, _ => false

def auditDeps (ci : ConstantInfo) : NameSet := Id.run do
  let mut s := ci.getUsedConstantsAsSet
  for c in ci.all do s := s.insert c
  match ci with
  | .inductInfo v =>
    for c in v.ctors do s := s.insert c
    for c in v.all do s := s.insert c
  | .ctorInfo v => s := s.insert v.induct
  | .recInfo v =>
    for c in v.all do s := s.insert c
    for r in v.rules do
      s := s.insert r.ctor
      for c in r.rhs.getUsedConstants do s := s.insert c
  -- The kernel needs `Eq` before it accepts `Quot` declarations.
  | .quotInfo _ => s := s.insert ``Eq
  | _ => pure ()
  return s

def auditFail (msg : String) : IO α := throw (IO.userError msg)

def auditSemanticFail (msg : String) : IO α :=
  throw (IO.userError s!"AUDIT_SEMANTIC_REJECT:{msg}")

def auditModuleOf (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx.toNat]?

def auditCheckOrigin (env : Environment) (spec : String) : IO Name := do
  match spec.splitOn "@" with
  | [c, m] =>
    let cn := c.toName
    match auditModuleOf env cn with
    | some mod =>
      unless mod == m.toName do
        auditFail s!"{c} comes from module {mod}, expected {m}"
      pure cn
    | none => auditFail s!"{c} is not an imported constant"
  | _ => auditFail s!"malformed origin spec {spec}"

def auditStripMData : Expr → Expr
  | .mdata _ e => auditStripMData e
  | e => e

def auditNotInner (e : Expr) : Option Expr :=
  let e' := auditStripMData e
  match e' with
  | .forallE _ d b _ =>
    if !b.hasLooseBVar 0 && auditStripMData b == mkConst ``False then
      some (auditStripMData d)
    else none
  | _ =>
    if e'.isAppOfArity ``Not 1 then some (auditStripMData e'.appArg!) else none

def auditIsNegOf (neg pos : Expr) : Bool :=
  match auditNotInner neg with
  | some inner => inner == auditStripMData pos
  | none => false

-- `x = e` / `e = x` where `x` is the innermost bound variable and `e` does
-- not mention it (so `∃ x, x = e` is trivially true).
def auditIsEqWithBVar0 (b : Expr) : Bool :=
  let b' := auditStripMData b
  if b'.isAppOfArity ``Eq 3 then
    let l := auditStripMData (b'.getArg! 1)
    let r := auditStripMData (b'.getArg! 2)
    (l == .bvar 0 && !r.hasLooseBVar 0) || (r == .bvar 0 && !l.hasLooseBVar 0)
  else false

-- Syntactic detection of trivially-true propositions after head-beta,
-- `let`-instantiation, and unfolding of non-sysroot definitions: `True`,
-- `x = x`, `HEq x x`, `P ↔ P`, `¬ False`, `¬¬True`, `False → P`, `P → P`,
-- `P ∨ ¬ P`, `∃ x, x = e`, `ite c True True`, `id True`, and closures of
-- these under `∧`, `∨`, `∀`, `fun`.
def auditExprTriviallyTrue (env : Environment) (sysrootMods : NameSet) :
    Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, raw =>
    let e := (auditStripMData raw).headBeta
    let recur := auditExprTriviallyTrue env sysrootMods fuel
    match e with
    | .lam _ _ b _ => recur b
    | .forallE _ d b _ =>
      let d' := auditStripMData d
      d' == mkConst ``False ||
      (!b.hasLooseBVar 0 && d' == auditStripMData (b.lowerLooseBVars 1 1)) ||
      recur b
    | .letE _ _ v b _ => recur (b.instantiate1 v)
    | .const n [] =>
      if n == ``True then true
      else
        match auditModuleOf env n, env.find? n with
        | some mod, some (.defnInfo dv) =>
          if sysrootMods.contains mod then false
          else recur dv.value
        | _, _ => false
    | .app _ _ =>
      let fn := auditStripMData e.getAppFn
      let args := e.getAppArgs
      match fn with
      | .const n _ =>
        if n == ``And && args.size == 2 then
          recur args[0]! && recur args[1]!
        else if n == ``Or && args.size == 2 then
          recur args[0]! || recur args[1]! ||
          auditIsNegOf args[0]! args[1]! || auditIsNegOf args[1]! args[0]!
        else if n == ``Not && args.size == 1 then
          auditStripMData args[0]! == mkConst ``False ||
          (match auditNotInner args[0]! with
           | some inner => recur inner
           | none => false)
        else if n == ``Eq && args.size == 3 then
          auditStripMData args[1]! == auditStripMData args[2]!
        else if n == ``HEq && args.size == 4 then
          auditStripMData args[1]! == auditStripMData args[3]!
        else if n == ``Iff && args.size == 2 then
          auditStripMData args[0]! == auditStripMData args[1]! ||
          (recur args[0]! && recur args[1]!)
        else if (n == ``ite || n == ``dite) && args.size == 5 then
          recur args[3]! && recur args[4]!
        else if n == ``id && args.size == 2 then
          recur args[1]!
        else if n == ``Exists && args.size == 2 then
          match auditStripMData args[1]! with
          | .lam _ _ b _ => recur b || auditIsEqWithBVar0 b
          | _ => false
        else
          match auditModuleOf env n, env.find? n with
          | some mod, some (.defnInfo dv) =>
            if sysrootMods.contains mod then false
            else
              let beta := dv.value.beta args
              recur beta
          | _, _ => false
      | _ => false
    | _ => false

def auditCheckConstHead (env : Environment) (e : Expr)
    (expectedConst expectedMod : Name) (expectedArity : Nat) : Bool :=
  let e' := auditStripMData e
  match e' with
  | .forallE .. | .letE .. => false
  | _ =>
    match auditStripMData e'.getAppFn with
    | .const n lvls =>
      n == expectedConst && lvls.isEmpty &&
      e'.getAppNumArgs == expectedArity &&
      auditModuleOf env n == some expectedMod
    | _ => false

def auditUnwrapNot (env : Environment) (sysrootMods : NameSet) (e : Expr) :
    Option Expr :=
  let e' := auditStripMData e
  match e' with
  | .forallE _ dom body _ =>
    if !body.hasLooseBVars && auditStripMData body == mkConst ``False then
      some (auditStripMData dom)
    else
      none
  | _ =>
    match auditStripMData e'.getAppFn with
    | .const n [] =>
      if n == ``Not && e'.getAppNumArgs == 1 then
        match auditModuleOf env n with
        | some mod =>
          if sysrootMods.contains mod &&
              (mod == `Init.Prelude || mod == `Init.Core) then
            some (auditStripMData e'.getAppArgs[0]!)
          else none
        | none => none
      else none
    | _ => none

def auditMatchPositive (env : Environment) (sysrootMods : NameSet)
    (ci : ConstantInfo) (wantKind : String) : IO (String × String) := do
  let ty := auditStripMData ci.type
  let crMod := `Anneal.Diag.ConcreteRefuteV2026
  let vrMod := `Trusted.VerificationResult
  let isAdmitDef : Bool :=
    (ci matches .defnInfo _) &&
    auditCheckConstHead env ty
      `Anneal.Diag.ConcreteRefuteV2026.ConcreteAdmitWitness crMod 4
  let isAdmitNonempty : Bool :=
    (ci matches .thmInfo _) &&
    match auditStripMData ty.getAppFn with
    | .const n _ =>
      n == ``Nonempty && ty.getAppNumArgs == 1 &&
      (match auditModuleOf env n with
       | some mod => sysrootMods.contains mod &&
           (mod == `Init.Prelude || mod == `Init.Core)
       | none => false) &&
      auditCheckConstHead env ty.getAppArgs[0]!
        `Anneal.Diag.ConcreteRefuteV2026.ConcreteAdmitWitness crMod 4
    | _ => false
  let isPreInh : Bool :=
    (ci matches .thmInfo _) &&
    (auditCheckConstHead env ty
       `Anneal.Diag.ConcreteRefuteV2026.PreInhabited crMod 1 ||
     auditCheckConstHead env ty
       `Trusted.VerificationResult.NonVacuousPre vrMod 1)
  let isStatefulPre : Bool :=
    (ci matches .thmInfo _) &&
    (auditCheckConstHead env ty
       `Anneal.Diag.ConcreteRefuteV2026.StatefulPreInhabited crMod 1 ||
     auditCheckConstHead env ty
       `Trusted.VerificationResult.NonVacuousStatefulPre vrMod 1)
  let isCratePre : Bool :=
    (ci matches .thmInfo _) &&
    auditCheckConstHead env ty
      `Anneal.Diag.ConcreteRefuteV2026.CratePreInhabited crMod 2
  let matched : Option (String × String) :=
    if (wantKind == "auto" || wantKind == "admit") &&
        (isAdmitDef || isAdmitNonempty) then
      some ("admit", "Anneal.Diag.ConcreteRefuteV2026.ConcreteAdmitWitness")
    else if (wantKind == "auto" || wantKind == "pre_inhabited") && isPreInh then
      some ("pre_inhabited", "PreInhabited")
    else if (wantKind == "auto" || wantKind == "stateful_pre") &&
        isStatefulPre then
      some ("stateful_pre", "StatefulPreInhabited")
    else if (wantKind == "auto" || wantKind == "crate_pre") && isCratePre then
      some ("crate_pre", "CratePreInhabited")
    else
      none
  match matched with
  | some pair => pure pair
  | none =>
    auditFail s!"positive witness declaration has unsupported type/kind for {wantKind}: {ci.type}"

def auditMatchNegative (env : Environment) (sysrootMods : NameSet)
    (ci : ConstantInfo) (wantKind : String) : IO (String × String × Bool) := do
  let ty := auditStripMData ci.type
  let crMod := `Anneal.Diag.ConcreteRefuteV2026
  let vrMod := `Trusted.VerificationResult
  let acMod := `Anneal.Framework.AssuranceConservation
  -- Reject bare `DualPolarWitness` without `StronglyPostAdequate`.
  if auditCheckConstHead env ty
      `Anneal.Diag.ConcreteRefuteV2026.DualPolarWitness crMod 5 then
    auditFail "bare DualPolarWitness is rejected; prove DualPolarWitness.StronglyPostAdequate"
  let isRefute : Bool :=
    (ci matches .defnInfo _) &&
    auditCheckConstHead env ty
      `Anneal.Diag.ConcreteRefuteV2026.ConcreteRefuteWitness crMod 4
  if (wantKind == "auto" || wantKind == "refute") && isRefute then
    let postExpr := ty.getAppArgs[3]!
    if auditExprTriviallyTrue env sysrootMods 16 postExpr then
      auditSemanticFail "ConcreteRefuteWitness has vacuous trivially-True postcondition"
    return ("refute", "Anneal.Diag.ConcreteRefuteV2026.ConcreteRefuteWitness", false)
  let isDualStrong : Bool :=
    (ci matches .thmInfo _) &&
    auditCheckConstHead env ty
      `Anneal.Diag.ConcreteRefuteV2026.DualPolarWitness.StronglyPostAdequate crMod 6
  if (wantKind == "auto" || wantKind == "dual_polar_strong") && isDualStrong then
    return ("dual_polar_strong",
      "Anneal.Diag.ConcreteRefuteV2026.DualPolarWitness.StronglyPostAdequate", false)
  let isAmbExact : Bool :=
    (ci matches .thmInfo _) &&
    auditCheckConstHead env ty
      `Anneal.Diag.ConcreteRefuteV2026.AmbientFrameNonVacuousExactOn crMod 4
  let isAmbWitness : Bool :=
    (ci matches .defnInfo _) &&
    auditCheckConstHead env ty
      `Anneal.Diag.ConcreteRefuteV2026.AmbientFrameRefuteWitness crMod 2
  if (wantKind == "auto" || wantKind == "ambient_frame") &&
      (isAmbExact || isAmbWitness) then
    let headName :=
      if isAmbExact then
        "Anneal.Diag.ConcreteRefuteV2026.AmbientFrameNonVacuousExactOn"
      else
        "Anneal.Diag.ConcreteRefuteV2026.AmbientFrameRefuteWitness"
    return ("ambient_frame", headName, false)
  if ci matches .thmInfo _ then
    match auditUnwrapNot env sysrootMods ty with
    | some inner =>
      let isClaim :=
        auditCheckConstHead env inner `Trusted.VerificationResult.Claim.holds vrMod 1 ||
        auditCheckConstHead env inner `Trusted.VerificationResult.VerificationResult vrMod 1 ||
        auditCheckConstHead env inner `Trusted.VerificationResult.ModularClaim.holds vrMod 1 ||
        auditCheckConstHead env inner `Trusted.VerificationResult.ModularVerificationResult vrMod 1
      let isExpected :=
        auditCheckConstHead env inner `Expected.claim `Expected 0
      let isStateful :=
        auditCheckConstHead env inner `Trusted.VerificationResult.StatefulClaim.holds vrMod 1 ||
        auditCheckConstHead env inner `Trusted.VerificationResult.StatefulVerificationResult vrMod 1
      let isTotal :=
        auditCheckConstHead env inner `Trusted.VerificationResult.TotalClaim.holds vrMod 1 ||
        auditCheckConstHead env inner `Trusted.VerificationResult.TotalVerificationResult vrMod 1
      let isCrate :=
        auditCheckConstHead env inner `Trusted.VerificationResult.CrateClaim.holds vrMod 1 ||
        auditCheckConstHead env inner `Trusted.VerificationResult.CrateVerificationResult vrMod 1
      let isEnvelope :=
        auditCheckConstHead env inner `Anneal.Framework.AssuranceConservation.BodySatisfiesEntry acMod 12 ||
        auditCheckConstHead env inner `Anneal.Framework.AssuranceConservation.EnvelopeTheorem acMod 7
      if (wantKind == "auto" || wantKind == "not_claim") && isClaim then
        return ("not_claim", "Not Claim", false)
      if (wantKind == "auto" || wantKind == "not_claim") && isExpected then
        return ("not_expected", "Not Expected.claim", true)
      if (wantKind == "auto" || wantKind == "not_stateful") && isStateful then
        return ("not_stateful", "Not StatefulClaim", false)
      if (wantKind == "auto" || wantKind == "not_total") && isTotal then
        return ("not_total", "Not TotalClaim", true)
      if (wantKind == "auto" || wantKind == "not_crate") && isCrate then
        return ("not_crate", "Not CrateClaim", false)
      if (wantKind == "auto" || wantKind == "not_envelope") && isEnvelope then
        return ("not_envelope", "Not EnvelopeTheorem", false)
      auditFail s!"negated declaration has unsupported target for {wantKind}: {inner}"
    | none => pure ()
  auditFail s!"negative refutation declaration has unsupported type/kind for {wantKind}: {ci.type}"

def parseAuditFlags :
    List String → Array String → Option Name → Bool → Bool →
    (Array String × Option Name × Bool × Bool × List String)
  | "--extra-lib" :: p :: tl, libs, uMod, allowLean, allowOrder =>
    parseAuditFlags tl (libs.push p) uMod allowLean allowOrder
  | "--user-module" :: m :: tl, libs, _, allowLean, allowOrder =>
    parseAuditFlags tl libs (some m.toName) allowLean allowOrder
  | "--allow-transitive-lean" :: tl, libs, uMod, _, allowOrder =>
    parseAuditFlags tl libs uMod true allowOrder
  | "--allow-diverges-order" :: tl, libs, uMod, allowLean, _ =>
    parseAuditFlags tl libs uMod allowLean true
  | rest, libs, uMod, allowLean, allowOrder =>
    (libs, uMod, allowLean, allowOrder, rest)

def main (rawArgs : List String) : IO Unit := do
  let (extraLibs, userModOpt, allowTransLean, flagAllowOrder, args) :=
    parseAuditFlags rawArgs #[] none false false
  let libDir :: modStr :: declStr :: nonce :: mode :: rest := args
    | auditFail "usage: [flags] <libDir> <module> <decl> <nonce> <mode> <args>..."
  let sysroot ← findSysroot
  let sysrootLib := sysroot / "lib" / "lean"
  let mut searchPaths : List System.FilePath := [sysrootLib]
  for el in extraLibs do
    searchPaths := searchPaths ++ [System.FilePath.mk el]
  searchPaths := searchPaths ++ [System.FilePath.mk libDir]
  searchPathRef.set searchPaths
  let env ← importModules #[{ module := modStr.toName }] {}
    (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private)
  unless env.header.modules.size == env.header.moduleData.size do
    auditFail "module/data array alignment failure"
  let mut sysrootMods : NameSet := {}
  let mut leanSysrootMods : NameSet := {}
  let mut trustedMods : NameSet := {}
  let mut sawUserMod : Bool := userModOpt.isNone
  for i in [:env.header.modules.size] do
    let m := env.header.modules[i]!.module
    let d := env.header.moduleData[i]!
    unless d.constNames == d.constants.map ConstantInfo.name do
      auditFail s!"invalid constant inventory in {m}"
    if userModOpt == some m then
      sawUserMod := true
      for imp in d.imports do
        let r := imp.module.getRoot
        if r == `Lean || r == `Lake then
          auditFail s!"user module {m} directly imports disallowed {imp.module}"
    if m == modStr.toName then
      for imp in d.imports do
        let r := imp.module.getRoot
        if r == `Lean || r == `Lake then
          auditFail s!"checked module {m} directly imports disallowed {imp.module}"
    let mRoot := m.getRoot
    let inSysroot ← (Lean.modToFilePath sysrootLib m "olean").pathExists
    if inSysroot then
      if mRoot == `Init || mRoot == `Std then
        sysrootMods := sysrootMods.insert m
      else if mRoot == `Lean && allowTransLean then
        leanSysrootMods := leanSysrootMods.insert m
      else
        auditFail s!"disallowed sysroot module {m}"
    else
      if mRoot == `Init || mRoot == `Std || mRoot == `Lean || mRoot == `Lake then
        auditFail s!"non-sysroot module {m} uses reserved sysroot prefix"
      if mRoot != `Anneal then
        for imp in d.imports do
          let r := imp.module.getRoot
          if r == `Lean || r == `Lake then
            auditFail s!"non-Anneal module {m} directly imports disallowed {imp.module}"
      if m == `Trusted || mRoot == `Trusted then
        trustedMods := trustedMods.insert m
  unless sawUserMod do
    auditFail s!"expected user module {userModOpt.getD .anonymous} was not imported"
  for (k, c) in env.checked.get.constants do
    if k.isAnonymous || c.name.isAnonymous || k != c.name then
      auditFail s!"mismatched checked environment key {k} for {c.name}"
  let decl := declStr.toName
  let some ci := env.find? decl | auditFail s!"missing {declStr}"
  unless ci.levelParams.isEmpty do
    auditFail s!"{declStr} is universe-polymorphic"
  unless auditModuleOf env decl == some modStr.toName do
    auditFail s!"{declStr} is not declared in {modStr}"
  let mut witnessMeta : Option (String × String) := none
  let mut allowDivergesOrder : Bool := flagAllowOrder
  match mode, rest with
  | "not_claim", [claim] =>
    unless ci matches .thmInfo _ do
      auditFail s!"{declStr} is not a theorem"
    let c ← auditCheckOrigin env claim
    let expected := mkApp (mkConst ``Not) (mkConst c)
    unless ci.type == expected do
      auditFail s!"{declStr} has unexpected type {ci.type}"
    allowDivergesOrder := true
  | "app2", [f, a, b] =>
    unless ci matches .thmInfo _ do
      auditFail s!"{declStr} is not a theorem"
    let fc ← auditCheckOrigin env f
    let ac ← auditCheckOrigin env a
    let bc ← auditCheckOrigin env b
    let expected := mkApp2 (mkConst fc) (mkConst ac) (mkConst bc)
    unless ci.type == expected do
      auditFail s!"{declStr} has unexpected type {ci.type}"
    allowDivergesOrder := true
  | "nv_claim", [claimConst, specOrigin, progOrigin] =>
    unless ci matches .thmInfo _ do
      auditFail s!"{declStr} is not a theorem"
    let cc ← auditCheckOrigin env claimConst
    let sc ← auditCheckOrigin env specOrigin
    let pc ← auditCheckOrigin env progOrigin
    let some claimCi := env.find? cc | auditFail s!"missing {claimConst}"
    unless claimCi matches .defnInfo _ do
      auditFail s!"{claimConst} is not a definition"
    let used := claimCi.getUsedConstantsAsSet
    unless used.contains sc do
      auditFail s!"{claimConst} does not reference {specOrigin}"
    unless used.contains pc do
      auditFail s!"{claimConst} does not reference {progOrigin}"
    let specMod := ((specOrigin.splitOn "@").drop 1).headD "" |>.toName
    for u in used do
      match auditModuleOf env u with
      | some mod =>
        let root := mod.getRoot
        let ok := (sysrootMods.contains mod && root == `Init) ||
          trustedMods.contains mod || mod == `Captured || mod == specMod
        unless ok do
          auditFail s!"{claimConst} references untrusted {u} from {mod}"
      | none => auditFail s!"{claimConst} references non-imported {u}"
    unless ci.type == mkConst cc do
      auditFail s!"{declStr} has unexpected type {ci.type}"
    allowDivergesOrder := true
  | "positive_witness", [wantKind] =>
    let (mkind, mhead) ← auditMatchPositive env sysrootMods ci wantKind
    witnessMeta := some (mkind, mhead)
  | "negative_refute", [wantKind] =>
    let (mkind, mhead, allowOrd) ← auditMatchNegative env sysrootMods ci wantKind
    witnessMeta := some (mkind, mhead)
    allowDivergesOrder := allowOrd
  | "refute_realism", [targetSpec] =>
    unless ci matches .thmInfo _ do
      auditFail s!"{declStr} is not a theorem"
    let targetConst ← auditCheckOrigin env targetSpec
    let crMod := `Anneal.Diag.ConcreteRefuteV2026
    let ty := auditStripMData ci.type
    unless auditCheckConstHead env ty ``And `Init.Prelude 2 ||
           auditCheckConstHead env ty ``And `Init.Core 2 do
      auditFail s!"realism check type is not a conjunction: {ci.type}"
    let lhs := auditStripMData ty.getAppArgs[0]!
    let rhs := auditStripMData ty.getAppArgs[1]!
    unless auditCheckConstHead env lhs
        `Anneal.Diag.ConcreteRefuteV2026.ConcreteRefuteWitness.MutantBacked crMod 5 &&
        auditStripMData lhs.getAppArgs[4]! == mkConst targetConst do
      auditFail s!"realism check LHS does not check MutantBacked of {targetSpec}"
    unless auditCheckConstHead env rhs
        `Anneal.Diag.ConcreteRefuteV2026.ConcreteRefuteWitness.GenuineFault crMod 5 &&
        auditStripMData rhs.getAppArgs[4]! == mkConst targetConst do
      auditFail s!"realism check RHS does not check GenuineFault of {targetSpec}"
    witnessMeta := some ("refute_realism", "ConcreteRefuteWitness.Realism")
  | _, _ => auditFail s!"unknown mode {mode}"
  let allMatchers := auditCollectAllMatchers env
  let isSysConst (k : Name) : Bool :=
    match auditModuleOf env k with
    | some m => sysrootMods.contains m
    | none => false
  let isTrustedConst (k : Name) : Bool :=
    match auditModuleOf env k with
    | some m => trustedMods.contains m
    | none => false
  let mut visited : NameSet := {}
  let mut closure : Std.HashMap Name ConstantInfo := {}
  let mut axioms : Array Name := #[]
  let mut stack : List Name := [decl]
  repeat
    match stack with
    | [] => break
    | n :: tl =>
      stack := tl
      if visited.contains n then continue
      visited := visited.insert n
      if n.isAnonymous then auditFail "anonymous constant in closure"
      let some c := env.find? n | auditFail s!"dangling constant {n}"
      unless c.name == n do
        auditFail s!"constant key {n} differs from ConstantInfo.name {c.name}"
      let some mod := auditModuleOf env n
        | auditFail s!"constant {n} has no defining module"
      let modRoot := mod.getRoot
      if modRoot == `Lean || modRoot == `Lake || leanSysrootMods.contains mod then
        auditFail s!"disallowed Lean/Lake module dependency {n} in {mod}"
      let isSys := sysrootMods.contains mod
      if c.isUnsafe || c.isPartial then
        auditFail s!"unsafe or partial constant {n} in {mod}"
      if c.hasValue true && (c.value? true).isNone then
        auditFail s!"missing stored body for {n} in {mod}"
      if n.getRoot == `Lean then
        let isInjHelper := n == `Lean.injEq_helper && isSys
        let isOrder := allowDivergesOrder &&
          mod == `Init.Internal.Order.Basic && (`Lean.Order).isPrefixOf n
        unless isInjHelper || isOrder do
          auditFail s!"disallowed Lean-prefixed constant {n} in {mod}"
      if c matches .axiomInfo _ then
        unless isSys && (mod == `Init.Prelude || mod == `Init.Core) do
          auditFail s!"non-foundation axiom {n} in {mod}"
        axioms := axioms.push n
      if c matches .quotInfo _ then
        unless isSys && (mod == `Init.Prelude || mod == `Init.Core) &&
            (n == ``Quot || n == ``Quot.mk ||
             n == ``Quot.lift || n == ``Quot.ind) do
          auditFail s!"unauthorized quotient primitive {n} in {mod}"
      if !isSys then
        if c matches .opaqueInfo _ then
          auditFail s!"non-sysroot opaque constant {n} in {mod}"
        let userName := privateToUserName n
        let userRoot := userName.getRoot
        if !trustedMods.contains mod && userRoot == `Trusted &&
            !auditIsCompilerHelper env allMatchers isTrustedConst c then
          auditFail s!"non-Trusted module {mod} cannot declare {n} in Trusted"
        if auditKernelAcceleratedNames.contains userName ||
            (auditReservedKernelRoots.contains userRoot &&
              !auditIsCompilerHelper env allMatchers isSysConst c) then
          auditFail (s!"non-sysroot module {mod} cannot declare {n} " ++
            s!"in reserved kernel namespace {userRoot}")
      closure := closure.insert n c
      for d in auditDeps c do
        unless visited.contains d do stack := d :: stack
  -- When `Lean.Order.*` is allowed for `TotalClaim`, verify it only appears
  -- strictly behind `Trusted.ITree.Diverges`.
  if allowDivergesOrder then
    let mut pVis : NameSet := {}
    let mut pStack : List Name := [decl]
    repeat
      match pStack with
      | [] => break
      | n :: tl =>
        pStack := tl
        if pVis.contains n || n == `Trusted.ITree.Diverges then continue
        pVis := pVis.insert n
        if (`Lean.Order).isPrefixOf n then
          auditFail s!"Lean.Order constant {n} reached outside Trusted.ITree.Diverges"
        if let some c := env.find? n then
          for d in auditDeps c do
            unless pVis.contains d do pStack := d :: pStack
  let kenv ← (← mkEmptyEnvironment).toKernelEnv.replay closure
  for (n, _) in closure.toList do
    unless (kenv.find? n).isSome do
      auditFail s!"kernel replay did not admit {n}"
  let names := axioms.qsort (·.toString < ·.toString) |>.map (·.toString)
  match witnessMeta with
  | some (mkind, mhead) =>
    let payload := Json.mkObj [
      ("axioms", toJson names),
      ("kind", Json.str mkind),
      ("head", Json.str mhead)
    ]
    IO.println s!"AUDIT_SPEC_WITNESS:{nonce}:{payload.compress}"
  | none =>
    IO.println s!"AUDIT_SPEC_AXIOMS:{nonce}:{(toJson names).compress}"
"""


# ---------------------------------------------------------------------------
# Inlined stdlib-only helpers (standalone, `python3 -I` compatible)
# ---------------------------------------------------------------------------


def strip_actions_env(
    env: dict[str, str] | None = None,
    *,
    include_oidc: bool = False,
) -> dict[str, str]:
    """Return a copy of `env` (or `os.environ`) with Actions creds removed."""
    out = dict(os.environ if env is None else env)
    tokens = ACTIONS_ENV_TOKENS + (ACTIONS_OIDC_TOKENS if include_oidc else ())
    for key in tokens:
        out.pop(key, None)
    return out


def default_anneal_root(script_file: str | Path | None = None) -> Path:
    """Return the Anneal root inferred from `script_file` (or this module)."""
    anchor = Path(script_file) if script_file is not None else Path(__file__)
    return anchor.resolve().parent.parent


def ensure_not_symlink(
    path: Path,
    label: str = "path",
    *,
    exc_type: type[Exception] = ValueError,
) -> None:
    """Reject symlink inputs/outputs fail-closed."""
    if path.is_symlink():
        raise exc_type(f"{label} must not be a symlink: {path}")


def is_nonneg_int(val: Any) -> bool:
    """Return True iff `val` is a non-boolean integer `>= 0`."""
    return type(val) is int and val >= 0


def is_exact_int(val: Any, expected: int) -> bool:
    """Return True iff `val` is a non-boolean integer equal to `expected`."""
    return type(val) is int and val == expected


def reject_duplicate_json_keys(
    pairs: list[tuple[str, Any]],
) -> dict[str, Any]:
    """JSON `object_pairs_hook` that rejects duplicate object keys."""
    seen: dict[str, Any] = {}
    for key, val in pairs:
        if key in seen:
            raise ValueError(f"duplicate JSON key {key!r}")
        seen[key] = val
    return seen


def reject_json_constant(token: str) -> Any:
    """JSON `parse_constant` hook rejecting `NaN`, `Infinity`, `-Infinity`."""
    raise ValueError(f"non-standard JSON constant {token!r} is not allowed")


def reject_nonfinite_json_float(token: str) -> float:
    """JSON `parse_float` hook rejecting overflowing literals such as `1e400`.

    `parse_constant` only sees the literal `NaN` / `Infinity` tokens, while
    `float("1e400")` silently becomes `inf`.
    """
    val = float(token)
    if val != val or val in (float("inf"), float("-inf")):
        raise ValueError(f"non-finite JSON number {token!r} is not allowed")
    return val


def _reject_lone_surrogates(val: Any) -> None:
    """Reject strings (keys or values) that are not encodable as UTF-8."""
    stack = [val]
    while stack:
        cur = stack.pop()
        if isinstance(cur, str):
            try:
                cur.encode("utf-8")
            except UnicodeEncodeError as exc:
                raise ValueError(
                    f"JSON string contains a lone surrogate: {exc}"
                ) from exc
        elif isinstance(cur, dict):
            stack.extend(cur.keys())
            stack.extend(cur.values())
        elif isinstance(cur, list):
            stack.extend(cur)


def loads_strict_json(text: str) -> Any:
    """Parse JSON strictly.

    Rejects duplicate keys (at any depth), `NaN` / `Infinity` / `-Infinity`,
    overflowing non-finite numbers (`1e400`), and lone UTF-16 surrogates.
    """
    data = json.loads(
        text,
        object_pairs_hook=reject_duplicate_json_keys,
        parse_constant=reject_json_constant,
        parse_float=reject_nonfinite_json_float,
    )
    _reject_lone_surrogates(data)
    return data


def strict_json_equal(a: Any, b: Any) -> bool:
    """Type-exact deep JSON equality (`True != 1`, `1 != 1.0`, at any depth)."""
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(
            strict_json_equal(a[k], b[k]) for k in a
        )
    if isinstance(a, list):
        return len(a) == len(b) and all(
            strict_json_equal(x, y) for x, y in zip(a, b)
        )
    return a == b


def _read_regular_bytes_nofollow(
    path: Path,
    label: str = "file",
    *,
    exc_type: type[Exception] = RuntimeError,
) -> bytes:
    """Read a regular non-symlink file using `O_NOFOLLOW` to block TOCTOU."""
    if path.is_symlink():
        raise exc_type(f"{label} must be a regular non-symlink file: {path}")
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    try:
        fd = os.open(str(path), flags)
    except OSError as exc:
        raise exc_type(
            f"{label} must be a regular non-symlink file ({path}): {exc}"
        ) from exc
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise exc_type(f"{label} must be a regular file: {path}")
        with os.fdopen(fd, "rb") as f:
            fd = -1
            return f.read()
    finally:
        if fd >= 0:
            os.close(fd)


def _read_regular_utf8(
    path: Path,
    label: str = "file",
    *,
    exc_type: type[Exception] = RuntimeError,
) -> str:
    """Read a regular non-symlink file as strict UTF-8."""
    raw = _read_regular_bytes_nofollow(path, label, exc_type=exc_type)
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise exc_type(f"invalid UTF-8 in {label} ({path}): {exc}") from exc


def load_strict_json_object(
    path: Path,
    label: str = "JSON file",
) -> dict[str, Any]:
    """Read regular non-symlink `path` as a strict JSON object."""
    text = _read_regular_utf8(path, label, exc_type=RuntimeError)
    try:
        data = loads_strict_json(text)
    except ValueError as exc:
        raise RuntimeError(f"invalid JSON in {label} ({path}): {exc}") from exc
    if not isinstance(data, dict):
        raise RuntimeError(f"{label} must be a JSON object: {path}")
    return data


def sha256_bytes(data: bytes) -> str:
    """Return the lowercase SHA-256 hex digest of `data`."""
    return hashlib.sha256(data).hexdigest()


def sha256_raw_file(
    path: Path,
    *,
    chunk_size: int = 1024 * 1024,
    reject_symlink: bool = False,
    missing_label: str = "file",
    exc_type: type[Exception] = RuntimeError,
) -> bytes:
    """Return the 32-byte SHA-256 digest of `path`, optionally no-follow."""
    if reject_symlink:
        if path.is_symlink():
            raise exc_type(f"expected regular file in {missing_label}: {path}")
        flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
        try:
            fd = os.open(str(path), flags)
        except OSError as exc:
            raise exc_type(
                f"expected regular file in {missing_label}: {path} ({exc})"
            ) from exc
        try:
            st = os.fstat(fd)
            if not stat.S_ISREG(st.st_mode):
                raise exc_type(
                    f"expected regular file in {missing_label}: {path}"
                )
            h = hashlib.sha256()
            with os.fdopen(fd, "rb") as f:
                fd = -1
                while chunk := f.read(chunk_size):
                    h.update(chunk)
            return h.digest()
        finally:
            if fd >= 0:
                os.close(fd)
    h = hashlib.sha256()
    with path.open("rb") as f:
        while chunk := f.read(chunk_size):
            h.update(chunk)
    return h.digest()


def sha256_file(
    path: Path,
    *,
    chunk_size: int = 1024 * 1024,
    reject_symlink: bool = False,
    missing_label: str = "file",
    exc_type: type[Exception] = RuntimeError,
) -> str:
    """Return the lowercase SHA-256 hex digest of `path`."""
    return sha256_raw_file(
        path,
        chunk_size=chunk_size,
        reject_symlink=reject_symlink,
        missing_label=missing_label,
        exc_type=exc_type,
    ).hex()


def atomic_write_bytes(
    path: Path,
    data: bytes,
    *,
    mode: int | None = None,
    exc_type: type[Exception] = ValueError,
) -> None:
    """Atomically write `data` to `path` via fsynced temp file + `os.replace`."""
    ensure_not_symlink(path, "output file", exc_type=exc_type)
    if path.exists() and path.is_dir():
        raise exc_type(f"output file must not be a directory: {path}")
    ensure_not_symlink(path.parent, "output parent directory", exc_type=exc_type)
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(
        prefix=f".{path.name}.",
        suffix=".tmp",
        dir=str(path.parent),
    )
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(data)
            f.flush()
            if mode is not None:
                os.fchmod(f.fileno(), mode)
            os.fsync(f.fileno())
        ensure_not_symlink(path, "output file", exc_type=exc_type)
        os.replace(tmp_path, path)
    except BaseException:
        tmp_path.unlink(missing_ok=True)
        raise


def atomic_write_text(
    path: Path,
    text: str,
    *,
    mode: int | None = None,
    exc_type: type[Exception] = ValueError,
) -> None:
    """Atomically write UTF-8 `text` to `path` via fsynced temp file."""
    atomic_write_bytes(path, text.encode("utf-8"), mode=mode, exc_type=exc_type)


def env_tool(
    names: Sequence[str],
    bundle_suffix: str | None = None,
) -> Path | None:
    """Resolve a tool path from environment vars or install bundle root."""
    for name in names:
        raw = os.environ.get(name, "")
        if raw:
            return Path(raw)
    bundle = os.environ.get("ANNEAL_TEST_INSTALL_ROOT", "")
    if bundle and bundle_suffix:
        return Path(bundle) / bundle_suffix
    return None


def _elan_toolchain_dir_name(anneal_root: Path) -> str | None:
    """Map `<anneal_root>/lean-toolchain` to its elan directory name."""
    tc_file = anneal_root / "lean-toolchain"
    if tc_file.is_symlink() or not tc_file.is_file():
        return None
    try:
        raw = tc_file.read_text(encoding="utf-8").strip()
    except OSError:
        return None
    if not raw:
        return None
    return raw.replace("/", "--").replace(":", "---")


def discover_local_defaults(anneal_root: Path) -> dict[str, Path | None]:
    """Discover local Anneal binaries, pinned Lean toolchain, and sysroot."""
    raw_target = os.environ.get("CARGO_TARGET_DIR", "")
    target_dir = Path(raw_target) if raw_target.strip() else anneal_root / "target"
    cli = target_dir / "debug/cargo-anneal"
    capture_candidates = [
        target_dir / "debug/anneal-rustc-capture",
        anneal_root / "trusted/rustc-capture/target/debug/anneal-rustc-capture",
    ]
    capture = next((p for p in capture_candidates if p.is_file()), None)
    home = Path.home()
    lean_candidates: list[Path] = []
    tc_dir_name = _elan_toolchain_dir_name(anneal_root)
    if tc_dir_name:
        lean_candidates.append(home / ".elan/toolchains" / tc_dir_name / "bin/lean")
    lean_candidates.append(
        home / ".elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"
    )
    raw_xdg_cache = os.environ.get("XDG_CACHE_HOME", "")
    cache_home = Path(raw_xdg_cache) if raw_xdg_cache.strip() else home / ".cache"
    tc_root = cache_home / "anneal/toolchain"
    if tc_root.is_dir():
        entries: list[tuple[float, Path]] = []
        try:
            tc_entries = list(tc_root.iterdir())
        except OSError:
            tc_entries = []
        for entry in tc_entries:
            try:
                mtime = entry.stat().st_mtime
            except OSError:
                continue
            entries.append((mtime, entry))
        cached_lean = [
            cand
            for _, entry in sorted(entries, key=lambda item: item[0], reverse=True)
            if (cand := entry / "lean/bin/lean").is_file()
        ]
        lean_candidates = cached_lean + lean_candidates
    lean = next(
        (
            p
            for p in lean_candidates
            if p.is_file() and (p.parent.parent / "lib" / "lean").is_dir()
        ),
        None,
    )
    sysroot = None
    try:
        out = subprocess.check_output(
            ["rustup", "run", "nightly-2026-05-31", "rustc", "--print", "sysroot"],
            text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
        if out and Path(out).is_dir():
            sysroot = Path(out)
    except Exception:
        pass
    return {
        "cli": cli if cli.is_file() else None,
        "capture": capture,
        "sysroot": sysroot,
        "lean": lean,
    }


def resolve_cli_tools(
    anneal_root: Path,
    arguments: Any,
    *,
    names: Sequence[str] = ("cli", "capture", "sysroot", "lean"),
    env_specs: dict[str, tuple[tuple[str, ...], str | None]] | None = None,
    defaults_fn: Callable[[Path], dict[str, Path | None]] | None = None,
) -> dict[str, Path | None]:
    """Populate missing CLI tool attributes via env fallbacks then defaults."""
    specs = env_specs if env_specs is not None else DEFAULT_TOOL_ENV_SPECS
    resolved: dict[str, Path | None] = {}
    for name in names:
        val = getattr(arguments, name, None)
        if val is None and name in specs:
            env_names, bundle_suffix = specs[name]
            val = env_tool(env_names, bundle_suffix)
        resolved[name] = val

    if any(resolved[name] is None for name in names):
        local = (defaults_fn or discover_local_defaults)(anneal_root)
        for name in names:
            if resolved[name] is None:
                resolved[name] = local.get(name)

    for name in names:
        setattr(arguments, name, resolved[name])
    return resolved


def build_cargo_anneal_verify_cmd(
    *,
    cli: Path,
    request_path: Path,
    capture: Path | None = None,
    sysroot: Path | None = None,
    lean: Path | None = None,
    artifacts_dir: Path | None = None,
    extra_flags: Sequence[str] = (),
) -> list[str]:
    """Construct the canonical `cargo-anneal verify` command line."""
    cmd = [
        str(cli),
        "verify",
        "--format",
        "json",
        "--request",
        str(request_path),
        *extra_flags,
    ]
    if capture is not None:
        cmd.extend(["--capture", str(capture)])
    if sysroot is not None:
        cmd.extend(["--sysroot", str(sysroot)])
    if lean is not None:
        cmd.extend(["--lean", str(lean)])
    if artifacts_dir is not None:
        cmd.extend(["--artifacts", str(artifacts_dir)])
    return cmd


def run_cargo_anneal_verify(
    *,
    cli: Path,
    request_path: Path,
    cwd: Path,
    capture: Path | None = None,
    sysroot: Path | None = None,
    lean: Path | None = None,
    artifacts_dir: Path | None = None,
    extra_flags: Sequence[str] = (),
    env: dict[str, str] | None = None,
    strip_actions_creds: bool = True,
    timeout: float = 600.0,
    runner: Callable[..., Any] | None = None,
    log_prefix: Path | None = None,
    label: str = "verify",
) -> tuple[Any, dict[str, Any]]:
    """Run `cargo-anneal verify`, persist optional logs, and decode JSON."""
    cmd = build_cargo_anneal_verify_cmd(
        cli=cli,
        request_path=request_path,
        capture=capture,
        sysroot=sysroot,
        lean=lean,
        artifacts_dir=artifacts_dir,
        extra_flags=extra_flags,
    )
    child_env = (
        strip_actions_env(env, include_oidc=True)
        if strip_actions_creds
        else env
    )
    if runner is not None:
        proc = runner(cmd, cwd=cwd, env=child_env, timeout=timeout)
        if log_prefix is not None:
            log_prefix.parent.mkdir(parents=True, exist_ok=True)
            Path(f"{log_prefix}.stdout").write_text(proc.stdout, encoding="utf-8")
            Path(f"{log_prefix}.stderr").write_text(proc.stderr, encoding="utf-8")
    elif log_prefix is not None:
        log_prefix.parent.mkdir(parents=True, exist_ok=True)
        stdout_path = Path(f"{log_prefix}.stdout")
        stderr_path = Path(f"{log_prefix}.stderr")
        with stdout_path.open("wb") as out_f, stderr_path.open("wb") as err_f:
            raw_proc = subprocess.run(
                cmd,
                cwd=cwd,
                env=child_env,
                stdout=out_f,
                stderr=err_f,
                timeout=timeout,
                check=False,
            )
        raw_stdout = stdout_path.read_bytes()
        stderr_text = stderr_path.read_text(encoding="utf-8", errors="replace")
        try:
            stdout_text = raw_stdout.decode("utf-8")
        except UnicodeDecodeError as exc:
            stdout_preview = raw_stdout.decode("utf-8", errors="replace")[:800]
            raise RuntimeError(
                f"{label}: invalid UTF-8 receipt stdout "
                f"(exit {raw_proc.returncode}): {exc}\n"
                f"stdout={stdout_preview}\nstderr={stderr_text[:800]}"
            ) from exc
        proc = subprocess.CompletedProcess(
            cmd,
            raw_proc.returncode,
            stdout=stdout_text,
            stderr=stderr_text,
        )
    else:
        raw_proc = subprocess.run(
            cmd,
            cwd=cwd,
            env=child_env,
            capture_output=True,
            timeout=timeout,
            check=False,
        )
        raw_stdout = raw_proc.stdout
        stderr_text = raw_proc.stderr.decode("utf-8", errors="replace")
        try:
            stdout_text = raw_stdout.decode("utf-8")
        except UnicodeDecodeError as exc:
            stdout_preview = raw_stdout.decode("utf-8", errors="replace")[:800]
            raise RuntimeError(
                f"{label}: invalid UTF-8 receipt stdout "
                f"(exit {raw_proc.returncode}): {exc}\n"
                f"stdout={stdout_preview}\nstderr={stderr_text[:800]}"
            ) from exc
        proc = subprocess.CompletedProcess(
            cmd,
            raw_proc.returncode,
            stdout=stdout_text,
            stderr=stderr_text,
        )
    try:
        receipt = loads_strict_json(proc.stdout)
    except ValueError as exc:
        raise RuntimeError(
            f"{label}: invalid JSON receipt (exit {proc.returncode}): {exc}\n"
            f"stdout={proc.stdout[:800]}\nstderr={proc.stderr[:800]}"
        ) from exc
    if not isinstance(receipt, dict):
        raise RuntimeError(f"{label}: receipt JSON must be an object")
    return proc, receipt


def validate_receipt_v3_envelope(
    receipt: dict[str, Any],
    *,
    returncode: int,
    expected_status: str = "selected_unit_verified",
    expected_returncode: int = 0,
    check_deferred: bool = True,
) -> list[str]:
    """Validate common Receipt v3 envelope invariants and return failures."""
    failures: list[str] = []
    if returncode != expected_returncode:
        failures.append(f"exit={returncode}")
    if not is_exact_int(receipt.get("schema_version"), RECEIPT_SCHEMA_VERSION):
        failures.append(f"schema_version={receipt.get('schema_version')!r}")
    if receipt.get("status") != expected_status:
        failures.append(f"status={receipt.get('status')!r}")
    if expected_status == "proof_failed" and receipt.get("reason") is not None:
        failures.append(
            f"resource-limit proof_failed reason={receipt.get('reason')!r}"
        )
    if receipt.get("taint_reasons") != []:
        failures.append(f"taint_reasons={receipt.get('taint_reasons')!r}")
    if "tainted" in receipt:
        failures.append("unexpected legacy tainted key")
    if "sorry_declarations" in receipt:
        failures.append(
            f"sorry_declarations={receipt.get('sorry_declarations')!r}"
        )
    if receipt.get("elaboration_sandbox") not in VALID_SANDBOXES:
        failures.append(
            f"elaboration_sandbox={receipt.get('elaboration_sandbox')!r}"
        )
    if check_deferred:
        deferred = receipt.get("deferred", [])
        if not isinstance(deferred, list) or not all(
            isinstance(d, str) for d in deferred
        ):
            failures.append(f"deferred={deferred!r}")
        elif "hostile Lean elaborator effects" in deferred:
            failures.append("hostile Lean elaborator effects deferred")
    return failures


# ---------------------------------------------------------------------------
# Sandbox, data classes, and core `#4527` dual-polar checks
# ---------------------------------------------------------------------------


class SandboxUnavailable(RuntimeError):
    """No usable OS sandbox for elaborating untrusted Lean modules."""


class StageError(RuntimeError):
    """The Pole B / witness Lean stage could not be assembled."""


class SandboxRunner(Protocol):
    """Runs a command with only `ro`/`rw` host paths visible."""

    def run(
        self,
        cmd: Sequence[str],
        *,
        ro: Sequence[Path],
        rw: Sequence[Path],
        cwd: Path,
        env: dict[str, str],
        timeout: float,
    ) -> subprocess.CompletedProcess[str]: ...


@dataclass(frozen=True)
class LeanSandbox:
    """`bwrap` jail for Lean processes that may load untrusted user code.

    The child gets no network, IPC, or PID sharing with the host (it and any
    descendants die with the sandbox), no capabilities, an allowlisted
    environment, read-only system libraries, read-only `ro` paths, and
    writable `rw` paths only.
    """

    bwrap: Path
    disable_userns: bool = True

    def argv(
        self,
        cmd: Sequence[str],
        *,
        ro: Sequence[Path],
        rw: Sequence[Path],
        cwd: Path,
        env: dict[str, str],
    ) -> list[str]:
        args = [str(self.bwrap), "--unshare-all"]
        if self.disable_userns:
            args += ["--unshare-user", "--disable-userns"]
        args += [
            "--die-with-parent",
            "--new-session",
            "--clearenv",
            "--cap-drop",
            "ALL",
            *_BWRAP_BASE_MOUNTS,
        ]
        binds = [(Path(p), False) for p in ro] + [(Path(p), True) for p in rw]
        # Parents first, so a nested bind keeps its own access mode.
        for path, writable in sorted(binds, key=lambda b: len(b[0].parts)):
            if not path.is_absolute():
                raise ValueError(f"sandbox bind must be absolute: {path}")
            args += ["--bind" if writable else "--ro-bind", str(path), str(path)]
        args += ["--chdir", str(cwd)]
        for key, val in sorted(env.items()):
            args += ["--setenv", key, val]
        return [*args, "--", *cmd]

    def run(
        self,
        cmd: Sequence[str],
        *,
        ro: Sequence[Path],
        rw: Sequence[Path],
        cwd: Path,
        env: dict[str, str],
        timeout: float,
    ) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            self.argv(cmd, ro=ro, rw=rw, cwd=cwd, env=env),
            cwd="/",
            env={},
            capture_output=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
            check=False,
        )

    @classmethod
    def probe(
        cls, candidates: Sequence[Path] = BWRAP_CANDIDATES
    ) -> "LeanSandbox":
        """Return a working sandbox or raise `SandboxUnavailable`.

        Only canonical system paths are considered (never `PATH`).
        """
        errors: list[str] = []
        for cand in candidates:
            try:
                if cand.is_symlink() or not cand.is_file():
                    continue
            except OSError:
                continue
            for disable_userns in (True, False):
                sandbox = cls(cand, disable_userns)
                try:
                    proc = sandbox.run(
                        ["/usr/bin/true"],
                        ro=(),
                        rw=(),
                        cwd=Path("/"),
                        env={},
                        timeout=60,
                    )
                except (OSError, subprocess.TimeoutExpired) as exc:
                    errors.append(f"{cand}: {exc}")
                    continue
                if proc.returncode == 0:
                    return sandbox
                errors.append(
                    f"{cand} (disable_userns={disable_userns}): "
                    f"{proc.stderr.strip()[:200]}"
                )
        raise SandboxUnavailable(
            "elaborating untrusted Lean witnesses requires a working bubblewrap "
            "at /usr/bin/bwrap or /bin/bwrap: "
            + ("; ".join(errors) or "not found")
        )


@dataclass(frozen=True)
class PoleAClassification:
    """Result of classifying a Pole A `cargo-anneal verify` invocation."""

    clean_reject: bool
    classification: str
    status: str | None
    phase: str | None
    reason: str | None
    detail: str
    returncode: int


@dataclass(frozen=True)
class LeanRefuteCheck:
    """Result of kernel-checking a Pole B or witness Lean module.

    `infrastructure_error` marks failures to stage or run the check, which say
    nothing about the specification.
    """

    passed: bool
    axioms: tuple[str, ...]
    kernel_replayed: bool
    infrastructure_error: bool
    detail: str
    matched_kind: str | None = None
    matched_head: str | None = None


@dataclass(frozen=True)
class DroppedContractFinding:
    """One finding from `--check-dropped-contracts` (`kani#5238`/`veil#226`)."""

    code: str
    item: str
    clause_id: str | None
    detail: str


@dataclass(frozen=True)
class DroppedContractsReport:
    """Structured outcome of `--check-dropped-contracts`."""

    passed: bool
    infrastructure_error: bool
    classification: str
    items_checked: int
    clauses_checked: int
    findings: tuple[DroppedContractFinding, ...]
    detail: str
    # Obligation files read (so `--json-out` can refuse to clobber them).
    inputs: tuple[str, ...] = ()


@dataclass(frozen=True)
class CaseResult:
    """Structured dual-polar adequacy outcome for one target/mutant case."""

    name: str
    baseline_verified: bool | None
    spec_locked: bool
    pre_non_vacuous: bool | None
    pole_a_clean_reject: bool
    pole_b_refuted: bool
    dual_polar_adequate: bool
    classification: str
    detail: str
    pole_a: dict[str, Any]
    pole_b: dict[str, Any]
    nonvacuity: dict[str, Any] | None = None


@dataclass(frozen=True)
class LockedRequest:
    """The parts of a verify request that the spec lock compares."""

    path: Path
    schema_version: Any
    scope: Any
    compilation: dict[str, Any]
    specification: str
    theorem: str
    specification_module: str
    theorem_module: str
    # module -> (role, sha256)
    sources: dict[str, tuple[str, str]]
    # Directories holding the request's inputs.
    input_dirs: tuple[Path, ...] = ()

    @property
    def scope_kind(self) -> Any:
        return self.scope.get("kind") if isinstance(self.scope, dict) else None

    def modules(self, role: str) -> tuple[str, ...]:
        return tuple(m for m, (r, _) in self.sources.items() if r == role)


def _fail_check(
    detail: str,
    *,
    infrastructure: bool = False,
    axioms: tuple[str, ...] = (),
    kernel_replayed: bool = False,
    matched_kind: str | None = None,
    matched_head: str | None = None,
) -> LeanRefuteCheck:
    return LeanRefuteCheck(
        passed=False,
        axioms=axioms,
        kernel_replayed=kernel_replayed,
        infrastructure_error=infrastructure,
        detail=detail,
        matched_kind=matched_kind,
        matched_head=matched_head,
    )


def _source_starts_with_module_keyword(text: str) -> bool:
    """Return whether Lean source begins with `module` (matching `stage.rs`)."""
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
            continue
        if text.startswith("--", i):
            nl = text.find("\n", i)
            i = n if nl == -1 else nl + 1
            continue
        if text.startswith("/-", i):
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            continue
        break
    return text.startswith("module", i) and (i + 6 == n or text[i + 6].isspace())


def is_lean_ident(raw: str) -> bool:
    """Return whether `raw` is a plain dotted Lean identifier."""
    return isinstance(raw, str) and LEAN_IDENT_RE.fullmatch(raw) is not None


def is_valid_case_name(raw: str) -> bool:
    """Return whether `raw` is safe to use as an artifacts subdirectory."""
    return (
        isinstance(raw, str)
        and raw not in (".", "..")
        and CASE_NAME_RE.fullmatch(raw) is not None
    )


def _module_of_decl(decl: str, label: str) -> str:
    if "." not in decl:
        raise RuntimeError(
            f"{label} must be a qualified Lean declaration name: {decl!r}"
        )
    return decl.rsplit(".", 1)[0]


def _optional_module(proof: dict[str, Any], key: str, decl: str) -> str:
    raw = proof.get(key)
    if raw is None:
        return _module_of_decl(decl, f"proof.{key.removesuffix('_module')}")
    if not is_lean_ident(raw):
        raise RuntimeError(f"invalid proof.{key}: {raw!r}")
    return raw


def _walk_without_symlinks(base: Path, rel: Path, label: str) -> Path:
    """Join `rel` onto `base`, rejecting escapes and symlinked components.

    Every component is checked before anything is resolved, so a symlink that
    happens to point back inside `base` is still rejected.
    """
    if rel.is_absolute() or not rel.parts or ".." in rel.parts:
        raise RuntimeError(
            f"{label} must be a relative path below its root: {rel}"
        )
    cur = base
    for part in rel.parts:
        if part == ".":
            continue
        cur = cur / part
        if cur.is_symlink():
            raise RuntimeError(f"{label} has a symlinked path component: {cur}")
    return cur


def load_locked_request(path: Path) -> LockedRequest:
    """Parse a verify request strictly and hash its authored sources."""
    data = load_strict_json_object(path, "request")
    proof = data.get("proof")
    if not isinstance(proof, dict):
        raise RuntimeError(f"missing proof object in {path}")
    compilation = data.get("compilation")
    if not isinstance(compilation, dict):
        raise RuntimeError(f"missing compilation object in {path}")

    spec_decl = proof.get("specification", DEFAULT_SPECIFICATION)
    theorem_decl = proof.get("theorem", DEFAULT_THEOREM)
    for key, decl in (("specification", spec_decl), ("theorem", theorem_decl)):
        if not is_lean_ident(decl):
            raise RuntimeError(f"invalid proof.{key} in {path}: {decl!r}")
    spec_module = _optional_module(proof, "specification_module", spec_decl)
    theorem_module = _optional_module(proof, "theorem_module", theorem_decl)

    source_root = proof.get("source_root")
    if not isinstance(source_root, str) or not source_root:
        raise RuntimeError(f"invalid proof.source_root in {path}")
    req_dir = path.parent.resolve(strict=True)
    proof_root = Path(os.path.normpath(req_dir / source_root))
    if proof_root.is_symlink() or not proof_root.is_dir():
        raise RuntimeError(
            f"proof.source_root must be a regular directory: {proof_root}"
        )
    proof_root_real = proof_root.resolve(strict=True)

    raw_sources = proof.get("sources")
    if not isinstance(raw_sources, list):
        raise RuntimeError(f"invalid proof.sources in {path}")
    sources: dict[str, tuple[str, str]] = {}
    for entry in raw_sources:
        if not isinstance(entry, dict) or set(entry) != PROOF_SOURCE_KEYS:
            raise RuntimeError(
                f"malformed proof source entry in {path}: {entry!r}"
            )
        mod, rel, role = entry["module"], entry["path"], entry["role"]
        if not isinstance(mod, str) or not is_lean_ident(mod):
            raise RuntimeError(f"invalid proof source module name: {mod!r}")
        if role not in AUTHORED_ROLES:
            raise RuntimeError(f"invalid role {role!r} for module {mod}")
        if not isinstance(rel, str) or not rel:
            raise RuntimeError(f"invalid path for module {mod}: {rel!r}")
        if mod in sources:
            raise RuntimeError(f"duplicate proof source module {mod} in {path}")
        src_path = _walk_without_symlinks(
            proof_root, Path(rel), f"source of {mod}"
        )
        if not src_path.resolve(strict=True).is_relative_to(proof_root_real):
            raise RuntimeError(f"source of {mod} escapes proof.source_root")
        sources[mod] = (
            role,
            sha256_file(
                src_path, reject_symlink=True, missing_label=f"source of {mod}"
            ),
        )
    input_dirs = [req_dir, proof_root_real]
    comp_root = compilation.get("source_root")
    if isinstance(comp_root, str) and comp_root:
        input_dirs.append(Path(os.path.normpath(req_dir / comp_root)))
    locked = LockedRequest(
        path=path,
        schema_version=data.get("schema_version"),
        scope=data.get("scope"),
        compilation=_semantic_compilation(compilation),
        specification=spec_decl,
        theorem=theorem_decl,
        specification_module=spec_module,
        theorem_module=theorem_module,
        sources=sources,
        input_dirs=tuple(input_dirs),
    )
    if spec_module not in locked.modules("specification"):
        raise RuntimeError(
            f"specification module {spec_module} declaring {spec_decl} is not "
            f"a `specification` source in {path}"
        )
    if theorem_module not in locked.modules("proof"):
        raise RuntimeError(
            f"theorem module {theorem_module} is not a `proof` source in {path}"
        )
    return locked


def _semantic_compilation(compilation: dict[str, Any]) -> dict[str, Any]:
    out = {
        k: v for k, v in compilation.items() if k not in COMPILATION_PROGRAM_KEYS
    }
    for key, default in COMPILATION_DEFAULTS.items():
        out.setdefault(key, default)
    cfg = out.get("cfg")
    if isinstance(cfg, list) and all(isinstance(c, str) for c in cfg):
        out["cfg"] = sorted(set(cfg))
    return out


def lock_requests(
    baseline_request: Path | None,
    mutant_request: Path,
) -> tuple[tuple[LockedRequest, LockedRequest] | None, str]:
    """Return `(baseline, mutant)` if they only differ in the program."""
    if baseline_request is None:
        return None, "a baseline request is required to lock the spec"
    try:
        base = load_locked_request(baseline_request)
        mut = load_locked_request(mutant_request)
    except RuntimeError as exc:
        return None, f"invalid request: {exc}"
    for label, b_val, m_val in (
        ("schema_version", base.schema_version, mut.schema_version),
        ("scope", base.scope, mut.scope),
        ("semantic compilation flags", base.compilation, mut.compilation),
        ("proof.specification", base.specification, mut.specification),
        ("proof.theorem", base.theorem, mut.theorem),
        (
            "proof.specification_module",
            base.specification_module,
            mut.specification_module,
        ),
        ("proof.theorem_module", base.theorem_module, mut.theorem_module),
    ):
        if not strict_json_equal(b_val, m_val):
            return (
                None,
                f"{label} mismatch between baseline and mutant requests",
            )
    base_roles = {m: r for m, (r, _) in base.sources.items()}
    mut_roles = {m: r for m, (r, _) in mut.sources.items()}
    if base_roles != mut_roles:
        return None, "authored source modules or roles differ from the baseline"
    for mod, (role, sha) in mut.sources.items():
        if base.sources[mod][1] != sha:
            what = (
                "specification" if role == "specification" else "shipped proof"
            )
            return None, f"{what} source SHA-256 mismatch vs baseline ({mod})"
    return (base, mut), f"spec locked against baseline ({mut.specification})"


def verify_spec_lock(
    baseline_request: Path | None,
    mutant_request: Path,
) -> tuple[bool, str]:
    """Ensure baseline and mutant agree on everything but the Rust program."""
    locked, msg = lock_requests(baseline_request, mutant_request)
    return locked is not None, msg


def _pole_a(
    clean: bool,
    classification: str,
    payload: dict[str, Any],
    detail: str,
    returncode: int,
) -> PoleAClassification:
    def opt_str(key: str) -> str | None:
        val = payload.get(key)
        return val if isinstance(val, str) else None

    return PoleAClassification(
        clean_reject=clean,
        classification=classification,
        status=opt_str("status"),
        phase=opt_str("phase"),
        reason=opt_str("reason"),
        detail=detail,
        returncode=returncode,
    )


def classify_pole_a_result(
    returncode: int,
    stdout: str,
    stderr: str,
) -> PoleAClassification:
    """Classify a mutant `cargo-anneal verify` invocation for Pole A.

    Only a clean Receipt v3 `proof_failed` failure (`exit == 1`, `phase ==
    "audit"`, `reason` null, empty `taint_reasons`, OS elaboration sandbox,
    empty stderr, no crash markers) counts as a Pole A kill. Any resource-limit
    `reason` is rejected, whether or not it is a known marker.
    """
    stderr_clean = stderr.strip()
    try:
        payload = loads_strict_json(stdout)
    except ValueError as exc:
        return _pole_a(
            False,
            "malformed_output",
            {},
            f"invalid JSON receipt stdout (exit {returncode}): {exc}",
            returncode,
        )
    if not isinstance(payload, dict):
        return _pole_a(
            False,
            "malformed_output",
            {},
            "receipt JSON root is not an object",
            returncode,
        )
    status = payload.get("status")
    reason = payload.get("reason")
    detail = str(payload.get("detail") or "")

    if not is_exact_int(payload.get("schema_version"), RECEIPT_SCHEMA_VERSION):
        return _pole_a(
            False,
            "malformed_output",
            payload,
            f"expected Receipt v{RECEIPT_SCHEMA_VERSION}, got "
            f"schema_version={payload.get('schema_version')!r}",
            returncode,
        )
    if status in PASSING_STATUSES:
        if returncode == 0:
            return _pole_a(
                False,
                "mutant_verified",
                payload,
                f"mutant unexpectedly passed verification ({status})",
                returncode,
            )
        return _pole_a(
            False,
            "unexpected_failure",
            payload,
            f"passing status {status!r} with exit {returncode}",
            returncode,
        )
    if stderr_clean:
        return _pole_a(
            False,
            "crash_masquerade",
            payload,
            f"non-empty stderr on failure: {stderr_clean[:240]}",
            returncode,
        )
    if status == "proof_failed" and reason is not None:
        return _pole_a(
            False,
            "resource_limit",
            payload,
            f"proof_failed with resource-limit reason {reason!r}: {detail[:240]}",
            returncode,
        )
    combined_lower = "\n".join([detail, str(reason or "")]).lower()
    for marker in CRASH_MASQUERADE_MARKERS:
        if marker in combined_lower:
            return _pole_a(
                False,
                "crash_masquerade",
                payload,
                f"failure matched crash/resource marker `{marker}`: "
                f"{detail[:240]}",
                returncode,
            )
    failures = validate_receipt_v3_envelope(
        payload,
        returncode=returncode,
        expected_status="proof_failed",
        expected_returncode=1,
    )
    if payload.get("phase") != "audit":
        failures.append(f"phase={payload.get('phase')!r}")
    if failures:
        return _pole_a(
            False,
            "unexpected_failure",
            payload,
            f"expected a clean audit proof_failed receipt: "
            f"{', '.join(failures)}; {detail[:240]}",
            returncode,
        )
    return _pole_a(True, "clean_proof_failed", payload, detail[:240], returncode)


def parse_inspector_output(stdout: str, nonce: str) -> tuple[str, ...] | None:
    """Parse the axiom inspector's single nonce-tagged JSON line.

    Returns the sorted axiom names, or `None` if there is not exactly one
    inspector line, the nonce differs, or the payload is malformed.
    """
    lines = [
        line
        for line in stdout.splitlines()
        if line.startswith(INSPECTOR_LINE_PREFIX)
    ]
    prefix = f"{INSPECTOR_LINE_PREFIX}{nonce}:"
    if len(lines) != 1 or not lines[0].startswith(prefix):
        return None
    try:
        data = loads_strict_json(lines[0][len(prefix) :])
    except ValueError:
        return None
    if not isinstance(data, list) or not all(isinstance(x, str) for x in data):
        return None
    return tuple(data)


def parse_witness_inspector_output(
    stdout: str, nonce: str
) -> tuple[tuple[str, ...], str, str] | None:
    """Parse standalone witness inspector's single nonce-tagged JSON line.

    Returns `(axioms, kind, head)` or `None` if missing, duplicated, wrong
    nonce, or malformed.
    """
    lines = [
        line
        for line in stdout.splitlines()
        if line.startswith(WITNESS_INSPECTOR_LINE_PREFIX)
    ]
    prefix = f"{WITNESS_INSPECTOR_LINE_PREFIX}{nonce}:"
    if len(lines) != 1 or not lines[0].startswith(prefix):
        return None
    # Reject spoofed `AUDIT_SPEC_AXIOMS:` lines in the same stdout.
    if any(
        line.startswith(INSPECTOR_LINE_PREFIX) for line in stdout.splitlines()
    ):
        return None
    try:
        data = loads_strict_json(lines[0][len(prefix) :])
    except ValueError:
        return None
    if not isinstance(data, dict) or set(data) != {"axioms", "kind", "head"}:
        return None
    axioms = data["axioms"]
    kind = data["kind"]
    head = data["head"]
    if (
        not isinstance(axioms, list)
        or not all(isinstance(x, str) for x in axioms)
        or not isinstance(kind, str)
        or not kind
        or not isinstance(head, str)
        or not head
    ):
        return None
    return tuple(axioms), kind, head


def _scan_lean_char_literal(text: str, pos: int) -> int | None:
    """Return index past a Lean `'...'` literal at `pos`, or `None`."""
    n = len(text)
    if pos + 2 >= n or text[pos] != "'":
        return None
    if text[pos + 1] == "\\":
        esc = text[pos + 2]
        if esc == "x":
            end = pos + 5
        elif esc == "u":
            end = pos + 7
        elif esc in ("\\", "'", '"', "n", "r", "t", "0"):
            end = pos + 3
        else:
            return None
        if end < n and text[end] == "'":
            return end + 1
        return None
    if text[pos + 1] not in ("'", "\n") and text[pos + 2] == "'":
        return pos + 3
    return None


def _scan_lean_raw_string(text: str, pos: int) -> int | None:
    """Return index past a Lean raw string `r#+"..."#+` at `pos`, or `None`."""
    n = len(text)
    if pos + 2 >= n or text[pos] != "r" or text[pos + 1] != "#":
        return None
    j = pos + 1
    while j < n and text[j] == "#":
        j += 1
    hashes = j - (pos + 1)
    if j >= n or text[j] != '"':
        return None
    closing = '"' + ("#" * hashes)
    end = text.find(closing, j + 1)
    if end == -1:
        return -1
    return end + len(closing)


def _strip_lean_comments(
    text: str, *, allow_strings: bool = False, keep_guillemets: bool = False
) -> tuple[str | None, str]:
    """Strip Lean comments, keeping `«...»` names opaque and spaced.

    Returns `(code, "")`, or `(None, reason)` for unterminated comments or
    names and (unless `allow_strings`) for string literals, which user modules
    never need. With `allow_strings`, standard and raw string literals become
    `""`.
    """
    out: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if text.startswith("--", i):
            nl = text.find("\n", i)
            i = n if nl == -1 else nl
            continue
        if text.startswith("/-", i):
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth > 0:
                return None, "unterminated block comment"
            out.append(" ")
            continue
        if ch == "r" and i + 1 < n and text[i + 1] == "#":
            raw_end = _scan_lean_raw_string(text, i)
            if raw_end is not None:
                if not allow_strings:
                    return None, "string literals are not allowed"
                if raw_end == -1:
                    return None, "unterminated raw string literal"
                out.append('""')
                i = raw_end
                continue
        if ch.isalpha() or ch == "_":
            j = i + 1
            while j < n and (text[j].isalnum() or text[j] in "_'"):
                j += 1
            out.append(text[i:j])
            i = j
            continue
        char_end = _scan_lean_char_literal(text, i)
        if char_end is not None:
            out.append("'a'")
            i = char_end
            continue
        if ch == '"':
            if not allow_strings:
                return None, "string literals are not allowed"
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            if j >= n:
                return None, "unterminated string literal"
            out.append('""')
            i = j + 1
            continue
        if ch == "\u00ab":
            end = text.find("\u00bb", i + 1)
            if end == -1 or "\n" in text[i:end]:
                return None, "unterminated `«...»` name"
            inner = text[i + 1 : end]
            if not allow_strings:
                m_id = BANNED_USER_IDENTS_RE.fullmatch(inner)
                if m_id:
                    return (
                        None,
                        f"`{m_id.group(1)}` is not allowed in user modules",
                    )
                m_attr = BANNED_USER_ATTRIBUTE_RE.fullmatch(inner)
                if m_attr:
                    return (
                        None,
                        "metaprogramming attributes are not allowed in user "
                        "modules",
                    )
                m_kw = BANNED_USER_KEYWORDS_RE.fullmatch(inner)
                if m_kw:
                    return (
                        None,
                        f"`{m_kw.group(1)}` is not allowed in user modules",
                    )
            out.append(f"«{inner}»" if keep_guillemets else " _q_ ")
            i = end + 1
            continue
        out.append(ch)
        i += 1
    return "".join(out), ""


def _next_word(code: str, pos: int) -> tuple[str | None, int]:
    n = len(code)
    while pos < n and code[pos] in LEAN_WHITESPACE:
        pos += 1
    match = LEAN_IDENT_RE.match(code, pos)
    if match is None:
        return None, pos
    return match.group(0), match.end()


@dataclass(frozen=True)
class LeanHeader:
    """A parsed Lean module header (`module`? `prelude`? import*)."""

    is_module: bool
    has_prelude: bool
    # (modifiers, module) per import directive; modifiers from
    # `public` / `meta` / `private` / `all`.
    imports: tuple[tuple[tuple[str, ...], str], ...]
    body_start: int


def parse_lean_header(code: str) -> LeanHeader:
    """Parse the header of comment-stripped Lean source.

    Follows `Lean.Parser.Module.header`: whitespace (including newlines) may
    separate every token, and each `import` names exactly one module. Raises
    `ValueError` on a malformed `import` directive.
    """
    word, pos = _next_word(code, 0)
    is_module = word == "module"
    if is_module:
        start = pos
        word, pos = _next_word(code, pos)
    else:
        start = 0
    has_prelude = word == "prelude"
    if not has_prelude:
        pos = start
    imports: list[tuple[tuple[str, ...], str]] = []
    while True:
        mods: list[str] = []
        word, nxt = _next_word(code, pos)
        while word in ("public", "meta", "private"):
            mods.append(word)
            word, nxt = _next_word(code, nxt)
        if word != "import":
            break
        word, nxt = _next_word(code, nxt)
        if word == "all":
            mods.append("all")
            word, nxt = _next_word(code, nxt)
        if word is None:
            raise ValueError("malformed `import` directive")
        if nxt < len(code) and code[nxt] not in LEAN_WHITESPACE:
            raise ValueError(f"malformed import of `{word}`")
        imports.append((tuple(mods), word))
        pos = nxt
    return LeanHeader(is_module, has_prelude, tuple(imports), pos)


def _attribute_blocks(code: str) -> list[str] | None:
    """Return the contents of every `@[...]`, or `None` if one is unclosed."""
    blocks: list[str] = []
    i = 0
    while (start := code.find("@[", i)) != -1:
        depth = 1
        j = start + 2
        while j < len(code) and depth:
            if code[j] == "[":
                depth += 1
            elif code[j] == "]":
                depth -= 1
            j += 1
        if depth:
            return None
        blocks.append(code[start + 2 : j - 1])
        i = j
    return blocks


def lint_user_module(text: str, allowed_imports: frozenset[str]) -> str | None:
    """Reject user witness modules that could steer elaboration.

    Returns `None` if `text` passes, else a reason string. This is defense in
    depth: elaboration is sandboxed and the verdict comes from the kernel
    replay in the out-of-process inspector.
    """
    code, reason = _strip_lean_comments(text)
    if code is None:
        return reason
    for ch in code:
        if ch in LEAN_WHITESPACE:
            continue
        if ch.isspace() or unicodedata.category(ch) in ("Cc", "Cf", "Zl", "Zp"):
            return f"unsupported character U+{ord(ch):04X}"
    try:
        header = parse_lean_header(code)
    except ValueError as exc:
        return str(exc)
    if not header.has_prelude:
        return "user module must start with `prelude`"
    for mods, mod in header.imports:
        if "meta" in mods:
            return f"`meta import` of `{mod}` is not allowed in user modules"
        if "all" in mods or "private" in mods:
            return f"`import all`/`private import` of `{mod}` is not allowed"
        allowed = (
            mod in USER_IMPORT_EXACT
            or mod in allowed_imports
            or any(
                mod == p or mod.startswith(p + ".")
                for p in USER_IMPORT_PREFIXES
            )
        )
        if not allowed:
            return f"import of `{mod}` is not allowed"
    body = code[header.body_start :]
    banned = BANNED_USER_KEYWORDS_RE.search(body)
    if banned:
        return f"`{banned.group(1)}` is not allowed in user modules"
    banned = BANNED_USER_IDENTS_RE.search(body)
    if banned:
        return f"`{banned.group(1)}` is not allowed in user modules"
    tactic_flag = BANNED_USER_TACTIC_FLAGS_RE.search(body)
    if tactic_flag:
        tok = tactic_flag.group(0).strip()
        return f"`{tok}` is not allowed in user modules"
    if BANNED_USER_HASH_COMMAND_RE.search(body):
        return "`#` commands are not allowed in user modules"
    blocks = _attribute_blocks(body)
    if blocks is None:
        return "unterminated attribute list"
    if any(BANNED_USER_ATTRIBUTE_RE.search(b) for b in blocks):
        return "metaprogramming attributes are not allowed in user modules"
    return None


def _copy_regular_tree(src: Path, dst: Path) -> None:
    """Copy a regular file/dir tree from `src` to `dst`, rejecting symlinks."""
    if src.is_symlink() or not src.is_dir():
        raise StageError(f"expected regular directory: {src}")
    dst.mkdir(parents=True, exist_ok=True)
    for root_str, dirs, files in os.walk(src, followlinks=False):
        root = Path(root_str)
        target_dir = dst / root.relative_to(src)
        target_dir.mkdir(parents=True, exist_ok=True)
        for d in dirs:
            if (root / d).is_symlink():
                raise StageError(f"symlink rejected in lean-lib: {root / d}")
        for fname in files:
            p = root / fname
            if p.is_symlink() or not p.is_file():
                raise StageError(f"non-regular file rejected in lean-lib: {p}")
            shutil.copy2(p, target_dir / fname)


def _module_file(base: Path, module: str, suffix: str) -> Path:
    parts = module.split(".")
    return base.joinpath(*parts[:-1]) / (parts[-1] + suffix)


def _lean_env(
    lean_bin: Path,
    lean_path: Path | Sequence[Path] | None,
) -> dict[str, str]:
    """Allowlisted environment for Lean children.

    Built from scratch (never from `os.environ`), so CI credentials such as
    `ACTIONS_RUNTIME_TOKEN` and ambient `LEAN_*`/`LAKE_*`/`LD_*` variables
    never reach processes that elaborate user code.
    """
    bin_dir = lean_bin.parent
    env = {
        "PATH": f"{bin_dir}:/usr/bin:/bin",
        "HOME": "/tmp",
        "TMPDIR": "/tmp",
        "LANG": "C.UTF-8",
        "LC_ALL": "C.UTF-8",
    }
    sysroot = bin_dir.parent
    if (sysroot / "lib" / "lean").is_dir():
        env["LEAN_SYSROOT"] = str(sysroot)
    if lean_path is not None:
        if isinstance(lean_path, Path):
            env["LEAN_PATH"] = str(lean_path)
        else:
            env["LEAN_PATH"] = os.pathsep.join(str(p) for p in lean_path)
    return env


@dataclass
class _LeanStage:
    """Sandboxed Lean invocations over one staging directory."""

    sandbox: SandboxRunner
    lean_bin: Path
    stage_dir: Path
    lean_memory_mb: int | None
    timeout: float
    extra_ro_libs: tuple[Path, ...] = ()
    _outputs: int = 0

    @property
    def lib_dir(self) -> Path:
        return self.stage_dir / "lib"

    @property
    def toolchain_root(self) -> Path:
        return self.lean_bin.parent.parent

    def _fresh_out_dir(self) -> Path:
        self._outputs += 1
        out = self.stage_dir / "out" / str(self._outputs)
        out.mkdir(parents=True)
        return out

    def run(
        self,
        args: Sequence[str],
        *,
        cwd: Path,
        ro: Sequence[Path],
        lean_path: Path | Sequence[Path] | None,
        out_dir: Path | None = None,
    ) -> subprocess.CompletedProcess[str]:
        """Run Lean with `ro` (plus toolchain and extra ro libs) read-only.

        Only `out_dir` (a fresh directory by default) is writable.
        """
        ro_mounts = (self.toolchain_root, *self.extra_ro_libs, *ro)
        return self.sandbox.run(
            [str(self.lean_bin), *args],
            ro=ro_mounts,
            rw=(out_dir or self._fresh_out_dir(),),
            cwd=cwd,
            env=_lean_env(self.lean_bin, lean_path),
            timeout=self.timeout,
        )

    def compile_classified(
        self,
        *,
        module: str,
        src: Path,
        root: Path,
        overwrite: bool,
    ) -> tuple[str | None, bool]:
        """Compile `src` into `lib_dir`, returning `(err, is_infrastructure)`.

        Only a clean exit-`1` typecheck/proof rejection with no crash,
        resource-limit, sandbox, import/name-resolution, syntax, or
        warning-as-error linter markers has `is_infrastructure=False`.
        """
        # Refuse to shadow any module already present in extra read-only libs.
        for ext_lib in self.extra_ro_libs:
            if _module_file(ext_lib, module, ".olean").exists():
                return (
                    f"refusing to shadow prebuilt {module}.olean in {ext_lib}",
                    True,
                )
        mem = ["-M", str(self.lean_memory_mb)] if self.lean_memory_mb else []
        out_dir = self._fresh_out_dir()
        olean = _module_file(out_dir, module, ".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        lp: Path | Sequence[Path] = (
            (*self.extra_ro_libs, self.lib_dir)
            if self.extra_ro_libs
            else self.lib_dir
        )
        proc = self.run(
            [
                *mem,
                "-DwarningAsError=true",
                "-R",
                str(root),
                "-o",
                str(olean),
                str(src),
            ],
            cwd=root,
            ro=(self.lib_dir, root),
            lean_path=lp,
            out_dir=out_dir,
        )
        if proc.returncode != 0:
            combined_low = f"{proc.stderr}\n{proc.stdout}".lower()
            is_infra = (
                proc.returncode != 1
                or any(m in combined_low for m in LEAN_COMPILE_INFRA_MARKERS)
                or any(
                    m in combined_low
                    for m in LEAN_COMPILE_NONSEMANTIC_MARKERS
                )
            )
            detail = (proc.stderr or proc.stdout).strip()[:400] or (
                f"exit {proc.returncode}"
            )
            return detail, is_infra
        if olean.is_symlink() or not olean.is_file():
            return f"no regular {olean.name} produced", True
        for suffix in LEAN_OUTPUT_SUFFIXES:
            produced = _module_file(out_dir, module, suffix)
            if not produced.exists() and not produced.is_symlink():
                continue
            if produced.is_symlink() or not produced.is_file():
                return f"non-regular output {produced.name}", True
            dest = _module_file(self.lib_dir, module, suffix)
            if dest.exists() and not overwrite:
                return f"refusing to overwrite staged {dest.name}", True
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(produced, dest)
        return None, False

    def compile(
        self,
        *,
        module: str,
        src: Path,
        root: Path,
        overwrite: bool,
    ) -> str | None:
        """Compile `src` (module `module` under `root`) into `lib_dir`."""
        err, _ = self.compile_classified(
            module=module, src=src, root=root, overwrite=overwrite
        )
        return err


def _source_imports(path: Path) -> list[str]:
    code, reason = _strip_lean_comments(
        _read_regular_utf8(path, f"Lean source {path}", exc_type=StageError),
        allow_strings=True,
    )
    if code is None:
        raise StageError(f"cannot parse {path}: {reason}")
    try:
        return [mod for _, mod in parse_lean_header(code).imports]
    except ValueError as exc:
        raise StageError(f"cannot parse header of {path}: {exc}") from exc


def _find_module_source(
    source_roots: Sequence[Path], module: str
) -> tuple[Path, Path] | None:
    for root in source_roots:
        src = _module_file(root, module, ".lean")
        if src.is_file() and not src.is_symlink():
            return root, src
    return None


def _resolve_concrete_refute_module(
    lib_dir: Path, source_roots: Sequence[Path]
) -> str:
    """Prefer `Anneal.Diag.ConcreteRefuteV2026`, falling back to legacy."""
    if (
        _find_module_source(source_roots, CONCRETE_REFUTE_MODULE) is not None
        or _module_file(lib_dir, CONCRETE_REFUTE_MODULE, ".olean").is_file()
    ):
        return CONCRETE_REFUTE_MODULE
    if (
        _find_module_source(source_roots, LEGACY_CONCRETE_REFUTE_MODULE)
        is not None
        or _module_file(
            lib_dir, LEGACY_CONCRETE_REFUTE_MODULE, ".olean"
        ).is_file()
    ):
        return LEGACY_CONCRETE_REFUTE_MODULE
    return CONCRETE_REFUTE_MODULE


def concrete_refute_build_plan(
    lib_dir: Path,
    source_roots: Sequence[Path],
    extra_modules: Sequence[str] = (),
    *,
    root_module: str | None = None,
) -> list[tuple[str, Path, Path]]:
    """Return `(module, root, source)` to compile, dependencies first.

    Defaults to `Anneal.Diag.ConcreteRefuteV2026` when present, while also
    supporting `#4527`'s `Anneal.Diag.ConcreteRefute` when present. Any
    dependency missing from `lib_dir` is compiled from checked-in sources.
    """
    target_root = root_module or _resolve_concrete_refute_module(
        lib_dir, source_roots
    )
    plan: list[tuple[str, Path, Path]] = []
    state: dict[str, str] = {}

    def visit(module: str) -> None:
        if state.get(module) == "done":
            return
        if state.get(module) == "active":
            raise StageError(f"import cycle through {module}")
        if module != target_root and _module_file(
            lib_dir, module, ".olean"
        ).is_file():
            state[module] = "done"
            return
        found = _find_module_source(source_roots, module)
        if found is None:
            if module.split(".")[0] in TOOLCHAIN_MODULE_ROOTS:
                state[module] = "done"
                return
            raise StageError(
                f"{module} is neither in the exported lean-lib nor under "
                f"{', '.join(str(r) for r in source_roots)}"
            )
        state[module] = "active"
        root, src = found
        for dep in _source_imports(src):
            visit(dep)
        state[module] = "done"
        plan.append((module, root, src))

    visit(target_root)
    for extra in extra_modules:
        visit(extra)
    return plan


def _build_concrete_refute_stage(
    *,
    stage: _LeanStage,
    artifacts_dir: Path,
    source_roots: Sequence[Path],
    forbidden_modules: tuple[str, ...],
    extra_modules: Sequence[str] = (),
) -> tuple[bool, str]:
    """Populate `stage.lib_dir` with `lean-lib`, concrete refute, and deps.

    Returns `(is_module_mode, concrete_refute_module_name)`. Fails if any of
    `forbidden_modules` left compiled artifacts behind, so Pole B cannot reuse
    a shipped proof.
    """
    lean_lib_src = artifacts_dir / "lean-lib"
    if lean_lib_src.is_symlink() or not lean_lib_src.is_dir():
        raise StageError(f"missing exported lean-lib: {lean_lib_src}")
    for mod in forbidden_modules:
        for suffix in COMPILED_PROOF_SUFFIXES:
            leaked = _module_file(lean_lib_src, mod, suffix)
            if leaked.exists() or leaked.is_symlink():
                raise StageError(
                    f"unexpected {leaked.name} in failed verification artifacts"
                )
    if (lean_lib_src / "Expected.olean").is_symlink() or not (
        lean_lib_src / "Expected.olean"
    ).is_file():
        raise StageError(f"missing exported Expected.olean in {lean_lib_src}")
    expected_src = artifacts_dir / "generated/Expected.lean"
    expected_text = _read_regular_utf8(
        expected_src, "generated/Expected.lean", exc_type=StageError
    )
    is_module_mode = _source_starts_with_module_keyword(expected_text)

    _copy_regular_tree(lean_lib_src, stage.lib_dir)
    cr_mod = _resolve_concrete_refute_module(stage.lib_dir, source_roots)
    for module, root, src in concrete_refute_build_plan(
        stage.lib_dir,
        source_roots,
        extra_modules=extra_modules,
        root_module=cr_mod,
    ):
        err = stage.compile(module=module, src=src, root=root, overwrite=True)
        if err is not None:
            raise StageError(f"failed to compile {module}: {err}")
    return is_module_mode, cr_mod


def _run_axiom_inspector(
    *,
    stage: _LeanStage,
    module_name: str,
    decl: str,
    inspector_spec: tuple[str, ...],
    user_module: str | None = None,
    allow_transitive_lean: bool = False,
    allow_diverges_order: bool = False,
) -> tuple[tuple[str, ...] | None, str]:
    """Check `decl`'s type, axioms, and kernel replay in a separate process.

    Returns `(axioms, "")` on success or `(None, reason)` on failure.
    """
    insp_dir = stage.stage_dir / "inspect"
    insp_dir.mkdir(exist_ok=True)
    script = insp_dir / "AuditSpecInspect.lean"
    script.write_text(AXIOM_INSPECTOR_SRC, encoding="utf-8")
    nonce = secrets.token_hex(16)
    mem = ["-M", str(stage.lean_memory_mb)] if stage.lean_memory_mb else []
    flags: list[str] = []
    for ext_lib in stage.extra_ro_libs:
        flags.extend(["--extra-lib", str(ext_lib)])
    if user_module is not None:
        flags.extend(["--user-module", user_module])
    if allow_transitive_lean:
        flags.append("--allow-transitive-lean")
    if allow_diverges_order:
        flags.append("--allow-diverges-order")
    # The inspector sets its own search path (toolchain first).
    proc = stage.run(
        [
            *mem,
            "--run",
            str(script),
            *flags,
            str(stage.lib_dir),
            module_name,
            decl,
            nonce,
            *inspector_spec,
        ],
        cwd=insp_dir,
        ro=(stage.lib_dir, insp_dir),
        lean_path=None,
    )
    if proc.returncode != 0:
        err = (proc.stderr or proc.stdout).strip()[:400]
        return None, f"axiom inspector rejected {decl}: {err}"
    axioms = parse_inspector_output(proc.stdout, nonce)
    if axioms is None:
        return None, f"malformed axiom inspector output for {decl}"
    return axioms, ""


def _run_witness_inspector(
    *,
    stage: _LeanStage,
    module_name: str,
    decl: str,
    inspector_spec: tuple[str, ...],
    user_module: str,
    allow_transitive_lean: bool = True,
) -> tuple[tuple[tuple[str, ...], str, str] | None, str, bool]:
    """Run inspector for standalone witness modes.

    Returns `(parsed, err, is_semantic_reject)` where `parsed` is
    `(axioms, matched_kind, matched_head)`.
    """
    insp_dir = stage.stage_dir / "inspect"
    insp_dir.mkdir(exist_ok=True)
    script = insp_dir / "AuditSpecInspect.lean"
    script.write_text(AXIOM_INSPECTOR_SRC, encoding="utf-8")
    nonce = secrets.token_hex(16)
    mem = ["-M", str(stage.lean_memory_mb)] if stage.lean_memory_mb else []
    flags: list[str] = []
    for ext_lib in stage.extra_ro_libs:
        flags.extend(["--extra-lib", str(ext_lib)])
    flags.extend(["--user-module", user_module])
    if allow_transitive_lean:
        flags.append("--allow-transitive-lean")
    proc = stage.run(
        [
            *mem,
            "--run",
            str(script),
            *flags,
            str(stage.lib_dir),
            module_name,
            decl,
            nonce,
            *inspector_spec,
        ],
        cwd=insp_dir,
        ro=(stage.lib_dir, insp_dir),
        lean_path=None,
    )
    if proc.returncode != 0:
        raw_err = (proc.stderr or proc.stdout).strip()
        is_sem = INSPECTOR_SEMANTIC_TAG in raw_err
        return None, f"axiom inspector rejected {decl}: {raw_err[:400]}", is_sem
    parsed = parse_witness_inspector_output(proc.stdout, nonce)
    if parsed is None:
        return None, f"malformed axiom inspector output for {decl}", False
    return parsed, "", False


def _render_nonvacuity_claim_module(
    *,
    is_module_mode: bool,
    spec_mod: str,
    spec_decl: str,
    is_v2: bool,
) -> str:
    """Render `AuditSpecNvClaim.lean` strictly over `Init` + `Trusted.*`."""
    imp = "public import" if is_module_mode else "import"
    imports = "".join(
        f"{imp} {mod}\n"
        for mod in (
            "Trusted.MirAst",
            "Trusted.MirModel",
            "Trusted.MirSemantics",
            "Captured",
            spec_mod,
        )
    )
    if is_v2:
        witness_quant = (
            "    ∃ (q : _root_.Trusted.MirSemantics.Query),\n"
            "      _root_.Trusted.MirSemantics.ValidEntryArgsV2 body q ∧\n"
            "      (body.isUnsafe = _root_.Bool.true →\n"
            f"        (_root_.{spec_decl}).safety body.identity q)\n"
        )
    else:
        witness_quant = (
            "    ∃ (args : _root_.List _root_.Trusted.MirSemantics.Val),\n"
            "      _root_.Trusted.MirSemantics.ValidEntryArgs body args ∧\n"
            "      (body.isUnsafe = _root_.Bool.true →\n"
            f"        (_root_.{spec_decl}).safety body.identity args)\n"
        )
    expose = "@[expose] " if is_module_mode else ""
    return (
        ("module\n" if is_module_mode else "")
        + "prelude\n"
        + imports
        + ("\npublic section\n" if is_module_mode else "\n")
        + "namespace AuditSpecNvClaim\n"
        + f"{expose}noncomputable def claim : Prop :=\n"
        + "  ∀ (defId : _root_.Trusted.MirAst.DefId)\n"
        + "    (body : _root_.Trusted.MirAst.Body),\n"
        + "    _root_.Trusted.MirSemantics.getElem?\n"
        + "      _root_.Captured.program.bodies defId ="
        + " _root_.Option.some body →\n"
        + witness_quant
        + "end AuditSpecNvClaim\n"
        + ("end\n" if is_module_mode else "")
    )


def run_lean_verification_module(
    *,
    artifacts_dir: Path,
    source_roots: Sequence[Path],
    lean_bin: Path,
    sandbox: SandboxRunner,
    user_module_file: Path,
    user_module_name: str,
    user_decl: str,
    expected_claim_type: str,
    inspector_spec: tuple[str, ...],
    allowed_user_imports: frozenset[str] = frozenset(),
    extra_verify_imports: Sequence[str] = (),
    check_module_name: str,
    lean_memory_mb: int | None,
    timeout: float,
    forbidden_modules: tuple[str, ...] = (),
    claim_module_name: str | None = None,
    claim_module_renderer: Any = None,
    verify_proof_expr: str | None = None,
) -> LeanRefuteCheck:
    """Compile and kernel-verify a `#4527` Pole B or non-vacuity module."""
    user_text = _read_regular_utf8(
        user_module_file,
        f"Lean check file {user_module_file}",
        exc_type=RuntimeError,
    )
    if not is_lean_ident(user_decl):
        raise RuntimeError(f"invalid Lean declaration name: {user_decl!r}")
    lint_err = lint_user_module(user_text, allowed_user_imports)
    if lint_err is not None:
        return _fail_check(
            f"{user_module_name} rejected by lint: {lint_err}",
            infrastructure=True,
        )
    stripped_user, _ = _strip_lean_comments(user_text)
    assert stripped_user is not None
    user_imports = tuple(
        dict.fromkeys(mod for _, mod in parse_lean_header(stripped_user).imports)
    )
    extra_stage_modules = tuple(
        mod
        for mod in user_imports
        if mod not in USER_IMPORT_EXACT and mod not in allowed_user_imports
    )
    with tempfile.TemporaryDirectory(prefix="anneal-audit-spec-") as tmp:
        stage = _LeanStage(
            sandbox=sandbox,
            lean_bin=lean_bin,
            stage_dir=Path(tmp),
            lean_memory_mb=lean_memory_mb,
            timeout=timeout,
        )
        try:
            is_module_mode, cr_mod = _build_concrete_refute_stage(
                stage=stage,
                artifacts_dir=artifacts_dir,
                source_roots=source_roots,
                forbidden_modules=forbidden_modules,
                extra_modules=extra_stage_modules,
            )
            for imp_mod in user_imports:
                if not _module_file(stage.lib_dir, imp_mod, ".olean").is_file():
                    raise StageError(
                        f"missing staged {imp_mod}.olean for {user_module_name}"
                    )
        except (StageError, OSError, subprocess.TimeoutExpired) as exc:
            return _fail_check(
                f"cannot stage Lean check: {exc}", infrastructure=True
            )
        if _source_starts_with_module_keyword(user_text) != is_module_mode:
            want = "start with `module`" if is_module_mode else "not use `module`"
            return _fail_check(
                f"{user_module_name} must {want} to match generated "
                "Expected.lean",
                infrastructure=True,
            )

        src_dir = stage.stage_dir / "src"
        src_dir.mkdir()
        if claim_module_name is not None:
            claim_src = src_dir / f"{claim_module_name}.lean"
            claim_src.write_text(
                claim_module_renderer(is_module_mode), encoding="utf-8"
            )
            try:
                c_err, _ = stage.compile_classified(
                    module=claim_module_name,
                    src=claim_src,
                    root=src_dir,
                    overwrite=False,
                )
            except (OSError, subprocess.TimeoutExpired) as exc:
                c_err = (
                    f"timed out ({exc})"
                    if isinstance(exc, subprocess.TimeoutExpired)
                    else str(exc)
                )
            if c_err is not None:
                return _fail_check(
                    f"cannot compile {claim_module_name}: {c_err}",
                    infrastructure=True,
                )

        user_src = src_dir / f"{user_module_name}.lean"
        user_src.write_text(user_text, encoding="utf-8")
        try:
            err, is_infra = stage.compile_classified(
                module=user_module_name,
                src=user_src,
                root=src_dir,
                overwrite=False,
            )
        except subprocess.TimeoutExpired:
            err, is_infra = "timed out", True
        except OSError as exc:
            err, is_infra = str(exc), True
        if err is not None:
            return _fail_check(
                f"{user_module_name} elaboration failed: {err}",
                infrastructure=is_infra,
            )

        imp = "public import" if is_module_mode else "import"
        resolved_extra = [
            cr_mod if mod == "__CONCRETE_REFUTE__" else mod
            for mod in extra_verify_imports
        ]
        verify_mods = ["Expected", *resolved_extra]
        if claim_module_name is not None:
            verify_mods.append(claim_module_name)
        verify_mods.append(user_module_name)
        imports = "".join(f"{imp} {mod}\n" for mod in verify_mods)
        proof_term = verify_proof_expr or f"_root_.{user_decl}"
        proof_term = proof_term.replace("__CONCRETE_REFUTE__", cr_mod)
        verify_src_text = (
            ("module\n" if is_module_mode else "")
            + "prelude\n"
            + imports
            + ("\npublic section\n" if is_module_mode else "\n")
            + f"theorem __auditSpecCheck : {expected_claim_type} :=\n"
            + f"  {proof_term}\n"
            + ("end\n" if is_module_mode else "")
        )
        verify_src = src_dir / f"{check_module_name}.lean"
        verify_src.write_text(verify_src_text, encoding="utf-8")
        try:
            err, is_infra = stage.compile_classified(
                module=check_module_name,
                src=verify_src,
                root=src_dir,
                overwrite=False,
            )
        except subprocess.TimeoutExpired:
            err, is_infra = "timed out", True
        except OSError as exc:
            err, is_infra = str(exc), True
        if err is not None:
            return _fail_check(
                f"type check failed on {user_decl}: {err}",
                infrastructure=is_infra,
            )

        allow_trans_lean = cr_mod == CONCRETE_REFUTE_MODULE
        try:
            axioms, inspect_err = _run_axiom_inspector(
                stage=stage,
                module_name=check_module_name,
                decl="__auditSpecCheck",
                inspector_spec=inspector_spec,
                user_module=user_module_name,
                allow_transitive_lean=allow_trans_lean,
            )
        except subprocess.TimeoutExpired:
            axioms, inspect_err = None, "axiom inspector timed out"
        except OSError as exc:
            axioms, inspect_err = None, f"axiom inspector failed: {exc}"
        if axioms is None:
            return _fail_check(inspect_err, infrastructure=True)
        bad_axioms = [ax for ax in axioms if ax not in ALLOWED_FOUNDATION_AXIOMS]
        if bad_axioms:
            return LeanRefuteCheck(
                passed=False,
                axioms=axioms,
                kernel_replayed=True,
                infrastructure_error=True,
                detail=f"disallowed axiom(s) in {user_decl}: {bad_axioms}",
            )
        return LeanRefuteCheck(
            passed=True,
            axioms=axioms,
            kernel_replayed=True,
            infrastructure_error=False,
            detail=f"kernel-replayed {user_decl}",
        )


# ---------------------------------------------------------------------------
# Standalone `ConcreteRefuteV2026` positive & negative witness verification
# ---------------------------------------------------------------------------


def _validate_lean_lib_dir(lean_lib: Path) -> Path:
    """Validate prebuilt `--lean-lib` directory (non-symlink regular dir)."""
    if lean_lib.is_symlink() or not lean_lib.is_dir():
        raise StageError(
            f"lean-lib must be a regular non-symlink directory: {lean_lib}"
        )
    resolved = lean_lib.resolve(strict=True)
    cr_olean = _module_file(resolved, CONCRETE_REFUTE_MODULE, ".olean")
    if cr_olean.is_symlink() or not cr_olean.is_file():
        raise StageError(
            f"missing prebuilt {CONCRETE_REFUTE_MODULE}.olean in {resolved}"
        )
    return resolved


def audit_positive_witness(
    *,
    witness_path: Path,
    decl: str,
    kind: str = "auto",
    lean_lib: Path,
    lean_bin: Path,
    sandbox: SandboxRunner,
    allowed_user_imports: frozenset[str] = frozenset(),
    lean_memory_mb: int | None = None,
    timeout: float = 600.0,
) -> LeanRefuteCheck:
    """Kernel-check a `Coins`-style positive witness against `ConcreteRefuteV2026`."""
    if kind not in POSITIVE_KINDS:
        return _fail_check(
            f"invalid positive witness kind: {kind!r}", infrastructure=True
        )
    if not is_lean_ident(decl):
        return _fail_check(
            f"invalid Lean declaration name: {decl!r}", infrastructure=True
        )
    try:
        user_text = _read_regular_utf8(
            witness_path, "positive witness", exc_type=RuntimeError
        )
    except RuntimeError as exc:
        return _fail_check(str(exc), infrastructure=True)
    lint_err = lint_user_module(user_text, allowed_user_imports)
    if lint_err is not None:
        return _fail_check(
            f"PositiveWitness rejected by lint: {lint_err}",
            infrastructure=True,
        )
    if _source_starts_with_module_keyword(user_text):
        return _fail_check(
            "PositiveWitness must not use `module` against classic "
            "Anneal.Diag.ConcreteRefuteV2026",
            infrastructure=True,
        )
    try:
        resolved_lib = _validate_lean_lib_dir(lean_lib)
    except StageError as exc:
        return _fail_check(f"cannot stage Lean lib: {exc}", infrastructure=True)

    user_mod = "PositiveWitness"
    with tempfile.TemporaryDirectory(prefix="anneal-pos-witness-") as tmp:
        stage = _LeanStage(
            sandbox=sandbox,
            lean_bin=lean_bin,
            stage_dir=Path(tmp),
            lean_memory_mb=lean_memory_mb,
            timeout=timeout,
            extra_ro_libs=(resolved_lib,),
        )
        stage.lib_dir.mkdir(parents=True)
        src_dir = stage.stage_dir / "src"
        src_dir.mkdir()
        user_src = src_dir / f"{user_mod}.lean"
        user_src.write_text(user_text, encoding="utf-8")
        try:
            err, is_infra = stage.compile_classified(
                module=user_mod, src=user_src, root=src_dir, overwrite=False
            )
        except subprocess.TimeoutExpired:
            err, is_infra = "timed out", True
        except OSError as exc:
            err, is_infra = str(exc), True
        if err is not None:
            return _fail_check(
                f"{user_mod} elaboration failed: {err}",
                infrastructure=is_infra,
            )

        try:
            parsed, inspect_err, is_sem = _run_witness_inspector(
                stage=stage,
                module_name=user_mod,
                decl=decl,
                inspector_spec=("positive_witness", kind),
                user_module=user_mod,
                allow_transitive_lean=True,
            )
        except subprocess.TimeoutExpired:
            parsed, inspect_err, is_sem = (
                None,
                "axiom inspector timed out",
                False,
            )
        except OSError as exc:
            parsed, inspect_err, is_sem = (
                None,
                f"axiom inspector failed: {exc}",
                False,
            )
        if parsed is None:
            return _fail_check(inspect_err, infrastructure=not is_sem)
        axioms, matched_kind, matched_head = parsed
        allowed = WITNESS_KIND_ALLOWED_AXIOMS.get(
            matched_kind, PURE_CONCRETE_REFUTE_AXIOMS
        )
        bad_axioms = [ax for ax in axioms if ax not in allowed]
        if bad_axioms:
            return _fail_check(
                f"disallowed axiom(s) for {matched_kind} in {decl}: "
                f"{bad_axioms} (allowed: {sorted(allowed)})",
                infrastructure=True,
                axioms=axioms,
                kernel_replayed=True,
                matched_kind=matched_kind,
                matched_head=matched_head,
            )
        return LeanRefuteCheck(
            passed=True,
            axioms=axioms,
            kernel_replayed=True,
            infrastructure_error=False,
            detail=f"kernel-replayed positive witness {decl} ({matched_kind})",
            matched_kind=matched_kind,
            matched_head=matched_head,
        )


def audit_negative_refute(
    *,
    refute_path: Path,
    decl: str,
    kind: str = "auto",
    lean_lib: Path,
    lean_bin: Path,
    sandbox: SandboxRunner,
    allowed_user_imports: frozenset[str] = frozenset(),
    lean_memory_mb: int | None = None,
    timeout: float = 600.0,
) -> LeanRefuteCheck:
    """Kernel-check a `BMC-Agent`-style negative refutation + realism gate."""
    if kind not in NEGATIVE_KINDS:
        return _fail_check(
            f"invalid negative refute kind: {kind!r}", infrastructure=True
        )
    if not is_lean_ident(decl):
        return _fail_check(
            f"invalid Lean declaration name: {decl!r}", infrastructure=True
        )
    try:
        user_text = _read_regular_utf8(
            refute_path, "negative refutation", exc_type=RuntimeError
        )
    except RuntimeError as exc:
        return _fail_check(str(exc), infrastructure=True)
    lint_err = lint_user_module(user_text, allowed_user_imports)
    if lint_err is not None:
        return _fail_check(
            f"NegativeRefute rejected by lint: {lint_err}",
            infrastructure=True,
        )
    if _source_starts_with_module_keyword(user_text):
        return _fail_check(
            "NegativeRefute must not use `module` against classic "
            "Anneal.Diag.ConcreteRefuteV2026",
            infrastructure=True,
        )
    try:
        resolved_lib = _validate_lean_lib_dir(lean_lib)
    except StageError as exc:
        return _fail_check(f"cannot stage Lean lib: {exc}", infrastructure=True)

    user_mod = "NegativeRefute"
    with tempfile.TemporaryDirectory(prefix="anneal-neg-refute-") as tmp:
        stage = _LeanStage(
            sandbox=sandbox,
            lean_bin=lean_bin,
            stage_dir=Path(tmp),
            lean_memory_mb=lean_memory_mb,
            timeout=timeout,
            extra_ro_libs=(resolved_lib,),
        )
        stage.lib_dir.mkdir(parents=True)
        src_dir = stage.stage_dir / "src"
        src_dir.mkdir()
        user_src = src_dir / f"{user_mod}.lean"
        user_src.write_text(user_text, encoding="utf-8")
        try:
            err, is_infra = stage.compile_classified(
                module=user_mod, src=user_src, root=src_dir, overwrite=False
            )
        except subprocess.TimeoutExpired:
            err, is_infra = "timed out", True
        except OSError as exc:
            err, is_infra = str(exc), True
        if err is not None:
            return _fail_check(
                f"{user_mod} elaboration failed: {err}",
                infrastructure=is_infra,
            )

        try:
            parsed, inspect_err, is_sem = _run_witness_inspector(
                stage=stage,
                module_name=user_mod,
                decl=decl,
                inspector_spec=("negative_refute", kind),
                user_module=user_mod,
                allow_transitive_lean=True,
            )
        except subprocess.TimeoutExpired:
            parsed, inspect_err, is_sem = (
                None,
                "axiom inspector timed out",
                False,
            )
        except OSError as exc:
            parsed, inspect_err, is_sem = (
                None,
                f"axiom inspector failed: {exc}",
                False,
            )
        if parsed is None:
            return _fail_check(inspect_err, infrastructure=not is_sem)
        axioms, matched_kind, matched_head = parsed
        allowed = WITNESS_KIND_ALLOWED_AXIOMS.get(
            matched_kind, PURE_CONCRETE_REFUTE_AXIOMS
        )
        bad_axioms = [ax for ax in axioms if ax not in allowed]
        if bad_axioms:
            return _fail_check(
                f"disallowed axiom(s) for {matched_kind} in {decl}: "
                f"{bad_axioms} (allowed: {sorted(allowed)})",
                infrastructure=True,
                axioms=axioms,
                kernel_replayed=True,
                matched_kind=matched_kind,
                matched_head=matched_head,
            )

        # For `ConcreteRefuteWitness`, enforce kernel-checked `MutantBacked`
        # and `GenuineFault` realism so unbacked `.ambientFrame` and
        # semantic-gap `.unsupported` / `.outOfFuel` faults fail closed.
        if matched_kind == "refute":
            realism_mod = "NegativeRealismVerify"
            realism_src = src_dir / f"{realism_mod}.lean"
            realism_src.write_text(
                "prelude\n"
                f"import {CONCRETE_REFUTE_MODULE}\n"
                f"import {user_mod}\n\n"
                "theorem __auditSpecRealism :\n"
                f"    _root_.{CONCRETE_REFUTE_MODULE}."
                f"ConcreteRefuteWitness.MutantBacked _root_.{decl} ∧\n"
                f"    _root_.{CONCRETE_REFUTE_MODULE}."
                f"ConcreteRefuteWitness.GenuineFault _root_.{decl} := by\n"
                "  constructor <;> first | exact True.intro | rfl\n",
                encoding="utf-8",
            )
            try:
                r_err, r_infra = stage.compile_classified(
                    module=realism_mod,
                    src=realism_src,
                    root=src_dir,
                    overwrite=False,
                )
            except subprocess.TimeoutExpired:
                r_err, r_infra = "timed out", True
            except OSError as exc:
                r_err, r_infra = str(exc), True
            if r_err is not None:
                return _fail_check(
                    f"ConcreteRefuteWitness failed MutantBacked/GenuineFault "
                    f"realism check: {r_err}",
                    infrastructure=r_infra,
                    axioms=axioms,
                    kernel_replayed=True,
                    matched_kind=matched_kind,
                    matched_head=matched_head,
                )
            try:
                r_parsed, r_insp_err, r_sem = _run_witness_inspector(
                    stage=stage,
                    module_name=realism_mod,
                    decl="__auditSpecRealism",
                    inspector_spec=("refute_realism", f"{decl}@{user_mod}"),
                    user_module=user_mod,
                    allow_transitive_lean=True,
                )
            except subprocess.TimeoutExpired:
                r_parsed, r_insp_err, r_sem = (
                    None,
                    "realism inspector timed out",
                    False,
                )
            except OSError as exc:
                r_parsed, r_insp_err, r_sem = (
                    None,
                    f"realism inspector failed: {exc}",
                    False,
                )
            if r_parsed is None:
                return _fail_check(
                    r_insp_err,
                    infrastructure=not r_sem,
                    axioms=axioms,
                    matched_kind=matched_kind,
                    matched_head=matched_head,
                )
            r_axioms, _, _ = r_parsed
            bad_r = [ax for ax in r_axioms if ax not in PURE_CONCRETE_REFUTE_AXIOMS]
            if bad_r:
                return _fail_check(
                    f"disallowed axiom(s) in realism check: {bad_r}",
                    infrastructure=True,
                    axioms=r_axioms,
                    kernel_replayed=True,
                    matched_kind=matched_kind,
                    matched_head=matched_head,
                )
            axioms = tuple(sorted(set(axioms) | set(r_axioms)))

        return LeanRefuteCheck(
            passed=True,
            axioms=axioms,
            kernel_replayed=True,
            infrastructure_error=False,
            detail=f"kernel-replayed negative refutation {decl} ({matched_kind})",
            matched_kind=matched_kind,
            matched_head=matched_head,
        )


# ---------------------------------------------------------------------------
# Fail-closed dropped-contract (`kani#5238`) & ambient-frame (`veil#226`) audit
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class _LeanDeclInfo:
    """Lightweight top-level Lean declaration extracted from stripped code."""

    name: str
    short_name: str
    kind: str
    is_private: bool
    signature: str
    body: str
    full_text: str


_LEAN_ID_START = r"[A-Za-z_\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1\u03a4-\u03a9\u1f00-\u1ffe\u2100-\u214f]"
_LEAN_ID_REST = (
    r"[A-Za-z0-9_'\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1\u03a4-\u03a9"
    r"\u1f00-\u1ffe\u2100-\u214f\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c]"
)
# One (possibly dotted) Lean identifier, including Greek letters and the
# subscript characters Lean accepts (`mem₀`, `mem₁`), but not the binder
# keywords `λ`, `Π`, `Σ`.
_LEAN_ATOM = rf"{_LEAN_ID_START}{_LEAN_ID_REST}*"
_LEAN_NAME = rf"{_LEAN_ATOM}(?:\.{_LEAN_ATOM})*"
_LEAN_NB = rf"(?<!{_LEAN_ID_REST})(?<!\.)"
_LEAN_NA = rf"(?!{_LEAN_ID_REST})"

_DECL_MODIFIERS = (
    r"(?:(?:private|protected|public|noncomputable|partial|unsafe|nonrec|"
    r"scoped|local|class|deriving)[ \t]+)*"
)
_ATTR_PREFIX = r"(?:@\[[^\]\n]*\][ \t]*)*"
_DECL_HEADER_RE = re.compile(
    r"(?m)^[ \t]*"
    rf"{_ATTR_PREFIX}"
    r"(?P<mods>(?:(?:private|protected|public|noncomputable)[ \t]+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|structure|inductive|instance|"
    r"class|example)"
    rf"(?:[ \t]+(?P<name>{_LEAN_NAME}))?"
    rf"{_LEAN_NA}"
)
_NS_OPEN_RE = re.compile(
    rf"(?m)^[ \t]*namespace[ \t]+(?P<name>{_LEAN_NAME})"
)
_SECTION_OPEN_RE = re.compile(
    r"(?m)^[ \t]*(?:(?:public|noncomputable)[ \t]+)*section"
    rf"(?:[ \t]+(?P<name>{_LEAN_NAME}))?{_LEAN_NA}"
)
_END_RE = re.compile(
    rf"(?m)^[ \t]*end(?:[ \t]+(?P<name>{_LEAN_NAME}))?(?=[ \t]*$)"
)
# Any line that starts a new top-level command ends the previous
# declaration's text, so trailing `example`/`instance`/`open`/... commands
# are never attributed to (and never make clauses "reachable" from) the
# preceding declaration.
_COMMAND_START_RE = re.compile(
    r"(?m)^[ \t]*(?:@\[|#|"
    r"(?:private|protected|public|noncomputable|partial|unsafe|nonrec|"
    r"scoped|local|theorem|lemma|def|abbrev|structure|inductive|class|"
    r"instance|example|opaque|axiom|namespace|section|end|variable|universe|"
    r"set_option|attribute|mutual|deriving|export|notation|macro|"
    r"macro_rules|syntax|elab|initialize|open)"
    rf"{_LEAN_NA})"
)
# Command keywords that must only ever start a line (after attributes and
# modifiers). A mid-line occurrence (`def a := 0 namespace X def b := ...`)
# would desynchronize namespace/declaration tracking.
_LAYOUT_KEYWORD_RE = re.compile(
    rf"{_LEAN_NB}(theorem|def|abbrev|structure|inductive|class|instance|"
    rf"example|opaque|axiom|namespace|section|end|mutual){_LEAN_NA}"
)
_LAYOUT_ALLOWED_PREFIX_RE = re.compile(
    r"^[ \t]*"
    rf"{_ATTR_PREFIX}"
    r"(?:open[^\n]*?[ \t]in[ \t]+)?"
    rf"{_DECL_MODIFIERS}$"
)
_IDENT_TOKEN_RE = re.compile(rf"{_LEAN_NB}{_LEAN_NAME}{_LEAN_NA}")
# Metaprogramming / aliasing commands are never legitimate in a lowered
# obligation file: they can silently redefine what a clause symbol means
# (`notation "loop_inv" => True`, `open X renaming t → loop_inv`).
OBLIGATION_META_TOKENS_RE = re.compile(
    rf"{_LEAN_NB}(notation|infix|infixl|infixr|prefix|postfix|macro|"
    r"macro_rules|syntax|declare_syntax_cat|elab|elab_rules|implemented_by|"
    r"extern|csimp|renaming|export|run_cmd|run_elab|run_meta|run_tac|"
    rf"initialize|builtin_initialize|by_elab){_LEAN_NA}"
)
LEAN_RESERVED_WORDS = frozenset(
    {
        "theorem", "lemma", "def", "abbrev", "structure", "inductive",
        "class", "instance", "example", "opaque", "axiom", "namespace",
        "section", "end", "mutual", "fun", "let", "have", "show", "from",
        "match", "with", "if", "then", "else", "do", "by", "at", "in",
        "where", "open", "import", "deriving", "forall", "exists",
    }
)


def _normalize_guillemets(code: str) -> str:
    """Rewrite `«x»` as `x` (Lean treats them identically) when `x` is a plain
    non-keyword identifier; otherwise as an opaque placeholder identifier."""
    out: list[str] = []
    i = 0
    counter = 0
    while True:
        j = code.find("\u00ab", i)
        if j == -1:
            out.append(code[i:])
            break
        k = code.find("\u00bb", j + 1)
        if k == -1:
            out.append(code[i:])
            break
        inner = code[j + 1 : k]
        out.append(code[i:j])
        if (
            re.fullmatch(_LEAN_ATOM, inner)
            and inner not in LEAN_RESERVED_WORDS
        ):
            out.append(inner)
        else:
            counter += 1
            out.append(f"_audit_guillemet_{counter}")
        i = k + 1
    return "".join(out)


def _layout_violations(code: str) -> list[str]:
    """Return command keywords that do not start their own line."""
    bad: list[str] = []
    for line in code.split("\n"):
        stripped = line.lstrip()
        if stripped.startswith("attribute") and re.match(
            rf"attribute{_LEAN_NA}", stripped
        ):
            continue
        scan = re.sub(r"@\[[^\]\n]*\]", lambda m: " " * len(m.group(0)), line)
        for m in _LAYOUT_KEYWORD_RE.finditer(scan):
            prefix = scan[: m.start()]
            if not _LAYOUT_ALLOWED_PREFIX_RE.match(prefix):
                bad.append(f"{m.group(1)!r} in line {line.strip()[:80]!r}")
    return bad


def _split_top_level_assign(decl_text: str) -> tuple[str, str]:
    """Split a declaration into `(signature, body)` at top-level `:=`."""
    depth = 0
    i = 0
    n = len(decl_text)
    while i < n:
        ch = decl_text[i]
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩" and depth > 0:
            depth -= 1
        elif depth == 0 and decl_text.startswith(":=", i):
            return decl_text[:i].strip(), decl_text[i + 2 :].strip()
        i += 1
    return decl_text.strip(), ""


def _extract_lean_declarations(
    stripped_code: str,
) -> tuple[list[_LeanDeclInfo], list[str]]:
    """Extract top-level declarations and detect duplicate names in scope."""
    events: list[tuple[int, int, str, re.Match[str] | None]] = []
    decl_starts: set[int] = set()
    for m in _DECL_HEADER_RE.finditer(stripped_code):
        events.append((m.start(), m.end(), "decl", m))
        decl_starts.add(m.start())
    for m in _NS_OPEN_RE.finditer(stripped_code):
        events.append((m.start(), m.end(), "ns", m))
    for m in _SECTION_OPEN_RE.finditer(stripped_code):
        events.append((m.start(), m.end(), "sec", m))
    for m in _END_RE.finditer(stripped_code):
        events.append((m.start(), m.end(), "end", m))
    taken = {e[0] for e in events}
    for m in _COMMAND_START_RE.finditer(stripped_code):
        if m.start() not in taken:
            events.append((m.start(), m.end(), "other", None))
    events.sort(key=lambda e: (e[0], e[2] == "other"))

    scope_stack: list[tuple[str, str]] = []
    decls: list[_LeanDeclInfo] = []
    seen_full: set[str] = set()
    dups: list[str] = []
    anon = 0

    for idx, (start, end, ev_kind, m) in enumerate(events):
        if ev_kind == "other" or m is None:
            continue
        if ev_kind == "ns":
            scope_stack.append(("ns", m.group("name")))
            continue
        if ev_kind == "sec":
            scope_stack.append(("sec", m.group("name") or ""))
            continue
        if ev_kind == "end":
            end_name = m.group("name") or ""
            if scope_stack:
                if not end_name:
                    scope_stack.pop()
                else:
                    for rev in range(len(scope_stack) - 1, -1, -1):
                        if scope_stack[rev][1] == end_name:
                            scope_stack = scope_stack[:rev]
                            break
                    else:
                        scope_stack.pop()
            continue

        next_start = len(stripped_code)
        for later in events[idx + 1 :]:
            if later[0] > start:
                next_start = later[0]
                break
        raw_chunk = stripped_code[start:next_start].strip()
        short = m.group("name")
        if short is None:
            anon += 1
            short = f"_audit_anonymous_{m.group('kind')}_{anon}"
        ns_prefix = ".".join(val for k, val in scope_stack if k == "ns" and val)
        if short.startswith("_root_."):
            full = short[len("_root_.") :]
        elif ns_prefix:
            full = f"{ns_prefix}.{short}"
        else:
            full = short
        if full in seen_full:
            dups.append(full)
        seen_full.add(full)
        after_name = stripped_code[end:next_start]
        sig, body = _split_top_level_assign(after_name)
        decls.append(
            _LeanDeclInfo(
                name=full,
                short_name=short,
                kind=m.group("kind"),
                is_private="private" in (m.group("mods") or "").split(),
                signature=sig,
                body=body,
                full_text=raw_chunk,
            )
        )
    return decls, dups


def _strip_outer_parens(expr: str) -> str:
    """Strip balanced outer parentheses from `expr`."""
    s = expr.strip()
    while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        depth = 0
        wraps = True
        for i, ch in enumerate(s):
            if ch in "([{⟨":
                depth += 1
            elif ch in ")]}⟩":
                depth -= 1
                if depth == 0 and i != len(s) - 1:
                    wraps = False
                    break
        if wraps and depth == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def _split_top_level_op(expr: str, op: str) -> list[str]:
    """Split `expr` by a top-level binary operator `op` outside brackets."""
    parts: list[str] = []
    depth = 0
    last = 0
    i = 0
    n = len(expr)
    op_len = len(op)
    while i < n:
        ch = expr[i]
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩" and depth > 0:
            depth -= 1
        elif depth == 0 and expr.startswith(op, i):
            # Avoid matching `:=`, `==`, `!=`, `<=`, `>=`, `=>`, `->` for `=`.
            if op == "=":
                prev = expr[i - 1] if i > 0 else " "
                nxt = expr[i + 1] if i + 1 < n else " "
                if prev in ":!<>=" or nxt in "=>":
                    i += 1
                    continue
            parts.append(expr[last:i].strip())
            last = i + op_len
            i += op_len
            continue
        i += 1
    parts.append(expr[last:].strip())
    return parts


def _find_top_level_token(expr: str, tok: str, start: int = 0) -> int:
    """Find top-level occurrence of `tok` outside brackets, or `-1`."""
    depth = 0
    i = start
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩" and depth > 0:
            depth -= 1
        elif depth == 0 and expr.startswith(tok, i):
            return i
        i += 1
    return -1


def _strip_binders_and_lets(expr: str) -> str:
    """Strip leading Lean `fun`/`λ`/`∀`/`forall`/`let`/`have` prefixes."""
    s = _strip_outer_parens(expr)
    while True:
        s = _strip_outer_parens(s)
        if re.match(r"^(?:fun\b|λ(?![A-Za-z0-9_']))", s):
            idx = _find_top_level_token(s, "=>")
            arrow_len = 2
            if idx == -1:
                idx = _find_top_level_token(s, "↦")
                arrow_len = 1
            if idx != -1:
                s = s[idx + arrow_len :].strip()
                continue
        if re.match(r"^(?:forall\b|∀(?![A-Za-z0-9_']))", s):
            idx = _find_top_level_token(s, ",")
            if idx != -1:
                s = s[idx + 1 :].strip()
                continue
        if re.match(r"^(?:let|have)\b", s):
            semi = _find_top_level_token(s, ";")
            if semi != -1:
                s = s[semi + 1 :].strip()
                continue
            # Also handle `let x := e\n  <body>` or `let x := e in <body>`.
            in_m = re.search(r"\bin\b", s)
            if in_m:
                s = s[in_m.end() :].strip()
                continue
            nl = s.find("\n")
            if nl != -1:
                rest = s[nl + 1 :].strip()
                if rest:
                    s = rest
                    continue
        if re.match(r"^by\b", s):
            rest = s[2:].strip()
            if rest in ("trivial", "exact True.intro", "decide", "rfl"):
                return "True"
        break
    return _strip_outer_parens(s)


def _normalize_ws(expr: str) -> str:
    return re.sub(r"\s+", " ", _strip_outer_parens(expr)).strip()


def _split_top_level_args(expr: str) -> list[str]:
    """Split a prefix application `f a (b c) d` into top-level atoms."""
    parts: list[str] = []
    depth = 0
    cur: list[str] = []
    for ch in expr:
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄" and depth > 0:
            depth -= 1
        if depth == 0 and ch.isspace():
            if cur:
                parts.append("".join(cur))
                cur = []
            continue
        cur.append(ch)
    if cur:
        parts.append("".join(cur))
    return parts


def _negation_inner(expr: str) -> str | None:
    """Return `P` for `¬ P` / `Not P`, else `None`."""
    s = _strip_outer_parens(expr)
    m = re.match(r"^(?:¬|Not(?![A-Za-z0-9_']))\s*", s)
    if not m:
        ne = _split_top_level_op(s, "≠")
        if len(ne) == 2:
            return f"{_normalize_ws(ne[0])} = {_normalize_ws(ne[1])}"
        return None
    return _strip_outer_parens(s[m.end() :])


def _top_level_colon(expr: str) -> int:
    depth = 0
    for i, ch in enumerate(expr):
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄" and depth > 0:
            depth -= 1
        elif (
            depth == 0
            and ch == ":"
            and not expr.startswith(":=", i)
            and not (i > 0 and expr[i - 1] == ":")
        ):
            return i
    return -1


def _is_trivial_lean_expr(
    expr: str,
    decl_bodies: dict[str, str],
    *,
    depth: int = 0,
    seen: frozenset[str] = frozenset(),
) -> bool:
    """Return True if Lean expression is trivially `True` / tautological.

    Syntactic (deliberately conservative toward flagging) detection of the
    common `kani#5238` disguises: `True`, `∀ _, True`, `let _ := m; True`,
    `x = x`, `Eq x x`, `HEq x x`, `P ↔ P`, `(True : Prop)`, `id True`,
    `(fun _ => True) x`, `¬ False`, `¬¬True`, `P → P`, `False → P`,
    `P ∨ ¬ P`, `∃ x, x = e`, `if c then True else True`, `match` with
    all-`True` arms, and local aliases of any of these.
    """
    if depth > 16:
        return False
    rec = lambda e: _is_trivial_lean_expr(  # noqa: E731
        e, decl_bodies, depth=depth + 1, seen=seen
    )
    s = _strip_binders_and_lets(expr)
    if not s:
        return False
    if s in ("True", "_root_.True", "True.intro", "trivial"):
        return True
    # `∃ x, x = e` / `∃ x, e = x` / `∃ x, True`.
    ex_m = re.match(r"^(?:∃!?|exists(?![A-Za-z0-9_']))", s)
    if ex_m:
        comma = _find_top_level_token(s, ",")
        if comma != -1:
            bound = _binder_names(s[ex_m.end() : comma])
            body = s[comma + 1 :].strip()
            if rec(body):
                return True
            eq_parts = _split_top_level_op(_strip_outer_parens(body), "=")
            if len(eq_parts) == 2:
                lhs = _normalize_ws(eq_parts[0])
                rhs = _normalize_ws(eq_parts[1])
                for var, other in ((lhs, rhs), (rhs, lhs)):
                    if var in bound and not re.search(
                        rf"{_LEAN_NB}{re.escape(var)}{_LEAN_NA}", other
                    ):
                        return True
        return False
    # Type ascription `(e : T)`.
    colon = _top_level_colon(s)
    if colon != -1:
        return rec(s[:colon])
    # `if c then A else B` with both branches trivial.
    if re.match(r"^if(?![A-Za-z0-9_'])", s):
        then_i = _find_top_level_token(s, " then ")
        else_i = _find_top_level_token(s, " else ")
        if then_i != -1 and else_i > then_i:
            return rec(s[then_i + 6 : else_i]) and rec(s[else_i + 6 :])
        return False
    # `match ... with | p => A | q => B` with every arm trivial.
    if re.match(r"^match(?![A-Za-z0-9_'])", s):
        with_i = _find_top_level_token(s, " with")
        if with_i != -1:
            rhss = _equation_rhss(s[with_i + 5 :])
            if rhss:
                return all(rec(r) for r in rhss)
        return False
    # Implication chains `P → Q`: trivial if some premise is `False`, the
    # conclusion is trivial, or some premise equals the conclusion.
    imp_parts = _split_top_level_op(s, "→")
    if len(imp_parts) == 1:
        imp_parts = _split_top_level_op(s, "->")
    if len(imp_parts) > 1:
        concl = _normalize_ws(imp_parts[-1])
        for p in imp_parts[:-1]:
            np_ = _normalize_ws(p)
            if np_ in ("False", "_root_.False") or np_ == concl:
                return True
        return rec(imp_parts[-1])
    # `P ↔ Q`: trivial if syntactically equal or both sides trivial.
    iff_parts = _split_top_level_op(s, "↔")
    if len(iff_parts) == 2:
        if _normalize_ws(iff_parts[0]) == _normalize_ws(iff_parts[1]):
            return True
        return rec(iff_parts[0]) and rec(iff_parts[1])
    # Conjunction `P ∧ Q`: trivial if every conjunct is trivial.
    conj_parts = _split_top_level_op(s, "∧")
    if len(conj_parts) == 1:
        conj_parts = _split_top_level_op(s, "/\\")
    if len(conj_parts) > 1:
        return all(rec(p) for p in conj_parts)
    # Disjunction `P ∨ Q`: trivial if any disjunct is trivial or the
    # disjunction contains an excluded-middle pair `P ∨ ¬ P`.
    disj_parts = _split_top_level_op(s, "∨")
    if len(disj_parts) == 1:
        disj_parts = _split_top_level_op(s, "\\/")
    if len(disj_parts) > 1:
        normed = {_normalize_ws(p) for p in disj_parts}
        for p in disj_parts:
            inner = _negation_inner(p)
            if inner is not None and _normalize_ws(inner) in normed:
                return True
        return any(rec(p) for p in disj_parts)
    # Negation: `¬ False`, `¬ ¬ P` with `P` trivial.
    inner = _negation_inner(s)
    if inner is not None:
        if _normalize_ws(inner) in ("False", "_root_.False"):
            return True
        inner2 = _negation_inner(inner)
        return inner2 is not None and rec(inner2)
    # Reflexive relations `x = x`, `x ≤ x`, `x ≥ x`, `x ≍ x`.
    for op in ("=", "≤", "≥", "≍"):
        rel_parts = _split_top_level_op(s, op)
        if len(rel_parts) == 2:
            lhs = _normalize_ws(rel_parts[0])
            rhs = _normalize_ws(rel_parts[1])
            if lhs and lhs == rhs:
                return True
    # Beta redex `(fun x => body) arg` with trivial body.
    if s.startswith("("):
        args = _split_top_level_args(s)
        if len(args) >= 2 and re.match(
            r"^\(\s*(?:fun(?![A-Za-z0-9_'])|λ)", args[0]
        ):
            return rec(args[0])
    # Prefix forms `Eq a a`, `HEq a a`, `Iff P Q`, `And P Q`, `Or P Q`,
    # `Not P`, `id P`, `Function.const _ P x`.
    args = _split_top_level_args(s)
    if args:
        head = args[0].removeprefix("_root_.").removeprefix("@")
        rest = args[1:]
        if head in ("Eq", "HEq") and len(rest) >= 2:
            if _normalize_ws(rest[-2]) == _normalize_ws(rest[-1]):
                return True
        if head in ("Eq.refl", "rfl", "HEq.refl", "Iff.rfl"):
            return True
        if head == "Iff" and len(rest) == 2:
            return _normalize_ws(rest[0]) == _normalize_ws(rest[1]) or (
                rec(rest[0]) and rec(rest[1])
            )
        if head == "And" and len(rest) == 2:
            return rec(rest[0]) and rec(rest[1])
        if head == "Or" and len(rest) == 2:
            return rec(rest[0]) or rec(rest[1])
        if head in ("id", "Function.id") and len(rest) == 1:
            return rec(rest[0])
        if head == "Function.const" and len(rest) >= 2:
            return rec(rest[1])
    # Follow local alias definitions (e.g., `def triv := True`).
    head_m = re.match(_LEAN_NAME, s)
    if head_m:
        head = head_m.group(0)
        if head.startswith("_root_."):
            head = head[len("_root_.") :]
        if head in decl_bodies and head not in seen:
            return _is_trivial_lean_expr(
                decl_bodies[head],
                decl_bodies,
                depth=depth + 1,
                seen=seen | {head},
            )
    return False


def _extract_param_names_from_sig(sig: str) -> list[tuple[str, str]]:
    """Extract `(param_name, param_type)` pairs from a Lean def signature."""
    # Stop before the return-type colon at bracket depth 0.
    depth = 0
    colon_pos = -1
    for i, ch in enumerate(sig):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩" and depth > 0:
            depth -= 1
        elif depth == 0 and ch == ":":
            colon_pos = i
            break
    param_region = sig[:colon_pos] if colon_pos != -1 else sig
    params: list[tuple[str, str]] = []
    i = 0
    n = len(param_region)
    while i < n:
        if param_region[i] in "({[⦃":
            open_ch = param_region[i]
            close_ch = {")": "(", "}": "{", "]": "[", "⦄": "⦃"}
            matching = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}[open_ch]
            depth = 1
            j = i + 1
            while j < n and depth > 0:
                if param_region[j] == open_ch:
                    depth += 1
                elif param_region[j] == matching:
                    depth -= 1
                j += 1
            inner = param_region[i + 1 : j - 1].strip()
            if ":" in inner:
                names_part, ty_part = inner.split(":", 1)
                ty_clean = ty_part.strip()
                for nm in names_part.split():
                    if re.fullmatch(_LEAN_ATOM, nm):
                        params.append((nm, ty_clean))
            else:
                for nm in inner.split():
                    if re.fullmatch(_LEAN_ATOM, nm):
                        params.append((nm, ""))
            i = j
            _ = close_ch
        elif param_region[i].isalpha() or param_region[i] == "_":
            j = i + 1
            while j < n and (
                param_region[j].isalnum() or param_region[j] in "_'"
            ):
                j += 1
            params.append((param_region[i:j], ""))
            i = j
        else:
            i += 1
    return params


def _extract_lambda_params_and_body(
    expr: str,
) -> tuple[list[tuple[str, str]], str]:
    """Extract leading `fun`/`λ` parameter list and remaining body."""
    s = _strip_outer_parens(expr)
    params: list[tuple[str, str]] = []
    while re.match(r"^(?:fun\b|λ(?![A-Za-z0-9_']))", s):
        idx = _find_top_level_token(s, "=>")
        arrow_len = 2
        if idx == -1:
            idx = _find_top_level_token(s, "↦")
            arrow_len = 1
        if idx == -1:
            break
        binder_str = re.sub(
            r"^(?:fun\b|λ(?![A-Za-z0-9_']))", "", s[:idx]
        ).strip()
        params.extend(_extract_param_names_from_sig(binder_str))
        s = _strip_outer_parens(s[idx + arrow_len :].strip())
    return params, s


def _strip_dead_lets_for_var(body: str, var: str) -> str:
    """Remove `let _ := <expr>;` and dead `let y := <expr>;` wrappers."""
    s = _strip_outer_parens(body)
    while re.match(r"^let\b", s):
        semi = _find_top_level_token(s, ";")
        sep_len = 1
        if semi == -1:
            in_m = re.search(r"\bin\b", s)
            if in_m:
                semi = in_m.start()
                sep_len = in_m.end() - in_m.start()
            else:
                nl = s.find("\n")
                if nl == -1:
                    break
                semi = nl
                sep_len = 1
        hdr = s[3:semi].strip()
        cont = s[semi + sep_len :].strip()
        bind_m = re.match(rf"^({_LEAN_ATOM}){_LEAN_NA}", hdr)
        if not bind_m:
            break
        bname = bind_m.group(1)
        if bname == "_" or bname.startswith("_"):
            s = cont
            continue
        # If the let-bound name is never referenced in continuation, drop it.
        if not re.search(
            rf"{_LEAN_NB}{re.escape(bname)}{_LEAN_NA}", cont
        ):
            s = cont
            continue
        # If `let alias := var; cont`, keep both so real use via alias counts.
        break
    return s


def _formula_atoms(expr: str, depth: int = 0) -> list[str]:
    """Split a formula into atoms at top-level `∧ ∨ → ↔ ¬` connectives."""
    s = _strip_binders_and_lets(expr)
    if depth > 24 or not s:
        return [s] if s else []
    for op_pair in (("∧", "/\\"), ("∨", "\\/"), ("↔", None), ("→", "->")):
        parts = _split_top_level_op(s, op_pair[0])
        if len(parts) == 1 and op_pair[1] is not None:
            parts = _split_top_level_op(s, op_pair[1])
        if len(parts) > 1:
            out: list[str] = []
            for p in parts:
                out.extend(_formula_atoms(p, depth + 1))
            return out
    m = re.match(r"^(?:¬|Not(?![A-Za-z0-9_']))\s*", s)
    if m:
        return _formula_atoms(s[m.end() :], depth + 1)
    return [s]


def _var_used_meaningfully(var: str, body: str, decl_bodies: dict[str, str]) -> bool:
    """Return True if `var` is used non-trivially in `body` (not `v = v`).

    The conjunct mentioning `var` must be non-trivial AND some atomic
    subformula mentioning `var` must be non-trivial, so `ret = r ∨ m' = m'`
    or `ret = r ∧ (HEq m' m' ∨ False)` never count as using `m'`.
    """
    if var == "_" or var.startswith("_"):
        return False
    cleaned = _strip_dead_lets_for_var(body, var)
    var_re = re.compile(rf"{_LEAN_NB}{re.escape(var)}{_LEAN_NA}")
    if not var_re.search(cleaned):
        return False
    conj_parts = _split_top_level_op(_strip_binders_and_lets(cleaned), "∧")
    if len(conj_parts) == 1:
        conj_parts = _split_top_level_op(_strip_binders_and_lets(cleaned), "/\\")
    for part in conj_parts:
        if not var_re.search(part):
            continue
        if _is_trivial_lean_expr(part, decl_bodies):
            continue
        for atom in _formula_atoms(part):
            if var_re.search(atom) and not _is_trivial_lean_expr(
                atom, decl_bodies
            ):
                return True
    return False


def _has_top_level_frame_anchor(body: str) -> bool:
    """Whether some top-level conjunct of `body` IS an ambient-frame anchor
    application (not merely a mention under `∨` / `→` / `¬`)."""
    s = _strip_binders_and_lets(body)
    conj = _split_top_level_op(s, "∧")
    for part in conj:
        p = _strip_outer_parens(part)
        m = AMBIENT_FRAME_ANCHOR_RE.match(p.removeprefix("_root_."))
        if m and len(_split_top_level_args(p)) > 1:
            return True
    return False


def _postcondition_ignores_ambient_memory(
    params: list[tuple[str, str]],
    body: str,
    decl_bodies: dict[str, str],
    *,
    unbound_arity: int = 0,
) -> tuple[bool, str]:
    """Detect `veil#226` ambient-memory blindness in a stateful postcondition.

    The post-memory is the LAST parameter (the post type ends in
    `Memory → Prop`), never merely the last `Memory`-annotated one: in
    `def post (a) (m₀ : Memory) : Value → Memory → Prop := fun r _ => ...`
    the ignored `_` is the post-memory, not `m₀`.
    """
    if _has_top_level_frame_anchor(body):
        return False, ""
    if unbound_arity > 0:
        return (
            True,
            f"stateful postcondition leaves {unbound_arity} trailing "
            "parameter(s) point-free, so its post-memory use cannot be audited",
        )
    if not params:
        # Point-free alias: follow local def if it's a single identifier.
        norm = _normalize_ws(body)
        if norm.startswith("_root_."):
            norm = norm[len("_root_.") :]
        if norm in decl_bodies:
            sub_params, sub_body = _extract_lambda_params_and_body(
                decl_bodies[norm]
            )
            if sub_params:
                return _postcondition_ignores_ambient_memory(
                    sub_params, sub_body, decl_bodies
                )
        if MEMORY_PROJECTION_RE.search(body):
            return False, ""
        return (
            True,
            "stateful postcondition has no memory parameters and references no "
            "ambient memory projection",
        )
    has_mem_type = any(re.search(r"\bMemory\b", ty) for _, ty in params)
    if len(params) < 4 and not has_mem_type:
        # Fewer than 4 params with no `Memory` annotation: return-value-only!
        if MEMORY_PROJECTION_RE.search(body):
            return False, ""
        return (
            True,
            f"stateful postcondition has return-value-only arity ({len(params)} "
            f"params, no `Memory` parameter)",
        )
    post_mem_name, post_mem_ty = params[-1]
    if post_mem_ty and not re.search(r"\bMemory\b", post_mem_ty):
        return (
            True,
            f"stateful postcondition's last parameter `{post_mem_name}` has "
            f"type `{post_mem_ty}`, not the post-`Memory`",
        )
    if not _var_used_meaningfully(post_mem_name, body, decl_bodies):
        return (
            True,
            f"stateful postcondition ignores post-memory parameter "
            f"`{post_mem_name}`",
        )
    return False, ""


def _arrow_arity(sig_type: str) -> int:
    """Number of top-level `→` binders remaining in a declaration type."""
    t = _equation_head(sig_type)
    parts = _split_top_level_op(t, "→")
    if len(parts) == 1:
        parts = _split_top_level_op(t, "->")
    return len(parts) - 1


def _signature_type(sig: str) -> str:
    """Return the text after the first depth-0 `:` of a signature, or ``."""
    depth = 0
    for i, ch in enumerate(sig):
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄" and depth > 0:
            depth -= 1
        elif depth == 0 and ch == ":" and not sig.startswith(":=", i):
            return sig[i + 1 :].strip()
    return ""


def _is_theorem_like(d: _LeanDeclInfo) -> bool:
    """Theorems whose statement is their type (not `theorem t : Prop := s`)."""
    if d.kind not in ("theorem", "lemma"):
        return False
    return _normalize_ws(_equation_head(_signature_type(d.signature))) != "Prop"


def _equation_head(sig_type: str) -> str:
    """Strip equation-compiler alternatives (`| pats => rhs`) from a type."""
    idx = _find_top_level_token(sig_type, "|")
    return sig_type if idx == -1 else sig_type[:idx]


def _equation_rhss(sig: str) -> list[str] | None:
    """Return the right-hand sides of `def f : T | pats => rhs | ...`."""
    idx = _find_top_level_token(sig, "|")
    if idx == -1:
        return None
    alts = _split_top_level_op(sig[idx + 1 :], "|")
    rhss: list[str] = []
    for alt in alts:
        arrow = _find_top_level_token(alt, "=>")
        if arrow == -1:
            return None
        rhss.append(alt[arrow + 2 :].strip())
    return rhss


def _decl_statement(d: _LeanDeclInfo) -> str | None:
    """The proposition a declaration denotes (type for theorems, else body)."""
    if _is_theorem_like(d):
        return _signature_type(d.signature)
    return d.body or None


def _decl_dependency_text(d: _LeanDeclInfo) -> str:
    """Text whose identifiers a declaration's meaning depends on.

    A theorem's meaning is its statement only: clause symbols mentioned only
    inside its proof are dropped from the obligation it states.
    """
    if _is_theorem_like(d):
        return d.signature
    return d.signature + " " + d.body


def _inductive_ctor_trivial(ctor: str) -> bool:
    """Whether an inductive-predicate constructor proves its predicate at
    every index without premises (`| intro`, `| intro {i a} : P i a`)."""
    c = ctor.strip()
    if not c:
        return False
    colon = _top_level_colon(c)
    head = c if colon == -1 else c[:colon]
    if re.search(r"[(\[⦃]", head):
        return False
    if colon == -1:
        return True
    ty = c[colon + 1 :].strip()
    if re.search(r"→|->|∀|forall", ty):
        return False
    implicit: set[str] = set()
    for grp in re.findall(r"\{([^{}]*)\}", head):
        implicit |= _binder_names(grp)
    args = _split_top_level_args(ty)[1:]
    seen: set[str] = set()
    for arg in args:
        if arg == "_":
            continue
        if arg not in implicit or arg in seen:
            return False
        seen.add(arg)
    return True


def _clause_decl_trivial(
    d: _LeanDeclInfo, decl_bodies: dict[str, str]
) -> tuple[bool, str]:
    """Return `(trivial, why)` for a clause declaration, failing closed."""
    if _is_theorem_like(d):
        stmt = _signature_type(d.signature)
        if not stmt:
            return True, "theorem clause has no statement"
        return _is_trivial_lean_expr(stmt, decl_bodies), "statement"
    if d.kind in ("def", "abbrev", "theorem", "lemma", "instance"):
        if d.body:
            return _is_trivial_lean_expr(d.body, decl_bodies), "body"
        rhss = _equation_rhss(d.signature)
        if rhss is None:
            return True, "clause has no inspectable `:=` body or equations"
        return (
            bool(rhss)
            and all(_is_trivial_lean_expr(r, decl_bodies) for r in rhss),
            "equations",
        )
    if d.kind == "inductive":
        idx = _find_top_level_token(d.signature, "|")
        if idx == -1:
            # No constructors: uninhabited (False-like), which is not a
            # trivially-true weakening.
            return False, "inductive"
        for ctor in _split_top_level_op(d.signature[idx + 1 :], "|"):
            if _inductive_ctor_trivial(ctor):
                return True, "premise-free, index-unconstrained constructor"
        return False, "inductive"
    if d.kind == "structure":
        rest = d.signature
        where_m = re.search(rf"{_LEAN_NB}where{_LEAN_NA}", rest)
        fields = rest[where_m.end() :].strip() if where_m else ""
        if not fields or re.fullmatch(rf"{_LEAN_ATOM}\s*::", fields):
            return True, "field-free structure"
        return False, "structure"
    return True, f"unsupported clause declaration kind {d.kind!r}"


_BINDER_CUT_RE = re.compile(r"[∈∉⊆⊂<>≤≥≠]")


def _binder_names(region: str) -> set[str]:
    """Binder names introduced by a binder region (`(x y : T) z ⟨a, b⟩`)."""
    cut = _BINDER_CUT_RE.search(region)
    if cut:
        region = region[: cut.start()]
    names: set[str] = set()
    for name, _ty in _extract_param_names_from_sig(region):
        names.add(name)
    return names


_FUN_BINDER_RE = re.compile(
    rf"{_LEAN_NB}(?:fun|λ){_LEAN_NA}((?:(?!=>|↦).)*?)(?:=>|↦)", re.S
)
_QUANT_BINDER_RE = re.compile(
    rf"(?:{_LEAN_NB}(?:forall|exists){_LEAN_NA}|∀|∃!?|Σ'?|Π|∏|∑)([^,]*?),", re.S
)
_LET_BINDER_RE = re.compile(
    rf"{_LEAN_NB}(?:let(?:[ \t]+rec)?|have|obtain|show){_LEAN_NA}"
    r"((?:(?!:=|\n).)*)"
)
_MATCH_ARM_RE = re.compile(r"\|([^|\n]*?)(?:=>|↦)")
_BRACKET_BINDER_RE = re.compile(
    rf"[(\{{⦃\[]\s*((?:{_LEAN_ATOM}\s+)*{_LEAN_ATOM})\s*:(?!=)"
)
_WHERE_RE = re.compile(rf"{_LEAN_NB}where{_LEAN_NA}")


def _binder_shadow_hits(code: str, names: set[str]) -> set[str]:
    """Return which `names` are (re)bound as local binders anywhere in `code`.

    A local `∀ (loop_inv : Prop)`, `fun loop_inv => ...`, `let loop_inv :=
    True`, match-arm pattern, or `where loop_inv := True` makes a clause
    symbol token refer to a local instead of the checked clause declaration.
    """
    if not names:
        return set()
    hits: set[str] = set()
    for m in _FUN_BINDER_RE.finditer(code):
        hits |= _binder_names(m.group(1)) & names
    for m in _QUANT_BINDER_RE.finditer(code):
        hits |= _binder_names(m.group(1)) & names
    for m in _LET_BINDER_RE.finditer(code):
        region = m.group(1)
        colon = -1
        depth = 0
        for i, ch in enumerate(region):
            if ch in "([{⟨⦃":
                depth += 1
            elif ch in ")]}⟩⦄" and depth > 0:
                depth -= 1
            elif depth == 0 and ch == ":":
                colon = i
                break
        hits |= _binder_names(region if colon == -1 else region[:colon]) & names
    for m in _MATCH_ARM_RE.finditer(code):
        hits |= _binder_names(m.group(1)) & names
    for m in _BRACKET_BINDER_RE.finditer(code):
        hits |= set(m.group(1).split()) & names
    for m in _WHERE_RE.finditer(code):
        tail = code[m.end() :]
        nxt = _COMMAND_START_RE.search(tail)
        block = tail[: nxt.start()] if nxt else tail
        for line in block.split("\n"):
            lm = re.match(rf"\s*({_LEAN_ATOM})", line)
            if lm and lm.group(1) in names:
                hits.add(lm.group(1))
    return hits


def _compute_decl_reachability(
    decls: list[_LeanDeclInfo], root_names: Sequence[str]
) -> set[str]:
    """Compute transitive set of declaration names referenced from roots.

    Only the text a declaration's meaning depends on is followed (a theorem's
    statement, not its proof), and an identifier resolves to EVERY
    declaration it could name (exact, namespace-relative, or same final
    component), so reachability over-approximates Lean name resolution.
    """
    by_full: dict[str, _LeanDeclInfo] = {d.name: d for d in decls}
    by_last: dict[str, list[str]] = {}
    for d in decls:
        by_last.setdefault(d.name.rsplit(".", 1)[-1], []).append(d.name)

    visited: set[str] = set()
    stack: list[str] = [r for r in root_names if r in by_full]
    while stack:
        cur = stack.pop()
        if cur in visited:
            continue
        visited.add(cur)
        info = by_full[cur]
        tokens = set(_IDENT_TOKEN_RE.findall(_decl_dependency_text(info)))
        for tok in tokens:
            clean = tok[len("_root_.") :] if tok.startswith("_root_.") else tok
            if "." in clean:
                # Qualified name (or `x.field` projection): only declarations
                # whose full name ends with the whole dotted token.
                cands = [
                    n for n in by_full if n == clean or n.endswith("." + clean)
                ]
            else:
                cands = by_last.get(clean, [])
            for cand in cands:
                if cand not in visited:
                    stack.append(cand)
    return visited


def _resolve_decl_for_symbol(
    sym: str, decls: list[_LeanDeclInfo]
) -> list[_LeanDeclInfo]:
    """Return EVERY declaration a Lean symbol could resolve to.

    Exact matches are not preferred: `LoopAccum.inv` and a shadowing
    `LoopAccum.Inner.inv` (or any other declaration sharing the final name
    component) are all returned, so callers fail closed on ambiguity.
    """
    last = sym.rsplit(".", 1)[-1]
    return [
        d
        for d in decls
        if d.name == sym
        or d.name.endswith("." + sym)
        or d.name.rsplit(".", 1)[-1] == last
    ]


def check_dropped_contracts(metadata_path: Path) -> DroppedContractsReport:
    """Audit declared vs lowered contract clauses (`kani#5238`, `veil#226`).

    Fails closed on strict JSON violations, symlinks, path escapes, dropped or
    unanchored clauses, clauses hidden in comments/strings, dead `private`
    clauses unreachable from the exported claim, clauses collapsed to `True` /
    tautologies, and stateful items ignoring ambient `Memory`.
    """
    try:
        data = load_strict_json_object(
            metadata_path, "dropped-contract metadata"
        )
    except RuntimeError as exc:
        return DroppedContractsReport(
            passed=False,
            infrastructure_error=True,
            classification="dropped_contracts_error",
            items_checked=0,
            clauses_checked=0,
            findings=(
                DroppedContractFinding(
                    code="invalid_metadata",
                    item="",
                    clause_id=None,
                    detail=str(exc),
                ),
            ),
            detail=str(exc),
        )

    def infra_fail(code: str, msg: str, item: str = "") -> DroppedContractsReport:
        return DroppedContractsReport(
            passed=False,
            infrastructure_error=True,
            classification="dropped_contracts_error",
            items_checked=0,
            clauses_checked=0,
            findings=(
                DroppedContractFinding(
                    code=code, item=item, clause_id=None, detail=msg
                ),
            ),
            detail=msg,
        )

    unknown_root = set(data) - CONTRACT_METADATA_ROOT_KEYS
    if unknown_root:
        return infra_fail(
            "invalid_metadata",
            f"unknown root keys in contract metadata: {sorted(unknown_root)}",
        )
    if not is_exact_int(data.get("schema_version"), 1):
        return infra_fail(
            "invalid_metadata",
            f"contract metadata schema_version must be 1, got "
            f"{data.get('schema_version')!r}",
        )
    raw_items = data.get("items")
    if not isinstance(raw_items, list) or not raw_items:
        return infra_fail(
            "invalid_metadata", "contract metadata `items` must be non-empty"
        )

    meta_dir = _abs_path(metadata_path).parent
    raw_root = data.get("obligation_root", ".")
    if not isinstance(raw_root, str) or not raw_root:
        return infra_fail(
            "invalid_metadata",
            f"invalid `obligation_root`: {raw_root!r}",
        )
    root_path = Path(raw_root)
    if root_path.is_absolute():
        ob_root = root_path
    else:
        if ".." in root_path.parts:
            return infra_fail(
                "invalid_obligation_root",
                f"obligation_root must not escape metadata dir: {raw_root!r}",
            )
        try:
            ob_root = (
                meta_dir
                if raw_root == "."
                else _walk_without_symlinks(
                    meta_dir, root_path, "obligation_root"
                )
            )
        except RuntimeError as exc:
            return infra_fail("invalid_obligation_root", str(exc))
    if ob_root.is_symlink() or not ob_root.is_dir():
        return infra_fail(
            "invalid_obligation_root",
            f"obligation_root must be a regular non-symlink dir: {ob_root}",
        )
    ob_root_real = ob_root.resolve(strict=True)

    findings: list[DroppedContractFinding] = []
    seen_items: set[str] = set()
    input_files: list[str] = []
    items_checked = 0
    clauses_checked = 0

    for idx, raw_item in enumerate(raw_items):
        if not isinstance(raw_item, dict):
            return infra_fail(
                "invalid_metadata",
                f"items[{idx}] must be a JSON object",
            )
        missing_keys = CONTRACT_ITEM_REQUIRED_KEYS - set(raw_item)
        if missing_keys:
            return infra_fail(
                "invalid_metadata",
                f"items[{idx}] missing required keys: {sorted(missing_keys)}",
            )
        extra_keys = set(raw_item) - (
            CONTRACT_ITEM_REQUIRED_KEYS | CONTRACT_ITEM_OPTIONAL_KEYS
        )
        if extra_keys:
            return infra_fail(
                "invalid_metadata",
                f"items[{idx}] has unknown keys: {sorted(extra_keys)}",
            )
        item_name = raw_item["item"]
        if (
            not isinstance(item_name, str)
            or not item_name.strip()
            or item_name != item_name.strip()
        ):
            return infra_fail(
                "invalid_metadata",
                f"items[{idx}].item must be a non-empty trimmed string",
            )
        if item_name in seen_items:
            return infra_fail(
                "duplicate_item",
                f"duplicate item in contract metadata: {item_name!r}",
                item=item_name,
            )
        seen_items.add(item_name)

        is_stateful = raw_item.get("is_stateful", False)
        mutates_memory = raw_item.get("mutates_memory", False)
        if type(is_stateful) is not bool or type(mutates_memory) is not bool:
            return infra_fail(
                "invalid_metadata",
                f"item {item_name!r}: is_stateful and mutates_memory must be "
                "booleans",
                item=item_name,
            )
        needs_ambient = is_stateful or mutates_memory

        claim_decl = raw_item.get("claim_decl")
        if claim_decl is None:
            # Without an explicit exported claim, every public declaration
            # would be a reachability root, so a dead public helper could keep
            # a dropped clause "reachable".
            return infra_fail(
                "invalid_metadata",
                f"item {item_name!r}: claim_decl is required",
                item=item_name,
            )
        if not is_lean_ident(claim_decl):
            return infra_fail(
                "invalid_metadata",
                f"item {item_name!r}: invalid claim_decl {claim_decl!r}",
                item=item_name,
            )
        ambient_frame_decl = raw_item.get("ambient_frame_decl")
        if ambient_frame_decl is not None and not is_lean_ident(
            ambient_frame_decl
        ):
            return infra_fail(
                "invalid_metadata",
                f"item {item_name!r}: invalid ambient_frame_decl "
                f"{ambient_frame_decl!r}",
                item=item_name,
            )
        post_expr_meta = raw_item.get("postcondition_expr")
        if post_expr_meta is not None and (
            not isinstance(post_expr_meta, str) or not post_expr_meta.strip()
        ):
            return infra_fail(
                "invalid_metadata",
                f"item {item_name!r}: invalid postcondition_expr",
                item=item_name,
            )

        ob_rel = raw_item["obligation_file"]
        if not isinstance(ob_rel, str) or not ob_rel:
            return infra_fail(
                "invalid_metadata",
                f"item {item_name!r}: invalid obligation_file {ob_rel!r}",
                item=item_name,
            )
        try:
            ob_path = _walk_without_symlinks(
                ob_root, Path(ob_rel), f"obligation_file for {item_name}"
            )
            ob_real = ob_path.resolve(strict=True)
            if not ob_real.is_relative_to(ob_root_real):
                raise RuntimeError(
                    f"obligation_file escapes obligation_root: {ob_rel}"
                )
            lean_raw = _read_regular_utf8(
                ob_path,
                f"obligation_file for {item_name}",
                exc_type=RuntimeError,
            )
        except (RuntimeError, OSError) as exc:
            return infra_fail(
                "invalid_obligation_file", str(exc), item=item_name
            )

        stripped_lean, strip_err = _strip_lean_comments(
            lean_raw, allow_strings=True, keep_guillemets=True
        )
        if stripped_lean is None:
            return infra_fail(
                "malformed_obligation_lean",
                f"item {item_name!r}: cannot parse {ob_rel}: {strip_err}",
                item=item_name,
            )
        stripped_lean = _normalize_guillemets(stripped_lean)
        input_files.append(str(ob_real))

        raw_declared = raw_item["declared_clauses"]
        raw_lowered = raw_item["lowered_clauses"]
        if not isinstance(raw_declared, list) or not raw_declared:
            return infra_fail(
                "invalid_metadata",
                f"item {item_name!r}: declared_clauses must be a non-empty list",
                item=item_name,
            )
        if not isinstance(raw_lowered, list):
            return infra_fail(
                "invalid_metadata",
                f"item {item_name!r}: lowered_clauses must be a list",
                item=item_name,
            )

        declared_map: dict[str, dict[str, Any]] = {}
        for c_idx, c_entry in enumerate(raw_declared):
            if not isinstance(c_entry, dict):
                return infra_fail(
                    "invalid_metadata",
                    f"item {item_name!r}: declared_clauses[{c_idx}] must be an "
                    "object",
                    item=item_name,
                )
            extra_c = set(c_entry) - CONTRACT_CLAUSE_ALLOWED_KEYS
            if extra_c:
                return infra_fail(
                    "invalid_metadata",
                    f"item {item_name!r}: unknown clause keys {sorted(extra_c)}",
                    item=item_name,
                )
            cid = c_entry.get("id")
            ckind = c_entry.get("kind")
            if (
                not isinstance(cid, str)
                or not cid.strip()
                or cid != cid.strip()
            ):
                return infra_fail(
                    "invalid_clause",
                    f"item {item_name!r}: declared_clauses[{c_idx}].id must be "
                    "a non-empty trimmed string",
                    item=item_name,
                )
            if cid in declared_map:
                return infra_fail(
                    "duplicate_clause_id",
                    f"item {item_name!r}: duplicate declared clause id {cid!r}",
                    item=item_name,
                )
            if ckind not in CONTRACT_CLAUSE_KINDS:
                return infra_fail(
                    "invalid_clause",
                    f"item {item_name!r}: clause {cid!r} has invalid kind "
                    f"{ckind!r}",
                    item=item_name,
                )
            lsym = c_entry.get("lean_symbol", cid)
            if not is_lean_ident(lsym):
                return infra_fail(
                    "invalid_clause",
                    f"item {item_name!r}: clause {cid!r} has invalid "
                    f"lean_symbol {lsym!r}",
                    item=item_name,
                )
            cexpr = c_entry.get("expr")
            if cexpr is not None and (
                not isinstance(cexpr, str) or not cexpr.strip()
            ):
                return infra_fail(
                    "invalid_clause",
                    f"item {item_name!r}: clause {cid!r} has invalid expr",
                    item=item_name,
                )
            declared_map[cid] = {
                "id": cid,
                "kind": ckind,
                "lean_symbol": lsym,
                "expr": cexpr,
            }

        lowered_map: dict[str, dict[str, Any]] = {}
        for c_idx, c_entry in enumerate(raw_lowered):
            if not isinstance(c_entry, dict):
                return infra_fail(
                    "invalid_metadata",
                    f"item {item_name!r}: lowered_clauses[{c_idx}] must be an "
                    "object",
                    item=item_name,
                )
            extra_c = set(c_entry) - CONTRACT_CLAUSE_ALLOWED_KEYS
            if extra_c:
                return infra_fail(
                    "invalid_metadata",
                    f"item {item_name!r}: unknown lowered clause keys "
                    f"{sorted(extra_c)}",
                    item=item_name,
                )
            cid = c_entry.get("id")
            if (
                not isinstance(cid, str)
                or not cid.strip()
                or cid != cid.strip()
            ):
                return infra_fail(
                    "invalid_clause",
                    f"item {item_name!r}: lowered_clauses[{c_idx}].id must be "
                    "a non-empty trimmed string",
                    item=item_name,
                )
            if cid in lowered_map:
                return infra_fail(
                    "duplicate_clause_id",
                    f"item {item_name!r}: duplicate lowered clause id {cid!r}",
                    item=item_name,
                )
            ckind = c_entry.get("kind")
            if ckind is not None and ckind not in CONTRACT_CLAUSE_KINDS:
                return infra_fail(
                    "invalid_clause",
                    f"item {item_name!r}: lowered clause {cid!r} has invalid "
                    f"kind {ckind!r}",
                    item=item_name,
                )
            lsym = c_entry.get("lean_symbol")
            if lsym is not None and not is_lean_ident(lsym):
                return infra_fail(
                    "invalid_clause",
                    f"item {item_name!r}: lowered clause {cid!r} has invalid "
                    f"lean_symbol {lsym!r}",
                    item=item_name,
                )
            cexpr = c_entry.get("expr")
            if cexpr is not None and (
                not isinstance(cexpr, str) or not cexpr.strip()
            ):
                return infra_fail(
                    "invalid_clause",
                    f"item {item_name!r}: lowered clause {cid!r} has invalid "
                    "expr",
                    item=item_name,
                )
            lowered_map[cid] = {
                "id": cid,
                "kind": ckind,
                "lean_symbol": lsym,
                "expr": cexpr,
            }

        items_checked += 1

        def add(code: str, detail: str, clause_id: str | None = None) -> None:
            findings.append(
                DroppedContractFinding(
                    code=code,
                    item=item_name,
                    clause_id=clause_id,
                    detail=detail,
                )
            )

        # Reject forbidden soundness-weakening tokens in the Lean obligation.
        bad_tok = OBLIGATION_FORBIDDEN_TOKENS_RE.search(stripped_lean)
        if bad_tok:
            add(
                "forbidden_obligation_token",
                f"obligation file {ob_rel} contains forbidden token "
                f"`{bad_tok.group(1)}`",
            )
        # Reject metaprogramming / aliasing commands that can redefine what a
        # clause symbol token means (`notation`, `macro`, `renaming`, ...).
        meta_tok = OBLIGATION_META_TOKENS_RE.search(stripped_lean)
        if meta_tok:
            add(
                "forbidden_obligation_token",
                f"obligation file {ob_rel} contains metaprogramming/aliasing "
                f"command `{meta_tok.group(1)}`",
            )
        # Every declaration/namespace command must start its own line, or the
        # namespace and declaration tracking below would be desynchronized.
        for violation in _layout_violations(stripped_lean):
            add(
                "ambiguous_command_layout",
                f"command keyword {violation} in {ob_rel} does not start "
                "its own line",
            )

        decls, dup_decls = _extract_lean_declarations(stripped_lean)
        for dup in dup_decls:
            add(
                "shadowed_lean_decl",
                f"duplicate/shadowed Lean declaration `{dup}` in {ob_rel}",
            )
        decl_bodies: dict[str, str] = {}
        for d in decls:
            if d.body:
                decl_bodies[d.name] = d.body
                if d.short_name not in decl_bodies:
                    decl_bodies[d.short_name] = d.body

        ident_tokens = set(_IDENT_TOKEN_RE.findall(stripped_lean))
        ident_tokens |= {
            t[len("_root_.") :]
            for t in list(ident_tokens)
            if t.startswith("_root_.")
        }

        # Local binders named like a clause symbol make the symbol token
        # refer to the local, not the checked clause declaration.
        clause_last_names = {
            c["lean_symbol"].rsplit(".", 1)[-1] for c in declared_map.values()
        }
        for shadow in sorted(_binder_shadow_hits(stripped_lean, clause_last_names)):
            add(
                "shadowed_lean_decl",
                f"clause symbol `{shadow}` is rebound as a local binder in "
                f"{ob_rel}",
            )

        # Resolve the exported root claim declaration.
        root_decls: list[_LeanDeclInfo] = []
        matched_roots = _resolve_decl_for_symbol(claim_decl, decls)
        if not matched_roots:
            add(
                "missing_claim_decl",
                f"declared claim_decl `{claim_decl}` not found in {ob_rel}",
            )
        elif len(matched_roots) > 1:
            add(
                "shadowed_lean_decl",
                f"claim_decl `{claim_decl}` resolves ambiguously to "
                f"{[d.name for d in matched_roots]}",
            )
        else:
            rd = matched_roots[0]
            if rd.is_private:
                add(
                    "private_claim_decl",
                    f"claim_decl `{rd.name}` must not be private",
                )
            elif rd.kind not in ("theorem", "lemma", "def", "abbrev"):
                add(
                    "missing_claim_decl",
                    f"claim_decl `{rd.name}` is a {rd.kind}, not a "
                    "theorem/definition",
                )
            else:
                root_decls.append(rd)
                stmt = _decl_statement(rd)
                if stmt is None or _is_trivial_lean_expr(stmt, decl_bodies):
                    add(
                        "kani5238_trivial_claim",
                        f"claim_decl `{rd.name}` states a trivially-true "
                        "(or empty) obligation, so every clause it mentions "
                        "is dropped",
                    )

        reachable = _compute_decl_reachability(
            decls, [rd.name for rd in root_decls]
        )

        # Check every declared clause against lowered manifest and Lean file.
        has_valid_ambient_clause = False
        for cid, decl_c in declared_map.items():
            clauses_checked += 1
            ckind = decl_c["kind"]
            lsym = decl_c["lean_symbol"]
            lowered_c = lowered_map.get(cid)
            if lowered_c is None:
                findings.append(
                    DroppedContractFinding(
                        code="kani5238_dropped_clause",
                        item=item_name,
                        clause_id=cid,
                        detail=(
                            f"declared {ckind} clause `{cid}` is missing from "
                            "lowered_clauses"
                        ),
                    )
                )
                continue
            if lowered_c["kind"] is not None and lowered_c["kind"] != ckind:
                findings.append(
                    DroppedContractFinding(
                        code="kani5238_clause_kind_mismatch",
                        item=item_name,
                        clause_id=cid,
                        detail=(
                            f"clause `{cid}` kind changed from {ckind!r} to "
                            f"{lowered_c['kind']!r}"
                        ),
                    )
                )
            if (
                lowered_c["lean_symbol"] is not None
                and lowered_c["lean_symbol"] != lsym
            ):
                findings.append(
                    DroppedContractFinding(
                        code="kani5238_clause_symbol_mismatch",
                        item=item_name,
                        clause_id=cid,
                        detail=(
                            f"clause `{cid}` lean_symbol changed from {lsym!r} "
                            f"to {lowered_c['lean_symbol']!r}"
                        ),
                    )
                )

            # Check metadata expressions for triviality.
            clause_ok = True
            for src_label, expr_str in (
                ("declared", decl_c["expr"]),
                ("lowered", lowered_c["expr"]),
            ):
                if expr_str is None:
                    continue
                e_stripped, e_err = _strip_lean_comments(
                    expr_str, allow_strings=True
                )
                if e_stripped is None:
                    findings.append(
                        DroppedContractFinding(
                            code="malformed_clause_expr",
                            item=item_name,
                            clause_id=cid,
                            detail=(
                                f"{src_label} expr for `{cid}` failed parse: "
                                f"{e_err}"
                            ),
                        )
                    )
                    clause_ok = False
                elif _is_trivial_lean_expr(e_stripped, decl_bodies):
                    findings.append(
                        DroppedContractFinding(
                            code="kani5238_trivial_clause",
                            item=item_name,
                            clause_id=cid,
                            detail=(
                                f"{src_label} {ckind} clause `{cid}` is "
                                f"trivially weakened to True/tautology"
                            ),
                        )
                    )
                    clause_ok = False

            # Anchor check: symbol must appear in stripped Lean code (never
            # only inside comments or string literals).
            short_sym = lsym.rsplit(".", 1)[-1]
            anchored = (
                lsym in ident_tokens
                or any(t.endswith("." + lsym) for t in ident_tokens)
                or (
                    "." not in lsym
                    and any(t.endswith("." + short_sym) for t in ident_tokens)
                )
            )
            if not anchored:
                findings.append(
                    DroppedContractFinding(
                        code="kani5238_unanchored_clause",
                        item=item_name,
                        clause_id=cid,
                        detail=(
                            f"{ckind} clause `{cid}` (symbol `{lsym}`) is not "
                            f"anchored in stripped Lean obligation {ob_rel}"
                        ),
                    )
                )
                clause_ok = False
                continue

            matched_decls = _resolve_decl_for_symbol(lsym, decls)
            if len(matched_decls) > 1:
                findings.append(
                    DroppedContractFinding(
                        code="shadowed_lean_decl",
                        item=item_name,
                        clause_id=cid,
                        detail=(
                            f"clause `{cid}` symbol `{lsym}` resolves "
                            f"ambiguously to {[d.name for d in matched_decls]}"
                        ),
                    )
                )
                clause_ok = False
            elif len(matched_decls) == 1:
                md = matched_decls[0]
                if md.name not in reachable:
                    vis = "private " if md.is_private else ""
                    add(
                        "kani5238_dead_clause",
                        f"{vis}{ckind} declaration `{md.name}` is not "
                        "reachable from the exported claim's statement",
                        cid,
                    )
                    clause_ok = False
                trivial, why = _clause_decl_trivial(md, decl_bodies)
                if trivial:
                    add(
                        "kani5238_trivial_clause",
                        f"Lean declaration `{md.name}` for {ckind} clause "
                        f"`{cid}` collapses to True/tautology ({why})",
                        cid,
                    )
                    clause_ok = False
                # Stateful `veil#226` check on postcondition / ambient_frame.
                if needs_ambient and ckind in ("postcondition", "ambient_frame"):
                    sig_params = _extract_param_names_from_sig(md.signature)
                    lam_params, lam_body = _extract_lambda_params_and_body(
                        md.body
                    )
                    all_params = [*sig_params, *lam_params]
                    check_body = lam_body if lam_params else md.body
                    unbound = max(
                        0,
                        _arrow_arity(_signature_type(md.signature))
                        - len(lam_params),
                    )
                    if not md.body:
                        blind, blind_msg = (
                            True,
                            "stateful clause has no inspectable `:=` body",
                        )
                    else:
                        blind, blind_msg = _postcondition_ignores_ambient_memory(
                            all_params,
                            check_body,
                            decl_bodies,
                            unbound_arity=unbound,
                        )
                    if blind:
                        add(
                            "veil226_ambient_memory_ignored",
                            f"clause `{cid}` (`{md.name}`): {blind_msg}",
                            cid,
                        )
                        clause_ok = False
            else:
                # Anchored only as a token, never as a declaration in this
                # obligation file: its meaning cannot be audited.
                add(
                    "kani5238_unresolved_clause",
                    f"{ckind} clause `{cid}` symbol `{lsym}` is not declared "
                    f"in {ob_rel}, so it cannot be checked for weakening",
                    cid,
                )
                clause_ok = False

            # Also check metadata `expr` for ambient-memory blindness on
            # stateful postcondition / ambient_frame clauses.
            if needs_ambient and ckind in ("postcondition", "ambient_frame"):
                for expr_str in (decl_c["expr"], lowered_c["expr"]):
                    if expr_str is None:
                        continue
                    e_stripped, _ = _strip_lean_comments(
                        expr_str, allow_strings=True
                    )
                    if e_stripped is None:
                        continue
                    lam_params, lam_body = _extract_lambda_params_and_body(
                        e_stripped
                    )
                    blind, blind_msg = _postcondition_ignores_ambient_memory(
                        lam_params, lam_body, decl_bodies
                    )
                    if blind:
                        findings.append(
                            DroppedContractFinding(
                                code="veil226_ambient_memory_ignored",
                                item=item_name,
                                clause_id=cid,
                                detail=f"clause `{cid}` metadata expr: {blind_msg}",
                            )
                        )
                        clause_ok = False

            if ckind == "ambient_frame" and clause_ok:
                has_valid_ambient_clause = True

        # Check optional item-level `postcondition_expr` for `veil#226`.
        if needs_ambient and post_expr_meta is not None:
            p_stripped, p_err = _strip_lean_comments(
                post_expr_meta, allow_strings=True
            )
            if p_stripped is None:
                findings.append(
                    DroppedContractFinding(
                        code="malformed_clause_expr",
                        item=item_name,
                        clause_id=None,
                        detail=f"postcondition_expr failed parse: {p_err}",
                    )
                )
            else:
                if _is_trivial_lean_expr(p_stripped, decl_bodies):
                    findings.append(
                        DroppedContractFinding(
                            code="kani5238_trivial_clause",
                            item=item_name,
                            clause_id=None,
                            detail="item postcondition_expr collapses to True",
                        )
                    )
                lp, lb = _extract_lambda_params_and_body(p_stripped)
                blind, blind_msg = _postcondition_ignores_ambient_memory(
                    lp, lb, decl_bodies
                )
                if blind:
                    findings.append(
                        DroppedContractFinding(
                            code="veil226_ambient_memory_ignored",
                            item=item_name,
                            clause_id=None,
                            detail=f"postcondition_expr: {blind_msg}",
                        )
                    )

        # Stateful items MUST anchor an ambient-frame constraint or an explicit
        # `AmbientFrameNonVacuousExactOn` / `AmbientFrameExactOn` declaration.
        if needs_ambient and not has_valid_ambient_clause:
            has_exact_anchor = False
            if ambient_frame_decl is not None:
                af_decls = _resolve_decl_for_symbol(ambient_frame_decl, decls)
                if len(af_decls) == 1 and not af_decls[0].is_private:
                    af_text = af_decls[0].signature + " " + af_decls[0].body
                    if AMBIENT_FRAME_ANCHOR_RE.search(af_text) and not (
                        af_decls[0].body
                        and _is_trivial_lean_expr(af_decls[0].body, decl_bodies)
                    ):
                        has_exact_anchor = True
            else:
                for d in decls:
                    if not d.is_private and d.name in reachable:
                        if AMBIENT_FRAME_ANCHOR_RE.search(
                            d.signature + " " + d.body
                        ):
                            has_exact_anchor = True
                            break
            if not has_exact_anchor:
                findings.append(
                    DroppedContractFinding(
                        code="veil226_missing_ambient_frame",
                        item=item_name,
                        clause_id=None,
                        detail=(
                            f"stateful/memory-touching item `{item_name}` "
                            "lacks a valid lowered `ambient_frame` clause or "
                            "anchored `AmbientFrameNonVacuousExactOn` witness"
                        ),
                    )
                )

    if findings:
        return DroppedContractsReport(
            passed=False,
            infrastructure_error=False,
            classification="dropped_contracts_failed",
            items_checked=items_checked,
            clauses_checked=clauses_checked,
            findings=tuple(findings),
            detail=(
                f"{len(findings)} dropped-contract/ambient-frame violation(s): "
                f"{findings[0].code}: {findings[0].detail}"
            ),
            inputs=tuple(input_files),
        )
    return DroppedContractsReport(
        passed=True,
        infrastructure_error=False,
        classification="adequate",
        items_checked=items_checked,
        clauses_checked=clauses_checked,
        findings=(),
        detail=(
            f"all {clauses_checked} contract clause(s) across "
            f"{items_checked} item(s) verified anchored and non-vacuous"
        ),
        inputs=tuple(input_files),
    )


# ---------------------------------------------------------------------------
# `#4527` Suite / single-case orchestration
# ---------------------------------------------------------------------------


def _baseline_failures(
    proc: Any, receipt: dict[str, Any], scope_kind: Any
) -> list[str]:
    expected = CLEAN_VERIFIED_STATUS.get(scope_kind)
    if expected is None:
        return [f"unknown scope.kind {scope_kind!r}"]
    return validate_receipt_v3_envelope(
        receipt, returncode=proc.returncode, expected_status=expected
    )


def _check_json_out(json_out: Path, inputs: Sequence[Path]) -> None:
    """Refuse a `--json-out` path that would clobber an input or a non-report.

    Mirrors `_check_artifacts_dir`: the report must not overwrite (or be
    written through a symlink onto) any witness, metadata, obligation,
    request, suite, or Lean library input, and an existing file is only
    replaced if it already is a strict-JSON audit report.
    """
    if json_out.is_symlink():
        raise ValueError(f"--json-out must not be a symlink: {json_out}")
    out_real = Path(os.path.realpath(json_out))
    for raw in inputs:
        inp = Path(os.path.realpath(raw))
        if out_real == inp or out_real.is_relative_to(inp) and inp.is_dir():
            raise ValueError(f"--json-out {json_out} would overwrite input {raw}")
    if json_out.exists():
        if not json_out.is_file():
            raise ValueError(f"--json-out is not a regular file: {json_out}")
        try:
            prev = load_strict_json_object(json_out, "existing --json-out")
        except RuntimeError as exc:
            raise ValueError(
                f"refusing to replace non-report file {json_out}: {exc}"
            ) from exc
        if not is_exact_int(prev.get("schema_version"), SCHEMA_VERSION) or not (
            "gates" in prev or "cases" in prev
        ):
            raise ValueError(
                f"refusing to replace existing non-audit-report file {json_out}"
            )


def _check_artifacts_dir(case_art: Path, inputs: Sequence[Path]) -> None:
    """Refuse artifact directories that hold inputs or unrelated files.

    The case directory is recursively replaced on each run, so it must not
    equal or contain any request, source, or witness path, and an existing
    non-empty directory is only replaced if an earlier run marked it.
    """
    case_real = Path(os.path.realpath(case_art))
    for raw in inputs:
        inp = Path(os.path.realpath(raw))
        if inp == case_real or inp.is_relative_to(case_real):
            raise ValueError(
                f"artifacts directory {case_art} would overwrite input {raw}"
            )
    if (
        case_art.is_dir()
        and any(case_art.iterdir())
        and not (case_art / ARTIFACT_MARKER).is_file()
    ):
        raise ValueError(
            f"refusing to replace existing non-audit directory {case_art}"
        )


def default_source_roots(
    theory_root: Path, trusted_lean_root: Path | None = None
) -> tuple[Path, ...]:
    """Return `(theory_root, trusted_lean_root?)` for staging Lean deps."""
    if trusted_lean_root is None:
        cand = theory_root.parent / "trusted" / "lean"
        trusted_lean_root = cand if cand.is_dir() else None
    roots = [theory_root.resolve()]
    if trusted_lean_root is not None:
        roots.append(trusted_lean_root.resolve())
    return tuple(roots)


def audit_case(
    *,
    name: str,
    baseline_request: Path | None,
    mutant_request: Path,
    pole_b_path: Path,
    pole_b_decl: str = "PoleBRefute.refute",
    nonvacuity_path: Path | None = None,
    nonvacuity_decl: str = "NonVacuity.witness",
    cli: Path,
    capture: Path,
    sysroot: Path,
    lean: Path,
    theory_root: Path,
    artifacts_root: Path,
    trusted_lean_root: Path | None = None,
    sandbox: SandboxRunner | None = None,
    lean_memory_mb: int | None = None,
    timeout: float = 600.0,
) -> CaseResult:
    """Execute a complete `#4527` dual-polar audit case.

    Raises `SandboxUnavailable` when `sandbox` is omitted and no `bwrap`
    sandbox works: user witnesses are never elaborated unsandboxed.
    """
    if not is_valid_case_name(name):
        raise ValueError(f"invalid case name: {name!r}")
    for label, decl in (
        ("pole_b_decl", pole_b_decl),
        ("nonvacuity_decl", nonvacuity_decl),
    ):
        if not is_lean_ident(decl):
            raise ValueError(f"invalid {label}: {decl!r}")
    art_root = artifacts_root.resolve()
    case_art = artifacts_root / name
    if (
        case_art.resolve() == art_root
        or not case_art.resolve().is_relative_to(art_root)
    ):
        raise ValueError(f"case directory escapes artifacts root: {name!r}")

    def result(
        classification: str,
        detail: str,
        *,
        spec_locked: bool = True,
        baseline_verified: bool | None = None,
        pre_non_vacuous: bool | None = None,
        pole_a: dict[str, Any] | None = None,
        pole_b: dict[str, Any] | None = None,
        nonvacuity: dict[str, Any] | None = None,
        pole_a_clean: bool = False,
        pole_b_refuted: bool = False,
    ) -> CaseResult:
        return CaseResult(
            name=name,
            baseline_verified=baseline_verified,
            spec_locked=spec_locked,
            pre_non_vacuous=pre_non_vacuous,
            pole_a_clean_reject=pole_a_clean,
            pole_b_refuted=pole_b_refuted,
            dual_polar_adequate=pole_a_clean and pole_b_refuted,
            classification=classification,
            detail=detail,
            pole_a=pole_a or {},
            pole_b=pole_b or {},
            nonvacuity=nonvacuity,
        )

    if nonvacuity_path is None:
        return result(
            "nonvacuity_missing",
            "a non-vacuity witness is required for an adequacy verdict",
            spec_locked=False,
        )
    pair, lock_msg = lock_requests(baseline_request, mutant_request)
    if pair is None:
        return result("spec_unlocked", lock_msg, spec_locked=False)
    assert baseline_request is not None
    base_locked, locked = pair
    _check_artifacts_dir(
        case_art,
        (
            *base_locked.input_dirs,
            *locked.input_dirs,
            pole_b_path,
            nonvacuity_path,
        ),
    )
    if sandbox is None:
        sandbox = LeanSandbox.probe()
    source_roots = default_source_roots(theory_root, trusted_lean_root)

    allowed_user_imports = frozenset(locked.modules("specification"))
    proof_modules = tuple(
        dict.fromkeys(("Proof", locked.theorem_module, *locked.modules("proof")))
    )

    base_art = case_art / "baseline"
    mut_art = case_art / "mutant"
    if (case_art / ARTIFACT_MARKER).is_file():
        shutil.rmtree(case_art)
    case_art.mkdir(parents=True, exist_ok=True)
    (case_art / ARTIFACT_MARKER).write_text("", encoding="utf-8")

    verify_extra = ["--export-lean-lib"]
    if lean_memory_mb is not None:
        verify_extra.extend(["--lean-memory-mb", str(max(4096, lean_memory_mb))])

    try:
        proc_b, receipt_b = run_cargo_anneal_verify(
            cli=cli,
            request_path=baseline_request,
            cwd=baseline_request.parent,
            capture=capture,
            sysroot=sysroot,
            lean=lean,
            artifacts_dir=base_art,
            extra_flags=verify_extra,
            timeout=timeout,
            log_prefix=case_art / "baseline",
            label=f"{name}-baseline",
        )
    except (
        RuntimeError,
        OSError,
        subprocess.TimeoutExpired,
        UnicodeDecodeError,
    ) as exc:
        return result("baseline_failed", str(exc)[:400], baseline_verified=False)
    baseline_errs = _baseline_failures(proc_b, receipt_b, locked.scope_kind)
    if baseline_errs:
        return result(
            "baseline_failed",
            f"baseline verification failed: {', '.join(baseline_errs)}",
            baseline_verified=False,
        )

    pre_non_vacuous: bool | None = None
    nonvac_info: dict[str, Any] | None = None
    spec_decl = locked.specification
    spec_mod = locked.specification_module
    base_expected_path = base_art / "generated/Expected.lean"
    base_expected_text = (
        base_expected_path.read_text(encoding="utf-8")
        if base_expected_path.is_file() and not base_expected_path.is_symlink()
        else ""
    )
    is_v2 = (
        "UnitTheoremV2" in base_expected_text
        or "CrateTheoremV2" in base_expected_text
    )
    nv_bridge = (
        "specsPreInhabitedV2_forall_getElem?"
        if is_v2
        else "specsPreInhabited_forall_getElem?"
    )
    nv_check = run_lean_verification_module(
        artifacts_dir=base_art,
        source_roots=source_roots,
        lean_bin=lean,
        sandbox=sandbox,
        user_module_file=nonvacuity_path,
        user_module_name="NonVacuity",
        user_decl=nonvacuity_decl,
        expected_claim_type="_root_.AuditSpecNvClaim.claim",
        inspector_spec=(
            "nv_claim",
            "AuditSpecNvClaim.claim@AuditSpecNvClaim",
            f"{spec_decl}@{spec_mod}",
            "Captured.program@Captured",
        ),
        allowed_user_imports=allowed_user_imports,
        extra_verify_imports=("Captured", spec_mod, "__CONCRETE_REFUTE__"),
        check_module_name="NonVacuityVerify",
        lean_memory_mb=lean_memory_mb,
        timeout=timeout,
        claim_module_name="AuditSpecNvClaim",
        claim_module_renderer=lambda mod_mode: _render_nonvacuity_claim_module(
            is_module_mode=mod_mode,
            spec_mod=spec_mod,
            spec_decl=spec_decl,
            is_v2=is_v2,
        ),
        verify_proof_expr=(
            f"_root_.__CONCRETE_REFUTE__.{nv_bridge} _root_.{nonvacuity_decl}"
        ),
    )
    pre_non_vacuous = nv_check.passed
    nonvac_info = asdict(nv_check)
    if not nv_check.passed:
        return result(
            "nonvacuity_error"
            if nv_check.infrastructure_error
            else "pre_vacuous",
            nv_check.detail,
            baseline_verified=True,
            pre_non_vacuous=None if nv_check.infrastructure_error else False,
            nonvacuity=nonvac_info,
        )

    cmd_m = build_cargo_anneal_verify_cmd(
        cli=cli,
        request_path=mutant_request,
        capture=capture,
        sysroot=sysroot,
        lean=lean,
        artifacts_dir=mut_art,
        extra_flags=verify_extra,
    )
    child_env = strip_actions_env(None, include_oidc=True)
    try:
        proc_m = subprocess.run(
            cmd_m,
            cwd=mutant_request.parent,
            env=child_env,
            capture_output=True,
            timeout=timeout,
            check=False,
        )
    except subprocess.TimeoutExpired as exc:
        out_raw = (
            exc.stdout
            if isinstance(exc.stdout, bytes)
            else (exc.stdout or "").encode("utf-8", errors="replace")
        )
        err_raw = (
            exc.stderr
            if isinstance(exc.stderr, bytes)
            else (exc.stderr or "").encode("utf-8", errors="replace")
        )
        (case_art / "mutant.stdout").write_text(
            out_raw.decode("utf-8", errors="replace"), encoding="utf-8"
        )
        (case_art / "mutant.stderr").write_text(
            err_raw.decode("utf-8", errors="replace"), encoding="utf-8"
        )
        pole_a = _pole_a(
            False,
            "resource_limit",
            {},
            f"Pole A verification timed out after {timeout}s",
            -1,
        )
        return result(
            pole_a.classification,
            pole_a.detail,
            baseline_verified=True,
            pre_non_vacuous=pre_non_vacuous,
            pole_a=asdict(pole_a),
            nonvacuity=nonvac_info,
        )
    except OSError as exc:
        pole_a = _pole_a(
            False,
            "unexpected_failure",
            {},
            f"Pole A execution failed: {exc}"[:400],
            -1,
        )
        return result(
            pole_a.classification,
            pole_a.detail,
            baseline_verified=True,
            pre_non_vacuous=pre_non_vacuous,
            pole_a=asdict(pole_a),
            nonvacuity=nonvac_info,
        )
    (case_art / "mutant.stdout").write_text(
        proc_m.stdout.decode("utf-8", errors="replace"), encoding="utf-8"
    )
    (case_art / "mutant.stderr").write_text(
        proc_m.stderr.decode("utf-8", errors="replace"), encoding="utf-8"
    )
    try:
        m_stdout = proc_m.stdout.decode("utf-8")
        m_stderr = proc_m.stderr.decode("utf-8")
    except UnicodeDecodeError as exc:
        pole_a = _pole_a(
            False,
            "malformed_output",
            {},
            f"Pole A invalid UTF-8 output (exit {proc_m.returncode}): {exc}",
            proc_m.returncode,
        )
        return result(
            pole_a.classification,
            pole_a.detail,
            baseline_verified=True,
            pre_non_vacuous=pre_non_vacuous,
            pole_a=asdict(pole_a),
            nonvacuity=nonvac_info,
        )
    pole_a = classify_pole_a_result(proc_m.returncode, m_stdout, m_stderr)
    pole_a_dict = asdict(pole_a)
    if not pole_a.clean_reject:
        return result(
            pole_a.classification,
            pole_a.detail,
            baseline_verified=True,
            pre_non_vacuous=pre_non_vacuous,
            pole_a=pole_a_dict,
            nonvacuity=nonvac_info,
        )

    pole_b = run_lean_verification_module(
        artifacts_dir=mut_art,
        source_roots=source_roots,
        lean_bin=lean,
        sandbox=sandbox,
        user_module_file=pole_b_path,
        user_module_name="PoleBRefute",
        user_decl=pole_b_decl,
        expected_claim_type="¬ _root_.Expected.claim",
        inspector_spec=("not_claim", "Expected.claim@Expected"),
        allowed_user_imports=allowed_user_imports,
        check_module_name="PoleBVerify",
        lean_memory_mb=lean_memory_mb,
        timeout=timeout,
        forbidden_modules=proof_modules,
    )
    pole_b_dict = asdict(pole_b)
    if not pole_b.passed:
        return result(
            "pole_b_error"
            if pole_b.infrastructure_error
            else "vacuous_spec_false_kill",
            pole_b.detail,
            baseline_verified=True,
            pre_non_vacuous=pre_non_vacuous,
            pole_a=pole_a_dict,
            pole_b=pole_b_dict,
            nonvacuity=nonvac_info,
            pole_a_clean=True,
        )
    return result(
        "adequate",
        "clean Pole A rejection and kernel-replayed Pole B refutation",
        baseline_verified=True,
        pre_non_vacuous=pre_non_vacuous,
        pole_a=pole_a_dict,
        pole_b=pole_b_dict,
        nonvacuity=nonvac_info,
        pole_a_clean=True,
        pole_b_refuted=True,
    )


def matches_expectation(res: CaseResult, expect_adequate: bool) -> bool:
    """Whether `res` is the verdict a suite case expects.

    A negative expectation is only met by a semantic inadequacy verdict, so a
    negative control cannot pass because its check never ran.
    """
    if expect_adequate:
        return res.dual_polar_adequate
    return res.classification in SEMANTIC_INADEQUATE


def _abs_path(p: Path) -> Path:
    """Absolute path without resolving symlinks (they are checked later)."""
    return Path(os.path.abspath(p))


def _resolve_relative(base: Path, raw: str | None) -> Path | None:
    if raw is None:
        return None
    if not isinstance(raw, str) or not raw:
        raise ValueError(f"path value must be a non-empty string, got {raw!r}")
    p = Path(raw)
    return _abs_path(p if p.is_absolute() else (base / p))


def _run_standalone_cli(args: argparse.Namespace, anneal_root: Path) -> int:
    """Execute standalone `--positive-witness` / `--negative-refute` /
    `--check-dropped-contracts` modes (individually or combined)."""
    out_format = "json" if args.json else args.format
    allowed_imports: list[str] = []
    for mod in args.allow_import or ():
        if not is_lean_ident(mod):
            print(
                f"audit_spec: error: invalid --allow-import {mod!r}",
                file=sys.stderr,
            )
            return 2
        allowed_imports.append(mod)
    allowed_import_set = frozenset(allowed_imports)

    needs_lean = (
        args.positive_witness is not None or args.negative_refute is not None
    )
    lean_bin: Path | None = None
    lean_lib: Path | None = None
    sandbox: LeanSandbox | None = None
    if needs_lean:
        tools = resolve_cli_tools(anneal_root, args, names=("lean",))
        if tools["lean"] is None:
            print("audit_spec: error: could not resolve --lean", file=sys.stderr)
            return 2
        lean_bin = tools["lean"].resolve()
        lean_lib = _abs_path(
            args.lean_lib
            if args.lean_lib is not None
            else (anneal_root / ".lake/build/lib/lean")
        )
        try:
            sandbox = LeanSandbox.probe()
        except SandboxUnavailable as exc:
            print(f"audit_spec: error: {exc}", file=sys.stderr)
            return 2

    gates: dict[str, Any] = {}
    findings: list[dict[str, Any]] = []
    all_axioms: set[str] = set()
    lean_replayed_flags: list[bool] = []
    first_failure_cls: str | None = None
    first_failure_detail: str = ""
    all_ok = True

    if args.positive_witness is not None:
        assert lean_bin is not None
        assert lean_lib is not None
        assert sandbox is not None
        pos_res = audit_positive_witness(
            witness_path=_abs_path(args.positive_witness),
            decl=args.positive_decl,
            kind=args.positive_kind,
            lean_lib=lean_lib,
            lean_bin=lean_bin,
            sandbox=sandbox,
            allowed_user_imports=allowed_import_set,
            lean_memory_mb=args.lean_memory_mb,
            timeout=args.timeout,
        )
        pos_cls = (
            "adequate"
            if pos_res.passed
            else (
                "positive_witness_error"
                if pos_res.infrastructure_error
                else "pre_vacuous"
            )
        )
        pos_dict = asdict(pos_res)
        pos_dict["axioms"] = list(pos_res.axioms)
        pos_dict["classification"] = pos_cls
        gates["positive_witness"] = pos_dict
        all_axioms.update(pos_res.axioms)
        lean_replayed_flags.append(pos_res.kernel_replayed)
        if not pos_res.passed:
            all_ok = False
            if first_failure_cls is None:
                first_failure_cls = pos_cls
                first_failure_detail = pos_res.detail
            findings.append(
                {
                    "gate": "positive_witness",
                    "code": pos_cls,
                    "detail": pos_res.detail,
                }
            )

    if args.negative_refute is not None:
        assert lean_bin is not None
        assert lean_lib is not None
        assert sandbox is not None
        neg_res = audit_negative_refute(
            refute_path=_abs_path(args.negative_refute),
            decl=args.negative_decl,
            kind=args.negative_kind,
            lean_lib=lean_lib,
            lean_bin=lean_bin,
            sandbox=sandbox,
            allowed_user_imports=allowed_import_set,
            lean_memory_mb=args.lean_memory_mb,
            timeout=args.timeout,
        )
        neg_cls = (
            "adequate"
            if neg_res.passed
            else (
                "negative_refute_error"
                if neg_res.infrastructure_error
                else "vacuous_spec_false_kill"
            )
        )
        neg_dict = asdict(neg_res)
        neg_dict["axioms"] = list(neg_res.axioms)
        neg_dict["classification"] = neg_cls
        gates["negative_refute"] = neg_dict
        all_axioms.update(neg_res.axioms)
        lean_replayed_flags.append(neg_res.kernel_replayed)
        if not neg_res.passed:
            all_ok = False
            if first_failure_cls is None:
                first_failure_cls = neg_cls
                first_failure_detail = neg_res.detail
            findings.append(
                {
                    "gate": "negative_refute",
                    "code": neg_cls,
                    "detail": neg_res.detail,
                }
            )

    dc_inputs: tuple[str, ...] = ()
    if args.check_dropped_contracts is not None:
        dc_res = check_dropped_contracts(_abs_path(args.check_dropped_contracts))
        dc_inputs = dc_res.inputs
        dc_dict = {
            "passed": dc_res.passed,
            "infrastructure_error": dc_res.infrastructure_error,
            "classification": dc_res.classification,
            "items_checked": dc_res.items_checked,
            "clauses_checked": dc_res.clauses_checked,
            "findings": [asdict(f) for f in dc_res.findings],
            "detail": dc_res.detail,
        }
        gates["dropped_contracts"] = dc_dict
        for f in dc_res.findings:
            findings.append({"gate": "dropped_contracts", **asdict(f)})
        if not dc_res.passed:
            all_ok = False
            if first_failure_cls is None:
                first_failure_cls = dc_res.classification
                first_failure_detail = dc_res.detail

    classification = "adequate" if all_ok else (first_failure_cls or "failed")
    kernel_replayed = bool(lean_replayed_flags) and all(lean_replayed_flags)
    report: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "ok": all_ok,
        "classification": classification,
        "axioms": sorted(all_axioms),
        "kernel_replayed": kernel_replayed,
        "gates": gates,
        "findings": findings,
        "detail": (
            "all requested dual-polar adequacy gates passed"
            if all_ok
            else first_failure_detail
        ),
    }
    report_json = json.dumps(report, indent=2, sort_keys=True, allow_nan=False)
    if args.json_out is not None:
        out_inputs: list[Path] = [
            _abs_path(p)
            for p in (
                args.positive_witness,
                args.negative_refute,
                args.check_dropped_contracts,
            )
            if p is not None
        ]
        out_inputs.extend(Path(p) for p in dc_inputs)
        if lean_lib is not None:
            out_inputs.append(lean_lib)
        if lean_bin is not None:
            out_inputs.append(lean_bin.parent.parent)
        try:
            _check_json_out(_abs_path(args.json_out), out_inputs)
            atomic_write_text(_abs_path(args.json_out), report_json + "\n")
        except (OSError, ValueError) as exc:
            print(
                f"audit_spec: error writing --json-out: {exc}", file=sys.stderr
            )
            return 2
    if out_format == "json":
        print(report_json)
    else:
        print(
            f"audit_spec: ok={all_ok} [{classification}] "
            f"kernel_replayed={kernel_replayed} axioms={sorted(all_axioms)} "
            f"{report['detail']}"
        )
        for f in findings:
            print(f"  - [{f['gate']}:{f['code']}] {f['detail']}")
    return 0 if all_ok else 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run 0-TCB dual-polar specification adequacy checks."
    )
    parser.add_argument("--name", default="case", help="case name for single run")
    parser.add_argument(
        "--baseline-request", type=Path, help="baseline request.json"
    )
    parser.add_argument(
        "--mutant-request", type=Path, help="mutant request.json"
    )
    parser.add_argument("--pole-b", type=Path, help="Pole B refutation Lean file")
    parser.add_argument(
        "--pole-b-decl",
        default="PoleBRefute.refute",
        help="Lean refutation declaration proving `¬ Expected.claim`",
    )
    parser.add_argument(
        "--nonvacuity", type=Path, help="non-vacuity witness Lean file"
    )
    parser.add_argument(
        "--nonvacuity-decl",
        default="NonVacuity.witness",
        help="Lean declaration witnessing precondition non-vacuity",
    )
    parser.add_argument("--suite", type=Path, help="JSON suite manifest")
    parser.add_argument(
        "--positive-witness",
        type=Path,
        help="standalone positive witness Lean file (ConcreteRefuteV2026)",
    )
    parser.add_argument(
        "--positive-decl",
        default="PositiveWitness.witness",
        help="Lean declaration for --positive-witness",
    )
    parser.add_argument(
        "--positive-kind",
        choices=POSITIVE_KINDS,
        default="auto",
        help="expected positive witness kind",
    )
    parser.add_argument(
        "--negative-refute",
        type=Path,
        help="standalone negative refutation Lean file (ConcreteRefuteV2026)",
    )
    parser.add_argument(
        "--negative-decl",
        default="NegativeRefute.refute",
        help="Lean declaration for --negative-refute",
    )
    parser.add_argument(
        "--negative-kind",
        choices=NEGATIVE_KINDS,
        default="auto",
        help="expected negative refutation kind",
    )
    parser.add_argument(
        "--check-dropped-contracts",
        type=Path,
        help="dropped-contract / ambient-frame metadata JSON file",
    )
    parser.add_argument(
        "--lean-lib",
        type=Path,
        help="prebuilt Lean .olean dir (default: <repo>/.lake/build/lib/lean)",
    )
    parser.add_argument(
        "--allow-import",
        action="append",
        help="additional allowed user witness import module (repeatable)",
    )
    parser.add_argument("--cli", type=Path, help="path to cargo-anneal binary")
    parser.add_argument(
        "--capture", type=Path, help="path to anneal-rustc-capture"
    )
    parser.add_argument("--sysroot", type=Path, help="path to Rust sysroot")
    parser.add_argument("--lean", type=Path, help="path to pinned Lean binary")
    parser.add_argument("--theory-root", type=Path, help="Anneal theory/ dir")
    parser.add_argument(
        "--trusted-lean-root",
        type=Path,
        help="Trusted Lean sources (default: <theory-root>/../trusted/lean)",
    )
    parser.add_argument(
        "--artifacts-dir", type=Path, help="retained audit artifacts dir"
    )
    parser.add_argument(
        "--lean-memory-mb", type=int, help="Lean `-M` limit in MiB"
    )
    parser.add_argument(
        "--timeout", type=float, default=600.0, help="per-step timeout"
    )
    parser.add_argument(
        "--format",
        choices=("human", "json"),
        default="human",
        help="output format",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="shorthand for --format json",
    )
    parser.add_argument(
        "--json-out", type=Path, help="write JSON report to path"
    )
    args = parser.parse_args(argv)
    if not (math.isfinite(args.timeout) and args.timeout > 0):
        print(
            f"audit_spec: error: --timeout must be a finite positive number, "
            f"got {args.timeout!r}",
            file=sys.stderr,
        )
        return 2
    if args.lean_memory_mb is not None and args.lean_memory_mb <= 0:
        print(
            f"audit_spec: error: --lean-memory-mb must be positive, got "
            f"{args.lean_memory_mb!r}",
            file=sys.stderr,
        )
        return 2

    anneal_root = default_anneal_root(__file__)
    standalone_mode = any(
        x is not None
        for x in (
            args.positive_witness,
            args.negative_refute,
            args.check_dropped_contracts,
        )
    )
    suite_mode = any(
        x is not None
        for x in (
            args.suite,
            args.baseline_request,
            args.mutant_request,
            args.pole_b,
            args.nonvacuity,
        )
    )
    if standalone_mode and suite_mode:
        print(
            "audit_spec: error: cannot mix standalone witness/contract flags "
            "with --suite / --baseline-request / --mutant-request",
            file=sys.stderr,
        )
        return 2
    if standalone_mode:
        return _run_standalone_cli(args, anneal_root)

    theory_root = (args.theory_root or (anneal_root / "theory")).resolve()
    tools = resolve_cli_tools(
        anneal_root,
        args,
        names=("cli", "capture", "sysroot", "lean"),
    )
    for key in ("cli", "capture", "sysroot", "lean"):
        if tools[key] is None:
            print(
                f"audit_spec: error: could not resolve --{key}", file=sys.stderr
            )
            return 2
        tools[key] = tools[key].resolve()

    cases_spec: list[dict[str, Any]] = []
    if args.suite is not None:
        try:
            suite_data = load_strict_json_object(args.suite, "suite manifest")
        except RuntimeError as exc:
            print(f"audit_spec: error: {exc}", file=sys.stderr)
            return 2
        suite_base = _abs_path(args.suite).parent
        unknown_root = set(suite_data) - SUITE_ROOT_KEYS
        if unknown_root:
            print(
                f"audit_spec: error: unknown suite keys {sorted(unknown_root)}",
                file=sys.stderr,
            )
            return 2
        raw_cases = suite_data.get("cases")
        if not isinstance(raw_cases, list) or not raw_cases:
            print(
                "audit_spec: error: suite must have non-empty cases",
                file=sys.stderr,
            )
            return 2
        for entry in raw_cases:
            if not isinstance(entry, dict):
                print(
                    "audit_spec: error: malformed suite case", file=sys.stderr
                )
                return 2
            unknown_case = set(entry) - SUITE_CASE_KEYS
            if unknown_case:
                # A typo such as `expect_adequte` must not silently fall back
                # to a default expectation or declaration name.
                print(
                    f"audit_spec: error: unknown suite case keys "
                    f"{sorted(unknown_case)}",
                    file=sys.stderr,
                )
                return 2
            raw_name = entry.get("name")
            if not isinstance(raw_name, str):
                print(
                    "audit_spec: error: suite case `name` must be a string",
                    file=sys.stderr,
                )
                return 2
            raw_expect = entry.get("expect_adequate", True)
            if type(raw_expect) is not bool:
                print(
                    f"audit_spec: error: case {raw_name!r} expect_adequate "
                    "must be a boolean",
                    file=sys.stderr,
                )
                return 2
            try:
                mut_req = _resolve_relative(
                    suite_base, entry.get("mutant_request")
                )
                pole_b = _resolve_relative(suite_base, entry.get("pole_b"))
                base_req = _resolve_relative(
                    suite_base, entry.get("baseline_request")
                )
                nonvac = _resolve_relative(suite_base, entry.get("nonvacuity"))
            except ValueError as exc:
                print(
                    f"audit_spec: error: case {raw_name!r}: {exc}",
                    file=sys.stderr,
                )
                return 2
            if mut_req is None or pole_b is None:
                print(
                    f"audit_spec: error: case {raw_name!r} requires "
                    "mutant_request and pole_b",
                    file=sys.stderr,
                )
                return 2
            cases_spec.append(
                {
                    "name": raw_name,
                    "baseline_request": base_req,
                    "mutant_request": mut_req,
                    "pole_b": pole_b,
                    "pole_b_decl": entry.get("pole_b_decl", "PoleBRefute.refute"),
                    "nonvacuity": nonvac,
                    "nonvacuity_decl": entry.get(
                        "nonvacuity_decl", "NonVacuity.witness"
                    ),
                    "expect_adequate": raw_expect,
                }
            )
    else:
        if (
            args.mutant_request is None
            or args.pole_b is None
            or args.baseline_request is None
            or args.nonvacuity is None
        ):
            print(
                "audit_spec: error: pass --suite, standalone flags "
                "(--positive-witness / --negative-refute / "
                "--check-dropped-contracts), or --baseline-request, "
                "--mutant-request, --pole-b, and --nonvacuity",
                file=sys.stderr,
            )
            return 2
        cases_spec.append(
            {
                "name": args.name,
                "baseline_request": _abs_path(args.baseline_request),
                "mutant_request": _abs_path(args.mutant_request),
                "pole_b": _abs_path(args.pole_b),
                "pole_b_decl": args.pole_b_decl,
                "nonvacuity": _abs_path(args.nonvacuity),
                "nonvacuity_decl": args.nonvacuity_decl,
                "expect_adequate": True,
            }
        )

    for item in cases_spec:
        if not is_valid_case_name(item["name"]):
            print(
                f"audit_spec: error: invalid case name {item['name']!r}",
                file=sys.stderr,
            )
            return 2
        if item["baseline_request"] is None:
            print(
                f"audit_spec: error: case {item['name']!r} needs a "
                "baseline_request",
                file=sys.stderr,
            )
            return 2
        for key in ("pole_b_decl", "nonvacuity_decl"):
            if not is_lean_ident(item[key]):
                print(
                    f"audit_spec: error: invalid {key} {item[key]!r}",
                    file=sys.stderr,
                )
                return 2

    try:
        sandbox = LeanSandbox.probe()
    except SandboxUnavailable as exc:
        print(f"audit_spec: error: {exc}", file=sys.stderr)
        return 2

    results: list[dict[str, Any]] = []
    with tempfile.TemporaryDirectory(prefix="audit-spec-art-") as tmp_art:
        art_root = (
            args.artifacts_dir.resolve()
            if args.artifacts_dir is not None
            else Path(tmp_art)
        )
        art_root.mkdir(parents=True, exist_ok=True)
        for item in cases_spec:
            res = audit_case(
                name=item["name"],
                baseline_request=item["baseline_request"],
                mutant_request=item["mutant_request"],
                pole_b_path=item["pole_b"],
                pole_b_decl=item["pole_b_decl"],
                nonvacuity_path=item["nonvacuity"],
                nonvacuity_decl=item["nonvacuity_decl"],
                cli=tools["cli"],
                capture=tools["capture"],
                sysroot=tools["sysroot"],
                lean=tools["lean"],
                theory_root=theory_root,
                trusted_lean_root=args.trusted_lean_root,
                sandbox=sandbox,
                artifacts_root=art_root,
                lean_memory_mb=args.lean_memory_mb,
                timeout=args.timeout,
            )
            row = asdict(res)
            row["expect_adequate"] = item["expect_adequate"]
            row["matched_expectation"] = matches_expectation(
                res, item["expect_adequate"]
            )
            results.append(row)

    all_matched = all(r["matched_expectation"] for r in results)
    report = {
        "schema_version": SCHEMA_VERSION,
        "all_matched": all_matched,
        "cases": results,
    }
    report_json = json.dumps(report, indent=2, sort_keys=True, allow_nan=False)
    if args.json_out is not None:
        suite_inputs: list[Path] = []
        if args.suite is not None:
            suite_inputs.append(_abs_path(args.suite))
        for item in cases_spec:
            for key in ("baseline_request", "mutant_request", "pole_b", "nonvacuity"):
                if item.get(key) is not None:
                    suite_inputs.append(item[key])
        try:
            _check_json_out(_abs_path(args.json_out), suite_inputs)
            atomic_write_text(_abs_path(args.json_out), report_json + "\n")
        except (OSError, ValueError) as exc:
            print(
                f"audit_spec: error writing --json-out: {exc}", file=sys.stderr
            )
            return 2
    out_format = "json" if args.json else args.format
    if out_format == "json":
        print(report_json)
    else:
        for r in results:
            print(
                f"{r['name']}: adequate={r['dual_polar_adequate']} "
                f"(expected={r['expect_adequate']}) "
                f"pole_a={r['pole_a_clean_reject']} "
                f"pole_b={r['pole_b_refuted']} "
                f"[{r['classification']}] {r['detail']}"
            )
    return 0 if all_matched else 1


if __name__ == "__main__":
    raise SystemExit(main())
