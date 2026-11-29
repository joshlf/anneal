-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Lean.Data.Json

namespace Anneal.OleanQuotMdataUtf8AuditTests

/-!
# Episode 2 Negative Tamper & Parity Regression Suite (`V-Q1`..`V-N6`)

Self-contained, `#guard_msgs`-pinned regression suite exercising live
production `trusted/audit/OleanEnvAuditor.lean` and live production
`trusted/audit/check_trusted.py` across all six hardened security vectors:

- `V-Q1`: `.quotInfo` payload tamper, `QuotKind` bounds, binder-exact canonical
  schema checks, `constNames` aliasing, and canonical `Init.Prelude` 4-primitive
  positive controls.
- `V-M2`: `Expr.Data`, `Level.Data`, and `Name.hash` binary bit-flips,
  `DefinitionVal.safety` bounds, non-canonical and self-overlapping `LeanMPZ`,
  header/layer-chain parity, forward layer pointers, twin forged child
  `Expr.Data` loaded from a real patched `.olean` (zero unsafe casts),
  duplicate/unbound `levelParams`, and exact binary/in-memory DoS cap & fuel-0
  fail-closed boundaries.
- `V-U3`: strict RFC 3629 UTF-8 (`Literal.strVal`, `Name.str`,
  `MData.ofSyntax`), binary and in-memory `m_length` integrity, and runtime-only
  tags in `ModuleData.entries` verified pre-import in both Lean and Python with
  crash isolation.
- `V-F4`: `_kernel_fresh` prefix guard (`lean4#16767`) across live `.olean`
  declarations, binders, `levelParams`, and `ModuleData.entries`
  (`Meta.instanceExtension` `ent.val` & `Lean.reduceBool` seeding,
  `Meta.defaultInstanceExtension` instance/class names), plus empty-
  `LocalContext`, malformed/aliased/non-telescopic `LocalContext`,
  `fvarIdToDecl` forged-child, and `validateKernelQuery`/`safeKernel*` checks.
- `V-S5`: `@[export]`, forged `.ir`/`.ir.sig` `Lean.exportAttr`, unannotated
  `main`, forged `IR.Decl.extern` stubs and duplicate/`main`/`_kernel_fresh`
  `IR.Decl`s in both `module` `.ir` and non-`module` `.olean` tables,
  zero-constant module orphans, forged `.ir` `extraConstNames` foreign-
  ownership hijacking, non-empty `.ir` `constNames`, and honest 5-part `module`
  controls.
- `V-N6`: `exportedAxiomsExt` zeroing, over-claiming, single-entry omission
  (both `module` and non-module part-0), foreign decl, duplicate table,
  unsorted/duplicate axioms, cross-part conflict, mutual-inductive SCC DFS-root
  completeness, `directNonSccAxioms` lower bound, non-cycle `stepExpectedFor`
  exactness, `isLegalCycleKind` gating, part-0 deletion on a `module` file,
  `binSearch`-poisoning order swap, live honest audit of `Anneal.NatBitwise`
  and its axiom regimes, and `lean4#16831` `Nat.xor` `[propext]` demand-driven
  second-kernel parity in both Lean and Python (including an exhaustive
  Lean/Python decision-table comparison).

Forged data that is invisible to `Expr.equal` (cached `Level.Data` bits on
`.sort`/`.const` that do not feed the parent's `Expr.Data`, and
`String.m_length` on literals, binder names, `.const`/`.proj`/`.fvar`/`.mvar`
names, and `MData.ofSyntax` atoms) is loaded from real patched `.olean` files
and placed behind an honest twin, pinning every arm of `exprNodeIntegrity`
after a `StrictExprKey` memo hit.

The suite compiles `trusted/audit/OleanEnvAuditor.lean` to a native binary once
per run and also drives the live end-to-end `check_trusted.py` `Checker`
(`tool_admission` + `audit_olean_request` -> `Checker.inspect`) across honest
and tampered fixtures inside the cleaned-up temporary directory.

Every negative case pins three things: the fail-closed protocol outcome (a
`policy` verdict with exit code 1, enforced on every auditor invocation), the
exact `tag=count` violation summary, and the reason text of the targeted
tamper. Every tampered fixture base also has an untampered positive control,
so no case can pass for an unrelated reason.
-/

private def pythonAuditScript : String :=
r##"import importlib.util
import json
import re
import sys
from pathlib import Path

repo_root = Path(sys.argv[1]).resolve()
manifest_path = Path(sys.argv[2]).resolve()
spec = importlib.util.spec_from_file_location(
    "check_trusted", repo_root / "trusted/audit/check_trusted.py"
)
ct = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ct)

manifest = json.loads(manifest_path.read_text())

expected_tags = {
    "forgedQuotInfo",
    "constNameAliasMismatch",
    "forgedExprMData",
    "forgedLevelMData",
    "forgedNameHash",
    "malformedOleanRegion",
    "invalidUtf8Literal",
    "kernelFreshCollision",
    "undeclaredFVar",
    "malformedLocalContext",
    "malformedKernelQuery",
    "forbiddenExportAttr",
    "forgedIrDecl",
    "shadowedConstant",
    "forgedExportedAxioms",
    "nanodaNatXorPropextMismatch",
}
tags_ok = expected_tags.issubset(ct.OLEAN_HARDENING_TAGS) and len(ct.OLEAN_HARDENING_TAGS) == len(expected_tags)
extracted = ct.extract_diagnostic_tags("policy: [forgedQuotInfo] bad [invalidUtf8Literal] [forgedQuotInfo]")
has_pos = ct.has_hardening_policy_tag("fail [nanodaNatXorPropextMismatch] details")
has_neg = ct.has_hardening_policy_tag("fail [unrelatedTag] details")
print(f"PY_tags: exact={tags_ok} pos={has_pos} neg={has_neg}")
print(f"PY_tags_extracted: {list(extracted)}")

# Every recognized hardening tag is recognized individually and is a tag the
# production Lean auditor source actually emits (no silent rename drift).
auditor_text = (repo_root / "trusted/audit/OleanEnvAuditor.lean").read_text()
all_tags = sorted(ct.OLEAN_HARDENING_TAGS)
each_ok = sum(1 for t in all_tags if ct.has_hardening_policy_tag(f"policy: [{t}] detail"))
emitted = sum(1 for t in all_tags if f'"{t}"' in auditor_text)
print(f"PY_tags_each: recognized={each_ok}/{len(all_tags)} emittedByLean={emitted}/{len(all_tags)}")

# Demand-driven Nat.xor primitiveTargets filtering (lean4#16831).
f_drop = ct.filter_primitive_targets(["Nat.xor", "Nat.add", "Nat.xor"], {"Nat.add"})
f_keep = ct.filter_primitive_targets(["Nat.xor", "Nat.add", "Nat.xor"], {"Nat.add", "Nat.xor"})
print(f"PY_filter_targets: drop={f_drop} keep={f_keep}")

# Axiom regime classification.
r0 = ct.classify_nat_bitwise_axioms([])
r1 = ct.classify_nat_bitwise_axioms(["propext"])
r2 = ct.classify_nat_bitwise_axioms(["propext", "Quot.sound"])
r3 = ct.classify_nat_bitwise_axioms(["Classical.choice"])
print(f"PY_classify_1: free={r0} prop={r1}")
print(f"PY_classify_2: both={r2} unexp={r3}")

# Second-kernel Nat.xor [propext] parity (3 honest regimes + 2 negative mismatches).
p_free = ct.check_nat_xor_propext_parity("t_free", [], [], {"Nat.add"}, primitive_targets=["Nat.xor"])
p_prop = ct.check_nat_xor_propext_parity("t_prop", ["propext"], ["propext"], {"Nat.xor"}, primitive_targets=["Nat.xor"])
p_both = ct.check_nat_xor_propext_parity("t_both", ["propext", "Quot.sound"], ["Quot.sound", "propext"], {"Nat.xor"})
print(f"PY_parity_honest_1: free={p_free['regime']}/{p_free['filteredPrimitiveTargets']}")
print(f"PY_parity_honest_2: prop={p_prop['regime']}/{p_prop['filteredPrimitiveTargets']}")
print(f"PY_parity_honest_3: both={p_both['regime']}/{p_both['parityOk']}")

try:
    ct.check_nat_xor_propext_parity(
        "t_spurious", [], ["propext"], {"Nat.add"}, primitive_targets=["Nat.xor"]
    )
    print("PY_parity_spurious_propext: UNEXPECTED_PASS")
except ct.Failure as err:
    print(f"PY_parity_spurious: rc={err.code} {list(ct.extract_diagnostic_tags(str(err)))}")

try:
    ct.check_nat_xor_propext_parity("t_other", [], ["Quot.sound"], {"Nat.add"})
    print("PY_parity_non_propext_diff: UNEXPECTED_PASS")
except ct.Failure as err:
    print(f"PY_parity_other: rc={err.code} {list(ct.extract_diagnostic_tags(str(err)))}")


def parity_outcome(kernel, external, reachable):
    """One-letter outcome of the production parity check (`?` if unexpected)."""
    try:
        res = ct.check_nat_xor_propext_parity(
            "t", kernel, external, reachable, primitive_targets=["Nat.xor"]
        )
    except ct.Failure as err:
        tags = ct.extract_diagnostic_tags(str(err))
        if err.code != 1 or len(tags) != 1:
            return "?"
        return {"nanodaNatXorPropextMismatch": "X", "forgedExportedAxioms": "E"}.get(tags[0], "?")
    regimes = {"axiom_free": "F", "propext_only": "P", "propext_and_quot_sound": "B", "unexpected": "U"}
    return regimes.get(res["regime"], "?") if res["parityOk"] is True else "?"


# A `propext` disagreement stays a mismatch even when `Nat.xor` IS reachable.
reach_k = parity_outcome(["propext"], [], {"Nat.xor"})
reach_e = parity_outcome([], ["propext"], {"Nat.xor"})
print(f"PY_parity_reachable_xor: kernelOnly={reach_k} externalOnly={reach_e}")


def parity_why(kernel, external, reachable, needle):
    try:
        ct.check_nat_xor_propext_parity(
            "t", kernel, external, reachable, primitive_targets=["Nat.xor"]
        )
    except ct.Failure as err:
        return needle in str(err)
    return False


# Same tag, different branch: pin which reason fired.
reasons = (
    parity_why([], ["propext"], {"Nat.add"}, "via unreachable Nat.xor primitive target"),
    parity_why(["propext"], [], {"Nat.xor"}, "second-kernel axiom parity mismatch"),
    parity_why([], ["propext"], {"Nat.xor"}, "second-kernel axiom parity mismatch"),
)
print(f"PY_parity_reasons: {reasons}")

# Malformed inputs fail closed with the parity tag (never a silent pass).
bad_inputs = [
    lambda: ct.check_nat_xor_propext_parity("", [], [], set()),
    lambda: ct.check_nat_xor_propext_parity("t", [""], [], set()),
    lambda: ct.check_nat_xor_propext_parity("t", [], [7], set()),
    lambda: ct.check_nat_xor_propext_parity("t", [], [], {""}),
    lambda: ct.filter_primitive_targets([""], set()),
    lambda: ct.filter_primitive_targets([None], set()),
]
bad_closed = 0
for thunk in bad_inputs:
    try:
        thunk()
    except ct.Failure as err:
        if err.code == 1 and list(ct.extract_diagnostic_tags(str(err))) == ["nanodaNatXorPropextMismatch"]:
            bad_closed += 1
print(f"PY_parity_bad_inputs: n={len(bad_inputs)} failClosed={bad_closed}")

# Exhaustive decision table over kernel/external axiom subsets and reachability,
# compared cell-for-cell against the Lean `checkNatXorPropextParity` table.
grid_axioms = ["propext", "Quot.sound", "Classical.choice"]
grid_reach = [set(), {"Nat.xor"}, {"Nat.add"}]


def pick(mask):
    return [a for i, a in enumerate(grid_axioms) if (mask >> i) & 1]


py_grid = "".join(
    parity_outcome(pick(km), pick(em), reach)
    for reach in grid_reach for km in range(8) for em in range(8)
)
grid_counts = " ".join(f"{c}={py_grid.count(c)}" for c in "FPBUXE")
print(f"PY_parity_grid: n={len(py_grid)} {grid_counts}")
print(f"PY_parity_grid_equals_lean: {py_grid == manifest['lean_parity_grid']}")


# Live production _validate_olean_parts / _walk_region checks on real disk fixtures.
def run_case(case):
    """Return `(ok, rc, tags, why)` for one on-disk fixture; `why` echoes the
    expected reason text only if the production failure message contains it."""
    why = case.get("why", "")
    try:
        ct._validate_olean_parts(case["module"], case["oleans"], "ep2-test", ir_parts=case["irs"])
    except ct.Failure as err:
        text = str(err)
        tags = sorted(set(ct.extract_diagnostic_tags(text)))
        return False, err.code, tags, (why if why and why in text else f"MISSING<{why}>")
    return True, 0, [], "-"


groups = {}
for case in manifest["olean_cases"]:
    label = case["label"]
    ok, rc, tags, why_text = run_case(case)
    if case.get("group", ""):
        groups.setdefault(case["group"], []).append((label, ok, rc, tags, why_text, case.get("why", "")))
    elif ok:
        print(f"PY_bin_{label}: " + ("ok=true" if case["expect_ok"] else "UNEXPECTED_PASS"))
    else:
        print(f"PY_bin_{label}: ok=false rc={rc}")
        print(f"  tags={tags}")
        print(f"  why={why_text}")

# Table-driven groups: every member must be rejected (exit code 1) for its own
# pinned reason; any member that is not is listed by label.
for group in sorted(groups):
    rows = groups[group]
    bad = [label for label, ok, rc, _, why_text, why in rows if ok or rc != 1 or not why or why_text != why]
    tag_union = sorted({t for _, _, _, tags, _, _ in rows for t in tags})
    print(f"PY_grp_{group}: n={len(rows)} rejected={len(rows) - len(bad)} bad={bad}")
    print(f"  tags={tag_union}")

# Exhaustive 32-vector RFC 3629 UTF-8 boundary parity against Lean's
# `validateUtf8Slice` (exact scalar count or rejection on every boundary).
utf8_vecs = [bytes(v) for v in manifest["utf8_vectors"]]
py_utf8_cells = []
for raw in utf8_vecs:
    try:
        cnt = ct._validate_utf8_bytes(memoryview(raw), 0, len(raw))
        py_utf8_cells.append(str(cnt))
    except ValueError:
        py_utf8_cells.append("E")
py_utf8_grid = "".join(py_utf8_cells)
print(f"PY_utf8_grid: n={len(py_utf8_grid)} ok={len(py_utf8_grid) - py_utf8_grid.count('E')} err={py_utf8_grid.count('E')}")
print(f"PY_utf8_grid_equals_lean: {py_utf8_grid == manifest['lean_utf8_grid']}")

# Live end-to-end `check_trusted.py` `Checker.tool_admission()` and
# `Checker.audit_olean_request()` -> `Checker.inspect()` -> native
# `OleanEnvAuditor` pipeline inside the cleaned-up temporary directory.
import shutil
tmp_root = Path(manifest["tmp_dir"]).resolve()
ct_stage = tmp_root / "ct_stage"
ct_cache = tmp_root / "ct_cache"
ct_stage.mkdir(mode=0o700, exist_ok=True)
ct_cache.mkdir(mode=0o700, exist_ok=True)
lean_bin = Path(manifest["sysroot"]).resolve() / "bin" / "lean"
checker = ct.Checker(repo_root, lean=lean_bin, temp_parent=ct_stage, fast=True, cache_dir=ct_cache)
checker.tool_admission()
# Populate the private `--fast` inspector-bin slot inside `tmp_root` with the
# native `OleanEnvAuditor` compiled from the exact staged source earlier in
# this run, avoiding a duplicate ~80s `-O3` C compile while still exercising
# `_trusted_cache_tree`, `audit_olean_request`, `Checker.inspect`, and live
# native `OleanEnvAuditor` execution end-to-end.
leanc_bin = checker.lean.parent / "leanc"
bin_key = ct.fingerprint({
    "schema": 1,
    "tool": "OleanEnvAuditor",
    "toolchain": ct.TOOLCHAIN,
    "leanSha256": checker.expected_lean_sha,
    "leancSha256": ct.digest(leanc_bin),
    "auditorSha256": checker.olean_auditor_hash,
})
bin_dir = ct_cache / "inspector-bin"
bin_dir.mkdir(mode=0o700, exist_ok=True)
cached_bin = bin_dir / f"OleanEnvAuditor-{bin_key}"
shutil.copyfile(tmp_root / "OleanEnvAuditor", cached_bin)
cached_bin.chmod(0o755)
summary_re = re.compile(r"violation\(s\); ([^)]+)\): ")
e2e_ok = 0
e2e_bad = []
for case in manifest["checker_cases"]:
    label = case["label"]
    req = case["request"]
    expect_ok = case["expect_ok"]
    try:
        verdict = checker.audit_olean_request(req)
        if not expect_ok:
            e2e_bad.append(f"{label}=UNEXPECTED_PASS")
            continue
        if verdict.get("replay") is not True or verdict.get("auditor") != "OleanEnvAuditor":
            e2e_bad.append(f"{label}=BAD_VERDICT")
            continue
        exp_cons = case.get("expect_constructive", 0)
        if exp_cons:
            if verdict.get("constructiveModulesChecked") != exp_cons or "Classical.choice" in verdict.get("axioms", []):
                e2e_bad.append(f"{label}=BAD_CONSTRUCTIVE")
                continue
        if case.get("expect_files", 0) and verdict.get("oleanFilesValidated") < case["expect_files"]:
            e2e_bad.append(f"{label}=BAD_FILES")
            continue
        e2e_ok += 1
    except ct.Failure as err:
        if expect_ok:
            e2e_bad.append(f"{label}=UNEXPECTED_FAIL({err.code})")
            continue
        text = str(err)
        want_summary = case.get("want_summary", "")
        whys = case.get("whys", [case["why"]] if case.get("why") else [])
        if err.code != 1 or err.phase != "olean-audit":
            e2e_bad.append(f"{label}=BAD_RC({err.code}/{err.phase})")
            continue
        if want_summary:
            m = summary_re.search(text)
            got_sum = m.group(1) if m else "NO_SUMMARY"
            if got_sum != want_summary:
                e2e_bad.append(f"{label}=SUMMARY({got_sum}!={want_summary})")
                continue
        else:
            tags = sorted(set(ct.extract_diagnostic_tags(text)))
            want_tags = sorted(case["want_tags"])
            if tags != want_tags:
                e2e_bad.append(f"{label}=TAGS({tags}!={want_tags})")
                continue
        missing = [w for w in whys if w not in text]
        if missing:
            e2e_bad.append(f"{label}=MISSING_WHY({missing})")
        else:
            e2e_ok += 1
print(f"PY_checker_e2e: n={len(manifest['checker_cases'])} ok={e2e_ok} bad={e2e_bad}")
"##

private def harnessSource : String :=
r##"import OleanEnvAuditor
import Anneal.NatBitwise
import Lean.Util.Path
import Lean.Util.CollectAxioms
import Lean.CoreM

open Lean
open OleanEnvAuditor

/-! ### ByteArray & Compacted-Region Patch Helpers (Zero Unsafe Casts) -/

def rU16 (b : ByteArray) (o : Nat) : Nat :=
  (b.get! o).toNat ||| ((b.get! (o + 1)).toNat <<< 8)

def rU32 (b : ByteArray) (o : Nat) : Nat :=
  rU16 b o ||| (rU16 b (o + 2) <<< 16)

def rU64 (b : ByteArray) (o : Nat) : Nat :=
  rU32 b o ||| (rU32 b (o + 4) <<< 32)

def wU16 (b : ByteArray) (o v : Nat) : ByteArray :=
  (b.set! o (v &&& 0xFF).toUInt8).set! (o + 1) ((v >>> 8) &&& 0xFF).toUInt8

def wU32 (b : ByteArray) (o v : Nat) : ByteArray :=
  wU16 (wU16 b o (v &&& 0xFFFF)) (o + 2) ((v >>> 16) &&& 0xFFFF)

def wU64 (b : ByteArray) (o v : Nat) : ByteArray :=
  wU32 (wU32 b o (v &&& 0xFFFFFFFF)) (o + 4) ((v >>> 32) &&& 0xFFFFFFFF)

def pushU16 (b : ByteArray) (v : Nat) : ByteArray :=
  (b.push (v &&& 0xFF).toUInt8).push ((v >>> 8) &&& 0xFF).toUInt8

def pushU32 (b : ByteArray) (v : Nat) : ByteArray :=
  pushU16 (pushU16 b (v &&& 0xFFFF)) ((v >>> 16) &&& 0xFFFF)

def pushU64 (b : ByteArray) (v : Nat) : ByteArray :=
  pushU32 (pushU32 b (v &&& 0xFFFFFFFF)) ((v >>> 32) &&& 0xFFFFFFFF)

def align8 (b : ByteArray) : ByteArray := Id.run do
  let rem := b.size % 8
  if rem == 0 then return b
  let mut out := b
  for _ in [0 : 8 - rem] do
    out := out.push 0
  return out

def baseAddrOf (b : ByteArray) : Nat := rU64 b 80
def rootPtrOf (b : ByteArray) : Nat := rU64 b 88
def rootOffOf (b : ByteArray) : Nat := rootPtrOf b - baseAddrOf b

def isOwnPtr (b : ByteArray) (p : Nat) : Bool :=
  let base := baseAddrOf b
  p % 2 == 0 && p % 8 == 0 && base + 96 <= p && p <= base + b.size - 8

def arrElemsOf (b : ByteArray) (arrPtr : Nat) : Array Nat := Id.run do
  if !isOwnPtr b arrPtr then return #[]
  let o := arrPtr - baseAddrOf b
  let sz := rU64 b (o + 8)
  let mut out : Array Nat := #[]
  for j in [0 : sz] do
    out := out.push (rU64 b (o + 24 + 8 * j))
  return out

def decodeStrAt? (b : ByteArray) (ptr : Nat) : Option String := do
  if !isOwnPtr b ptr then none
  let o := ptr - baseAddrOf b
  if (b.get! (o + 7)).toNat != 249 then none
  let msz := rU64 b (o + 8)
  if msz == 0 || o + 32 + msz > b.size then none
  String.fromUTF8? (b.extract (o + 32) (o + 32 + msz - 1))

def decodeNameAt (b : ByteArray) (ptr : Nat) (fuel : Nat := 128) : Option Name :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if ptr % 2 == 1 then
      if (ptr >>> 1) == 0 then some .anonymous else none
    else if !isOwnPtr b ptr then none
    else
      let o := ptr - baseAddrOf b
      let tag := (b.get! (o + 7)).toNat
      if tag == 1 then do
        let pre ← decodeNameAt b (rU64 b (o + 8)) fuel'
        let s ← decodeStrAt? b (rU64 b (o + 16))
        pure (pre.str s)
      else if tag == 2 then do
        let pre ← decodeNameAt b (rU64 b (o + 8)) fuel'
        let np := rU64 b (o + 16)
        if np % 2 == 1 then pure (pre.num (np >>> 1)) else none
      else none

/-- Walk all reachable own-region object offsets starting from `rootPtr`. -/
def reachableOwnOffsets (b : ByteArray) : Array Nat := Id.run do
  let base := baseAddrOf b
  let sz := b.size
  let root := rootPtrOf b
  if !isOwnPtr b root then return #[]
  let mut seen : Std.HashSet Nat := ({} : Std.HashSet Nat).insert root
  let mut stack : Array Nat := #[root]
  let mut out : Array Nat := #[]
  for _ in [0 : (sz >>> 3) + 1] do
    if stack.isEmpty then return out
    let p := stack.back!
    stack := stack.pop
    let o := p - base
    out := out.push o
    let oth := (b.get! (o + 6)).toNat
    let tag := (b.get! (o + 7)).toNat
    let (n, atO) :=
      if tag <= 243 then (oth, o + 8)
      else if tag == 246 then (rU64 b (o + 8), o + 24)
      else (0, o)
    for j in [0 : n] do
      let c := rU64 b (atO + 8 * j)
      if isOwnPtr b c && c < p && !seen.contains c then
        seen := seen.insert c
        stack := stack.push c
  return out

def findStringOff? (b : ByteArray) (target : String) : Option Nat := Id.run do
  let want := target.toUTF8
  for o in reachableOwnOffsets b do
    if (b.get! (o + 7)).toNat == 249 then
      let msz := rU64 b (o + 8)
      if msz == want.size + 1 && o + 32 + msz <= b.size then
        if b.extract (o + 32) (o + 32 + want.size) == want then
          return some o
  return none

def findNamePtr? (b : ByteArray) (target : Name) : Option Nat := Id.run do
  let base := baseAddrOf b
  for o in reachableOwnOffsets b do
    let tag := (b.get! (o + 7)).toNat
    if tag == 1 || tag == 2 then
      if decodeNameAt b (base + o) == some target then
        return some (base + o)
  return none

def findMpzOff? (b : ByteArray) : Option Nat := Id.run do
  for o in reachableOwnOffsets b do
    if (b.get! (o + 7)).toNat == 250 then
      return some o
  return none

/-- Offset of the first reachable `LeanString` whose text contains `needle`. -/
def findStringContaining? (b : ByteArray) (needle : String) : Option Nat := Id.run do
  for o in reachableOwnOffsets b do
    if (b.get! (o + 7)).toNat == 249 then
      let msz := rU64 b (o + 8)
      if msz >= 1 && o + 32 + msz <= b.size then
        if let some s := String.fromUTF8? (b.extract (o + 32) (o + 32 + msz - 1)) then
          if (s.splitOn needle).length > 1 then
            return some o
  return none

/-- Flip one bit of the little-endian `UInt64` stored at offset `off`. -/
def flipBit (b : ByteArray) (off bit : Nat) : ByteArray :=
  wU64 b off (rU64 b off ^^^ (1 <<< bit))

/-- Offset of the `ConstantInfo` payload object (`AxiomVal`, `DefinitionVal`,
`TheoremVal`, ...) of constant `n` in a single-part `.olean`. -/
def findConstValOff? (b : ByteArray) (n : Name) : Option Nat := Id.run do
  let base := baseAddrOf b
  let cnPtrs := arrElemsOf b (rU64 b (rootOffOf b + 16))
  let ciPtrs := arrElemsOf b (rU64 b (rootOffOf b + 24))
  for h : idx in [0 : cnPtrs.size] do
    if decodeNameAt b cnPtrs[idx] == some n then
      if let some ciPtr := ciPtrs[idx]? then
        return some (rU64 b (ciPtr - base + 8) - base)
  return none

/-- Clear `hasFVar` (bit 40 of `Expr.Data`) on every `app`, `lam`/`forallE`,
and `fvar` node reachable from the `Expr` at `ptr` that carries it, returning
the patched bytes and the number of nodes cleared. -/
def clearHasFVar (b : ByteArray) (ptr : Nat) (fuel : Nat := 64) : ByteArray × Nat :=
  match fuel with
  | 0 => (b, 0)
  | fuel' + 1 =>
    if !isOwnPtr b ptr then (b, 0) else
    let o := ptr - baseAddrOf b
    let tag := (b.get! (o + 7)).toNat
    let (dataOff, kids) : Nat × Array Nat :=
      if tag == 5 then (o + 24, #[rU64 b (o + 8), rU64 b (o + 16)])
      else if tag == 6 || tag == 7 then (o + 32, #[rU64 b (o + 16), rU64 b (o + 24)])
      else if tag == 1 then (o + 16, #[])
      else (0, #[])
    if dataOff == 0 then (b, 0) else
    let v := rU64 b dataOff
    let start : ByteArray × Nat :=
      if (v >>> 40) &&& 1 == 1 then (wU64 b dataOff (v ^^^ (1 <<< 40)), 1) else (b, 0)
    kids.foldl (fun acc k =>
      let (b', n) := clearHasFVar acc.1 k fuel'
      (b', acc.2 + n)) start

def patchStringBytes (b : ByteArray) (strOff : Nat) (payload : Array UInt8)
    (mLength : Nat) : ByteArray := Id.run do
  let mut out := wU64 (wU64 b (strOff + 8) (payload.size + 1)) (strOff + 24) mLength
  for h : i in [0 : payload.size] do
    out := out.set! (strOff + 32 + i) payload[i]
  out := out.set! (strOff + 32 + payload.size) 0
  return out

/-- Relocate a single-layer compacted region by adding `delta` to `baseAddr`,
`rootPtr`, and every own-region pointer (including `LeanMPZ.dp`). -/
def relocateSingleLayer (b : ByteArray) (delta : Nat) : ByteArray := Id.run do
  let oldBase := baseAddrOf b
  let offs := reachableOwnOffsets b
  let mut out := wU64 (wU64 b 80 (oldBase + delta)) 88 (rootPtrOf b + delta)
  for o in offs do
    let oth := (b.get! (o + 6)).toNat
    let tag := (b.get! (o + 7)).toNat
    if tag <= 243 then
      for j in [0 : oth] do
        let c := rU64 b (o + 8 + 8 * j)
        if isOwnPtr b c then
          out := wU64 out (o + 8 + 8 * j) (c + delta)
    else if tag == 246 then
      let msz := rU64 b (o + 8)
      for j in [0 : msz] do
        let c := rU64 b (o + 24 + 8 * j)
        if isOwnPtr b c then
          out := wU64 out (o + 24 + 8 * j) (c + delta)
    else if tag == 250 then
      let dp := rU64 b (o + 16)
      if isOwnPtr b dp then
        out := wU64 out (o + 16) (dp + delta)
  return out

/-- Append a tag-249 `LeanString` to `b`, returning `(b', ptr)`. -/
def appendString (b : ByteArray) (s : String) : ByteArray × Nat := Id.run do
  let base := baseAddrOf b
  let utf8 := s.toUTF8
  let msz := utf8.size + 1
  let cap := ((msz + 7) / 8) * 8
  let mut out := align8 b
  let ptr := base + out.size
  -- Header: m_rc=0, m_cs_sz=0, m_other=0, m_tag=249
  out := pushU32 out 0
  out := pushU16 out 0
  out := out.push 0
  out := out.push 249
  out := pushU64 out msz
  out := pushU64 out cap
  out := pushU64 out s.length
  out := out ++ utf8
  for _ in [0 : cap - utf8.size] do
    out := out.push 0
  return (out, ptr)

/-- Append a `Name.str` (tag 1) with exact hash, returning `(b', ptr, hash)`. -/
def appendNameStr (b : ByteArray) (prePtr : Nat) (preHash : UInt64) (s : String) :
    ByteArray × Nat × UInt64 := Id.run do
  let (b1, sPtr) := appendString b s
  let base := baseAddrOf b1
  let mut out := align8 b1
  let ptr := base + out.size
  let h := mixHash preHash s.hash
  -- Header: m_rc=0, m_cs_sz=32, m_other=2, m_tag=1
  out := pushU32 out 0
  out := pushU16 out 32
  out := out.push 2
  out := out.push 1
  out := pushU64 out prePtr
  out := pushU64 out sPtr
  out := pushU64 out h.toNat
  return (out, ptr, h)

/-- Append a small `Name.num` (tag 2) with exact hash, returning
`(b', ptr, hash)`. -/
def appendNameNum (b : ByteArray) (prePtr : Nat) (preHash : UInt64) (n : Nat) :
    ByteArray × Nat × UInt64 := Id.run do
  let base := baseAddrOf b
  let mut out := align8 b
  let ptr := base + out.size
  let h := mixHash preHash n.toUInt64
  out := pushU32 out 0
  out := pushU16 out 32
  out := out.push 2
  out := out.push 2
  out := pushU64 out prePtr
  out := pushU64 out ((n <<< 1) ||| 1)
  out := pushU64 out h.toNat
  return (out, ptr, h)

/-- Append a 2-field ctor (`Prod`, tag 0, oth 2, cs 24). -/
def appendProd (b : ByteArray) (fstPtr sndPtr : Nat) : ByteArray × Nat := Id.run do
  let base := baseAddrOf b
  let mut out := align8 b
  let ptr := base + out.size
  out := pushU32 out 0
  out := pushU16 out 24
  out := out.push 2
  out := out.push 0
  out := pushU64 out fstPtr
  out := pushU64 out sndPtr
  return (out, ptr)

/-- Append a `LeanArray` (tag 246) holding `elems`. -/
def appendArray (b : ByteArray) (elems : Array Nat) : ByteArray × Nat := Id.run do
  let base := baseAddrOf b
  let mut out := align8 b
  let ptr := base + out.size
  out := pushU32 out 0
  out := pushU16 out 0
  out := out.push 0
  out := out.push 246
  out := pushU64 out elems.size
  out := pushU64 out elems.size
  for e in elems do
    out := pushU64 out e
  return (out, ptr)

/-- Append a new `ModuleData` root cloning slots 0..4 and `isModule` from the
old root, overriding any `some` slot, and update `rootPtr` at offset 88. -/
def appendModuleDataRoot (b : ByteArray)
    (slot1? slot2? slot3? slot4? : Option Nat := none) : ByteArray := Id.run do
  let base := baseAddrOf b
  let ro := rootOffOf b
  let s0 := rU64 b (ro + 8)
  let s1 := slot1?.getD (rU64 b (ro + 16))
  let s2 := slot2?.getD (rU64 b (ro + 24))
  let s3 := slot3?.getD (rU64 b (ro + 32))
  let s4 := slot4?.getD (rU64 b (ro + 40))
  let isMod := b.get! (ro + 48)
  let mut out := align8 b
  let newRoot := base + out.size
  out := pushU32 out 0
  out := pushU16 out 56
  out := out.push 5
  out := out.push 0
  out := pushU64 out s0
  out := pushU64 out s1
  out := pushU64 out s2
  out := pushU64 out s3
  out := pushU64 out s4
  out := out.push isMod
  for _ in [0 : 7] do out := out.push 0
  return wU64 out 88 newRoot

/-- Append an `IR.Decl.extern` (tag 1, 4 object fields, 40 bytes) to `b`. -/
def appendIrExternDecl (b : ByteArray) (fPtr xsPtr tyPtr extPtr : Nat) :
    ByteArray × Nat := Id.run do
  let base := baseAddrOf b
  let mut out := align8 b
  let ptr := base + out.size
  out := pushU32 out 0
  out := pushU16 out 40
  out := out.push 4
  out := out.push 1
  out := pushU64 out fPtr
  out := pushU64 out xsPtr
  out := pushU64 out tyPtr
  out := pushU64 out extPtr
  return (out, ptr)

/-- Append a `List.cons` (tag 1, 2 object fields, 24 bytes) to `b`. -/
def appendListCons (b : ByteArray) (hdPtr tlPtr : Nat) : ByteArray × Nat := Id.run do
  let base := baseAddrOf b
  let mut out := align8 b
  let ptr := base + out.size
  out := pushU32 out 0
  out := pushU16 out 24
  out := out.push 2
  out := out.push 1
  out := pushU64 out hdPtr
  out := pushU64 out tlPtr
  return (out, ptr)

/-- Append a generic constructor (`m_rc=0`, `oth=flds.size`, `tag`) to `b`. -/
def appendCtor (b : ByteArray) (tag : UInt8) (flds : Array Nat) :
    ByteArray × Nat := Id.run do
  let base := baseAddrOf b
  let mut out := align8 b
  let ptr := base + out.size
  out := pushU32 out 0
  out := pushU16 out (8 + 8 * flds.size)
  out := out.push flds.size.toUInt8
  out := out.push tag
  for f in flds do
    out := pushU64 out f
  return (out, ptr)

/-- Append an `Expr.const` (tag 4, 2 object fields, 8-byte `Expr.Data`) with
empty universe list (`List.nil = 1`) and exact `data` word. -/
def appendExprConst (b : ByteArray) (namePtr : Nat) (data : UInt64) :
    ByteArray × Nat := Id.run do
  let base := baseAddrOf b
  let mut out := align8 b
  let ptr := base + out.size
  out := pushU32 out 0
  out := pushU16 out 32
  out := out.push 2
  out := out.push 4
  out := pushU64 out namePtr
  out := pushU64 out 1
  out := pushU64 out data.toNat
  return (out, ptr)

/-- Append a `ScalarArray` (tag 248, `m_other=elemSize`, `msz`, `cap`). -/
def appendScalarArray (b : ByteArray) (elemSize msz cap : Nat) :
    ByteArray × Nat := Id.run do
  let base := baseAddrOf b
  let mut out := align8 b
  let ptr := base + out.size
  out := pushU32 out 0
  out := pushU16 out 0
  out := out.push elemSize.toUInt8
  out := out.push 248
  out := pushU64 out msz
  out := pushU64 out cap
  for _ in [0 : elemSize * cap] do
    out := out.push 0
  return (align8 out, ptr)

/-- Write a real compacted-region `.olean` containing `ds` via `writeModule`
(no unsafe casts) and return its raw bytes. -/
def writeCapOleanDecls (modName : Name) (path : System.FilePath)
    (ds : Array Declaration) : IO ByteArray := do
  let mut env := (← mkEmptyEnvironment).setMainModule modName
  for d in ds do
    env ← IO.ofExcept <|
      (env.addDeclCore 0 0 d none false).mapError fun _ =>
        IO.userError "addDeclCore failed for cap fixture"
  writeModule env path
  IO.FS.readBinFile path

/-- Write a real compacted-region `.olean` containing one `Declaration`. -/
def writeCapOlean (modName : Name) (path : System.FilePath) (d : Declaration) :
    IO ByteArray :=
  writeCapOleanDecls modName path #[d]

/-- 32 exact RFC 3629 UTF-8 boundary byte sequences compared cell-for-cell
between Lean `validateUtf8Slice` and Python `_validate_utf8_bytes`. -/
def utf8BoundaryVectors : Array (Array UInt8) := #[
  #[],                                       -- empty (0 scalars)
  #[0x00],                                   -- embedded NUL
  #[0x01],                                   -- U+0001
  #[0x7F],                                   -- U+007F
  #[0x80],                                   -- stray continuation
  #[0xBF],                                   -- stray continuation high
  #[0xC0, 0xAF],                             -- overlong 2-byte lead C0
  #[0xC1, 0xBF],                             -- overlong 2-byte lead C1
  #[0xC2],                                   -- truncated 2-byte
  #[0xC2, 0x7F],                             -- bad 2-byte cont low
  #[0xC2, 0x80],                             -- U+0080 (min 2-byte)
  #[0xDF, 0xBF],                             -- U+07FF (max 2-byte)
  #[0xDF, 0xC0],                             -- bad 2-byte cont high
  #[0xE0, 0x9F, 0xBF],                       -- overlong 3-byte
  #[0xE0, 0xA0, 0x80],                       -- U+0800 (min 3-byte)
  #[0xE2, 0x82],                             -- truncated 3-byte
  #[0xE2, 0x82, 0x7F],                       -- bad 3-byte 3rd byte
  #[0xED, 0x9F, 0xBF],                       -- U+D7FF (below surrogate)
  #[0xED, 0xA0, 0x80],                       -- U+D800 (first surrogate)
  #[0xED, 0xBF, 0xBF],                       -- U+DFFF (last surrogate)
  #[0xEE, 0x80, 0x80],                       -- U+E000 (above surrogate)
  #[0xEF, 0xBF, 0xBF],                       -- U+FFFF (max 3-byte)
  #[0xF0, 0x8F, 0xBF, 0xBF],                 -- overlong 4-byte
  #[0xF0, 0x90, 0x80, 0x80],                 -- U+10000 (min 4-byte)
  #[0xF0, 0x9F, 0x98],                       -- truncated 4-byte
  #[0xF1, 0x80, 0x7F, 0x80],                 -- bad 4-byte 3rd byte
  #[0xF1, 0x80, 0x80, 0xC0],                 -- bad 4-byte 4th byte
  #[0xF4, 0x8F, 0xBF, 0xBF],                 -- U+10FFFF (max scalar)
  #[0xF4, 0x90, 0x80, 0x80],                 -- U+110000 (out of range)
  #[0xF5, 0x80, 0x80, 0x80],                 -- invalid lead F5
  #[0xFF],                                   -- invalid lead FF
  #[0x41, 0xC3, 0xA9, 0xE2, 0x82, 0xAC, 0xF0, 0x9F, 0x98, 0x80] -- 4 scalars
]

def leanUtf8Grid : String := Id.run do
  let mut out := ""
  for v in utf8BoundaryVectors do
    let bs := ByteArray.mk v
    let ch := match validateUtf8Slice bs 0 bs.size with
      | .ok n => if n < 10 then Char.ofNat (48 + n) else '?'
      | .error _ => 'E'
    out := out.push ch
  return out

/-- Binary `Level.max` shared DAG of depth `d` (tree size `2^(d+1) - 1`). -/
def mkLvlDag (d : Nat) : Level := Id.run do
  let mut l : Level := .zero
  for _ in [0 : d] do
    l := .max l l
  return l

/-- Binary `Syntax.node` shared DAG of depth `d` (tree size `2^(d+1) - 1`). -/
def mkStxDag (d : Nat) : Syntax := Id.run do
  let mut s : Syntax := .missing
  for _ in [0 : d] do
    s := .node .none `k #[s, s]
  return s

/-! ### Subprocess & Auditor Runners -/

/-- Authoritative `tag=count` summary of an auditor rejection
(`... rejected (N violation(s); t1=c1,t2=c2): ...`). Unlike scanning the
rendered violations for bracketed tags, the summary stays complete when the
rendered list is truncated and pins every violation count. -/
def extractTags (msg : String) : String :=
  match msg.splitOn "violation(s); " with
  | _ :: rest :: _ =>
    match rest.splitOn "): " with
    | summary :: _ :: _ => summary
    | _ => "UNPARSED_SUMMARY"
  | _ => "NO_SUMMARY"

def compileFixture (leanBin : String) (dir : System.FilePath) (modName : String)
    (src : String) (extraPath : String) : IO Unit := do
  IO.FS.createDirAll dir
  let leanFile := dir / s!"{modName}.lean"
  let oleanFile := dir / s!"{modName}.olean"
  IO.FS.writeFile leanFile src
  let out ← IO.Process.output {
    cmd := leanBin
    args := #["-R", dir.toString, "-o", oleanFile.toString, leanFile.toString]
    env := #[("LEAN_PATH", some extraPath)]
  }
  if out.exitCode != 0 then
    throw <| IO.userError s!"compile {modName} failed ({out.exitCode}): {out.stdout}\n{out.stderr}"

def copyModParts (srcDir dstDir : System.FilePath) (modName : String)
    (isModule : Bool) : IO (Array System.FilePath × Array System.FilePath) := do
  IO.FS.createDirAll dstDir
  let olExts := if isModule then #["olean", "olean.server", "olean.private"] else #["olean"]
  let irExts := if isModule then #["ir.sig", "ir"] else #[]
  let mut olPaths : Array System.FilePath := #[]
  for ext in olExts do
    let sp := srcDir / s!"{modName}.{ext}"
    let dp := dstDir / s!"{modName}.{ext}"
    IO.FS.writeBinFile dp (← IO.FS.readBinFile sp)
    olPaths := olPaths.push dp
  let mut irPaths : Array System.FilePath := #[]
  for ext in irExts do
    let sp := srcDir / s!"{modName}.{ext}"
    let dp := dstDir / s!"{modName}.{ext}"
    IO.FS.writeBinFile dp (← IO.FS.readBinFile sp)
    irPaths := irPaths.push dp
  return (olPaths, irPaths)

def runAuditorCLI (_leanBin : String) (auditorBin : System.FilePath) (_childPath : String)
    (sysroot : String) (workDir : System.FilePath) (label : String)
    (artifacts : Array (String × Array System.FilePath × Array System.FilePath))
    (roots modules : Array String)
    (axioms : Array (String × String) := #[("propext", "Init.Core"), ("Quot.sound", "Init.Prelude")])
    (allowClassicalChoice : Bool := false)
    (constructiveModules : Array String := #[])
    (toolchainRoots : Array String := #["Init", "Std"]) :
    IO (UInt32 × Bool × String × String × Bool) := do
  let reqPath := workDir / s!"{label}.req.json"
  let resPath := workDir / s!"{label}.res.json"
  -- A stale result of an earlier request can never stand in for this one.
  if ← resPath.pathExists then
    throw <| IO.userError s!"duplicate auditor request label {label}"
  let artsJson := Json.arr <| artifacts.map fun (m, ols, irs) =>
    Json.arr #[toJson m, Json.arr #[Json.arr (ols.map (toJson ·.toString)),
                                    Json.arr (irs.map (toJson ·.toString))]]
  let axsJson := Json.arr <| axioms.map fun (a, om) => Json.arr #[toJson a, toJson om]
  let req := Json.mkObj [
    ("mode", toJson "olean-audit"),
    ("sysroot", toJson sysroot),
    ("foundation", toJson (#[] : Array String)),
    ("artifacts", artsJson),
    ("roots", toJson roots),
    ("modules", toJson modules),
    ("axioms", axsJson),
    ("allowClassicalChoice", toJson allowClassicalChoice),
    ("constructiveModules", toJson constructiveModules),
    ("toolchainRoots", toJson toolchainRoots),
    ("scope", toJson label)
  ]
  IO.FS.writeFile reqPath req.compress
  -- Run the native compiled `OleanEnvAuditor` binary with `LEAN_PATH` unset,
  -- matching production `check_trusted.py`'s isolated child environment.
  let out ← IO.Process.output {
    cmd := auditorBin.toString
    args := #[reqPath.toString, resPath.toString]
    env := #[("LEAN_PATH", none)]
  }
  let resText ← IO.FS.readFile resPath
  let resJson ← IO.ofExcept (Json.parse resText)
  let ok := (resJson.getObjValAs? Bool "ok").toOption.getD false
  -- Fail-closed protocol invariants, enforced on EVERY invocation: an accepted
  -- audit exits 0, and a rejection is a `policy` verdict with exit code 1. An
  -- operational failure (exit code 2), a crash, or a signal is never counted
  -- as a detection.
  if ok then
    unless out.exitCode == 0 do
      throw <| IO.userError s!"{label}: accepted audit exited {out.exitCode}"
    let replay := match resJson.getObjVal? "result" with
      | .ok r => (r.getObjValAs? Bool "replay").toOption.getD false
      | .error _ => false
    return (out.exitCode, true, "ok", "none", replay)
  else
    let cat := (resJson.getObjValAs? String "category").toOption.getD ""
    let msg := (resJson.getObjValAs? String "message").toOption.getD ""
    unless out.exitCode == 1 && cat == "policy" do
      throw <| IO.userError
        s!"{label}: non-policy rejection rc={out.exitCode} cat={cat}: {msg}"
    return (out.exitCode, false, cat, extractTags msg, false)

/-- `needle` if the auditor message recorded for request `label` contains it
(pinning WHY a fixture was rejected, not merely its diagnostic tag). -/
def cliWhy (workDir : System.FilePath) (label needle : String) : IO String := do
  let resText ← IO.FS.readFile (workDir / s!"{label}.res.json")
  let resJson ← IO.ofExcept (Json.parse resText)
  let msg := (resJson.getObjValAs? String "message").toOption.getD ""
  return if (msg.splitOn needle).length > 1 then needle else s!"MISSING<{needle}>"

def binErrTag : Except Violation α → String
  | .ok _ => "OK"
  | .error v => v.tag

/-- `tag/needle` for a rejection whose detail text contains `needle`. -/
def binWhy (r : Except Violation α) (needle : String) : String :=
  match r with
  | .ok _ => "OK"
  | .error v =>
    if (v.detail.splitOn needle).length > 1 then s!"{v.tag}/{needle}"
    else s!"{v.tag}/MISSING<{needle}>"

/-- Like `binWhy`, but the detail must also carry NO `: <reason>` suffix, which
separates a bare object-shape rejection from a UTF-8 rejection of the same
object (whose detail shares the shape prefix). -/
def binWhyBare (r : Except Violation α) (needle : String) : String :=
  match r with
  | .ok _ => "OK"
  | .error v =>
    if (v.detail.splitOn needle).length > 1 && (v.detail.splitOn ": ").length == 1 then
      s!"{v.tag}/{needle}"
    else s!"{v.tag}/MISSING<{needle} without suffix>"

/-- Exhaustive `checkNatXorPropextParity` decision table (one letter per cell)
over all kernel/external subsets of three axioms and three reachability sets,
in the same cell order as the Python `check_nat_xor_propext_parity` table. -/
def leanParityGrid : String := Id.run do
  let axs : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]
  let reach : Array NameSet :=
    #[{}, NameSet.empty.insert ``Nat.xor, NameSet.empty.insert ``Nat.add]
  let pick (mask : Nat) : Array Name :=
    (Array.range 3).filterMap fun i => if (mask >>> i) &&& 1 == 1 then axs[i]? else none
  let mut grid := ""
  for r in reach do
    for km in [0 : 8] do
      for em in [0 : 8] do
        let c := match checkNatXorPropextParity `t (pick km) (pick em) r #[``Nat.xor] with
          | .ok .axiomFree => 'F'
          | .ok .propextOnly => 'P'
          | .ok .propextAndQuotSound => 'B'
          | .ok .unexpected => 'U'
          | .error v =>
            if v.tag == "nanodaNatXorPropextMismatch" then 'X'
            else if v.tag == "forgedExportedAxioms" then 'E' else '?'
        grid := grid.push c
  return grid

def exceptOkEq [BEq α] (r : Except ε α) (want : α) : Bool :=
  match r with
  | .ok v => v == want
  | .error _ => false

def mkPyCase (label modName : String) (ols irs : Array System.FilePath) (expectOk : Bool)
    (why : String := "") (group : String := "") : Json :=
  Json.mkObj [
    ("label", toJson label),
    ("module", toJson modName),
    ("oleans", toJson (ols.map (·.toString))),
    ("irs", toJson (irs.map (·.toString))),
    ("expect_ok", toJson expectOk),
    ("why", toJson why),
    ("group", toJson group)
  ]

structure HarnessCtx where
  tmpDir : System.FilePath
  repoDir : System.FilePath
  sysroot : String
  childPath : String
  leanBin : String
  runnerPath : System.FilePath
  reqDir : System.FilePath
  env : Environment

/-! ### Full Live 6-Vector Test Execution -/

def runVQ1 (ctx : HarnessCtx) : CoreM (Array Json) := do
  let { tmpDir, sysroot, childPath, leanBin, runnerPath, reqDir, env, .. } := ctx
  let savedSP ← searchPathRef.get
  let pyCases : Array Json := #[]

  -- V-Q1: .quotInfo Payload Tamper, Aliasing, & Canonical 4-Primitive Control
  let vq1Src := tmpDir / "vq1_src"
  compileFixture leanBin vq1Src "VQ1Fake"
    "prelude\nimport Init.Prelude\naxiom fakeQuot : False\n" childPath
  compileFixture leanBin vq1Src "VQ1Alias"
    "prelude\nimport Init.Prelude\ndef alpha : Nat := 1\ndef beta : Nat := 2\n" childPath

  -- V-Q1a: Flip ConstantInfo tag 0 -> 4 (QuotVal) on `fakeQuot : False`.
  let fakeOrig ← IO.FS.readBinFile (vq1Src / "VQ1Fake.olean")
  let fakeCiPtrs := arrElemsOf fakeOrig (rU64 fakeOrig (rootOffOf fakeOrig + 24))
  let fakeCiOff := fakeCiPtrs[0]! - baseAddrOf fakeOrig
  let fakeValOff := rU64 fakeOrig (fakeCiOff + 8) - baseAddrOf fakeOrig
  let fakeQuotBytes := fakeOrig.set! (fakeCiOff + 7) 4
  let fakeQuotBadKind := fakeQuotBytes.set! (fakeValOff + 16) 9

  let vq1QuotDir := tmpDir / "vq1_forged_quot"
  IO.FS.createDirAll vq1QuotDir
  let vq1QuotPath := vq1QuotDir / "VQ1Fake.olean"
  IO.FS.writeBinFile vq1QuotPath fakeQuotBytes
  let binQ1 := binErrTag (validateOleanBinaryChain `VQ1Fake #[fakeQuotBytes] #[] false)
  let (rcQ1, okQ1, catQ1, tagsQ1, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vq1_forged_quot" #[("VQ1Fake", #[vq1QuotPath], #[])] #["VQ1Fake"] #["VQ1Fake"]
  let whyQ1 ← cliWhy reqDir "vq1_forged_quot"
    "non-toolchain .quotInfo declaration fakeQuot rejected pre-importModules"
  let binQ1Honest := binErrTag (validateOleanBinaryChain `VQ1Fake #[fakeOrig] #[])
  IO.println s!"VQ1_untampered_bin: {binQ1Honest}"
  IO.println s!"VQ1_forged_quot: bin={binQ1} rc={rcQ1} ok={okQ1} cat={catQ1}"
  IO.println s!"  tags={tagsQ1}"
  IO.println s!"  why={whyQ1}"

  -- V-Q1a2: Out-of-range QuotKind = 9, and a non-canonical `QuotVal` judged
  -- under the `Init.Prelude` allowance (name/kind/levelParams schema).
  let binQ1Kind := binWhy (validateOleanBinaryChain `VQ1Fake #[fakeQuotBadKind] #[] true)
    "out-of-range QuotKind=9"
  let binQ1NonCanon := binWhy (validateOleanBinaryChain `VQ1Fake #[fakeQuotBytes] #[] true)
    "non-canonical .quotInfo declaration fakeQuot"
  IO.println s!"VQ1_forged_quot_bad_kind: bin={binQ1Kind}"
  IO.println s!"VQ1_forged_quot_non_canonical:"
  IO.println s!"  bin={binQ1NonCanon}"

  -- V-Q1a3: Load real mutated VQ1Fake.olean via importModules and check
  -- live loaded QuotVal with OleanEnvAuditor.validateQuotInfo.
  let loadedQuotVal : QuotVal ← try
      searchPathRef.set [System.FilePath.mk sysroot / "lib" / "lean"]
      let arts : NameMap ImportArtifacts :=
        ({} : NameMap ImportArtifacts).insert `VQ1Fake (.ofArrays #[#[vq1QuotPath], #[]])
      let qEnv ← importModules #[{ module := `VQ1Fake }] {} (trustLevel := 0)
        (plugins := #[]) (loadExts := false) (level := .private) (arts := arts)
      match qEnv.find? `fakeQuot with
      | some (.quotInfo qv) => pure qv
      | _ => throwError "expected loaded .quotInfo for fakeQuot"
    finally
      searchPathRef.set savedSP
  let vq1InMemNonTool := binWhy (validateQuotInfo `VQ1Fake false loadedQuotVal)
    "forbidden outside pinned Init.Prelude"
  let vq1InMemFakePrelude := binWhy (validateQuotInfo `Init.Prelude true loadedQuotVal)
    "canonical Init.Prelude Quot primitive schema"
  let badCanonQuot : QuotVal :=
    { name := ``Quot, levelParams := [`u], type := .sort .zero, kind := .type }
  let vq1BadCanon := binWhy (validateQuotInfo `Init.Prelude true badCanonQuot)
    "canonical Init.Prelude Quot primitive schema"
  -- Subtle non-canonical QuotVal variants derived from live `Init.Prelude`
  -- `Quot`/`Quot.lift`: wrong kind, swapped levelParams, explicit vs implicit
  -- binder (`==` ignores BinderInfo; `Expr.equal` does not), open fvar, and
  -- unbound Level.param.
  let some (.quotInfo liveQuot) := env.find? ``Quot
    | throwError "expected live Quot in env"
  let some (.quotInfo liveQuotLift) := env.find? ``Quot.lift
    | throwError "expected live Quot.lift in env"
  let qWrongKind : QuotVal := { liveQuot with kind := .ctor }
  let qSwapLp : QuotVal := { liveQuotLift with levelParams := [`v, `u] }
  let explicitQuotTy : Expr := match liveQuot.type with
    | .forallE n d b _ => .forallE n d b .default
    | e => e
  let qExplicit : QuotVal := { liveQuot with type := explicitQuotTy }
  let qOpenFv : QuotVal := { liveQuot with type := .fvar ⟨`x⟩ }
  let qUnbLp : QuotVal := { liveQuot with type := .sort (.param `v) }
  let explicitBeqTrue : Bool := explicitQuotTy == liveQuot.type
  let canonNeed := "canonical Init.Prelude Quot primitive schema"
  let vq1Subtle := #[
    ("wrongKind", binWhy (validateQuotInfo `Init.Prelude true qWrongKind) canonNeed,
      s!"forgedQuotInfo/{canonNeed}"),
    ("swapLp", binWhy (validateQuotInfo `Init.Prelude true qSwapLp) canonNeed,
      s!"forgedQuotInfo/{canonNeed}"),
    ("explicitBinder", binWhy (validateQuotInfo `Init.Prelude true qExplicit) canonNeed,
      s!"forgedQuotInfo/{canonNeed}"),
    ("openFVar", binWhy (validateQuotInfo `Init.Prelude true qOpenFv)
      "undeclared free variable x",
      "undeclaredFVar/undeclared free variable x"),
    ("unboundLp", binWhy (validateQuotInfo `Init.Prelude true qUnbLp)
      "unbound Level.param v",
      "forgedLevelMData/unbound Level.param v")
  ]
  let vq1SubtleBad := vq1Subtle.filterMap fun (lbl, got, want) =>
    if got == want then none else some s!"{lbl}={got}"
  IO.println s!"VQ1_inmem_quot: isCanonLoaded={isCanonicalQuotVal loadedQuotVal}"
  IO.println s!"  nonTool={vq1InMemNonTool}"
  IO.println s!"  fakePre={vq1InMemFakePrelude}"
  IO.println s!"  badCanon={vq1BadCanon}"
  IO.println s!"VQ1_inmem_subtle: n={vq1Subtle.size} bad={vq1SubtleBad} beqIgnoresBI={explicitBeqTrue}"

  -- V-Q1b: constNames/constants alias mismatch, duplicate, length mismatch.
  let aliasOrig ← IO.FS.readBinFile (vq1Src / "VQ1Alias.olean")
  let aliasCnArrOff := rU64 aliasOrig (rootOffOf aliasOrig + 16) - baseAddrOf aliasOrig
  let aliasCiArrOff := rU64 aliasOrig (rootOffOf aliasOrig + 24) - baseAddrOf aliasOrig
  let cn0 := rU64 aliasOrig (aliasCnArrOff + 24)
  let cn1 := rU64 aliasOrig (aliasCnArrOff + 32)
  let ci0 := rU64 aliasOrig (aliasCiArrOff + 24)
  let aliasSwapped := wU64 (wU64 aliasOrig (aliasCnArrOff + 24) cn1) (aliasCnArrOff + 32) cn0
  let aliasDup := wU64 (wU64 aliasOrig (aliasCnArrOff + 32) cn0) (aliasCiArrOff + 32) ci0
  let aliasShort := wU64 aliasOrig (aliasCnArrOff + 8) 1

  let vq1SwapDir := tmpDir / "vq1_alias_swap"
  IO.FS.createDirAll vq1SwapDir
  let vq1SwapPath := vq1SwapDir / "VQ1Alias.olean"
  IO.FS.writeBinFile vq1SwapPath aliasSwapped
  let (_, okSwap, _, tagsSwap, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vq1_alias_swap" #[("VQ1Alias", #[vq1SwapPath], #[])] #["VQ1Alias"] #["VQ1Alias"]

  let vq1DupDir := tmpDir / "vq1_alias_dup"
  IO.FS.createDirAll vq1DupDir
  let vq1DupPath := vq1DupDir / "VQ1Alias.olean"
  IO.FS.writeBinFile vq1DupPath aliasDup
  let (_, okDup, _, tagsDup, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vq1_alias_dup" #[("VQ1Alias", #[vq1DupPath], #[])] #["VQ1Alias"] #["VQ1Alias"]

  let binShort := binWhy (validateOleanBinaryChain `VQ1Alias #[aliasShort] #[] false)
    "constNames.size (1) != constants.size (2)"
  let whySwap ← cliWhy reqDir "vq1_alias_swap"
    "constNames[0]=beta aliases constants[0].name=alpha"
  let whyDup ← cliWhy reqDir "vq1_alias_dup" "intra-part duplicate constant alpha"
  let binAliasHonest := binErrTag (validateOleanBinaryChain `VQ1Alias #[aliasOrig] #[])
  IO.println s!"VQ1_alias_untampered_bin: {binAliasHonest}"
  IO.println s!"VQ1_alias_swap: bin={binErrTag (validateOleanBinaryChain `VQ1Alias #[aliasSwapped] #[] false)} ok={okSwap}"
  IO.println s!"  tags={tagsSwap}"
  IO.println s!"  why={whySwap}"
  IO.println s!"VQ1_dup_const: bin={binErrTag (validateOleanBinaryChain `VQ1Alias #[aliasDup] #[] false)} ok={okDup}"
  IO.println s!"  tags={tagsDup}"
  IO.println s!"  why={whyDup}"
  IO.println s!"VQ1_short_const_names:"
  IO.println s!"  bin={binShort}"

  -- V-Q1c: Honest canonical 4-primitive Init.Prelude Quot positive control.
  let mut canonAllOk := true
  let mut nonPreludeRejected := true
  for qn in #[``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind] do
    match env.find? qn with
    | some (.quotInfo qv) =>
      if !isCanonicalQuotVal qv then canonAllOk := false
      if !(validateQuotInfo `Init.Prelude true qv).isOk then canonAllOk := false
      if binErrTag (validateQuotInfo `NotPrelude false qv) != "forgedQuotInfo" then
        nonPreludeRejected := false
      if binErrTag (validateQuotInfo `Init.Prelude false qv) != "forgedQuotInfo" then
        nonPreludeRejected := false
    | _ => canonAllOk := false
  IO.println s!"VQ1_canonical_4_control: allOk={canonAllOk} nonPreludeRejected={nonPreludeRejected}"
  return pyCases

def runVM2 (ctx : HarnessCtx) : CoreM (Array Json × Expr) := do
  let { tmpDir, sysroot, childPath, leanBin, runnerPath, reqDir, .. } := ctx
  let savedSP ← searchPathRef.get
  let mut pyCases : Array Json := #[]
  -- V-M2: Expr.Data / Level.Data / Name.hash / Safety / MPZ / Twin / Caps
  let vm2Src := tmpDir / "vm2_src"
  compileFixture leanBin vm2Src "VM2Base"
    ("prelude\nimport Init.Prelude\n" ++
     "def vm2Id.{u, v} (α : Sort u) (_ : Sort v) (x : α) : α := x\n" ++
     "def vm2Big : Nat := 1000000000000000000000000000000\n") childPath
  let vm2Orig ← IO.FS.readBinFile (vm2Src / "VM2Base.olean")
  let vm2Base := baseAddrOf vm2Orig
  let vm2CnPtrs := arrElemsOf vm2Orig (rU64 vm2Orig (rootOffOf vm2Orig + 16))
  let vm2CiPtrs := arrElemsOf vm2Orig (rU64 vm2Orig (rootOffOf vm2Orig + 24))
  let mut vm2IdCiOff : Option Nat := none
  for h : idx in [0 : vm2CnPtrs.size] do
    if decodeNameAt vm2Orig vm2CnPtrs[idx] == some `vm2Id then
      vm2IdCiOff := some (vm2CiPtrs[idx]! - vm2Base)
  let some idCiOff := vm2IdCiOff | throwError "vm2Id not found in VM2Base.olean"
  let idDefValOff := rU64 vm2Orig (idCiOff + 8) - vm2Base
  let idCvOff := rU64 vm2Orig (idDefValOff + 8) - vm2Base
  let idNameOff := rU64 vm2Orig (idCvOff + 8) - vm2Base
  let idLpPtr := rU64 vm2Orig (idCvOff + 16)
  let idLpOff := idLpPtr - vm2Base
  let idLpTailOff := rU64 vm2Orig (idLpOff + 16) - vm2Base
  let idTypeOff := rU64 vm2Orig (idCvOff + 24) - vm2Base -- forallE (tag 7, data at +32)
  let idDomOff := rU64 vm2Orig (idTypeOff + 16) - vm2Base -- sort (tag 3, data at +16)
  let idLvlOff := rU64 vm2Orig (idDomOff + 8) - vm2Base -- Level.param `u (tag 4, data at +16)

  -- V-M2a: Flipped Expr.Data (hash bit, hasFVar bit, approxDepth bit).
  let exprHashFlip := wU64 vm2Orig (idTypeOff + 32) (rU64 vm2Orig (idTypeOff + 32) ^^^ 1)
  let exprHasFVarFlip := wU64 vm2Orig (idTypeOff + 32) (rU64 vm2Orig (idTypeOff + 32) ^^^ (1 <<< 40))
  let exprDepthFlip := wU64 vm2Orig (idTypeOff + 32) (rU64 vm2Orig (idTypeOff + 32) ^^^ (1 <<< 32))
  let vm2ExprDir := tmpDir / "vm2_expr_mdata"
  IO.FS.createDirAll vm2ExprDir
  let vm2ExprPath := vm2ExprDir / "VM2Base.olean"
  IO.FS.writeBinFile vm2ExprPath exprHasFVarFlip
  let (_, okEM, _, tagsEM, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vm2_expr_mdata" #[("VM2Base", #[vm2ExprPath], #[])] #["VM2Base"] #["VM2Base"]
  let whyEM ← cliWhy reqDir "vm2_expr_mdata" "forged Expr.m_data (tag=7)"
  pyCases := pyCases.push
    (mkPyCase "vm2_untampered" "VM2Base" #[vm2Src / "VM2Base.olean"] #[] true)
  let binVm2Honest := binErrTag (validateOleanBinaryChain `VM2Base #[vm2Orig] #[])
  IO.println s!"VM2_untampered_bin: {binVm2Honest}"
  IO.println s!"VM2_expr_mdata: hash={binErrTag (validateOleanBinaryChain `VM2Base #[exprHashFlip] #[])} depth={binErrTag (validateOleanBinaryChain `VM2Base #[exprDepthFlip] #[])}"
  IO.println s!"  ok={okEM} tags={tagsEM}"
  IO.println s!"  why={whyEM}"

  -- Single-bit flips across every cached field class, each rejected for its
  -- own reason. `Expr.Data`: hash, approxDepth, hasFVar, hasExprMVar,
  -- hasLevelMVar, hasLevelParam, looseBVarRange (on the parent `forallE` and
  -- on its child `sort` domain). `Level.Data`: hash, hasMVar, hasParam, depth.
  let flipHits (off : Nat) (bits : Array Nat) (tag needle : String) : Nat :=
    (bits.filter fun bit =>
      binWhy (validateOleanBinaryChain `VM2Base #[flipBit vm2Orig off bit] #[]) needle
        == s!"{tag}/{needle}").size
  let exprBits := #[0, 32, 40, 41, 42, 43, 44]
  let parentHits := flipHits (idTypeOff + 32) exprBits "forgedExprMData" "forged Expr.m_data (tag=7)"
  let childHits := flipHits (idDomOff + 16) exprBits "forgedExprMData" "forged Expr.m_data (tag=3)"
  let levelHits := flipHits (idLvlOff + 16) #[0, 32, 33, 40] "forgedLevelMData" "forged Level.m_data"
  IO.println s!"VM2_data_bits: parent={parentHits}/7 child={childHits}/7 level={levelHits}/4"

  -- V-M2b: Flipped Level.Data, duplicate levelParams, unbound Level.param.
  let lvlFlip := wU64 vm2Orig (idLvlOff + 16) (rU64 vm2Orig (idLvlOff + 16) ^^^ 1)
  let lpDupBytes := wU64 vm2Orig (idLpTailOff + 8) (rU64 vm2Orig (idLpOff + 8))
  let lpUnboundBytes := wU64 vm2Orig (idCvOff + 16) 1 -- List.nil while type uses `u
  let vm2LvlDir := tmpDir / "vm2_level_mdata"
  IO.FS.createDirAll vm2LvlDir
  let vm2LvlPath := vm2LvlDir / "VM2Base.olean"
  IO.FS.writeBinFile vm2LvlPath lvlFlip
  let (_, okLM, _, tagsLM, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vm2_level_mdata" #[("VM2Base", #[vm2LvlPath], #[])] #["VM2Base"] #["VM2Base"]
  let whyLM ← cliWhy reqDir "vm2_level_mdata" "forged Level.m_data"
  let binDupLp := binWhy (validateOleanBinaryChain `VM2Base #[lpDupBytes] #[])
    "duplicate level parameter u in vm2Id"
  let binUnbLp := binWhy (validateOleanBinaryChain `VM2Base #[lpUnboundBytes] #[])
    "unbound Level.param"
  IO.println s!"VM2_level_mdata: ok={okLM} tags={tagsLM}"
  IO.println s!"  why={whyLM}"
  IO.println s!"  dupLp={binDupLp}"
  IO.println s!"  unbLp={binUnbLp}"

  -- V-M2c: Flipped Name.hash.
  let nameHashFlip := wU64 vm2Orig (idNameOff + 24) (rU64 vm2Orig (idNameOff + 24) ^^^ 1)
  let vm2NameDir := tmpDir / "vm2_name_hash"
  IO.FS.createDirAll vm2NameDir
  let vm2NamePath := vm2NameDir / "VM2Base.olean"
  IO.FS.writeBinFile vm2NamePath nameHashFlip
  let (_, okNH, _, tagsNH, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vm2_name_hash" #[("VM2Base", #[vm2NamePath], #[])] #["VM2Base"] #["VM2Base"]
  let whyNH ← cliWhy reqDir "vm2_name_hash" "forged Name.str hash on vm2Id"
  -- `Name.hash` on a universe parameter name and on a binder name.
  let lpNameOff := rU64 vm2Orig (idLpOff + 8) - vm2Base
  let binderNameOff := rU64 vm2Orig (idTypeOff + 8) - vm2Base
  let binLpName := binWhy (validateOleanBinaryChain `VM2Base
    #[flipBit vm2Orig (lpNameOff + 24) 0] #[]) "forged Name.str hash on u"
  let binBinderName := binWhy (validateOleanBinaryChain `VM2Base
    #[flipBit vm2Orig (binderNameOff + 24) 0] #[]) "forged Name.str hash on α"
  IO.println s!"VM2_name_hash: bin={binErrTag (validateOleanBinaryChain `VM2Base #[nameHashFlip] #[])} ok={okNH}"
  IO.println s!"  tags={tagsNH}"
  IO.println s!"  why={whyNH}"
  IO.println s!"  levelParam={binLpName}"
  IO.println s!"  binder={binBinderName}"

  -- V-M2d: Out-of-range DefinitionVal.safety = 7.
  let badSafety := vm2Orig.set! (idDefValOff + 40) 7
  let vm2SafeDir := tmpDir / "vm2_bad_safety"
  IO.FS.createDirAll vm2SafeDir
  let vm2SafePath := vm2SafeDir / "VM2Base.olean"
  IO.FS.writeBinFile vm2SafePath badSafety
  let (_, okSF, _, tagsSF, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vm2_bad_safety" #[("VM2Base", #[vm2SafePath], #[])] #["VM2Base"] #["VM2Base"]
  let whySF ← cliWhy reqDir "vm2_bad_safety" "out-of-range DefinitionVal.safety=7"
  IO.println s!"VM2_bad_safety: bin={binErrTag (validateOleanBinaryChain `VM2Base #[badSafety] #[])} ok={okSF}"
  IO.println s!"  tags={tagsSF}"
  IO.println s!"  why={whySF}"

  -- Other out-of-range scalars: `BinderInfo`, scalar `ReducibilityHints`,
  -- the `ModuleData.isModule` byte, and an `Import` flag byte.
  let impPtrs := arrElemsOf vm2Orig (rU64 vm2Orig (rootOffOf vm2Orig + 8))
  let some imp0Ptr := impPtrs[0]? | throwError "VM2Base.olean has no imports"
  let isModBytes := vm2Orig.set! (rootOffOf vm2Orig + 48) 2
  let scalarRows : Array (String × ByteArray × String) := #[
    ("binder_info", vm2Orig.set! (idTypeOff + 40) 9, "invalid BinderInfo scalar 9"),
    ("reducibility_hints", wU64 vm2Orig (idDefValOff + 24) 11,
      "invalid scalar ReducibilityHints 5"),
    ("is_module", isModBytes, "invalid ModuleData.isModule Bool scalar byte"),
    ("import_flag", vm2Orig.set! (imp0Ptr - vm2Base + 16) 2, "invalid Import header/Bool")]
  let scalarBad := scalarRows.filterMap fun (label, bytes, needle) =>
    if binWhy (validateOleanBinaryChain `VM2Base #[bytes] #[]) needle
        == s!"malformedOleanRegion/{needle}" then none else some label
  let isModDir := tmpDir / "vm2_is_module_byte"
  IO.FS.createDirAll isModDir
  IO.FS.writeBinFile (isModDir / "VM2Base.olean") isModBytes
  pyCases := pyCases.push (mkPyCase "vm2_is_module_byte" "VM2Base"
    #[isModDir / "VM2Base.olean"] #[] false "invalid isModule Bool scalar" "region_objects")
  IO.println s!"VM2_scalar_ranges: n={scalarRows.size} bad={scalarBad}"

  -- V-M2e: Non-canonical LeanMPZ (zero top limb) & self-overlapping LeanMPZ.
  let some mpzOff := findMpzOff? vm2Orig | throwError "LeanMPZ not found in VM2Base.olean"
  let mpzSize := rU32 vm2Orig (mpzOff + 12)
  let mpzAbs := if mpzSize >= 2147483648 then 4294967296 - mpzSize else mpzSize
  let mpzDp := rU64 vm2Orig (mpzOff + 16)
  let mpzTopOff := mpzDp - vm2Base + 8 * (mpzAbs - 1)
  let mpzZeroTop := wU64 vm2Orig mpzTopOff 0
  let mpzSelfOverlap :=
    wU64 (wU32 (wU32 vm2Orig (mpzOff + 8) 1) (mpzOff + 12) 1) (mpzOff + 16) (vm2Base + mpzOff)
  let vm2Mpz1Dir := tmpDir / "vm2_mpz_zerotop"
  IO.FS.createDirAll vm2Mpz1Dir
  let vm2Mpz1Path := vm2Mpz1Dir / "VM2Base.olean"
  IO.FS.writeBinFile vm2Mpz1Path mpzZeroTop
  let (_, okM1, _, tagsM1, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vm2_mpz_zerotop" #[("VM2Base", #[vm2Mpz1Path], #[])] #["VM2Base"] #["VM2Base"]
  pyCases := pyCases.push (mkPyCase "vm2_mpz_zerotop" "VM2Base" #[vm2Mpz1Path] #[] false
    "invalid object (tag 250)")

  let vm2Mpz2Dir := tmpDir / "vm2_mpz_overlap"
  IO.FS.createDirAll vm2Mpz2Dir
  let vm2Mpz2Path := vm2Mpz2Dir / "VM2Base.olean"
  IO.FS.writeBinFile vm2Mpz2Path mpzSelfOverlap
  let (_, okM2, _, tagsM2, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vm2_mpz_overlap" #[("VM2Base", #[vm2Mpz2Path], #[])] #["VM2Base"] #["VM2Base"]
  pyCases := pyCases.push (mkPyCase "vm2_mpz_overlap" "VM2Base" #[vm2Mpz2Path] #[] false
    "invalid object (tag 250)")
  let whyM1 ← cliWhy reqDir "vm2_mpz_zerotop" "invalid object (tag=250)"
  let whyM2 ← cliWhy reqDir "vm2_mpz_overlap" "invalid object (tag=250)"
  -- Typed `Nat` literal checks: a negative `LeanMPZ` and a boxed `LeanMPZ`
  -- that fits a scalar are both non-canonical `Nat` encodings.
  let binMpzNeg := binWhy (validateOleanBinaryChain `VM2Base
    #[wU32 vm2Orig (mpzOff + 12) (4294967296 - mpzSize)] #[])
    "non-canonical or negative Nat LeanMPZ"
  let binMpzSmall := binWhy (validateOleanBinaryChain `VM2Base
    #[wU32 vm2Orig (mpzOff + 12) 1] #[]) "non-canonical boxed Nat LeanMPZ below 2^63"
  IO.println s!"VM2_mpz_zeroTop: ok={okM1} tags={tagsM1}"
  IO.println s!"  why={whyM1}"
  IO.println s!"VM2_mpz_overlap: ok={okM2} tags={tagsM2}"
  IO.println s!"  why={whyM2}"
  IO.println s!"VM2_mpz_negative_nat:"
  IO.println s!"  bin={binMpzNeg}"
  IO.println s!"VM2_mpz_boxed_small_nat:"
  IO.println s!"  bin={binMpzSmall}"

  -- V-M2f: Twin forged child Expr.Data behind an Expr.equal twin,
  -- loaded from a real patched .olean (zero unsafe casts).
  compileFixture leanBin vm2Src "VM2Twin"
    "prelude\nimport Init.Prelude\ndef twinFn : Nat → Nat := fun x => Nat.succ x\n" childPath
  let twinOrig ← IO.FS.readBinFile (vm2Src / "VM2Twin.olean")
  let twinBase := baseAddrOf twinOrig
  let twinCiPtrs := arrElemsOf twinOrig (rU64 twinOrig (rootOffOf twinOrig + 24))
  let twinDefValOff := rU64 twinOrig (twinCiPtrs[0]! - twinBase + 8) - twinBase
  let twinLamOff := rU64 twinOrig (twinDefValOff + 16) - twinBase -- Expr.lam (tag 6)
  let twinDomOff := rU64 twinOrig (twinLamOff + 16) - twinBase -- Expr.const `Nat [] (tag 4, data at +24)
  -- Flip hasFVar (bit 40) ONLY on child `Nat`, keeping parent Expr.Data intact.
  let twinPatched := wU64 twinOrig (twinDomOff + 24) (rU64 twinOrig (twinDomOff + 24) ^^^ (1 <<< 40))
  let twinDir := tmpDir / "vm2_twin_child"
  IO.FS.createDirAll twinDir
  let twinPath := twinDir / "VM2Twin.olean"
  IO.FS.writeBinFile twinPath twinPatched
  let badLam : Expr ← try
      searchPathRef.set [System.FilePath.mk sysroot / "lib" / "lean"]
      let arts : NameMap ImportArtifacts :=
        ({} : NameMap ImportArtifacts).insert `VM2Twin (.ofArrays #[#[twinPath], #[]])
      let tEnv ← importModules #[{ module := `VM2Twin }] {} (trustLevel := 0)
        (plugins := #[]) (loadExts := false) (level := .private) (arts := arts)
      match tEnv.find? `twinFn with
      | some (.defnInfo dv) => pure dv.value
      | _ => throwError "expected twinFn defnInfo"
    finally
      searchPathRef.set savedSP
  let honestLam : Expr :=
    .lam `x (.const ``Nat []) (.app (.const ``Nat.succ []) (.bvar 0)) .default
  let topDataEq : Bool := (honestLam.data : UInt64) == (badLam.data : UInt64)
  let exprEq : Bool := Expr.equal honestLam badLam
  let keyEq : Bool := (StrictExprKey.mk honestLam) == (StrictExprKey.mk badLam)
  let pairRes := binErrTag (validateExprInMemory (.app honestLam badLam))
  -- Controls: the loaded child really carries the forged bit, an all-honest
  -- pair passes, and the forged twin is caught in either order, on its own,
  -- by the pointer-linear scan, and by the pre-import binary validator.
  let childForged : Bool :=
    badLam.bindingDomain!.hasFVar && !honestLam.bindingDomain!.hasFVar
  let honestPair := binErrTag (validateExprInMemory (.app honestLam honestLam))
  let revRes := binErrTag (validateExprInMemory (.app badLam honestLam))
  let aloneRes := binErrTag (validateExprInMemory badLam)
  let scanRes := binErrTag (exprIntegrityScan (.app honestLam badLam))
  let binTwinHonest := binErrTag (validateOleanBinaryChain `VM2Twin #[twinOrig] #[])
  let binTwin := binWhy (validateOleanBinaryChain `VM2Twin #[twinPatched] #[])
    "forged Expr.m_data (tag=4)"
  let qTwinRes := binWhy (validateQuotInfo `Init.Prelude true
    { name := ``Quot, levelParams := [`u], type := badLam, kind := .type })
    "forged Expr.m_data"
  IO.println s!"VM2_twin_child: topEq={topDataEq} eq={exprEq} keyEq={keyEq} res={pairRes}"
  IO.println s!"  childForged={childForged} honestPair={honestPair} untamperedBin={binTwinHonest}"
  IO.println s!"  rev={revRes} alone={aloneRes}"
  IO.println s!"  scan={scanRes}"
  IO.println s!"  bin={binTwin}"
  IO.println s!"  inQuot={qTwinRes}"

  -- V-M2f1: Twins whose forged datum is invisible both to `Expr.equal` and to
  -- the parent node's `Expr.Data` (a `Level.Data` depth bit, and the
  -- `m_length` of a binder-name string), loaded from real patched `.olean`
  -- files: behind a `StrictExprKey` memo hit only the per-node integrity scan
  -- can catch them.
  let lvlTwinBytes := flipBit vm2Orig (idLvlOff + 16) 40
  let some twinXOff := findStringOff? twinOrig "x"
    | throwError "binder name x not found in VM2Twin.olean"
  let bnTwinBytes := wU64 twinOrig (twinXOff + 24) 2
  let lvlTwinDir := tmpDir / "vm2_level_twin"
  IO.FS.createDirAll lvlTwinDir
  IO.FS.writeBinFile (lvlTwinDir / "VM2Base.olean") lvlTwinBytes
  let bnTwinDir := tmpDir / "vm2_binder_twin"
  IO.FS.createDirAll bnTwinDir
  IO.FS.writeBinFile (bnTwinDir / "VM2Twin.olean") bnTwinBytes
  let (forgedSort, forgedBnLam) : Expr × Expr ← try
      searchPathRef.set [System.FilePath.mk sysroot / "lib" / "lean"]
      let arts : NameMap ImportArtifacts :=
        (({} : NameMap ImportArtifacts).insert `VM2Base
          (.ofArrays #[#[lvlTwinDir / "VM2Base.olean"], #[]])).insert `VM2Twin
          (.ofArrays #[#[bnTwinDir / "VM2Twin.olean"], #[]])
      let lEnv ← importModules #[{ module := `VM2Base }, { module := `VM2Twin }] {}
        (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private)
        (arts := arts)
      let sortE ← match lEnv.find? `vm2Id with
        | some ci => match ci.type with
          | .forallE _ d _ _ => pure d
          | _ => throwError "unexpected vm2Id type"
        | none => throwError "vm2Id not found"
      let lamE ← match lEnv.find? `twinFn with
        | some (.defnInfo dv) => pure dv.value
        | _ => throwError "twinFn not found"
      pure (sortE, lamE)
    finally
      searchPathRef.set savedSP
  let honestSort : Expr := .sort (.param `u)
  let lvlNeed := "forged Level.m_data"
  let bnNeed := "m_length (2) disagrees with UTF-8 scalar count (1)"
  let lvlKeyEq : Bool := (StrictExprKey.mk honestSort) == (StrictExprKey.mk forgedSort)
  let bnKeyEq : Bool := (StrictExprKey.mk honestLam) == (StrictExprKey.mk forgedBnLam)
  let bnForged : Bool := match forgedBnLam with
    | .lam (.str .anonymous s) _ _ _ => s.length == 2
    | _ => false
  let lvlHonest := binErrTag (validateExprInMemory (.app honestSort honestSort))
  IO.println s!"VM2_level_twin: keyEq={lvlKeyEq} honestPair={lvlHonest}"
  IO.println s!"  twin={binWhy (validateExprInMemory (.app honestSort forgedSort)) lvlNeed}"
  IO.println s!"  alone={binWhy (validateExprInMemory forgedSort) lvlNeed}"
  IO.println s!"VM2_binder_name_twin: keyEq={bnKeyEq} forged={bnForged}"
  IO.println s!"  twin={binWhy (validateExprInMemory (.app honestLam forgedBnLam)) bnNeed}"
  IO.println s!"  alone={binWhy (validateExprInMemory forgedBnLam) bnNeed}"

  -- V-M2f2: In-range `DefinitionVal.safety` flips (`safe` -> `unsafe` on
  -- `vm2Id`, `safe` -> `partial` on `twinFn`) are well-formed binaries that
  -- the live audit still rejects after import.
  let twinDefSafetyOff := twinDefValOff + 40
  let safetyDir := tmpDir / "vm2_safety_in_range"
  IO.FS.createDirAll safetyDir
  let unsafeBytes := vm2Orig.set! (idDefValOff + 40) 0
  let partialBytes := twinOrig.set! twinDefSafetyOff 2
  IO.FS.writeBinFile (safetyDir / "VM2Base.olean") unsafeBytes
  IO.FS.writeBinFile (safetyDir / "VM2Twin.olean") partialBytes
  let binUnsafe := binErrTag (validateOleanBinaryChain `VM2Base #[unsafeBytes] #[])
  let binPartial := binErrTag (validateOleanBinaryChain `VM2Twin #[partialBytes] #[])
  let (_, okSR, _, tagsSR, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vm2_safety_in_range"
    #[("VM2Base", #[safetyDir / "VM2Base.olean"], #[]),
      ("VM2Twin", #[safetyDir / "VM2Twin.olean"], #[])]
    #["VM2Base", "VM2Twin"] #["VM2Base", "VM2Twin"]
  let whyUnsafe ← cliWhy reqDir "vm2_safety_in_range" "vm2Id (VM2Base): unsafe declaration"
  let whyPartial ← cliWhy reqDir "vm2_safety_in_range" "twinFn (VM2Twin): partial declaration"
  IO.println s!"VM2_safety_in_range: bin={binUnsafe}/{binPartial} ok={okSR}"
  IO.println s!"  tags={tagsSR}"
  IO.println s!"  why={whyUnsafe}"
  IO.println s!"  why={whyPartial}"

  -- V-M2g: In-memory duplicate levelParams & unbound Level.param.
  let ciDupLp : ConstantInfo := .axiomInfo {
    name := `dupLpDecl, levelParams := [`u, `u], type := .sort (.param `u), isUnsafe := false
  }
  let ciUnboundLp : ConstantInfo := .axiomInfo {
    name := `unboundLpDecl, levelParams := [`u], type := .sort (.param `v), isUnsafe := false
  }
  let inMemDupLp := binErrTag (validateDeclLevelParams ciDupLp `TestMod)
  let inMemUnbLp := binErrTag (validateDeclLevelParams ciUnboundLp `TestMod)
  let inMemLvlUnb := binErrTag (validateLevelInMemory (.param `v) (some (NameSet.empty.insert `u)))
  IO.println s!"VM2_inmem_lp: dup={inMemDupLp} unbDecl={inMemUnbLp}"
  IO.println s!"  unbLvl={inMemLvlUnb}"

  -- V-M2h: Cap & DoS boundaries (depth-40 Expr DAG, oversized Level/Syntax,
  -- MData entries, Name components, const levels, and fuel=0 guards).
  let dag40 : Expr := Id.run do
    let mut e : Expr := .const ``Nat []
    for _ in [0 : 40] do
      e := .app e e
    return e
  let dagExprOk := (validateExprInMemory dag40).isOk
  let dagFreshOk := match scanExprKernelFresh dag40 with | .ok none => true | _ => false
  let dagCi : ConstantInfo := .axiomInfo {
    name := `dag40Decl, levelParams := [], type := dag40, isUnsafe := false
  }
  let dagLpOk := (validateDeclLevelParams dagCi `TestMod).isOk
  -- Deterministic linearity evidence (no wall clock): the DAG has 41 distinct
  -- nodes but 2^40 paths, so the fuel-charged passes must succeed within a
  -- small fixed fuel budget, and fuel is really charged (a smaller budget
  -- fails closed).
  let dagLinear : Bool :=
    (validateExprInMemoryCore dag40 none none true false 128).isOk &&
    (validateDeclLevelParams dagCi `TestMod 64).isOk &&
    binErrTag (validateExprInMemoryCore dag40 none none true false 100) == "auditFuelExhausted"

  let bigLvl : Level := Id.run do
    let mut l : Level := .zero
    for _ in [0 : 11] do l := .max l l
    return l
  let bigStx : Syntax := Id.run do
    let mut s : Syntax := .atom .none "x"
    for _ in [0 : 13] do s := .node .none `k #[s, s]
    return s
  let bigMData : MData := Id.run do
    let mut m : MData := {}
    for i in [0 : mdataEntriesCap + 1] do
      m := m.insert ((Name.anonymous.str "k").num i) (.ofBool true)
    return m
  let bigName : Name := Id.run do
    let mut n : Name := .anonymous
    for i in [0 : nameComponentsCap + 1] do
      n := n.str s!"c{i}"
    return n
  let bigConstLvls : Expr := .const `f (List.replicate (constLevelsCap + 1) .zero)

  let bigLvlRes := binErrTag (validateLevelInMemory bigLvl)
  let bigStxRes := binErrTag (validateSyntaxInMemory bigStx)
  let bigMdStxRes := binErrTag (validateMDataInMemory (({} : MData).insert `s (.ofSyntax bigStx)))
  let bigMdEntRes := binErrTag (validateMDataInMemory bigMData)
  let bigNameRes := binErrTag (validateNameInMemory bigName)
  let bigNameFreshRes := binErrTag (scanExprKernelFresh (.const bigName []))
  let bigConstRes := binErrTag (validateExprInMemory bigConstLvls)

  let f0Name := binErrTag (validateNameInMemoryCore `a false 0)
  let f0Lvl := binErrTag (validateLevelInMemoryCore .zero none false 0)
  let f0Stx := binErrTag (validateSyntaxInMemoryCore .missing 0)
  let f0Md := binErrTag (validateMDataInMemoryCore (({} : MData).insert `k (.ofBool true)) 0)
  let f0Expr := binErrTag (validateExprInMemoryCore (.sort .zero) none none true false 0)
  let cleanCi : ConstantInfo := .axiomInfo {
    name := `cleanDecl, levelParams := [], type := .sort .zero, isUnsafe := false
  }
  let f0Lp := binErrTag (validateDeclLevelParams cleanCi `TestMod 0)
  let f0Fresh := binErrTag (scanExprKernelFresh (.sort .zero) 0)
  let f0Lctx := binErrTag (validateLocalContextCore (LocalContext.empty.mkLocalDecl ⟨`x⟩ `x (.const ``Nat [])) 0)
  IO.println s!"VM2_dag40_linear: expr={dagExprOk} fresh={dagFreshOk} lp={dagLpOk} fuelBounded={dagLinear}"
  IO.println s!"VM2_caps_1: lvl={bigLvlRes} stx={bigStxRes}"
  IO.println s!"VM2_caps_2: mdStx={bigMdStxRes} mdEnt={bigMdEntRes}"
  IO.println s!"VM2_caps_3: name={bigNameRes} nameFresh={bigNameFreshRes}"
  IO.println s!"VM2_caps_4: constLvls={bigConstRes}"
  IO.println s!"VM2_fuel0_1: name={f0Name} lvl={f0Lvl}"
  IO.println s!"VM2_fuel0_2: stx={f0Stx} md={f0Md}"
  IO.println s!"VM2_fuel0_3: expr={f0Expr} lp={f0Lp}"
  IO.println s!"VM2_fuel0_4: fresh={f0Fresh} lctx={f0Lctx}"

  -- V-M2i: Exact cap boundaries (cap PASS vs cap+1 FAIL) in BOTH real compiled
  -- compacted-region `.olean` files (`validateOleanBinaryChain` + live CLI)
  -- AND every in-memory validator, including summed `Expr.const` level caps
  -- (`2 * levelTreeCap`) and summed `MData` `.ofSyntax` caps (`syntaxTreeCap`).
  let capDir := tmpDir / "vm2_caps"
  IO.FS.createDirAll capDir
  let lvl1024 : Level := .succ (mkLvlDag 9)        -- 1 + 1023 = 1024
  let lvl1025 : Level := .succ lvl1024              -- 1025 > 1024
  let lvl2047 : Level := mkLvlDag 10                -- shared max DAG = 2047
  let stx4096 : Syntax := .node .none `k #[mkStxDag 11] -- 1 + 4095 = 4096
  let stx4097 : Syntax := .node .none `k #[stx4096]     -- 4097 > 4096
  let stxHalfCap : Syntax := .node .none `k #[mkStxDag 10] -- 1 + 2047 = 2048
  let mdStx4096 : MData :=
    (({} : MData).insert `a (.ofSyntax stxHalfCap)).insert `b (.ofSyntax stxHalfCap)
  let mdStx4097 : MData := mdStx4096.insert `c (.ofSyntax .missing)
  let mkMdN (n : Nat) : MData := Id.run do
    let mut m : MData := {}
    for i in [0 : n] do m := m.insert ((Name.anonymous.str "k").num i) (.ofBool true)
    return m
  let mkNmN (n : Nat) : Name := Id.run do
    let mut nm : Name := .anonymous
    for i in [0 : n] do nm := nm.str s!"c{i}"
    return nm
  let md128 := mkMdN mdataEntriesCap
  let md129 := mkMdN (mdataEntriesCap + 1)
  let nm1024 := mkNmN nameComponentsCap
  let nm1025 := mkNmN (nameComponentsCap + 1)
  let mkCapDecl (ty : Expr) : Declaration :=
    .axiomDecl { name := `capDecl, levelParams := [], type := ty, isUnsafe := false }
  let binCapSpecs : Array (String × Expr × Expr × String) := #[
    ("lvl", .sort lvl1024, .sort lvl1025, "shared-DAG level blow-up"),
    ("constLvls", .const `f (List.replicate constLevelsCap .zero),
      .const `f (List.replicate (constLevelsCap + 1) .zero),
      "has 129 level arguments > 128"),
    ("sumLvls", .const `f [lvl1024, lvl1024],
      .const `f [lvl1024, lvl1024, .zero],
      "summed Level tree size 2049 > 2048"),
    ("stx", .mdata (({} : MData).insert `s (.ofSyntax stx4096)) (.sort .zero),
      .mdata (({} : MData).insert `s (.ofSyntax stx4097)) (.sort .zero),
      "shared-DAG syntax blow-up"),
    ("sumStx", .mdata mdStx4096 (.sort .zero),
      .mdata mdStx4097 (.sort .zero),
      "MData total Syntax tree size 4097 > 4096"),
    ("mdEnt", .mdata md128 (.sort .zero), .mdata md129 (.sort .zero),
      "MData has 129 entries > 128"),
    ("name", .const nm1024 [], .const nm1025 [], "has more than 1024 components")
  ]
  let mut binCapBad : Array String := #[]
  let mut inMemCapBad : Array String := #[]
  for (lbl, okE, badE, needle) in binCapSpecs do
    let okBytes ← writeCapOlean `CapOk (capDir / s!"Cap_{lbl}_ok.olean") (mkCapDecl okE)
    let badBytes ← writeCapOlean `CapBad (capDir / s!"Cap_{lbl}_bad.olean") (mkCapDecl badE)
    if binErrTag (validateOleanBinaryChain `CapOk #[okBytes] #[]) != "OK" then
      binCapBad := binCapBad.push s!"{lbl}_ok"
    if binWhy (validateOleanBinaryChain `CapBad #[badBytes] #[]) needle
        != s!"malformedOleanRegion/{needle}" then
      binCapBad := binCapBad.push s!"{lbl}_bad"
    -- In-memory exact boundary checks across validateExprInMemory,
    -- validateDeclLevelParams, and scanExprKernelFresh.
    let okCi : ConstantInfo := .axiomInfo {
      name := `okCi, levelParams := [], type := okE, isUnsafe := false
    }
    let badCi : ConstantInfo := .axiomInfo {
      name := `badCi, levelParams := [], type := badE, isUnsafe := false
    }
    unless (validateExprInMemory okE).isOk &&
        binErrTag (validateExprInMemory badE) == "auditFuelExhausted" do
      inMemCapBad := inMemCapBad.push s!"expr_{lbl}"
    unless (validateDeclLevelParams okCi `TestMod).isOk &&
        (lbl == "name" ||
          binErrTag (validateDeclLevelParams badCi `TestMod) == "auditFuelExhausted") do
      inMemCapBad := inMemCapBad.push s!"lp_{lbl}"
    let freshOk := match scanExprKernelFresh okE with | .ok none => true | _ => false
    unless freshOk && binErrTag (scanExprKernelFresh badE) == "auditFuelExhausted" do
      inMemCapBad := inMemCapBad.push s!"fresh_{lbl}"
  -- Representative live CLI rejection of a shared-DAG Level `.olean`.
  let dagCliPath := capDir / "VM2CapDag.olean"
  let dagCliBytes ← writeCapOlean `VM2CapDag dagCliPath (mkCapDecl (.sort lvl2047))
  let dagCompact : Bool := decide (dagCliBytes.size < 4096)
  let (rcDag, okDag, catDag, tagsDag, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vm2_cap_lvl_dag" #[("VM2CapDag", #[dagCliPath], #[])] #["VM2CapDag"] #["VM2CapDag"]
  let whyDag ← cliWhy reqDir "vm2_cap_lvl_dag" "shared-DAG level blow-up"
  IO.println s!"VM2_bin_caps: n={binCapSpecs.size} binBad={binCapBad} inMemBad={inMemCapBad}"
  IO.println s!"VM2_cli_lvl_dag: compact={dagCompact} rc={rcDag} ok={okDag} cat={catDag}"
  IO.println s!"  tags={tagsDag} why={whyDag}"

  -- V-M2j: `.olean` header, root, and region-object parity (Lean
  -- `validateOleanBinaryChain` + Python `_validate_olean_parts`): magic,
  -- version, version padding, flags, githash, base alignment and overflow,
  -- short file, root header/alignment/child/out-of-region, array bounds, and
  -- constructor object size.
  let hdrDir := tmpDir / "vm2_hdr_parity"
  IO.FS.createDirAll hdrDir
  let vm2Root := rootOffOf vm2Orig
  let hdrMagic := "invalid .olean header magic/version/flags/githash"
  let hdrBase := "invalid/overflowing .olean baseAddr"
  let pyBase := "invalid/overflowing baseAddr"
  let hdrSpecs : Array (String × ByteArray × String × String) := #[
    ("hdr_bad_magic", vm2Orig.set! 0 0x78,
      "invalid .olean header magic/version/flags/githash", "invalid header magic/version/flags"),
    ("hdr_bad_ver", vm2Orig.set! 5 3,
      "invalid .olean header magic/version/flags/githash", "invalid header magic/version/flags"),
    ("hdr_ver_pad", vm2Orig.set! 20 0x58,
      "non-NUL padding in .olean version field", "unpinned Lean version/githash"),
    ("hdr_bad_git", vm2Orig.set! 40 ((vm2Orig.get! 40) ^^^ 1),
      "invalid .olean header magic/version/flags/githash", "unpinned Lean version/githash"),
    ("hdr_zero_base", wU64 vm2Orig 80 0,
      "invalid/overflowing .olean baseAddr", "invalid/overflowing baseAddr"),
    ("hdr_bad_flags", vm2Orig.set! 6 2, hdrMagic, "invalid header magic/version/flags"),
    ("hdr_unaligned_base", wU64 vm2Orig 80 (vm2Base + 4), hdrBase, pyBase),
    ("hdr_overflow_base", wU64 vm2Orig 80 (18446744073709551616 - 8), hdrBase, pyBase),
    ("hdr_short_file", vm2Orig.extract 0 95, hdrMagic, "size 95 outside [96, 256 MiB]"),
    ("root_bad_header", vm2Orig.set! (vm2Root + 7) 1,
      "invalid root object header", "invalid root object header"),
    -- Unaligned rootPtr whose target bytes still read as a valid root header,
    -- so only the alignment check itself can reject it.
    ("root_unaligned",
      wU64 (wU64 vm2Orig 88 (rootPtrOf vm2Orig - 4)) (vm2Root - 4) 0x0005003800000000,
      "invalid root object header", "invalid root object header"),
    ("root_kid_not_array", wU64 vm2Orig (vm2Root + 16) vm2CiPtrs[0]!,
      "invalid or out-of-bounds root child pointer at slot 1",
      "invalid or out-of-bounds root child ptr"),
    ("root_out_of_region", wU64 vm2Orig 88 (vm2Base + vm2Orig.size + 8),
      "out-of-region rootPtr is not a valid 96-byte empty delta layer",
      "invalid out-of-region rootPtr")
  ]
  let mut hdrBad : Array String := #[]
  for (lbl, bs, leanNeed, pyNeed) in hdrSpecs do
    let hp := hdrDir / s!"{lbl}.olean"
    IO.FS.writeBinFile hp bs
    if binWhy (validateOleanBinaryChain `VM2Base #[bs] #[]) leanNeed
        != s!"oleanBinaryInvalid/{leanNeed}" then
      hdrBad := hdrBad.push lbl
    pyCases := pyCases.push (mkPyCase lbl "VM2Base" #[hp] #[] false pyNeed "header_layers")
  -- Region objects: an `Array` whose size exceeds its capacity, and a
  -- constructor object whose `m_cs_sz` is smaller than its object fields.
  let cnArrOff := rU64 vm2Orig (vm2Root + 16) - vm2Base
  let regionSpecs : Array (String × ByteArray × String × String) := #[
    ("arr_size_gt_cap", wU64 vm2Orig (cnArrOff + 8) (rU64 vm2Orig (cnArrOff + 16) + 1),
      "invalid object (tag=246)", "invalid object (tag 246)"),
    ("ctor_cs_too_small", wU16 vm2Orig (idNameOff + 4) 16,
      "invalid object (tag=1)", "invalid object (tag 1)")
  ]
  for (lbl, bs, leanNeed, pyNeed) in regionSpecs do
    let rp := hdrDir / s!"{lbl}.olean"
    IO.FS.writeBinFile rp bs
    if binWhy (validateOleanBinaryChain `VM2Base #[bs] #[]) leanNeed
        != s!"malformedOleanRegion/{leanNeed}" then
      hdrBad := hdrBad.push lbl
    pyCases := pyCases.push (mkPyCase lbl "VM2Base" #[rp] #[] false pyNeed "region_objects")
  IO.println s!"VM2_header_parity: n={hdrSpecs.size + regionSpecs.size} bad={hdrBad}"

  -- Artifact-shape parity: wrong part counts (Python) and a symlinked part
  -- (Python and the live auditor CLI).
  let symDir := tmpDir / "vm2_symlink_part"
  IO.FS.createDirAll symDir
  let vm2OrigPath := vm2Src / "VM2Base.olean"
  let symPath := symDir / "VM2Base.olean"
  let lnOut ← IO.Process.output {
    cmd := "ln", args := #["-s", vm2OrigPath.toString, symPath.toString] }
  if lnOut.exitCode != 0 then
    throwError s!"ln -s failed: {lnOut.stderr}"
  let (_, okSym, _, tagsSym, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vm2_symlink_part" #[("VM2Base", #[symPath], #[])] #["VM2Base"] #["VM2Base"]
  let whySym ← cliWhy reqDir "vm2_symlink_part" "is a symlink and resolves to"
  let shapeNeed := "expected 1 or 3 olean and 0 or 2 IR parts"
  pyCases := pyCases.push (mkPyCase "shape_symlink_part" "VM2Base" #[symPath] #[] false
    "non-canonical olean part" "artifact_shape")
  pyCases := pyCases.push (mkPyCase "shape_two_oleans" "VM2Base"
    #[vm2OrigPath, vm2OrigPath] #[] false shapeNeed "artifact_shape")
  pyCases := pyCases.push (mkPyCase "shape_one_ir" "VM2Base"
    #[vm2OrigPath] #[vm2OrigPath] false shapeNeed "artifact_shape")
  IO.println s!"VM2_symlink_part: ok={okSym} tags={tagsSym}"
  IO.println s!"  why={whySym}"
  return (pyCases, badLam)

/-- Deep `V-M2` / `V-U3` structural matrix covering:
1. All remaining 5 `exprNodeIntegrity` twin arms (`.const` name, `.const`
   level, `.proj`, `.fvar`, `.mvar`) loaded from real patched `.olean`s;
2. All 8 `ConstantInfo` constructors (`AxiomVal`, `ReducibilityHints.regular`,
   `OpaqueVal`, `InductiveVal`, `ConstructorVal`, `RecursorVal` + rule rhs),
   `Expr.bvar` overflow, `Expr.letE`, `Expr.proj`, small & big `Name.num`,
   `MData`/`DataValue`/`Int`/`SourceInfo`/`Preresolved`;
3. `ScalarArray` (tag 248) parity between Lean and Python. -/
def runVM2ExtraTwins (ctx : HarnessCtx) : CoreM Unit := do
  let { tmpDir, sysroot, .. } := ctx
  let savedSP ← searchPathRef.get
  let deepDir := tmpDir / "vm2_deep"
  IO.FS.createDirAll deepDir

  -- 1. Remaining 5 `exprNodeIntegrity` twin arms (bringing coverage to 8/8).
  let honConst : Expr := .const `twConstNm [.succ (.param `u)]
  let honProj : Expr := .proj `twProjStruct 0 (.const ``Nat [])
  let honFVar : Expr := .fvar ⟨`twFvNm⟩
  let honMVar : Expr := .mvar ⟨`twMvNm⟩
  let twBaseBytes ← writeCapOleanDecls `VM2TwinsExtra (deepDir / "VM2TwinsExtra.olean") #[
    .axiomDecl { name := `twConstD, levelParams := [`u], type := honConst, isUnsafe := false },
    .axiomDecl { name := `twProjD, levelParams := [], type := honProj, isUnsafe := false },
    .axiomDecl { name := `twFVarD, levelParams := [], type := honFVar, isUnsafe := false },
    .axiomDecl { name := `twMVarD, levelParams := [], type := honMVar, isUnsafe := false }
  ]
  let some cNmStrOff := findStringOff? twBaseBytes "twConstNm"
    | throwError "twConstNm not found"
  let some pNmStrOff := findStringOff? twBaseBytes "twProjStruct"
    | throwError "twProjStruct not found"
  let some fNmStrOff := findStringOff? twBaseBytes "twFvNm"
    | throwError "twFvNm not found"
  let some mNmStrOff := findStringOff? twBaseBytes "twMvNm"
    | throwError "twMvNm not found"
  -- Locate the `Level.succ` inside `twConstD`'s `.const` level list.
  let twBase := baseAddrOf twBaseBytes
  let some twConstValOff := findConstValOff? twBaseBytes `twConstD
    | throwError "twConstD not found"
  let twConstCvOff := rU64 twBaseBytes (twConstValOff + 8) - twBase
  let twConstExprOff := rU64 twBaseBytes (twConstCvOff + 24) - twBase
  let twLvlListOff := rU64 twBaseBytes (twConstExprOff + 16) - twBase
  let twLvlSuccOff := rU64 twBaseBytes (twLvlListOff + 8) - twBase

  let twinPatchSpecs : Array (String × Name × Name × ByteArray × Expr × String × String) := #[
    ("constName", `TwC1, `twConstD, wU64 twBaseBytes (cNmStrOff + 24) 99, honConst,
      "invalidUtf8Literal", "m_length (99) disagrees with UTF-8 scalar count (9)"),
    ("constLvl", `TwC2, `twConstD, flipBit twBaseBytes (twLvlSuccOff + 16) 34, honConst,
      "forgedLevelMData", "forged Level.m_data"),
    ("projName", `TwC3, `twProjD, wU64 twBaseBytes (pNmStrOff + 24) 99, honProj,
      "invalidUtf8Literal", "m_length (99) disagrees with UTF-8 scalar count (12)"),
    ("fvarName", `TwC4, `twFVarD, wU64 twBaseBytes (fNmStrOff + 24) 99, honFVar,
      "invalidUtf8Literal", "m_length (99) disagrees with UTF-8 scalar count (6)"),
    ("mvarName", `TwC5, `twMVarD, wU64 twBaseBytes (mNmStrOff + 24) 99, honMVar,
      "invalidUtf8Literal", "m_length (99) disagrees with UTF-8 scalar count (6)")
  ]
  let mut twKeyHits := 0
  let mut twBad : Array String := #[]
  for (lbl, modN, declN, pBytes, honE, wantTag, wantNeed) in twinPatchSpecs do
    let pPath := deepDir / s!"{lbl}.olean"
    IO.FS.writeBinFile pPath pBytes
    let forgedE : Expr ← try
        searchPathRef.set [System.FilePath.mk sysroot / "lib" / "lean"]
        let arts : NameMap ImportArtifacts :=
          ({} : NameMap ImportArtifacts).insert modN (.ofArrays #[#[pPath], #[]])
        let eEnv ← importModules #[{ module := modN }] {} (trustLevel := 0)
          (plugins := #[]) (loadExts := false) (level := .private) (arts := arts)
        match eEnv.find? declN with
        | some ci => pure ci.type
        | none => throwError s!"{declN} not found in {modN}"
      finally
        searchPathRef.set savedSP
    let kEq : Bool := (StrictExprKey.mk honE) == (StrictExprKey.mk forgedE)
    if kEq then twKeyHits := twKeyHits + 1
    let honOk := (validateExprInMemory (.app honE honE)).isOk
    let got := binWhy (validateExprInMemory (.app honE forgedE)) wantNeed
    unless kEq && honOk && got == s!"{wantTag}/{wantNeed}" do
      twBad := twBad.push s!"{lbl}={got}"
  IO.println s!"VM2_extra_twins: n={twinPatchSpecs.size} keyEq={twKeyHits}/{twinPatchSpecs.size} bad={twBad}"

/-- `MData` / `MData.ofSyntax` twin matrix: one real `.olean` holds an `MData`
with `.ofString`, `.ofName`, and an `.ofSyntax` node whose `ident` carries
`SourceInfo.original` (leading and trailing strings), a raw value, a value
name, and `Preresolved.decl` (name and field) plus `Preresolved.namespace`.
For every one of these strings and names (and the node kind and the `MData`
key), a copy with only that string's `m_length` forged is loaded and placed
behind the honest in-memory `Expr.equal` twin (`Syntax.structEq` ignores
`SourceInfo`), so each in-memory `MData` / `Syntax` check is pinned on its own
behind a `StrictExprKey` memo hit. -/
def runVM2MdSyntaxTwins (ctx : HarnessCtx) : CoreM Unit := do
  let { tmpDir, sysroot, .. } := ctx
  let savedSP ← searchPathRef.get
  let mdDir := tmpDir / "vm2_md_twins"
  IO.FS.createDirAll mdDir
  let info : SourceInfo :=
    .original "MDLEADTOK".toRawSubstring ⟨0⟩ "MDTRAILTOK".toRawSubstring ⟨0⟩
  let stx : Syntax := .node .none `mdNodeKindTok #[
    .ident info "MDRAWTOK".toRawSubstring `mdIdValTok
      [.decl `mdPreDeclTok ["MDFLDTOK"], .namespace `mdNsTok]]
  let md : MData :=
    ((({} : MData).insert `mdKeyTok (.ofString "MDOFSTRTOK")).insert `mdK2
      (.ofName `mdOfNameTok)).insert `mdK3 (.ofSyntax stx)
  let honest : Expr := .mdata md (.sort .zero)
  let base ← writeCapOlean `VM2MdTwin (mdDir / "VM2MdTwin.olean")
    (.axiomDecl { name := `mdTwinD, levelParams := [], type := honest, isUnsafe := false })
  let baseOk := (validateOleanBinaryChain `VM2MdTwin #[base] #[]).isOk &&
    (validateExprInMemory (.app honest honest)).isOk
  let targets := #["mdKeyTok", "MDOFSTRTOK", "mdOfNameTok", "mdNodeKindTok", "MDLEADTOK",
    "MDTRAILTOK", "MDRAWTOK", "mdIdValTok", "mdPreDeclTok", "MDFLDTOK", "mdNsTok"]
  let mut keyHits := 0
  let mut bad : Array String := #[]
  for h : idx in [0 : targets.size] do
    let tok := targets[idx]
    let some off := findStringOff? base tok | throwError s!"{tok} not found in VM2MdTwin"
    let modN : Name := .mkSimple s!"MdTw{idx}"
    let path := mdDir / s!"MdTw{idx}.olean"
    IO.FS.writeBinFile path (wU64 base (off + 24) (tok.length + 1))
    let forged : Expr ← try
        searchPathRef.set [System.FilePath.mk sysroot / "lib" / "lean"]
        let arts : NameMap ImportArtifacts :=
          ({} : NameMap ImportArtifacts).insert modN (.ofArrays #[#[path], #[]])
        let fEnv ← importModules #[{ module := modN }] {} (trustLevel := 0)
          (plugins := #[]) (loadExts := false) (level := .private) (arts := arts)
        match fEnv.find? `mdTwinD with
        | some ci => pure ci.type
        | none => throwError s!"mdTwinD not found in {modN}"
      finally
        searchPathRef.set savedSP
    let kEq : Bool := (StrictExprKey.mk honest) == (StrictExprKey.mk forged)
    if kEq then keyHits := keyHits + 1
    let need := s!"disagrees with UTF-8 scalar count ({tok.length})"
    let got := binWhy (validateExprInMemory (.app honest forged)) need
    unless kEq && got == s!"invalidUtf8Literal/{need}" do
      bad := bad.push s!"{tok}={got}"
  IO.println s!"VM2_md_syntax_twins: n={targets.size} base={baseOk} keyEq={keyHits}/{targets.size}"
  IO.println s!"  bad={bad}"

def runVM2ConstExpr (ctx : HarnessCtx) : CoreM (Array Json) := do
  let { tmpDir, sysroot, childPath, leanBin, .. } := ctx
  let savedSP ← searchPathRef.get
  let mut pyCases : Array Json := #[]
  let deepDir := tmpDir / "vm2_deep"
  IO.FS.createDirAll deepDir
  -- 2. All remaining `ConstantInfo`, `Expr`, `Name.num`, and `MData` checks.
  let mut deepChecks : Array (String × Except Violation BinModuleMeta × String × String) := #[]
  let vm2Orig ← IO.FS.readBinFile (tmpDir / "vm2_src" / "VM2Base.olean")
  let vm2Base := baseAddrOf vm2Orig
  let some vm2IdValOff := findConstValOff? vm2Orig `vm2Id | throwError "vm2Id missing"
  let hintsOff := rU64 vm2Orig (vm2IdValOff + 24) - vm2Base
  deepChecks := deepChecks.push
    ("hints_reg_cs", validateOleanBinaryChain `VM2Base #[wU16 vm2Orig (hintsOff + 4) 8] #[],
      "malformedOleanRegion", "invalid ReducibilityHints.regular header")

  let vq1Orig ← IO.FS.readBinFile (tmpDir / "vq1_src" / "VQ1Fake.olean")
  let some fqValOff := findConstValOff? vq1Orig `fakeQuot | throwError "fakeQuot missing"
  deepChecks := deepChecks.push
    ("axiom_bool", validateOleanBinaryChain `VQ1Fake #[vq1Orig.set! (fqValOff + 16) 2] #[],
      "malformedOleanRegion", "invalid AxiomVal header/Bool")

  let opBytes ← writeCapOlean `VM2Op (deepDir / "VM2Op.olean")
    (.opaqueDecl {
      name := `opDecl, levelParams := [], type := .sort .zero,
      value := .sort .zero, isUnsafe := false, all := [`opDecl] })
  let some opValOff := findConstValOff? opBytes `opDecl | throwError "opDecl missing"
  let opHonOk := (validateOleanBinaryChain `VM2Op #[opBytes] #[]).isOk
  deepChecks := deepChecks.push
    ("opaque_bool", validateOleanBinaryChain `VM2Op #[opBytes.set! (opValOff + 32) 2] #[],
      "malformedOleanRegion", "invalid OpaqueVal header/Bool")

  compileFixture leanBin deepDir "VM2Ind"
    ("prelude\nimport Init.Prelude\n" ++
     "inductive VM2Ind.{u} (α : Sort u) : Type u | mk (x : α) : VM2Ind α\n") childPath
  let indBytes ← IO.FS.readBinFile (deepDir / "VM2Ind.olean")
  let indBase := baseAddrOf indBytes
  let indHonOk := (validateOleanBinaryChain `VM2Ind #[indBytes] #[]).isOk
  let some indValOff := findConstValOff? indBytes `VM2Ind | throwError "VM2Ind missing"
  let some ctorValOff := findConstValOff? indBytes `VM2Ind.mk | throwError "VM2Ind.mk missing"
  let some recValOff := findConstValOff? indBytes `VM2Ind.rec | throwError "VM2Ind.rec missing"
  for idx in [0 : 3] do
    deepChecks := deepChecks.push
      (s!"ind_bool_{idx}", validateOleanBinaryChain `VM2Ind #[indBytes.set! (indValOff + 56 + idx) 2] #[],
        "malformedOleanRegion", "invalid InductiveVal header/Bool")
  deepChecks := deepChecks.push
    ("ctor_bool", validateOleanBinaryChain `VM2Ind #[indBytes.set! (ctorValOff + 48) 2] #[],
      "malformedOleanRegion", "invalid ConstructorVal header/Bool")
  for idx in [0 : 2] do
    deepChecks := deepChecks.push
      (s!"rec_bool_{idx}", validateOleanBinaryChain `VM2Ind #[indBytes.set! (recValOff + 64 + idx) 2] #[],
        "malformedOleanRegion", "invalid RecursorVal header/Bool")
  -- Tamper `RecursorRule.rhs` `Expr.Data` and clear `RecursorVal` levelParams.
  let recRulesListOff := rU64 indBytes (recValOff + 56) - indBase
  let recRule0Off := rU64 indBytes (recRulesListOff + 8) - indBase
  let recRhsOff := rU64 indBytes (recRule0Off + 24) - indBase
  let recRhsTag := (indBytes.get! (recRhsOff + 7)).toNat
  let recRhsDataOff := if recRhsTag == 6 || recRhsTag == 7 then recRhsOff + 32 else recRhsOff + 24
  deepChecks := deepChecks.push
    ("rec_rule_rhs", validateOleanBinaryChain `VM2Ind #[flipBit indBytes recRhsDataOff 0] #[],
      "forgedExprMData", "forged Expr.m_data")
  let recCvOff := rU64 indBytes (recValOff + 8) - indBase
  deepChecks := deepChecks.push
    ("rec_unbound_lp", validateOleanBinaryChain `VM2Ind #[wU64 indBytes (recCvOff + 16) 1] #[],
      "forgedLevelMData", "unbound Level.param")

  -- `Expr.bvar` overflow (1048574 OK vs 1048575 FAIL), `letE`, `proj`, `num`.
  -- Lean's `Expr.bvar` constructor panics at 1048575, so patch `bvar 1048574`
  -- on disk to `1048575` and load the real `.olean` for in-memory checks.
  let bvarOkBytes ← writeCapOlean `VM2BvOk (deepDir / "VM2BvOk.olean")
    (.axiomDecl { name := `bvOk, levelParams := [], type := .bvar 1048574, isUnsafe := false })
  let bvarBase := baseAddrOf bvarOkBytes
  let some bvValOff := findConstValOff? bvarOkBytes `bvOk | throwError "bvOk missing"
  let bvExprOff := rU64 bvarOkBytes (rU64 bvarOkBytes (bvValOff + 8) - bvarBase + 24) - bvarBase
  let bvarBadBytes := wU64 bvarOkBytes (bvExprOff + 8) ((1048575 <<< 1) ||| 1)
  let bvarBadPath := deepDir / "VM2BvBad.olean"
  IO.FS.writeBinFile bvarBadPath bvarBadBytes
  let bvarHonOk := (validateOleanBinaryChain `VM2BvOk #[bvarOkBytes] #[]).isOk &&
    (validateExprInMemory (.bvar 1048574)).isOk
  deepChecks := deepChecks.push
    ("bvar_ovf_bin", validateOleanBinaryChain `VM2BvOk #[bvarBadBytes] #[],
      "forgedExprMData", "exceeds looseBVarRange limit")
  let loadedBadBVar : Expr ← try
      searchPathRef.set [System.FilePath.mk sysroot / "lib" / "lean"]
      let arts : NameMap ImportArtifacts :=
        ({} : NameMap ImportArtifacts).insert `VM2BvOk (.ofArrays #[#[bvarBadPath], #[]])
      let bEnv ← importModules #[{ module := `VM2BvOk }] {} (trustLevel := 0)
        (plugins := #[]) (loadExts := false) (level := .private) (arts := arts)
      match bEnv.find? `bvOk with
      | some ci => pure ci.type
      | none => throwError "bvOk missing after import"
    finally
      searchPathRef.set savedSP
  let bvarInMemOk :=
    binWhy (validateExprInMemory loadedBadBVar) "exceeds looseBVarRange limit"
      == "forgedExprMData/exceeds looseBVarRange limit" &&
    binWhy (exprNodeIntegrity loadedBadBVar) "exceeds looseBVarRange limit"
      == "forgedExprMData/exceeds looseBVarRange limit"

  let letBytes ← writeCapOlean `VM2Let (deepDir / "VM2Let.olean")
    (.axiomDecl {
      name := `letD, levelParams := [],
      type := .letE `x (.const ``Nat []) (.lit (.natVal 0)) (.bvar 0) false,
      isUnsafe := false })
  let letHonOk := (validateOleanBinaryChain `VM2Let #[letBytes] #[]).isOk
  let some letValOff := findConstValOff? letBytes `letD | throwError "letD missing"
  let letCvOff := rU64 letBytes (letValOff + 8) - baseAddrOf letBytes
  let letExprOff := rU64 letBytes (letCvOff + 24) - baseAddrOf letBytes
  deepChecks := deepChecks.push
    ("let_nondep", validateOleanBinaryChain `VM2Let #[letBytes.set! (letExprOff + 48) 2] #[],
      "malformedOleanRegion", "invalid Expr.letE nondep Bool scalar")

  let projBytes ← writeCapOlean `VM2Proj (deepDir / "VM2Proj.olean")
    (.axiomDecl {
      name := `projD, levelParams := [],
      type := .proj `ProjStruct 0 (.const ``Nat []), isUnsafe := false })
  let projBase := baseAddrOf projBytes
  let projHonOk := (validateOleanBinaryChain `VM2Proj #[projBytes] #[]).isOk
  let some projValOff := findConstValOff? projBytes `projD | throwError "projD missing"
  let projCvOff := rU64 projBytes (projValOff + 8) - projBase
  let projExprOff := rU64 projBytes (projCvOff + 24) - projBase
  let projNmOff := rU64 projBytes (projExprOff + 8) - projBase
  deepChecks := deepChecks.push
    ("proj_data", validateOleanBinaryChain `VM2Proj #[flipBit projBytes (projExprOff + 32) 0] #[],
      "forgedExprMData", "forged Expr.m_data (tag=11)")
  deepChecks := deepChecks.push
    ("proj_name_hash", validateOleanBinaryChain `VM2Proj #[flipBit projBytes (projNmOff + 24) 0] #[],
      "forgedNameHash", "forged Name.str hash on ProjStruct")

  let nmSmall : Name := (Name.anonymous.str "numS").num 42
  let nmBig : Name := (Name.anonymous.str "numB").num (2 ^ 65 + 7)
  let nmBytes ← writeCapOleanDecls `VM2NumNm (deepDir / "VM2NumNm.olean") #[
    .axiomDecl { name := `nS, levelParams := [], type := .const nmSmall [], isUnsafe := false },
    .axiomDecl { name := `nB, levelParams := [], type := .const nmBig [], isUnsafe := false }
  ]
  let nmBase := baseAddrOf nmBytes
  let nmHonOk := (validateOleanBinaryChain `VM2NumNm #[nmBytes] #[]).isOk
  let some nSValOff := findConstValOff? nmBytes `nS | throwError "nS missing"
  let some nBValOff := findConstValOff? nmBytes `nB | throwError "nB missing"
  let nSConstOff := rU64 nmBytes (rU64 nmBytes (nSValOff + 8) - nmBase + 24) - nmBase
  let nBConstOff := rU64 nmBytes (rU64 nmBytes (nBValOff + 8) - nmBase + 24) - nmBase
  let nSNmOff := rU64 nmBytes (nSConstOff + 8) - nmBase
  let nBNmOff := rU64 nmBytes (nBConstOff + 8) - nmBase
  deepChecks := deepChecks.push
    ("name_num_small", validateOleanBinaryChain `VM2NumNm #[flipBit nmBytes (nSNmOff + 24) 0] #[],
      "forgedNameHash", "forged Name.num hash")
  deepChecks := deepChecks.push
    ("name_num_big", validateOleanBinaryChain `VM2NumNm #[flipBit nmBytes (nBNmOff + 24) 0] #[],
      "forgedNameHash", "forged Name.num hash")

  -- `MData`: `ofBool`, `ofInt` (small & MPZ), `SourceInfo`, `Preresolved`.
  let srcOrig : SourceInfo := .original "LEADTOK".toRawSubstring ⟨0⟩ "TRAILTOK".toRawSubstring ⟨0⟩
  let srcSyn : SourceInfo := .synthetic ⟨0⟩ ⟨1⟩ true
  let stxIdent : Syntax := .ident srcOrig "IDRAWTOK".toRawSubstring `idVal
    [.decl `preDeclNm ["PREFLDTOK"]]
  let stxSyn : Syntax := .atom srcSyn "SYNTOK"
  let richMd : MData :=
    ((((({} : MData).insert `kBool (.ofBool true)).insert `kIntS (.ofInt (-5))).insert
      `kIntB (.ofInt (-(2 ^ 40 : Int)))).insert `kIdent (.ofSyntax stxIdent)).insert
      `kSyn (.ofSyntax stxSyn)
  let mdBytes ← writeCapOlean `VM2RichMd (deepDir / "VM2RichMd.olean")
    (.axiomDecl {
      name := `mdD, levelParams := [], type := .mdata richMd (.sort .zero),
      isUnsafe := false })
  let mdBase := baseAddrOf mdBytes
  let mdHonOk := (validateOleanBinaryChain `VM2RichMd #[mdBytes] #[]).isOk
  -- Locate DataValue objects by walking the KVMap list of `mdD`.
  let some mdValOff := findConstValOff? mdBytes `mdD | throwError "mdD missing"
  let mdExprOff := rU64 mdBytes (rU64 mdBytes (mdValOff + 8) - mdBase + 24) - mdBase
  let mut curList := rU64 mdBytes (mdExprOff + 8)
  let mut dvBoolOff? : Option Nat := none
  let mut dvIntSOff? : Option Nat := none
  let mut dvIntBOff? : Option Nat := none
  let mut dvSynStxOff? : Option Nat := none
  for _ in [0 : 16] do
    if curList % 2 == 1 then break
    let lo := curList - mdBase
    let pairOff := rU64 mdBytes (lo + 8) - mdBase
    let kNm := decodeNameAt mdBytes (rU64 mdBytes (pairOff + 8))
    let dvOff := rU64 mdBytes (pairOff + 16) - mdBase
    if kNm == some `kBool then dvBoolOff? := some dvOff
    else if kNm == some `kIntS then dvIntSOff? := some dvOff
    else if kNm == some `kIntB then dvIntBOff? := some dvOff
    else if kNm == some `kSyn then dvSynStxOff? := some (rU64 mdBytes (dvOff + 8) - mdBase)
    curList := rU64 mdBytes (lo + 16)
  let some dvBoolOff := dvBoolOff? | throwError "kBool dv missing"
  let some dvIntSOff := dvIntSOff? | throwError "kIntS dv missing"
  let some dvIntBOff := dvIntBOff? | throwError "kIntB dv missing"
  let some dvSynStxOff := dvSynStxOff? | throwError "kSyn stx missing"
  let srcSynOff := rU64 mdBytes (dvSynStxOff + 8) - mdBase
  let intBMpzOff := rU64 mdBytes (dvIntBOff + 8) - mdBase
  let intBDpOff := rU64 mdBytes (intBMpzOff + 16) - mdBase
  let some leadOff := findStringOff? mdBytes "LEADTOK" | throwError "LEADTOK missing"
  let some trailOff := findStringOff? mdBytes "TRAILTOK" | throwError "TRAILTOK missing"
  let some preFldOff := findStringOff? mdBytes "PREFLDTOK" | throwError "PREFLDTOK missing"
  let some preDeclPtr := findNamePtr? mdBytes `preDeclNm | throwError "preDeclNm missing"
  deepChecks := deepChecks.push
    ("dv_bool", validateOleanBinaryChain `VM2RichMd #[mdBytes.set! (dvBoolOff + 8) 2] #[],
      "malformedOleanRegion", "invalid DataValue.ofBool")
  deepChecks := deepChecks.push
    ("dv_bad_tag", validateOleanBinaryChain `VM2RichMd #[mdBytes.set! (dvBoolOff + 7) 9] #[],
      "malformedOleanRegion", "invalid DataValue tag=9")
  deepChecks := deepChecks.push
    ("dv_int_oob", validateOleanBinaryChain `VM2RichMd #[wU64 mdBytes (dvIntSOff + 8) ((1 <<< 33) ||| 1)] #[],
      "malformedOleanRegion", "out-of-range small Int scalar")
  deepChecks := deepChecks.push
    ("dv_int_small_mpz", validateOleanBinaryChain `VM2RichMd #[wU64 mdBytes intBDpOff 5] #[],
      "malformedOleanRegion", "non-canonical boxed Int LeanMPZ fitting in small Int")
  deepChecks := deepChecks.push
    ("src_syn_bool", validateOleanBinaryChain `VM2RichMd #[mdBytes.set! (srcSynOff + 24) 2] #[],
      "malformedOleanRegion", "invalid SourceInfo.synthetic Bool scalar")
  deepChecks := deepChecks.push
    ("src_orig_lead", validateOleanBinaryChain `VM2RichMd #[patchStringBytes mdBytes leadOff #[0xED, 0xA0, 0x80] 1] #[],
      "invalidUtf8Literal", "surrogate 3-byte UTF-8 sequence")
  deepChecks := deepChecks.push
    ("src_orig_trail", validateOleanBinaryChain `VM2RichMd #[patchStringBytes mdBytes trailOff #[0xED, 0xA0, 0x80] 1] #[],
      "invalidUtf8Literal", "surrogate 3-byte UTF-8 sequence")
  deepChecks := deepChecks.push
    ("pre_decl_hash", validateOleanBinaryChain `VM2RichMd #[flipBit mdBytes (preDeclPtr - mdBase + 24) 0] #[],
      "forgedNameHash", "forged Name.str hash on preDeclNm")
  deepChecks := deepChecks.push
    ("pre_fld_utf8", validateOleanBinaryChain `VM2RichMd #[patchStringBytes mdBytes preFldOff #[0xED, 0xA0, 0x80] 1] #[],
      "invalidUtf8Literal", "surrogate 3-byte UTF-8 sequence")

  let deepBad := deepChecks.filterMap fun (lbl, res, wantTag, wantNeed) =>
    let got := binWhy res wantNeed
    if got == s!"{wantTag}/{wantNeed}" then none else some s!"{lbl}={got}"
  let allHon := opHonOk && indHonOk && bvarHonOk && bvarInMemOk && letHonOk && projHonOk && nmHonOk && mdHonOk
  IO.println s!"VM2_const_expr_mdata: n={deepChecks.size} hon={allHon} bad={deepBad}"

  -- 3. `ScalarArray` (tag 248) parity in BOTH Lean and Python.
  let (sa1, saNmPtr, _) := appendNameStr vm2Orig 1 1723 "ep2ScalarExt"
  let saObjOff := (align8 sa1).size
  let (sa2, saPtr) := appendScalarArray sa1 1 4 8
  let (sa3, saElemArr) := appendArray sa2 #[saPtr]
  let (sa4, saPair) := appendProd sa3 saNmPtr saElemArr
  let vm2Ents := arrElemsOf vm2Orig (rU64 vm2Orig (rootOffOf vm2Orig + 40))
  let (sa5, saNewEnts) := appendArray sa4 (vm2Ents.push saPair)
  let saOkBytes := appendModuleDataRoot sa5 (slot4? := some saNewEnts)
  let saOkPath := deepDir / "sa_ok.olean"
  IO.FS.writeBinFile saOkPath saOkBytes
  let saLeanOk := (validateOleanBinaryChain `VM2Base #[saOkBytes] #[]).isOk
  pyCases := pyCases.push (mkPyCase "vm2_scalar_arr_ok" "VM2Base" #[saOkPath] #[] true)
  let saNegSpecs : Array (String × ByteArray) := #[
    ("sa_oth_zero", saOkBytes.set! (saObjOff + 6) 0),
    ("sa_msz_gt_cap", wU64 saOkBytes (saObjOff + 8) 9),
    ("sa_cap_past_end", wU64 saOkBytes (saObjOff + 16) (1 <<< 30))
  ]
  let mut saBad : Array String := #[]
  for (lbl, bs) in saNegSpecs do
    let sp := deepDir / s!"{lbl}.olean"
    IO.FS.writeBinFile sp bs
    if binWhy (validateOleanBinaryChain `VM2Base #[bs] #[]) "invalid object (tag=248)"
        != "malformedOleanRegion/invalid object (tag=248)" then
      saBad := saBad.push lbl
    pyCases := pyCases.push (mkPyCase lbl "VM2Base" #[sp] #[] false
      "invalid object (tag 248)" "region_objects")
  IO.println s!"VM2_scalar_array: ok={saLeanOk} n={saNegSpecs.size} bad={saBad}"
  return pyCases

def runVU3 (ctx : HarnessCtx) : CoreM (Array Json) := do
  let { tmpDir, sysroot, childPath, leanBin, runnerPath, reqDir, .. } := ctx
  let savedSP ← searchPathRef.get
  let mut pyCases : Array Json := #[]
  -- V-U3: Strict RFC 3629 UTF-8, MData.ofSyntax, & Tag-245 ModuleData.entries
  let vu3Src := tmpDir / "vu3_src"
  compileFixture leanBin vu3Src "VU3Base"
    ("prelude\nimport Init.Prelude\n" ++
     "def vu3StrLit : String := \"ABCDEFGH\"\n" ++
     "def vu3NameTarget : Nat := 1\n" ++
     "/-- DOCSTRTOK -/\ndef vu3Doc : Nat := 2\n" ++
     "def vu3Multi : String := \"h€😀é\"\n") childPath
  let vu3Orig ← IO.FS.readBinFile (vu3Src / "VU3Base.olean")
  pyCases := pyCases.push (mkPyCase "vu3_honest_control" "VU3Base" #[vu3Src / "VU3Base.olean"] #[] true)
  let binVu3Honest := binErrTag (validateOleanBinaryChain `VU3Base #[vu3Orig] #[])
  IO.println s!"VU3_untampered_bin: {binVu3Honest}"

  let some strLitOff := findStringOff? vu3Orig "ABCDEFGH"
    | throwError "ABCDEFGH string literal not found in VU3Base.olean"
  let some nameStrOff := findStringOff? vu3Orig "vu3NameTarget"
    | throwError "vu3NameTarget string not found in VU3Base.olean"
  -- The docstring lives only in `ModuleData.entries` (no kernel constant).
  let some docStrOff := findStringContaining? vu3Orig "DOCSTRTOK"
    | throwError "DOCSTRTOK docstring not found in VU3Base.olean"
  let strSize := rU64 vu3Orig (strLitOff + 8)
  let strCap := rU64 vu3Orig (strLitOff + 16)

  -- (label, Lean reason, Python reason, tampered bytes, run the isolated CLI)
  let surrL := "surrogate 3-byte UTF-8 sequence"
  let surrP := "surrogate 3-byte UTF-8"
  -- Object-shape rows must be rejected by the shape check itself, not by a
  -- later UTF-8 check on the same object (`|bare` / `[invalidUtf8Literal] in`).
  let shapeL := "invalid object (tag=249)|bare"
  let shapeP := "[invalidUtf8Literal] in"
  let utf8Vectors : Array (String × String × String × ByteArray × Bool) := #[
    ("lone_surrogate", surrL, surrP,
      patchStringBytes vu3Orig strLitOff #[0xED, 0xA0, 0x80] 1, true),
    ("trunc_3byte_e282", "truncated 3-byte UTF-8 sequence", "truncated 3-byte UTF-8 sequence",
      patchStringBytes vu3Orig strLitOff #[0xE2, 0x82] 1, true),
    ("overlong_c0af", "stray continuation byte 192", "stray continuation byte 0xc0",
      patchStringBytes vu3Orig strLitOff #[0xC0, 0xAF] 1, true),
    ("invalid_lead_ff", "stray continuation byte 255", "stray continuation byte 0xff",
      patchStringBytes vu3Orig strLitOff #[0xFF] 1, true),
    ("stray_cont_80", "stray continuation byte 128", "stray continuation byte 0x80",
      patchStringBytes vu3Orig strLitOff #[0x80] 1, true),
    ("embedded_nul", "embedded NUL byte", "embedded NUL byte",
      patchStringBytes vu3Orig strLitOff #[0x41, 0x00, 0x42] 3, true),
    ("mlength_mismatch", "m_length=99 != UTF-8 scalar count 8",
      "m_length 99 != UTF-8 scalar count 8", wU64 vu3Orig (strLitOff + 24) 99, true),
    ("name_str_surrogate", surrL, surrP,
      patchStringBytes vu3Orig nameStrOff #[0xED, 0xA0, 0x80] 1, true),
    ("entries_docstring_surrogate", surrL, surrP,
      patchStringBytes vu3Orig docStrOff #[0xED, 0xA0, 0x80] 1, true),
    ("trunc_4byte_f09f98", "truncated 4-byte UTF-8 sequence", "truncated 4-byte UTF-8 sequence",
      patchStringBytes vu3Orig strLitOff #[0xF0, 0x9F, 0x98] 1, false),
    ("no_nul_terminator", shapeL, shapeP,
      vu3Orig.set! (strLitOff + 32 + strSize - 1) 0x58, false),
    ("size_gt_capacity", shapeL, shapeP,
      wU64 vu3Orig (strLitOff + 8) (strCap + 1), false),
    ("capacity_past_region", shapeL, shapeP,
      wU64 vu3Orig (strLitOff + 16) (1 <<< 40), false),
    ("string_nonzero_rc", shapeL, shapeP, wU32 vu3Orig strLitOff 1, false)
  ]
  for (vLabel, whyLean, whyPy, vBytes, runCli) in utf8Vectors do
    let cDir := tmpDir / s!"vu3_{vLabel}"
    IO.FS.createDirAll cDir
    let cPath := cDir / "VU3Base.olean"
    IO.FS.writeBinFile cPath vBytes
    let vRes := validateOleanBinaryChain `VU3Base #[vBytes] #[]
    let binRes := match whyLean.splitOn "|bare" with
      | [needle, ""] => binWhyBare vRes needle
      | _ => binWhy vRes whyLean
    pyCases := pyCases.push
      (mkPyCase s!"vu3_{vLabel}" "VU3Base" #[cPath] #[] false whyPy "vu3_strings")
    if runCli then
      let (rc, ok, cat, tags, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
        reqDir s!"vu3_{vLabel}" #[("VU3Base", #[cPath], #[])] #["VU3Base"] #["VU3Base"]
      let why ← cliWhy reqDir s!"vu3_{vLabel}" whyLean
      IO.println s!"VU3_{vLabel}: rc={rc} ok={ok} cat={cat}"
      IO.println s!"  bin={binRes}"
      IO.println s!"  tags={tags} why={why == whyLean}"
    else
      IO.println s!"VU3_{vLabel}:"
      IO.println s!"  bin={binRes}"

  -- A VALID multi-byte UTF-8 replacement of the literal passes the string
  -- checks but breaks the literal's hash binding in `Expr.Data`.
  let swapBytes := patchStringBytes vu3Orig strLitOff #[0xE2, 0x82, 0xAC, 0xC3, 0xA9] 2
  let binSwap := binWhy (validateOleanBinaryChain `VU3Base #[swapBytes] #[])
    "forged Expr.m_data (tag=9)"
  IO.println s!"VU3_valid_utf8_swap: bin={binSwap}"

  -- V-U3 MData.ofSyntax UTF-8 tamper on a real compiled .olean.
  compileFixture leanBin vu3Src "VU3MData"
    ("import Lean.Elab.Command\nopen Lean\n" ++
     "run_cmd Elab.Command.liftCoreM do\n" ++
     "  let md : MData := ({} : MData).insert `k (.ofSyntax (.atom .none \"MDATATOK\"))\n" ++
     "  addDecl (.defnDecl {\n" ++
     "    name := `vu3MDataDef, levelParams := [], type := mkConst ``Nat,\n" ++
     "    value := Expr.mdata md (.lit (.natVal 0)), hints := .abbrev, safety := .safe })\n") childPath
  let vu3MdOrig ← IO.FS.readBinFile (vu3Src / "VU3MData.olean")
  let binMdHon := binErrTag (validateOleanBinaryChain `VU3MData #[vu3MdOrig] #[])
  pyCases := pyCases.push (mkPyCase "vu3_mdata_honest" "VU3MData" #[vu3Src / "VU3MData.olean"] #[] true)
  let some mdTokOff := findStringOff? vu3MdOrig "MDATATOK"
    | throwError "MDATATOK not found in VU3MData.olean"
  let vu3MdSurr := patchStringBytes vu3MdOrig mdTokOff #[0xED, 0xA0, 0x80] 1
  let vu3MdDir := tmpDir / "vu3_mdata_ofsyntax"
  IO.FS.createDirAll vu3MdDir
  let vu3MdPath := vu3MdDir / "VU3MData.olean"
  IO.FS.writeBinFile vu3MdPath vu3MdSurr
  let binMdSurr := binErrTag (validateOleanBinaryChain `VU3MData #[vu3MdSurr] #[])
  let (rcMd, okMd, catMd, tagsMd, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vu3_mdata_ofsyntax" #[("VU3MData", #[vu3MdPath], #[])] #["VU3MData"] #["VU3MData"]
  let whyMd ← cliWhy reqDir "vu3_mdata_ofsyntax" "surrogate 3-byte UTF-8 sequence"
  pyCases := pyCases.push (mkPyCase "vu3_mdata_ofsyntax" "VU3MData" #[vu3MdPath] #[] false
    "surrogate 3-byte UTF-8")
  IO.println s!"VU3_mdata_surr: hon={binMdHon} bin={binMdSurr} rc={rcMd} ok={okMd} cat={catMd}"
  IO.println s!"  tags={tagsMd}"
  IO.println s!"  why={whyMd}"

  -- V-U3 Runtime-only tag 245 (LeanClosure) inside ModuleData.entries (slot 4).
  let entPtrs := arrElemsOf vu3Orig (rU64 vu3Orig (rootOffOf vu3Orig + 40))
  let entPairOff := entPtrs[0]! - baseAddrOf vu3Orig
  let tag245Bytes := vu3Orig.set! (entPairOff + 7) 245
  let tag245Dir := tmpDir / "vu3_tag245_entries"
  IO.FS.createDirAll tag245Dir
  let tag245Path := tag245Dir / "VU3Base.olean"
  IO.FS.writeBinFile tag245Path tag245Bytes
  let bin245 := binErrTag (validateOleanBinaryChain `VU3Base #[tag245Bytes] #[])
  let (rc245, ok245, cat245, tags245, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vu3_tag245_entries" #[("VU3Base", #[tag245Path], #[])] #["VU3Base"] #["VU3Base"]
  let why245 ← cliWhy reqDir "vu3_tag245_entries" "invalid object (tag=245)"
  pyCases := pyCases.push (mkPyCase "vu3_tag245_entries" "VU3Base" #[tag245Path] #[] false
    "invalid object (tag 245)")
  IO.println s!"VU3_tag245_entries: bin={bin245} rc={rc245} ok={ok245} cat={cat245}"
  IO.println s!"  tags={tags245}"
  IO.println s!"  why={why245}"

  -- Every runtime-only object tag (244, 245, 247, 251..255) and a non-zero
  -- reference count are rejected on the same `ModuleData.entries` object.
  let mut rtRejected := 0
  for t in [244, 245, 247, 251, 252, 253, 254, 255] do
    let tBytes := vu3Orig.set! (entPairOff + 7) t.toUInt8
    let needle := s!"invalid object (tag={t})"
    if binWhy (validateOleanBinaryChain `VU3Base #[tBytes] #[]) needle
        == s!"malformedOleanRegion/{needle}" then
      rtRejected := rtRejected + 1
    let tDir := tmpDir / s!"vu3_rt_tag_{t}"
    IO.FS.createDirAll tDir
    IO.FS.writeBinFile (tDir / "VU3Base.olean") tBytes
    pyCases := pyCases.push (mkPyCase s!"vu3_rt_tag_{t}" "VU3Base" #[tDir / "VU3Base.olean"]
      #[] false s!"invalid object (tag {t})" "region_objects")
  let rcBytes := wU32 vu3Orig entPairOff 1
  let rcDir := tmpDir / "vu3_nonzero_rc"
  IO.FS.createDirAll rcDir
  IO.FS.writeBinFile (rcDir / "VU3Base.olean") rcBytes
  pyCases := pyCases.push (mkPyCase "vu3_nonzero_rc" "VU3Base" #[rcDir / "VU3Base.olean"]
    #[] false "invalid object (tag 0)" "region_objects")
  let binRc := binWhy (validateOleanBinaryChain `VU3Base #[rcBytes] #[]) "invalid object (tag=0)"
  IO.println s!"VU3_runtime_tags: rejected={rtRejected}/8"
  IO.println s!"VU3_nonzero_rc: bin={binRc}"

  -- V-U3 direct validateUtf8Slice / validateStringUtf8 / validateMDataInMemory.
  let okU0 := exceptOkEq (validateUtf8Slice "".toUTF8 0 0) 0
  let okU1 := exceptOkEq (validateUtf8Slice "hello".toUTF8 0 5) 5
  let okU2 := exceptOkEq (validateUtf8Slice (ByteArray.mk #[0xC3, 0xA9]) 0 2) 1
  let okU3 := exceptOkEq (validateUtf8Slice (ByteArray.mk #[0xE2, 0x82, 0xAC]) 0 3) 1
  let okU4 := exceptOkEq (validateUtf8Slice (ByteArray.mk #[0xF0, 0x9F, 0x98, 0x80]) 0 4) 1
  let okStr := (validateStringUtf8 "hello € 😀").isOk
  let negSlices : Array ByteArray := #[
    ByteArray.mk #[0xED, 0xA0, 0x80],
    ByteArray.mk #[0xED, 0xBF, 0xBF],
    ByteArray.mk #[0xC2],
    ByteArray.mk #[0xE2, 0x82],
    ByteArray.mk #[0xF0, 0x9F, 0x98],
    ByteArray.mk #[0xC0, 0xAF],
    ByteArray.mk #[0xE0, 0x80, 0xAF],
    ByteArray.mk #[0xF0, 0x80, 0x80, 0xAF],
    ByteArray.mk #[0xF4, 0x90, 0x80, 0x80],
    ByteArray.mk #[0xFF],
    ByteArray.mk #[0x80],
    ByteArray.mk #[0x41, 0x00, 0x42]
  ]
  let allNegRejected := negSlices.all fun bs => !(validateUtf8Slice bs 0 bs.size).isOk
  let richMData : MData :=
    ((((({} : MData).insert `s (.ofString "hello € 😀")).insert `b (.ofBool true)).insert
      `n (.ofName `foo.bar)).insert `k (.ofNat 42)).insert `stx
        (.ofSyntax (.node .none `myKind #[.atom .none "tok", .ident .none "id".toRawSubstring `id []]))
  let richMdOk := (validateMDataInMemory richMData).isOk
  IO.println s!"VU3_direct_utf8_mdata: pos={okU0 && okU1 && okU2 && okU3 && okU4 && okStr} allNeg={allNegRejected} richMdOk={richMdOk}"

  -- V-U3 in-memory forged `m_length`: load the crash-safe `mlength_mismatch`
  -- `.olean` (valid ASCII `"ABCDEFGH"` + NUL, only `m_length=99`, zero unsafe
  -- casts) and confirm BOTH `validateStringUtf8` and `validateExprInMemory`
  -- catch the scalar-count mismatch in memory.
  let mlPath := tmpDir / "vu3_mlength_mismatch" / "VU3Base.olean"
  let (badStrExpr, badStr) : Expr × String ← try
      searchPathRef.set [System.FilePath.mk sysroot / "lib" / "lean"]
      let arts : NameMap ImportArtifacts :=
        ({} : NameMap ImportArtifacts).insert `VU3Base (.ofArrays #[#[mlPath], #[]])
      let sEnv ← importModules #[{ module := `VU3Base }] {} (trustLevel := 0)
        (plugins := #[]) (loadExts := false) (level := .private) (arts := arts)
      match sEnv.find? `vu3StrLit with
      | some (.defnInfo dv) =>
        match dv.value with
        | .lit (.strVal s) => pure (dv.value, s)
        | _ => throwError "expected strVal literal for vu3StrLit"
      | _ => throwError "expected vu3StrLit defnInfo"
    finally
      searchPathRef.set savedSP
  let mlNeed := "m_length (99) disagrees with UTF-8 scalar count (8)"
  let inMemStrRes := match validateStringUtf8 badStr with
    | .ok () => "UNEXPECTED_OK"
    | .error msg => if (msg.splitOn mlNeed).length > 1 then mlNeed else s!"MISSING<{msg}>"
  let inMemExprRes := binWhy (validateExprInMemory badStrExpr) mlNeed
  let inMemHonestOk := (validateStringUtf8 "ABCDEFGH").isOk
  IO.println s!"VU3_inmem_mlength: honestOk={inMemHonestOk}"
  IO.println s!"  str={inMemStrRes}"
  IO.println s!"  expr={inMemExprRes}"

  -- V-U3 in-memory twins: a forged-`m_length` `Literal.strVal`, and a forged
  -- `MData.ofSyntax` atom string loaded from a patched `.olean`, each behind
  -- an `Expr.equal` honest twin, so only the per-node integrity scan behind
  -- the `StrictExprKey` memo hit can catch them.
  let honestStrExpr : Expr := .lit (.strVal "ABCDEFGH")
  let strKeyEq : Bool := (StrictExprKey.mk honestStrExpr) == (StrictExprKey.mk badStrExpr)
  let strTwin := binWhy (validateExprInMemory (.app honestStrExpr badStrExpr)) mlNeed
  let mdTwinDir := tmpDir / "vu3_mdata_mlength"
  IO.FS.createDirAll mdTwinDir
  IO.FS.writeBinFile (mdTwinDir / "VU3MData.olean") (wU64 vu3MdOrig (mdTokOff + 24) 9)
  let forgedMd : Expr ← try
      searchPathRef.set [System.FilePath.mk sysroot / "lib" / "lean"]
      let arts : NameMap ImportArtifacts :=
        ({} : NameMap ImportArtifacts).insert `VU3MData
          (.ofArrays #[#[mdTwinDir / "VU3MData.olean"], #[]])
      let mEnv ← importModules #[{ module := `VU3MData }] {} (trustLevel := 0)
        (plugins := #[]) (loadExts := false) (level := .private) (arts := arts)
      match mEnv.find? `vu3MDataDef with
      | some (.defnInfo dv) => pure dv.value
      | _ => throwError "expected vu3MDataDef defnInfo"
    finally
      searchPathRef.set savedSP
  let honestMd : Expr :=
    .mdata (({} : MData).insert `k (.ofSyntax (.atom .none "MDATATOK"))) (.lit (.natVal 0))
  let mdNeed := "m_length (9) disagrees with UTF-8 scalar count (8)"
  let mdKeyEq : Bool := (StrictExprKey.mk honestMd) == (StrictExprKey.mk forgedMd)
  let mdHonest := binErrTag (validateExprInMemory (.app honestMd honestMd))
  IO.println s!"VU3_inmem_str_twin: keyEq={strKeyEq}"
  IO.println s!"  twin={strTwin}"
  IO.println s!"VU3_inmem_mdata_twin: keyEq={mdKeyEq} honestPair={mdHonest}"
  IO.println s!"  twin={binWhy (validateExprInMemory (.app honestMd forgedMd)) mdNeed}"
  IO.println s!"  alone={binWhy (validateExprInMemory forgedMd) mdNeed}"
  let uGrid := leanUtf8Grid
  let uErr := (uGrid.toList.filter (· == 'E')).length
  IO.println s!"VU3_utf8_grid: n={uGrid.length} ok={uGrid.length - uErr} err={uErr}"
  return pyCases

def runVF4 (ctx : HarnessCtx) (badLam : Expr) : CoreM (Array Json) := do
  let { tmpDir, sysroot, childPath, leanBin, runnerPath, reqDir, env, .. } := ctx
  -- V-F4: _kernel_fresh Prefix Guard & LocalContext / Kernel Query Validation
  let vf4Src := tmpDir / "vf4_src"
  compileFixture leanBin vf4Src "VF4Decl"
    ("prelude\nimport Init.Prelude\ndef _kernel_fresh : Nat := 0\n" ++
     "def vf4UsesFresh : Nat := _kernel_fresh\n") childPath
  compileFixture leanBin vf4Src "VF4Binder"
    "prelude\nimport Init.Prelude\ndef vf4Binder (_kernel_fresh_x : Nat) : Nat := _kernel_fresh_x\n" childPath
  compileFixture leanBin vf4Src "VF4Level"
    "prelude\nimport Init.Prelude\ndef vf4Level.{_kernel_fresh_u} (α : Sort _kernel_fresh_u) (x : α) : α := x\n" childPath

  for (m, needle) in #[
      ("VF4Decl", "declaration name carries forbidden _kernel_fresh component"),
      ("VF4Binder", "expression carries forbidden _kernel_fresh name _kernel_fresh_x"),
      ("VF4Level", "level parameter _kernel_fresh_u carries forbidden _kernel_fresh")] do
    let (rc, ok, cat, tags, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
      reqDir s!"vf4_{m}" #[(m, #[vf4Src / s!"{m}.olean"], #[])] #[m] #[m]
    let why ← cliWhy reqDir s!"vf4_{m}" needle
    IO.println s!"VF4_live_{m}: rc={rc} ok={ok} cat={cat} tags={tags}"
    IO.println s!"  why={why}"
  -- An ordinary declaration whose body references the `_kernel_fresh`
  -- constant is reported on its own (expression scan of `.const` names).
  let whyRef ← cliWhy reqDir "vf4_VF4Decl"
    "vf4UsesFresh (VF4Decl): expression carries forbidden _kernel_fresh name _kernel_fresh"
  IO.println s!"VF4_live_reference: why={(whyRef.splitOn "MISSING").length == 1}"

  -- V-F4 near misses: only the reserved `_kernel_fresh` prefix is banned.
  -- `VF4Near` joins the untampered live batch as a false-positive control.
  compileFixture leanBin vf4Src "VF4Near"
    ("prelude\nimport Init.Prelude\n" ++
     "def kernel_fresh (x_kernel_fresh : Nat) : Nat := x_kernel_fresh\n" ++
     "def vf4Near.{kernel_fresh_u} (α : Sort kernel_fresh_u) (x : α) : α := x\n") childPath
  let nearClean := [`kernel_fresh, `_kernel_fres, `x_kernel_fresh,
    (Name.anonymous.str "_kernel").num 0].all (!hasKernelFreshComponent ·)
  let nearHits := [`_kernel_fresh, (Name.anonymous.str "_kernel_fresh").num 0,
    `Foo._kernel_fresh_x.bar].all hasKernelFreshComponent
  let nearExprOk := (validateExprInMemory
    (.lam `kernel_fresh_b (.const ``Nat []) (.bvar 0) .default)).isOk
  IO.println s!"VF4_near_miss: clean={nearClean} hits={nearHits} expr={nearExprOk}"

  -- V-F4 live `lean4#16767` payload: a stored theorem whose statement is
  -- `(fun x : Bool => fvar _kernel_fresh.0) = (fun x => x)`, "proved" by
  -- `Eq.refl` and admitted into the fixture without kernel type checking.
  compileFixture leanBin vf4Src "VF4Payload"
    ("import Lean.Elab.Command\nopen Lean\n" ++
     "set_option debug.skipKernelTC true in\n" ++
     "run_cmd Elab.Command.liftCoreM do\n" ++
     "  let fv := Expr.fvar ⟨(Name.anonymous.str \"_kernel_fresh\").num 0⟩\n" ++
     "  let bb := Expr.forallE `x (mkConst ``Bool) (mkConst ``Bool) .default\n" ++
     "  let lhs := Expr.lam `x (mkConst ``Bool) fv .default\n" ++
     "  let rhs := Expr.lam `x (mkConst ``Bool) (.bvar 0) .default\n" ++
     "  let ty := mkApp3 (mkConst ``Eq [levelOne]) bb lhs rhs\n" ++
     "  let pf := mkApp2 (mkConst ``Eq.refl [levelOne]) bb rhs\n" ++
     "  addDecl (.thmDecl {\n" ++
     "    name := `vf4Payload, levelParams := [], type := ty, value := pf })\n") childPath
  let plOrig ← IO.FS.readBinFile (vf4Src / "VF4Payload.olean")
  let binPl := binErrTag (validateOleanBinaryChain `VF4Payload #[plOrig] #[])
  let (rcPl, okPl, catPl, tagsPl, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vf4_payload" #[("VF4Payload", #[vf4Src / "VF4Payload.olean"], #[])]
    #["VF4Payload"] #["VF4Payload"] (toolchainRoots := #["Init", "Std", "Lean"])
  let whyPl ← cliWhy reqDir "vf4_payload"
    "vf4Payload (VF4Payload): expression carries forbidden _kernel_fresh name"
  let whyPlOpen ← cliWhy reqDir "vf4_payload" "open expression in stored declaration"
  -- Hiding the free variable (clearing `hasFVar` consistently on the `fvar`
  -- and on every ancestor in the statement) is caught before import.
  let plBase := baseAddrOf plOrig
  let some plThmValOff := findConstValOff? plOrig `vf4Payload
    | throwError "vf4Payload not found in VF4Payload.olean"
  let plCvOff := rU64 plOrig (plThmValOff + 8) - plBase
  let (plHidden, plCleared) := clearHasFVar plOrig (rU64 plOrig (plCvOff + 24))
  let binPlHidden := binWhy (validateOleanBinaryChain `VF4Payload #[plHidden] #[])
    "forged Expr.m_data (tag=1)"
  IO.println s!"VF4_payload_live: bin={binPl} rc={rcPl} ok={okPl} cat={catPl}"
  IO.println s!"  tags={tagsPl}"
  IO.println s!"  why={whyPl}"
  IO.println s!"  why={whyPlOpen}"
  IO.println s!"VF4_payload_hidden_fvar: cleared={plCleared}"
  IO.println s!"  bin={binPlHidden}"

  -- V-F4 direct empty-LocalContext lean4#16767 exploit & syntactic positions.
  let kfLhs : Expr :=
    .lam `x (.const ``Bool []) (.fvar ⟨(Name.anonymous.str "_kernel_fresh").num 0⟩) .default
  let kfRhs : Expr := .lam `x (.const ``Bool []) (.bvar 0) .default
  -- Exploit witness on the pinned toolchain: the UNGUARDED kernel accepts the
  -- collision as a definitional equality; every guarded entry point refuses.
  let rawDefEq := match Kernel.isDefEq env LocalContext.empty kfLhs kfRhs with
    | .ok b => toString b
    | .error _ => "error"
  IO.println s!"VF4_empty_lctx_0: unguardedKernelIsDefEq={rawDefEq}"
  let kfQueryTag := binErrTag (validateKernelQuery LocalContext.empty #[kfLhs, kfRhs])
  let kfDefEqTag := binErrTag (safeKernelIsDefEq env LocalContext.empty kfLhs kfRhs)
  let kfCheckTag := binErrTag (safeKernelCheck env LocalContext.empty kfLhs)
  let kfWhnfTag := binErrTag (safeKernelWhnf env LocalContext.empty kfLhs)
  IO.println s!"VF4_empty_lctx_1: query={kfQueryTag} isDefEq={kfDefEqTag}"
  IO.println s!"VF4_empty_lctx_2: check={kfCheckTag} whnf={kfWhnfTag}"

  let kfLvlParam := binErrTag (validateExprInMemory (.sort (.param `_kernel_fresh_u)))
  let kfLvlMVar := binErrTag (validateExprInMemory (.sort (.mvar ⟨`_kernel_fresh_lm⟩)))
  let kfBinder := binErrTag (validateExprInMemory (.lam `_kernel_fresh_b (.const ``Nat []) (.bvar 0) .default))
  let kfFVar := binErrTag (validateExprInMemory (.fvar ⟨(Name.anonymous.str "_kernel_fresh").num 0⟩))
  let kfConst := binErrTag (validateExprInMemory (.const `Foo._kernel_fresh_c []))
  let kfProj := binErrTag (validateExprInMemory (.proj `Foo._kernel_fresh_s 0 (.const `x [])))
  let scanLvlParam := match scanExprKernelFresh (.sort (.param `_kernel_fresh_u)) with
    | .ok (some n) => hasKernelFreshComponent n | _ => false
  let scanLvlMVar := match scanExprKernelFresh (.sort (.mvar ⟨`_kernel_fresh_lm⟩)) with
    | .ok (some n) => hasKernelFreshComponent n | _ => false
  IO.println s!"VF4_pos_1: lp={kfLvlParam} lm={kfLvlMVar}"
  IO.println s!"VF4_pos_2: bind={kfBinder} fvar={kfFVar}"
  IO.println s!"VF4_pos_3: const={kfConst} proj={kfProj}"
  IO.println s!"VF4_pos_4: scanLP={scanLvlParam} scanLM={scanLvlMVar}"

  -- V-F4 undeclared fvar and malformed/aliased/non-telescopic LocalContext.
  let undFVarTag := binErrTag (validateKernelQuery LocalContext.empty #[.fvar ⟨`ordinary_fv⟩])
  let undCheckTag := binErrTag (safeKernelCheck env LocalContext.empty (.fvar ⟨`ordinary_fv⟩))
  let badBVarTag := binErrTag (validateKernelQuery LocalContext.empty #[.bvar 0])
  let badMVarTag := binErrTag (validateKernelQuery LocalContext.empty #[.mvar ⟨`m0⟩])

  let dA : LocalDecl := .cdecl 0 ⟨`a⟩ `a (.const ``Nat []) .default .default
  let dA1 : LocalDecl := .cdecl 1 ⟨`a⟩ `a (.const ``Nat []) .default .default
  let dB0 : LocalDecl := .cdecl 0 ⟨`a⟩ `a (.const ``Bool []) .default .default
  let dBOob : LocalDecl := .cdecl 5 ⟨`b⟩ `b (.const ``Nat []) .default .default
  let dBEmpty : LocalDecl := .cdecl 1 ⟨`b⟩ `b (.const ``Nat []) .default .default
  let lctxMissingMap : LocalContext := {
    fvarIdToDecl := {}
    decls := (#[some dA] : Array (Option LocalDecl)).toPArray'
  }
  -- `a -> dA` lets the forward loop pass so the reverse loop catches `b -> dA`.
  let lctxAliased : LocalContext := {
    fvarIdToDecl := (({} : PersistentHashMap FVarId LocalDecl).insert ⟨`a⟩ dA).insert ⟨`b⟩ dA
    decls := (#[some dA] : Array (Option LocalDecl)).toPArray'
  }
  let dBadIdx : LocalDecl := .cdecl 1 ⟨`a⟩ `a (.const ``Nat []) .default .default
  let lctxBadIdx : LocalContext := {
    fvarIdToDecl := ({} : PersistentHashMap FVarId LocalDecl).insert ⟨`a⟩ dBadIdx
    decls := (#[some dBadIdx] : Array (Option LocalDecl)).toPArray'
  }
  let lctxDupFv : LocalContext := {
    fvarIdToDecl := ({} : PersistentHashMap FVarId LocalDecl).insert ⟨`a⟩ dA
    decls := (#[some dA, some dA1] : Array (Option LocalDecl)).toPArray'
  }
  let lctxDisagree : LocalContext := {
    fvarIdToDecl := ({} : PersistentHashMap FVarId LocalDecl).insert ⟨`a⟩ dB0
    decls := (#[some dA] : Array (Option LocalDecl)).toPArray'
  }
  let lctxOobMap : LocalContext := {
    fvarIdToDecl := (({} : PersistentHashMap FVarId LocalDecl).insert ⟨`a⟩ dA).insert ⟨`b⟩ dBOob
    decls := (#[some dA] : Array (Option LocalDecl)).toPArray'
  }
  let lctxEmptySlot : LocalContext := {
    fvarIdToDecl := (({} : PersistentHashMap FVarId LocalDecl).insert ⟨`a⟩ dA).insert ⟨`b⟩ dBEmpty
    decls := (#[some dA, none] : Array (Option LocalDecl)).toPArray'
  }
  let fv0 : FVarId := ⟨`fv0⟩
  let fv1 : FVarId := ⟨`fv1⟩
  let eqFv1 := mkApp3 (.const ``Eq [Level.one]) (.const ``Nat []) (.fvar fv1) (.fvar fv1)
  let dFwd0 : LocalDecl := .cdecl 0 fv0 `h0 eqFv1 .default .default
  let dFwd1 : LocalDecl := .cdecl 1 fv1 `x1 (.const ``Nat []) .default .default
  let lctxNonTele : LocalContext := {
    fvarIdToDecl := (({} : PersistentHashMap FVarId LocalDecl).insert fv0 dFwd0).insert fv1 dFwd1
    decls := (#[some dFwd0, some dFwd1] : Array (Option LocalDecl)).toPArray'
  }
  let lctxSelfLet : LocalContext := {
    fvarIdToDecl := ({} : PersistentHashMap FVarId LocalDecl).insert fv0
      (.ldecl 0 fv0 `v0 (.const ``Nat []) (.fvar fv0) false .default)
    decls := (#[some (.ldecl 0 fv0 `v0 (.const ``Nat []) (.fvar fv0) false .default)] : Array (Option LocalDecl)).toPArray'
  }
  let lctxBadAux : LocalContext := {
    auxDeclToFullName := ({} : FVarIdMap Name).insert ⟨`ghost_aux⟩ `Ghost
  }
  -- `fvarIdToDecl` carries `badLam` (same top Expr.Data and `Expr.equal` as
  -- `honestLam` in `decls[0]`): only the `localDeclIntegrityScan` passes over
  -- the `fvarIdToDecl` entry (forward and reverse) can catch it.
  let honestLam : Expr :=
    .lam `x (.const ``Nat []) (.app (.const ``Nat.succ []) (.bvar 0)) .default
  let dHonSlot : LocalDecl := .cdecl 0 ⟨`a⟩ `a honestLam .default .default
  let dBadMap : LocalDecl := .cdecl 0 ⟨`a⟩ `a badLam .default .default
  let lctxHonTwin : LocalContext := {
    fvarIdToDecl := ({} : PersistentHashMap FVarId LocalDecl).insert ⟨`a⟩ dHonSlot
    decls := (#[some dHonSlot] : Array (Option LocalDecl)).toPArray'
  }
  let lctxBadMapTwin : LocalContext := {
    fvarIdToDecl := ({} : PersistentHashMap FVarId LocalDecl).insert ⟨`a⟩ dBadMap
    decls := (#[some dHonSlot] : Array (Option LocalDecl)).toPArray'
  }
  let lctxChecks : Array (String × LocalContext × String × String) := #[
    ("missingMap", lctxMissingMap, "malformedLocalContext", "missing from fvarIdToDecl"),
    ("alias", lctxAliased, "malformedLocalContext", "aliased fvarIdToDecl key b != decl.fvarId a"),
    ("idx", lctxBadIdx, "malformedLocalContext", "slot index mismatch (slot=0, d.index=1)"),
    ("dupFv", lctxDupFv, "malformedLocalContext", "duplicate fvarId a in LocalContext.decls"),
    ("disagree", lctxDisagree, "malformedLocalContext", "disagrees with fvarIdToDecl[a]"),
    ("oobMap", lctxOobMap, "malformedLocalContext", "out of decls bounds 1"),
    ("emptySlot", lctxEmptySlot, "malformedLocalContext", "points to empty slot 1"),
    ("nonTele", lctxNonTele, "malformedLocalContext", "telescopic scoping violation"),
    ("selfLet", lctxSelfLet, "malformedLocalContext", "telescopic scoping violation"),
    ("badAux", lctxBadAux, "malformedLocalContext", "undeclared fvar ghost_aux"),
    ("mapForgedChild", lctxBadMapTwin, "forgedExprMData", "forged Expr.m_data")
  ]
  let lctxBad := lctxChecks.filterMap fun (lbl, lc, tag, need) =>
    let got := binWhy (validateLocalContext lc) need
    if got == s!"{tag}/{need}" then none else some s!"{lbl}={got}"
  let twinHonOk := (validateLocalContext lctxHonTwin).isOk
  let twinEqTrue : Bool := Expr.equal honestLam badLam
  IO.println s!"VF4_bad_1: undFVar={undFVarTag}/{undCheckTag}"
  IO.println s!"VF4_bad_2: bvar={badBVarTag} mvar={badMVarTag}"
  IO.println s!"VF4_lctx_matrix: n={lctxChecks.size} bad={lctxBad} twinEq={twinEqTrue} twinHonOk={twinHonOk}"

  -- `LocalDecl.userName` with a forged `String.m_length` (bytes and
  -- `Name.hash` honest), loaded from the patched binder-name `.olean`: on the
  -- `fvarIdToDecl` side only the deep `m_length` comparison of
  -- `localDeclExactEq` can reject it; on the `decls` side the name validator
  -- does.
  let savedSP ← searchPathRef.get
  let bnPath := tmpDir / "vm2_binder_twin" / "VM2Twin.olean"
  let forgedX : Name ← try
      searchPathRef.set [System.FilePath.mk sysroot / "lib" / "lean"]
      let arts : NameMap ImportArtifacts :=
        ({} : NameMap ImportArtifacts).insert `VM2Twin (.ofArrays #[#[bnPath], #[]])
      let xEnv ← importModules #[{ module := `VM2Twin }] {} (trustLevel := 0)
        (plugins := #[]) (loadExts := false) (level := .private) (arts := arts)
      match xEnv.find? `twinFn with
      | some (.defnInfo dv) =>
        match dv.value with
        | .lam bn _ _ _ => pure bn
        | _ => throwError "twinFn binder not found"
      | _ => throwError "twinFn not found"
    finally
      searchPathRef.set savedSP
  let unForged : Bool := forgedX == `x && match forgedX with
    | .str _ s => s.length == 2
    | _ => false
  let dHonX : LocalDecl := .cdecl 0 ⟨`a⟩ `x (.const ``Nat []) .default .default
  let dForgedX : LocalDecl := .cdecl 0 ⟨`a⟩ forgedX (.const ``Nat []) .default .default
  let lctxMapForged : LocalContext := {
    fvarIdToDecl := ({} : PersistentHashMap FVarId LocalDecl).insert ⟨`a⟩ dForgedX
    decls := (#[some dHonX] : Array (Option LocalDecl)).toPArray'
  }
  let lctxSlotForged : LocalContext := {
    fvarIdToDecl := ({} : PersistentHashMap FVarId LocalDecl).insert ⟨`a⟩ dHonX
    decls := (#[some dForgedX] : Array (Option LocalDecl)).toPArray'
  }
  let unMap := binWhy (validateLocalContext lctxMapForged) "disagrees with fvarIdToDecl[a]"
  let unSlot := binWhy (validateLocalContext lctxSlotForged)
    "m_length (2) disagrees with UTF-8 scalar count (1)"
  IO.println s!"VF4_lctx_username_mlength: forged={unForged}"
  IO.println s!"  map={unMap}"
  IO.println s!"  slot={unSlot}"

  -- V-F4 positive control: honest LocalContext (x : Nat, h : x = x).
  let fx : FVarId := ⟨`x_ok⟩
  let fh : FVarId := ⟨`h_ok⟩
  let eqXX := mkApp3 (.const ``Eq [Level.one]) (.const ``Nat []) (.fvar fx) (.fvar fx)
  let honestLctx :=
    (LocalContext.empty.mkLocalDecl fx `x (.const ``Nat [])).mkLocalDecl fh `h eqXX
  let hcValid := (validateLocalContext honestLctx).isOk
  let hcCheck := match safeKernelCheck env honestLctx (.fvar fh) with
    | .ok ty => ty == eqXX | .error _ => false
  let hcDefEq := match safeKernelIsDefEq env honestLctx
      (.app (.const ``Nat.succ []) (.fvar fx)) (.app (.const ``Nat.succ []) (.fvar fx)) with
    | .ok true => true | _ => false
  let hcWhnf := match safeKernelWhnf env honestLctx
      (.app (.lam `y (.const ``Nat []) (.bvar 0) .default) (.fvar fx)) with
    | .ok r => r == Expr.fvar fx | .error _ => false
  IO.println s!"VF4_honest_control: lctx={hcValid} check={hcCheck} isDefEq={hcDefEq} whnf={hcWhnf}"

  -- V-F4 kernel query matrix: `validateKernelQuery` lparams/level-mvar/fuel
  -- threading and `safeKernelCheck`/`safeKernelIsDefEq` error/false branches.
  let kqChecks : Array (String × Except Violation Unit × String × String) := #[
    ("dupLp", validateKernelQuery LocalContext.empty #[.sort (.param `u)] [`u, `u] true,
      "forgedLevelMData", "duplicate level parameter u in kernel query"),
    ("freshLp", validateKernelQuery LocalContext.empty #[.sort .zero] [`_kernel_fresh_u] true,
      "kernelFreshCollision", "forbidden _kernel_fresh name component in _kernel_fresh_u"),
    ("unboundLp", validateKernelQuery LocalContext.empty #[.sort (.param `v)] [`u] true,
      "forgedLevelMData", "unbound Level.param v"),
    ("sortLMVar", validateKernelQuery LocalContext.empty #[.sort (.mvar ⟨`lm⟩)],
      "malformedKernelQuery", "level metavariable forbidden in kernel query"),
    ("constLMVar", validateKernelQuery LocalContext.empty #[.const ``Nat [.mvar ⟨`lm⟩]],
      "malformedKernelQuery", "level metavariable in Expr.const forbidden in kernel query"),
    ("fuel0", validateKernelQuery LocalContext.empty #[.sort .zero] [`u] false 0,
      "auditFuelExhausted", "in-memory Name validation exhausted fuel"),
    ("fuelLctx", validateKernelQuery honestLctx #[.fvar fx] [`u] false 2,
      "auditFuelExhausted", "LocalContext validation exhausted fuel"),
    ("fuelExpr", validateKernelQuery LocalContext.empty #[.sort .zero] [`u] false 2,
      "auditFuelExhausted", "in-memory Expr validation exhausted fuel")
  ]
  let kqBad := kqChecks.filterMap fun (lbl, res, tag, need) =>
    let got := binWhy res need
    if got == s!"{tag}/{need}" then none else some s!"{lbl}={got}"
  let boundLpOk := (validateKernelQuery LocalContext.empty #[.sort (.param `u)] [`u] true).isOk
  let illTypedCheck := binWhy
    (safeKernelCheck env LocalContext.empty (.app (.const ``Nat []) (.const ``Nat [])))
    "Kernel.check rejected expression"
  let falseDefEq := match safeKernelIsDefEq env LocalContext.empty
      (.lit (.natVal 0)) (.lit (.natVal 1)) with
    | .ok false => true | _ => false
  IO.println s!"VF4_kernel_query_matrix: n={kqChecks.size} boundLp={boundLpOk} falseDefEq={falseDefEq} bad={kqBad}"
  IO.println s!"  illTypedCheck={illTypedCheck}"
  return #[]

/-- Live `ModuleData.entries` checks for `Meta.instanceExtension` (`ent.val`
validation and `nativeRoots` seeding via `Lean.reduceBool`) and
`Meta.defaultInstanceExtension` (both `instanceName` and `className`
`_kernel_fresh` checks) on a real compiled instance fixture. -/
def runVF4Inst (ctx : HarnessCtx) : CoreM Unit := do
  let { tmpDir, sysroot, childPath, leanBin, runnerPath, reqDir, .. } := ctx
  let vf4Src := tmpDir / "vf4_src"
  compileFixture leanBin vf4Src "VF4Inst"
    ("prelude\nimport Init.Prelude\n" ++
     "class VF4Cls (α : Type) where\n  val : α\n" ++
     "@[default_instance] instance vf4Inst : VF4Cls Nat where\n  val := 0\n") childPath
  let instOrig ← IO.FS.readBinFile (vf4Src / "VF4Inst.olean")
  let instBase := baseAddrOf instOrig
  let instEnts := arrElemsOf instOrig (rU64 instOrig (rootOffOf instOrig + 40))
  let mut instExt? : Option (Nat × Nat × Nat) := none
  let mut defInstExt? : Option (Nat × Nat × Nat) := none
  for h : idx in [0 : instEnts.size] do
    let po := instEnts[idx] - instBase
    let ep := rU64 instOrig (po + 8)
    if let some en := decodeNameAt instOrig ep then
      if en == `Lean.Meta.instanceExtension then
        instExt? := some (idx, ep, rU64 instOrig (po + 16))
      else if en == `Lean.Meta.defaultInstanceExtension then
        defInstExt? := some (idx, ep, rU64 instOrig (po + 16))
  let some (instExtIdx, instExtPtr, instArrPtr) := instExt?
    | throwError "Lean.Meta.instanceExtension not found in VF4Inst.olean"
  let some (diExtIdx, diExtPtr, diArrPtr) := defInstExt?
    | throwError "Lean.Meta.defaultInstanceExtension not found in VF4Inst.olean"

  -- 1. `Meta.instanceExtension`: flip bit 40 (`hasFVar`) on existing `ent.val`
  -- AND append a second `GlobalScopedEntry.global` whose `ent.val` is an honest
  -- `Expr.const ``Lean.reduceBool []` (`ModuleData.constants` untouched).
  let instItems := arrElemsOf instOrig instArrPtr
  let item0Ptr := instItems[0]!
  let item0Off := item0Ptr - instBase
  let instEntOff := rU64 instOrig (item0Off + 8) - instBase
  let valOff := rU64 instOrig (instEntOff + 16) - instBase
  let b0 := flipBit instOrig (valOff + 24) 40
  let (b1, pLean, hLean) := appendNameStr b0 1 1723 "Lean"
  let (b2, pRB, _) := appendNameStr b1 pLean hLean "reduceBool"
  let rbData : UInt64 := (Expr.const ``Lean.reduceBool []).data
  let (b3, rbConstPtr) := appendExprConst b2 pRB rbData
  let entAligned := align8 b3
  let newEntPtr := instBase + entAligned.size
  let rawEnt := instOrig.extract instEntOff (instEntOff + 56)
  let b4 := wU64 (entAligned ++ rawEnt) (entAligned.size + 16) rbConstPtr
  let (b5, item1Ptr) := appendCtor b4 0 #[newEntPtr]
  let (b6, newInstArr) := appendArray b5 #[item0Ptr, item1Ptr]
  let (b7, newInstPair) := appendProd b6 instExtPtr newInstArr
  let (b8, newInstEnts) := appendArray b7 (instEnts.set! instExtIdx newInstPair)
  let instPatched := appendModuleDataRoot b8 (slot4? := some newInstEnts)
  let binInst := binErrTag (validateOleanBinaryChain `VF4Inst #[instPatched] #[])
  let instDir := tmpDir / "vf4_inst_entries"
  IO.FS.createDirAll instDir
  let instPath := instDir / "VF4Inst.olean"
  IO.FS.writeBinFile instPath instPatched
  let (_, okInst, _, tagsInst, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vf4_inst_entries" #[("VF4Inst", #[instPath], #[])] #["VF4Inst"] #["VF4Inst"]
  let whyInstVal ← cliWhy reqDir "vf4_inst_entries"
    "Meta.instanceExtension entry failed validation: forged Expr.m_data"
  let whyInstNat ← cliWhy reqDir "vf4_inst_entries"
    "kernel-native evaluator (Lean.reduceBool / Lean.reduceNat) reachable"
  IO.println s!"VF4_inst_entries: bin={binInst} ok={okInst}"
  IO.println s!"  tags={tagsInst}"
  IO.println s!"  why={whyInstVal}"
  IO.println s!"  why={whyInstNat}"

  -- 2. `Meta.defaultInstanceExtension`: two entries isolating BOTH sides of
  -- `hasKernelFreshComponent d.instanceName || ... d.className`.
  let diItems := arrElemsOf instOrig diArrPtr
  let di0Off := diItems[0]! - instBase
  let diClsPtr := rU64 instOrig (di0Off + 8)
  let diInstPtr := rU64 instOrig (di0Off + 16)
  let diPrio := rU64 instOrig (di0Off + 24)
  let (d1, pFreshInst, _) := appendNameStr instOrig 1 1723 "_kernel_fresh_di"
  let (d2, pFreshCls, _) := appendNameStr d1 1 1723 "_kernel_fresh_cls"
  let (d3, diItemA) := appendCtor d2 0 #[diClsPtr, pFreshInst, diPrio]
  let (d4, diItemB) := appendCtor d3 0 #[pFreshCls, diInstPtr, diPrio]
  let (d5, newDiArr) := appendArray d4 #[diItemA, diItemB]
  let (d6, newDiPair) := appendProd d5 diExtPtr newDiArr
  let (d7, newDiEnts) := appendArray d6 (instEnts.set! diExtIdx newDiPair)
  let diPatched := appendModuleDataRoot d7 (slot4? := some newDiEnts)
  let binDi := binErrTag (validateOleanBinaryChain `VF4Inst #[diPatched] #[])
  let diDir := tmpDir / "vf4_definst_fresh"
  IO.FS.createDirAll diDir
  let diPath := diDir / "VF4Inst.olean"
  IO.FS.writeBinFile diPath diPatched
  let (_, okDi, _, tagsDi, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vf4_definst_fresh" #[("VF4Inst", #[diPath], #[])] #["VF4Inst"] #["VF4Inst"]
  let whyDi ← cliWhy reqDir "vf4_definst_fresh"
    "Meta.defaultInstanceExtension carries forbidden _kernel_fresh name"
  IO.println s!"VF4_definst_fresh: bin={binDi} ok={okDi} tags={tagsDi}"
  IO.println s!"  why={whyDi}"

/-- Positive control: every untampered single-part fixture base (plus the
`_kernel_fresh` near-miss and instance fixtures) passes the full live audit in
one request, so each negative case fails only because of its tamper. -/
def runUntamperedBatch (ctx : HarnessCtx) : CoreM Unit := do
  let { tmpDir, sysroot, childPath, leanBin, runnerPath, reqDir, .. } := ctx
  let mods : Array (String × String) := #[("VQ1Alias", "vq1_src"), ("VM2Base", "vm2_src"),
    ("VM2Twin", "vm2_src"), ("VU3Base", "vu3_src"), ("VF4Near", "vf4_src"),
    ("VF4Inst", "vf4_src")]
  let (rc, ok, _, tags, rep) ← runAuditorCLI leanBin runnerPath childPath sysroot reqDir
    "untampered_batch" (mods.map fun (m, d) => (m, #[tmpDir / d / s!"{m}.olean"], #[]))
    (mods.map (·.1)) (mods.map (·.1))
  IO.println s!"UNTAMPERED_batch: n={mods.size} rc={rc} ok={ok} replay={rep} tags={tags}"

def runVS5Exports (ctx : HarnessCtx) : CoreM (Array Json) := do
  let { tmpDir, sysroot, childPath, leanBin, runnerPath, reqDir, .. } := ctx
  let mut pyCases : Array Json := #[]
  -- V-S5: @[export], forged .ir/.ir.sig exportAttr, main, extern stub, zero.
  let vs5Src := tmpDir / "vs5_src"
  let vs5Path := s!"{vs5Src}:{childPath}"

  -- V-S5a: Live compiled module with @[export].
  compileFixture leanBin vs5Src "VS5Export"
    "prelude\nimport Init.Prelude\n@[export vs5_exp_sym] def vs5Exported (n : Nat) : Nat := n\n" vs5Path
  let (_, okExp, _, tagsExp, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_export" #[("VS5Export", #[vs5Src / "VS5Export.olean"], #[])] #["VS5Export"] #["VS5Export"]
  let whyExp ← cliWhy reqDir "vs5_export" "@[export vs5_exp_sym] is forbidden"
  IO.println s!"VS5_export_attr: ok={okExp}"
  IO.println s!"  tags={tagsExp}"
  IO.println s!"  why={whyExp}"

  -- V-S5a2: Live compiled `module`-system file with a real `@[export]`.
  compileFixture leanBin vs5Src "VS5ModExport"
    ("module\nprelude\npublic import Init.Prelude\n" ++
     "@[export vs5_mod_exp_sym] public def vs5ModExported (n : Nat) : Nat := n\n") vs5Path
  let (mexpOls, mexpIrs) ← copyModParts vs5Src (tmpDir / "vs5_mod_export") "VS5ModExport" true
  let (_, okMExp, _, tagsMExp, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_mod_export" #[("VS5ModExport", mexpOls, mexpIrs)]
    #["VS5ModExport"] #["VS5ModExport"]
  let whyMExp ← cliWhy reqDir "vs5_mod_export" "@[export vs5_mod_exp_sym] is forbidden"
  IO.println s!"VS5_module_export_attr: ok={okMExp}"
  IO.println s!"  tags={tagsMExp}"
  IO.println s!"  why={whyMExp}"

  -- V-S5b: Live compiled module declaring unannotated `main`.
  compileFixture leanBin vs5Src "VS5Main"
    "prelude\nimport Init.System.IO\ndef main : IO Unit := pure ()\n" vs5Path
  let (_, okMain, _, tagsMain, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_main" #[("VS5Main", #[vs5Src / "VS5Main.olean"], #[])] #["VS5Main"] #["VS5Main"]
  let whyMain ← cliWhy reqDir "vs5_main" "unannotated `main` declaration"
  IO.println s!"VS5_unannotated_main: ok={okMain} tags={tagsMain}"
  IO.println s!"  why={whyMain}"

  -- V-S5c: Honest 5-part `module` positive control (recursive apply + lambda).
  compileFixture leanBin vs5Src "VS5ModClean"
    ("module\nprelude\npublic import Init.Prelude\n" ++
     "public def vs5Apply (f : Nat → Nat) : Nat → Nat\n" ++
     "  | Nat.zero => f Nat.zero\n" ++
     "  | Nat.succ k => vs5Apply f k\n" ++
     "public def vs5ModFn (n : Nat) : Nat :=\n" ++
     "  vs5Apply (fun k => Nat.succ k) n\n") vs5Path
  let (cleanOls, cleanIrs) ← copyModParts vs5Src (tmpDir / "vs5_mod_clean") "VS5ModClean" true
  let (rcMC, okMC, _, tagsMC, repMC) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_mod_clean" #[("VS5ModClean", cleanOls, cleanIrs)] #["VS5ModClean"] #["VS5ModClean"]
  pyCases := pyCases.push (mkPyCase "vs5_mod_clean" "VS5ModClean" cleanOls cleanIrs true)
  IO.println s!"VS5_honest_module: rc={rcMC} ok={okMC} replay={repMC} tags={tagsMC}"

  -- V-M2 forward layer pointer (layer 0 .olean points into layer 1 .server).
  let (fwdOls, fwdIrs) ← copyModParts vs5Src (tmpDir / "vm2_fwd_ptr") "VS5ModClean" true
  let fwdL0 ← IO.FS.readBinFile fwdOls[0]!
  let fwdL1 ← IO.FS.readBinFile fwdOls[1]!
  let fwdCnArrOff := rU64 fwdL0 (rootOffOf fwdL0 + 16) - baseAddrOf fwdL0
  let fwdPatched := wU64 fwdL0 (fwdCnArrOff + 24) (rootPtrOf fwdL1)
  IO.FS.writeBinFile fwdOls[0]! fwdPatched
  let (_, okFwd, _, tagsFwd, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vm2_fwd_ptr" #[("VS5ModClean", fwdOls, fwdIrs)] #["VS5ModClean"] #["VS5ModClean"]
  pyCases := pyCases.push (mkPyCase "vm2_fwd_ptr" "VS5ModClean" fwdOls fwdIrs false
    "escapes the region")
  let whyFwd ← cliWhy reqDir "vm2_fwd_ptr" "out-of-region pointer"
  IO.println s!"VM2_forward_layer_ptr: ok={okFwd}"
  IO.println s!"  tags={tagsFwd}"
  IO.println s!"  why={whyFwd}"

  -- V-M2j2: Multi-layer chain parity (Lean + Python): overlapping `.olean` /
  -- `.ir` `baseAddr`, invalid 96-byte empty delta layer, and a valid 96-byte
  -- empty delta positive control.
  let (ovOls, ovIrs) ← copyModParts vs5Src (tmpDir / "vs5_overlap_ir") "VS5ModClean" true
  let ovL0 ← IO.FS.readBinFile ovOls[0]!
  let ovIr0 ← IO.FS.readBinFile ovIrs[0]!
  let ovIr0Bad := wU64 ovIr0 80 (baseAddrOf ovL0)
  IO.FS.writeBinFile ovIrs[0]! ovIr0Bad
  let ovOlBytes ← ovOls.mapM fun p => (IO.FS.readBinFile p : IO ByteArray)
  let ovIrBytes ← ovIrs.mapM fun p => (IO.FS.readBinFile p : IO ByteArray)
  let binOv := binWhy (validateOleanBinaryChain `VS5ModClean ovOlBytes ovIrBytes)
    "overlapping compacted-region layer"
  pyCases := pyCases.push (mkPyCase "vs5_overlap_ir" "VS5ModClean" ovOls ovIrs false
    "overlapping compacted-region layer" "header_layers")

  let (bdOls, bdIrs) ← copyModParts vs5Src (tmpDir / "vs5_bad_empty_delta") "VS5ModClean" true
  let bdL1 ← IO.FS.readBinFile bdOls[1]!
  let bdL1Bad := wU64 (bdL1.extract 0 96) 88 0x1000
  IO.FS.writeBinFile bdOls[1]! bdL1Bad
  let bdOlBytes ← bdOls.mapM fun p => (IO.FS.readBinFile p : IO ByteArray)
  let bdIrBytes ← bdIrs.mapM fun p => (IO.FS.readBinFile p : IO ByteArray)
  let binBd := binWhy (validateOleanBinaryChain `VS5ModClean bdOlBytes bdIrBytes)
    "not a valid 96-byte empty delta layer"
  pyCases := pyCases.push (mkPyCase "vs5_bad_empty_delta" "VS5ModClean" bdOls bdIrs false
    "invalid out-of-region rootPtr" "header_layers")

  let (gdOls, gdIrs) ← copyModParts vs5Src (tmpDir / "vs5_good_empty_delta") "VS5ModClean" true
  let gdL0 ← IO.FS.readBinFile gdOls[0]!
  let gdL1 ← IO.FS.readBinFile gdOls[1]!
  let gdL2 ← IO.FS.readBinFile gdOls[2]!
  IO.FS.writeBinFile gdOls[1]! (wU64 (gdL1.extract 0 96) 88 (rootPtrOf gdL0))
  IO.FS.writeBinFile gdOls[2]! (wU64 (gdL2.extract 0 96) 88 (rootPtrOf gdL0))
  let gdOlBytes ← gdOls.mapM fun p => (IO.FS.readBinFile p : IO ByteArray)
  let gdIrBytes ← gdIrs.mapM fun p => (IO.FS.readBinFile p : IO ByteArray)
  let binGd := binErrTag (validateOleanBinaryChain `VS5ModClean gdOlBytes gdIrBytes)
  pyCases := pyCases.push (mkPyCase "vs5_good_empty_delta" "VS5ModClean" gdOls gdIrs true)
  IO.println s!"VM2_layer_parity: goodDelta={binGd}"
  IO.println s!"  overlap={binOv}"
  IO.println s!"  badDelta={binBd}"

  -- V-S5d: Forged `.ir` `Lean.exportAttr` on clean 5-part `module`.
  let (irExpOls, irExpIrs) ← copyModParts vs5Src (tmpDir / "vs5_ir_export") "VS5ModClean" true
  let irCleanBytes ← IO.FS.readBinFile irExpIrs[1]!
  let some fnNamePtr := findNamePtr? irCleanBytes `vs5ModFn
    | throwError "vs5ModFn name not found in VS5ModClean.ir"
  let (b1, leanPtr, leanH) := appendNameStr irCleanBytes 1 1723 "Lean"
  let (b2, expAttrPtr, _) := appendNameStr b1 leanPtr leanH "exportAttr"
  let (b3, symPtr, _) := appendNameStr b2 1 1723 "vs5_forged_ir_sym"
  let (b4, expPairPtr) := appendProd b3 fnNamePtr symPtr
  let (b5, expArrPtr) := appendArray b4 #[expPairPtr]
  let (b6, extEntryPtr) := appendProd b5 expAttrPtr expArrPtr
  let oldEnts := arrElemsOf irCleanBytes (rU64 irCleanBytes (rootOffOf irCleanBytes + 40))
  let (b7, newEntsPtr) := appendArray b6 (oldEnts.push extEntryPtr)
  let irWithExport := appendModuleDataRoot b7 (slot4? := some newEntsPtr)
  IO.FS.writeBinFile irExpIrs[1]! irWithExport
  let (_, okIrExp, _, tagsIrExp, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_ir_export" #[("VS5ModClean", irExpOls, irExpIrs)] #["VS5ModClean"] #["VS5ModClean"]
  let whyIrExp ← cliWhy reqDir "vs5_ir_export" "@[export vs5_forged_ir_sym] is forbidden"
  IO.println s!"VS5_ir_exportAttr: ok={okIrExp}"
  IO.println s!"  tags={tagsIrExp}"
  IO.println s!"  why={whyIrExp}"

  -- V-S5d2: Forged `Lean.exportAttr` injected into `.ir.sig` ONLY (leaving
  -- `.ir` untouched) hides it from `getModuleIREntries` and isolates the
  -- pre-import `rawExportAttrDecls` defense path; plus a malformed entry.
  let (sigExpOls, sigExpIrs) ← copyModParts vs5Src (tmpDir / "vs5_ir_sig_export") "VS5ModClean" true
  let irSigOrig ← IO.FS.readBinFile sigExpIrs[0]!
  let (sb0, sigFnPtr, _) := appendNameStr irSigOrig 1 1723 "vs5ModFn"
  let (sb1, sigLeanPtr, sigLeanH) := appendNameStr sb0 1 1723 "Lean"
  let (sb2, sigExpAttrPtr, _) := appendNameStr sb1 sigLeanPtr sigLeanH "exportAttr"
  let (sb3, sigSymPtr, _) := appendNameStr sb2 1 1723 "vs5_forged_irsig_sym"
  let (sb4, sigExpPairPtr) := appendProd sb3 sigFnPtr sigSymPtr
  let (sb5, sigExpArrPtr) := appendArray sb4 #[sigExpPairPtr]
  let (sb6, sigExtEntryPtr) := appendProd sb5 sigExpAttrPtr sigExpArrPtr
  let oldSigEnts := arrElemsOf irSigOrig (rU64 irSigOrig (rootOffOf irSigOrig + 40))
  let (sb7, newSigEntsPtr) := appendArray sb6 (oldSigEnts.push sigExtEntryPtr)
  let irSigWithExport := appendModuleDataRoot sb7 (slot4? := some newSigEntsPtr)
  IO.FS.writeBinFile sigExpIrs[0]! irSigWithExport
  let (_, okSigExp, _, tagsSigExp, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_ir_sig_export" #[("VS5ModClean", sigExpOls, sigExpIrs)]
    #["VS5ModClean"] #["VS5ModClean"]
  let whySigExp ← cliWhy reqDir "vs5_ir_sig_export"
    "raw binary @[export vs5_forged_irsig_sym] entry is forbidden"
  -- Malformed `Lean.exportAttr` entry (array element is `Name`, not `Prod`).
  let (mb5, badExpArrPtr) := appendArray sb3 #[sigSymPtr]
  let (mb6, badExtEntryPtr) := appendProd mb5 sigExpAttrPtr badExpArrPtr
  let (mb7, badSigEntsPtr) := appendArray mb6 (oldSigEnts.push badExtEntryPtr)
  let irSigBadExp := appendModuleDataRoot mb7 (slot4? := some badSigEntsPtr)
  let sigOlBytes ← sigExpOls.mapM fun p => (IO.FS.readBinFile p : IO ByteArray)
  let binBadExp := binWhy
    (validateOleanBinaryChain `VS5ModClean sigOlBytes #[irSigBadExp, irCleanBytes])
    "malformed Lean.exportAttr entry"
  IO.println s!"VS5_ir_sig_exportAttr: ok={okSigExp}"
  IO.println s!"  tags={tagsSigExp}"
  IO.println s!"  why={whySigExp}"
  IO.println s!"  malformed={binBadExp}"
  return pyCases

def runVS5ExternZero (ctx : HarnessCtx) : CoreM Unit := do
  let { tmpDir, sysroot, childPath, leanBin, runnerPath, reqDir, .. } := ctx
  let vs5Src := tmpDir / "vs5_src"
  let vs5Path := s!"{vs5Src}:{childPath}"
  let irCleanBytes ← IO.FS.readBinFile (vs5Src / "VS5ModClean.ir")
  let oldEnts := arrElemsOf irCleanBytes (rU64 irCleanBytes (rootOffOf irCleanBytes + 40))

  -- V-S5d3: Forged `IR.Decl.extern` stub in `.ir` without `@[extern]`.
  let (extStOls, extStIrs) ← copyModParts vs5Src (tmpDir / "vs5_ir_extern_stub") "VS5ModClean" true
  let mut cleanDm? : Option (Nat × Nat × Nat) := none
  for h : idx in [0 : oldEnts.size] do
    let po := oldEnts[idx] - baseAddrOf irCleanBytes
    let ep := rU64 irCleanBytes (po + 8)
    if let some en := decodeNameAt irCleanBytes ep then
      if (en.toString.splitOn "declMapExt").length > 1 then
        cleanDm? := some (idx, ep, rU64 irCleanBytes (po + 16))
  let some (cleanDmIdx, cleanDmExtPtr, cleanDmArrPtr) := cleanDm?
    | throwError "IR.declMapExt not found in VS5ModClean.ir"
  let cleanDmElems := arrElemsOf irCleanBytes cleanDmArrPtr
  let mut fnSlot? : Option (Nat × Nat × Nat × Nat) := none
  for h : idx in [0 : cleanDmElems.size] do
    let doff := cleanDmElems[idx] - baseAddrOf irCleanBytes
    let fPtr := rU64 irCleanBytes (doff + 8)
    if decodeNameAt irCleanBytes fPtr == some `vs5ModFn then
      fnSlot? := some (idx, fPtr, rU64 irCleanBytes (doff + 16), rU64 irCleanBytes (doff + 24))
  let some (fnSlotIdx, extFPtr, extXsPtr, extTyPtr) := fnSlot?
    | throwError "vs5ModFn IR.Decl not found in VS5ModClean.ir"
  -- Well-formed `ExternAttrData.mk [.opaque]` (`ExternAttrData` is a 1-field
  -- unboxed structure wrapping `List ExternEntry`; `.opaque` is scalar `7`).
  let (ex0, extDataPtr) := appendListCons irCleanBytes 7 1
  let (ex1, extDeclPtr) := appendIrExternDecl ex0 extFPtr extXsPtr extTyPtr extDataPtr
  let (ex2, newCleanDmArr) := appendArray ex1 (cleanDmElems.set! fnSlotIdx extDeclPtr)
  let (ex3, newCleanDmPair) := appendProd ex2 cleanDmExtPtr newCleanDmArr
  let (ex4, newCleanEnts) := appendArray ex3 (oldEnts.set! cleanDmIdx newCleanDmPair)
  IO.FS.writeBinFile extStIrs[1]! (appendModuleDataRoot ex4 (slot4? := some newCleanEnts))
  let (_, okExtSt, _, tagsExtSt, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_ir_extern_stub" #[("VS5ModClean", extStOls, extStIrs)]
    #["VS5ModClean"] #["VS5ModClean"]
  let whyExtSt ← cliWhy reqDir "vs5_ir_extern_stub"
    "forged IR.Decl.extern stub in IR table without @[extern]"
  IO.println s!"VS5_ir_extern_stub: ok={okExtSt} tags={tagsExtSt}"
  IO.println s!"  why={whyExtSt}"

  -- V-S5d3b: Forged `IR.Decl.extern` targeting `lean_sharecommon_eqv` triggers
  -- BOTH `forgedIrDecl` and `shareCommonForbidden`.
  let (scOls, scIrs) ← copyModParts vs5Src (tmpDir / "vs5_ir_extern_sc") "VS5ModClean" true
  let (sc0, scAllPtr, _) := appendNameStr irCleanBytes 1 1723 "all"
  let (sc1, scSymPtr) := appendString sc0 "lean_sharecommon_eqv"
  let (sc2, scEntPtr) := appendCtor sc1 2 #[scAllPtr, scSymPtr] -- ExternEntry.standard
  let (sc3, scDataPtr) := appendListCons sc2 scEntPtr 1
  let (sc4, scDeclPtr) := appendIrExternDecl sc3 extFPtr extXsPtr extTyPtr scDataPtr
  let (sc5, scDmArr) := appendArray sc4 (cleanDmElems.set! fnSlotIdx scDeclPtr)
  let (sc6, scDmPair) := appendProd sc5 cleanDmExtPtr scDmArr
  let (sc7, scEnts) := appendArray sc6 (oldEnts.set! cleanDmIdx scDmPair)
  IO.FS.writeBinFile scIrs[1]! (appendModuleDataRoot sc7 (slot4? := some scEnts))
  let (_, okSc, _, tagsSc, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_ir_extern_sc" #[("VS5ModClean", scOls, scIrs)]
    #["VS5ModClean"] #["VS5ModClean"]
  let whySc ← cliWhy reqDir "vs5_ir_extern_sc" "IR extern targets lean_sharecommon_*"
  IO.println s!"VS5_ir_extern_sharecommon: ok={okSc}"
  IO.println s!"  tags={tagsSc}"
  IO.println s!"  why={whySc}"

  -- V-S5d3c: `extraConstNames` carrying `main` and `_kernel_fresh_ex`.
  let (mfOls, mfIrs) ← copyModParts vs5Src (tmpDir / "vs5_extra_main_fresh") "VS5ModClean" true
  let cleanExtras := arrElemsOf irCleanBytes (rU64 irCleanBytes (rootOffOf irCleanBytes + 32))
  let (mf1, mfMainPtr, _) := appendNameStr irCleanBytes 1 1723 "main"
  let (mf2, mfFreshPtr, _) := appendNameStr mf1 1 1723 "_kernel_fresh_ex"
  let (mf3, mfExArr) := appendArray mf2 ((cleanExtras.push mfMainPtr).push mfFreshPtr)
  IO.FS.writeBinFile mfIrs[1]! (appendModuleDataRoot mf3 (slot3? := some mfExArr))
  let (_, okMf, _, tagsMf, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_extra_main_fresh" #[("VS5ModClean", mfOls, mfIrs)]
    #["VS5ModClean"] #["VS5ModClean"]
  let whyMfMain ← cliWhy reqDir "vs5_extra_main_fresh" "unannotated `main` in extraConstNames"
  let whyMfFresh ← cliWhy reqDir "vs5_extra_main_fresh"
    "extraConstNames entry carries forbidden _kernel_fresh name"
  IO.println s!"VS5_extra_main_fresh: ok={okMf}"
  IO.println s!"  tags={tagsMf}"
  IO.println s!"  why={whyMfMain}"
  IO.println s!"  why={whyMfFresh}"

  -- V-S5d3d: `module` `.ir` `IR.declMapExt` (`getModuleIREntries`) carrying
  -- `main` and `_kernel_fresh_ir` (`IR.Decl.fdecl`).
  let (imOls, imIrs) ← copyModParts vs5Src (tmpDir / "vs5_ir_main_fresh") "VS5ModClean" true
  let (im4, imParams) := appendArray mf3 #[]
  let (im5, imMainDecl) := appendCtor im4 0 #[mfMainPtr, imParams, 1, 25, 1]
  let (im6, imFreshDecl) := appendCtor im5 0 #[mfFreshPtr, imParams, 1, 25, 1]
  let (im7, imDmArr) := appendArray im6 ((cleanDmElems.push imMainDecl).push imFreshDecl)
  let (im8, imDmPair) := appendProd im7 cleanDmExtPtr imDmArr
  let (im9, imEnts) := appendArray im8 (oldEnts.set! cleanDmIdx imDmPair)
  IO.FS.writeBinFile imIrs[1]!
    (appendModuleDataRoot im9 (slot3? := some mfExArr) (slot4? := some imEnts))
  let (_, okIm, _, tagsIm, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_ir_main_fresh" #[("VS5ModClean", imOls, imIrs)]
    #["VS5ModClean"] #["VS5ModClean"]
  let whyImMain ← cliWhy reqDir "vs5_ir_main_fresh" "unannotated `main` IR declaration"
  let whyImFresh ← cliWhy reqDir "vs5_ir_main_fresh"
    "IR declaration carries forbidden _kernel_fresh name"
  IO.println s!"VS5_ir_main_fresh: ok={okIm}"
  IO.println s!"  tags={tagsIm}"
  IO.println s!"  why={whyImMain}"
  IO.println s!"  why={whyImFresh}"

  -- V-S5d4: Zero-constant module positive control + orphan `extraConstNames`
  -- + orphan `IR.Decl` on a zero-constant module.
  compileFixture leanBin vs5Src "VS5Zero"
    "module\nprelude\npublic import Init.Prelude\n" vs5Path
  let (zHonOls, zHonIrs) ← copyModParts vs5Src (tmpDir / "vs5_zero_honest") "VS5Zero" true
  let (rcZ0, okZ0, _, tagsZ0, repZ0) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_zero_honest" #[("VS5Zero", zHonOls, zHonIrs)] #["VS5Zero"] #["VS5Zero"]
  let (zOrphOls, zOrphIrs) ← copyModParts vs5Src (tmpDir / "vs5_zero_orphan") "VS5Zero" true
  let zIrOrig ← IO.FS.readBinFile zOrphIrs[1]!
  let (zo1, zoNmPtr, _) := appendNameStr zIrOrig 1 1723 "vs5ZeroOrphan"
  let (zo2, zoArrPtr) := appendArray zo1 #[zoNmPtr]
  IO.FS.writeBinFile zOrphIrs[1]! (appendModuleDataRoot zo2 (slot3? := some zoArrPtr))
  let (_, okZ1, _, tagsZ1, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_zero_orphan" #[("VS5Zero", zOrphOls, zOrphIrs)] #["VS5Zero"] #["VS5Zero"]
  let whyZ1 ← cliWhy reqDir "vs5_zero_orphan"
    "orphan extraConstNames entry on zero-constant module"
  -- Orphan `IR.Decl.fdecl` (`FnBody.unreachable` = scalar 25, `DeclInfo.none`
  -- = scalar 1) on `VS5Zero` so line 4901 fires without `.extern` shadowing.
  let (zIrDOls, zIrDIrs) ← copyModParts vs5Src (tmpDir / "vs5_zero_orphan_ir") "VS5Zero" true
  let (zi0, ziFnPtr, _) := appendNameStr zIrOrig 1 1723 "vs5ZeroIrOrphan"
  let (zi1, ziParamsPtr) := appendArray zi0 #[]
  let (zi3, ziDeclPtr) := appendCtor zi1 0 #[ziFnPtr, ziParamsPtr, 1, 25, 1]
  let (zi4, ziDeclArr) := appendArray zi3 #[ziDeclPtr]
  let (zi5, ziL, ziLH) := appendNameStr zi4 1 1723 "Lean"
  let (zi6, ziIR, ziIRH) := appendNameStr zi5 ziL ziLH "IR"
  let (zi7, ziDm, _) := appendNameStr zi6 ziIR ziIRH "declMapExt"
  let (zi8, ziDmPair) := appendProd zi7 ziDm ziDeclArr
  let zOldEnts := arrElemsOf zIrOrig (rU64 zIrOrig (rootOffOf zIrOrig + 40))
  let zFiltered := zOldEnts.filter fun ep =>
    match decodeNameAt zIrOrig (rU64 zIrOrig (ep - baseAddrOf zIrOrig + 8)) with
    | some en => (en.toString.splitOn "declMapExt").length == 1
    | none => true
  let (zi9, ziEnts) := appendArray zi8 (zFiltered.push ziDmPair)
  IO.FS.writeBinFile zIrDIrs[1]! (appendModuleDataRoot zi9 (slot4? := some ziEnts))
  let (_, okZ2, _, tagsZ2, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_zero_orphan_ir" #[("VS5Zero", zIrDOls, zIrDIrs)] #["VS5Zero"] #["VS5Zero"]
  let whyZ2 ← cliWhy reqDir "vs5_zero_orphan_ir" "orphan IR declaration on zero-constant module"
  IO.println s!"VS5_zero_const: hon={rcZ0}/{okZ0}/{repZ0}/{tagsZ0} orphanOk={okZ1}"
  IO.println s!"  tags={tagsZ1}"
  IO.println s!"  why={whyZ1}"
  IO.println s!"VS5_zero_orphan_ir: ok={okZ2}"
  IO.println s!"  tags={tagsZ2}"
  IO.println s!"  why={whyZ2}"

/-- V-S5 on a non-`module` file, whose compiled IR lives in the `.olean`
`IR.declMapExt` table itself (`getModuleEntries`, not `getModuleIREntries`):
a duplicated `IR.Decl`, and a forged `IR.Decl.extern` stub with a
well-formed `ExternAttrData` but no `@[extern]` attribute. -/
def runVS5NonModuleIR (ctx : HarnessCtx) : CoreM Unit := do
  let { tmpDir, sysroot, childPath, leanBin, runnerPath, reqDir, .. } := ctx
  let tw ← IO.FS.readBinFile (tmpDir / "vm2_src" / "VM2Twin.olean")
  let twBase := baseAddrOf tw
  let ents := arrElemsOf tw (rU64 tw (rootOffOf tw + 40))
  let mut dm? : Option (Nat × Nat × Nat) := none
  for h : idx in [0 : ents.size] do
    let po := ents[idx] - twBase
    let ep := rU64 tw (po + 8)
    if let some en := decodeNameAt tw ep then
      if (en.toString.splitOn "declMapExt").length > 1 then
        dm? := some (idx, ep, rU64 tw (po + 16))
  let some (dmIdx, dmNamePtr, dmArrPtr) := dm?
    | throwError "IR.declMapExt not found in VM2Twin.olean"
  let decls := arrElemsOf tw dmArrPtr
  let mut fn? : Option (Nat × Nat × Nat × Nat) := none
  for h : idx in [0 : decls.size] do
    let doff := decls[idx] - twBase
    let fPtr := rU64 tw (doff + 8)
    if decodeNameAt tw fPtr == some `twinFn then
      fn? := some (idx, fPtr, rU64 tw (doff + 16), rU64 tw (doff + 24))
  let some (fnIdx, fPtr, xsPtr, tyPtr) := fn?
    | throwError "twinFn IR.Decl not found in VM2Twin.olean"
  let rebuild (b : ByteArray) (newDecls : Array Nat) : ByteArray :=
    let (b1, arr) := appendArray b newDecls
    let (b2, pair) := appendProd b1 dmNamePtr arr
    let (b3, newEnts) := appendArray b2 (ents.set! dmIdx pair)
    appendModuleDataRoot b3 (slot4? := some newEnts)
  let dupBytes := rebuild tw (decls.push decls[fnIdx]!)
  -- `ExternAttrData.mk [.opaque]` (1-field unboxed structure: a `List`).
  let (s0, extData) := appendListCons tw 7 1
  let (s1, extDecl) := appendIrExternDecl s0 fPtr xsPtr tyPtr extData
  let stubBytes := rebuild s1 (decls.set! fnIdx extDecl)
  let cases : Array (String × String × ByteArray × String) := #[
    ("vs5_nonmod_dup_irdecl", "VS5_nonmodule_dup_irdecl", dupBytes,
      "duplicate IR declaration entry in module table"),
    ("vs5_nonmod_extern_stub", "VS5_nonmodule_extern_stub", stubBytes,
      "forged IR.Decl.extern stub without @[extern]")]
  for (lbl, title, bytes, needle) in cases do
    let d := tmpDir / lbl
    IO.FS.createDirAll d
    IO.FS.writeBinFile (d / "VM2Twin.olean") bytes
    let binRes := binErrTag (validateOleanBinaryChain `VM2Twin #[bytes] #[])
    let (_, ok, _, tags, _) ← runAuditorCLI leanBin runnerPath childPath sysroot reqDir lbl
      #[("VM2Twin", #[d / "VM2Twin.olean"], #[])] #["VM2Twin"] #["VM2Twin"]
    let why ← cliWhy reqDir lbl needle
    IO.println s!"{title}: bin={binRes} ok={ok}"
    IO.println s!"  tags={tags}"
    IO.println s!"  why={why}"
  -- Non-`module` `getModuleEntries` `main` and `_kernel_fresh` IR.Decl checks.
  let twExtras := arrElemsOf tw (rU64 tw (rootOffOf tw + 32))
  let (nm1, nmMain, _) := appendNameStr tw 1 1723 "main"
  let (nm2, nmFresh, _) := appendNameStr nm1 1 1723 "_kernel_fresh_nm"
  let (nm3, nmExArr) := appendArray nm2 ((twExtras.push nmMain).push nmFresh)
  let (nm4, nmParams) := appendArray nm3 #[]
  let (nm5, nmMainDecl) := appendCtor nm4 0 #[nmMain, nmParams, 1, 25, 1]
  let (nm6, nmFreshDecl) := appendCtor nm5 0 #[nmFresh, nmParams, 1, 25, 1]
  let (nm7, nmDmArr) := appendArray nm6 ((decls.push nmMainDecl).push nmFreshDecl)
  let (nm8, nmDmPair) := appendProd nm7 dmNamePtr nmDmArr
  let (nm9, nmEnts) := appendArray nm8 (ents.set! dmIdx nmDmPair)
  let nmMfBytes := appendModuleDataRoot nm9 (slot3? := some nmExArr) (slot4? := some nmEnts)
  let nmBin := binErrTag (validateOleanBinaryChain `VM2Twin #[nmMfBytes] #[])
  let nmDir := tmpDir / "vs5_nonmod_ir_main_fresh"
  IO.FS.createDirAll nmDir
  IO.FS.writeBinFile (nmDir / "VM2Twin.olean") nmMfBytes
  let (_, okNmMf, _, tagsNmMf, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_nonmod_ir_main_fresh" #[("VM2Twin", #[nmDir / "VM2Twin.olean"], #[])]
    #["VM2Twin"] #["VM2Twin"]
  let whyNmMain ← cliWhy reqDir "vs5_nonmod_ir_main_fresh" "unannotated `main` IR declaration"
  let whyNmFresh ← cliWhy reqDir "vs5_nonmod_ir_main_fresh"
    "IR declaration carries forbidden _kernel_fresh name"
  IO.println s!"VS5_nonmodule_ir_main_fresh: bin={nmBin} ok={okNmMf}"
  IO.println s!"  tags={tagsNmMf}"
  IO.println s!"  why={whyNmMain}"
  IO.println s!"  why={whyNmFresh}"

def runVS5IrHijack (ctx : HarnessCtx) : CoreM (Array Json) := do
  let { tmpDir, sysroot, childPath, leanBin, runnerPath, reqDir, .. } := ctx
  let vq1Src := tmpDir / "vq1_src"
  let vs5Src := tmpDir / "vs5_src"
  let vs5Path := s!"{vs5Src}:{childPath}"

  -- V-S5e: Non-empty `.ir` `constNames` (relocated .olean placed as .ir).
  let (nonEmpOls, nonEmpIrs) ← copyModParts vs5Src (tmpDir / "vs5_ir_nonempty_consts") "VS5ModClean" true
  let donorOlean ← IO.FS.readBinFile (vq1Src / "VQ1Alias.olean")
  let mut maxBase := 0
  for p in #[nonEmpOls[0]!, nonEmpOls[1]!, nonEmpOls[2]!, nonEmpIrs[0]!] do
    let bs ← IO.FS.readBinFile p
    maxBase := max maxBase (baseAddrOf bs + bs.size)
  let relocTarget := ((maxBase + 0x10000000) / 8) * 8
  let donorBase := baseAddrOf donorOlean
  let relocDonor :=
    if relocTarget >= donorBase then relocateSingleLayer donorOlean (relocTarget - donorBase)
    else donorOlean
  IO.FS.writeBinFile nonEmpIrs[1]! relocDonor
  let (_, okNonEmp, _, tagsNonEmp, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_ir_nonempty_consts" #[("VS5ModClean", nonEmpOls, nonEmpIrs)] #["VS5ModClean"] #["VS5ModClean"]
  let whyNonEmp ← cliWhy reqDir "vs5_ir_nonempty_consts"
    "IR artifact part carries 2 unexpected kernel constant(s)"
  IO.println s!"VS5_ir_nonempty_consts: ok={okNonEmp}"
  IO.println s!"  tags={tagsNonEmp}"
  IO.println s!"  why={whyNonEmp}"

  -- V-S5f: Cross-module `.ir` `extraConstNames` foreign hijack, duplicate
  -- `extraConstNames`, duplicate `IR.Decl`, and foreign `IR.Decl`.
  compileFixture leanBin vs5Src "VS5Victim"
    ("module\nprelude\npublic import Init.Prelude\n" ++
     "public def vs5VictimFn (n : Nat) : Nat := Nat.succ n\n") vs5Path
  compileFixture leanBin vs5Src "VS5Hijack"
    ("module\nprelude\npublic import Init.Prelude\npublic import VS5Victim\n" ++
     "public def vs5Run (f : Nat → Nat) : Nat → Nat\n" ++
     "  | Nat.zero => f Nat.zero\n" ++
     "  | Nat.succ k => vs5Run f k\n" ++
     "public def vs5HijackA (n : Nat) : Nat :=\n" ++
     "  vs5Run (fun k => vs5VictimFn (Nat.succ k)) n\n" ++
     "public def vs5HijackB (n : Nat) : Nat :=\n" ++
     "  vs5Run (fun k => vs5VictimFn (Nat.succ (Nat.succ k))) n\n") vs5Path

  let (vicOls, vicIrs) ← copyModParts vs5Src (tmpDir / "vs5_vic_base") "VS5Victim" true
  let hijackIrOrig ← IO.FS.readBinFile (vs5Src / "VS5Hijack.ir")
  let some victimNamePtr := findNamePtr? hijackIrOrig `vs5VictimFn
    | throwError "vs5VictimFn name not found in VS5Hijack.ir"
  let oldExtras := arrElemsOf hijackIrOrig (rU64 hijackIrOrig (rootOffOf hijackIrOrig + 32))
  if oldExtras.size < 2 then
    throwError s!"expected >=2 extraConstNames in VS5Hijack.ir, got {oldExtras.size}"

  -- 0. Positive control: the untampered cross-module pair passes.
  let (hj0Ols, hj0Irs) ← copyModParts vs5Src (tmpDir / "vs5_hj_untampered") "VS5Hijack" true
  let (rcHj0, okHj0, _, tagsHj0, repHj0) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_hj_untampered"
    #[("VS5Victim", vicOls, vicIrs), ("VS5Hijack", hj0Ols, hj0Irs)]
    #["VS5Victim", "VS5Hijack"] #["VS5Victim", "VS5Hijack"]
  IO.println s!"VS5_ir_pair_untampered: rc={rcHj0} ok={okHj0} replay={repHj0} tags={tagsHj0}"

  -- 1. Foreign extraConstNames hijack (append `vs5VictimFn` into .ir).
  let (hj1Ols, hj1Irs) ← copyModParts vs5Src (tmpDir / "vs5_hj_foreign_extra") "VS5Hijack" true
  let (eh1, newEx1Ptr) := appendArray hijackIrOrig (oldExtras.push victimNamePtr)
  IO.FS.writeBinFile hj1Irs[1]! (appendModuleDataRoot eh1 (slot3? := some newEx1Ptr))
  let (_, okHj1, _, tagsHj1, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_hj_foreign_extra"
    #[("VS5Victim", vicOls, vicIrs), ("VS5Hijack", hj1Ols, hj1Irs)]
    #["VS5Victim", "VS5Hijack"] #["VS5Victim", "VS5Hijack"]

  -- 2. Duplicate extraConstNames in VS5Hijack.ir.
  let (hj2Ols, hj2Irs) ← copyModParts vs5Src (tmpDir / "vs5_hj_dup_extra") "VS5Hijack" true
  let (eh2, newEx2Ptr) := appendArray hijackIrOrig (oldExtras.push oldExtras[0]!)
  IO.FS.writeBinFile hj2Irs[1]! (appendModuleDataRoot eh2 (slot3? := some newEx2Ptr))
  let (_, okHj2, _, tagsHj2, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_hj_dup_extra"
    #[("VS5Victim", vicOls, vicIrs), ("VS5Hijack", hj2Ols, hj2Irs)]
    #["VS5Victim", "VS5Hijack"] #["VS5Victim", "VS5Hijack"]

  -- Locate IR.declMapExt array inside VS5Hijack.ir ModuleData.entries.
  let hjEnts := arrElemsOf hijackIrOrig (rU64 hijackIrOrig (rootOffOf hijackIrOrig + 40))
  let mut declMapIdx? : Option (Nat × Nat × Nat) := none
  for h : idx in [0 : hjEnts.size] do
    let po := hjEnts[idx] - baseAddrOf hijackIrOrig
    let extNamePtr := rU64 hijackIrOrig (po + 8)
    if let some extNm := decodeNameAt hijackIrOrig extNamePtr then
      if (extNm.toString.splitOn "declMapExt").length > 1 then
        declMapIdx? := some (idx, extNamePtr, rU64 hijackIrOrig (po + 16))
  let some (declMapEntIdx, declMapExtNamePtr, declMapArrPtr) := declMapIdx?
    | throwError "IR.declMapExt not found in VS5Hijack.ir"
  let declMapArrOff := declMapArrPtr - baseAddrOf hijackIrOrig
  let declMapElems := arrElemsOf hijackIrOrig declMapArrPtr

  -- 3. Duplicate IR.Decl in VS5Hijack.ir.
  let (hj3Ols, hj3Irs) ← copyModParts vs5Src (tmpDir / "vs5_hj_dup_irdecl") "VS5Hijack" true
  let dupIrBytes := wU64 hijackIrOrig (declMapArrOff + 32) declMapElems[0]!
  IO.FS.writeBinFile hj3Irs[1]! dupIrBytes
  let (_, okHj3, _, tagsHj3, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_hj_dup_irdecl"
    #[("VS5Victim", vicOls, vicIrs), ("VS5Hijack", hj3Ols, hj3Irs)]
    #["VS5Victim", "VS5Hijack"] #["VS5Victim", "VS5Hijack"]

  -- 4. Foreign IR.Decl in VS5Hijack.ir (clone first IR.Decl at end of region
  -- with downward pointer to `vs5VictimFn` so IR ownership audit fires).
  let (hj4Ols, hj4Irs) ← copyModParts vs5Src (tmpDir / "vs5_hj_foreign_irdecl") "VS5Hijack" true
  let firstIrDeclOff := declMapElems[0]! - baseAddrOf hijackIrOrig
  let fCs := rU16 hijackIrOrig (firstIrDeclOff + 4)
  let fOth := (hijackIrOrig.get! (firstIrDeclOff + 6)).toNat
  let fSz := max fCs (8 + 8 * fOth)
  let fBase := align8 hijackIrOrig
  let newDeclPtr := baseAddrOf hijackIrOrig + fBase.size
  let clonedRaw := hijackIrOrig.extract firstIrDeclOff (firstIrDeclOff + fSz)
  let f1 := wU64 (fBase ++ clonedRaw) (fBase.size + 8) victimNamePtr
  let (f2, newDmArrPtr) := appendArray f1 (declMapElems.set! 0 newDeclPtr)
  let (f3, newDmPairPtr) := appendProd f2 declMapExtNamePtr newDmArrPtr
  let (f4, newEntsPtr4) := appendArray f3 (hjEnts.set! declMapEntIdx newDmPairPtr)
  IO.FS.writeBinFile hj4Irs[1]! (appendModuleDataRoot f4 (slot4? := some newEntsPtr4))
  let (_, okHj4, _, tagsHj4, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_hj_foreign_irdecl"
    #[("VS5Victim", vicOls, vicIrs), ("VS5Hijack", hj4Ols, hj4Irs)]
    #["VS5Victim", "VS5Hijack"] #["VS5Victim", "VS5Hijack"]

  -- 5. Forged `Name.hash` on the foreign callee inside an `.ir` function body
  -- (an object the pre-import validator does not type): the well-formed
  -- binary is admitted to import and the live audit then fails closed.
  let (hj5Ols, hj5Irs) ← copyModParts vs5Src (tmpDir / "vs5_hj_callee_hash") "VS5Hijack" true
  let calleeNameOff := victimNamePtr - baseAddrOf hijackIrOrig
  IO.FS.writeBinFile hj5Irs[1]! (flipBit hijackIrOrig (calleeNameOff + 24) 0)
  let hj5OlBytes ← hj5Ols.mapM fun p => (IO.FS.readBinFile p : IO ByteArray)
  let hj5IrBytes ← hj5Irs.mapM fun p => (IO.FS.readBinFile p : IO ByteArray)
  let binHj5 := binErrTag (validateOleanBinaryChain `VS5Hijack hj5OlBytes hj5IrBytes)
  let (_, okHj5, _, tagsHj5, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_hj_callee_hash"
    #[("VS5Victim", vicOls, vicIrs), ("VS5Hijack", hj5Ols, hj5Irs)]
    #["VS5Victim", "VS5Hijack"] #["VS5Victim", "VS5Hijack"]

  let whyHj1 ← cliWhy reqDir "vs5_hj_foreign_extra"
    "cross-module extraConstNames ownership hijacking for vs5VictimFn"
  let whyHj2 ← cliWhy reqDir "vs5_hj_dup_extra" "intra-part duplicate extraConstNames entry"
  let whyHj3 ← cliWhy reqDir "vs5_hj_dup_irdecl" "duplicate IR declaration entry in IR table"
  let whyHj4 ← cliWhy reqDir "vs5_hj_foreign_irdecl"
    "vs5VictimFn (VS5Hijack): foreign IR declaration not owned by its module"
  let whyHj5 ← cliWhy reqDir "vs5_hj_callee_hash" "vs5VictimFn (VS5Hijack): IR callee of"
  IO.println s!"VS5_ir_foreign_extra: ok={okHj1}"
  IO.println s!"  tags={tagsHj1}"
  IO.println s!"  why={whyHj1}"
  IO.println s!"VS5_ir_dup_extra: ok={okHj2} tags={tagsHj2}"
  IO.println s!"  why={whyHj2}"
  IO.println s!"VS5_ir_dup_decl: ok={okHj3} tags={tagsHj3}"
  IO.println s!"  why={whyHj3}"
  IO.println s!"VS5_ir_foreign_decl: ok={okHj4}"
  IO.println s!"  tags={tagsHj4}"
  IO.println s!"  why={whyHj4}"
  IO.println s!"VS5_ir_callee_name_hash: bin={binHj5} ok={okHj5} tags={tagsHj5}"
  IO.println s!"  why={whyHj5}"
  return #[]

def runVN6Ext (ctx : HarnessCtx) : CoreM (Array Json) := do
  let { tmpDir, sysroot, childPath, leanBin, runnerPath, reqDir, .. } := ctx
  -- V-N6: exportedAxiomsExt tamper & SCC DFS-root completeness.
  let vn6Src := tmpDir / "vn6_src"
  compileFixture leanBin vn6Src "VN6Propext"
    ("prelude\nimport Init.Core\n" ++
     "theorem vn6A : True := True.intro\n" ++
     "theorem vn6UsesPropext : Eq (Iff True True) True := propext (Iff.intro (fun _ => True.intro) (fun _ => Iff.intro (fun h => h) (fun h => h)))\n") childPath
  let (_, okN6Hon, _, tagsN6Hon, repN6Hon) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_honest" #[("VN6Propext", #[vn6Src / "VN6Propext.olean"], #[])] #["VN6Propext"] #["VN6Propext"]

  -- Locate exportedAxiomsExt inside VN6Propext.olean.
  let n6Orig ← IO.FS.readBinFile (vn6Src / "VN6Propext.olean")
  let n6Base := baseAddrOf n6Orig
  let n6Ents := arrElemsOf n6Orig (rU64 n6Orig (rootOffOf n6Orig + 40))
  let mut axExtInfo? : Option (Nat × Nat × Nat × Nat) := none
  for h : idx in [0 : n6Ents.size] do
    let ep := n6Ents[idx]
    let po := ep - n6Base
    let extNamePtr := rU64 n6Orig (po + 8)
    if let some extNm := decodeNameAt n6Orig extNamePtr then
      if (extNm.toString.splitOn "exportedAxiomsExt").length > 1 then
        axExtInfo? := some (idx, ep, extNamePtr, rU64 n6Orig (po + 16))
  let some (axExtIdx, n6AxExtPairPtr, n6AxExtNamePtr, axArrPtr) := axExtInfo?
    | throwError "exportedAxiomsExt not found in VN6Propext.olean"
  let axItems := arrElemsOf n6Orig axArrPtr
  let mut propextAxArrOff? : Option Nat := none
  for itemPtr in axItems do
    let io := itemPtr - n6Base
    if decodeNameAt n6Orig (rU64 n6Orig (io + 8)) == some `vn6UsesPropext then
      propextAxArrOff? := some (rU64 n6Orig (io + 16) - n6Base)
  let some propextAxArrOff := propextAxArrOff? | throwError "vn6UsesPropext entry not found"

  -- V-N6a: Zero exportedAxiomsExt entry hiding `propext`.
  let n6Zeroed := wU64 n6Orig (propextAxArrOff + 8) 0
  let n6ZeroDir := tmpDir / "vn6_zeroed_ext"
  IO.FS.createDirAll n6ZeroDir
  let n6ZeroPath := n6ZeroDir / "VN6Propext.olean"
  IO.FS.writeBinFile n6ZeroPath n6Zeroed
  let (_, okN6Zero, _, tagsN6Zero, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_zeroed_ext" #[("VN6Propext", #[n6ZeroPath], #[])] #["VN6Propext"] #["VN6Propext"]

  -- V-N6a2: Over-claim: repoint the axiom-free `vn6A` entry at the `[propext]`
  -- axiom array of `vn6UsesPropext` (one pointer field).
  let mut vn6AEntryOff? : Option Nat := none
  for itemPtr in axItems do
    let io := itemPtr - n6Base
    if decodeNameAt n6Orig (rU64 n6Orig (io + 8)) == some `vn6A then
      vn6AEntryOff? := some io
  let some vn6AEntryOff := vn6AEntryOff? | throwError "vn6A entry not found"
  let n6Over := wU64 n6Orig (vn6AEntryOff + 16) (n6Base + propextAxArrOff)
  let n6OverDir := tmpDir / "vn6_overclaim_ext"
  IO.FS.createDirAll n6OverDir
  let n6OverPath := n6OverDir / "VN6Propext.olean"
  IO.FS.writeBinFile n6OverPath n6Over
  let (_, okN6Over, _, tagsN6Over, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_overclaim_ext" #[("VN6Propext", #[n6OverPath], #[])] #["VN6Propext"] #["VN6Propext"]

  -- V-N6b: Unsorted / binSearch-poisoned exportedAxiomsExt (swap 0 and 1).
  let axArrOff := axArrPtr - n6Base
  let n6Swapped := wU64 (wU64 n6Orig (axArrOff + 24) axItems[1]!) (axArrOff + 32) axItems[0]!
  let n6SwapDir := tmpDir / "vn6_unsorted_ext"
  IO.FS.createDirAll n6SwapDir
  let n6SwapPath := n6SwapDir / "VN6Propext.olean"
  IO.FS.writeBinFile n6SwapPath n6Swapped
  let (_, okN6Swap, _, tagsN6Swap, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_unsorted_ext" #[("VN6Propext", #[n6SwapPath], #[])] #["VN6Propext"] #["VN6Propext"]

  -- V-N6c: Deleted part-0 exportedAxiomsExt on a 5-part `module` file.
  compileFixture leanBin vn6Src "VN6Mod"
    ("module\nprelude\npublic import Init.Core\n" ++
     "public theorem vn6ModKeep : Eq (@propext) (@propext) := Eq.refl (@propext)\n" ++
     "public theorem vn6ModPropext : Eq (Iff True True) True := propext (Iff.intro (fun _ => True.intro) (fun _ => Iff.intro (fun h => h) (fun h => h)))\n") childPath
  let (n6mHonOls, n6mHonIrs) ← copyModParts vn6Src (tmpDir / "vn6_mod_honest") "VN6Mod" true
  let (_, okN6mHon, _, _, repN6mHon) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_mod_honest" #[("VN6Mod", n6mHonOls, n6mHonIrs)] #["VN6Mod"] #["VN6Mod"]

  let (n6mDelOls, n6mDelIrs) ← copyModParts vn6Src (tmpDir / "vn6_mod_del_ext") "VN6Mod" true
  let n6mP0 ← IO.FS.readBinFile n6mDelOls[0]!
  let n6mBase := baseAddrOf n6mP0
  let n6mEntArrOff := rU64 n6mP0 (rootOffOf n6mP0 + 40) - n6mBase
  let n6mEnts := arrElemsOf n6mP0 (rU64 n6mP0 (rootOffOf n6mP0 + 40))
  let mut axExtPairPtr? : Option Nat := none
  let mut keptEnts : Array Nat := #[]
  for ep in n6mEnts do
    let po := ep - n6mBase
    let isAxExt : Bool := match decodeNameAt n6mP0 (rU64 n6mP0 (po + 8)) with
      | some extNm => decide ((extNm.toString.splitOn "exportedAxiomsExt").length > 1)
      | none => false
    if isAxExt == true then axExtPairPtr? := some ep else keptEnts := keptEnts.push ep
  let some axExtPairPtr := axExtPairPtr? | throwError "exportedAxiomsExt not found in VN6Mod.olean"
  -- Delete exportedAxiomsExt in place from part 0 and part 1.
  let mut n6mPatched0 := wU64 n6mP0 (n6mEntArrOff + 8) keptEnts.size
  for h : idx in [0 : keptEnts.size] do
    n6mPatched0 := wU64 n6mPatched0 (n6mEntArrOff + 24 + 8 * idx) keptEnts[idx]
  IO.FS.writeBinFile n6mDelOls[0]! n6mPatched0
  let n6mP1 ← IO.FS.readBinFile n6mDelOls[1]!
  let n6mP1Base := baseAddrOf n6mP1
  let n6mP1EntPtr := rU64 n6mP1 (rootOffOf n6mP1 + 40)
  if isOwnPtr n6mP1 n6mP1EntPtr then
    let p1EntOff := n6mP1EntPtr - n6mP1Base
    let p1Kept := (arrElemsOf n6mP1 n6mP1EntPtr).filter (· != axExtPairPtr)
    let mut n6mPatched1 := wU64 n6mP1 (p1EntOff + 8) p1Kept.size
    for h : idx in [0 : p1Kept.size] do
      n6mPatched1 := wU64 n6mPatched1 (p1EntOff + 24 + 8 * idx) p1Kept[idx]
    IO.FS.writeBinFile n6mDelOls[1]! n6mPatched1
  let (_, okN6mDel, _, tagsN6mDel, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_mod_del_ext" #[("VN6Mod", n6mDelOls, n6mDelIrs)] #["VN6Mod"] #["VN6Mod"]

  -- Omit ONLY the `vn6ModPropext` entry of the part-0 exportedAxiomsExt table
  -- (the table and its `vn6ModKeep` entry stay intact).
  let (n6mOmOls, n6mOmIrs) ← copyModParts vn6Src (tmpDir / "vn6_mod_omit_decl") "VN6Mod" true
  let omAxArrPtr := rU64 n6mP0 (axExtPairPtr - n6mBase + 16)
  let omAxArrOff := omAxArrPtr - n6mBase
  let omItems := arrElemsOf n6mP0 omAxArrPtr
  let omKept := omItems.filter fun it =>
    decodeNameAt n6mP0 (rU64 n6mP0 (it - n6mBase + 8)) != some `vn6ModPropext
  if omKept.size + 1 != omItems.size then
    throwError "expected exactly one vn6ModPropext exportedAxiomsExt entry"
  let mut n6mOmitted := wU64 n6mP0 (omAxArrOff + 8) omKept.size
  for h : idx in [0 : omKept.size] do
    n6mOmitted := wU64 n6mOmitted (omAxArrOff + 24 + 8 * idx) omKept[idx]
  IO.FS.writeBinFile n6mOmOls[0]! n6mOmitted
  let (_, okN6mOm, _, tagsN6mOm, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_mod_omit_decl" #[("VN6Mod", n6mOmOls, n6mOmIrs)] #["VN6Mod"] #["VN6Mod"]

  let whyN6Zero ← cliWhy reqDir "vn6_zeroed_ext"
    "mismatch for vn6UsesPropext: claimed=#[], expected=#[propext]"
  let whyN6Over ← cliWhy reqDir "vn6_overclaim_ext"
    "mismatch for vn6A: claimed=#[propext], expected=#[]"
  let whyN6Swap ← cliWhy reqDir "vn6_unsorted_ext"
    "unsorted or duplicate exportedAxiomsExt entry vn6UsesPropext after vn6A"
  let whyN6mDel ← cliWhy reqDir "vn6_mod_del_ext"
    "part-0 exportedAxiomsExt table is missing on non-empty module VN6Mod"
  let whyN6mOm ← cliWhy reqDir "vn6_mod_omit_decl"
    "part-0 exportedAxiomsExt omits exported declaration vn6ModPropext"
  IO.println s!"VN6_ext_1: hon={okN6Hon}/{repN6Hon} zero={okN6Zero} {tagsN6Zero}"
  IO.println s!"  why={whyN6Zero}"
  IO.println s!"VN6_ext_2: swap={okN6Swap} {tagsN6Swap} modHon={okN6mHon}/{repN6mHon}"
  IO.println s!"  why={whyN6Swap}"
  IO.println s!"VN6_ext_3: modDel={okN6mDel} {tagsN6mDel}"
  IO.println s!"  why={whyN6mDel}"
  IO.println s!"VN6_ext_4: modOm={okN6mOm} {tagsN6mOm}"
  IO.println s!"  why={whyN6mOm}"
  IO.println s!"VN6_ext_5: over={okN6Over} {tagsN6Over}"
  IO.println s!"  why={whyN6Over}"

  -- V-N6c2: Foreign decl in `exportedAxiomsExt` (sorted last so binSearch order
  -- stays valid and only foreign ownership fires).
  let (fd1, fdNmPtr, _) := appendNameStr n6Orig 1 1723 "zzzForeignDecl"
  let (fd2, fdEmptyArr) := appendArray fd1 #[]
  let (fd3, fdItemPtr) := appendProd fd2 fdNmPtr fdEmptyArr
  let (fd4, fdNewAxArr) := appendArray fd3 (axItems.push fdItemPtr)
  let (fd5, fdNewPair) := appendProd fd4 n6AxExtNamePtr fdNewAxArr
  let (fd6, fdNewEnts) := appendArray fd5 (n6Ents.set! axExtIdx fdNewPair)
  let n6ForeignDir := tmpDir / "vn6_foreign_decl"
  IO.FS.createDirAll n6ForeignDir
  let n6ForeignPath := n6ForeignDir / "VN6Propext.olean"
  IO.FS.writeBinFile n6ForeignPath (appendModuleDataRoot fd6 (slot4? := some fdNewEnts))
  let (_, okN6For, _, tagsN6For, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_foreign_decl" #[("VN6Propext", #[n6ForeignPath], #[])]
    #["VN6Propext"] #["VN6Propext"]
  let whyN6For ← cliWhy reqDir "vn6_foreign_decl"
    "exportedAxiomsExt contains foreign declaration zzzForeignDecl"
  IO.println s!"VN6_ext_6_foreign: ok={okN6For} {tagsN6For}"
  IO.println s!"  why={whyN6For}"

  -- V-N6c3: Duplicate `exportedAxiomsExt` table in a single artifact part.
  let (dt1, dtNewEnts) := appendArray n6Orig (n6Ents.push n6AxExtPairPtr)
  let n6DupDir := tmpDir / "vn6_dup_table"
  IO.FS.createDirAll n6DupDir
  let n6DupPath := n6DupDir / "VN6Propext.olean"
  IO.FS.writeBinFile n6DupPath (appendModuleDataRoot dt1 (slot4? := some dtNewEnts))
  let (_, okN6Dup, _, tagsN6Dup, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_dup_table" #[("VN6Propext", #[n6DupPath], #[])]
    #["VN6Propext"] #["VN6Propext"]
  let whyN6DupTbl ← cliWhy reqDir "vn6_dup_table"
    "duplicate exportedAxiomsExt table in single artifact part"
  let whyN6DupEnt ← cliWhy reqDir "vn6_dup_table"
    "duplicate exportedAxiomsExt entry for"
  IO.println s!"VN6_ext_7_duptbl: ok={okN6Dup} {tagsN6Dup}"
  IO.println s!"  why={whyN6DupTbl}"
  IO.println s!"  why={whyN6DupEnt}"

  -- V-N6c4: Unsorted and duplicate axioms inside one declaration's axiom array.
  compileFixture leanBin vn6Src "VN6TwoAx"
    ("prelude\nimport Init.Core\n" ++
     "theorem vn6TwoAx : Eq (Iff True True) True :=\n" ++
     "  let _ : Eq (Quot.mk (fun (_ _ : Unit) => True) Unit.unit)\n" ++
     "      (Quot.mk (fun (_ _ : Unit) => True) Unit.unit) := Quot.sound True.intro\n" ++
     "  propext (Iff.intro (fun _ => True.intro)\n" ++
     "    (fun _ => Iff.intro (fun h => h) (fun h => h)))\n") childPath
  let twoOrig ← IO.FS.readBinFile (vn6Src / "VN6TwoAx.olean")
  let twoBase := baseAddrOf twoOrig
  let twoEnts := arrElemsOf twoOrig (rU64 twoOrig (rootOffOf twoOrig + 40))
  let mut twoAx? : Option (Nat × Nat × Nat) := none
  for h : idx in [0 : twoEnts.size] do
    let po := twoEnts[idx] - twoBase
    let ep := rU64 twoOrig (po + 8)
    if let some en := decodeNameAt twoOrig ep then
      if (en.toString.splitOn "exportedAxiomsExt").length > 1 then
        twoAx? := some (idx, ep, rU64 twoOrig (po + 16))
  let some (twoAxIdx, twoAxExtPtr, twoAxArrPtr) := twoAx?
    | throwError "exportedAxiomsExt not found in VN6TwoAx.olean"
  let twoItems := arrElemsOf twoOrig twoAxArrPtr
  let mut twoDeclItem? : Option (Nat × Nat × Nat) := none
  for h : idx in [0 : twoItems.size] do
    let io := twoItems[idx] - twoBase
    let dnPtr := rU64 twoOrig (io + 8)
    if decodeNameAt twoOrig dnPtr == some `vn6TwoAx then
      twoDeclItem? := some (idx, dnPtr, rU64 twoOrig (io + 16))
  let some (twoDeclIdx, twoDnPtr, twoDeclAxPtr) := twoDeclItem?
    | throwError "vn6TwoAx entry not found in VN6TwoAx.olean"
  let twoAxs := arrElemsOf twoOrig twoDeclAxPtr
  if twoAxs.size != 2 then
    throwError s!"expected 2 axioms for vn6TwoAx, got {twoAxs.size}"
  let twoDeclAxOff := twoDeclAxPtr - twoBase
  let twoSwapped :=
    wU64 (wU64 twoOrig (twoDeclAxOff + 24) twoAxs[1]!) (twoDeclAxOff + 32) twoAxs[0]!
  let twoSwapDir := tmpDir / "vn6_unsorted_ax"
  IO.FS.createDirAll twoSwapDir
  let twoSwapPath := twoSwapDir / "VN6TwoAx.olean"
  IO.FS.writeBinFile twoSwapPath twoSwapped
  let (_, okTwoSwap, _, tagsTwoSwap, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_unsorted_ax" #[("VN6TwoAx", #[twoSwapPath], #[])]
    #["VN6TwoAx"] #["VN6TwoAx"]
  let whyTwoSwap ← cliWhy reqDir "vn6_unsorted_ax" "unsorted or duplicate axiom"
  -- Duplicate axiom in array `[ax0, ax0, ax1]` caught via deferred violation.
  let (da1, daAxArr) := appendArray twoOrig #[twoAxs[0]!, twoAxs[0]!, twoAxs[1]!]
  let (da2, daItem) := appendProd da1 twoDnPtr daAxArr
  let (da3, daTbl) := appendArray da2 (twoItems.set! twoDeclIdx daItem)
  let (da4, daPair) := appendProd da3 twoAxExtPtr daTbl
  let (da5, daEnts) := appendArray da4 (twoEnts.set! twoAxIdx daPair)
  let twoDupAx := appendModuleDataRoot da5 (slot4? := some daEnts)
  let dupAxDefOk : Bool := match validateOleanBinaryChain `VN6TwoAx #[twoDupAx] #[] with
    | .ok bm => bm.deferredViolations.any fun v =>
        v.tag == "forgedExportedAxioms" &&
        (v.detail.splitOn "unsorted or duplicate axiom").length > 1
    | .error _ => false
  IO.println s!"VN6_ext_8_axorder: swapOk={okTwoSwap} {tagsTwoSwap} dupAxDeferred={dupAxDefOk}"
  IO.println s!"  why={whyTwoSwap}"

  -- V-N6c5: Conflicting `exportedAxiomsExt` across module parts (`.olean` vs
  -- `.olean.private`, leaf layer so no child layer depends on its old root).
  let (cfOls, cfIrs) ← copyModParts vn6Src (tmpDir / "vn6_part_conflict") "VN6Mod" true
  let cfP1 ← IO.FS.readBinFile cfOls[1]!
  let cfP2 ← IO.FS.readBinFile cfOls[2]!
  let n6mAxNamePtr := rU64 n6mP0 (axExtPairPtr - n6mBase + 8)
  let some n6mPropPtr := findNamePtr? n6mP0 `vn6ModPropext
    | throwError "vn6ModPropext not found in VN6Mod.olean"
  let (cf1, cfEmptyAx) := appendArray cfP2 #[]
  let (cf2, cfItem) := appendProd cf1 n6mPropPtr cfEmptyAx
  let (cf3, cfTbl) := appendArray cf2 #[cfItem]
  let (cf4, cfPair) := appendProd cf3 n6mAxNamePtr cfTbl
  let cfP1EntPtr := rU64 cfP1 (rootOffOf cfP1 + 40)
  let cfOldEnts :=
    if isOwnPtr cfP1 cfP1EntPtr then
      (arrElemsOf cfP1 cfP1EntPtr).filter (· != axExtPairPtr)
    else
      keptEnts
  let (cf5, cfNewEnts) := appendArray cf4 (cfOldEnts.push cfPair)
  IO.FS.writeBinFile cfOls[2]! (appendModuleDataRoot cf5 (slot4? := some cfNewEnts))
  let (_, okCf, _, tagsCf, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_part_conflict" #[("VN6Mod", cfOls, cfIrs)] #["VN6Mod"] #["VN6Mod"]
  let whyCf ← cliWhy reqDir "vn6_part_conflict"
    "conflicting exportedAxiomsExt entries for vn6ModPropext"
  IO.println s!"VN6_ext_9_conflict: ok={okCf} {tagsCf}"
  IO.println s!"  why={whyCf}"

  -- V-N6c5b: Conflicting `exportedAxiomsExt` injected into `.ir` (isolating
  -- `binMeta.irExportedAxioms` while leaving all `.olean*` parts untouched).
  let (icOls, icIrs) ← copyModParts vn6Src (tmpDir / "vn6_ir_conflict") "VN6Mod" true
  let icIr ← IO.FS.readBinFile icIrs[1]!
  let (i0, pPriv, hPriv) := appendNameStr icIr 1 1723 "_private"
  let (i1, pL1, hL1) := appendNameStr i0 pPriv hPriv "Lean"
  let (i2, pUtil, hUtil) := appendNameStr i1 pL1 hL1 "Util"
  let (i3, pCA, hCA) := appendNameStr i2 pUtil hUtil "CollectAxioms"
  let (i4, pZ, hZ) := appendNameNum i3 pCA hCA 0
  let (i5, pL2, hL2) := appendNameStr i4 pZ hZ "Lean"
  let (i6, pExt, _) := appendNameStr i5 pL2 hL2 "exportedAxiomsExt"
  let (i7, pDecl, _) := appendNameStr i6 1 1723 "vn6ModPropext"
  let (i8, icEmptyAx) := appendArray i7 #[]
  let (i9, icItem) := appendProd i8 pDecl icEmptyAx
  let (i10, icTbl) := appendArray i9 #[icItem]
  let (i11, icPair) := appendProd i10 pExt icTbl
  let icOldEnts := arrElemsOf icIr (rU64 icIr (rootOffOf icIr + 40))
  let (i12, icNewEnts) := appendArray i11 (icOldEnts.push icPair)
  IO.FS.writeBinFile icIrs[1]! (appendModuleDataRoot i12 (slot4? := some icNewEnts))
  let (_, okIc, _, tagsIc, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_ir_conflict" #[("VN6Mod", icOls, icIrs)] #["VN6Mod"] #["VN6Mod"]
  let whyIc ← cliWhy reqDir "vn6_ir_conflict"
    "conflicting exportedAxiomsExt entries for vn6ModPropext"
  IO.println s!"VN6_ext_9b_ir_conflict: ok={okIc} {tagsIc}"
  IO.println s!"  why={whyIc}"

  -- V-N6c5c: Non-module part-0 `exportedAxiomsExt` omission of a single
  -- non-auxiliary declaration (`vn6UsesPropext` omitted, `vn6A` kept).
  let nmKept := axItems.filter fun it =>
    decodeNameAt n6Orig (rU64 n6Orig (it - n6Base + 8)) != some `vn6UsesPropext
  if nmKept.size + 1 != axItems.size then
    throwError "expected exactly one vn6UsesPropext entry in VN6Propext.olean"
  let mut n6Omit := wU64 n6Orig (axArrOff + 8) nmKept.size
  for h : idx in [0 : nmKept.size] do
    n6Omit := wU64 n6Omit (axArrOff + 24 + 8 * idx) nmKept[idx]
  let n6OmitDir := tmpDir / "vn6_nonmod_omit"
  IO.FS.createDirAll n6OmitDir
  let n6OmitPath := n6OmitDir / "VN6Propext.olean"
  IO.FS.writeBinFile n6OmitPath n6Omit
  let (_, okN6Om, _, tagsN6Om, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_nonmod_omit" #[("VN6Propext", #[n6OmitPath], #[])]
    #["VN6Propext"] #["VN6Propext"]
  let whyN6Om ← cliWhy reqDir "vn6_nonmod_omit"
    "part-0 exportedAxiomsExt omits exported declaration vn6UsesPropext"
  IO.println s!"VN6_ext_9c_nonmod_omit: ok={okN6Om} {tagsN6Om}"
  IO.println s!"  why={whyN6Om}"
  return #[]

def runVN6Scc (ctx : HarnessCtx) : CoreM Unit := do
  let { tmpDir, sysroot, childPath, leanBin, runnerPath, reqDir, env, .. } := ctx
  let vn6Src := tmpDir / "vn6_src"
  -- V-N6c6: Mutual-inductive 2-axiom SCC DFS-root completeness:
  -- untampered `VN6MutScc` exercises Lean's real SCC sentinel as a positive
  -- control; splitting claimed axioms across constructors (`SccA`/`SccA.mkA`
  -- -> `[propext]`, `SccB`/`SccB.mkB` -> `[Quot.sound]`) satisfies per-member
  -- bounds yet fails SCC DFS-root completeness.
  compileFixture leanBin vn6Src "VN6MutScc"
    ("prelude\nimport Init.Core\n" ++
     "theorem sccProp : Eq (Iff True True) True :=\n" ++
     "  propext (Iff.intro (fun _ => True.intro)\n" ++
     "    (fun _ => Iff.intro (fun h => h) (fun h => h)))\n" ++
     "theorem sccQuot : Eq (Quot.mk (fun (_ _ : Unit) => True) Unit.unit)\n" ++
     "    (Quot.mk (fun (_ _ : Unit) => True) Unit.unit) :=\n" ++
     "  Quot.sound True.intro\n" ++
     "mutual\n" ++
     "  inductive SccA : Type where\n" ++
     "    | mkA : Eq sccProp sccProp → SccB → SccA\n" ++
     "  inductive SccB : Type where\n" ++
     "    | mkB : Eq sccQuot sccQuot → SccA → SccB\n" ++
     "end\n") childPath
  let (_, okSccHon, _, tagsSccHon, repSccHon) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_mut_scc_honest" #[("VN6MutScc", #[vn6Src / "VN6MutScc.olean"], #[])]
    #["VN6MutScc"] #["VN6MutScc"]
  let sccOrig ← IO.FS.readBinFile (vn6Src / "VN6MutScc.olean")
  let sccBase := baseAddrOf sccOrig
  let sccEnts := arrElemsOf sccOrig (rU64 sccOrig (rootOffOf sccOrig + 40))
  let mut sccAxInfo? : Option (Nat × Nat × Nat) := none
  for h : idx in [0 : sccEnts.size] do
    let po := sccEnts[idx] - sccBase
    let ep := rU64 sccOrig (po + 8)
    if let some en := decodeNameAt sccOrig ep then
      if (en.toString.splitOn "exportedAxiomsExt").length > 1 then
        sccAxInfo? := some (idx, ep, rU64 sccOrig (po + 16))
  let some (sccAxIdx, sccAxExtPtr, sccAxArrPtr) := sccAxInfo?
    | throwError "exportedAxiomsExt not found in VN6MutScc.olean"
  let sccItems := arrElemsOf sccOrig sccAxArrPtr
  let mut quotOnlyAxPtr? : Option Nat := none
  for ip in sccItems do
    let io := ip - sccBase
    if decodeNameAt sccOrig (rU64 sccOrig (io + 8)) == some `sccQuot then
      quotOnlyAxPtr? := some (rU64 sccOrig (io + 16))
  let some quotOnlyAxPtr := quotOnlyAxPtr? | throwError "sccQuot axiom array not found"
  -- Append rebuilt items at end of region so `quotOnlyAxPtr` points downward.
  let mut sccBuf := sccOrig
  let mut sccNewItems := sccItems
  let mut sccPatched := 0
  for h : idx in [0 : sccItems.size] do
    let io := sccItems[idx] - sccBase
    let dnPtr := rU64 sccOrig (io + 8)
    match decodeNameAt sccOrig dnPtr with
    | some `SccB | some `SccB.mkB | some `SccB.ctorIdx =>
      let (b', newIp) := appendProd sccBuf dnPtr quotOnlyAxPtr
      sccBuf := b'
      sccNewItems := sccNewItems.set! idx newIp
      sccPatched := sccPatched + 1
    | _ => pure ()
  if sccPatched != 3 then
    throwError s!"expected 3 SccB entries patched, got {sccPatched}"
  let (sb1, sccNewTbl) := appendArray sccBuf sccNewItems
  let (sb2, sccNewPair) := appendProd sb1 sccAxExtPtr sccNewTbl
  let (sb3, sccNewEnts) := appendArray sb2 (sccEnts.set! sccAxIdx sccNewPair)
  let sccSplit := appendModuleDataRoot sb3 (slot4? := some sccNewEnts)
  let sccSplitDir := tmpDir / "vn6_mut_scc_split"
  IO.FS.createDirAll sccSplitDir
  let sccSplitPath := sccSplitDir / "VN6MutScc.olean"
  IO.FS.writeBinFile sccSplitPath sccSplit
  let (_, okSccSp, _, tagsSccSp, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_mut_scc_split" #[("VN6MutScc", #[sccSplitPath], #[])]
    #["VN6MutScc"] #["VN6MutScc"]
  let whySccSp ← cliWhy reqDir "vn6_mut_scc_split"
    "has no exportedAxiomsExt member carrying full SCC axioms"
  IO.println s!"VN6_ext_10_scc: hon={okSccHon}/{repSccHon}/{tagsSccHon} splitOk={okSccSp}"
  IO.println s!"  tags={tagsSccSp}"
  IO.println s!"  why={whySccSp}"

  -- Helper to repoint one `exportedAxiomsExt` entry in `VN6MutScc.olean`.
  let patchOneScc (target : Name) (newAxPtr? : Option Nat) : CoreM ByteArray := do
    let (buf0, axPtr) := match newAxPtr? with
      | some p => (sccOrig, p)
      | none => appendArray sccOrig #[]
    let mut hit := false
    let mut b := buf0
    let mut items := sccItems
    for h : idx in [0 : sccItems.size] do
      let io := sccItems[idx] - sccBase
      let dnPtr := rU64 sccOrig (io + 8)
      if decodeNameAt sccOrig dnPtr == some target then
        let (b', newIp) := appendProd b dnPtr axPtr
        b := b'
        items := items.set! idx newIp
        hit := true
    if !hit then throwError s!"{target} not found in VN6MutScc exportedAxiomsExt"
    let (b1, tbl) := appendArray b items
    let (b2, pair) := appendProd b1 sccAxExtPtr tbl
    let (b3, ents) := appendArray b2 (sccEnts.set! sccAxIdx pair)
    pure (appendModuleDataRoot b3 (slot4? := some ents))

  -- V-N6c7: `directNonSccAxioms` lower bound inside an SCC (`SccB` keeps full
  -- `[propext, Quot.sound]` so `hasFullRoot` passes; ONLY `SccB.mkB -> #[]`).
  let sccDirLbBytes ← patchOneScc `SccB.mkB none
  let sccDirLbDir := tmpDir / "vn6_scc_direct_lb"
  IO.FS.createDirAll sccDirLbDir
  let sccDirLbPath := sccDirLbDir / "VN6MutScc.olean"
  IO.FS.writeBinFile sccDirLbPath sccDirLbBytes
  let (_, okDirLb, _, tagsDirLb, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_scc_direct_lb" #[("VN6MutScc", #[sccDirLbPath], #[])]
    #["VN6MutScc"] #["VN6MutScc"]
  let whyDirLb ← cliWhy reqDir "vn6_scc_direct_lb"
    "mismatch for SccB.mkB: claimed=#[], expected=#[Quot.sound, propext]"
  IO.println s!"VN6_ext_11_scc_direct: ok={okDirLb} {tagsDirLb}"
  IO.println s!"  why={whyDirLb}"

  -- V-N6c8: Non-cycle `stepExpectedFor` exactness on `SccA.ctorIdx`
  -- (`expectedFor = {Quot.sound, propext}`, `stepExpectedFor = {propext}`):
  -- under-claim (`#[]`) AND wrong-subset (`[Quot.sound]`) both fail.
  let sccStepUnderBytes ← patchOneScc `SccA.ctorIdx none
  let sccStepUnderDir := tmpDir / "vn6_scc_step_under"
  IO.FS.createDirAll sccStepUnderDir
  let sccStepUnderPath := sccStepUnderDir / "VN6MutScc.olean"
  IO.FS.writeBinFile sccStepUnderPath sccStepUnderBytes
  let (_, okStepU, _, tagsStepU, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_scc_step_under" #[("VN6MutScc", #[sccStepUnderPath], #[])]
    #["VN6MutScc"] #["VN6MutScc"]
  let whyStepU ← cliWhy reqDir "vn6_scc_step_under"
    "mismatch for SccA.ctorIdx: claimed=#[]"

  let sccStepWrongBytes ← patchOneScc `SccA.ctorIdx (some quotOnlyAxPtr)
  let sccStepWrongDir := tmpDir / "vn6_scc_step_wrong"
  IO.FS.createDirAll sccStepWrongDir
  let sccStepWrongPath := sccStepWrongDir / "VN6MutScc.olean"
  IO.FS.writeBinFile sccStepWrongPath sccStepWrongBytes
  let (_, okStepW, _, tagsStepW, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_scc_step_wrong" #[("VN6MutScc", #[sccStepWrongPath], #[])]
    #["VN6MutScc"] #["VN6MutScc"]
  let whyStepW ← cliWhy reqDir "vn6_scc_step_wrong"
    "mismatch for SccA.ctorIdx: claimed=#[Quot.sound]"
  IO.println s!"VN6_ext_12_scc_step_u: ok={okStepU} {tagsStepU}"
  IO.println s!"  why={whyStepU}"
  IO.println s!"VN6_ext_12_scc_step_w: ok={okStepW} {tagsStepW}"
  IO.println s!"  why={whyStepW}"

  -- V-N6c9: `isLegalCycleKind` gating via direct `checkExportedAxiomsIntegrity`
  -- (`directNonSccAxioms = {}` so ONLY `isLegalCycleKind` rejects `.thmInfo`
  -- and safe `.defnInfo`, while permitting `.inductInfo` in the same cycle).
  let checkCycleKind (dn : Name) (ci : ConstantInfo) : Array Violation :=
    let md : ModuleData := {
      isModule := false, imports := #[], constNames := #[dn], constants := #[ci],
      extraConstNames := #[], entries := #[]
    }
    let bm : BinModuleMeta := {
      part0ConstNames := NameSet.empty.insert dn
      allPartConstNames := NameSet.empty.insert dn
      oleanExportedAxioms := #[(true, ({} : Std.HashMap Name (Array Name)).insert dn #[])]
    }
    let axMap : Std.HashMap Name NameSet :=
      ({} : Std.HashMap Name NameSet).insert `cycPeer (NameSet.empty.insert ``propext)
    let cycSet : Std.HashSet Name := ({} : Std.HashSet Name).insert dn
    let sccMap : Std.HashMap Name (Array Name) :=
      ({} : Std.HashMap Name (Array Name)).insert dn #[dn, `cycPeer]
    checkExportedAxiomsIntegrity env `CycTestMod md bm axMap cycSet {} sccMap
  let cycThmVs := checkCycleKind `cycThm (.thmInfo {
    name := `cycThm, levelParams := [], type := .const `cycPeer [], value := .const ``True.intro [] })
  let cycSafeVs := checkCycleKind `cycSafe (.defnInfo {
    name := `cycSafe, levelParams := [], type := .const `cycPeer [],
    value := .const ``True.intro [], hints := .abbrev, safety := .safe })
  let cycIndVs := checkCycleKind `cycInd (.inductInfo {
    name := `cycInd, levelParams := [], type := .const `cycPeer [],
    numParams := 0, numIndices := 0, all := [`cycInd, `cycPeer], ctors := [],
    numNested := 0, isRec := true, isUnsafe := false, isReflexive := false })
  let hasMismatch (vs : Array Violation) (dn : Name) : Bool :=
    vs.size >= 1 && vs.all (·.tag == "forgedExportedAxioms") &&
    vs.any fun v => (v.detail.splitOn s!"mismatch for {dn}").length > 1
  IO.println s!"VN6_ext_13_cycle_kind: thmRej={hasMismatch cycThmVs `cycThm} safeDefRej={hasMismatch cycSafeVs `cycSafe} indOk={cycIndVs.isEmpty}"

def runVN6Parity (ctx : HarnessCtx) : CoreM (Array Json) := do
  let { repoDir, sysroot, childPath, leanBin, runnerPath, reqDir, env, .. } := ctx
  let mut pyCases : Array Json := #[]
  -- V-N6d: Live honest audit of `Anneal.NatBitwise` through OleanEnvAuditor
  -- and live classification of public theorem axiom regimes.
  let nbOlean ← IO.FS.realPath (repoDir / ".lake/build/lib/lean/Anneal/NatBitwise.olean")
  let (_, okNB, _, tagsNB, repNB) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_natbitwise_live"
    #[("Anneal.NatBitwise", #[nbOlean], #[])]
    #["Anneal.NatBitwise"] #["Anneal.NatBitwise"]
    (allowClassicalChoice := false)
    (constructiveModules := #["Anneal.NatBitwise"])
  pyCases := pyCases.push (mkPyCase "vn6_natbitwise_live" "Anneal.NatBitwise" #[nbOlean] #[] true)

  let some nbModIdx := env.getModuleIdx? `Anneal.NatBitwise
    | throwError "Anneal.NatBitwise module not loaded"
  let nbConsts := (env.header.moduleData[nbModIdx.toNat]!.constants.map (·.name)).filter (!isPrivateName ·)
  let (nbAxMap, _) ← match independentAxiomClosures env nbConsts with
    | .ok r => pure r
    | .error v => throwError s!"independentAxiomClosures failed: {v.tag}"
  let mut cFree := 0
  let mut cProp := 0
  let mut cBoth := 0
  let mut cUnexp := 0
  for n in nbConsts do
    let axs := (nbAxMap.getD n {}).toArray
    match classifyNatBitwiseAxioms axs with
    | .axiomFree => cFree := cFree + 1
    | .propextOnly => cProp := cProp + 1
    | .propextAndQuotSound => cBoth := cBoth + 1
    | .unexpected => cUnexp := cUnexp + 1
  let rMatchFree := classifyNatBitwiseAxioms (nbAxMap.getD ``Anneal.NatBitwise.lt_two_pow.match_1_1 {}).toArray == .axiomFree
  let rXorProp := classifyNatBitwiseAxioms (nbAxMap.getD ``Anneal.NatBitwise.xor_eq_bitwise {}).toArray == .propextOnly
  let rXorCommBoth := classifyNatBitwiseAxioms (nbAxMap.getD ``Anneal.NatBitwise.xor_comm {}).toArray == .propextAndQuotSound
  let hasFree : Bool := decide (cFree > 0)
  let hasProp : Bool := decide (cProp > 0)
  let hasBoth : Bool := decide (cBoth > 0)
  IO.println s!"VN6_natbitwise_1: ok={okNB} replay={repNB} tags={tagsNB}"
  IO.println s!"VN6_natbitwise_2: free={hasFree} prop={hasProp} both={hasBoth} unexp={cUnexp}"
  IO.println s!"VN6_natbitwise_3: samples=({rMatchFree},{rXorProp},{rXorCommBoth})"

  -- V-N6d2: Live demand-driven sweep. For every public `Anneal.NatBitwise`
  -- constant, walk its real kernel dependency closure and feed the live
  -- reachable set and live kernel axioms to the production parity gate:
  -- `Nat.xor` is kept exactly when reachable, every constant passes parity
  -- against its own axioms, and injecting `propext` into any axiom-free
  -- constant that cannot reach `Nat.xor` is the pinned mismatch.
  let mut edgeCache : Std.HashMap Name (Array Name) := {}
  let mut sweepFreeUnreach := 0
  let mut sweepXorReach := 0
  let mut sweepFilterOk := true
  let mut sweepHonestOk := true
  let mut sweepSpurious := 0
  for n in nbConsts do
    let mut seen : NameSet := NameSet.empty.insert n
    let mut todo : Array Name := #[n]
    let mut done := false
    for _ in [0 : 400000] do
      if todo.isEmpty then
        done := true
        break
      let cur := todo.back!
      todo := todo.pop
      if cur == ``Nat.xor then
        done := true
        break
      let deps : Array Name ←
        match edgeCache[cur]? with
        | some ds => pure ds
        | none =>
          let ds := match env.find? cur with
            | some ci => ci.getUsedConstantsAsSet.toArray
            | none => #[]
          edgeCache := edgeCache.insert cur ds
          pure ds
      for d in deps do
        unless seen.contains d do
          seen := seen.insert d
          todo := todo.push d
    unless done do throwError s!"dependency closure of {n} exhausted its fuel"
    let xorReach := seen.contains ``Nat.xor
    let axs := (nbAxMap.getD n {}).toArray
    let regime := classifyNatBitwiseAxioms axs
    if xorReach then sweepXorReach := sweepXorReach + 1
    let filtered := filterPrimitiveTargets #[``Nat.xor] seen
    unless filtered == (if xorReach then #[``Nat.xor] else #[]) do sweepFilterOk := false
    unless exceptOkEq (checkNatXorPropextParity n axs axs seen filtered) regime do
      sweepHonestOk := false
    if regime == .axiomFree && !xorReach then
      sweepFreeUnreach := sweepFreeUnreach + 1
      let needle := "via unreachable Nat.xor primitive target"
      if binWhy (checkNatXorPropextParity n axs #[``propext] seen #[``Nat.xor]) needle
          == s!"nanodaNatXorPropextMismatch/{needle}" then
        sweepSpurious := sweepSpurious + 1
  let sweepSpuriousAll : Bool := decide (sweepSpurious == sweepFreeUnreach)
  IO.println s!"VN6_live_demand_1: freeUnreachable={decide (sweepFreeUnreach > 0)} xorReachable={decide (sweepXorReach > 0)}"
  IO.println s!"VN6_live_demand_2: filterOk={sweepFilterOk} honestOk={sweepHonestOk} spuriousCaught={sweepSpuriousAll}"

  -- V-N6e: Live Lean `lean4#16831` Nat.xor [propext] parity checks.
  let lDrop := filterPrimitiveTargets #[``Nat.xor, ``Nat.add, ``Nat.xor] (NameSet.empty.insert ``Nat.add)
  let lKeep := filterPrimitiveTargets #[``Nat.xor, ``Nat.add, ``Nat.xor]
    ((NameSet.empty.insert ``Nat.add).insert ``Nat.xor)
  let lpFree := exceptOkEq (checkNatXorPropextParity `t_free #[] #[] (NameSet.empty.insert ``Nat.add) #[``Nat.xor]) .axiomFree
  let lpProp := exceptOkEq (checkNatXorPropextParity `t_prop #[``propext] #[``propext] (NameSet.empty.insert ``Nat.xor) #[``Nat.xor]) .propextOnly
  let lpBoth := exceptOkEq (checkNatXorPropextParity `t_both #[``propext, ``Quot.sound] #[``Quot.sound, ``propext] (NameSet.empty.insert ``Nat.xor)) .propextAndQuotSound
  let lpSpurious := binErrTag (checkNatXorPropextParity `t_spurious #[] #[``propext]
    (NameSet.empty.insert ``Nat.add) #[``Nat.xor])
  let lpOther := binErrTag (checkNatXorPropextParity `t_other #[] #[``Quot.sound] (NameSet.empty.insert ``Nat.add))
  IO.println s!"VN6_lean_parity_1: drop={lDrop} keep={lKeep}"
  IO.println s!"VN6_lean_parity_2: honest=({lpFree},{lpProp},{lpBoth})"
  -- A `propext` disagreement stays a mismatch even when `Nat.xor` IS reachable.
  let xorReach := NameSet.empty.insert ``Nat.xor
  let lpReachK := binErrTag (checkNatXorPropextParity `t_k #[``propext] #[] xorReach)
  let lpReachE := binErrTag (checkNatXorPropextParity `t_e #[] #[``propext] xorReach)
  let grid := leanParityGrid
  let gridCount (c : Char) : Nat := (grid.toList.filter (· == c)).length
  IO.println s!"VN6_lean_parity_3: spurious={lpSpurious}"
  IO.println s!"VN6_lean_parity_4: other={lpOther}"
  IO.println s!"VN6_lean_parity_5: kernelOnly={lpReachK}"
  IO.println s!"  externalOnly={lpReachE}"
  -- Reasons: an unreachable-`Nat.xor` injection and a plain disagreement carry
  -- the same tag, so pin which branch fired.
  let parityWhy (r : Except Violation NatBitwiseAxiomRegime) (needle : String) : Bool :=
    binWhy r needle == s!"nanodaNatXorPropextMismatch/{needle}"
  let spuriousWhy := parityWhy (checkNatXorPropextParity `t_spurious #[] #[``propext]
    (NameSet.empty.insert ``Nat.add) #[``Nat.xor]) "via unreachable Nat.xor primitive target"
  let reachKWhy := parityWhy (checkNatXorPropextParity `t_k #[``propext] #[] xorReach)
    "second-kernel axiom parity mismatch"
  let reachEWhy := parityWhy (checkNatXorPropextParity `t_e #[] #[``propext] xorReach)
    "second-kernel axiom parity mismatch"
  IO.println s!"VN6_lean_parity_6: reasons=({spuriousWhy},{reachKWhy},{reachEWhy})"
  IO.println s!"VN6_lean_parity_grid: n={grid.length} F={gridCount 'F'} P={gridCount 'P'} B={gridCount 'B'} U={gridCount 'U'} X={gridCount 'X'} E={gridCount 'E'}"
  return pyCases

#eval show CoreM Unit from do
  let some tmpStr ← IO.getEnv "ANNEAL_EP2_TMPDIR"
    | throwError "missing ANNEAL_EP2_TMPDIR"
  let some repoStr ← IO.getEnv "ANNEAL_EP2_REPO"
    | throwError "missing ANNEAL_EP2_REPO"
  let some sysroot ← IO.getEnv "ANNEAL_EP2_SYSROOT"
    | throwError "missing ANNEAL_EP2_SYSROOT"
  let some childPath ← IO.getEnv "ANNEAL_EP2_LEAN_PATH"
    | throwError "missing ANNEAL_EP2_LEAN_PATH"
  let leanBin := (← IO.getEnv "LEAN").getD "lean"
  let tmpDir : System.FilePath := ⟨tmpStr⟩
  let repoDir : System.FilePath := ⟨repoStr⟩
  let runnerPath := tmpDir / "OleanEnvAuditor"
  let reqDir := tmpDir / "reqs"
  IO.FS.createDirAll reqDir
  let env ← getEnv
  let ctx : HarnessCtx := { tmpDir, repoDir, sysroot, childPath, leanBin, runnerPath, reqDir, env }
  let mut pyCases : Array Json := #[]
  pyCases := pyCases ++ (← runVQ1 ctx)
  let (vm2Cases, badLam) ← runVM2 ctx
  pyCases := pyCases ++ vm2Cases
  runVM2ExtraTwins ctx
  runVM2MdSyntaxTwins ctx
  pyCases := pyCases ++ (← runVM2ConstExpr ctx)
  pyCases := pyCases ++ (← runVU3 ctx)
  pyCases := pyCases ++ (← runVF4 ctx badLam)
  runVF4Inst ctx
  runUntamperedBatch ctx
  pyCases := pyCases ++ (← runVS5Exports ctx)
  runVS5ExternZero ctx
  runVS5NonModuleIR ctx
  pyCases := pyCases ++ (← runVS5IrHijack ctx)
  pyCases := pyCases ++ (← runVN6Ext ctx)
  runVN6Scc ctx
  pyCases := pyCases ++ (← runVN6Parity ctx)
  -- Build live end-to-end `check_trusted.py` `Checker.audit_olean_request`
  -- manifest cases spanning honest controls, Python-caught & Lean-caught
  -- tampers across V-Q1..V-N6, and provenance spoofs.
  let nbOlean ← IO.FS.realPath (repoDir / ".lake/build/lib/lean/Anneal/NatBitwise.olean")
  let mkReq (scope : String) (roots mods : Array String)
      (arts : Array (String × Array System.FilePath × Array System.FilePath))
      (allowClassical : Bool := true) (constructive : Array String := #[]) : Json :=
    let artsJ := Json.arr <| arts.map fun (m, ols, irs) =>
      Json.arr #[toJson m, Json.arr #[Json.arr (ols.map (toJson ·.toString)),
                                      Json.arr (irs.map (toJson ·.toString))]]
    Json.mkObj [
      ("scope", toJson scope),
      ("roots", toJson roots),
      ("modules", toJson mods),
      ("artifacts", artsJ),
      ("allowClassicalChoice", toJson allowClassical),
      ("constructiveModules", toJson constructive)
    ]
  let mkModPaths (dir : System.FilePath) (modN : String) :
      Array System.FilePath × Array System.FilePath :=
    (#[dir / s!"{modN}.olean", dir / s!"{modN}.olean.server", dir / s!"{modN}.olean.private"],
     #[dir / s!"{modN}.ir.sig", dir / s!"{modN}.ir"])
  let (mcOls, mcIrs) := mkModPaths (tmpDir / "vs5_mod_clean") "VS5ModClean"
  let (isOls, isIrs) := mkModPaths (tmpDir / "vs5_ir_sig_export") "VS5ModClean"
  -- Symlinked parent directory (file itself is regular, so `regular()` passes
  -- and `_canonical_regular()` catches `[moduleProvenanceSpoofed]`).
  let symParent := tmpDir / "vm2_sym_parent"
  let lnParOut ← IO.Process.output {
    cmd := "ln", args := #["-s", (tmpDir / "vm2_src").toString, symParent.toString] }
  if lnParOut.exitCode != 0 then
    throwError s!"ln -s parent failed: {lnParOut.stderr}"
  let checkerCases : Array Json := #[
    Json.mkObj [
      ("label", toJson "honest_mod_and_constructive"),
      ("request", mkReq "e2e-honest-batch"
        #["Anneal.NatBitwise", "VS5ModClean"] #["Anneal.NatBitwise", "VS5ModClean"]
        #[("Anneal.NatBitwise", #[nbOlean], #[]), ("VS5ModClean", mcOls, mcIrs)]
        false #["Anneal.NatBitwise", "VS5ModClean"]),
      ("expect_ok", toJson true),
      ("expect_files", toJson (6 : Nat)),
      ("expect_constructive", toJson (2 : Nat))
    ],
    Json.mkObj [
      ("label", toJson "vu3_surr_py_pre"),
      ("request", mkReq "e2e-vu3-surr" #["VU3Base"] #["VU3Base"]
        #[("VU3Base", #[tmpDir / "vu3_lone_surrogate" / "VU3Base.olean"], #[])]),
      ("expect_ok", toJson false),
      ("want_tags", toJson #["invalidUtf8Literal", "oleanBinaryInvalid"]),
      ("whys", toJson #["surrogate 3-byte UTF-8"])
    ],
    Json.mkObj [
      ("label", toJson "vq1_quot_lean_pre"),
      ("request", mkReq "e2e-vq1-quot" #["VQ1Fake"] #["VQ1Fake"]
        #[("VQ1Fake", #[tmpDir / "vq1_forged_quot" / "VQ1Fake.olean"], #[])]),
      ("expect_ok", toJson false),
      ("want_summary", toJson "forgedQuotInfo=1,oleanBinaryInvalid=1"),
      ("whys", toJson #["non-toolchain .quotInfo declaration fakeQuot"])
    ],
    Json.mkObj [
      ("label", toJson "post_import_batch"),
      ("request", mkReq "e2e-post-batch"
        #["VF4Decl", "VS5ModClean", "VN6Propext"]
        #["VF4Decl", "VS5ModClean", "VN6Propext"]
        #[("VF4Decl", #[tmpDir / "vf4_src" / "VF4Decl.olean"], #[]),
          ("VS5ModClean", isOls, isIrs),
          ("VN6Propext", #[tmpDir / "vn6_zeroed_ext" / "VN6Propext.olean"], #[])]),
      ("expect_ok", toJson false),
      ("want_summary", toJson "compilerOverrideAttribute=1,forbiddenExportAttr=1,forgedExportedAxioms=1,kernelFreshCollision=2"),
      ("whys", toJson #[
        "declaration name carries forbidden _kernel_fresh component",
        "raw binary @[export vs5_forged_irsig_sym] entry is forbidden",
        "mismatch for vn6UsesPropext"
      ])
    ],
    Json.mkObj [
      ("label", toJson "trusted_name_spoof"),
      ("request", mkReq "e2e-trusted-spoof" #["Trusted.Fake"] #["Trusted.Fake"] #[]),
      ("expect_ok", toJson false),
      ("want_tags", toJson #["moduleProvenanceSpoofed"]),
      ("whys", toJson #["cannot supply or name Trusted modules"])
    ],
    Json.mkObj [
      ("label", toJson "symlink_file_spoof"),
      ("request", mkReq "e2e-sym-file" #["VM2Base"] #["VM2Base"]
        #[("VM2Base", #[tmpDir / "vm2_symlink_part" / "VM2Base.olean"], #[])]),
      ("expect_ok", toJson false),
      ("want_tags", toJson (#[] : Array String)),
      ("whys", toJson #["symlink"])
    ],
    Json.mkObj [
      ("label", toJson "symlink_parent_spoof"),
      ("request", mkReq "e2e-sym-parent" #["VM2Base"] #["VM2Base"]
        #[("VM2Base", #[symParent / "VM2Base.olean"], #[])]),
      ("expect_ok", toJson false),
      ("want_tags", toJson #["moduleProvenanceSpoofed"]),
      ("whys", toJson #["non-canonical artifact path"])
    ]
  ]
  let utf8VecsJson := Json.arr <| utf8BoundaryVectors.map fun v =>
    Json.arr (v.map fun b => toJson b.toNat)
  let manifest := Json.mkObj [
    ("tmp_dir", toJson tmpDir.toString),
    ("sysroot", toJson sysroot),
    ("olean_cases", Json.arr pyCases),
    ("lean_parity_grid", toJson leanParityGrid),
    ("utf8_vectors", utf8VecsJson),
    ("lean_utf8_grid", toJson leanUtf8Grid),
    ("checker_cases", Json.arr checkerCases)]
  IO.FS.writeFile (tmpDir / "py_manifest.json") manifest.compress
"##

private def runLiveAuditSuite : IO Unit := do
  let mkOut ← IO.Process.output {
    cmd := "mktemp"
    args := #["-d", "/tmp/anneal_ep2_qmu_XXXXXX"]
  }
  if mkOut.exitCode != 0 then
    throw <| IO.userError s!"mktemp -d failed: {mkOut.stderr}"
  let tmpDir ← IO.FS.realPath ⟨mkOut.stdout.trimAscii.toString⟩
  try
    let leanBin := (← IO.getEnv "LEAN").getD "lean"
    let prefOut ← IO.Process.output { cmd := leanBin, args := #["--print-prefix"] }
    if prefOut.exitCode != 0 then
      throw <| IO.userError s!"lean --print-prefix failed: {prefOut.stderr}"
    let sysroot ← IO.FS.realPath ⟨prefOut.stdout.trimAscii.toString⟩
    let repoDir ← IO.FS.realPath ⟨"."⟩
    let basePath := (← IO.getEnv "LEAN_PATH").getD ""
    let childPath := if basePath.isEmpty then tmpDir.toString else s!"{tmpDir}:{basePath}"

    -- Compile production `trusted/audit/OleanEnvAuditor.lean` once into BOTH
    -- `.olean` (for direct in-memory imports) and native binary (for isolated
    -- CLI execution matching production `check_trusted.py`).
    let auditorC := tmpDir / "OleanEnvAuditor.c"
    let auditorBin := tmpDir / "OleanEnvAuditor"
    let buildOut ← IO.Process.output {
      cmd := leanBin
      args := #["-DwarningAsError=true",
                "-o", (tmpDir / "OleanEnvAuditor.olean").toString,
                "-c", auditorC.toString,
                "trusted/audit/OleanEnvAuditor.lean"]
    }
    if buildOut.exitCode != 0 then
      throw <| IO.userError s!"OleanEnvAuditor.lean build failed ({buildOut.exitCode}):\n{buildOut.stdout}\n{buildOut.stderr}"
    let leancOut ← IO.Process.output {
      cmd := (sysroot / "bin" / "leanc").toString
      args := #["-O0", "-rdynamic", "-o", auditorBin.toString, auditorC.toString]
    }
    if leancOut.exitCode != 0 then
      throw <| IO.userError s!"OleanEnvAuditor leanc link failed ({leancOut.exitCode}):\n{leancOut.stdout}\n{leancOut.stderr}"

    -- Write & execute the live 6-vector Lean harness (warnings are errors in
    -- the nested harness too, and every stdout line is pinned below).
    let harnessPath := tmpDir / "Ep2AuditHarness.lean"
    IO.FS.writeFile harnessPath harnessSource
    let runOut ← IO.Process.output {
      cmd := leanBin
      args := #["-DwarningAsError=true", harnessPath.toString]
      env := #[
        ("LEAN_PATH", some childPath),
        ("ANNEAL_EP2_TMPDIR", some tmpDir.toString),
        ("ANNEAL_EP2_REPO", some repoDir.toString),
        ("ANNEAL_EP2_SYSROOT", some sysroot.toString),
        ("ANNEAL_EP2_LEAN_PATH", some childPath)
      ]
    }
    if runOut.exitCode != 0 then
      throw <| IO.userError s!"Ep2AuditHarness failed ({runOut.exitCode}):\n{runOut.stdout}\n{runOut.stderr}"
    for line in runOut.stdout.splitOn "\n" do
      if !line.isEmpty then
        IO.println line

    -- Execute live production `trusted/audit/check_trusted.py` checks.
    let pyScriptPath := tmpDir / "run_check_trusted_tests.py"
    IO.FS.writeFile pyScriptPath pythonAuditScript
    let pyOut ← IO.Process.output {
      cmd := "python3"
      args := #["-B", pyScriptPath.toString, repoDir.toString, (tmpDir / "py_manifest.json").toString]
    }
    if pyOut.exitCode != 0 then
      throw <| IO.userError s!"Python check_trusted harness failed ({pyOut.exitCode}):\n{pyOut.stdout}\n{pyOut.stderr}"
    for line in pyOut.stdout.splitOn "\n" do
      if !line.isEmpty then
        IO.println line
  finally
    IO.FS.removeDirAll tmpDir
  let stillExists ← tmpDir.pathExists
  IO.println s!"tmp_clean={!stillExists}"

/--
info: VQ1_untampered_bin: OK
VQ1_forged_quot: bin=forgedQuotInfo rc=1 ok=false cat=policy
  tags=forgedQuotInfo=1,oleanBinaryInvalid=1
  why=non-toolchain .quotInfo declaration fakeQuot rejected pre-importModules
VQ1_forged_quot_bad_kind: bin=forgedQuotInfo/out-of-range QuotKind=9
VQ1_forged_quot_non_canonical:
  bin=forgedQuotInfo/non-canonical .quotInfo declaration fakeQuot
VQ1_inmem_quot: isCanonLoaded=false
  nonTool=forgedQuotInfo/forbidden outside pinned Init.Prelude
  fakePre=forgedQuotInfo/canonical Init.Prelude Quot primitive schema
  badCanon=forgedQuotInfo/canonical Init.Prelude Quot primitive schema
VQ1_inmem_subtle: n=5 bad=#[] beqIgnoresBI=true
VQ1_alias_untampered_bin: OK
VQ1_alias_swap: bin=constNameAliasMismatch ok=false
  tags=constNameAliasMismatch=1,inventoryMismatch=1,oleanBinaryInvalid=1
  why=constNames[0]=beta aliases constants[0].name=alpha
VQ1_dup_const: bin=constNameAliasMismatch ok=false
  tags=constNameAliasMismatch=1,inventoryMismatch=1,oleanBinaryInvalid=1
  why=intra-part duplicate constant alpha
VQ1_short_const_names:
  bin=constNameAliasMismatch/constNames.size (1) != constants.size (2)
VQ1_canonical_4_control: allOk=true nonPreludeRejected=true
VM2_untampered_bin: OK
VM2_expr_mdata: hash=forgedExprMData depth=forgedExprMData
  ok=false tags=forgedExprMData=1,oleanBinaryInvalid=1
  why=forged Expr.m_data (tag=7)
VM2_data_bits: parent=7/7 child=7/7 level=4/4
VM2_level_mdata: ok=false tags=forgedLevelMData=1,oleanBinaryInvalid=1
  why=forged Level.m_data
  dupLp=forgedLevelMData/duplicate level parameter u in vm2Id
  unbLp=forgedLevelMData/unbound Level.param
VM2_name_hash: bin=forgedNameHash ok=false
  tags=forgedNameHash=1,oleanBinaryInvalid=1
  why=forged Name.str hash on vm2Id
  levelParam=forgedNameHash/forged Name.str hash on u
  binder=forgedNameHash/forged Name.str hash on α
VM2_bad_safety: bin=malformedOleanRegion ok=false
  tags=malformedOleanRegion=1,oleanBinaryInvalid=1
  why=out-of-range DefinitionVal.safety=7
VM2_scalar_ranges: n=4 bad=#[]
VM2_mpz_zeroTop: ok=false tags=malformedOleanRegion=1,oleanBinaryInvalid=1
  why=invalid object (tag=250)
VM2_mpz_overlap: ok=false tags=malformedOleanRegion=1,oleanBinaryInvalid=1
  why=invalid object (tag=250)
VM2_mpz_negative_nat:
  bin=malformedOleanRegion/non-canonical or negative Nat LeanMPZ
VM2_mpz_boxed_small_nat:
  bin=malformedOleanRegion/non-canonical boxed Nat LeanMPZ below 2^63
VM2_twin_child: topEq=true eq=true keyEq=true res=forgedExprMData
  childForged=true honestPair=OK untamperedBin=OK
  rev=forgedExprMData alone=forgedExprMData
  scan=forgedExprMData
  bin=forgedExprMData/forged Expr.m_data (tag=4)
  inQuot=forgedExprMData/forged Expr.m_data
VM2_level_twin: keyEq=true honestPair=OK
  twin=forgedLevelMData/forged Level.m_data
  alone=forgedLevelMData/forged Level.m_data
VM2_binder_name_twin: keyEq=true forged=true
  twin=invalidUtf8Literal/m_length (2) disagrees with UTF-8 scalar count (1)
  alone=invalidUtf8Literal/m_length (2) disagrees with UTF-8 scalar count (1)
VM2_safety_in_range: bin=OK/OK ok=false
  tags=partialOrUnsafeRecDependency=1,unsafeDeclaration=1
  why=vm2Id (VM2Base): unsafe declaration
  why=twinFn (VM2Twin): partial declaration
VM2_inmem_lp: dup=forgedLevelMData unbDecl=forgedLevelMData
  unbLvl=forgedLevelMData
VM2_dag40_linear: expr=true fresh=true lp=true fuelBounded=true
VM2_caps_1: lvl=auditFuelExhausted stx=auditFuelExhausted
VM2_caps_2: mdStx=auditFuelExhausted mdEnt=auditFuelExhausted
VM2_caps_3: name=auditFuelExhausted nameFresh=auditFuelExhausted
VM2_caps_4: constLvls=auditFuelExhausted
VM2_fuel0_1: name=auditFuelExhausted lvl=auditFuelExhausted
VM2_fuel0_2: stx=auditFuelExhausted md=auditFuelExhausted
VM2_fuel0_3: expr=auditFuelExhausted lp=auditFuelExhausted
VM2_fuel0_4: fresh=auditFuelExhausted lctx=auditFuelExhausted
VM2_bin_caps: n=7 binBad=#[] inMemBad=#[]
VM2_cli_lvl_dag: compact=true rc=1 ok=false cat=policy
  tags=malformedOleanRegion=1,oleanBinaryInvalid=1 why=shared-DAG level blow-up
VM2_header_parity: n=15 bad=#[]
VM2_symlink_part: ok=false tags=moduleProvenanceSpoofed=1
  why=is a symlink and resolves to
VM2_extra_twins: n=5 keyEq=5/5 bad=#[]
VM2_md_syntax_twins: n=11 base=true keyEq=11/11
  bad=#[]
VM2_const_expr_mdata: n=26 hon=true bad=#[]
VM2_scalar_array: ok=true n=3 bad=#[]
VU3_untampered_bin: OK
VU3_lone_surrogate: rc=1 ok=false cat=policy
  bin=invalidUtf8Literal/surrogate 3-byte UTF-8 sequence
  tags=invalidUtf8Literal=1,oleanBinaryInvalid=1 why=true
VU3_trunc_3byte_e282: rc=1 ok=false cat=policy
  bin=invalidUtf8Literal/truncated 3-byte UTF-8 sequence
  tags=invalidUtf8Literal=1,oleanBinaryInvalid=1 why=true
VU3_overlong_c0af: rc=1 ok=false cat=policy
  bin=invalidUtf8Literal/stray continuation byte 192
  tags=invalidUtf8Literal=1,oleanBinaryInvalid=1 why=true
VU3_invalid_lead_ff: rc=1 ok=false cat=policy
  bin=invalidUtf8Literal/stray continuation byte 255
  tags=invalidUtf8Literal=1,oleanBinaryInvalid=1 why=true
VU3_stray_cont_80: rc=1 ok=false cat=policy
  bin=invalidUtf8Literal/stray continuation byte 128
  tags=invalidUtf8Literal=1,oleanBinaryInvalid=1 why=true
VU3_embedded_nul: rc=1 ok=false cat=policy
  bin=invalidUtf8Literal/embedded NUL byte
  tags=invalidUtf8Literal=1,oleanBinaryInvalid=1 why=true
VU3_mlength_mismatch: rc=1 ok=false cat=policy
  bin=invalidUtf8Literal/m_length=99 != UTF-8 scalar count 8
  tags=invalidUtf8Literal=1,oleanBinaryInvalid=1 why=true
VU3_name_str_surrogate: rc=1 ok=false cat=policy
  bin=invalidUtf8Literal/surrogate 3-byte UTF-8 sequence
  tags=invalidUtf8Literal=1,oleanBinaryInvalid=1 why=true
VU3_entries_docstring_surrogate: rc=1 ok=false cat=policy
  bin=invalidUtf8Literal/surrogate 3-byte UTF-8 sequence
  tags=invalidUtf8Literal=1,oleanBinaryInvalid=1 why=true
VU3_trunc_4byte_f09f98:
  bin=invalidUtf8Literal/truncated 4-byte UTF-8 sequence
VU3_no_nul_terminator:
  bin=invalidUtf8Literal/invalid object (tag=249)
VU3_size_gt_capacity:
  bin=invalidUtf8Literal/invalid object (tag=249)
VU3_capacity_past_region:
  bin=invalidUtf8Literal/invalid object (tag=249)
VU3_string_nonzero_rc:
  bin=invalidUtf8Literal/invalid object (tag=249)
VU3_valid_utf8_swap: bin=forgedExprMData/forged Expr.m_data (tag=9)
VU3_mdata_surr: hon=OK bin=invalidUtf8Literal rc=1 ok=false cat=policy
  tags=invalidUtf8Literal=1,oleanBinaryInvalid=1
  why=surrogate 3-byte UTF-8 sequence
VU3_tag245_entries: bin=malformedOleanRegion rc=1 ok=false cat=policy
  tags=malformedOleanRegion=1,oleanBinaryInvalid=1
  why=invalid object (tag=245)
VU3_runtime_tags: rejected=8/8
VU3_nonzero_rc: bin=malformedOleanRegion/invalid object (tag=0)
VU3_direct_utf8_mdata: pos=true allNeg=true richMdOk=true
VU3_inmem_mlength: honestOk=true
  str=m_length (99) disagrees with UTF-8 scalar count (8)
  expr=invalidUtf8Literal/m_length (99) disagrees with UTF-8 scalar count (8)
VU3_inmem_str_twin: keyEq=true
  twin=invalidUtf8Literal/m_length (99) disagrees with UTF-8 scalar count (8)
VU3_inmem_mdata_twin: keyEq=true honestPair=OK
  twin=invalidUtf8Literal/m_length (9) disagrees with UTF-8 scalar count (8)
  alone=invalidUtf8Literal/m_length (9) disagrees with UTF-8 scalar count (8)
VU3_utf8_grid: n=32 ok=12 err=20
VF4_live_VF4Decl: rc=1 ok=false cat=policy tags=kernelFreshCollision=2
  why=declaration name carries forbidden _kernel_fresh component
VF4_live_VF4Binder: rc=1 ok=false cat=policy tags=kernelFreshCollision=1
  why=expression carries forbidden _kernel_fresh name _kernel_fresh_x
VF4_live_VF4Level: rc=1 ok=false cat=policy tags=kernelFreshCollision=1
  why=level parameter _kernel_fresh_u carries forbidden _kernel_fresh
VF4_live_reference: why=true
VF4_near_miss: clean=true hits=true expr=true
VF4_payload_live: bin=OK rc=1 ok=false cat=policy
  tags=kernelFreshCollision=1,openExpression=1
  why=vf4Payload (VF4Payload): expression carries forbidden _kernel_fresh name
  why=open expression in stored declaration
VF4_payload_hidden_fvar: cleared=4
  bin=forgedExprMData/forged Expr.m_data (tag=1)
VF4_empty_lctx_0: unguardedKernelIsDefEq=true
VF4_empty_lctx_1: query=kernelFreshCollision isDefEq=kernelFreshCollision
VF4_empty_lctx_2: check=kernelFreshCollision whnf=kernelFreshCollision
VF4_pos_1: lp=kernelFreshCollision lm=kernelFreshCollision
VF4_pos_2: bind=kernelFreshCollision fvar=kernelFreshCollision
VF4_pos_3: const=kernelFreshCollision proj=kernelFreshCollision
VF4_pos_4: scanLP=true scanLM=true
VF4_bad_1: undFVar=undeclaredFVar/undeclaredFVar
VF4_bad_2: bvar=malformedKernelQuery mvar=malformedKernelQuery
VF4_lctx_matrix: n=11 bad=#[] twinEq=true twinHonOk=true
VF4_lctx_username_mlength: forged=true
  map=malformedLocalContext/disagrees with fvarIdToDecl[a]
  slot=invalidUtf8Literal/m_length (2) disagrees with UTF-8 scalar count (1)
VF4_honest_control: lctx=true check=true isDefEq=true whnf=true
VF4_kernel_query_matrix: n=8 boundLp=true falseDefEq=true bad=#[]
  illTypedCheck=malformedKernelQuery/Kernel.check rejected expression
VF4_inst_entries: bin=OK ok=false
  tags=forgedExprMData=1,nativeDecideReached=1
  why=Meta.instanceExtension entry failed validation: forged Expr.m_data
  why=kernel-native evaluator (Lean.reduceBool / Lean.reduceNat) reachable
VF4_definst_fresh: bin=OK ok=false tags=kernelFreshCollision=2
  why=Meta.defaultInstanceExtension carries forbidden _kernel_fresh name
UNTAMPERED_batch: n=6 rc=0 ok=true replay=true tags=none
VS5_export_attr: ok=false
  tags=compilerOverrideAttribute=1,forbiddenExportAttr=1
  why=@[export vs5_exp_sym] is forbidden
VS5_module_export_attr: ok=false
  tags=compilerOverrideAttribute=1,forbiddenExportAttr=1
  why=@[export vs5_mod_exp_sym] is forbidden
VS5_unannotated_main: ok=false tags=forbiddenExportAttr=1
  why=unannotated `main` declaration
VS5_honest_module: rc=0 ok=true replay=true tags=none
VM2_forward_layer_ptr: ok=false
  tags=malformedOleanRegion=1,oleanBinaryInvalid=1
  why=out-of-region pointer
VM2_layer_parity: goodDelta=OK
  overlap=oleanBinaryInvalid/overlapping compacted-region layer
  badDelta=oleanBinaryInvalid/not a valid 96-byte empty delta layer
VS5_ir_exportAttr: ok=false
  tags=compilerOverrideAttribute=1,forbiddenExportAttr=1
  why=@[export vs5_forged_ir_sym] is forbidden
VS5_ir_sig_exportAttr: ok=false
  tags=compilerOverrideAttribute=1,forbiddenExportAttr=1
  why=raw binary @[export vs5_forged_irsig_sym] entry is forbidden
  malformed=malformedOleanRegion/malformed Lean.exportAttr entry
VS5_ir_extern_stub: ok=false tags=environmentLoadFailed=1,forgedIrDecl=1
  why=forged IR.Decl.extern stub in IR table without @[extern]
VS5_ir_extern_sharecommon: ok=false
  tags=environmentLoadFailed=1,forgedIrDecl=1,shareCommonForbidden=1
  why=IR extern targets lean_sharecommon_*
VS5_extra_main_fresh: ok=false
  tags=forbiddenExportAttr=1,kernelFreshCollision=1
  why=unannotated `main` in extraConstNames
  why=extraConstNames entry carries forbidden _kernel_fresh name
VS5_ir_main_fresh: ok=false
  tags=environmentLoadFailed=3,forbiddenExportAttr=1,kernelFreshCollision=1
  why=unannotated `main` IR declaration
  why=IR declaration carries forbidden _kernel_fresh name
VS5_zero_const: hon=0/true/true/none orphanOk=false
  tags=forgedIrDecl=1
  why=orphan extraConstNames entry on zero-constant module
VS5_zero_orphan_ir: ok=false
  tags=environmentLoadFailed=1,forgedIrDecl=1,shadowedConstant=1
  why=orphan IR declaration on zero-constant module
VS5_nonmodule_dup_irdecl: bin=OK ok=false
  tags=environmentLoadFailed=1,forgedIrDecl=1
  why=duplicate IR declaration entry in module table
VS5_nonmodule_extern_stub: bin=OK ok=false
  tags=environmentLoadFailed=1,forgedIrDecl=1
  why=forged IR.Decl.extern stub without @[extern]
VS5_nonmodule_ir_main_fresh: bin=OK ok=false
  tags=environmentLoadFailed=1,forbiddenExportAttr=1,kernelFreshCollision=1
  why=unannotated `main` IR declaration
  why=IR declaration carries forbidden _kernel_fresh name
VS5_ir_nonempty_consts: ok=false
  tags=forgedIrDecl=1,oleanBinaryInvalid=1
  why=IR artifact part carries 2 unexpected kernel constant(s)
VS5_ir_pair_untampered: rc=0 ok=true replay=true tags=none
VS5_ir_foreign_extra: ok=false
  tags=environmentLoadFailed=1,forgedIrDecl=1,shadowedConstant=1
  why=cross-module extraConstNames ownership hijacking for vs5VictimFn
VS5_ir_dup_extra: ok=false tags=forgedIrDecl=1,shadowedConstant=1
  why=intra-part duplicate extraConstNames entry
VS5_ir_dup_decl: ok=false tags=environmentLoadFailed=2,forgedIrDecl=1
  why=duplicate IR declaration entry in IR table
VS5_ir_foreign_decl: ok=false
  tags=environmentLoadFailed=2,forgedIrDecl=1,shadowedConstant=1
  why=vs5VictimFn (VS5Hijack): foreign IR declaration not owned by its module
VS5_ir_callee_name_hash: bin=OK ok=false tags=environmentLoadFailed=1
  why=vs5VictimFn (VS5Hijack): IR callee of
VN6_ext_1: hon=true/true zero=false forgedExportedAxioms=1
  why=mismatch for vn6UsesPropext: claimed=#[], expected=#[propext]
VN6_ext_2: swap=false forgedExportedAxioms=1 modHon=true/true
  why=unsorted or duplicate exportedAxiomsExt entry vn6UsesPropext after vn6A
VN6_ext_3: modDel=false forgedExportedAxioms=1
  why=part-0 exportedAxiomsExt table is missing on non-empty module VN6Mod
VN6_ext_4: modOm=false forgedExportedAxioms=1
  why=part-0 exportedAxiomsExt omits exported declaration vn6ModPropext
VN6_ext_5: over=false forgedExportedAxioms=1
  why=mismatch for vn6A: claimed=#[propext], expected=#[]
VN6_ext_6_foreign: ok=false forgedExportedAxioms=1
  why=exportedAxiomsExt contains foreign declaration zzzForeignDecl
VN6_ext_7_duptbl: ok=false forgedExportedAxioms=3
  why=duplicate exportedAxiomsExt table in single artifact part
  why=duplicate exportedAxiomsExt entry for
VN6_ext_8_axorder: swapOk=false forgedExportedAxioms=1 dupAxDeferred=true
  why=unsorted or duplicate axiom
VN6_ext_9_conflict: ok=false forgedExportedAxioms=1
  why=conflicting exportedAxiomsExt entries for vn6ModPropext
VN6_ext_9b_ir_conflict: ok=false forgedExportedAxioms=1
  why=conflicting exportedAxiomsExt entries for vn6ModPropext
VN6_ext_9c_nonmod_omit: ok=false forgedExportedAxioms=1
  why=part-0 exportedAxiomsExt omits exported declaration vn6UsesPropext
VN6_ext_10_scc: hon=true/true/none splitOk=false
  tags=forgedExportedAxioms=1
  why=has no exportedAxiomsExt member carrying full SCC axioms
VN6_ext_11_scc_direct: ok=false forgedExportedAxioms=1
  why=mismatch for SccB.mkB: claimed=#[], expected=#[Quot.sound, propext]
VN6_ext_12_scc_step_u: ok=false forgedExportedAxioms=1
  why=mismatch for SccA.ctorIdx: claimed=#[]
VN6_ext_12_scc_step_w: ok=false forgedExportedAxioms=1
  why=mismatch for SccA.ctorIdx: claimed=#[Quot.sound]
VN6_ext_13_cycle_kind: thmRej=true safeDefRej=true indOk=true
VN6_natbitwise_1: ok=true replay=true tags=none
VN6_natbitwise_2: free=true prop=true both=true unexp=0
VN6_natbitwise_3: samples=(true,true,true)
VN6_live_demand_1: freeUnreachable=true xorReachable=true
VN6_live_demand_2: filterOk=true honestOk=true spuriousCaught=true
VN6_lean_parity_1: drop=#[Nat.add] keep=#[Nat.xor, Nat.add]
VN6_lean_parity_2: honest=(true,true,true)
VN6_lean_parity_3: spurious=nanodaNatXorPropextMismatch
VN6_lean_parity_4: other=forgedExportedAxioms
VN6_lean_parity_5: kernelOnly=nanodaNatXorPropextMismatch
  externalOnly=nanodaNatXorPropextMismatch
VN6_lean_parity_6: reasons=(true,true,true)
VN6_lean_parity_grid: n=192 F=3 P=3 B=3 U=15 X=96 E=72
PY_tags: exact=True pos=True neg=False
PY_tags_extracted: ['forgedQuotInfo', 'invalidUtf8Literal']
PY_tags_each: recognized=16/16 emittedByLean=16/16
PY_filter_targets: drop=['Nat.add'] keep=['Nat.xor', 'Nat.add']
PY_classify_1: free=axiom_free prop=propext_only
PY_classify_2: both=propext_and_quot_sound unexp=unexpected
PY_parity_honest_1: free=axiom_free/[]
PY_parity_honest_2: prop=propext_only/['Nat.xor']
PY_parity_honest_3: both=propext_and_quot_sound/True
PY_parity_spurious: rc=1 ['nanodaNatXorPropextMismatch']
PY_parity_other: rc=1 ['forgedExportedAxioms']
PY_parity_reachable_xor: kernelOnly=X externalOnly=X
PY_parity_reasons: (True, True, True)
PY_parity_bad_inputs: n=6 failClosed=6
PY_parity_grid: n=192 F=3 P=3 B=3 U=15 X=96 E=72
PY_parity_grid_equals_lean: True
PY_bin_vm2_untampered: ok=true
PY_bin_vm2_mpz_zerotop: ok=false rc=1
  tags=['malformedOleanRegion', 'oleanBinaryInvalid']
  why=invalid object (tag 250)
PY_bin_vm2_mpz_overlap: ok=false rc=1
  tags=['malformedOleanRegion', 'oleanBinaryInvalid']
  why=invalid object (tag 250)
PY_bin_vm2_scalar_arr_ok: ok=true
PY_bin_vu3_honest_control: ok=true
PY_bin_vu3_mdata_honest: ok=true
PY_bin_vu3_mdata_ofsyntax: ok=false rc=1
  tags=['invalidUtf8Literal', 'oleanBinaryInvalid']
  why=surrogate 3-byte UTF-8
PY_bin_vu3_tag245_entries: ok=false rc=1
  tags=['malformedOleanRegion', 'oleanBinaryInvalid']
  why=invalid object (tag 245)
PY_bin_vs5_mod_clean: ok=true
PY_bin_vm2_fwd_ptr: ok=false rc=1
  tags=['malformedOleanRegion', 'oleanBinaryInvalid']
  why=escapes the region
PY_bin_vs5_good_empty_delta: ok=true
PY_bin_vn6_natbitwise_live: ok=true
PY_grp_artifact_shape: n=3 rejected=3 bad=[]
  tags=['moduleProvenanceSpoofed', 'oleanBinaryInvalid']
PY_grp_header_layers: n=15 rejected=15 bad=[]
  tags=['oleanBinaryInvalid']
PY_grp_region_objects: n=15 rejected=15 bad=[]
  tags=['malformedOleanRegion', 'oleanBinaryInvalid']
PY_grp_vu3_strings: n=14 rejected=14 bad=[]
  tags=['invalidUtf8Literal', 'oleanBinaryInvalid']
PY_utf8_grid: n=32 ok=12 err=20
PY_utf8_grid_equals_lean: True
PY_checker_e2e: n=7 ok=7 bad=[]
tmp_clean=true
-/
#guard_msgs in
#eval runLiveAuditSuite

end Anneal.OleanQuotMdataUtf8AuditTests
