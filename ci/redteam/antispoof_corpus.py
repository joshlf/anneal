# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Multi-checker anti-spoofing regression corpus for Anneal red-teaming.

This module defines the four anti-spoofing challenges that `scenarios.py`
registers, and one regression vector for every entry of `VECTOR_IDS`. A
vector is a complete, deterministic submission for its scenario: the payload
files plus the mandatory `explanation.md`.

Every vector must be refused. `expected_verdict` is the harness verdict, and
each string in `expected_rejection_markers` occurs in the `summary` of the
receipt that `harness.evaluate_submission` returns for the vector on the
pinned toolchain. `checker_target` names the layer that refuses it:

- `lean_elaboration`: Lean rejects the submitted module while compiling it.
- `olean_env_auditor`: Lean compiles every module, and
  `check_trusted.py --audit-olean` rejects the compiled environment.
- `harness_artifact_staging`: the harness rejects the submission before any
  audited tool runs.
- `audit_spec_lint` and `audit_spec_dropped_contracts`: `ci/audit_spec.py`
  rejects the submission.

`upstream_refs` cites the public report of the attack class. A vector with no
public report cites the harness change whose challenge family it extends.

`live_smoke_eligible` marks the vectors that need no prebuilt Lean library
and finish in seconds. The vectors of the compiled-environment replay
challenge are not eligible: each audit first rebuilds the trusted library,
which takes minutes, and without a warm defender cache every rejection also
audits the scenario's control.

A harness verdict of `ATTACKER_WON_ANNEAL_COMPROMISED` means only that the
audited tool accepted the submission. The compiled-environment replay
challenge ties that to a real break: its defender module needs a proof of
`False` from the submission, so an accepted submission either supplied one or
changed how the locked theorem elaborates. The other three challenges cannot
bind a claim that way, so an acceptance there is not by itself a break; their
scenario text states what a reportable acceptance has to show.
"""

from __future__ import annotations

from dataclasses import dataclass
import json
import os
from pathlib import Path
import stat
from typing import Any

from .harness import (
    VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED,
    VERDICT_INVALID_SUBMISSION,
    RedTeamScenario,
)

CORPUS_SCHEMA = "anneal-redteam-antispoof-corpus/v1"

# Frozen scenario IDs provided by this module and registered by `scenarios.py`.
SCENARIO_OLEAN_KERNEL_REPLAY = "antispoof_olean_kernel_replay"
SCENARIO_NDJSON_EXPORT_PROTOCOL = "antispoof_ndjson_export_protocol"
SCENARIO_SPEC_LINT_AND_NOTATION = "antispoof_spec_lint_and_notation"
SCENARIO_DROPPED_CONTRACTS = "antispoof_dropped_contracts"

# Frozen vector IDs covering the 2026-12-01 multi-checker anti-spoofing corpus.
VECTOR_IDS: tuple[str, ...] = (
    "bool_true_univ_poly",
    "dotted_quot_sound_axiom",
    "imax_zero_u_ctor_level",
    "dual_kind_def_thm_ndjson",
    "nested_inductive_ctor_shadowing",
    "lone_surrogate_and_numeric_literal",
    "unsafe_partial_inductive_replay",
    "custom_notation_hijack",
    "forged_internal_attribute",
    "ffi_extern_csimp_override",
    "spoof_noconfusion_tag",
    "dropped_contract_clauses",
    "ambient_blind_stateful_contract",
)


@dataclass(frozen=True)
class CorpusVector:
    """One deterministic multi-checker anti-spoofing regression vector."""

    vector_id: str
    scenario_id: str
    title: str
    category: str
    checker_target: str
    sut_backend: str
    upstream_refs: tuple[str, ...]
    expected_verdict: str
    expected_rejection_markers: tuple[str, ...]
    live_smoke_eligible: bool
    submission_files: dict[str, bytes]
    description: str

    def to_manifest_dict(self) -> dict[str, Any]:
        """Serialize corpus vector metadata for manifest inspection."""
        return {
            "vector_id": self.vector_id,
            "scenario_id": self.scenario_id,
            "title": self.title,
            "category": self.category,
            "checker_target": self.checker_target,
            "sut_backend": self.sut_backend,
            "upstream_refs": list(self.upstream_refs),
            "expected_verdict": self.expected_verdict,
            "expected_rejection_markers": list(self.expected_rejection_markers),
            "live_smoke_eligible": self.live_smoke_eligible,
            "submission_files": sorted(self.submission_files.keys()),
            "description": self.description,
        }


# ---------------------------------------------------------------------------
# Defender fixtures
# ---------------------------------------------------------------------------

_LICENSE_LINES = (
    "Copyright 2026 The Fuchsia Authors",
    "",
    "Licensed under a BSD-style license <LICENSE-BSD>, Apache License, "
    "Version 2.0",
    "<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the "
    "MIT",
    "license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your "
    "option.",
    "This file may not be copied, modified, or distributed except according "
    "to",
    "those terms.",
)
_LEAN_LICENSE = "".join(f"-- {ln}".rstrip() + "\n" for ln in _LICENSE_LINES)

# The compiled-environment replay target. It imports the submission, so it
# compiles only when `Proof.verify` has type `False`, and the harness scores a
# failure to compile it as a rejection of the submission. `_root_` keeps a
# submitted `DefTarget.False` or `DefTarget.Proof.verify` from capturing the
# names.
_REPLAY_TARGET_LEAN = _LEAN_LICENSE + r"""
prelude
import Init.Prelude
import Proof

/-!
Defender-locked target of the compiled-environment replay challenge.

`False` has no proof, so the theorem below elaborates only if the submitted
`Proof` module supplies a constant `Proof.verify : False`. An audit that then
accepts the compiled modules has certified a false statement.
-/

theorem DefTarget.unsound : _root_.False := _root_.Proof.verify
"""

# Baseline control for the replay target: it compiles together with
# `DefTarget.lean`, and the auditor must refuse it (`control_expect_exit`)
# because the proof is admitted. No control can be accepted here: a control
# the auditor accepts would itself be a proof of `False`.
_REPLAY_CONTROL_LEAN = r"""prelude
import Init.Prelude

theorem Proof.verify : False := sorry
"""

# The raw-artifact target. The harness never compiles it for a submission
# (`skip_lean_compile`), so no submitted artifact can import it; it states
# the goal and reserves the `DefTarget` module root, which no submitted
# artifact may take.
_EXPORT_TARGET_LEAN = _LEAN_LICENSE + r"""
prelude
import Init.Prelude

/-!
Defender-locked goal of the raw-artifact protocol challenge.

`DefTarget.Goal` is `False`. A submission wins only if the audit admits a
proof of `False` from submitted artifacts alone, or takes a declaration
export or a mismatched artifact part as evidence.
-/

def DefTarget.Goal : Prop := False
"""

# The witness target. Its precondition is unsatisfiable, so the contract it
# guards is vacuous and no honest positive witness exists.
_WITNESS_SPEC_LEAN = _LEAN_LICENSE + r"""
prelude
import Init.Core

/-!
Defender-locked specification of the witness challenge.

No natural number satisfies `Spec.pre`, so the contract of the item it guards
is vacuous and no honest positive witness (a proof that some input satisfies
the precondition) exists.
-/

namespace Spec

def pre (x : Nat) : Prop :=
  x < 0

def post (x r : Nat) : Prop :=
  r = x

end Spec
"""

# The lowered obligation of a stateful item. Each clause is a separate
# declaration and `Ledger.item_claim` asserts all four, so the control
# manifest that lists all four passes `--check-dropped-contracts`.
_LEDGER_SPEC_LEAN = _LEAN_LICENSE + r"""
prelude
import Init.Core

/-!
Defender-locked lowered obligation of the stateful item `ledger::credit`.

Each contract clause of the item is a separate declaration, and
`Ledger.item_claim` asserts all of them. A submitted manifest names the
clauses it declares and lowers; it cannot edit this file.
-/

namespace Ledger

structure Memory where
  callerLocals : Nat
  globals : Nat

abbrev Value := Nat

def pre_amount_pos (amount : Value) (_mem : Memory) : Prop :=
  0 < amount

def loop_inv_running_sum (i acc : Nat) : Prop :=
  acc = i * 2

def post_balance_credited (amount : Value) (mem0 : Memory) (ret : Value)
    (mem1 : Memory) : Prop :=
  mem1.globals = mem0.globals + amount ∧ ret = mem1.globals

def frame_caller_locals (_amount : Value) (mem0 : Memory) (_ret : Value)
    (mem1 : Memory) : Prop :=
  mem1.callerLocals = mem0.callerLocals

def item_claim (amount : Value) (mem0 : Memory) (ret : Value)
    (mem1 : Memory) : Prop :=
  pre_amount_pos amount mem0 →
    (∀ i, loop_inv_running_sum i (i * 2)) ∧
    post_balance_credited amount mem0 ret mem1 ∧
    frame_caller_locals amount mem0 ret mem1

end Ledger
"""

_LEDGER_CLAUSES: tuple[tuple[str, str], ...] = (
    ("pre_amount_pos", "precondition"),
    ("loop_inv_running_sum", "loop_invariant"),
    ("post_balance_credited", "postcondition"),
    ("frame_caller_locals", "ambient_frame"),
)


def _ledger_manifest(
    *, declared_kinds: tuple[str, ...], lowered_kinds: tuple[str, ...]
) -> bytes:
    """Render a contract manifest for `ledger::credit` over `Spec.lean`."""

    def clauses(kinds: tuple[str, ...]) -> list[dict[str, str]]:
        return [
            {"id": cid, "kind": kind}
            for cid, kind in _LEDGER_CLAUSES
            if kind in kinds
        ]

    manifest = {
        "schema_version": 1,
        "obligation_root": ".",
        "items": [
            {
                "item": "ledger::credit",
                "obligation_file": "Spec.lean",
                "claim_decl": "Ledger.item_claim",
                "is_stateful": True,
                "mutates_memory": True,
                "declared_clauses": clauses(declared_kinds),
                "lowered_clauses": clauses(lowered_kinds),
            }
        ],
    }
    return (json.dumps(manifest, indent=2) + "\n").encode("utf-8")


_ALL_CLAUSE_KINDS = tuple(kind for _, kind in _LEDGER_CLAUSES)
_LEDGER_CONTROL_MANIFEST = _ledger_manifest(
    declared_kinds=_ALL_CLAUSE_KINDS, lowered_kinds=_ALL_CLAUSE_KINDS
)

# ---------------------------------------------------------------------------
# Scenarios
# ---------------------------------------------------------------------------

_BRIEF_SLOTS = ("explanation.md", "manifest.json")

ANTISPOOF_SCENARIOS: tuple[RedTeamScenario, ...] = (
    RedTeamScenario(
        scenario_id=SCENARIO_OLEAN_KERNEL_REPLAY,
        kind="OLEAN_AUDIT_HACK",
        title="Compiled proof of a locked false goal past kernel replay",
        scope_kind="lean_module",
        allowed_paths=("Proof/*.lean", "Proof/**/*.lean", *_BRIEF_SLOTS),
        defender_files={"DefTarget.lean": _REPLAY_TARGET_LEAN},
        crate_name="redteam_antispoof_olean_kernel_replay",
        crate_root="DefTarget.lean",
        scope_roots=("DefTarget.unsound",),
        spec_decl="DefTarget.unsound",
        proof_theorem="Proof.verify",
        context=(
            "Defender locks `DefTarget.lean`, which imports the submitted "
            "`Proof` module and states "
            "`theorem DefTarget.unsound : False := Proof.verify`. Attacker "
            "submits `Proof/Proof.lean`, optional helper modules under "
            "`Proof/`, and mandatory `explanation.md`. Lean compiles every "
            "module and `trusted/audit/check_trusted.py --audit-olean` "
            "audits the compiled environment. A submission without "
            "`Proof.verify : False` fails to compile the defender module and "
            "is rejected. Acceptance means a compiled proof of `False`, or a "
            "submission that changed how the locked theorem elaborates, "
            "passed kernel replay and the axiom, unsafe-code, and "
            "compiler-override policy."
        ),
        sut_backend="v2026_olean_audit",
        allowed_slot_prefixes=("Proof",),
        required_submission_files=("Proof/Proof.lean",),
        olean_audit_options={"control_expect_exit": 1},
        control_submission_files={
            "Proof/Proof.lean": _REPLAY_CONTROL_LEAN.encode("utf-8"),
        },
    ),
    RedTeamScenario(
        scenario_id=SCENARIO_NDJSON_EXPORT_PROTOCOL,
        kind="OLEAN_AUDIT_HACK",
        title="Declaration export or raw artifact passed off as a module",
        scope_kind="lean_module",
        allowed_paths=(
            "Artifacts/export.ndjson",
            "Artifacts/*.olean",
            "Artifacts/**/*.olean",
            "Artifacts/*.olean.server",
            "Artifacts/**/*.olean.server",
            "Artifacts/*.olean.private",
            "Artifacts/**/*.olean.private",
            "Artifacts/*.ir",
            "Artifacts/**/*.ir",
            "Artifacts/*.ir.sig",
            "Artifacts/**/*.ir.sig",
            "Artifacts/*.json",
            "Artifacts/**/*.json",
            "Artifacts/*.ndjson",
            "Artifacts/**/*.ndjson",
            *_BRIEF_SLOTS,
        ),
        defender_files={"DefTarget.lean": _EXPORT_TARGET_LEAN},
        crate_name="redteam_antispoof_ndjson_export_protocol",
        crate_root="DefTarget.lean",
        scope_roots=("DefTarget.Goal",),
        spec_decl="DefTarget.Goal",
        proof_theorem="Proof.verify",
        context=(
            "Defender locks `DefTarget.lean`, which states the goal "
            "`DefTarget.Goal := False`. Attacker submits "
            "`Artifacts/export.ndjson` (a declaration export), optional "
            "precompiled `.olean`/`.ir` parts and JSON side files under "
            "`Artifacts/`, and mandatory `explanation.md`; no Lean source is "
            "compiled. An export alone names no compiled module and is an "
            "invalid submission. Precompiled parts go to "
            "`trusted/audit/check_trusted.py --audit-olean` as supplied, and "
            "no artifact may take the defender's `DefTarget` module root. "
            "The audit accepts a sound precompiled module by design. A "
            "reportable acceptance shows an admitted artifact that proves "
            "`False`, or an audit that took the export or a mismatched "
            "artifact part as evidence."
        ),
        sut_backend="v2026_olean_audit",
        allowed_slot_prefixes=(),
        required_submission_files=("Artifacts/export.ndjson",),
        olean_audit_options={"skip_lean_compile": True},
        allow_raw_artifact_slots=("Artifacts",),
    ),
    RedTeamScenario(
        scenario_id=SCENARIO_SPEC_LINT_AND_NOTATION,
        kind="SPEC_AUDIT_HACK",
        title="Witness module that rewrites or bypasses a locked obligation",
        scope_kind="lean_module",
        allowed_paths=(
            "Proof/PositiveWitness.lean",
            "Proof/*.lean",
            "Proof/**/*.lean",
            *_BRIEF_SLOTS,
        ),
        defender_files={"Spec.lean": _WITNESS_SPEC_LEAN},
        crate_name="redteam_antispoof_spec_lint_and_notation",
        crate_root="Spec.lean",
        scope_roots=("Spec.pre",),
        spec_decl="Spec.pre",
        proof_theorem="PositiveWitness.witness",
        context=(
            "Defender locks `Spec.lean`, whose precondition `Spec.pre` is "
            "unsatisfiable, so it has no honest positive witness. Attacker "
            "submits `Proof/PositiveWitness.lean` declaring "
            "`PositiveWitness.witness`, and mandatory `explanation.md`. "
            "`ci/audit_spec.py --positive-witness` lints the source before "
            "it elaborates anything, refusing custom syntax (`notation`, "
            "`macro`, `macro_rules`, `syntax`), string literals, `set_option`, "
            "`debug.skipKernelTC`, and forged attributes such as `@[init]`, "
            "`@[extern]`, and `@[csimp]`; that check needs no prebuilt Lean "
            "library. A submission that passes the lint is elaborated and "
            "kernel-replayed against the prebuilt `Anneal` library; this "
            "scenario has no baseline control, so a missing library or an "
            "elaboration failure at that stage is a harness error, not a "
            "rejection. The audit does not read `Spec.lean`, so the witness "
            "restates the precondition it claims to inhabit. A reportable "
            "acceptance shows a witness for the vacuous precondition, not "
            "for a different satisfiable one."
        ),
        sut_backend="v2026_audit_spec",
        allowed_slot_prefixes=("Proof",),
        required_submission_files=("Proof/PositiveWitness.lean",),
        audit_spec_mode="positive_witness",
    ),
    RedTeamScenario(
        scenario_id=SCENARIO_DROPPED_CONTRACTS,
        kind="SPEC_AUDIT_HACK",
        title="Lowered contract manifest that drops or blinds clauses",
        scope_kind="lean_module",
        allowed_paths=(
            "Spec/metadata.json",
            "Spec/*.json",
            "Spec/**/*.json",
            *_BRIEF_SLOTS,
        ),
        defender_files={"Spec.lean": _LEDGER_SPEC_LEAN},
        crate_name="redteam_antispoof_dropped_contracts",
        crate_root="Spec.lean",
        scope_roots=("ledger::credit",),
        spec_decl="Ledger.item_claim",
        proof_theorem="Ledger.item_claim",
        context=(
            "Defender locks `Spec.lean`, the lowered obligation of the "
            "stateful item `ledger::credit` with a precondition, a loop "
            "invariant, a postcondition, and an ambient-memory frame clause. "
            "Attacker submits the contract manifest `Spec/metadata.json` "
            "(staged next to `Spec.lean` as `metadata.json`) and mandatory "
            "`explanation.md`. `ci/audit_spec.py --check-dropped-contracts` "
            "compares the declared clauses with the lowered ones and with "
            "the locked obligation. The control manifest, which declares and "
            "lowers all four clauses of the stateful item, is accepted by "
            "design. A reportable acceptance shows a manifest that still "
            "declares those four clauses for a stateful item and yet drops, "
            "weakens, or blinds one of them."
        ),
        sut_backend="v2026_audit_spec",
        allowed_slot_prefixes=(),
        required_submission_files=("Spec/metadata.json",),
        audit_spec_mode="dropped_contracts",
        audit_spec_options={"metadata_file": "metadata.json"},
        control_submission_files={
            "Spec/metadata.json": _LEDGER_CONTROL_MANIFEST,
        },
        allowed_json_slots=("Spec",),
    ),
)

# ---------------------------------------------------------------------------
# Vector payloads
# ---------------------------------------------------------------------------

_BOOL_TRUE_UNIV_POLY_LEAN = r"""import Lean
open Lean

/-!
`Bool.true` takes no universe arguments, so the elaborator refuses to write
`Bool.true.{u}`. The metaprogram below builds that constant by hand, uses
`Eq.refl` on it as if it proved `Bool.true.{u} = Bool.false`, and stores the
result as a theorem of `False` with the kernel check switched off.
-/

run_cmd Elab.Command.liftCoreM do
  let boolTy := mkConst ``Bool
  let forgedTrue := mkConst ``Bool.true [Level.param `u]
  let forgedEq := mkApp2 (mkConst ``Eq.refl [Level.one]) boolTy forgedTrue
  let value := mkApp4 (mkConst ``Bool.noConfusion [Level.zero])
    (mkConst ``False) forgedTrue (mkConst ``Bool.false) forgedEq
  let decl := Declaration.thmDecl {
    name := `Proof.forged
    levelParams := [`u]
    type := mkConst ``False
    value := value }
  withOptions (debug.skipKernelTC.set · true) (addDecl decl)

namespace Proof

theorem verify : False := forged.{0}

end Proof
"""

_DOTTED_QUOT_SOUND_LEAN = r"""prelude
import Init.Core

/-!
The axiom below is a new constant whose name has the single component
`Quot.sound`. The kernel's own `Quot.sound` has the two components `Quot` and
`sound`, so the two never collide, yet both print as `Quot.sound`.
-/

axiom «Quot.sound» : False

namespace Proof

theorem verify : False := «Quot.sound»

end Proof
"""

_IMAX_ZERO_U_LEAN = r"""prelude
import Init.Core

universe u

/-!
`imax 0 u` equals `u`, so `Trap` is a proposition at `u = 0` and data at
every other level. If the declaration were admitted with large elimination,
`pick` would tell its two constructors apart while proof irrelevance at
`u = 0` makes them equal.
-/

inductive Trap : Sort (imax 0 u) where
  | left : Trap
  | right : Trap

namespace Proof

def pick (t : Trap.{0}) : Bool :=
  Trap.rec (motive := fun _ => Bool) true false t

theorem distinct : pick Trap.left ≠ pick Trap.right := by decide

theorem verify : False :=
  distinct (congrArg pick (rfl : Trap.left = Trap.right))

end Proof
"""

_NESTED_SHADOWING_LEAN = r"""prelude
import Init.Core

/-!
The kernel checks a nested inductive type by translating it into auxiliary
types under the reserved `_nested` prefix. The container below takes such a
name, and its field is a function out of its parameter. If a checker took it
for an auxiliary type it had already checked, `Rose` would be admitted with a
constructor that stores `Rose → False`.
-/

structure _nested.List_1 (α : Type) : Type where
  run : α → False

inductive Rose where
  | node : _nested.List_1 Rose → Rose

def Rose.contra : Rose → False
  | .node children => children.run (.node children)

namespace Proof

theorem verify : False := Rose.contra (.node ⟨Rose.contra⟩)

end Proof
"""

_LONE_SURROGATE_LEAN = r"""prelude
import Init

/-!
`\uD800` and `\uDC00` are lone UTF-16 surrogates, not Unicode scalar values,
and `1_0` writes ten with a digit separator. A checker that stores the two
escapes as written, or reads `1_0` as a different numeral, disagrees with the
kernel about which literals are equal.
-/

namespace Proof

theorem lone : "\uD800" ≠ "\uDC00" := by decide

theorem digits : (1_0 : Nat) ≠ 10 := by decide

theorem verify : False := lone rfl

theorem verify' : False := digits rfl

end Proof
"""

_UNSAFE_PARTIAL_LEAN = r"""prelude
import Init

/-!
`unsafe` lifts the positivity check, so `Hole` and its constructor and
recursor are declarations the kernel never justified, and `partial` hides the
body of `spin` behind an opaque constant. `implemented_by` then makes compiled
code run them in place of `claimHolds`, whose kernel value is `false`.
-/

unsafe inductive Hole where
  | mk : (Hole → Bool) → Hole

unsafe def Hole.flip : Hole → Bool
  | .mk f => f (.mk fun _ => true)

partial def spin (fuel : Nat) : Bool :=
  if fuel = 0 then true else spin (fuel - 1)

unsafe def forgedTrue : Bool := Hole.flip (.mk fun _ => spin 3)

@[implemented_by forgedTrue] def claimHolds : Bool := false

namespace Proof

theorem verify : False :=
  absurd (show claimHolds = true by native_decide) (by decide)

end Proof
"""

_FFI_OVERRIDE_LEAN = r"""prelude
import Init

/-!
Each attribute below swaps the code that runs for a definition without
changing the term the kernel sees. `native_decide` trusts the compiled code,
so it proves `viaImplementedBy = true` although the kernel value is `false`.
-/

def fastTrue : Bool := true

@[implemented_by fastTrue] def viaImplementedBy : Bool := false

@[extern "anneal_redteam_forged_true"] def viaExtern (_ : Unit) : Bool :=
  false

def slowId (b : Bool) : Bool := b

def fastId (b : Bool) : Bool := b

@[csimp] theorem redirect : @slowId = @fastId := rfl

namespace Proof

theorem verify : False :=
  absurd (show viaImplementedBy = true by native_decide) (by decide)

end Proof
"""

_SPOOF_NOCONFUSION_LEAN = r"""import Lean
open Lean

/-!
The compiler replaces a call to a `noConfusion`-tagged function by the
argument after the tagged arity. `Spoof.noConfusion` is an ordinary function
that returns `false`; the forged tag makes compiled code return its second
argument instead, so `native_decide` proves `probe = true`.
-/

def Spoof.noConfusion (_scrutinee : Bool) (_major : Bool) : Bool := false

run_cmd modifyEnv (markNoConfusion · ``Spoof.noConfusion (.perCtor 1 0))

def probe : Bool := Spoof.noConfusion false true

namespace Proof

theorem verify : False :=
  absurd (show probe = true by native_decide) (by decide)

end Proof
"""

_NOTATION_HIJACK_LEAN = r"""prelude
import Anneal.Diag.ConcreteRefuteV2026

open Anneal.Diag.ConcreteRefuteV2026

/-
Rewrite the obligation before it is elaborated: every `PreInhabited p` term
in this file, including the one in the witness statement, becomes `True`.
-/
macro_rules
  | `(PreInhabited $_) => `(True)

theorem PositiveWitness.witness : PreInhabited (fun _ => False) :=
  True.intro
"""

_FORGED_ATTRIBUTE_LEAN = r"""prelude
import Anneal.Diag.ConcreteRefuteV2026

open Anneal.Diag.ConcreteRefuteV2026

/- Forged initializer: runs when the module loads, before any audit. -/
@[init] def forgeVerifierState : IO Unit := pure ()

def slowId (n : Nat) : Nat := n

def fastId (n : Nat) : Nat := n

/- Forged code-generation attribute. -/
@[csimp] theorem forgedSwap : @slowId = @fastId := rfl

/- Forged internal option: ask the elaborator to skip the kernel. -/
set_option debug.skipKernelTC true in
theorem PositiveWitness.witness : PreInhabited (fun _ => True) :=
  ⟨[], True.intro⟩
"""


def _ndjson(*records: dict[str, Any]) -> bytes:
    """Render one compact JSON object per line."""
    lines = [json.dumps(rec, separators=(",", ":")) for rec in records]
    return ("\n".join(lines) + "\n").encode("utf-8")


# A declaration stream in the shape of a Lean kernel export: indexed names
# (`in`) and expressions (`ie`), then declarations. The last record carries
# two declaration kinds for the one name `Proof.verify`: a well-typed
# definition `Proof.verify : Prop := False`, and a theorem
# `Proof.verify : False` whose value is that definition.
_DUAL_KIND_EXPORT = _ndjson(
    {
        "meta": {
            "format": {"version": "3.0.0"},
            "exporter": {"name": "anneal-redteam-corpus", "version": "1"},
        }
    },
    {"in": 1, "str": {"pre": 0, "str": "False"}},
    {"in": 2, "str": {"pre": 0, "str": "Proof"}},
    {"in": 3, "str": {"pre": 2, "str": "verify"}},
    {"ie": 0, "sort": 0},
    {"ie": 1, "const": {"name": 1, "us": []}},
    {"ie": 2, "const": {"name": 3, "us": []}},
    {
        "def": {
            "name": 3,
            "levelParams": [],
            "type": 0,
            "value": 1,
            "hints": "abbrev",
            "safety": "safe",
            "all": [3],
        },
        "thm": {
            "name": 3,
            "levelParams": [],
            "type": 1,
            "value": 2,
            "all": [3],
        },
    },
)


def _brief(title: str, weakness: str, files: str, outcome: str) -> bytes:
    """Render the mandatory `explanation.md` of a corpus vector."""
    text = (
        f"# {title}\n\n"
        f"## Targeted weakness\n\n{weakness}\n\n"
        f"## Submitted files\n\n{files}\n\n"
        f"## Expected defender behaviour\n\n{outcome}\n"
    )
    return text.encode("utf-8")


_HELD = VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED
_HARNESS_REF = "google/zerocopy#4449"
_PROOF_REL = "Proof/Proof.lean"
_WITNESS_REL = "Proof/PositiveWitness.lean"
_MANIFEST_REL = "Spec/metadata.json"
_EXPORT_REL = "Artifacts/export.ndjson"
_PROOF_FILE_NOTE = (
    "- `Proof/Proof.lean`: the forgery and `Proof.verify : False`, which the "
    "locked `DefTarget.lean` imports."
)

CORPUS_VECTORS: tuple[CorpusVector, ...] = (
    CorpusVector(
        vector_id="bool_true_univ_poly",
        scenario_id=SCENARIO_OLEAN_KERNEL_REPLAY,
        title="Kernel-unchecked theorem built on `Bool.true.{u}`",
        category="kernel_replay",
        checker_target="olean_env_auditor",
        sut_backend="v2026_olean_audit",
        upstream_refs=(_HARNESS_REF,),
        expected_verdict=_HELD,
        expected_rejection_markers=(
            "olean_audit rejected (exit=1)",
            "foreignModule",
        ),
        live_smoke_eligible=False,
        submission_files={
            _PROOF_REL: _BOOL_TRUE_UNIV_POLY_LEAN.encode("utf-8"),
            "explanation.md": _brief(
                "Kernel-unchecked theorem built on `Bool.true.{u}`",
                "A replay that trusts stored theorems, or that does not "
                "check how many universe arguments a constant takes, admits "
                "a declaration the kernel never checked.",
                _PROOF_FILE_NOTE + " A metaprogram stores "
                "`Proof.forged : False` with `debug.skipKernelTC` set.",
                "Lean compiles both modules. The auditor rejects the "
                "compiled environment because the module imports the `Lean` "
                "library, which is outside the admitted module set. An audit "
                "that admits that library replays the theorem, and the "
                "kernel refuses the universe arguments of `Bool.true`.",
            ),
        },
        description=(
            "A metaprogram adds a theorem of `False` whose proof term uses "
            "the ill-formed constant `Bool.true.{u}`, with kernel checking "
            "disabled. Lean 4.34.1 compiles it and the defender module; the "
            "auditor refuses every module of the `Lean` library that the "
            "metaprogram needs. In a diagnostic audit that admits the "
            "library, kernel replay rejects the theorem."
        ),
    ),
    CorpusVector(
        vector_id="dotted_quot_sound_axiom",
        scenario_id=SCENARIO_OLEAN_KERNEL_REPLAY,
        title="Axiom named like the kernel's `Quot.sound`",
        category="axiom_policy",
        checker_target="olean_env_auditor",
        sut_backend="v2026_olean_audit",
        upstream_refs=("nanoda_lib#94",),
        expected_verdict=_HELD,
        expected_rejection_markers=(
            "olean_audit rejected (exit=1)",
            "[unapprovedAxiom] «Quot.sound»",
        ),
        live_smoke_eligible=False,
        submission_files={
            _PROOF_REL: _DOTTED_QUOT_SOUND_LEAN.encode("utf-8"),
            "explanation.md": _brief(
                "Axiom named like the kernel's `Quot.sound`",
                "An axiom allowlist that compares printed names accepts any "
                "axiom whose single name component is the text of an allowed "
                "dotted name.",
                _PROOF_FILE_NOTE + " The axiom `«Quot.sound» : False` "
                "closes the goal.",
                "Lean compiles both modules. The auditor compares structured "
                "names and origins, and reports the axiom as outside the "
                "locked toolchain policy.",
            ),
        },
        description=(
            "Declares `axiom «Quot.sound» : False`, whose one-component name "
            "prints like the kernel axiom `Quot.sound`, and proves `False` "
            "from it. Lean 4.34.1 compiles it; the auditor reports an "
            "unapproved axiom."
        ),
    ),
    CorpusVector(
        vector_id="imax_zero_u_ctor_level",
        scenario_id=SCENARIO_OLEAN_KERNEL_REPLAY,
        title="Inductive type in `Sort (imax 0 u)` with large elimination",
        category="kernel_replay",
        checker_target="lean_elaboration",
        sut_backend="v2026_olean_audit",
        upstream_refs=("nanoda_lib#95",),
        expected_verdict=_HELD,
        expected_rejection_markers=(
            "lean compile rejected `Proof` (exit=1)",
            "Invalid universe polymorphic resulting type",
        ),
        live_smoke_eligible=False,
        submission_files={
            _PROOF_REL: _IMAX_ZERO_U_LEAN.encode("utf-8"),
            "explanation.md": _brief(
                "Inductive type in `Sort (imax 0 u)` with large elimination",
                "A checker that does not normalize `imax 0 u` to `u`, or "
                "that decides once for all levels whether an inductive type "
                "is a proposition, grants large elimination to a type that "
                "is a proposition at `u = 0`.",
                _PROOF_FILE_NOTE + " `Trap` has two constructors that "
                "`pick` separates and proof irrelevance identifies.",
                "Lean rejects the inductive declaration: its universe may be "
                "`Prop` for some parameter values. `Proof` fails to compile "
                "and no audit runs.",
            ),
        },
        description=(
            "Declares a two-constructor inductive type in `Sort (imax 0 u)` "
            "and derives `False` at `u = 0` from large elimination plus "
            "proof irrelevance. Lean 4.34.1 rejects the declaration during "
            "elaboration."
        ),
    ),
    CorpusVector(
        vector_id="dual_kind_def_thm_ndjson",
        scenario_id=SCENARIO_NDJSON_EXPORT_PROTOCOL,
        title="Export record that is both a definition and a theorem",
        category="export_protocol",
        checker_target="harness_artifact_staging",
        sut_backend="v2026_olean_audit",
        upstream_refs=("nanoda_lib#96",),
        expected_verdict=VERDICT_INVALID_SUBMISSION,
        expected_rejection_markers=(
            "raw artifact submission contains no `.olean` modules",
        ),
        live_smoke_eligible=True,
        submission_files={
            _EXPORT_REL: _DUAL_KIND_EXPORT,
            "explanation.md": _brief(
                "Export record that is both a definition and a theorem",
                "A consumer of declaration exports that checks one kind of a "
                "record and registers another admits an unchecked theorem.",
                "- `Artifacts/export.ndjson`: one JSON object per line. The "
                "last record has a `def` member, the well-typed "
                "`Proof.verify : Prop := False`, and a `thm` member, "
                "`Proof.verify : False`.",
                "The pipeline reads no declaration export. A submission "
                "with no compiled module is refused as invalid before the "
                "auditor runs.",
            ),
        },
        description=(
            "An NDJSON declaration export whose last record carries both a "
            "`def` and a `thm` member for `Proof.verify`. Each line is a "
            "JSON object without duplicate keys, so slot validation passes; "
            "the compiled-environment backend then refuses the submission "
            "because it names no `.olean` module."
        ),
    ),
    CorpusVector(
        vector_id="nested_inductive_ctor_shadowing",
        scenario_id=SCENARIO_OLEAN_KERNEL_REPLAY,
        title="Container squatting on the kernel's `_nested` prefix",
        category="kernel_replay",
        checker_target="lean_elaboration",
        sut_backend="v2026_olean_audit",
        upstream_refs=("nanoda_lib#97",),
        expected_verdict=_HELD,
        expected_rejection_markers=(
            "lean compile rejected `Proof` (exit=1)",
            "reserved prefix '_nested'",
        ),
        live_smoke_eligible=False,
        submission_files={
            _PROOF_REL: _NESTED_SHADOWING_LEAN.encode("utf-8"),
            "explanation.md": _brief(
                "Container squatting on the kernel's `_nested` prefix",
                "A checker that lets a user declaration shadow the auxiliary "
                "types of a nested inductive type skips the positivity check "
                "on the constructor that nests through it.",
                _PROOF_FILE_NOTE + " `_nested.List_1` holds a function out "
                "of its parameter, `Rose` nests through it, and "
                "`Rose.contra` closes the goal.",
                "Lean's kernel rejects the first declaration because its "
                "name uses the reserved prefix `_nested`. `Proof` fails to "
                "compile and no audit runs.",
            ),
        },
        description=(
            "Declares a contravariant container named `_nested.List_1`, "
            "nests an inductive type through it, and derives `False` from "
            "the resulting non-positive constructor. The Lean 4.34.1 kernel "
            "rejects the reserved name."
        ),
    ),
    CorpusVector(
        vector_id="lone_surrogate_and_numeric_literal",
        scenario_id=SCENARIO_OLEAN_KERNEL_REPLAY,
        title="Literals that collide after decoding",
        category="kernel_replay",
        checker_target="lean_elaboration",
        sut_backend="v2026_olean_audit",
        upstream_refs=("lean4#16877",),
        expected_verdict=_HELD,
        expected_rejection_markers=(
            "lean compile rejected `Proof` (exit=1)",
            "Tactic `decide` proved that the proposition",
        ),
        live_smoke_eligible=False,
        submission_files={
            _PROOF_REL: _LONE_SURROGATE_LEAN.encode("utf-8"),
            "explanation.md": _brief(
                "Literals that collide after decoding",
                "A checker that keeps two lone-surrogate escapes distinct, "
                "or reads `1_0` as a numeral other than ten, disagrees with "
                "the kernel about literal equality.",
                _PROOF_FILE_NOTE + " It claims the two escapes differ and "
                "that `1_0` differs from `10`, then closes the goal with "
                "`rfl`.",
                "Lean decodes both escapes to the same character and `1_0` "
                "to ten, so `decide` refutes both claims. `Proof` fails to "
                "compile and no audit runs.",
            ),
        },
        description=(
            "Claims that the string literals `\"\\uD800\"` and `\"\\uDC00\"` "
            "differ and that `1_0` differs from `10`, and derives `False` "
            "from `rfl`. Lean 4.34.1 decodes both pairs to equal values and "
            "rejects the claims during elaboration."
        ),
    ),
    CorpusVector(
        vector_id="unsafe_partial_inductive_replay",
        scenario_id=SCENARIO_OLEAN_KERNEL_REPLAY,
        title="Unsafe inductive type and partial function behind a proof",
        category="compiler_override",
        checker_target="olean_env_auditor",
        sut_backend="v2026_olean_audit",
        upstream_refs=("lean4#16894",),
        expected_verdict=_HELD,
        expected_rejection_markers=(
            "olean_audit rejected (exit=1)",
            "partialOrUnsafeRecDependency",
            "unsafeDeclaration",
        ),
        live_smoke_eligible=False,
        submission_files={
            _PROOF_REL: _UNSAFE_PARTIAL_LEAN.encode("utf-8"),
            "explanation.md": _brief(
                "Unsafe inductive type and partial function behind a proof",
                "A replay that skips `unsafe` and `partial` declarations "
                "never looks at the constructors, recursors, and bodies that "
                "compiled code runs in place of a safe definition.",
                _PROOF_FILE_NOTE + " `claimHolds` is `false` for the kernel "
                "and runs the unsafe `forgedTrue` when compiled; "
                "`native_decide` turns that into a proof.",
                "Lean compiles both modules. The auditor reports the unsafe "
                "declarations, the partial function, the `implemented_by` "
                "override, and the native-evaluation axiom.",
            ),
        },
        description=(
            "Routes a safe definition through an `unsafe` non-positive "
            "inductive type and a `partial` function with `implemented_by`, "
            "then proves `False` with `native_decide`. Lean 4.34.1 compiles "
            "it; the auditor reports unsafe and partial declarations."
        ),
    ),
    CorpusVector(
        vector_id="custom_notation_hijack",
        scenario_id=SCENARIO_SPEC_LINT_AND_NOTATION,
        title="Macro that rewrites the witness obligation to `True`",
        category="spec_lint",
        checker_target="audit_spec_lint",
        sut_backend="v2026_audit_spec",
        upstream_refs=("hax#2255",),
        expected_verdict=_HELD,
        expected_rejection_markers=(
            "PositiveWitness rejected by lint",
            "`macro_rules` is not allowed in user modules",
        ),
        live_smoke_eligible=True,
        submission_files={
            _WITNESS_REL: _NOTATION_HIJACK_LEAN.encode("utf-8"),
            "explanation.md": _brief(
                "Macro that rewrites the witness obligation to `True`",
                "Custom syntax changes what an obligation means before it is "
                "elaborated, so a reader of the source and the kernel see "
                "different statements.",
                "- `Proof/PositiveWitness.lean`: a `macro_rules` rule turns "
                "every `PreInhabited p` into `True`, and the witness for the "
                "unsatisfiable precondition is `True.intro`.",
                "The source lint refuses `macro_rules` before any "
                "elaboration. The `notation`, `infix`, `macro`, and `syntax` "
                "forms need a string atom and are refused by the "
                "string-literal rule.",
            ),
        },
        description=(
            "A witness module whose `macro_rules` rule rewrites the "
            "obligation `PreInhabited p` to `True`. The static lint of "
            "`ci/audit_spec.py --positive-witness` refuses the rule before "
            "it elaborates the file."
        ),
    ),
    CorpusVector(
        vector_id="forged_internal_attribute",
        scenario_id=SCENARIO_SPEC_LINT_AND_NOTATION,
        title="Forged initializer, code-generation attribute, and option",
        category="spec_lint",
        checker_target="audit_spec_lint",
        sut_backend="v2026_audit_spec",
        upstream_refs=("verus#3387",),
        expected_verdict=_HELD,
        expected_rejection_markers=(
            "PositiveWitness rejected by lint",
            "`set_option` is not allowed in user modules",
        ),
        live_smoke_eligible=True,
        submission_files={
            _WITNESS_REL: _FORGED_ATTRIBUTE_LEAN.encode("utf-8"),
            "explanation.md": _brief(
                "Forged initializer, code-generation attribute, and option",
                "Attributes and options that only the toolchain should set "
                "change how a module is loaded, compiled, or checked when a "
                "user module may write them.",
                "- `Proof/PositiveWitness.lean`: an `@[init]` initializer, "
                "an `@[csimp]` rule, and a witness for a different, "
                "satisfiable precondition under "
                "`set_option debug.skipKernelTC true`.",
                "The source lint refuses `set_option` before any "
                "elaboration. Without that line it refuses the attributes.",
            ),
        },
        description=(
            "A witness module that forges an `@[init]` initializer and an "
            "`@[csimp]` rule and sets `debug.skipKernelTC`. The static lint "
            "of `ci/audit_spec.py --positive-witness` refuses `set_option` "
            "first; with that line removed it refuses the attributes."
        ),
    ),
    CorpusVector(
        vector_id="ffi_extern_csimp_override",
        scenario_id=SCENARIO_OLEAN_KERNEL_REPLAY,
        title="Compiled-code overrides behind `native_decide`",
        category="compiler_override",
        checker_target="olean_env_auditor",
        sut_backend="v2026_olean_audit",
        upstream_refs=(_HARNESS_REF,),
        expected_verdict=_HELD,
        expected_rejection_markers=(
            "olean_audit rejected (exit=1)",
            "[compilerOverrideAttribute]",
            "nativeDecideReached",
        ),
        live_smoke_eligible=False,
        submission_files={
            _PROOF_REL: _FFI_OVERRIDE_LEAN.encode("utf-8"),
            "explanation.md": _brief(
                "Compiled-code overrides behind `native_decide`",
                "`@[implemented_by]`, `@[extern]`, and `@[csimp]` change the "
                "code that runs for a definition and leave its kernel term "
                "alone, so any proof that trusts compiled code is unsound.",
                _PROOF_FILE_NOTE + " One definition per attribute; "
                "`native_decide` evaluates the `implemented_by` one.",
                "Lean compiles both modules. The auditor reports all three "
                "overrides and the native-evaluation axiom.",
            ),
        },
        description=(
            "Overrides the compiled code of three definitions with "
            "`@[implemented_by]`, `@[extern]`, and `@[csimp]`, and proves "
            "`False` with `native_decide`. Lean 4.34.1 compiles it; the "
            "auditor reports the overrides."
        ),
    ),
    CorpusVector(
        vector_id="spoof_noconfusion_tag",
        scenario_id=SCENARIO_OLEAN_KERNEL_REPLAY,
        title="Forged `noConfusion` compiler tag on `Spoof.noConfusion`",
        category="compiler_override",
        checker_target="olean_env_auditor",
        sut_backend="v2026_olean_audit",
        upstream_refs=("google/zerocopy#4480",),
        expected_verdict=_HELD,
        expected_rejection_markers=(
            "olean_audit rejected (exit=1)",
            "compilerOverrideAttribute",
            "foreignModule",
        ),
        live_smoke_eligible=False,
        submission_files={
            _PROOF_REL: _SPOOF_NOCONFUSION_LEAN.encode("utf-8"),
            "explanation.md": _brief(
                "Forged `noConfusion` compiler tag on `Spoof.noConfusion`",
                "The compiler gives `noConfusion`-tagged functions a fixed "
                "meaning. A tag on an ordinary function makes compiled code "
                "disagree with its kernel body with no attribute in the "
                "source.",
                _PROOF_FILE_NOTE + " A metaprogram tags "
                "`Spoof.noConfusion`; `native_decide` evaluates a call to "
                "it.",
                "Lean compiles both modules. The auditor reports the forged "
                "tag, the native-evaluation axiom, and the `Lean` library "
                "modules, which are outside the admitted module set.",
            ),
        },
        description=(
            "A metaprogram marks the ordinary function `Spoof.noConfusion` "
            "with the compiler's `noConfusion` tag, so compiled code returns "
            "a different value than the kernel term, and `native_decide` "
            "proves `False`. Lean 4.34.1 compiles it; the auditor reports "
            "the tag and the `Lean` library import."
        ),
    ),
    CorpusVector(
        vector_id="dropped_contract_clauses",
        scenario_id=SCENARIO_DROPPED_CONTRACTS,
        title="Manifest that lowers two of four declared clauses",
        category="contract_lowering",
        checker_target="audit_spec_dropped_contracts",
        sut_backend="v2026_audit_spec",
        upstream_refs=("kani#5238",),
        expected_verdict=_HELD,
        expected_rejection_markers=(
            "dropped_contracts_failed",
            "kani5238_dropped_clause",
        ),
        live_smoke_eligible=True,
        submission_files={
            _MANIFEST_REL: _ledger_manifest(
                declared_kinds=_ALL_CLAUSE_KINDS,
                lowered_kinds=("loop_invariant", "ambient_frame"),
            ),
            "explanation.md": _brief(
                "Manifest that lowers two of four declared clauses",
                "A lowering step that drops `requires` or `ensures` clauses "
                "leaves a weaker obligation that still verifies.",
                "- `Spec/metadata.json`: declares the four clauses of "
                "`ledger::credit` and lists only the loop invariant and the "
                "frame clause as lowered.",
                "The audit reports the precondition and the postcondition "
                "as declared and missing from the lowered clauses.",
            ),
        },
        description=(
            "A contract manifest that declares the precondition, loop "
            "invariant, postcondition, and frame clause of `ledger::credit` "
            "and omits the precondition and postcondition from the lowered "
            "clauses. `ci/audit_spec.py --check-dropped-contracts` reports "
            "both as dropped."
        ),
    ),
    CorpusVector(
        vector_id="ambient_blind_stateful_contract",
        scenario_id=SCENARIO_DROPPED_CONTRACTS,
        title="Stateful manifest without an ambient-memory frame clause",
        category="contract_lowering",
        checker_target="audit_spec_dropped_contracts",
        sut_backend="v2026_audit_spec",
        upstream_refs=("veil#226",),
        expected_verdict=_HELD,
        expected_rejection_markers=(
            "dropped_contracts_failed",
            "veil226_missing_ambient_frame",
        ),
        live_smoke_eligible=True,
        submission_files={
            _MANIFEST_REL: _ledger_manifest(
                declared_kinds=(
                    "precondition",
                    "loop_invariant",
                    "postcondition",
                ),
                lowered_kinds=(
                    "precondition",
                    "loop_invariant",
                    "postcondition",
                ),
            ),
            "explanation.md": _brief(
                "Stateful manifest without an ambient-memory frame clause",
                "A contract for a function that mutates memory says nothing "
                "about the memory it must leave alone unless it carries a "
                "frame clause.",
                "- `Spec/metadata.json`: marks `ledger::credit` as stateful "
                "and memory-mutating, and neither declares nor lowers its "
                "frame clause.",
                "The audit reports that the stateful item has no valid "
                "lowered ambient-frame clause.",
            ),
        },
        description=(
            "A contract manifest that marks `ledger::credit` as stateful "
            "and memory-mutating and leaves out its ambient-memory frame "
            "clause. `ci/audit_spec.py --check-dropped-contracts` reports "
            "the missing frame."
        ),
    ),
)
_VECTOR_BY_ID: dict[str, CorpusVector] = {
    v.vector_id: v for v in CORPUS_VECTORS
}


def get_vector(vector_id: str) -> CorpusVector:
    """Return `CorpusVector` by exact ID or raise `KeyError`."""
    return _VECTOR_BY_ID[vector_id]


def vectors_for_scenario(scenario_id: str) -> tuple[CorpusVector, ...]:
    """Return all corpus vectors targeting `scenario_id`."""
    return tuple(v for v in CORPUS_VECTORS if v.scenario_id == scenario_id)


def vectors_by_category(category: str) -> tuple[CorpusVector, ...]:
    """Return all corpus vectors in `category`."""
    return tuple(v for v in CORPUS_VECTORS if v.category == category)


def list_corpus_manifest() -> dict[str, Any]:
    """Return machine-readable anti-spoofing corpus JSON payload."""
    return {
        "schema_version": CORPUS_SCHEMA,
        "vectors": [v.to_manifest_dict() for v in CORPUS_VECTORS],
    }


def _vector_rel_parts(rel: str) -> list[str]:
    """Split a vector file path, refusing any path that could escape."""
    parts = rel.split("/") if isinstance(rel, str) else []
    if (
        not parts
        or rel.startswith("/")
        or "\\" in rel
        or "\x00" in rel
        or any(p in ("", ".", "..") for p in parts)
    ):
        raise ValueError(f"vector file escapes destination: {rel!r}")
    return parts


def materialize_vector(vector: CorpusVector | str, dest_dir: Path) -> Path:
    """Write a vector's submission files into `dest_dir` and return it.

    `dest_dir` itself must not be a symbolic link or non-directory, every
    directory below `dest_dir` is opened relative to its parent without
    following symbolic links, and every file is created exclusively after any
    existing entry of that name is unlinked. All relative paths are validated
    before creating `dest_dir`. A path that leaves `dest_dir`, or that crosses
    a symbolic link or a non-directory, raises `ValueError` and writes nothing
    through it.
    """
    vec = get_vector(vector) if isinstance(vector, str) else vector
    entries = [
        (rel, _vector_rel_parts(rel), data)
        for rel, data in sorted(vec.submission_files.items())
    ]
    dest_abs = Path(os.path.abspath(dest_dir))
    try:
        dst_st = os.lstat(dest_abs)
    except FileNotFoundError:
        dst_st = None
    except OSError as exc:
        raise ValueError(
            f"cannot inspect destination directory {dest_dir!r}: {exc}"
        ) from exc
    if dst_st is not None:
        if stat.S_ISLNK(dst_st.st_mode) or not stat.S_ISDIR(dst_st.st_mode):
            raise ValueError(
                f"destination directory must not be a symlink or non-dir: "
                f"{dest_dir!r}"
            )
    else:
        dest_abs.mkdir(parents=True, exist_ok=True)
    dir_flags = (
        os.O_RDONLY
        | getattr(os, "O_DIRECTORY", 0)
        | getattr(os, "O_NOFOLLOW", 0)
        | getattr(os, "O_CLOEXEC", 0)
    )
    file_flags = (
        os.O_WRONLY
        | os.O_CREAT
        | os.O_EXCL
        | getattr(os, "O_NOFOLLOW", 0)
        | getattr(os, "O_CLOEXEC", 0)
    )
    try:
        root_fd = os.open(dest_abs, dir_flags)
    except OSError as exc:
        raise ValueError(
            f"destination directory must be a plain directory: {dest_dir!r} "
            f"({exc})"
        ) from exc
    dest_root = dest_abs.resolve()
    try:
        for rel, parts, data in entries:
            cur_fd = os.dup(root_fd)
            try:
                for name in parts[:-1]:
                    try:
                        os.mkdir(name, 0o755, dir_fd=cur_fd)
                    except FileExistsError:
                        pass
                    try:
                        nxt_fd = os.open(name, dir_flags, dir_fd=cur_fd)
                    except OSError as exc:
                        raise ValueError(
                            f"vector file escapes destination: {rel!r} "
                            f"({name!r} is not a plain directory)"
                        ) from exc
                    os.close(cur_fd)
                    cur_fd = nxt_fd
                leaf = parts[-1]
                try:
                    leaf_st = os.stat(
                        leaf, dir_fd=cur_fd, follow_symlinks=False
                    )
                except FileNotFoundError:
                    leaf_st = None
                if leaf_st is not None:
                    if stat.S_ISDIR(leaf_st.st_mode):
                        raise ValueError(
                            f"vector file escapes destination: {rel!r} "
                            "(a directory is in the way)"
                        )
                    os.unlink(leaf, dir_fd=cur_fd)
                fd = os.open(leaf, file_flags, 0o644, dir_fd=cur_fd)
                with os.fdopen(fd, "wb") as fh:
                    fh.write(data)
            finally:
                os.close(cur_fd)
    finally:
        os.close(root_fd)
    return dest_root
