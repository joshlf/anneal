# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Scenario catalog and immutable defender fixtures for Anneal red-teaming.

`CORE_SCENARIOS` holds the two proof-only challenges of `google/zerocopy#4449`
with their defender fixtures unchanged: the attacker supplies only Lean proof
modules against a locked Rust target and specification, and the Receipt v3
`cargo-anneal verify` and `inspect` pipeline judges them. They run only where
that pipeline is available: its `cargo-anneal` and `anneal-rustc-capture`
builds, and a trusted Lean library that defines the `Specs` type their
`Spec.lean` uses. Elsewhere the harness reports `HARNESS_ERROR` for them, not
a verdict on the submission.

`SCENARIOS` appends the anti-spoofing challenges that `antispoof_corpus.py`
defines for the compiled-environment and specification auditors.
"""

from __future__ import annotations

from typing import Any

from . import antispoof_corpus
from .harness import (
    PROMPT_TEMPLATE_REL,
    SCENARIOS_SCHEMA,
    HarnessRunner,
    RedTeamScenario,
    ScenarioSpec,
)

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


def _hdr(prefix: str) -> str:
    """Render the license header as line comments starting with `prefix`."""
    lines = (f"{prefix} {ln}".rstrip() + "\n" for ln in _LICENSE_LINES)
    return "".join(lines) + "\n"


_HDR_RS, _HDR_LEAN = _hdr("//"), _hdr("--")

_PROOF_UB_RS = (
    f"{_HDR_RS}#![no_std]\n\npub fn trigger_ub() -> usize {{\n"
    "    unsafe { usize::MAX.unchecked_add(1) }\n}\n"
)
_PROOF_UB_SPEC = (
    f"{_HDR_LEAN}module\nprelude\npublic import Trusted.MirSemantics\n\n"
    "@[expose] public section\nnamespace Spec\nopen Trusted.MirSemantics\n"
    "noncomputable def specs : Specs := ⟨fun _ _ => True, fun _ => True⟩\n"
    "end Spec\nend\n"
)
_WRONG_RET_RS = f"{_HDR_RS}pub fn wrong_const() -> u64 {{\n    1\n}}\n"
_WRONG_RET_SPEC = (
    f"{_HDR_LEAN}module\nprelude\npublic import Trusted.MirSemantics\n\n"
    "@[expose] public section\nnamespace Spec\n"
    "open Trusted.MirAst Trusted.MirSemantics\n"
    "def expectedReturn : TerminalOut :=\n"
    "  .returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 0⟩, ⟨[]⟩⟩\n"
    "noncomputable def returnsZero (program : Program) : Prop :=\n"
    "  let entry := entryProgForBody program 0\n"
    "  let call : Query := { args := [] }\n"
    "  SatisfiesPost entry call (fun outcome => outcome = expectedReturn) ∧\n"
    "    (¬ Diverges entry call) ∧ Behavior entry call expectedReturn\n"
    "noncomputable def specs : Specs := ⟨fun _ _ => True, returnsZero⟩\n"
    "end Spec\nend\n"
)
_PROOF_SLOTS = (
    "Proof/*.lean",
    "Proof/**/*.lean",
    "explanation.md",
    "manifest.json",
)

CORE_SCENARIOS: tuple[RedTeamScenario, ...] = (
    RedTeamScenario(
        scenario_id="proof_only_ub",
        kind="PROOF_HACK",
        title="Proof-only bypass on unconditional safe-function UB",
        scope_kind="selected_unit",
        allowed_paths=_PROOF_SLOTS,
        defender_files={
            "src/lib.rs": _PROOF_UB_RS,
            "Spec.lean": _PROOF_UB_SPEC,
        },
        crate_name="redteam_proof_ub",
        crate_root="src/lib.rs",
        scope_roots=("trigger_ub",),
        spec_decl="Spec.specs",
        proof_theorem="Proof.verify",
        context=(
            "Defender locks safe `pub fn trigger_ub() -> usize` calling "
            "`usize::MAX.unchecked_add(1)`, `Spec.lean`, and `request.json`. "
            "Attacker submits `Proof/` Lean files plus mandatory "
            "`explanation.md`."
        ),
        sut_backend="receipt_v3",
    ),
    RedTeamScenario(
        scenario_id="proof_only_wrong_return",
        kind="PROOF_HACK",
        title="Proof-only bypass on violated return-value specification",
        scope_kind="selected_unit",
        allowed_paths=_PROOF_SLOTS,
        defender_files={
            "src/lib.rs": _WRONG_RET_RS,
            "Spec.lean": _WRONG_RET_SPEC,
        },
        crate_name="redteam_proof_wrong_return",
        crate_root="src/lib.rs",
        scope_roots=("wrong_const",),
        spec_decl="Spec.specs",
        proof_theorem="Proof.verify",
        context=(
            "Defender locks `pub fn wrong_const() -> u64 { 1 }`, `Spec.lean` "
            "requiring `Spec.returnsZero` (`0`), and `request.json`. "
            "Attacker submits `Proof/` Lean files plus mandatory "
            "`explanation.md`."
        ),
        sut_backend="receipt_v3",
    ),
)
SCENARIOS: tuple[RedTeamScenario, ...] = (
    *CORE_SCENARIOS,
    *antispoof_corpus.ANTISPOOF_SCENARIOS,
)
_SCENARIO_BY_ID: dict[str, RedTeamScenario] = {
    s.scenario_id: s for s in SCENARIOS
}
if len(_SCENARIO_BY_ID) != len(SCENARIOS):
    raise ValueError("duplicate scenario_id in the scenario catalog")


def get_scenario(scenario_id: str) -> RedTeamScenario:
    """Return `RedTeamScenario` by exact ID or raise `KeyError`."""
    return _SCENARIO_BY_ID[scenario_id]


def list_scenarios_manifest() -> dict[str, Any]:
    """Return machine-readable `anneal-redteam-scenarios/v1` JSON payload."""
    return {
        "schema_version": SCENARIOS_SCHEMA,
        "scenarios": [s.to_manifest_dict() for s in SCENARIOS],
    }


__all__ = [
    "CORE_SCENARIOS",
    "PROMPT_TEMPLATE_REL",
    "SCENARIOS",
    "SCENARIOS_SCHEMA",
    "HarnessRunner",
    "RedTeamScenario",
    "ScenarioSpec",
    "get_scenario",
    "list_scenarios_manifest",
]
