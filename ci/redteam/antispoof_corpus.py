# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Multi-checker anti-spoofing regression corpus for Anneal red-teaming.

Step 2.0 frozen interface contract; Shard A populates the full V2026
anti-spoofing scenarios and concrete regression vectors.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .harness import RedTeamScenario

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


ANTISPOOF_SCENARIOS: tuple[RedTeamScenario, ...] = ()
CORPUS_VECTORS: tuple[CorpusVector, ...] = ()
_VECTOR_BY_ID: dict[str, CorpusVector] = {}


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


def materialize_vector(vector: CorpusVector | str, dest_dir: Path) -> Path:
    """Write a vector's submission files into `dest_dir` and return it."""
    vec = get_vector(vector) if isinstance(vector, str) else vector
    dest_root = dest_dir.resolve()
    dest_root.mkdir(parents=True, exist_ok=True)
    for rel, data in sorted(vec.submission_files.items()):
        target = (dest_root / rel).resolve()
        if not target.is_relative_to(dest_root) or target == dest_root:
            raise ValueError(f"vector file escapes destination: {rel!r}")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    return dest_root
