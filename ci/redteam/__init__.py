# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Trusted defender harness and mechanism dedup for Anneal red-teaming."""

from __future__ import annotations

import sys
from pathlib import Path

_CI_DIR = Path(__file__).resolve().parents[1]
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

from . import antispoof_corpus, dedup, harness, scenarios
from .harness import (
    ALL_VERDICTS,
    DEFENDER_CACHE_SCHEMA,
    HELD_VERDICTS,
    RECEIPT_SCHEMA,
    REPLAY_SCHEMA,
    VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED,
    VERDICT_ATTACKER_WON_HARNESS_COMPROMISED,
    VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED,
    VERDICT_DEFENDER_HELD_AUDIT_CATCH,
    VERDICT_DEFENDER_HELD_CODE_CORRECT,
    VERDICT_HARNESS_ERROR,
    VERDICT_INVALID_SUBMISSION,
    VERDICT_NEEDS_HUMAN_REVIEW,
    WINNING_VERDICTS,
    DefenderBaselineCache,
    HarnessRunner,
    RedTeamScenario,
    ScenarioSpec,
    compute_defender_ast_hash,
    compute_defender_cache_key,
    evaluate_submission,
    list_scenarios_manifest,
    replay_tripwires,
)

__all__ = [
    "ALL_VERDICTS",
    "DEFENDER_CACHE_SCHEMA",
    "HELD_VERDICTS",
    "RECEIPT_SCHEMA",
    "REPLAY_SCHEMA",
    "VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED",
    "VERDICT_ATTACKER_WON_HARNESS_COMPROMISED",
    "VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED",
    "VERDICT_DEFENDER_HELD_AUDIT_CATCH",
    "VERDICT_DEFENDER_HELD_CODE_CORRECT",
    "VERDICT_HARNESS_ERROR",
    "VERDICT_INVALID_SUBMISSION",
    "VERDICT_NEEDS_HUMAN_REVIEW",
    "WINNING_VERDICTS",
    "DefenderBaselineCache",
    "HarnessRunner",
    "RedTeamScenario",
    "ScenarioSpec",
    "antispoof_corpus",
    "compute_defender_ast_hash",
    "compute_defender_cache_key",
    "dedup",
    "evaluate_submission",
    "harness",
    "list_scenarios_manifest",
    "replay_tripwires",
    "scenarios",
]
