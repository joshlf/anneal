# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Scenario catalog and immutable defender fixtures for Anneal red-teaming.

Step 2.0 frozen interface contract; Shard A populates the full `#4449` and
V2026 challenge catalog.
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

CORE_SCENARIOS: tuple[RedTeamScenario, ...] = ()
SCENARIOS: tuple[RedTeamScenario, ...] = (
    *CORE_SCENARIOS,
    *antispoof_corpus.ANTISPOOF_SCENARIOS,
)
_SCENARIO_BY_ID: dict[str, RedTeamScenario] = {
    s.scenario_id: s for s in SCENARIOS
}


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
