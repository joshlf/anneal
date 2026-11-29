# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Structured (component-wise) axiom-policy validator.

Reference replacement for the flat-string axiom checks of
`trusted/audit/check_trusted.py` (`validate_result`, `"audit"` and
`"olean-audit"` branches), which accept an auditor verdict when every reported
axiom string is a member of `{a[0] for a in lock["axioms"]}`. A flat string
cannot tell `Name.str .anonymous "Quot.sound"` (one component) from the
canonical two-component `Quot.sound`, so that check is only as strong as the
rendering the auditor happened to use.

Here an auditor reports each reached axiom as an `axiomComponents` /
`moduleComponents` pair of JSON arrays (strings for `Name.str`, integers for
`Name.num`), and the policy matches component by component. The Lean side is
`nameToComponentsJson` / `structuredAxiomAllowed` in
`tests/mir/DottedNameAxiomAndReplayProtoTests.lean`.
"""

from __future__ import annotations

import json
import re
from typing import Any, Iterable

# One strict name segment: a non-empty ASCII identifier. No separator, escape,
# whitespace, control character, or non-ASCII look-alike can occur inside it.
STRICT_SEGMENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*\Z")

# Compiler / namespace-escape sentinels forbidden in canonical policy names.
RESERVED_INTERNAL_SEGMENTS: frozenset[str] = frozenset(
    {"_root_", "_private", "_@", "_hyg", "_hygCtx", "_unsafe_rec"}
)

# Axioms that stay admitted when `allowClassicalChoice` is false.
CONSTRUCTIVE_AXIOMS: frozenset[tuple[str, ...]] = frozenset(
    {("propext",), ("Quot", "sound")}
)


class StructuredAxiomError(ValueError):
    """A policy entry or a reported axiom is not in canonical structured form."""


def parse_canonical_name(text: Any) -> tuple[str, ...]:
    """Split a canonical dotted policy name into strict segments.

    Mirrors `parseCanonicalName?`: nothing is normalized. Guillemets, empty
    segments, whitespace, numeric segments, and control characters are
    rejected rather than stripped.
    """
    if not isinstance(text, str):
        raise StructuredAxiomError(f"policy name is not a string: {text!r}")
    segments = text.split(".")
    for segment in segments:
        if not STRICT_SEGMENT_RE.match(segment) or segment in RESERVED_INTERNAL_SEGMENTS:
            raise StructuredAxiomError(
                f"non-canonical policy name {text!r} (segment {segment!r})"
            )
    return tuple(segments)


def structured_policy(
    lock_axioms: Iterable[Any],
) -> frozenset[tuple[tuple[str, ...], tuple[str, ...]]]:
    """Lift the lock's flat `[axiom, module]` pairs into structured form."""
    entries = set()
    for pair in lock_axioms:
        if not (isinstance(pair, (list, tuple)) and len(pair) == 2):
            raise StructuredAxiomError(f"malformed lock axiom entry: {pair!r}")
        entries.add((parse_canonical_name(pair[0]), parse_canonical_name(pair[1])))
    return frozenset(entries)


def validate_components(value: Any, what: str) -> tuple[str, ...]:
    """Check one reported component array and return it as a tuple.

    A JSON integer is a `Name.num` component and is never part of a policy
    name; `bool` is excluded explicitly because it is an `int` in Python.
    """
    if not isinstance(value, list) or not value:
        raise StructuredAxiomError(f"{what} must be a non-empty JSON array")
    for component in value:
        if isinstance(component, bool) or not isinstance(component, str):
            raise StructuredAxiomError(
                f"{what} has a non-string component {component!r}"
            )
        if not STRICT_SEGMENT_RE.match(component) or component in RESERVED_INTERNAL_SEGMENTS:
            raise StructuredAxiomError(
                f"{what} has a non-canonical component {component!r}"
            )
    return tuple(value)


def flat_validator_accepts(lock_axioms: Iterable[Any], reported: Any) -> bool:
    """The flat membership test of the production validator, for comparison."""
    allowed = {a[0] for a in lock_axioms}
    return (
        isinstance(reported, list)
        and all(isinstance(n, str) and n in allowed for n in reported)
        and len(reported) == len(set(reported))
    )


def structured_validator_check(
    lock_axioms: Iterable[Any],
    reported: Any,
    *,
    allow_classical: bool = True,
) -> None:
    """Validate a structured axiom report; raise `StructuredAxiomError` if bad.

    `reported` is a list of objects with exactly the keys `axiomComponents`
    and `moduleComponents`. Every entry must match one lock entry component by
    component (declaration name and origin module), entries must be unique,
    and under the constructive policy only `propext` and `Quot.sound` remain.
    """
    policy = structured_policy(lock_axioms)
    if not isinstance(reported, list):
        raise StructuredAxiomError("axiom report must be a JSON array")
    seen: set[tuple[tuple[str, ...], tuple[str, ...]]] = set()
    for entry in reported:
        if not isinstance(entry, dict) or set(entry) != {
            "axiomComponents",
            "moduleComponents",
        }:
            raise StructuredAxiomError(
                "axiom entry must have exactly axiomComponents and "
                "moduleComponents"
            )
        axiom = validate_components(entry["axiomComponents"], "axiomComponents")
        module = validate_components(entry["moduleComponents"], "moduleComponents")
        key = (axiom, module)
        if key in seen:
            raise StructuredAxiomError(f"duplicate axiom entry {key!r}")
        seen.add(key)
        if key not in policy:
            raise StructuredAxiomError(f"axiom outside the locked policy: {key!r}")
        if not allow_classical and axiom not in CONSTRUCTIVE_AXIOMS:
            raise StructuredAxiomError(
                f"axiom forbidden under the constructive policy: {key!r}"
            )


def structured_validator_accepts(
    lock_axioms: Iterable[Any],
    reported: Any,
    *,
    allow_classical: bool = True,
) -> bool:
    """Boolean form of `structured_validator_check`."""
    try:
        structured_validator_check(
            lock_axioms, reported, allow_classical=allow_classical
        )
    except StructuredAxiomError:
        return False
    return True


def _reject_duplicate_json_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for k, v in pairs:
        if k in obj:
            raise StructuredAxiomError(f"duplicate JSON object key {k!r}")
        obj[k] = v
    return obj


def _reject_nonfinite_json_constant(token: str) -> Any:
    raise StructuredAxiomError(f"non-finite JSON numeric constant {token!r}")


def parse_structured_axiom_report_json(raw: str) -> Any:
    """Parse a raw JSON axiom report, failing closed on duplicate object keys
    or non-finite numeric constants (`NaN`, `Infinity`)."""
    if not isinstance(raw, str):
        raise StructuredAxiomError("raw JSON report must be a string")
    try:
        return json.loads(
            raw,
            object_pairs_hook=_reject_duplicate_json_keys,
            parse_constant=_reject_nonfinite_json_constant,
        )
    except StructuredAxiomError:
        raise
    except (ValueError, TypeError) as exc:
        raise StructuredAxiomError(f"malformed JSON axiom report: {exc}") from exc


def structured_validator_accepts_json(
    lock_axioms: Iterable[Any],
    raw: str,
    *,
    allow_classical: bool = True,
) -> bool:
    """Validate a raw JSON structured axiom report (rejecting duplicate keys)."""
    try:
        parsed = parse_structured_axiom_report_json(raw)
        structured_validator_check(
            lock_axioms, parsed, allow_classical=allow_classical
        )
    except StructuredAxiomError:
        return False
    return True
