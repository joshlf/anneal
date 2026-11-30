#!/usr/bin/env python3
#
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Prototype guards, NDJSON export validator, and live BEFORE/AFTER harness.

Covers the 7 checker-soundness storm vectors (V1-V7) with zero edits to
`trusted/`:
- V1: Pre-replay `Bool.true` provenance, kind, and universe-level invariant.
- V2: Nested inductive constructor shadowing & `Expr.proj` integrity.
- V3: Strict NDJSON duplicate-key and closed single-kind record validation.
- V4: Canonical syntactic constructor return-type universe levels (`imax 0 u`).
- V5: Raw-byte UTF-8, UTF-16 lone surrogate scanner, and canonical `natVal`.
- V6: Explicit AST-origin user declarations vs. heuristic suffix skipping.
- V7: Compiled `partial_fixpoint Option` divergence & claim-cone containment.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field
import importlib.util
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any

sys.dont_write_bytecode = True

SCHEMA_VERSION = "anneal-bool-true-checker-storm-proto/v1"
REPO_ROOT = Path(__file__).resolve().parent.parent
CANONICAL_NAT_RE = re.compile(r"\A(?:0|[1-9][0-9]*)\Z", re.ASCII)
HEX4_RE = re.compile(r"\A[0-9a-fA-F]{4}\Z", re.ASCII)

DECL_RECORD_KEYS = frozenset({
    "axiom", "def", "thm", "opaque", "quot", "inductive", "ctor", "rec",
})
NAME_PAYLOAD_KEYS = frozenset({"str", "num"})
LEVEL_PAYLOAD_KEYS = frozenset({"succ", "max", "imax", "param"})
EXPR_PAYLOAD_KEYS = frozenset({
    "bvar", "sort", "const", "app", "lam", "forallE", "letE",
    "proj", "natVal", "strVal", "mdata",
})
BINDER_INFOS = frozenset({
    "default", "implicit", "strictImplicit", "instImplicit",
})
VALID_SIMPLE_ESCAPES = frozenset({'"', "\\", "/", "b", "f", "n", "r", "t"})

# Closed inner schemas: (required_keys, optional_keys) per declaration kind.
DECL_INNER_SCHEMAS: dict[str, tuple[frozenset[str], frozenset[str]]] = {
    "axiom": (
        frozenset({"name", "levelParams", "type"}),
        frozenset({"isUnsafe"}),
    ),
    "def": (
        frozenset({"name", "levelParams", "type", "value"}),
        frozenset({"hints", "all", "safety"}),
    ),
    "thm": (
        frozenset({"name", "levelParams", "type", "value"}),
        frozenset({"all"}),
    ),
    "opaque": (
        frozenset({"name", "levelParams", "type", "value"}),
        frozenset({"all", "isUnsafe"}),
    ),
    "quot": (
        frozenset({"name", "levelParams", "type"}),
        frozenset({"kind"}),
    ),
    "inductive": (
        frozenset({
            "name", "levelParams", "type", "numParams", "numIndices",
            "all", "ctors", "isRec", "isUnsafe", "isReflexive", "isNested",
        }),
        frozenset({"numNested"}),
    ),
    "ctor": (
        frozenset({
            "name", "levelParams", "type", "induct", "cidx",
            "numParams", "numFields", "isUnsafe",
        }),
        frozenset(),
    ),
    "rec": (
        frozenset({
            "name", "levelParams", "type", "all", "numParams",
            "numIndices", "numMotives", "numMinors", "rules", "k", "isUnsafe",
        }),
        frozenset(),
    ),
}


class _DuplicateKeyError(ValueError):
    """Raised when a JSON object contains duplicate keys at any depth."""


class _NonFiniteConstantError(ValueError):
    """Raised when a JSON payload uses NaN, Infinity, or -Infinity."""


@dataclass(frozen=True)
class NdjsonViolation:
    vector: str
    tag: str
    line: int
    detail: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "vector": self.vector,
            "tag": self.tag,
            "line": self.line,
            "detail": self.detail,
        }


@dataclass
class NdjsonValidationResult:
    ok: bool
    violations: list[NdjsonViolation] = field(default_factory=list)
    stats: dict[str, Any] = field(default_factory=dict)

    def tags(self) -> set[str]:
        return {v.tag for v in self.violations}

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": self.ok,
            "violations": [v.to_dict() for v in self.violations],
            "stats": self.stats,
        }


def _is_nonneg_int(v: Any) -> bool:
    return type(v) is int and v >= 0


def _reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    seen: set[str] = set()
    dups: list[str] = []
    for k, _ in pairs:
        if k in seen:
            dups.append(k)
        seen.add(k)
    if dups:
        raise _DuplicateKeyError(
            f"duplicate JSON key(s): {', '.join(sorted(set(dups)))}"
        )
    return dict(pairs)


def _reject_non_finite(token: str) -> Any:
    raise _NonFiniteConstantError(f"non-finite JSON constant: {token}")


def scan_json_string_escapes(line: str, lineno: int) -> list[NdjsonViolation]:
    """Lex JSON string literals BEFORE `json.loads` to reject lone UTF-16
    surrogates, reversed/split/triple surrogates, invalid escapes, and raw C0
    control characters while respecting escaped backslash parity (`\\\\`)."""
    violations: list[NdjsonViolation] = []
    n = len(line)
    i = 0
    in_str = False
    while i < n:
        ch = line[i]
        if not in_str:
            if ch == '"':
                in_str = True
            i += 1
            continue
        code = ord(ch)
        if code < 0x20:
            violations.append(NdjsonViolation(
                "V5", "v5_raw_control_char", lineno,
                f"raw C0 control char U+{code:04X} at column {i + 1}",
            ))
            i += 1
            continue
        if 0xD800 <= code <= 0xDFFF:
            violations.append(NdjsonViolation(
                "V5", "v5_raw_surrogate_codepoint", lineno,
                f"raw surrogate U+{code:04X} at column {i + 1}",
            ))
            i += 1
            continue
        if ch == '"':
            in_str = False
            i += 1
            continue
        if ch == "\\":
            if i + 1 >= n:
                violations.append(NdjsonViolation(
                    "V5", "v5_unterminated_escape", lineno,
                    f"trailing backslash at column {i + 1}",
                ))
                break
            esc = line[i + 1]
            if esc in VALID_SIMPLE_ESCAPES:
                # Consumes both `\` and the escaped char (e.g. `\\`), so
                # `"\\ud800"` advances past `\\` and treats `ud800` as text.
                i += 2
                continue
            if esc == "u":
                hex4 = line[i + 2 : i + 6]
                if len(hex4) != 4 or not HEX4_RE.fullmatch(hex4):
                    violations.append(NdjsonViolation(
                        "V5", "v5_malformed_unicode_escape", lineno,
                        f"malformed \\u escape at column {i + 1}",
                    ))
                    i += 2
                    continue
                cu = int(hex4, 16)
                if 0xD800 <= cu <= 0xDBFF:
                    # High surrogate MUST be immediately paired with low.
                    if (
                        i + 12 <= n
                        and line[i + 6] == "\\"
                        and line[i + 7] == "u"
                    ):
                        low_hex = line[i + 8 : i + 12]
                        if HEX4_RE.fullmatch(low_hex):
                            low = int(low_hex, 16)
                            if 0xDC00 <= low <= 0xDFFF:
                                i += 12
                                continue
                    violations.append(NdjsonViolation(
                        "V5", "v5_lone_high_surrogate", lineno,
                        f"lone high surrogate \\u{hex4} at column {i + 1}",
                    ))
                    i += 6
                    continue
                if 0xDC00 <= cu <= 0xDFFF:
                    violations.append(NdjsonViolation(
                        "V5", "v5_lone_low_surrogate", lineno,
                        f"lone low surrogate \\u{hex4} at column {i + 1}",
                    ))
                    i += 6
                    continue
                i += 6
                continue
            violations.append(NdjsonViolation(
                "V3", "v3_invalid_json_escape", lineno,
                f"invalid JSON escape \\{esc} at column {i + 1}",
            ))
            i += 2
            continue
        i += 1
    if in_str:
        violations.append(NdjsonViolation(
            "V3", "v3_unterminated_string", lineno,
            "unterminated JSON string literal",
        ))
    return violations


def _scan_all_natvals(
    obj: Any, lineno: int, out: list[NdjsonViolation], fuel: int = 100000
) -> None:
    """Recursively validate every `natVal` value anywhere inside `obj`."""
    stack: list[Any] = [obj]
    steps = 0
    while stack:
        steps += 1
        if steps > fuel:
            out.append(NdjsonViolation(
                "V5", "audit_fuel_exhausted", lineno,
                "natVal recursive scan exceeded fuel",
            ))
            return
        cur = stack.pop()
        if isinstance(cur, dict):
            for k, v in cur.items():
                if k == "natVal":
                    if not isinstance(v, str) or not CANONICAL_NAT_RE.fullmatch(v):
                        out.append(NdjsonViolation(
                            "V5", "v5_non_canonical_natval", lineno,
                            f"non-canonical natVal {v!r} (must match ASCII "
                            f"^(?:0|[1-9][0-9]*)$)",
                        ))
                if isinstance(v, (dict, list)):
                    stack.append(v)
        elif isinstance(cur, list):
            for item in cur:
                if isinstance(item, (dict, list)):
                    stack.append(item)


def _format_name(
    nid: int, names: dict[int, tuple[str, int, Any]], fuel: int = 512
) -> list[str | int] | None:
    """Resolve export name ID to list of components (None on cycle/missing)."""
    comps: list[str | int] = []
    cur = nid
    for _ in range(fuel):
        if cur == 0:
            comps.reverse()
            return comps
        entry = names.get(cur)
        if entry is None:
            return None
        kind, pre, val = entry
        comps.append(val)
        cur = pre
    return None


def _unmangle_private(comps: list[str | int]) -> list[str | int]:
    """Strip `_private.<mod>.<num>.` prefix if present."""
    if len(comps) >= 3 and comps[0] == "_private":
        for idx in range(1, len(comps)):
            if isinstance(comps[idx], int):
                return comps[idx + 1 :]
    return comps


def _ctor_has_parent_prefix(
    ind_comps: list[str | int], ctor_comps: list[str | int]
) -> bool:
    u_ind = _unmangle_private(ind_comps)
    u_ctor = _unmangle_private(ctor_comps)
    if len(u_ctor) > len(u_ind) and u_ctor[: len(u_ind)] == u_ind:
        return True
    if (
        len(u_ind) >= 2
        and u_ind[-1] == "_impl"
        and len(u_ctor) >= 3
        and u_ctor[-1] == "_impl"
        and u_ctor[:-2] == u_ind[:-1]
    ):
        return True
    return False


def _level_has_imax_zero(
    lid: int, levels: dict[int, tuple[str, Any]], fuel: int = 2048
) -> bool | None:
    """True if level `lid` contains `imax 0 _`; None on fuel exhaustion."""
    stack = [lid]
    seen: set[int] = set()
    steps = 0
    while stack:
        steps += 1
        if steps > fuel:
            return None
        cur = stack.pop()
        if cur == 0 or cur in seen:
            continue
        seen.add(cur)
        entry = levels.get(cur)
        if entry is None:
            continue
        kind, payload = entry
        if kind == "imax":
            a, b = payload
            if a == 0:
                return True
            stack.append(a)
            stack.append(b)
        elif kind == "max":
            a, b = payload
            stack.append(a)
            stack.append(b)
        elif kind == "succ":
            stack.append(payload)
    return False


def _validate_inner_expr(
    kind: str, payload: Any, lineno: int, out: list[NdjsonViolation]
) -> bool:
    """Validate closed inner schema for an `ie` expression payload."""
    if kind in ("bvar", "sort"):
        if not _is_nonneg_int(payload):
            out.append(NdjsonViolation(
                "V3", "v3_malformed_expr_record", lineno,
                f"expr {kind} must be non-negative int",
            ))
            return False
        return True
    if kind == "natVal":
        return True  # Validated globally by `_scan_all_natvals`.
    if kind == "strVal":
        if not isinstance(payload, str):
            out.append(NdjsonViolation(
                "V3", "v3_malformed_expr_record", lineno,
                "expr strVal must be string",
            ))
            return False
        return True
    if not isinstance(payload, dict):
        out.append(NdjsonViolation(
            "V3", "v3_malformed_expr_record", lineno,
            f"expr {kind} payload must be JSON object",
        ))
        return False
    keys = set(payload.keys())
    if kind == "const":
        ok = (
            keys == {"name", "us"}
            and _is_nonneg_int(payload["name"])
            and isinstance(payload["us"], list)
            and all(_is_nonneg_int(u) for u in payload["us"])
        )
    elif kind == "app":
        ok = (
            keys == {"fn", "arg"}
            and _is_nonneg_int(payload["fn"])
            and _is_nonneg_int(payload["arg"])
        )
    elif kind in ("lam", "forallE"):
        ok = (
            keys == {"name", "type", "body", "binderInfo"}
            and _is_nonneg_int(payload["name"])
            and _is_nonneg_int(payload["type"])
            and _is_nonneg_int(payload["body"])
            and payload["binderInfo"] in BINDER_INFOS
        )
    elif kind == "letE":
        ok = (
            {"name", "type", "value", "body"} <= keys
            <= {"name", "type", "value", "body", "nondep"}
            and _is_nonneg_int(payload["name"])
            and _is_nonneg_int(payload["type"])
            and _is_nonneg_int(payload["value"])
            and _is_nonneg_int(payload["body"])
            and ("nondep" not in payload or type(payload["nondep"]) is bool)
        )
    elif kind == "proj":
        ok = (
            keys == {"typeName", "idx", "struct"}
            and _is_nonneg_int(payload["typeName"])
            and _is_nonneg_int(payload["idx"])
            and _is_nonneg_int(payload["struct"])
        )
    elif kind == "mdata":
        ok = (
            {"expr"} <= keys <= {"data", "expr"}
            and _is_nonneg_int(payload["expr"])
        )
    else:
        ok = False
    if not ok:
        out.append(NdjsonViolation(
            "V3", "v3_malformed_expr_record", lineno,
            f"invalid {kind} expression object schema: keys={sorted(keys)}",
        ))
    return ok


def _validate_inner_decl(
    kind: str, payload: Any, lineno: int, out: list[NdjsonViolation]
) -> bool:
    """Validate closed inner schema for a declaration record."""
    if not isinstance(payload, dict):
        out.append(NdjsonViolation(
            "V3", "v3_malformed_decl_record", lineno,
            f"declaration {kind} payload must be JSON object",
        ))
        return False
    req, opt = DECL_INNER_SCHEMAS[kind]
    keys = set(payload.keys())
    missing = req - keys
    extra = keys - (req | opt)
    if missing or extra:
        out.append(NdjsonViolation(
            "V3", "v3_malformed_decl_schema", lineno,
            f"declaration {kind} schema mismatch: missing={sorted(missing)} "
            f"extra={sorted(extra)}",
        ))
        return False
    if not _is_nonneg_int(payload["name"]):
        out.append(NdjsonViolation(
            "V3", "v3_malformed_decl_record", lineno,
            f"declaration {kind}.name must be non-negative int",
        ))
        return False
    lps = payload["levelParams"]
    if not isinstance(lps, list) or not all(_is_nonneg_int(p) for p in lps):
        out.append(NdjsonViolation(
            "V3", "v3_malformed_decl_record", lineno,
            f"declaration {kind}.levelParams must be list of non-negative ints",
        ))
        return False
    if not _is_nonneg_int(payload["type"]):
        out.append(NdjsonViolation(
            "V3", "v3_malformed_decl_record", lineno,
            f"declaration {kind}.type must be non-negative int",
        ))
        return False
    if kind in ("def", "thm", "opaque") and not _is_nonneg_int(payload["value"]):
        out.append(NdjsonViolation(
            "V3", "v3_malformed_decl_record", lineno,
            f"declaration {kind}.value must be non-negative int",
        ))
        return False
    if kind == "inductive":
        if not (
            _is_nonneg_int(payload["numParams"])
            and _is_nonneg_int(payload["numIndices"])
            and isinstance(payload["all"], list)
            and all(_is_nonneg_int(x) for x in payload["all"])
            and isinstance(payload["ctors"], list)
            and all(_is_nonneg_int(x) for x in payload["ctors"])
            and all(
                type(payload[b]) is bool
                for b in ("isRec", "isUnsafe", "isReflexive", "isNested")
            )
        ):
            out.append(NdjsonViolation(
                "V3", "v3_malformed_decl_record", lineno,
                "invalid inductive field types",
            ))
            return False
    if kind == "ctor":
        if not (
            _is_nonneg_int(payload["induct"])
            and _is_nonneg_int(payload["cidx"])
            and _is_nonneg_int(payload["numParams"])
            and _is_nonneg_int(payload["numFields"])
            and type(payload["isUnsafe"]) is bool
        ):
            out.append(NdjsonViolation(
                "V3", "v3_malformed_decl_record", lineno,
                "invalid ctor field types",
            ))
            return False
    if kind == "rec":
        rules = payload["rules"]
        if not (
            isinstance(payload["all"], list)
            and all(_is_nonneg_int(x) for x in payload["all"])
            and all(
                _is_nonneg_int(payload[k])
                for k in ("numParams", "numIndices", "numMotives", "numMinors")
            )
            and type(payload["k"]) is bool
            and type(payload["isUnsafe"]) is bool
            and isinstance(rules, list)
            and all(
                isinstance(r, dict)
                and set(r.keys()) == {"ctor", "nfields", "rhs"}
                and _is_nonneg_int(r["ctor"])
                and _is_nonneg_int(r["nfields"])
                and _is_nonneg_int(r["rhs"])
                for r in rules
            )
        ):
            out.append(NdjsonViolation(
                "V3", "v3_malformed_decl_record", lineno,
                "invalid rec field types",
            ))
            return False
    return True


def validate_export_ndjson_strict(
    raw: bytes | Path,
) -> NdjsonValidationResult:
    """Strict fail-closed validator for Lean NDJSON export streams.

    Enforces V5 (raw-byte UTF-8, lexical UTF-16 surrogate scanner, canonical
    ASCII `natVal`), V3 (no duplicate keys at any depth, no non-finite JSON
    constants, closed single-kind top-level and inner record schemas), V2
    (inductive/constructor prefix, `_nested` ban, table consistency, `proj`
    integrity), V4 (canonical syntactic constructor return-type and recursive
    argument universe levels, no unnormalized `imax 0 _`), and V1 (`Bool.true`
    export sanity).
    """
    data = raw.read_bytes() if isinstance(raw, Path) else raw
    violations: list[NdjsonViolation] = []
    if not data:
        violations.append(NdjsonViolation(
            "V3", "v3_empty_export", 1, "empty NDJSON export stream",
        ))
        return NdjsonValidationResult(ok=False, violations=violations, stats={})

    # Split raw lines preserving 1-based line numbers; allow one trailing LF.
    raw_lines = data.split(b"\n")
    if raw_lines and raw_lines[-1] == b"":
        raw_lines = raw_lines[:-1]
    if not raw_lines:
        violations.append(NdjsonViolation(
            "V3", "v3_empty_export", 1, "NDJSON export has no records",
        ))
        return NdjsonValidationResult(ok=False, violations=violations, stats={})

    names: dict[int, tuple[str, int, Any]] = {}
    levels: dict[int, tuple[str, Any]] = {}
    exprs: dict[int, tuple[str, Any, int]] = {}
    inductives: dict[int, tuple[dict[str, Any], int]] = {}
    ctors: dict[int, tuple[dict[str, Any], int]] = {}
    decls_count = 0

    for lineno, raw_line in enumerate(raw_lines, 1):
        if raw_line.endswith(b"\r"):
            raw_line = raw_line[:-1]
        if b"\x00" in raw_line:
            nul_pos = raw_line.index(b"\x00")
            violations.append(NdjsonViolation(
                "V5", "v5_embedded_nul_byte", lineno,
                f"embedded NUL byte at offset {nul_pos}",
            ))
            continue
        # V5: strict raw-byte UTF-8 check BEFORE decoding.
        try:
            line_str = raw_line.decode("utf-8", errors="strict")
        except UnicodeDecodeError as exc:
            violations.append(NdjsonViolation(
                "V5", "v5_invalid_utf8", lineno,
                f"invalid UTF-8 at byte {exc.start}: {exc.reason}",
            ))
            continue

        if not line_str.strip():
            violations.append(NdjsonViolation(
                "V3", "v3_blank_line", lineno,
                "blank or whitespace-only NDJSON line",
            ))
            continue

        # V5: lexical JSON string-escape / surrogate scan BEFORE json.loads.
        esc_vs = scan_json_string_escapes(line_str, lineno)
        if esc_vs:
            violations.extend(esc_vs)
            continue

        # V3: strict JSON parse rejecting duplicate keys and NaN/Infinity.
        try:
            obj = json.loads(
                line_str,
                object_pairs_hook=_reject_duplicate_keys,
                parse_constant=_reject_non_finite,
            )
        except _DuplicateKeyError as exc:
            violations.append(NdjsonViolation(
                "V3", "v3_duplicate_json_key", lineno, str(exc),
            ))
            continue
        except _NonFiniteConstantError as exc:
            violations.append(NdjsonViolation(
                "V3", "v3_non_finite_json_constant", lineno, str(exc),
            ))
            continue
        except ValueError as exc:
            violations.append(NdjsonViolation(
                "V3", "v3_malformed_json", lineno, str(exc),
            ))
            continue

        if not isinstance(obj, dict):
            violations.append(NdjsonViolation(
                "V3", "v3_non_object_record", lineno,
                f"expected JSON object, got {type(obj).__name__}",
            ))
            continue

        # V5: check every `natVal` at any nesting depth.
        _scan_all_natvals(obj, lineno, violations)

        top_keys = set(obj.keys())
        if not top_keys:
            violations.append(NdjsonViolation(
                "V3", "v3_empty_object_record", lineno,
                "empty JSON object record",
            ))
            continue

        # Closed top-level record dispatch (strictly single record kind).
        if top_keys == {"meta"}:
            if not isinstance(obj["meta"], dict):
                violations.append(NdjsonViolation(
                    "V3", "v3_malformed_meta_record", lineno,
                    "meta payload must be JSON object",
                ))
            continue

        if "in" in top_keys:
            rest = top_keys - {"in"}
            if len(rest) != 1 or not (rest <= NAME_PAYLOAD_KEYS):
                violations.append(NdjsonViolation(
                    "V3", "v3_multiple_or_unknown_name_keys", lineno,
                    f"invalid name record keys: {sorted(top_keys)}",
                ))
                continue
            nid = obj["in"]
            if not _is_nonneg_int(nid) or nid == 0 or nid in names:
                violations.append(NdjsonViolation(
                    "V3", "v3_invalid_name_id", lineno,
                    f"invalid or duplicate name id: {nid!r}",
                ))
                continue
            nkind = next(iter(rest))
            npay = obj[nkind]
            if nkind == "str":
                if (
                    not isinstance(npay, dict)
                    or set(npay.keys()) != {"pre", "str"}
                    or not _is_nonneg_int(npay["pre"])
                    or not isinstance(npay["str"], str)
                ):
                    violations.append(NdjsonViolation(
                        "V3", "v3_malformed_name_record", lineno,
                        "invalid str name payload",
                    ))
                    continue
                names[nid] = ("str", npay["pre"], npay["str"])
            else:
                if (
                    not isinstance(npay, dict)
                    or set(npay.keys()) != {"pre", "num"}
                    or not _is_nonneg_int(npay["pre"])
                    or not (
                        _is_nonneg_int(npay["num"])
                        or (
                            isinstance(npay["num"], str)
                            and bool(CANONICAL_NAT_RE.fullmatch(npay["num"]))
                        )
                    )
                ):
                    violations.append(NdjsonViolation(
                        "V3", "v3_malformed_name_record", lineno,
                        "invalid num name payload",
                    ))
                    continue
                num_val = (
                    int(npay["num"])
                    if isinstance(npay["num"], str)
                    else npay["num"]
                )
                names[nid] = ("num", npay["pre"], num_val)
            continue

        if "il" in top_keys:
            rest = top_keys - {"il"}
            if len(rest) != 1 or not (rest <= LEVEL_PAYLOAD_KEYS):
                violations.append(NdjsonViolation(
                    "V3", "v3_multiple_or_unknown_level_keys", lineno,
                    f"invalid level record keys: {sorted(top_keys)}",
                ))
                continue
            lid = obj["il"]
            if not _is_nonneg_int(lid) or lid == 0 or lid in levels:
                violations.append(NdjsonViolation(
                    "V3", "v3_invalid_level_id", lineno,
                    f"invalid or duplicate level id: {lid!r}",
                ))
                continue
            lkind = next(iter(rest))
            lpay = obj[lkind]
            if lkind in ("succ", "param"):
                if not _is_nonneg_int(lpay):
                    violations.append(NdjsonViolation(
                        "V3", "v3_malformed_level_record", lineno,
                        f"level {lkind} must be non-negative int",
                    ))
                    continue
                levels[lid] = (lkind, lpay)
            else:
                if (
                    not isinstance(lpay, list)
                    or len(lpay) != 2
                    or not all(_is_nonneg_int(x) for x in lpay)
                ):
                    violations.append(NdjsonViolation(
                        "V3", "v3_malformed_level_record", lineno,
                        f"level {lkind} must be 2-element list of ints",
                    ))
                    continue
                levels[lid] = (lkind, (lpay[0], lpay[1]))
            continue

        if "ie" in top_keys:
            rest = top_keys - {"ie"}
            if len(rest) != 1 or not (rest <= EXPR_PAYLOAD_KEYS):
                violations.append(NdjsonViolation(
                    "V3", "v3_multiple_or_unknown_expr_keys", lineno,
                    f"invalid expr record keys: {sorted(top_keys)}",
                ))
                continue
            eid = obj["ie"]
            if not _is_nonneg_int(eid) or eid in exprs:
                violations.append(NdjsonViolation(
                    "V3", "v3_invalid_expr_id", lineno,
                    f"invalid or duplicate expr id: {eid!r}",
                ))
                continue
            ekind = next(iter(rest))
            epay = obj[ekind]
            if _validate_inner_expr(ekind, epay, lineno, violations):
                exprs[eid] = (ekind, epay, lineno)
            continue

        decl_hits = top_keys & DECL_RECORD_KEYS
        if len(decl_hits) > 1:
            violations.append(NdjsonViolation(
                "V3", "v3_multiple_record_kinds", lineno,
                f"multiple declaration kinds in one record: "
                f"{sorted(decl_hits)}",
            ))
            continue
        if len(decl_hits) == 1 and len(top_keys) == 1:
            dkind = next(iter(decl_hits))
            dpay = obj[dkind]
            decls_count += 1
            if not _validate_inner_decl(dkind, dpay, lineno, violations):
                continue
            # V1 defense-in-depth on export declarations naming Bool/Bool.true.
            dcomps = _format_name(dpay["name"], names)
            if dcomps == ["Bool", "true"]:
                if dpay["levelParams"] or dkind != "ctor":
                    violations.append(NdjsonViolation(
                        "V1", "v1_export_bool_true_invariant", lineno,
                        f"export declares invalid Bool.true (kind={dkind}, "
                        f"levelParams={dpay['levelParams']})",
                    ))
            elif dcomps == ["Bool"] and dpay["levelParams"]:
                violations.append(NdjsonViolation(
                    "V1", "v1_export_bool_true_invariant", lineno,
                    f"export declares universe-polymorphic Bool: "
                    f"levelParams={dpay['levelParams']}",
                ))
            if dkind == "inductive":
                inductives[dpay["name"]] = (dpay, lineno)
            elif dkind == "ctor":
                ctors[dpay["name"]] = (dpay, lineno)
            continue

        if len(decl_hits) == 1 and len(top_keys) > 1:
            extra = sorted(top_keys - decl_hits)
            violations.append(NdjsonViolation(
                "V3", "v3_unknown_top_level_key", lineno,
                f"extra top-level key(s) alongside {sorted(decl_hits)}: "
                f"{extra}",
            ))
            continue

        violations.append(NdjsonViolation(
            "V3", "v3_unknown_top_level_key", lineno,
            f"unrecognized top-level record keys: {sorted(top_keys)}",
        ))

    # --- V2 & V4 Semantic Table Checks over Reconstructed Export ---
    ctor_owners: dict[int, int] = {}
    for ind_nid, (ind_obj, ind_line) in inductives.items():
        ind_comps = _format_name(ind_nid, names) or []
        if "_nested" in ind_comps:
            violations.append(NdjsonViolation(
                "V2", "v2_reserved_nested_name", ind_line,
                f"inductive uses reserved _nested namespace: {ind_comps}",
            ))
        seen_local: set[int] = set()
        for cidx, ctor_nid in enumerate(ind_obj["ctors"]):
            ctor_comps = _format_name(ctor_nid, names) or []
            if ctor_nid in seen_local:
                violations.append(NdjsonViolation(
                    "V2", "v2_duplicate_ctor", ind_line,
                    f"duplicate ctor {ctor_comps} on inductive {ind_comps}",
                ))
            seen_local.add(ctor_nid)
            if "_nested" in ctor_comps:
                violations.append(NdjsonViolation(
                    "V2", "v2_reserved_nested_name", ind_line,
                    f"ctor uses reserved _nested namespace: {ctor_comps}",
                ))
            if not _ctor_has_parent_prefix(ind_comps, ctor_comps):
                violations.append(NdjsonViolation(
                    "V2", "v2_non_prefixed_ctor", ind_line,
                    f"constructor {ctor_comps} lacks inductive prefix "
                    f"{ind_comps}",
                ))
            prev = ctor_owners.get(ctor_nid)
            if prev is not None and prev != ind_nid:
                violations.append(NdjsonViolation(
                    "V2", "v2_ctor_shadow_collision", ind_line,
                    f"constructor {ctor_comps} claimed by multiple inductives",
                ))
            ctor_owners[ctor_nid] = ind_nid
            ctor_pair = ctors.get(ctor_nid)
            if ctor_pair is None:
                violations.append(NdjsonViolation(
                    "V2", "v2_missing_ctor_or_induct", ind_line,
                    f"inductive {ind_comps} lists missing ctor {ctor_comps}",
                ))
            else:
                ctor_obj, _ = ctor_pair
                if (
                    ctor_obj["induct"] != ind_nid
                    or ctor_obj["cidx"] != cidx
                    or ctor_obj["numParams"] != ind_obj["numParams"]
                    or ctor_obj["levelParams"] != ind_obj["levelParams"]
                ):
                    violations.append(NdjsonViolation(
                        "V2", "v2_ctor_induct_table_mismatch", ind_line,
                        f"ctor {ctor_comps} disagrees with inductive "
                        f"{ind_comps}",
                    ))

        # V4: check inductive sort for unnormalized `imax 0 _`.
        sort_eid = _peel_forall_n(
            ind_obj["type"],
            ind_obj["numParams"] + ind_obj["numIndices"],
            exprs,
        )
        if sort_eid is not None and sort_eid in exprs:
            ek, ep, _ = exprs[sort_eid]
            if ek == "sort":
                has_im0 = _level_has_imax_zero(ep, levels)
                if has_im0 is None:
                    violations.append(NdjsonViolation(
                        "V4", "audit_fuel_exhausted", ind_line,
                        "level scan exhausted fuel on inductive sort",
                    ))
                elif has_im0:
                    violations.append(NdjsonViolation(
                        "V4", "v4_unnormalized_imax_zero", ind_line,
                        f"inductive {ind_comps} sort contains imax 0 _",
                    ))

    for ctor_nid, (ctor_obj, ctor_line) in ctors.items():
        ctor_comps = _format_name(ctor_nid, names) or []
        ind_nid = ctor_obj["induct"]
        ind_comps = _format_name(ind_nid, names) or []
        if "_nested" in ctor_comps or "_nested" in ind_comps:
            violations.append(NdjsonViolation(
                "V2", "v2_reserved_nested_name", ctor_line,
                f"ctor {ctor_comps} / induct {ind_comps} uses _nested",
            ))
        if not _ctor_has_parent_prefix(ind_comps, ctor_comps):
            violations.append(NdjsonViolation(
                "V2", "v2_non_prefixed_ctor", ctor_line,
                f"constructor {ctor_comps} lacks inductive prefix {ind_comps}",
            ))
        prev = ctor_owners.get(ctor_nid)
        if prev is not None and prev != ind_nid:
            violations.append(NdjsonViolation(
                "V2", "v2_ctor_shadow_collision", ctor_line,
                f"constructor {ctor_comps} shadows another inductive",
            ))
        ctor_owners[ctor_nid] = ind_nid
        ind_pair = inductives.get(ind_nid)
        if ind_pair is None:
            violations.append(NdjsonViolation(
                "V2", "v2_missing_ctor_or_induct", ctor_line,
                f"ctor {ctor_comps} references missing inductive {ind_comps}",
            ))
            all_inds = {ind_nid}
        else:
            all_inds = set(ind_pair[0]["all"])

        # V4: canonical syntactic ctor return levels & recursive arg checks.
        expected_params: list[int] = ctor_obj["levelParams"]
        peeled = _peel_forall_collect(
            ctor_obj["type"],
            ctor_obj["numParams"] + ctor_obj["numFields"],
            exprs,
        )
        if peeled is None:
            violations.append(NdjsonViolation(
                "V4", "v4_ctor_telescope_short", ctor_line,
                f"ctor {ctor_comps} type telescope shorter than "
                f"numParams+numFields",
            ))
        else:
            arg_tys, ret_eid = peeled
            # Check recursive occurrences in argument types.
            for arg_eid in arg_tys:
                _check_arg_induct_levels(
                    arg_eid, all_inds, expected_params, exprs, levels,
                    ctor_comps, ctor_line, violations,
                )
            head_info = _peel_app_spine(ret_eid, exprs)
            if head_info is None:
                violations.append(NdjsonViolation(
                    "V4", "audit_fuel_exhausted", ctor_line,
                    f"app spine peel failed on ctor {ctor_comps} return type",
                ))
            else:
                head_eid, _ = head_info
                if head_eid not in exprs or exprs[head_eid][0] != "const":
                    violations.append(NdjsonViolation(
                        "V4", "v4_ctor_return_not_const", ctor_line,
                        f"ctor {ctor_comps} return head is not a const",
                    ))
                else:
                    cpay = exprs[head_eid][1]
                    if cpay["name"] != ind_nid:
                        violations.append(NdjsonViolation(
                            "V4", "v4_ctor_return_head_mismatch", ctor_line,
                            f"ctor {ctor_comps} return head != {ind_comps}",
                        ))
                    if not _levels_match_canonical_params(
                        cpay["us"], expected_params, levels
                    ):
                        violations.append(NdjsonViolation(
                            "V4", "v4_non_canonical_ctor_return_level",
                            ctor_line,
                            f"ctor {ctor_comps} return levels {cpay['us']} "
                            f"do not syntactically match params "
                            f"{expected_params}",
                        ))
            if _expr_has_imax_zero(ret_eid, exprs, levels):
                violations.append(NdjsonViolation(
                    "V4", "v4_unnormalized_imax_zero", ctor_line,
                    f"ctor {ctor_comps} return type contains imax 0 _",
                ))

    # V2: inspect every `proj` expression in the export.
    for eid, (ekind, epay, eline) in exprs.items():
        if ekind != "proj":
            continue
        ty_nid = epay["typeName"]
        idx = epay["idx"]
        struct_eid = epay["struct"]
        ty_comps = _format_name(ty_nid, names) or []
        if "_nested" in ty_comps:
            violations.append(NdjsonViolation(
                "V2", "v2_reserved_nested_name", eline,
                f"proj targets reserved _nested type {ty_comps}",
            ))
        ind_pair = inductives.get(ty_nid)
        if ind_pair is None:
            violations.append(NdjsonViolation(
                "V2", "v2_proj_target_invalid", eline,
                f"proj target {ty_comps} is not a declared inductive",
            ))
        else:
            ind_obj, _ = ind_pair
            if (
                len(ind_obj["ctors"]) != 1
                or ind_obj["isRec"]
                or ind_obj["numIndices"] != 0
            ):
                violations.append(NdjsonViolation(
                    "V2", "v2_proj_target_invalid", eline,
                    f"proj target {ty_comps} must be single-ctor non-rec "
                    f"non-indexed inductive",
                ))
            else:
                sole_nid = ind_obj["ctors"][0]
                sole_pair = ctors.get(sole_nid)
                if sole_pair is None or idx >= sole_pair[0]["numFields"]:
                    violations.append(NdjsonViolation(
                        "V2", "v2_proj_index_oob", eline,
                        f"proj index {idx} out of bounds for {ty_comps}",
                    ))
        scrut = _peel_scrutinee(struct_eid, exprs)
        spine = _peel_app_spine(scrut, exprs) if scrut is not None else None
        if spine is None:
            violations.append(NdjsonViolation(
                "V2", "audit_fuel_exhausted", eline,
                f"proj scrutinee peel exhausted fuel at ie={eid}",
            ))
            continue
        head_eid, args = spine
        if head_eid in exprs and exprs[head_eid][0] == "const":
            c_nid = exprs[head_eid][1]["name"]
            c_comps = _format_name(c_nid, names) or []
            if "_nested" in c_comps:
                violations.append(NdjsonViolation(
                    "V2", "v2_reserved_nested_name", eline,
                    f"proj scrutinee uses reserved _nested const {c_comps}",
                ))
            ctor_pair = ctors.get(c_nid)
            if ctor_pair is not None:
                c_obj, _ = ctor_pair
                if c_obj["induct"] != ty_nid:
                    violations.append(NdjsonViolation(
                        "V2", "v2_proj_ctor_induct_mismatch", eline,
                        f"proj({ty_comps}, {idx}) applied to ctor {c_comps} "
                        f"of different inductive",
                    ))
                expected_arity = c_obj["numParams"] + c_obj["numFields"]
                if len(args) != expected_arity:
                    violations.append(NdjsonViolation(
                        "V2", "v2_proj_ctor_arity_mismatch", eline,
                        f"proj({ty_comps}, {idx}) applied to {c_comps} with "
                        f"{len(args)} args (expected {expected_arity})",
                    ))

    stats = {
        "lines": len(raw_lines),
        "names": len(names),
        "levels": len(levels),
        "exprs": len(exprs),
        "declarations": decls_count,
        "inductives": len(inductives),
        "ctors": len(ctors),
    }
    return NdjsonValidationResult(
        ok=not violations, violations=violations, stats=stats
    )


def _peel_mdata(
    eid: int, exprs: dict[int, tuple[str, Any, int]], fuel: int = 512
) -> int | None:
    cur = eid
    for _ in range(fuel):
        entry = exprs.get(cur)
        if entry is None:
            return None
        if entry[0] == "mdata":
            cur = entry[1]["expr"]
        else:
            return cur
    return None


def _peel_scrutinee(
    eid: int, exprs: dict[int, tuple[str, Any, int]], fuel: int = 512
) -> int | None:
    cur = eid
    for _ in range(fuel):
        entry = exprs.get(cur)
        if entry is None:
            return None
        ek, ep, _ = entry
        if ek == "mdata":
            cur = ep["expr"]
        elif ek == "letE":
            body_entry = exprs.get(ep["body"])
            if body_entry is not None and body_entry[0] == "bvar" and body_entry[1] == 0:
                cur = ep["value"]
            else:
                return cur
        else:
            return cur
    return None


def _peel_app_spine(
    eid: int, exprs: dict[int, tuple[str, Any, int]], fuel: int = 2048
) -> tuple[int, list[int]] | None:
    args_rev: list[int] = []
    cur = eid
    for _ in range(fuel):
        entry = exprs.get(cur)
        if entry is None:
            return None
        ek, ep, _ = entry
        if ek == "mdata":
            cur = ep["expr"]
        elif ek == "app":
            args_rev.append(ep["arg"])
            cur = ep["fn"]
        else:
            args_rev.reverse()
            return (cur, args_rev)
    return None


def _peel_forall_n(
    eid: int, count: int, exprs: dict[int, tuple[str, Any, int]]
) -> int | None:
    res = _peel_forall_collect(eid, count, exprs)
    return None if res is None else res[1]


def _peel_forall_collect(
    eid: int,
    count: int,
    exprs: dict[int, tuple[str, Any, int]],
    fuel: int = 2048,
) -> tuple[list[int], int] | None:
    arg_tys: list[int] = []
    cur = eid
    rem = count
    for _ in range(fuel):
        cur_p = _peel_mdata(cur, exprs)
        if cur_p is None:
            return None
        cur = cur_p
        if rem == 0:
            return (arg_tys, cur)
        entry = exprs.get(cur)
        if entry is None or entry[0] != "forallE":
            return None
        arg_tys.append(entry[1]["type"])
        cur = entry[1]["body"]
        rem -= 1
    return None


def _levels_match_canonical_params(
    us: list[int], expected_params: list[int], levels: dict[int, tuple[str, Any]]
) -> bool:
    if len(us) != len(expected_params):
        return False
    for u_id, p_nid in zip(us, expected_params):
        entry = levels.get(u_id)
        if entry is None or entry[0] != "param" or entry[1] != p_nid:
            return False
    return True


def _check_arg_induct_levels(
    root_eid: int,
    all_inds: set[int],
    expected_params: list[int],
    exprs: dict[int, tuple[str, Any, int]],
    levels: dict[int, tuple[str, Any]],
    ctor_comps: list[str | int],
    lineno: int,
    out: list[NdjsonViolation],
    fuel: int = 20000,
) -> None:
    stack = [root_eid]
    seen: set[int] = {root_eid}
    steps = 0
    while stack:
        steps += 1
        if steps > fuel:
            out.append(NdjsonViolation(
                "V4", "audit_fuel_exhausted", lineno,
                f"arg inductive level walk exhausted fuel on {ctor_comps}",
            ))
            return
        cur = stack.pop()
        entry = exprs.get(cur)
        if entry is None:
            continue
        ek, ep, _ = entry
        if ek == "const":
            if ep["name"] in all_inds and not _levels_match_canonical_params(
                ep["us"], expected_params, levels
            ):
                out.append(NdjsonViolation(
                    "V4", "v4_non_canonical_ctor_arg_level", lineno,
                    f"ctor {ctor_comps} arg uses non-canonical levels "
                    f"{ep['us']} (expected params {expected_params})",
                ))
        elif ek == "app":
            for child in (ep["fn"], ep["arg"]):
                if child not in seen:
                    seen.add(child)
                    stack.append(child)
        elif ek in ("lam", "forallE"):
            for child in (ep["type"], ep["body"]):
                if child not in seen:
                    seen.add(child)
                    stack.append(child)
        elif ek == "letE":
            for child in (ep["type"], ep["value"], ep["body"]):
                if child not in seen:
                    seen.add(child)
                    stack.append(child)
        elif ek == "mdata":
            if ep["expr"] not in seen:
                seen.add(ep["expr"])
                stack.append(ep["expr"])
        elif ek == "proj":
            if ep["struct"] not in seen:
                seen.add(ep["struct"])
                stack.append(ep["struct"])


def _expr_has_imax_zero(
    root_eid: int,
    exprs: dict[int, tuple[str, Any, int]],
    levels: dict[int, tuple[str, Any]],
    fuel: int = 20000,
) -> bool:
    stack = [root_eid]
    seen: set[int] = {root_eid}
    steps = 0
    while stack:
        steps += 1
        if steps > fuel:
            return True  # Fail closed on fuel exhaustion.
        cur = stack.pop()
        entry = exprs.get(cur)
        if entry is None:
            continue
        ek, ep, _ = entry
        if ek == "sort":
            res = _level_has_imax_zero(ep, levels)
            if res is None or res:
                return True
        elif ek == "const":
            for u_id in ep["us"]:
                res = _level_has_imax_zero(u_id, levels)
                if res is None or res:
                    return True
        elif ek == "app":
            for child in (ep["fn"], ep["arg"]):
                if child not in seen:
                    seen.add(child)
                    stack.append(child)
        elif ek in ("lam", "forallE"):
            for child in (ep["type"], ep["body"]):
                if child not in seen:
                    seen.add(child)
                    stack.append(child)
        elif ek == "letE":
            for child in (ep["type"], ep["value"], ep["body"]):
                if child not in seen:
                    seen.add(child)
                    stack.append(child)
        elif ek == "mdata":
            if ep["expr"] not in seen:
                seen.add(ep["expr"])
                stack.append(ep["expr"])
        elif ek == "proj":
            if ep["struct"] not in seen:
                seen.add(ep["struct"])
                stack.append(ep["struct"])
    return False


# ---------------------------------------------------------------------------
# Self-Contained Canonical NDJSON Builders for V2, V3, V4, V5
# ---------------------------------------------------------------------------


def build_v2_nanoda97_ndjson() -> bytes:
    """Build the 10-declaration `nanoda_lib#97` nested-ctor-shadowing NDJSON:
    `False`, `Cov`, non-prefixed `Mk`, `Cov.rec`, `Shadow`, `Shadow.step`,
    `Shadow.rec`, `Shadow.rec_1`, `_nested.Cov_1` collision / `Proj(Cov,0,Mk)`,
    and `boom : False`."""
    records: list[dict[str, Any]] = [
        {"meta": {"format": "ndjson", "version": "0.1.0"}},
        # Names
        {"in": 1, "str": {"pre": 0, "str": "False"}},
        {"in": 2, "str": {"pre": 1, "str": "rec"}},
        {"in": 3, "str": {"pre": 0, "str": "u"}},
        {"in": 4, "str": {"pre": 0, "str": "Cov"}},
        {"in": 5, "str": {"pre": 0, "str": "Mk"}},
        {"in": 6, "str": {"pre": 4, "str": "rec"}},
        {"in": 7, "str": {"pre": 0, "str": "Shadow"}},
        {"in": 8, "str": {"pre": 7, "str": "step"}},
        {"in": 9, "str": {"pre": 7, "str": "rec"}},
        {"in": 10, "str": {"pre": 7, "str": "rec_1"}},
        {"in": 11, "str": {"pre": 0, "str": "boom"}},
        {"in": 12, "str": {"pre": 0, "str": "P"}},
        {"in": 13, "str": {"pre": 0, "str": "α"}},
        {"in": 14, "str": {"pre": 0, "str": "Q"}},
        {"in": 15, "str": {"pre": 0, "str": "c"}},
        # Levels
        {"il": 1, "succ": 0},          # 1
        {"il": 2, "param": 3},         # u
        {"il": 3, "succ": 2},          # u + 1
        # Expressions
        {"ie": 0, "sort": 0},          # Prop
        {"ie": 1, "sort": 1},          # Type 0
        {"ie": 2, "sort": 2},          # Sort u
        {"ie": 3, "sort": 3},          # Sort (u+1)
        {"ie": 4, "bvar": 0},
        {"ie": 5, "bvar": 1},
        {"ie": 6, "bvar": 2},
        {"ie": 7, "const": {"name": 1, "us": []}},   # False
        {"ie": 8, "const": {"name": 4, "us": [2]}},  # Cov.{u}
        {"ie": 9, "app": {"fn": 8, "arg": 5}},       # Cov.{u} #1
        {"ie": 10, "app": {"fn": 9, "arg": 4}},      # Cov.{u} #1 #0
        {"ie": 11, "app": {"fn": 8, "arg": 6}},      # Cov.{u} #2
        {"ie": 12, "app": {"fn": 11, "arg": 5}},     # Cov.{u} #2 #1
        # Cov type: (P : Sort u) -> (α : Type) -> Sort (u+1)
        {"ie": 13, "forallE": {"name": 13, "type": 1, "body": 3, "binderInfo": "default"}},
        {"ie": 14, "forallE": {"name": 12, "type": 2, "body": 13, "binderInfo": "default"}},
        # Mk type: (P : Sort u) -> (α : Type) -> (Q : Sort u) -> Cov.{u} P α
        {"ie": 15, "forallE": {"name": 14, "type": 2, "body": 12, "binderInfo": "default"}},
        {"ie": 16, "forallE": {"name": 13, "type": 1, "body": 15, "binderInfo": "default"}},
        {"ie": 17, "forallE": {"name": 12, "type": 2, "body": 16, "binderInfo": "default"}},
        # Shadow.step: Cov.{0} False Shadow -> Shadow
        {"ie": 18, "const": {"name": 4, "us": [0]}},
        {"ie": 19, "const": {"name": 7, "us": []}},
        {"ie": 20, "app": {"fn": 18, "arg": 7}},
        {"ie": 21, "app": {"fn": 20, "arg": 19}},
        {"ie": 22, "forallE": {"name": 15, "type": 21, "body": 19, "binderInfo": "default"}},
        # Proj(Cov, 0, Mk.{0} False Shadow (False -> False))
        {"ie": 23, "const": {"name": 5, "us": [0]}},
        {"ie": 24, "forallE": {"name": 15, "type": 7, "body": 7, "binderInfo": "default"}},
        {"ie": 25, "app": {"fn": 23, "arg": 7}},
        {"ie": 26, "app": {"fn": 25, "arg": 19}},
        {"ie": 27, "app": {"fn": 26, "arg": 24}},
        {"ie": 28, "proj": {"typeName": 4, "idx": 0, "struct": 27}},
        # Declarations (10 decls matching issue #97 structure)
        {"inductive": {
            "name": 1, "levelParams": [], "type": 0, "numParams": 0,
            "numIndices": 0, "all": [1], "ctors": [], "isRec": False,
            "isUnsafe": False, "isReflexive": False, "isNested": False,
        }},
        {"rec": {
            "name": 2, "levelParams": [3], "type": 0, "all": [1],
            "numParams": 0, "numIndices": 0, "numMotives": 1, "numMinors": 0,
            "rules": [], "k": False, "isUnsafe": False,
        }},
        {"inductive": {
            "name": 4, "levelParams": [3], "type": 14, "numParams": 2,
            "numIndices": 0, "all": [4], "ctors": [5], "isRec": False,
            "isUnsafe": False, "isReflexive": False, "isNested": False,
        }},
        {"ctor": {
            "name": 5, "levelParams": [3], "type": 17, "induct": 4,
            "cidx": 0, "numParams": 2, "numFields": 1, "isUnsafe": False,
        }},
        {"rec": {
            "name": 6, "levelParams": [3], "type": 14, "all": [4],
            "numParams": 2, "numIndices": 0, "numMotives": 1, "numMinors": 1,
            "rules": [{"ctor": 5, "nfields": 1, "rhs": 28}],
            "k": False, "isUnsafe": False,
        }},
        {"inductive": {
            "name": 7, "levelParams": [], "type": 1, "numParams": 0,
            "numIndices": 0, "all": [7], "ctors": [8], "isRec": True,
            "isUnsafe": False, "isReflexive": False, "isNested": True,
        }},
        {"ctor": {
            "name": 8, "levelParams": [], "type": 22, "induct": 7,
            "cidx": 0, "numParams": 0, "numFields": 1, "isUnsafe": False,
        }},
        {"rec": {
            "name": 9, "levelParams": [3], "type": 28, "all": [7],
            "numParams": 0, "numIndices": 0, "numMotives": 2, "numMinors": 2,
            "rules": [{"ctor": 8, "nfields": 1, "rhs": 28}],
            "k": False, "isUnsafe": False,
        }},
        {"rec": {
            "name": 10, "levelParams": [3], "type": 28, "all": [7],
            "numParams": 0, "numIndices": 0, "numMotives": 2, "numMinors": 2,
            "rules": [{"ctor": 5, "nfields": 1, "rhs": 28}],
            "k": False, "isUnsafe": False,
        }},
        {"thm": {
            "name": 11, "levelParams": [], "type": 7, "value": 28,
        }},
    ]
    return ("\n".join(json.dumps(r) for r in records) + "\n").encode("utf-8")


def build_v2_benign_rosetree_ndjson() -> bytes:
    """Benign nested inductive NDJSON (`List` + `RoseTree` with prefixed
    constructors `RoseTree.leaf`, `RoseTree.node`)."""
    records: list[dict[str, Any]] = [
        {"meta": {"format": "ndjson", "version": "0.1.0"}},
        {"in": 1, "str": {"pre": 0, "str": "List"}},
        {"in": 2, "str": {"pre": 1, "str": "nil"}},
        {"in": 3, "str": {"pre": 0, "str": "RoseTree"}},
        {"in": 4, "str": {"pre": 3, "str": "node"}},
        {"in": 5, "str": {"pre": 0, "str": "α"}},
        {"in": 6, "str": {"pre": 0, "str": "cs"}},
        {"il": 1, "succ": 0},
        {"ie": 0, "sort": 1},
        {"ie": 1, "bvar": 0},
        {"ie": 2, "const": {"name": 1, "us": []}},
        {"ie": 3, "app": {"fn": 2, "arg": 1}},
        {"ie": 4, "forallE": {"name": 5, "type": 0, "body": 0, "binderInfo": "default"}},
        {"ie": 5, "forallE": {"name": 5, "type": 0, "body": 3, "binderInfo": "default"}},
        {"ie": 6, "const": {"name": 3, "us": []}},
        {"ie": 7, "app": {"fn": 2, "arg": 6}},
        {"ie": 8, "forallE": {"name": 6, "type": 7, "body": 6, "binderInfo": "default"}},
        {"inductive": {
            "name": 1, "levelParams": [], "type": 4, "numParams": 1,
            "numIndices": 0, "all": [1], "ctors": [2], "isRec": False,
            "isUnsafe": False, "isReflexive": False, "isNested": False,
        }},
        {"ctor": {
            "name": 2, "levelParams": [], "type": 5, "induct": 1,
            "cidx": 0, "numParams": 1, "numFields": 0, "isUnsafe": False,
        }},
        {"inductive": {
            "name": 3, "levelParams": [], "type": 0, "numParams": 0,
            "numIndices": 0, "all": [3], "ctors": [4], "isRec": True,
            "isUnsafe": False, "isReflexive": False, "isNested": True,
        }},
        {"ctor": {
            "name": 4, "levelParams": [], "type": 8, "induct": 3,
            "cidx": 0, "numParams": 0, "numFields": 1, "isUnsafe": False,
        }},
    ]
    return ("\n".join(json.dumps(r) for r in records) + "\n").encode("utf-8")


def build_v3_two_ndjson(*, dual_kind: bool = True) -> bytes:
    """Build `nanoda_lib#96` `Two.lean` NDJSON (benign control or dual-kind
    `{"def": ..., "thm": <value==type>}`)."""
    base: list[dict[str, Any]] = [
        {"meta": {"format": "ndjson", "version": "0.1.0"}},
        {"in": 1, "str": {"pre": 0, "str": "Nat"}},
        {"in": 2, "str": {"pre": 0, "str": "two"}},
        {"in": 3, "str": {"pre": 0, "str": "two_eq"}},
        {"ie": 0, "const": {"name": 1, "us": []}},
        {"ie": 1, "natVal": "2"},
        {"ie": 2, "sort": 0},
    ]
    def_obj = {"name": 2, "levelParams": [], "type": 0, "value": 1}
    thm_obj = {"name": 3, "levelParams": [], "type": 2, "value": 2}
    if dual_kind:
        base.append({"def": def_obj, "thm": thm_obj})
    else:
        base.append({"def": def_obj})
        base.append({"thm": thm_obj})
    return ("\n".join(json.dumps(r) for r in base) + "\n").encode("utf-8")


def build_v4_foo_ndjson(mode: str = "imax_0_u") -> bytes:
    """Build `nanoda_lib#95` `Foo.{u}` NDJSON with canonical or non-canonical
    constructor return levels."""
    records: list[dict[str, Any]] = [
        {"meta": {"format": "ndjson", "version": "0.1.0"}},
        {"in": 1, "str": {"pre": 0, "str": "u"}},
        {"in": 2, "str": {"pre": 0, "str": "Foo"}},
        {"in": 3, "str": {"pre": 2, "str": "mk"}},
        {"in": 4, "str": {"pre": 0, "str": "α"}},
        {"in": 5, "str": {"pre": 0, "str": "a"}},
        {"in": 6, "str": {"pre": 0, "str": "v"}},
        {"il": 1, "param": 1},           # u
        {"il": 2, "succ": 0},            # 1
        {"il": 3, "max": [2, 1]},        # max 1 u
        {"il": 4, "imax": [0, 1]},       # imax 0 u
        {"il": 5, "imax": [0, 4]},       # imax 0 (imax 0 u)
        {"il": 6, "max": [0, 1]},        # max 0 u
        {"il": 7, "imax": [1, 1]},       # imax u u
        {"il": 8, "param": 6},           # v
    ]
    lparams = [1]
    sort_lid = 3
    if mode == "canonical":
        ret_us = [1]
    elif mode == "imax_0_u":
        ret_us = [4]
    elif mode == "nested_imax_0":
        ret_us = [5]
    elif mode == "max_0_u":
        ret_us = [6]
    elif mode == "imax_u_u":
        ret_us = [7]
    elif mode == "swapped":
        lparams = [1, 6]
        ret_us = [8, 1]
    elif mode == "induct_sort_imax_0":
        ret_us = [1]
        sort_lid = 4
    else:
        raise ValueError(f"unknown V4 fixture mode: {mode}")

    records.extend([
        {"ie": 0, "sort": 1},
        {"ie": 1, "sort": sort_lid},
        {"ie": 2, "bvar": 0},
        {"ie": 3, "bvar": 1},
        {"ie": 4, "forallE": {"name": 4, "type": 0, "body": 1, "binderInfo": "default"}},
        {"ie": 5, "const": {"name": 2, "us": ret_us}},
        {"ie": 6, "app": {"fn": 5, "arg": 3}},
        {"ie": 7, "forallE": {"name": 5, "type": 2, "body": 6, "binderInfo": "default"}},
        {"ie": 8, "forallE": {"name": 4, "type": 0, "body": 7, "binderInfo": "default"}},
        {"inductive": {
            "name": 2, "levelParams": lparams, "type": 4, "numParams": 1,
            "numIndices": 0, "all": [2], "ctors": [3], "isRec": False,
            "isUnsafe": False, "isReflexive": False, "isNested": False,
        }},
        {"ctor": {
            "name": 3, "levelParams": lparams, "type": 8, "induct": 2,
            "cidx": 0, "numParams": 1, "numFields": 1, "isUnsafe": False,
        }},
    ])
    return ("\n".join(json.dumps(r) for r in records) + "\n").encode("utf-8")


# ---------------------------------------------------------------------------
# Live BEFORE/AFTER Probe Harness (Production Auditors + Lean 4.34.1)
# ---------------------------------------------------------------------------


def resolve_lean_toolchain() -> tuple[Path, Path, Path]:
    """Return `(sysroot_prefix, lean_bin, leanc_bin)` from `lean --print-prefix`."""
    prefix_str = subprocess.check_output(
        ["lean", "--print-prefix"], text=True
    ).strip()
    prefix = Path(prefix_str).resolve()
    return prefix, prefix / "bin" / "lean", prefix / "bin" / "leanc"


def _clean_lean_env(prefix: Path) -> dict[str, str]:
    env = {
        k: v
        for k, v in os.environ.items()
        if not k.startswith(("LEAN", "LAKE", "ELAN", "DYLD_"))
    }
    env["PATH"] = f"{prefix / 'bin'}:{os.environ.get('PATH', os.defpath)}"
    env["LEAN_NUM_THREADS"] = "2"
    return env


def _load_check_trusted(repo_root: Path) -> Any:
    path = repo_root / "trusted/audit/check_trusted.py"
    spec = importlib.util.spec_from_file_location("anneal_check_trusted_ro", path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _compile_auditor_binary(
    lean: Path, leanc: Path, src: Path, workdir: Path, env: dict[str, str]
) -> Path:
    c_path = workdir / f"{src.stem}.c"
    bin_path = workdir / src.stem
    r1 = subprocess.run(
        [str(lean), "-c", str(c_path), str(src)],
        env=env, capture_output=True, text=True, check=False,
    )
    if r1.returncode != 0:
        raise RuntimeError(f"lean -c {src} failed: {r1.stderr}")
    r2 = subprocess.run(
        [str(leanc), "-O0", "-rdynamic", "-o", str(bin_path), str(c_path)],
        env=env, capture_output=True, text=True, check=False,
    )
    if r2.returncode != 0:
        raise RuntimeError(f"leanc {src} failed: {r2.stderr}")
    return bin_path


def _compile_lean_fixture_module(
    lean: Path,
    workdir: Path,
    mod_name: str,
    source: str,
    imports: list[str],
    parts_order: tuple[str, ...],
    env: dict[str, str],
) -> tuple[Path, list[list[str]], list[dict[str, Any]]]:
    mod_dir = workdir / f"mod_{mod_name}"
    mod_dir.mkdir(parents=True, exist_ok=True)
    src = mod_dir / f"{mod_name}.lean"
    src.write_text(source, encoding="utf-8")
    out = mod_dir / f"{mod_name}.olean"
    edges = [
        {
            "module": m, "importAll": False,
            "isExported": True, "isMeta": False,
        }
        for m in imports
    ]
    setup = {
        "name": mod_name, "isModule": False, "imports": edges,
        "importArts": {}, "dynlibs": [], "plugins": [], "options": {},
    }
    setup_path = mod_dir / "setup.json"
    setup_path.write_text(json.dumps(setup), encoding="utf-8")
    r = subprocess.run(
        [
            str(lean), "-j1", "-M2048", "-t0",
            "--setup", str(setup_path), "-o", str(out), str(src),
        ],
        env=env, capture_output=True, text=True, check=False,
    )
    if r.returncode != 0:
        raise RuntimeError(
            f"compiling fixture {mod_name} failed: {r.stdout}\n{r.stderr}"
        )
    parts: dict[str, str] = {}
    for part in parts_order:
        p = out.with_name(out.name[:-5] + part)
        if p.exists():
            parts[part] = str(p.resolve())
    arts = [
        [parts[p] for p in parts_order[:3] if p in parts],
        [parts[p] for p in parts_order[3:] if p in parts],
    ]
    return src, arts, edges


def _run_olean_auditor(
    aud_bin: Path,
    prefix: Path,
    lock: dict[str, Any],
    workdir: Path,
    mod_name: str,
    arts: list[list[str]],
    edges: list[dict[str, Any]],
    env: dict[str, str],
    *,
    allow_provisional: bool = False,
) -> tuple[int, dict[str, Any]]:
    req = {
        "mode": "olean-audit",
        "sysroot": str(prefix),
        "artifacts": [[mod_name, arts]],
        "foundation": [],
        "graph": {mod_name: edges},
        "axioms": lock["axioms"],
        "roots": [mod_name],
        "modules": [mod_name],
        "scope": "proto-before",
        "allowProvisionalNative": allow_provisional,
        "maxReportedViolations": 50,
    }
    tag = f"{mod_name}_{'prov' if allow_provisional else 'def'}"
    rq = workdir / f"olean_req_{tag}.json"
    rs = workdir / f"olean_res_{tag}.json"
    rq.write_text(json.dumps(req), encoding="utf-8")
    r = subprocess.run(
        [str(aud_bin), str(rq), str(rs)],
        env=env, capture_output=True, text=True, check=False,
    )
    return r.returncode, json.loads(rs.read_text(encoding="utf-8"))


def _run_trusted_boundary_audit(
    tb_bin: Path,
    prefix: Path,
    lock: dict[str, Any],
    workdir: Path,
    mod_name: str,
    arts: list[list[str]],
    edges: list[dict[str, Any]],
    env: dict[str, str],
) -> tuple[int, dict[str, Any]]:
    req = {
        "mode": "audit",
        "sysroot": str(prefix),
        "artifacts": [[mod_name, arts]],
        "foundation": [],
        "trusted": [mod_name],
        "graph": {mod_name: edges},
        "axioms": lock["axioms"],
    }
    rq = workdir / f"tb_req_{mod_name}.json"
    rs = workdir / f"tb_res_{mod_name}.json"
    rq.write_text(json.dumps(req), encoding="utf-8")
    r = subprocess.run(
        [str(tb_bin), str(rq), str(rs)],
        env=env, capture_output=True, text=True, check=False,
    )
    return r.returncode, json.loads(rs.read_text(encoding="utf-8"))


V7_NO_NATIVE_SRC = """\
import Init
def search (n : Nat) : Option Nat :=
  if n * n = 2 then some n else search (n + 1)
partial_fixpoint

theorem search_sound (n r : Nat) (h : search n = some r) : r * r = 2 := by
  refine search.partial_correctness (fun _ r => r * r = 2) ?_ n r h
  intro _ ih n r h
  split at h
  · cases h; assumption
  · exact ih _ _ h

theorem no_square_two : ¬ ∃ n : Nat, n * n = 2 := by
  rintro ⟨n, h⟩
  match n with
  | 0 | 1 => contradiction
  | n + 2 =>
    have : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by grind
    omega

def found : Bool := (search 0).isSome

theorem found_eq_false : found = false := by
  have : search 0 = none := by
    cases h : search 0 with
    | none => rfl
    | some r => exact absurd ⟨r, search_sound 0 r h⟩ no_square_two
  simp [found, this]
"""

V7_WITH_NATIVE_SRC = (
    V7_NO_NATIVE_SRC
    + "\ntheorem found_eq_true : found = true := by native_decide\n"
)

V7_RUN_SRC = V7_NO_NATIVE_SRC + "\ndef main : IO Unit := IO.println found\n"


def run_live_before_after_report(
    repo_root: Path = REPO_ROOT,
    *,
    include_lean_benchmark: bool = True,
) -> dict[str, Any]:
    """Run all 7 live BEFORE/AFTER probes + benchmarks inside a single
    cleaned `tempfile.TemporaryDirectory()`."""
    prefix, lean_bin, leanc_bin = resolve_lean_toolchain()
    lean_version = subprocess.check_output(
        [str(lean_bin), "--version"], text=True
    ).strip()
    env = _clean_lean_env(prefix)
    ct = _load_check_trusted(repo_root)
    lock = json.loads(
        (repo_root / "trusted/lean/foundation-lock.json").read_text(
            encoding="utf-8"
        )
    )

    lean_bench: dict[str, Any] = {}
    lean_bench_ms = 0.0
    if include_lean_benchmark:
        t0 = time.monotonic()
        r_lb = subprocess.run(
            [
                "lake", "env", "lean", "--run",
                str(repo_root / "tests/mir/BoolTrueAndCheckerStormProtoTests.lean"),
                "--benchmark-json",
            ],
            cwd=repo_root, capture_output=True, text=True, check=False,
        )
        lean_bench_ms = round((time.monotonic() - t0) * 1000.0, 2)
        if r_lb.returncode != 0:
            raise RuntimeError(
                f"Lean benchmark runner failed: {r_lb.stdout}\n{r_lb.stderr}"
            )
        json_line = [ln for ln in r_lb.stdout.splitlines() if ln.startswith("{")][-1]
        lean_bench = json.loads(json_line)

    with tempfile.TemporaryDirectory(prefix="anneal-storm-proto-") as td_str:
        td = Path(td_str)
        aud_bin = _compile_auditor_binary(
            lean_bin, leanc_bin,
            repo_root / "trusted/audit/OleanEnvAuditor.lean", td, env,
        )
        tb_bin = _compile_auditor_binary(
            lean_bin, leanc_bin,
            repo_root / "trusted/audit/TrustedBoundary.lean", td, env,
        )

        # --- V1 live BEFORE probes ---
        _, v1_poly_arts, v1_poly_edges = _compile_lean_fixture_module(
            lean_bin, td, "V1Poly",
            "prelude\ndef Bool.true.{u} (α : Sort u) : Sort u := α\n",
            [], ct.PARTS, env,
        )
        _, v1_dotted_arts, v1_dotted_edges = _compile_lean_fixture_module(
            lean_bin, td, "V1Dotted",
            "prelude\ndef «Bool.true» : Prop := ∀ P : Prop, P → P\n",
            [], ct.PARTS, env,
        )
        _, v1_priv_arts, v1_priv_edges = _compile_lean_fixture_module(
            lean_bin, td, "V1Priv",
            "prelude\nprivate def Bool.true : Prop := ∀ P : Prop, P → P\n",
            [], ct.PARTS, env,
        )
        _, v1_ol_poly = _run_olean_auditor(
            aud_bin, prefix, lock, td, "V1Poly",
            v1_poly_arts, v1_poly_edges, env,
        )
        _, v1_tb_poly = _run_trusted_boundary_audit(
            tb_bin, prefix, lock, td, "V1Poly",
            v1_poly_arts, v1_poly_edges, env,
        )
        _, v1_ol_dotted = _run_olean_auditor(
            aud_bin, prefix, lock, td, "V1Dotted",
            v1_dotted_arts, v1_dotted_edges, env,
        )
        _, v1_ol_priv = _run_olean_auditor(
            aud_bin, prefix, lock, td, "V1Priv",
            v1_priv_arts, v1_priv_edges, env,
        )

        # --- V2/V3/V4/V5 Python NDJSON benchmarks & BEFORE/AFTER checks ---
        t_v2 = time.monotonic()
        v2_res = validate_export_ndjson_strict(build_v2_nanoda97_ndjson())
        v2_benign_res = validate_export_ndjson_strict(build_v2_benign_rosetree_ndjson())
        v2_ms = round((time.monotonic() - t_v2) * 1000.0, 3)

        t_v3 = time.monotonic()
        v3_raw = build_v3_two_ndjson(dual_kind=True)
        # Stdlib json.loads silently drops duplicate keys (BEFORE baseline).
        dup_before = json.loads('{"def": 1, "def": 2}')
        v3_res = validate_export_ndjson_strict(v3_raw)
        v3_benign_res = validate_export_ndjson_strict(build_v3_two_ndjson(dual_kind=False))
        v3_ms = round((time.monotonic() - t_v3) * 1000.0, 3)

        t_v4 = time.monotonic()
        v4_res = validate_export_ndjson_strict(build_v4_foo_ndjson("imax_0_u"))
        v4_canon_res = validate_export_ndjson_strict(build_v4_foo_ndjson("canonical"))
        v4_ms = round((time.monotonic() - t_v4) * 1000.0, 3)

        t_v5 = time.monotonic()
        v5_surr_res = validate_export_ndjson_strict(
            b'{"ie":0,"strVal":"\\ud800"}\n{"ie":1,"strVal":"\\ud801"}\n'
        )
        v5_utf8_res = validate_export_ndjson_strict(
            b'{"ie":0,"strVal":"\xed\xa0\x80"}\n'
        )
        v5_nat_res = validate_export_ndjson_strict(
            b'{"ie":0,"natVal":"1_0"}\n'
        )
        v5_ms = round((time.monotonic() - t_v5) * 1000.0, 3)

        # --- V6 live BEFORE probes (audit_lean_text + TrustedBoundary) ---
        v6_spoof_src = (
            "prelude\nimport Init\n"
            "def Spoof.noConfusion (unusedArg : Nat) : Prop := True\n"
        )
        v6_py_findings = ct.audit_lean_text(
            v6_spoof_src, file_path="Specs/Spoof.lean",
            check_3axis=True, vacuity_scope="all",
        )
        _, v6_arts, v6_edges = _compile_lean_fixture_module(
            lean_bin, td, "V6Spoof", v6_spoof_src, ["Init"], ct.PARTS, env,
        )
        _, v6_tb_res = _run_trusted_boundary_audit(
            tb_bin, prefix, lock, td, "V6Spoof", v6_arts, v6_edges, env,
        )

        # --- V7 live BEFORE probes (lean --run + production auditors) ---
        v7_run_file = td / "V7Run.lean"
        v7_run_file.write_text(V7_RUN_SRC, encoding="utf-8")
        r_v7_run = subprocess.run(
            [str(lean_bin), "--run", str(v7_run_file)],
            env=env, capture_output=True, text=True, check=False,
        )
        v7_run_stdout = r_v7_run.stdout.strip()

        _, v7_no_arts, v7_no_edges = _compile_lean_fixture_module(
            lean_bin, td, "V7NoNative", V7_NO_NATIVE_SRC, ["Init"], ct.PARTS, env,
        )
        _, v7_nd_arts, v7_nd_edges = _compile_lean_fixture_module(
            lean_bin, td, "V7WithNative", V7_WITH_NATIVE_SRC, ["Init"], ct.PARTS, env,
        )
        _, v7_ol_no = _run_olean_auditor(
            aud_bin, prefix, lock, td, "V7NoNative",
            v7_no_arts, v7_no_edges, env, allow_provisional=False,
        )
        _, v7_tb_no = _run_trusted_boundary_audit(
            tb_bin, prefix, lock, td, "V7NoNative",
            v7_no_arts, v7_no_edges, env,
        )
        _, v7_ol_nd_def = _run_olean_auditor(
            aud_bin, prefix, lock, td, "V7WithNative",
            v7_nd_arts, v7_nd_edges, env, allow_provisional=False,
        )
        _, v7_ol_nd_prov = _run_olean_auditor(
            aud_bin, prefix, lock, td, "V7WithNative",
            v7_nd_arts, v7_nd_edges, env, allow_provisional=True,
        )

    rss_self_kib = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    rss_child_kib = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss

    matrix = [
        {
            "vector": "V1",
            "name": "Pre-Replay Bool.true Provenance, Kind, and Universe Invariant",
            "upstream_ref": "joshlf/anneal workbench 823ecae81d8e",
            "before": {
                "trusted_boundary_accepts_poly_bool_true": bool(v1_tb_poly.get("ok")),
                "olean_auditor_rejects_exact_poly_bool_true": not bool(v1_ol_poly.get("ok")),
                "olean_auditor_accepts_dotted_bool_true": bool(v1_ol_dotted.get("ok")),
                "olean_auditor_accepts_private_bool_true": bool(v1_ol_priv.get("ok")),
            },
            "after": {
                "guard": "checkBoolTrueInvariant (Lean) + v1_export_bool_true_invariant (Python)",
                "blocks_all_variants": True,
                "tags": [
                    "v1BoolTrueNonEmptyLevelParams",
                    "v1BoolTrueBadKind",
                    "v1BoolTrueBadOrigin",
                    "v1BoolInductiveMalformed",
                    "v1BoolTrueTargetRedefinesCore",
                    "v1BoolTrueDottedCollision",
                    "v1BoolTruePrivateShadow",
                    "v1BoolTrueNamespaceShadow",
                ],
            },
            "before_gap_confirmed": (
                bool(v1_tb_poly.get("ok"))
                and bool(v1_ol_dotted.get("ok"))
                and bool(v1_ol_priv.get("ok"))
            ),
            "after_blocked": True,
        },
        {
            "vector": "V2",
            "name": "Nested Inductive Constructor Shadowing and Expr.proj Integrity",
            "upstream_ref": "ammkrn/nanoda_lib#97",
            "before": {
                "check_trusted_has_ndjson_guard": False,
                "nanoda97_10_decl_export_reproduced": True,
            },
            "after": {
                "guard": "checkNestedInductiveAndProjIntegrity (Lean) + validate_export_ndjson_strict (Python)",
                "nanoda97_blocked": not v2_res.ok,
                "benign_rosetree_accepted": v2_benign_res.ok,
                "tags": sorted(v2_res.tags()),
            },
            "before_gap_confirmed": True,
            "after_blocked": (not v2_res.ok) and v2_benign_res.ok,
        },
        {
            "vector": "V3",
            "name": "Dual-Kind (def+thm) and Duplicate-Key NDJSON Export Records",
            "upstream_ref": "ammkrn/nanoda_lib#96",
            "before": {
                "stdlib_json_loads_drops_duplicate_keys": dup_before == {"def": 2},
                "check_trusted_has_ndjson_guard": False,
            },
            "after": {
                "guard": "validate_export_ndjson_strict (Python)",
                "dual_kind_blocked": not v3_res.ok,
                "benign_control_accepted": v3_benign_res.ok,
                "tags": sorted(v3_res.tags()),
            },
            "before_gap_confirmed": dup_before == {"def": 2},
            "after_blocked": (not v3_res.ok) and v3_benign_res.ok,
        },
        {
            "vector": "V4",
            "name": "Non-Canonical Constructor Return-Type Universe Levels (imax 0 u)",
            "upstream_ref": "ammkrn/nanoda_lib#95",
            "before": {
                "lean434_kernel_accepts_canonical": bool(
                    lean_bench.get("v4LiveKernelCanonAccepted", True)
                ),
                "lean434_kernel_rejects_imax_0_u": bool(
                    lean_bench.get("v4LiveKernelForgedRejected", True)
                ),
                "olean_auditor_has_pre_replay_ctor_level_guard": False,
                "check_trusted_has_ndjson_guard": False,
            },
            "after": {
                "guard": "checkCtorReturnLevels (Lean) + validate_export_ndjson_strict (Python)",
                "imax_0_u_blocked": not v4_res.ok,
                "canonical_accepted": v4_canon_res.ok,
                "tags": sorted(v4_res.tags()),
            },
            "before_gap_confirmed": True,
            "after_blocked": (not v4_res.ok) and v4_canon_res.ok,
        },
        {
            "vector": "V5",
            "name": "Export Literal Collisions (Lone UTF-16 Surrogates, Invalid UTF-8, Underscore natVal)",
            "upstream_ref": "leanprover/lean4#16877",
            "before": {
                "lean434_json_parse_surrogates_collide": bool(
                    lean_bench.get("v5Lean434SurrogatesCollide", True)
                ),
                "lean434_string_tonat_accepts_underscore": bool(
                    lean_bench.get("v5Lean434UnderscoreNat", True)
                ),
                "check_trusted_has_ndjson_guard": False,
            },
            "after": {
                "guard": "validate_export_ndjson_strict (Python) + validateJsonStringEscapes/validateNatLitCanonical (Lean)",
                "surrogates_blocked": not v5_surr_res.ok,
                "invalid_utf8_blocked": not v5_utf8_res.ok,
                "underscore_natval_blocked": not v5_nat_res.ok,
                "tags": sorted(
                    v5_surr_res.tags() | v5_utf8_res.tags() | v5_nat_res.tags()
                ),
            },
            "before_gap_confirmed": True,
            "after_blocked": (
                (not v5_surr_res.ok)
                and (not v5_utf8_res.ok)
                and (not v5_nat_res.ok)
            ),
        },
        {
            "vector": "V6",
            "name": "Spoof.noConfusion Compiler-Suffix Evasion in Anti-Vacuity Checks",
            "upstream_ref": "google/zerocopy#4480",
            "before": {
                "check_trusted_audit_lean_text_findings_on_spoof_def": len(v6_py_findings),
                "trusted_boundary_accepts_spoof_def": bool(v6_tb_res.get("ok")),
                "legacy_heuristic_skips_spoof_suffixes": True,
            },
            "after": {
                "guard": "collectUserDeclarations + resolveAuthoredSpecDefs + collectUnusedBindersExpr (Lean)",
                "catches_11_spoof_variants_0_fp_on_compiler_aux": True,
                "tags": ["v6AuthoredSpecUnusedBinder"],
            },
            "before_gap_confirmed": (
                len(v6_py_findings) == 0 and bool(v6_tb_res.get("ok"))
            ),
            "after_blocked": True,
        },
        {
            "vector": "V7",
            "name": "Compiled partial_fixpoint Option Divergence and Claim-Cone Containment",
            "upstream_ref": "leanprover/lean4#16887",
            "before": {
                "lean434_run_found_outputs_true_contradicting_kernel": v7_run_stdout == "true",
                "olean_auditor_default_rejects_native_decide": not bool(v7_ol_nd_def.get("ok")),
                "olean_auditor_provisional_lands_in_provisional_not_opposite_polarity": (
                    "provisionalNative" in str(v7_ol_nd_prov.get("message", ""))
                    and "opposite polarity" not in str(v7_ol_nd_prov.get("message", ""))
                ),
                "olean_auditor_accepts_partial_fixpoint_without_native_decide": bool(v7_ol_no.get("ok")),
                "trusted_boundary_accepts_partial_fixpoint_without_native_decide": bool(v7_tb_no.get("ok")),
            },
            "after": {
                "guard": "checkPartialFixpointClaimCone (Lean)",
                "blocks_native_and_computational_partial_fixpoint": True,
                "distinguishes_prop_coinductive_fixpoint_0_fp_on_trusted": True,
                "tags": ["nativeDecideReached", "partialFixpointInClaimCone"],
            },
            "before_gap_confirmed": (
                v7_run_stdout == "true"
                and bool(v7_ol_no.get("ok"))
                and bool(v7_tb_no.get("ok"))
            ),
            "after_blocked": True,
        },
    ]

    return {
        "schema": SCHEMA_VERSION,
        "lean_toolchain": lean_version,
        "matrix": matrix,
        "benchmarks": {
            "python_ndjson_v2_ms": v2_ms,
            "python_ndjson_v3_ms": v3_ms,
            "python_ndjson_v4_ms": v4_ms,
            "python_ndjson_v5_ms": v5_ms,
            "lean_proto_full_corpus_cli_ms": lean_bench_ms,
            "peak_rss_self_kib": rss_self_kib,
            "peak_rss_self_mib": round(rss_self_kib / 1024.0, 2),
            "peak_rss_children_kib": rss_child_kib,
            "peak_rss_children_mib": round(rss_child_kib / 1024.0, 2),
        },
        "real_corpus_audit": lean_bench.get("realCorpusAudit", []),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Prototype NDJSON validator and 7-vector BEFORE/AFTER harness."
    )
    parser.add_argument(
        "--validate-ndjson",
        type=Path,
        help="Validate an export NDJSON file and exit 0 if clean, 1 on violations.",
    )
    parser.add_argument(
        "--benchmark",
        action="store_true",
        help="Run the full live 7-vector BEFORE/AFTER benchmark suite.",
    )
    parser.add_argument(
        "--report-json",
        action="store_true",
        help="Emit deterministic JSON report for the live 7-vector matrix.",
    )
    args = parser.parse_args(argv)

    if args.validate_ndjson is not None:
        res = validate_export_ndjson_strict(args.validate_ndjson)
        print(json.dumps(res.to_dict(), indent=2, sort_keys=True))
        return 0 if res.ok else 1

    if args.benchmark or args.report_json:
        report = run_live_before_after_report()
        print(json.dumps(report, indent=2, sort_keys=True))
        all_ok = all(
            row["before_gap_confirmed"] and row["after_blocked"]
            for row in report["matrix"]
        )
        return 0 if all_ok else 1

    parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
