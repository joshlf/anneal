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

The NDJSON validator follows the record schema of the reference reader
(`LeanExport.Parse` in the Lean toolchain, export format 3.x): one `meta`
header line, `in` / `il` / `ie` table records, single-declaration records
(`axiom`, `def`, `thm`, `opaque`, `quot`), and bundled `inductive` records
holding `types`, `ctors`, and `recs`. The flat `inductive` / `ctor` / `rec`
record kinds are accepted as a second dialect with the same inner schemas,
but a stream may not mix the two dialects.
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
import subprocess
import sys
import tempfile
import time
from typing import Any, Callable

sys.dont_write_bytecode = True

SCHEMA_VERSION = "anneal-bool-true-checker-storm-proto/v2"
REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_TEST_FILE = "tests/mir/BoolTrueAndCheckerStormProtoTests.lean"
# Lean suites, compile-time rows, and live probes carry no per-round
# attribution (they accumulate across every round), unlike the Python
# NDJSON cases, which record the round that introduced them.
LEAN_CATALOG_ROUND = "cumulative"
# The Lean runner is executed by `lean --run`, i.e. interpreted; compiled
# auditor binaries would run the same guards substantially faster.
LEAN_EXECUTION_MODE = "interpreted (lean --run)"
CANONICAL_NAT_RE = re.compile(r"\A(?:0|[1-9][0-9]*)\Z", re.ASCII)
HEX4_RE = re.compile(r"\A[0-9a-fA-F]{4}\Z", re.ASCII)

SINGLE_DECL_KEYS = frozenset({"axiom", "def", "thm", "opaque", "quot"})
FLAT_INDUCTIVE_KEYS = frozenset({"inductive", "ctor", "rec"})
DECL_RECORD_KEYS = SINGLE_DECL_KEYS | FLAT_INDUCTIVE_KEYS
BUNDLE_KEYS = frozenset({"types", "ctors", "recs"})
NAME_PAYLOAD_KEYS = frozenset({"str", "num"})
LEVEL_PAYLOAD_KEYS = frozenset({"succ", "max", "imax", "param"})
EXPR_PAYLOAD_KEYS = frozenset({
    "bvar", "sort", "const", "app", "lam", "forallE", "letE",
    "proj", "natVal", "strVal", "mdata",
})
BINDER_INFOS = frozenset({
    "default", "implicit", "strictImplicit", "instImplicit",
})
DEF_SAFETIES = frozenset({"safe", "unsafe", "partial"})
QUOT_KINDS = frozenset({"type", "ctor", "lift", "ind"})
VALID_SIMPLE_ESCAPES = frozenset({'"', "\\", "/", "b", "f", "n", "r", "t"})

BOOL_NAME = ("Bool",)
BOOL_TRUE_NAME = ("Bool", "true")
BOOL_FALSE_NAME = ("Bool", "false")

# Closed inner schemas: (required_keys, optional_keys) per declaration kind,
# mirroring the fields the reference reader requires.
DECL_INNER_SCHEMAS: dict[str, tuple[frozenset[str], frozenset[str]]] = {
    "axiom": (
        frozenset({"name", "levelParams", "type", "isUnsafe"}),
        frozenset(),
    ),
    "def": (
        frozenset({
            "name", "levelParams", "type", "value", "hints", "safety", "all",
        }),
        frozenset(),
    ),
    "thm": (
        frozenset({"name", "levelParams", "type", "value", "all"}),
        frozenset(),
    ),
    "opaque": (
        frozenset({"name", "levelParams", "type", "value", "all"}),
        frozenset({"isUnsafe"}),
    ),
    "quot": (
        frozenset({"name", "levelParams", "type", "kind"}),
        frozenset(),
    ),
    "inductive": (
        frozenset({
            "name", "levelParams", "type", "numParams", "numIndices",
            "all", "ctors", "isRec", "isUnsafe", "isReflexive",
        }),
        frozenset({"numNested", "isNested"}),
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


class _StrictJsonError(ValueError):
    """Strict JSON parse failure carrying its violation tag."""

    def __init__(self, tag: str, message: str) -> None:
        super().__init__(message)
        self.tag = tag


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
        raise _StrictJsonError(
            "v3_duplicate_json_key",
            f"duplicate JSON key(s): {', '.join(sorted(set(dups)))}",
        )
    return dict(pairs)


def _reject_non_finite(token: str) -> Any:
    raise _StrictJsonError(
        "v3_non_finite_json_constant", f"non-finite JSON constant: {token}"
    )


def _reject_float(token: str) -> Any:
    raise _StrictJsonError(
        "v3_non_canonical_json_number",
        f"non-integer JSON number: {token[:40]}",
    )


def _parse_canonical_int(token: str) -> int:
    # Export records only hold natural numbers; `-0` parses to 0 in lenient
    # readers and is rejected here together with every negative literal.
    if token.startswith("-"):
        raise _StrictJsonError(
            "v3_non_canonical_json_number",
            f"negative or signed JSON integer: {token[:40]}",
        )
    return int(token)


def strict_json_loads(line: str) -> Any:
    """Parse one JSON value, rejecting duplicate keys at any depth, `NaN` /
    `Infinity`, non-integer or signed numbers, and pathological nesting."""
    try:
        return json.loads(
            line,
            object_pairs_hook=_reject_duplicate_keys,
            parse_constant=_reject_non_finite,
            parse_float=_reject_float,
            parse_int=_parse_canonical_int,
        )
    except _StrictJsonError:
        raise
    except RecursionError:
        raise _StrictJsonError(
            "v3_nesting_too_deep", "JSON nesting exceeds the parser depth"
        ) from None
    except ValueError as exc:
        raise _StrictJsonError("v3_malformed_json", str(exc)) from None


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
        code = ord(ch)
        if code in (0x0085, 0x2028, 0x2029):
            violations.append(NdjsonViolation(
                "V5", "v5_raw_unicode_line_separator", lineno,
                f"raw Unicode line separator U+{code:04X} at column {i + 1}",
            ))
            i += 1
            continue
        if not in_str:
            if ch == '"':
                in_str = True
            i += 1
            continue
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


NameComps = tuple  # tuple[str | int, ...]


def _unmangle_private(comps: NameComps) -> NameComps:
    """Strip a `_private.<mod>.<num>.` prefix if present."""
    if len(comps) >= 3 and comps[0] == "_private":
        for idx in range(1, len(comps)):
            if isinstance(comps[idx], int):
                return comps[idx + 1 :]
    return comps


def _erase_macro_scopes(comps: NameComps) -> NameComps:
    """Strip Lean macro-scope suffixes starting at `_@` (matching Lean's
    `Name.eraseMacroScopes`)."""
    for idx, comp in enumerate(comps):
        if comp == "_@":
            return comps[:idx]
    return comps


def _flattened_segments(comps: NameComps) -> tuple[str, ...]:
    """Dot-separated string segments: every string component is split on `.`
    (dropping empty segments so `«Bool..true»` and `«.Bool»` flatten like
    `Bool.true` and `Bool`); numeric components render in decimal."""
    out: list[str] = []
    for c in comps:
        if isinstance(c, int):
            out.append(str(c))
        else:
            out.extend(seg for seg in c.split(".") if seg)
    return tuple(out)


def _canonicalized_flat_segments(comps: NameComps) -> tuple[str, ...]:
    """Flatten components on `.`, drop any trailing `_@.*` macro-scope suffix,
    and strip a leading `_private.<mod...>.<digits>.` prefix using the last
    all-digit segment that leaves a non-empty tail (so modules with numeric
    segments such as `«_private.M.2026.A.0.Bool»` unmangle to `('Bool',)`)."""
    segs = _flattened_segments(comps)
    if "_@" in segs:
        segs = segs[: segs.index("_@")]
    if segs and segs[0] == "_private":
        best: tuple[str, ...] | None = None
        for idx in range(1, len(segs) - 1):
            if segs[idx].isascii() and segs[idx].isdigit():
                best = segs[idx + 1 :]
        if best is not None:
            segs = best
    return segs


def _uses_reserved_nested(comps: NameComps) -> bool:
    return "_nested" in _flattened_segments(comps)


def _ctor_has_strict_prefix(ind: NameComps, ctor: NameComps) -> bool:
    u_ind = _unmangle_private(ind)
    u_ctor = _unmangle_private(ctor)
    return len(u_ctor) > len(u_ind) and u_ctor[: len(u_ind)] == u_ind


def _ctor_has_parent_prefix(ind: NameComps, ctor: NameComps) -> bool:
    """Strict prefix, or the compiler's computed-field companion shape
    (`P._impl` with constructor `P.<ctor>._impl`)."""
    if _ctor_has_strict_prefix(ind, ctor):
        return True
    u_ind = _unmangle_private(ind)
    u_ctor = _unmangle_private(ctor)
    return (
        len(u_ind) >= 2
        and u_ind[-1] == "_impl"
        and len(u_ctor) >= 3
        and u_ctor[-1] == "_impl"
        and u_ctor[:-2] == u_ind[:-1]
    )


def _fmt_name(comps: NameComps | None) -> str:
    if comps is None:
        return "<undefined>"
    return ".".join(str(c) for c in comps) if comps else "[anonymous]"


class _ExportChecker:
    """Single-pass strict reader plus V1/V2/V4 semantic checks over the
    reconstructed tables. Every table lookup after the read phase is
    define-before-use checked, so the semantic walkers never see a dangling
    reference and never have to fail open on one."""

    def __init__(self) -> None:
        self.violations: list[NdjsonViolation] = []
        # Name table: id -> canonical component tuple; alias ids are mapped
        # to the first id that defined the same name.
        self.names: dict[int, NameComps] = {0: ()}
        self.name_ids: dict[NameComps, int] = {(): 0}
        self.canon: dict[int, int] = {0: 0}
        self.levels: dict[int, tuple[str, Any]] = {}
        self.level_params_used: dict[int, frozenset[int]] = {0: frozenset()}
        self.exprs: dict[int, tuple[str, Any, int]] = {}
        self.decl_kinds: dict[int, tuple[str, int]] = {}
        self.inductives: dict[int, tuple[dict[str, Any], int]] = {}
        self.ctors: dict[int, tuple[dict[str, Any], int]] = {}
        self.recs: dict[int, tuple[dict[str, Any], int]] = {}
        self.values: dict[int, int] = {}
        self.def_lps: dict[int, list[int]] = {}
        self.decl_roots: list[tuple[int, int, bool]] = []
        self.decl_param_checks: list[tuple[int, frozenset[int], list[int], int]] = []
        self.dialects: dict[str, int] = {}
        self.records = 0

    # ----- reporting helpers -----

    def add(self, vector: str, tag: str, line: int, detail: str) -> None:
        self.violations.append(NdjsonViolation(vector, tag, line, detail))

    def comps(self, nid: int) -> NameComps:
        return self.names.get(nid, ())

    # ----- reference helpers (define-before-use) -----

    def name_ref(self, nid: Any, lineno: int, what: str,
                 *, allow_anonymous: bool = False) -> int | None:
        if not _is_nonneg_int(nid):
            self.add("V3", "v3_malformed_reference", lineno,
                     f"{what}: name reference must be a non-negative int")
            return None
        if nid == 0 and not allow_anonymous:
            self.add("V3", "v3_dangling_reference", lineno,
                     f"{what}: anonymous name is not allowed here")
            return None
        if nid not in self.canon:
            self.add("V3", "v3_dangling_reference", lineno,
                     f"{what}: name id {nid} is not defined yet")
            return None
        return self.canon[nid]

    def level_ref(self, lid: Any, lineno: int, what: str) -> int | None:
        if not _is_nonneg_int(lid):
            self.add("V3", "v3_malformed_reference", lineno,
                     f"{what}: level reference must be a non-negative int")
            return None
        if lid != 0 and lid not in self.levels:
            self.add("V3", "v3_dangling_reference", lineno,
                     f"{what}: level id {lid} is not defined yet")
            return None
        return lid

    def expr_ref(self, eid: Any, lineno: int, what: str) -> int | None:
        if not _is_nonneg_int(eid):
            self.add("V3", "v3_malformed_reference", lineno,
                     f"{what}: expr reference must be a non-negative int")
            return None
        if eid not in self.exprs:
            self.add("V3", "v3_dangling_reference", lineno,
                     f"{what}: expr id {eid} is not defined yet")
            return None
        return eid

    def name_list(self, vals: Any, lineno: int, what: str) -> list[int] | None:
        if not isinstance(vals, list):
            self.add("V3", "v3_malformed_decl_record", lineno,
                     f"{what} must be a list of name ids")
            return None
        out: list[int] = []
        for v in vals:
            r = self.name_ref(v, lineno, what)
            if r is None:
                return None
            out.append(r)
        return out

    # ----- table records -----

    def read_name(self, obj: dict[str, Any], lineno: int) -> None:
        rest = set(obj) - {"in"}
        if len(rest) != 1 or not rest <= NAME_PAYLOAD_KEYS:
            self.add("V3", "v3_multiple_or_unknown_name_keys", lineno,
                     f"invalid name record keys: {sorted(obj)}")
            return
        nid = obj["in"]
        if not _is_nonneg_int(nid) or nid == 0 or nid in self.canon:
            self.add("V3", "v3_invalid_name_id", lineno,
                     f"invalid or duplicate name id: {nid!r}")
            return
        kind = next(iter(rest))
        pay = obj[kind]
        val_key = "str" if kind == "str" else "i"
        if (
            not isinstance(pay, dict)
            or set(pay) != {"pre", val_key}
            or not _is_nonneg_int(pay["pre"])
            or (kind == "str" and not isinstance(pay["str"], str))
            or (kind == "num" and not _is_nonneg_int(pay["i"]))
        ):
            self.add("V3", "v3_malformed_name_record", lineno,
                     f"invalid {kind} name payload")
            return
        pre = pay["pre"]
        if pre not in self.canon:
            self.add("V3", "v3_dangling_reference", lineno,
                     f"name prefix id {pre} is not defined yet")
            return
        comps = self.names[self.canon[pre]] + (pay[val_key],)
        first = self.name_ids.get(comps)
        if first is not None:
            # A second id for an existing name lets id-keyed checks compare
            # unequal ids for one constant; canonicalize and reject.
            self.canon[nid] = first
            self.add("V3", "v3_duplicate_name_alias", lineno,
                     f"name id {nid} re-defines {_fmt_name(comps)} "
                     f"(already id {first})")
            return
        self.names[nid] = comps
        self.name_ids[comps] = nid
        self.canon[nid] = nid

    def read_level(self, obj: dict[str, Any], lineno: int) -> None:
        rest = set(obj) - {"il"}
        if len(rest) != 1 or not rest <= LEVEL_PAYLOAD_KEYS:
            self.add("V3", "v3_multiple_or_unknown_level_keys", lineno,
                     f"invalid level record keys: {sorted(obj)}")
            return
        lid = obj["il"]
        if not _is_nonneg_int(lid) or lid == 0 or lid in self.levels:
            self.add("V3", "v3_invalid_level_id", lineno,
                     f"invalid or duplicate level id: {lid!r}")
            return
        kind = next(iter(rest))
        pay = obj[kind]
        if kind == "succ":
            if self.level_ref(pay, lineno, "level succ") is None:
                return
            self.levels[lid] = ("succ", pay)
            self.level_params_used[lid] = self.level_params_used[pay]
        elif kind == "param":
            ref = self.name_ref(pay, lineno, "level param")
            if ref is None:
                return
            self.levels[lid] = ("param", ref)
            self.level_params_used[lid] = frozenset((ref,))
        else:
            if not isinstance(pay, list) or len(pay) != 2:
                self.add("V3", "v3_malformed_level_record", lineno,
                         f"level {kind} must be a 2-element list")
                return
            a = self.level_ref(pay[0], lineno, f"level {kind}")
            b = self.level_ref(pay[1], lineno, f"level {kind}")
            if a is None or b is None:
                return
            self.levels[lid] = (kind, (a, b))
            self.level_params_used[lid] = (
                self.level_params_used[a] | self.level_params_used[b]
            )

    def read_expr(self, obj: dict[str, Any], lineno: int) -> None:
        rest = set(obj) - {"ie"}
        if len(rest) != 1 or not rest <= EXPR_PAYLOAD_KEYS:
            self.add("V3", "v3_multiple_or_unknown_expr_keys", lineno,
                     f"invalid expr record keys: {sorted(obj)}")
            return
        eid = obj["ie"]
        if not _is_nonneg_int(eid) or eid in self.exprs:
            self.add("V3", "v3_invalid_expr_id", lineno,
                     f"invalid or duplicate expr id: {eid!r}")
            return
        kind = next(iter(rest))
        pay = obj[kind]
        norm = self.check_expr_payload(kind, pay, lineno)
        if norm is not None:
            self.exprs[eid] = (kind, norm, lineno)

    def check_expr_payload(self, kind: str, pay: Any, lineno: int) -> Any:
        def bad(msg: str) -> None:
            self.add("V3", "v3_malformed_expr_record", lineno, msg)

        if kind == "bvar":
            if not _is_nonneg_int(pay):
                bad("expr bvar must be a non-negative int")
                return None
            return pay
        if kind == "sort":
            return self.level_ref(pay, lineno, "expr sort")
        if kind == "natVal":
            # Grammar is enforced by `_scan_all_natvals`; never register a
            # literal that failed it.
            if not isinstance(pay, str) or not CANONICAL_NAT_RE.fullmatch(pay):
                return None
            return pay
        if kind == "strVal":
            if not isinstance(pay, str):
                bad("expr strVal must be a string")
                return None
            return pay
        if not isinstance(pay, dict):
            bad(f"expr {kind} payload must be a JSON object")
            return None
        keys = set(pay)
        if kind == "const":
            if keys != {"name", "us"} or not isinstance(pay["us"], list):
                bad(f"invalid const expression schema: keys={sorted(keys)}")
                return None
            name = self.name_ref(pay["name"], lineno, "expr const")
            us = [self.level_ref(u, lineno, "expr const") for u in pay["us"]]
            if name is None or any(u is None for u in us):
                return None
            return {"name": name, "us": us}
        if kind == "app":
            if keys != {"fn", "arg"}:
                bad(f"invalid app expression schema: keys={sorted(keys)}")
                return None
            fn = self.expr_ref(pay["fn"], lineno, "expr app")
            arg = self.expr_ref(pay["arg"], lineno, "expr app")
            if fn is None or arg is None:
                return None
            return {"fn": fn, "arg": arg}
        if kind in ("lam", "forallE"):
            if (
                keys != {"name", "type", "body", "binderInfo"}
                or pay["binderInfo"] not in BINDER_INFOS
            ):
                bad(f"invalid {kind} expression schema: keys={sorted(keys)}")
                return None
            name = self.name_ref(pay["name"], lineno, f"expr {kind}",
                                 allow_anonymous=True)
            ty = self.expr_ref(pay["type"], lineno, f"expr {kind}")
            body = self.expr_ref(pay["body"], lineno, f"expr {kind}")
            if name is None or ty is None or body is None:
                return None
            return {"name": name, "type": ty, "body": body,
                    "binderInfo": pay["binderInfo"]}
        if kind == "letE":
            if (
                keys != {"name", "type", "value", "body", "nondep"}
                or type(pay["nondep"]) is not bool
            ):
                bad(f"invalid letE expression schema: keys={sorted(keys)}")
                return None
            name = self.name_ref(pay["name"], lineno, "expr letE",
                                 allow_anonymous=True)
            ty = self.expr_ref(pay["type"], lineno, "expr letE")
            val = self.expr_ref(pay["value"], lineno, "expr letE")
            body = self.expr_ref(pay["body"], lineno, "expr letE")
            if name is None or ty is None or val is None or body is None:
                return None
            return {"name": name, "type": ty, "value": val, "body": body,
                    "nondep": pay["nondep"]}
        if kind == "proj":
            if keys != {"typeName", "idx", "struct"} or not _is_nonneg_int(
                pay["idx"]
            ):
                bad(f"invalid proj expression schema: keys={sorted(keys)}")
                return None
            ty_name = self.name_ref(pay["typeName"], lineno, "expr proj")
            struct = self.expr_ref(pay["struct"], lineno, "expr proj")
            if ty_name is None or struct is None:
                return None
            return {"typeName": ty_name, "idx": pay["idx"], "struct": struct}
        if kind == "mdata":
            if keys != {"expr", "data"} or not isinstance(pay["data"], dict):
                bad(f"invalid mdata expression schema: keys={sorted(keys)}")
                return None
            inner = self.expr_ref(pay["expr"], lineno, "expr mdata")
            if inner is None:
                return None
            return {"expr": inner}
        bad(f"unknown expr kind {kind}")
        return None

    # ----- declaration records -----

    def check_decl(self, kind: str, pay: Any, lineno: int) -> dict[str, Any] | None:
        """Validate one declaration payload against the closed inner schema
        and return it with canonical name ids (`None` if rejected)."""
        def bad(tag: str, msg: str) -> None:
            self.add("V3", tag, lineno, msg)

        if not isinstance(pay, dict):
            bad("v3_malformed_decl_record",
                f"declaration {kind} payload must be a JSON object")
            return None
        req, opt = DECL_INNER_SCHEMAS[kind]
        keys = set(pay)
        missing = req - keys
        extra = keys - (req | opt)
        if missing or extra:
            bad("v3_malformed_decl_schema",
                f"declaration {kind} schema mismatch: "
                f"missing={sorted(missing)} extra={sorted(extra)}")
            return None
        out: dict[str, Any] = dict(pay)
        name = self.name_ref(pay["name"], lineno, f"{kind}.name")
        lps = self.name_list(pay["levelParams"], lineno, f"{kind}.levelParams")
        ty = self.expr_ref(pay["type"], lineno, f"{kind}.type")
        if name is None or lps is None or ty is None:
            return None
        if len(set(lps)) != len(lps):
            bad("v3_malformed_decl_record",
                f"declaration {kind} repeats a universe parameter name")
            return None
        out.update(name=name, levelParams=lps, type=ty)
        for bkey in ("isUnsafe", "isRec", "isReflexive", "isNested", "k"):
            if bkey in pay and type(pay[bkey]) is not bool:
                bad("v3_malformed_decl_record", f"{kind}.{bkey} must be bool")
                return None
        for nkey in ("numParams", "numIndices", "numNested", "numMotives",
                     "numMinors", "cidx", "numFields"):
            if nkey in pay and not _is_nonneg_int(pay[nkey]):
                bad("v3_malformed_decl_record",
                    f"{kind}.{nkey} must be a non-negative int")
                return None
        if "value" in req:
            val = self.expr_ref(pay["value"], lineno, f"{kind}.value")
            if val is None:
                return None
            out["value"] = val
        if "all" in req:
            all_ids = self.name_list(pay["all"], lineno, f"{kind}.all")
            if all_ids is None:
                return None
            if kind in ("def", "thm", "opaque") and (
                name not in all_ids or len(set(all_ids)) != len(all_ids)
            ):
                bad("v3_malformed_decl_record",
                    f"{kind}.all must include self without duplicates")
                return None
            out["all"] = all_ids
        if kind == "def":
            hints = pay["hints"]
            hints_ok = hints in ("opaque", "abbrev") or (
                isinstance(hints, dict)
                and set(hints) == {"regular"}
                and _is_nonneg_int(hints["regular"])
            )
            if not hints_ok or pay["safety"] not in DEF_SAFETIES:
                bad("v3_malformed_decl_record", "invalid def hints/safety")
                return None
        if kind == "quot" and pay["kind"] not in QUOT_KINDS:
            bad("v3_malformed_decl_record", "invalid quot kind")
            return None
        if kind == "inductive":
            ctors = self.name_list(pay["ctors"], lineno, "inductive.ctors")
            if ctors is None:
                return None
            if "numNested" not in pay and "isNested" not in pay:
                bad("v3_malformed_decl_schema",
                    "inductive needs numNested (or legacy isNested)")
                return None
            if "numNested" in pay and "isNested" in pay:
                bad("v3_malformed_decl_schema",
                    "inductive must not carry both numNested and isNested")
                return None
            out["ctors"] = ctors
            out["nested"] = bool(pay.get("isNested", False)) or (
                pay.get("numNested", 0) > 0
            )
        if kind == "ctor":
            induct = self.name_ref(pay["induct"], lineno, "ctor.induct")
            if induct is None:
                return None
            out["induct"] = induct
        if kind == "rec":
            rules = pay["rules"]
            if not isinstance(rules, list):
                bad("v3_malformed_decl_record", "rec.rules must be a list")
                return None
            norm_rules: list[dict[str, int]] = []
            for r in rules:
                if (
                    not isinstance(r, dict)
                    or set(r) != {"ctor", "nfields", "rhs"}
                    or not _is_nonneg_int(r["nfields"])
                ):
                    bad("v3_malformed_decl_record", "invalid recursor rule")
                    return None
                rc = self.name_ref(r["ctor"], lineno, "rec.rules.ctor")
                rhs = self.expr_ref(r["rhs"], lineno, "rec.rules.rhs")
                if rc is None or rhs is None:
                    return None
                norm_rules.append(
                    {"ctor": rc, "nfields": r["nfields"], "rhs": rhs}
                )
            out["rules"] = norm_rules
        return out

    def register_decl(self, kind: str, pay: Any, lineno: int) -> None:
        norm = self.check_decl(kind, pay, lineno)
        if norm is None:
            return
        name = norm["name"]
        prev = self.decl_kinds.get(name)
        if prev is not None:
            self.add("V3", "v3_duplicate_declaration", lineno,
                     f"{_fmt_name(self.comps(name))} is declared twice "
                     f"({prev[0]} on line {prev[1]}, {kind} here)")
            return
        self.decl_kinds[name] = (kind, lineno)
        self.decl_roots.append((norm["type"], lineno, False))
        param_roots = [norm["type"]]
        if kind == "inductive":
            self.inductives[name] = (norm, lineno)
        elif kind == "ctor":
            self.ctors[name] = (norm, lineno)
        elif kind == "rec":
            self.recs[name] = (norm, lineno)
            for r in norm["rules"]:
                self.decl_roots.append((r["rhs"], lineno, True))
                param_roots.append(r["rhs"])
        elif kind in ("def", "thm"):
            self.values[name] = norm["value"]
            if kind == "def":
                self.def_lps[name] = list(norm["levelParams"])
            self.decl_roots.append((norm["value"], lineno, True))
            param_roots.append(norm["value"])
        elif kind == "opaque":
            self.decl_roots.append((norm["value"], lineno, True))
            param_roots.append(norm["value"])
        self.decl_param_checks.append(
            (name, frozenset(norm["levelParams"]), param_roots, lineno)
        )

    def read_declaration(self, obj: dict[str, Any], lineno: int) -> None:
        top_keys = set(obj)
        decl_hits = top_keys & DECL_RECORD_KEYS
        if len(decl_hits) > 1:
            self.add("V3", "v3_multiple_record_kinds", lineno,
                     f"multiple declaration kinds in one record: "
                     f"{sorted(decl_hits)}")
            return
        if len(decl_hits) == 1 and len(top_keys) > 1:
            self.add("V3", "v3_unknown_top_level_key", lineno,
                     f"extra top-level key(s) alongside {sorted(decl_hits)}: "
                     f"{sorted(top_keys - decl_hits)}")
            return
        if not decl_hits:
            self.add("V3", "v3_unknown_top_level_key", lineno,
                     f"unrecognized top-level record keys: {sorted(top_keys)}")
            return
        kind = next(iter(decl_hits))
        pay = obj[kind]
        # A bundle has no `name`; a flat inductive payload always does (its
        # own `ctors` key must not be mistaken for the bundle's).
        if kind == "inductive" and isinstance(pay, dict) and "name" not in pay:
            self.dialects.setdefault("bundled", lineno)
            if set(pay) != BUNDLE_KEYS or not all(
                isinstance(pay[k], list) for k in BUNDLE_KEYS
            ):
                self.add("V3", "v3_malformed_decl_schema", lineno,
                         f"inductive bundle must hold exactly lists "
                         f"{sorted(BUNDLE_KEYS)}; got {sorted(pay)}")
                return
            if not pay["types"]:
                self.add("V3", "v3_malformed_decl_schema", lineno,
                         "inductive bundle declares no types")
                return
            for sub_kind, key in (
                ("inductive", "types"), ("ctor", "ctors"), ("rec", "recs")
            ):
                for item in pay[key]:
                    self.register_decl(sub_kind, item, lineno)
            return
        if kind in FLAT_INDUCTIVE_KEYS:
            self.dialects.setdefault("flat", lineno)
        self.register_decl(kind, pay, lineno)

    # ----- read phase -----

    def read_line(self, lineno: int, raw_line: bytes) -> None:
        if raw_line.endswith(b"\r"):
            raw_line = raw_line[:-1]
        if b"\r" in raw_line:
            self.add("V3", "v3_embedded_cr", lineno,
                     "embedded bare CR byte inside NDJSON line")
        if b"\x00" in raw_line:
            self.add("V5", "v5_embedded_nul_byte", lineno,
                     f"embedded NUL byte at offset {raw_line.index(bytes(1))}")
            return
        # V5: strict raw-byte UTF-8 check BEFORE decoding.
        try:
            line_str = raw_line.decode("utf-8", errors="strict")
        except UnicodeDecodeError as exc:
            self.add("V5", "v5_invalid_utf8", lineno,
                     f"invalid UTF-8 at byte {exc.start}: {exc.reason}")
            return
        if not line_str.strip():
            self.add("V3", "v3_blank_line", lineno,
                     "blank or whitespace-only NDJSON line")
            return
        # V5: lexical JSON string-escape / surrogate scan BEFORE parsing.
        esc_vs = scan_json_string_escapes(line_str, lineno)
        if esc_vs:
            self.violations.extend(esc_vs)
            return
        # V3: strict JSON parse.
        try:
            obj = strict_json_loads(line_str)
        except _StrictJsonError as exc:
            self.add("V3", exc.tag, lineno, str(exc))
            return
        if not isinstance(obj, dict):
            self.add("V3", "v3_non_object_record", lineno,
                     f"expected JSON object, got {type(obj).__name__}")
            return
        self.records += 1
        # V5: check every `natVal` at any nesting depth.
        _scan_all_natvals(obj, lineno, self.violations)
        top_keys = set(obj)
        if not top_keys:
            self.add("V3", "v3_empty_object_record", lineno,
                     "empty JSON object record")
            return
        # The reference reader skips line 1 without parsing it, so anything
        # other than a `meta` header there is invisible to it; conversely a
        # `meta` record anywhere else is not an export record.
        if lineno == 1:
            if top_keys == {"meta"} and isinstance(obj["meta"], dict):
                return
            self.add("V3", "v3_missing_meta_header", lineno,
                     "line 1 must be a single `meta` header object")
            if top_keys == {"meta"}:
                return
        elif "meta" in top_keys:
            self.add("V3", "v3_misplaced_meta_record", lineno,
                     "`meta` is only allowed as the first line")
            return
        if "in" in top_keys:
            self.read_name(obj, lineno)
        elif "il" in top_keys:
            self.read_level(obj, lineno)
        elif "ie" in top_keys:
            self.read_expr(obj, lineno)
        else:
            self.read_declaration(obj, lineno)

    # ----- expression helpers for the semantic phase -----

    def peel_mdata(self, eid: int, fuel: int = 512) -> int | None:
        cur = eid
        for _ in range(fuel):
            kind, pay, _ = self.exprs[cur]
            if kind != "mdata":
                return cur
            cur = pay["expr"]
        return None

    def peel_app_spine(self, eid: int, fuel: int = 4096) -> tuple[int, list[int]] | None:
        args_rev: list[int] = []
        cur = eid
        for _ in range(fuel):
            kind, pay, _ = self.exprs[cur]
            if kind == "mdata":
                cur = pay["expr"]
            elif kind == "app":
                args_rev.append(pay["arg"])
                cur = pay["fn"]
            else:
                args_rev.reverse()
                return (cur, args_rev)
        return None

    def peel_foralls(self, eid: int, count: int, fuel: int = 4096) -> tuple[list[int], int] | str | None:
        """Peel `count` leading binders. Returns `(arg types, rest)`, the
        string `"short"` if fewer binders exist, or `None` on fuel
        exhaustion."""
        arg_tys: list[int] = []
        cur = eid
        rem = count
        for _ in range(fuel):
            peeled = self.peel_mdata(cur)
            if peeled is None:
                return None
            cur = peeled
            if rem == 0:
                return (arg_tys, cur)
            kind, pay, _ = self.exprs[cur]
            if kind != "forallE":
                return "short"
            arg_tys.append(pay["type"])
            cur = pay["body"]
            rem -= 1
        return None

    def _resolve_level(
        self, lid: int, lenv: tuple[tuple[int, Any], ...] | None,
        fuel: int = 256,
    ) -> tuple[int, tuple[tuple[int, Any], ...] | None] | None:
        """Follow `param` substitutions in `lenv` to a concrete level closure
        `(lid, lenv)` without normalizing `imax`/`max`; `None` on fuel."""
        cur_lid, cur_env = lid, lenv
        for _ in range(fuel):
            if cur_lid == 0 or not cur_env:
                return (cur_lid, cur_env)
            kind, pay = self.levels[cur_lid]
            if kind != "param":
                return (cur_lid, cur_env)
            found = None
            for k, val in cur_env:
                if k == pay:
                    found = val
                    break
            if found is None:
                return (cur_lid, None)
            cur_lid, cur_env = found
        return None

    def level_is_definitely_zero(
        self, lid: int, lenv: tuple[tuple[int, Any], ...] | None = None,
        fuel: int = 2048,
    ) -> bool | None:
        """`0`, `max` of zeros, or `imax _ z` with a zero `z` (under level
        closure `lenv`). DAG-memoized; returns `None` on fuel exhaustion so
        callers fail closed."""
        stack: list[tuple[int, Any]] = [(lid, lenv)]
        seen: set[tuple[int, Any]] = set()
        steps = 0
        while stack:
            steps += 1
            if steps > fuel:
                return None
            cur_lid, cur_env = stack.pop()
            resolved = self._resolve_level(cur_lid, cur_env)
            if resolved is None:
                return None
            cur_lid, cur_env = resolved
            if cur_lid == 0 or (cur_lid, cur_env) in seen:
                continue
            seen.add((cur_lid, cur_env))
            kind, pay = self.levels[cur_lid]
            if kind == "max":
                stack.append((pay[0], cur_env))
                stack.append((pay[1], cur_env))
            elif kind == "imax":
                stack.append((pay[1], cur_env))
            else:
                return False
        return True

    def level_has_imax_zero(
        self, lid: int, lenv: tuple[tuple[int, Any], ...] | None = None,
        fuel: int = 4096,
    ) -> bool | None:
        """True if the level (under `lenv`) contains `imax z _` or `imax _ z`
        for a (possibly disguised) zero `z`; `None` on fuel exhaustion."""
        stack: list[tuple[int, Any]] = [(lid, lenv)]
        seen: set[tuple[int, Any]] = set()
        steps = 0
        while stack:
            steps += 1
            if steps > fuel:
                return None
            cur_lid, cur_env = stack.pop()
            resolved = self._resolve_level(cur_lid, cur_env)
            if resolved is None:
                return None
            cur_lid, cur_env = resolved
            if cur_lid == 0 or (cur_lid, cur_env) in seen:
                continue
            seen.add((cur_lid, cur_env))
            kind, pay = self.levels[cur_lid]
            if kind == "imax":
                z0 = self.level_is_definitely_zero(pay[0], cur_env)
                if z0 is None:
                    return None
                if z0:
                    return True
                z1 = self.level_is_definitely_zero(pay[1], cur_env)
                if z1 is None:
                    return None
                if z1:
                    return True
                stack.append((pay[0], cur_env))
                stack.append((pay[1], cur_env))
            elif kind == "max":
                stack.append((pay[0], cur_env))
                stack.append((pay[1], cur_env))
            elif kind == "succ":
                stack.append((pay, cur_env))
        return False

    def level_contains_any_imax(self, lid: int, fuel: int = 4096) -> bool | None:
        """True if `lid` syntactically contains any `imax` node."""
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
            kind, pay = self.levels[cur]
            if kind == "imax":
                return True
            if kind == "max":
                stack.extend(pay)
            elif kind == "succ":
                stack.append(pay)
        return False

    def walk_exprs(self, root: int, fuel: int = 200000):
        """Yield every expression id reachable from `root` once; yields
        `None` as the final item if the fuel runs out."""
        stack = [root]
        seen: set[int] = {root}
        steps = 0
        while stack:
            steps += 1
            if steps > fuel:
                yield None
                return
            cur = stack.pop()
            yield cur
            kind, pay, _ = self.exprs[cur]
            if kind == "app":
                children = (pay["fn"], pay["arg"])
            elif kind in ("lam", "forallE"):
                children = (pay["type"], pay["body"])
            elif kind == "letE":
                children = (pay["type"], pay["value"], pay["body"])
            elif kind == "mdata":
                children = (pay["expr"],)
            elif kind == "proj":
                children = (pay["struct"],)
            else:
                children = ()
            for child in children:
                if child not in seen:
                    seen.add(child)
                    stack.append(child)

    def levels_are_canonical(
        self, us: list[int], params: list[int],
        lenv: tuple[tuple[int, Any], ...] | None = None,
    ) -> bool | None:
        if len(us) != len(params):
            return False
        for u_id, p_nid in zip(us, params):
            resolved = self._resolve_level(u_id, lenv)
            if resolved is None:
                return None
            rlid, _ = resolved
            if rlid == 0:
                return False
            kind, pay = self.levels[rlid]
            if kind != "param" or pay != p_nid:
                return False
        return True

    def _check_proj_against_ctor(
        self, ty_nid: int, idx: int, c_nid: int, arg_count: int
    ) -> tuple[str, str] | None:
        c_obj = self.ctors[c_nid][0]
        c_comps = self.comps(c_nid)
        ty_comps = self.comps(ty_nid)
        if _uses_reserved_nested(c_comps):
            return (
                "v2_reserved_nested_name",
                f"proj scrutinee uses reserved {_fmt_name(c_comps)}",
            )
        if c_obj["induct"] != ty_nid:
            return (
                "v2_proj_ctor_induct_mismatch",
                f"proj({_fmt_name(ty_comps)}, {idx}) applied to ctor "
                f"{_fmt_name(c_comps)} of a different inductive",
            )
        expected_arity = c_obj["numParams"] + c_obj["numFields"]
        if arg_count != expected_arity:
            return (
                "v2_proj_ctor_arity_mismatch",
                f"proj({_fmt_name(ty_comps)}, {idx}) applied to "
                f"{_fmt_name(c_comps)} with {arg_count} args "
                f"(expected {expected_arity})",
            )
        if idx >= c_obj["numFields"]:
            return (
                "v2_proj_index_oob",
                f"proj index {idx} out of bounds for {_fmt_name(ty_comps)}",
            )
        return None

    def _run_closure_machine(
        self, eid: int, init_env: Any = None, fuel: int = 2048
    ) -> tuple[str, Any, Any] | None:
        """Closure-machine weak-head normalizer: strips `mdata`, enters `let`
        bodies, applies lambdas to pending arguments, resolves bound variables
        via `env`, unfolds `def` / `thm` values, iota-reduces `.rec` rules on
        matching constructor majors, and checks/reduces `proj` nodes inline.

        Returns one of:
        - `("ctor", ctor_nid, args_closures)`
        - `("induct", ind_nid, args_closures)`
        - `("bad_proj", tag, detail)`
        - `("stuck", 0, [])`
        - `None` on fuel or recursion-depth exhaustion.
        """
        budget = [fuel]

        def run(
            cur: int, env: Any, args: list[tuple[int, Any]], depth: int = 0
        ) -> tuple[str, Any, Any] | None:
            if depth > 64:
                return None
            while True:
                budget[0] -= 1
                if budget[0] <= 0:
                    return None
                kind, pay, _ = self.exprs[cur]
                if kind == "mdata":
                    cur = pay["expr"]
                elif kind == "letE":
                    env = ((pay["value"], env), env)
                    cur = pay["body"]
                elif kind == "app":
                    args = [(pay["arg"], env)] + args
                    cur = pay["fn"]
                elif kind == "lam":
                    if not args:
                        return ("stuck", 0, [])
                    env = (args[0], env)
                    args = args[1:]
                    cur = pay["body"]
                elif kind == "bvar":
                    node = env
                    for _ in range(pay):
                        if node is None:
                            break
                        node = node[1]
                    if node is None or node[0] is None:
                        return ("stuck", 0, [])
                    cur, env = node[0]
                elif kind == "const":
                    name = pay["name"]
                    if name in self.ctors:
                        return ("ctor", name, args)
                    if name in self.inductives:
                        return ("induct", name, args)
                    if name in self.values:
                        cur = self.values[name]
                        env = None
                    elif name in self.recs:
                        rec_obj = self.recs[name][0]
                        prefix_len = (
                            rec_obj["numParams"]
                            + rec_obj["numMotives"]
                            + rec_obj["numMinors"]
                        )
                        major_idx = prefix_len + rec_obj["numIndices"]
                        if len(args) <= major_idx:
                            return ("stuck", 0, [])
                        m_eid, m_env = args[major_idx]
                        major = run(m_eid, m_env, [], depth + 1)
                        if major is None:
                            return None
                        if major[0] == "bad_proj":
                            return major
                        if major[0] != "ctor":
                            return ("stuck", 0, [])
                        c_nid, c_args = major[1], major[2]
                        rule = next(
                            (r for r in rec_obj["rules"] if r["ctor"] == c_nid),
                            None,
                        )
                        if rule is None:
                            return ("stuck", 0, [])
                        c_obj = self.ctors[c_nid][0]
                        if len(c_args) != c_obj["numParams"] + rule["nfields"]:
                            return ("stuck", 0, [])
                        cur = rule["rhs"]
                        env = None
                        args = (
                            args[:prefix_len]
                            + c_args[c_obj["numParams"] :]
                            + args[major_idx + 1 :]
                        )
                    else:
                        return ("stuck", 0, [])
                elif kind == "proj":
                    inner = run(pay["struct"], env, [], depth + 1)
                    if inner is None:
                        return None
                    if inner[0] == "bad_proj":
                        return inner
                    if inner[0] != "ctor":
                        return ("stuck", 0, [])
                    bad = self._check_proj_against_ctor(
                        pay["typeName"], pay["idx"], inner[1], len(inner[2])
                    )
                    if bad is not None:
                        return ("bad_proj", bad[0], bad[1])
                    c_obj = self.ctors[inner[1]][0]
                    slot = c_obj["numParams"] + pay["idx"]
                    cur, env = inner[2][slot]
                else:
                    return ("stuck", 0, [])

        return run(eid, init_env, [])

    def head_ctor(
        self, eid: int, init_env: Any = None, fuel: int = 2048
    ) -> tuple[str, Any, Any] | None:
        """Expose the head of a projection scrutinee with the closure machine.
        Returns `("ctor", name_id, arg_count)`, `("bad_proj", tag, detail)`,
        `("stuck", 0, 0)`, or `None` when fuel runs out (callers fail closed)."""
        res = self._run_closure_machine(eid, init_env=init_env, fuel=fuel)
        if res is None:
            return None
        if res[0] == "ctor":
            return ("ctor", res[1], len(res[2]))
        if res[0] == "bad_proj":
            return res
        return ("stuck", 0, 0)

    # ----- semantic phase -----

    def check_semantics(self) -> None:
        if len(self.dialects) > 1:
            self.add("V3", "v3_mixed_inductive_dialects",
                     max(self.dialects.values()),
                     "stream mixes bundled `inductive` records with flat "
                     "`inductive` / `ctor` / `rec` records")
        self.check_v1()
        self.check_v2_tables()
        self.check_v4()
        self.check_v2_projections()

    def expr_is_const(self, eid: int, name: NameComps, us_len: int = 0) -> bool:
        kind, pay, _ = self.exprs[eid]
        return (
            kind == "const"
            and self.comps(pay["name"]) == name
            and len(pay["us"]) == us_len
        )

    def check_v1(self) -> None:
        """V1 export sanity: any declaration named `Bool`, `Bool.true`, or
        `Bool.false` must have the canonical shape (provenance cannot be
        checked in an export, structure can), and no declared name may
        unmangle / erase macro scopes / flatten onto `Bool`, `Bool.true`, or
        `Bool.false`."""
        tag = "v1_export_bool_true_invariant"
        declared_comps = {self.comps(nid): (nid, kind, line)
                          for nid, (kind, line) in self.decl_kinds.items()}
        for nid, (kind, line) in self.decl_kinds.items():
            comps = self.comps(nid)
            if comps == BOOL_NAME:
                ok = kind == "inductive"
                if ok:
                    ind = self.inductives[nid][0]
                    sort_kind, sort_pay, _ = self.exprs[ind["type"]]
                    ok = (
                        not ind["levelParams"]
                        and ind["numParams"] == 0
                        and ind["numIndices"] == 0
                        and [self.comps(c) for c in ind["ctors"]]
                        == [BOOL_FALSE_NAME, BOOL_TRUE_NAME]
                        and ind["all"] == [nid]
                        and not ind["isRec"]
                        and not ind["isUnsafe"]
                        and not ind["isReflexive"]
                        and not ind["nested"]
                        and sort_kind == "sort"
                        and sort_pay != 0
                        and self.levels[sort_pay] == ("succ", 0)
                        and declared_comps.get(BOOL_FALSE_NAME, (0, "", 0))[1] == "ctor"
                        and declared_comps.get(BOOL_TRUE_NAME, (0, "", 0))[1] == "ctor"
                    )
                if not ok:
                    self.add("V1", tag, line,
                             "export declares a non-canonical `Bool` "
                             f"(kind={kind})")
            elif comps in (BOOL_TRUE_NAME, BOOL_FALSE_NAME):
                want_cidx = 1 if comps == BOOL_TRUE_NAME else 0
                ok = kind == "ctor"
                if ok:
                    c = self.ctors[nid][0]
                    ok = (
                        not c["levelParams"]
                        and self.comps(c["induct"]) == BOOL_NAME
                        and c["cidx"] == want_cidx
                        and c["numParams"] == 0
                        and c["numFields"] == 0
                        and not c["isUnsafe"]
                        and self.expr_is_const(c["type"], BOOL_NAME)
                        and self.decl_kinds.get(c["induct"], ("", 0))[0]
                        == "inductive"
                    )
                if not ok:
                    self.add("V1", tag, line,
                             f"export declares a non-canonical "
                             f"`{_fmt_name(comps)}` (kind={kind})")
            else:
                base = _erase_macro_scopes(_unmangle_private(comps))
                flat = _canonicalized_flat_segments(comps)
                if (
                    base == BOOL_NAME
                    or flat == BOOL_NAME
                    or flat[-2:] in (BOOL_TRUE_NAME, BOOL_FALSE_NAME)
                ):
                    self.add("V1", "v1_export_bool_true_shadow", line,
                             f"declared name {_fmt_name(comps)} flattens "
                             f"onto {'.'.join(flat[-2:] if len(flat) >= 2 else flat)}")

    def check_v2_tables(self) -> None:
        ctor_owners: dict[int, int] = {}
        for nid, (kind, line) in self.decl_kinds.items():
            if _uses_reserved_nested(self.comps(nid)):
                self.add("V2", "v2_reserved_nested_name", line,
                         f"{kind} uses the reserved _nested namespace: "
                         f"{_fmt_name(self.comps(nid))}")
        for ind_nid, (ind, line) in self.inductives.items():
            ind_comps = self.comps(ind_nid)
            # Mutual block `all` must contain self, have no duplicates, and
            # match each sibling's `all`, `levelParams`, and `numParams`.
            all_list = ind["all"]
            if ind_nid not in all_list or len(set(all_list)) != len(all_list):
                self.add("V2", "v2_induct_all_malformed", line,
                         f"inductive {_fmt_name(ind_comps)} has malformed "
                         f"mutual block all={all_list}")
            for sib in all_list:
                sib_pair = self.inductives.get(sib)
                if sib_pair is None or (
                    sib_pair[0]["all"] != all_list
                    or sib_pair[0]["levelParams"] != ind["levelParams"]
                    or sib_pair[0]["numParams"] != ind["numParams"]
                ):
                    self.add("V2", "v2_induct_all_malformed", line,
                             f"inductive {_fmt_name(ind_comps)} disagrees "
                             f"with mutual block member {_fmt_name(self.comps(sib))}")
            seen_local: set[int] = set()
            for cidx, ctor_nid in enumerate(ind["ctors"]):
                ctor_comps = self.comps(ctor_nid)
                if ctor_nid in seen_local:
                    self.add("V2", "v2_duplicate_ctor", line,
                             f"duplicate ctor {_fmt_name(ctor_comps)} on "
                             f"{_fmt_name(ind_comps)}")
                seen_local.add(ctor_nid)
                if _uses_reserved_nested(ctor_comps):
                    self.add("V2", "v2_reserved_nested_name", line,
                             f"ctor uses the reserved _nested namespace: "
                             f"{_fmt_name(ctor_comps)}")
                if not _ctor_has_parent_prefix(ind_comps, ctor_comps):
                    self.add("V2", "v2_non_prefixed_ctor", line,
                             f"constructor {_fmt_name(ctor_comps)} lacks "
                             f"inductive prefix {_fmt_name(ind_comps)}")
                prev = ctor_owners.get(ctor_nid)
                if prev is not None and prev != ind_nid:
                    self.add("V2", "v2_ctor_shadow_collision", line,
                             f"constructor {_fmt_name(ctor_comps)} claimed "
                             f"by multiple inductives")
                ctor_owners[ctor_nid] = ind_nid
                ctor_pair = self.ctors.get(ctor_nid)
                if ctor_pair is None:
                    self.add("V2", "v2_missing_ctor_or_induct", line,
                             f"inductive {_fmt_name(ind_comps)} lists "
                             f"undeclared ctor {_fmt_name(ctor_comps)}")
                else:
                    c = ctor_pair[0]
                    if (
                        c["induct"] != ind_nid
                        or c["cidx"] != cidx
                        or c["numParams"] != ind["numParams"]
                        or c["levelParams"] != ind["levelParams"]
                    ):
                        self.add("V2", "v2_ctor_induct_table_mismatch", line,
                                 f"ctor {_fmt_name(ctor_comps)} disagrees "
                                 f"with inductive {_fmt_name(ind_comps)}")
        for ctor_nid, (c, line) in self.ctors.items():
            ctor_comps = self.comps(ctor_nid)
            ind_nid = c["induct"]
            ind_comps = self.comps(ind_nid)
            if _uses_reserved_nested(ind_comps):
                self.add("V2", "v2_reserved_nested_name", line,
                         f"ctor {_fmt_name(ctor_comps)} belongs to reserved "
                         f"{_fmt_name(ind_comps)}")
            if not _ctor_has_parent_prefix(ind_comps, ctor_comps):
                self.add("V2", "v2_non_prefixed_ctor", line,
                         f"constructor {_fmt_name(ctor_comps)} lacks "
                         f"inductive prefix {_fmt_name(ind_comps)}")
            prev = ctor_owners.get(ctor_nid)
            if prev is not None and prev != ind_nid:
                self.add("V2", "v2_ctor_shadow_collision", line,
                         f"constructor {_fmt_name(ctor_comps)} shadows "
                         f"another inductive")
            ctor_owners[ctor_nid] = ind_nid
            ind_pair = self.inductives.get(ind_nid)
            if ind_pair is None:
                self.add("V2", "v2_missing_ctor_or_induct", line,
                         f"ctor {_fmt_name(ctor_comps)} references "
                         f"undeclared inductive {_fmt_name(ind_comps)}")
            elif ctor_nid not in ind_pair[0]["ctors"]:
                self.add("V2", "v2_ctor_induct_table_mismatch", line,
                         f"inductive {_fmt_name(ind_comps)} does not list "
                         f"ctor {_fmt_name(ctor_comps)}")
            # `numFields` must match the constructor telescope exactly.
            peeled = self.peel_foralls(
                c["type"], c["numParams"] + c["numFields"]
            )
            if peeled is None:
                self.add("V2", "audit_fuel_exhausted", line,
                         f"telescope peel exhausted fuel on "
                         f"{_fmt_name(ctor_comps)}")
                continue
            if peeled == "short":
                self.add("V2", "v2_ctor_field_count_mismatch", line,
                         f"ctor {_fmt_name(ctor_comps)} declares more "
                         f"params+fields than its type has binders")
                continue
            arg_tys, ret_eid = peeled
            if self.exprs[ret_eid][0] == "forallE":
                self.add("V2", "v2_ctor_field_count_mismatch", line,
                         f"ctor {_fmt_name(ctor_comps)} type has binders "
                         f"beyond numParams+numFields")
            # Nested containers must have strictly prefixed constructors;
            # always include `ind_nid` even if `all` was forged empty.
            block = (
                (set(ind_pair[0]["all"]) | {ind_nid})
                if ind_pair else {ind_nid}
            )
            for arg_eid in arg_tys:
                self.check_nested_containers(arg_eid, block, ctor_comps, line)
        for rec_nid, (r, line) in self.recs.items():
            rec_comps = self.comps(rec_nid)
            if not r["all"] or len(set(r["all"])) != len(r["all"]) or any(
                m not in self.inductives for m in r["all"]
            ):
                self.add("V2", "v2_rec_rule_ctor_mismatch", line,
                         f"recursor {_fmt_name(rec_comps)} has "
                         f"invalid all={r['all']}")
            if r["numMotives"] == 0 or len(r["rules"]) > r["numMinors"]:
                self.add("V2", "v2_rec_rule_ctor_mismatch", line,
                         f"recursor {_fmt_name(rec_comps)} has invalid "
                         f"numMotives={r['numMotives']} or rules>numMinors")
            any_nested = False
            for sib in r["all"]:
                sib_pair = self.inductives.get(sib)
                if sib_pair is not None:
                    if sib_pair[0]["nested"]:
                        any_nested = True
                    if sib_pair[0]["numParams"] != r["numParams"]:
                        self.add("V2", "v2_rec_rule_ctor_mismatch", line,
                                 f"recursor {_fmt_name(rec_comps)} numParams "
                                 f"disagrees with {_fmt_name(self.comps(sib))}")
            is_aux_rec = bool(
                rec_comps
                and isinstance(rec_comps[-1], str)
                and rec_comps[-1].startswith("rec_")
            )
            seen_rule_ctors: set[int] = set()
            for rule in r["rules"]:
                rc = rule["ctor"]
                rc_comps = self.comps(rc)
                if rc in seen_rule_ctors:
                    self.add("V2", "v2_rec_rule_ctor_mismatch", line,
                             f"recursor {_fmt_name(rec_comps)} has "
                             f"duplicate rule for {_fmt_name(rc_comps)}")
                seen_rule_ctors.add(rc)
                if _uses_reserved_nested(rc_comps):
                    self.add("V2", "v2_reserved_nested_name", line,
                             f"recursor rule targets reserved "
                             f"{_fmt_name(rc_comps)}")
                c_pair = self.ctors.get(rc)
                if c_pair is None or c_pair[0]["numFields"] != rule["nfields"]:
                    self.add("V2", "v2_rec_rule_ctor_mismatch", line,
                             f"recursor {_fmt_name(rec_comps)} "
                             f"rule for {_fmt_name(rc_comps)} does not match "
                             f"a declared ctor with nfields="
                             f"{rule['nfields']}")
                elif (not any_nested or not is_aux_rec) and (
                    c_pair[0]["induct"] not in r["all"]
                ):
                    self.add("V2", "v2_rec_rule_ctor_mismatch", line,
                             f"recursor {_fmt_name(rec_comps)} rule targets "
                             f"foreign ctor {_fmt_name(rc_comps)} not in all")

    def _closure_mentions_block(
        self, eid: int, env: Any, block: set[int], fuel: int = 16384
    ) -> bool | None:
        """True if `eid` (or its closure-bound variables / unfolded `def`
        aliases) mentions any inductive in `block`; `None` on fuel
        exhaustion."""
        stack: list[tuple[int, Any]] = [(eid, env)]
        seen_eids: set[int] = set()
        seen_consts: set[int] = set()
        steps = 0
        while stack:
            steps += 1
            if steps > fuel:
                return None
            cur, cenv = stack.pop()
            kind, pay, _ = self.exprs[cur]
            if kind == "bvar":
                node = cenv
                for _ in range(pay):
                    if node is None:
                        break
                    node = node[1]
                if node is not None and node[0] is not None:
                    stack.append(node[0])
                continue
            if cenv is None:
                if cur in seen_eids:
                    continue
                seen_eids.add(cur)
            if kind == "const":
                cname = pay["name"]
                if cname in block:
                    return True
                if (
                    cname in self.values
                    and cname not in seen_consts
                    and self.decl_kinds.get(cname, ("", 0))[0] == "def"
                ):
                    seen_consts.add(cname)
                    stack.append((self.values[cname], None))
            elif kind == "app":
                stack.append((pay["fn"], cenv))
                stack.append((pay["arg"], cenv))
            elif kind in ("lam", "forallE"):
                stack.append((pay["type"], cenv))
                stack.append((pay["body"], (None, cenv)))
            elif kind == "letE":
                stack.append((pay["type"], cenv))
                stack.append((pay["value"], cenv))
                stack.append((pay["body"], ((pay["value"], cenv), cenv)))
            elif kind == "mdata":
                stack.append((pay["expr"], cenv))
            elif kind == "proj":
                stack.append((pay["struct"], cenv))
        return False

    def check_nested_containers(self, root: int, block: set[int],
                                ctor_comps: NameComps, line: int) -> None:
        """Flag inductives used as nested containers (directly or after
        unfolding type aliases / beta redexes, applied to an argument
        mentioning `block`) whose constructors are not strictly prefixed; no
        `_impl` exemption applies here."""
        flagged: set[tuple[int, int]] = set()

        def check_container(container: int, arg_closures: list[tuple[int, Any]]) -> None:
            if container in block or container not in self.inductives:
                return
            c_comps = self.comps(container)
            bad_ctors = [
                cn for cn in self.inductives[container][0]["ctors"]
                if not _ctor_has_strict_prefix(c_comps, self.comps(cn))
            ]
            if not bad_ctors:
                return
            mentions = False
            for a_eid, a_env in arg_closures:
                m = self._closure_mentions_block(a_eid, a_env, block)
                if m is None:
                    self.add("V2", "audit_fuel_exhausted", line,
                             "nested container argument scan exhausted fuel")
                    return
                if m:
                    mentions = True
                    break
            if not mentions:
                return
            for cn in bad_ctors:
                key = (container, cn)
                if key not in flagged:
                    flagged.add(key)
                    self.add("V2", "v2_nested_container_non_prefixed_ctor",
                             line,
                             f"nested container {_fmt_name(c_comps)} (used "
                             f"by {_fmt_name(ctor_comps)}) has non-prefixed "
                             f"constructor {_fmt_name(self.comps(cn))}")

        # Contextual walk carrying `let` / applied-`lam` environments so a
        # `let`-bound container alias under an inner `forallE` (e.g.
        # `let T := Evil._impl; Nat → T Shadow`) resolves when checked.
        next_scope = 1
        seen: set[tuple[int, int]] = {(root, 0)}
        stack: list[tuple[int, Any, int]] = [(root, None, 0)]
        steps = 0
        while stack:
            steps += 1
            if steps > 200000:
                self.add("V2", "audit_fuel_exhausted", line,
                         "nested container walk exhausted fuel")
                return
            eid, env, sid = stack.pop()
            ekind, epay, _ = self.exprs[eid]

            def push_nc(cid: int, cenv: Any, csid: int) -> None:
                key = (cid, 0 if cenv is None else csid)
                if key not in seen:
                    seen.add(key)
                    stack.append((cid, cenv, key[1]))

            if ekind == "app":
                spine = self.peel_app_spine(eid)
                if spine is None:
                    self.add("V2", "audit_fuel_exhausted", line,
                             "app spine peel exhausted fuel")
                    return
                head, args = spine
                hkind, hpay, _ = self.exprs[head]
                if hkind == "const" and hpay["name"] in self.inductives:
                    check_container(hpay["name"], [(a, env) for a in args])
                else:
                    unfolded = self._run_closure_machine(
                        eid, init_env=env, fuel=512
                    )
                    if unfolded is None:
                        self.add("V2", "audit_fuel_exhausted", line,
                                 "nested container alias unfolding exhausted fuel")
                        return
                    if unfolded[0] == "induct":
                        check_container(unfolded[1], unfolded[2])
                if hkind == "lam":
                    for a_eid in args:
                        push_nc(a_eid, env, sid)
                    lam_cur = head
                    b_env = env
                    b_sid = sid
                    idx_a = 0
                    while idx_a < len(args):
                        lk, lp, _ = self.exprs[lam_cur]
                        if lk == "mdata":
                            lam_cur = lp["expr"]
                            continue
                        if lk != "lam":
                            break
                        push_nc(lp["type"], b_env, b_sid)
                        b_env = ((args[idx_a], env), b_env)
                        b_sid = next_scope
                        next_scope += 1
                        lam_cur = lp["body"]
                        idx_a += 1
                    push_nc(lam_cur, b_env, b_sid)
                else:
                    push_nc(epay["arg"], env, sid)
                    push_nc(epay["fn"], env, sid)
            elif ekind == "letE":
                unfolded = self._run_closure_machine(
                    eid, init_env=env, fuel=512
                )
                if unfolded is None:
                    self.add("V2", "audit_fuel_exhausted", line,
                             "nested container let unfolding exhausted fuel")
                    return
                if unfolded[0] == "induct":
                    check_container(unfolded[1], unfolded[2])
                push_nc(epay["type"], env, sid)
                push_nc(epay["value"], env, sid)
                b_sid = next_scope
                next_scope += 1
                push_nc(epay["body"], ((epay["value"], env), env), b_sid)
            elif ekind in ("lam", "forallE"):
                push_nc(epay["type"], env, sid)
                if env is None:
                    push_nc(epay["body"], None, 0)
                else:
                    b_sid = next_scope
                    next_scope += 1
                    push_nc(epay["body"], (None, env), b_sid)
            elif ekind == "mdata":
                push_nc(epay["expr"], env, sid)
            elif ekind == "proj":
                push_nc(epay["struct"], env, sid)

    def _build_def_rev_graph(self) -> tuple[dict[int, list[int]], set[int]]:
        """Build reverse dependency graph over `def` declarations plus the set
        of `def`s whose body syntactically contains any `imax` level."""
        rev: dict[int, list[int]] = {}
        imax_seeds: set[int] = set()
        for cname, val_eid in self.values.items():
            if self.decl_kinds.get(cname, ("", 0))[0] != "def":
                continue
            for sub in self.walk_exprs(val_eid, fuel=50000):
                if sub is None:
                    imax_seeds.add(cname)
                    break
                sk, sp, _ = self.exprs[sub]
                if sk == "const":
                    dep = sp["name"]
                    rev.setdefault(dep, []).append(cname)
                    for lid in sp["us"]:
                        has_im = self.level_contains_any_imax(lid)
                        if has_im is None or has_im:
                            imax_seeds.add(cname)
                elif sk == "sort":
                    has_im = self.level_contains_any_imax(sp)
                    if has_im is None or has_im:
                        imax_seeds.add(cname)
        return rev, imax_seeds

    @staticmethod
    def _rev_reachable(
        rev: dict[int, list[int]], seeds: set[int]
    ) -> set[int]:
        visited = set(seeds)
        stack = list(seeds)
        while stack:
            cur = stack.pop()
            for parent in rev.get(cur, ()):
                if parent not in visited:
                    visited.add(parent)
                    stack.append(parent)
        return visited

    def check_arg_levels(
        self, root: int, block: set[int], params: list[int],
        ctor_comps: NameComps, line: int, tag: str,
        unfold_set: set[int] | None = None, fuel: int = 200000,
    ) -> None:
        unfold = unfold_set or set()
        stack: list[tuple[int, Any]] = [(root, None)]
        seen: set[tuple[int, Any]] = {(root, None)}
        seen_defs: set[tuple[int, Any]] = set()
        steps = 0
        while stack:
            steps += 1
            if steps > fuel:
                self.add("V4", "audit_fuel_exhausted", line,
                         f"level walk exhausted fuel on "
                         f"{_fmt_name(ctor_comps)}")
                return
            eid, lenv = stack.pop()
            kind, pay, _ = self.exprs[eid]
            if kind == "const":
                cname = pay["name"]
                if cname in block:
                    canon = self.levels_are_canonical(pay["us"], params, lenv)
                    if canon is None:
                        self.add("V4", "audit_fuel_exhausted", line,
                                 f"level substitution exhausted fuel on "
                                 f"{_fmt_name(ctor_comps)}")
                        return
                    if not canon:
                        self.add("V4", tag, line,
                                 f"ctor {_fmt_name(ctor_comps)} mentions "
                                 f"{_fmt_name(self.comps(cname))} with "
                                 f"non-canonical levels {pay['us']}")
                elif cname in unfold and cname in self.values:
                    lps = self.def_lps.get(cname, [])
                    if len(lps) == len(pay["us"]):
                        child_env = tuple(
                            (p, (u, lenv)) for p, u in zip(lps, pay["us"])
                        ) or None
                        if (cname, child_env) not in seen_defs:
                            seen_defs.add((cname, child_env))
                            val_eid = self.values[cname]
                            if (val_eid, child_env) not in seen:
                                seen.add((val_eid, child_env))
                                stack.append((val_eid, child_env))
            elif kind == "app":
                for c in (pay["fn"], pay["arg"]):
                    if (c, lenv) not in seen:
                        seen.add((c, lenv))
                        stack.append((c, lenv))
            elif kind in ("lam", "forallE"):
                for c in (pay["type"], pay["body"]):
                    if (c, lenv) not in seen:
                        seen.add((c, lenv))
                        stack.append((c, lenv))
            elif kind == "letE":
                for c in (pay["type"], pay["value"], pay["body"]):
                    if (c, lenv) not in seen:
                        seen.add((c, lenv))
                        stack.append((c, lenv))
            elif kind == "mdata":
                c = pay["expr"]
                if (c, lenv) not in seen:
                    seen.add((c, lenv))
                    stack.append((c, lenv))
            elif kind == "proj":
                c = pay["struct"]
                if (c, lenv) not in seen:
                    seen.add((c, lenv))
                    stack.append((c, lenv))

    def expr_has_imax_zero(
        self, root: int, unfold_set: set[int] | None = None,
        fuel: int = 200000,
    ) -> bool | None:
        """True if any level in `root` (including behind `def` aliases in
        `unfold_set` with syntactic level substitution) contains unnormalized
        `imax 0 _` or `imax _ 0`; returns `None` on fuel exhaustion."""
        unfold = unfold_set or set()
        stack: list[tuple[int, Any]] = [(root, None)]
        seen: set[tuple[int, Any]] = {(root, None)}
        seen_defs: set[tuple[int, Any]] = set()
        steps = 0
        while stack:
            steps += 1
            if steps > fuel:
                return None
            eid, lenv = stack.pop()
            kind, pay, _ = self.exprs[eid]
            if kind == "sort":
                res = self.level_has_imax_zero(pay, lenv)
                if res is None:
                    return None
                if res:
                    return True
            elif kind == "const":
                for lid in pay["us"]:
                    res = self.level_has_imax_zero(lid, lenv)
                    if res is None:
                        return None
                    if res:
                        return True
                cname = pay["name"]
                if cname in unfold and cname in self.values:
                    lps = self.def_lps.get(cname, [])
                    if len(lps) == len(pay["us"]):
                        child_env = tuple(
                            (p, (u, lenv)) for p, u in zip(lps, pay["us"])
                        ) or None
                        if (cname, child_env) not in seen_defs:
                            seen_defs.add((cname, child_env))
                            val_eid = self.values[cname]
                            if (val_eid, child_env) not in seen:
                                seen.add((val_eid, child_env))
                                stack.append((val_eid, child_env))
            elif kind == "app":
                for c in (pay["fn"], pay["arg"]):
                    if (c, lenv) not in seen:
                        seen.add((c, lenv))
                        stack.append((c, lenv))
            elif kind in ("lam", "forallE"):
                for c in (pay["type"], pay["body"]):
                    if (c, lenv) not in seen:
                        seen.add((c, lenv))
                        stack.append((c, lenv))
            elif kind == "letE":
                for c in (pay["type"], pay["value"], pay["body"]):
                    if (c, lenv) not in seen:
                        seen.add((c, lenv))
                        stack.append((c, lenv))
            elif kind == "mdata":
                c = pay["expr"]
                if (c, lenv) not in seen:
                    seen.add((c, lenv))
                    stack.append((c, lenv))
            elif kind == "proj":
                c = pay["struct"]
                if (c, lenv) not in seen:
                    seen.add((c, lenv))
                    stack.append((c, lenv))
        return False

    def check_v4(self) -> None:
        # 1. Every declaration's expressions may reference only universe
        #    parameters listed in its own `levelParams`, and non-inductive /
        #    non-ctor declarations must also contain no unnormalized `imax`
        #    with a zero argument (inductives/ctors also run alias-expanding
        #    checks below).
        for decl_nid, allowed, roots, line in self.decl_param_checks:
            dkind = self.decl_kinds.get(decl_nid, ("", 0))[0]
            check_imax_direct = dkind not in ("inductive", "ctor")
            bad_param = False
            bad_imax = False
            for r_eid in roots:
                if bad_param and (bad_imax or not check_imax_direct):
                    break
                for eid in self.walk_exprs(r_eid):
                    if eid is None:
                        self.add("V4", "audit_fuel_exhausted", line,
                                 "level-param walk exhausted fuel")
                        bad_param = True
                        bad_imax = True
                        break
                    kind, pay, _ = self.exprs[eid]
                    lids = [pay] if kind == "sort" else (
                        pay["us"] if kind == "const" else []
                    )
                    for lid in lids:
                        if not bad_param and not (
                            self.level_params_used[lid] <= allowed
                        ):
                            self.add("V4", "v4_undeclared_level_param", line,
                                     f"declaration {_fmt_name(self.comps(decl_nid))} "
                                     f"mentions an undeclared universe parameter")
                            bad_param = True
                        if check_imax_direct and not bad_imax:
                            has_im0 = self.level_has_imax_zero(lid)
                            if has_im0 is None:
                                self.add("V4", "audit_fuel_exhausted", line,
                                         "level scan exhausted fuel on decl")
                                bad_imax = True
                            elif has_im0:
                                self.add("V4", "v4_unnormalized_imax_zero",
                                         line,
                                         f"declaration {_fmt_name(self.comps(decl_nid))} "
                                         f"contains unnormalized imax with 0")
                                bad_imax = True
                    if bad_param and (bad_imax or not check_imax_direct):
                        break
        rev_graph, imax_seeds = self._build_def_rev_graph()
        imax_unfold = self._rev_reachable(rev_graph, imax_seeds)
        for ind_nid, (ind, line) in self.inductives.items():
            ind_comps = self.comps(ind_nid)
            peeled = self.peel_foralls(
                ind["type"], ind["numParams"] + ind["numIndices"]
            )
            if peeled is None:
                self.add("V4", "audit_fuel_exhausted", line,
                         f"telescope peel exhausted fuel on "
                         f"{_fmt_name(ind_comps)}")
                continue
            if peeled == "short":
                self.add("V4", "v4_induct_telescope_short", line,
                         f"inductive {_fmt_name(ind_comps)} type has fewer "
                         f"binders than numParams+numIndices")
                continue
            param_tys, sort_eid = peeled
            for p_eid in param_tys:
                has_im0_p = self.expr_has_imax_zero(p_eid, imax_unfold)
                if has_im0_p is None:
                    self.add("V4", "audit_fuel_exhausted", line,
                             "level scan exhausted fuel on inductive binder")
                elif has_im0_p:
                    self.add("V4", "v4_unnormalized_imax_zero", line,
                             f"inductive {_fmt_name(ind_comps)} binder "
                             f"contains unnormalized imax with 0")
            sort_kind, sort_pay, _ = self.exprs[sort_eid]
            if sort_kind != "sort":
                self.add("V4", "v4_induct_not_sort", line,
                         f"inductive {_fmt_name(ind_comps)} does not end in "
                         f"a Sort")
                continue
            has_im0 = self.level_has_imax_zero(sort_pay)
            if has_im0 is None:
                self.add("V4", "audit_fuel_exhausted", line,
                         "level scan exhausted fuel on inductive sort")
            elif has_im0:
                self.add("V4", "v4_unnormalized_imax_zero", line,
                         f"inductive {_fmt_name(ind_comps)} sort contains "
                         f"unnormalized imax with 0")
        for ctor_nid, (c, line) in self.ctors.items():
            ctor_comps = self.comps(ctor_nid)
            ind_nid = c["induct"]
            ind_pair = self.inductives.get(ind_nid)
            block = (
                (set(ind_pair[0]["all"]) | {ind_nid})
                if ind_pair else {ind_nid}
            )
            block_unfold = self._rev_reachable(rev_graph, block)
            params: list[int] = c["levelParams"]
            if ind_pair and ind_pair[0]["levelParams"] != params:
                self.add("V4", "v4_ctor_level_params_mismatch", line,
                         f"ctor {_fmt_name(ctor_comps)} universe parameters "
                         f"differ from its inductive")
            peeled = self.peel_foralls(
                c["type"], c["numParams"] + c["numFields"]
            )
            if peeled is None or peeled == "short":
                self.add("V4", "v4_ctor_telescope_short", line,
                         f"ctor {_fmt_name(ctor_comps)} type telescope is "
                         f"shorter than numParams+numFields")
                continue
            arg_tys, ret_eid = peeled
            for arg_eid in arg_tys:
                self.check_arg_levels(
                    arg_eid, block, params, ctor_comps, line,
                    "v4_non_canonical_ctor_arg_level",
                    unfold_set=block_unfold,
                )
                has_im0_a = self.expr_has_imax_zero(arg_eid, imax_unfold)
                if has_im0_a is None:
                    self.add("V4", "audit_fuel_exhausted", line,
                             f"level scan exhausted fuel on ctor "
                             f"{_fmt_name(ctor_comps)} arg type")
                elif has_im0_a:
                    self.add("V4", "v4_unnormalized_imax_zero", line,
                             f"ctor {_fmt_name(ctor_comps)} argument type "
                             f"contains unnormalized imax with 0")
            spine = self.peel_app_spine(ret_eid)
            if spine is None:
                self.add("V4", "audit_fuel_exhausted", line,
                         f"app spine peel failed on ctor "
                         f"{_fmt_name(ctor_comps)} return type")
            else:
                head_eid, ret_args = spine
                for ra in ret_args:
                    self.check_arg_levels(
                        ra, block, params, ctor_comps, line,
                        "v4_non_canonical_ctor_return_arg_level",
                        unfold_set=block_unfold,
                    )
                hkind, hpay, _ = self.exprs[head_eid]
                if hkind != "const":
                    self.add("V4", "v4_ctor_return_not_const", line,
                             f"ctor {_fmt_name(ctor_comps)} return head is "
                             f"not a const")
                else:
                    if hpay["name"] != ind_nid:
                        self.add("V4", "v4_ctor_return_head_mismatch", line,
                                 f"ctor {_fmt_name(ctor_comps)} does not "
                                 f"return its inductive")
                    if not self.levels_are_canonical(hpay["us"], params):
                        self.add("V4", "v4_non_canonical_ctor_return_level",
                                 line,
                                 f"ctor {_fmt_name(ctor_comps)} return "
                                 f"levels {hpay['us']} do not syntactically "
                                 f"match params {params}")
            has_im0_r = self.expr_has_imax_zero(ret_eid, imax_unfold)
            if has_im0_r is None:
                self.add("V4", "audit_fuel_exhausted", line,
                         f"level scan exhausted fuel on ctor "
                         f"{_fmt_name(ctor_comps)} return type")
            elif has_im0_r:
                self.add("V4", "v4_unnormalized_imax_zero", line,
                         f"ctor {_fmt_name(ctor_comps)} return type "
                         f"contains unnormalized imax with 0")

    def _check_proj_node(
        self, eid: int, pay: dict[str, Any], line: int, env: Any,
        reported: set[tuple[str, int, str]], *, check_static: bool = True,
    ) -> None:
        def emit(tag: str, detail: str) -> None:
            key = (tag, line, detail)
            if key not in reported:
                reported.add(key)
                self.add("V2", tag, line, detail)

        ty_nid = pay["typeName"]
        idx = pay["idx"]
        ty_comps = self.comps(ty_nid)
        if check_static:
            if _uses_reserved_nested(ty_comps):
                emit("v2_reserved_nested_name",
                     f"proj targets reserved type {_fmt_name(ty_comps)}")
            ind_pair = self.inductives.get(ty_nid)
            if ind_pair is None:
                emit("v2_proj_target_invalid",
                     f"proj target {_fmt_name(ty_comps)} is not a "
                     f"declared inductive")
            else:
                ind = ind_pair[0]
                if (
                    len(ind["ctors"]) != 1
                    or ind["isRec"]
                    or ind["numIndices"] != 0
                ):
                    emit("v2_proj_target_invalid",
                         f"proj target {_fmt_name(ty_comps)} must be a "
                         f"single-ctor non-rec non-indexed inductive")
                else:
                    sole = self.ctors.get(ind["ctors"][0])
                    if sole is None or idx >= sole[0]["numFields"]:
                        emit("v2_proj_index_oob",
                             f"proj index {idx} out of bounds for "
                             f"{_fmt_name(ty_comps)}")
        head = self.head_ctor(pay["struct"], init_env=env)
        if head is None:
            emit("audit_fuel_exhausted",
                 f"proj scrutinee normalization exhausted fuel at ie={eid}")
            return
        if head[0] == "bad_proj":
            emit(head[1], head[2])
            return
        if head[0] != "ctor":
            return
        bad = self._check_proj_against_ctor(ty_nid, idx, head[1], head[2])
        if bad is not None:
            emit(bad[0], bad[1])

    def check_v2_projections(self) -> None:
        reported: set[tuple[str, int, str]] = set()
        # 1. Inspect every `proj` node directly (including dead `ie` nodes).
        for eid, (kind, pay, line) in self.exprs.items():
            if kind == "proj":
                self._check_proj_node(eid, pay, line, None, reported,
                                      check_static=True)
        # 2. Precompute definitions/theorems whose values contain `proj` (or
        #    transitively call one) so helper calls inside lambdas are probed.
        #    The closure runs a worklist over the reverse call graph, so it
        #    neither depends on declaration order (an export may list a
        #    wrapper before its helper) nor stops after a fixed hop count.
        proj_defs: set[int] = set()
        callers: dict[int, set[int]] = {}
        body_items: list[tuple[int, int]] = list(self.values.items())
        for rec_nid, (r, _) in self.recs.items():
            for rule in r["rules"]:
                body_items.append((rec_nid, rule["rhs"]))
        for name, val_eid in body_items:
            for sub in self.walk_exprs(val_eid, fuel=50000):
                if sub is None:
                    # Fail closed: an unwalkable value is treated as
                    # `proj`-carrying.
                    proj_defs.add(name)
                    break
                sk, sp, _ = self.exprs[sub]
                if sk == "proj":
                    proj_defs.add(name)
                elif sk == "const":
                    callers.setdefault(sp["name"], set()).add(name)
        work = list(proj_defs)
        while work:
            callee = work.pop()
            for caller in callers.get(callee, ()):
                if caller not in proj_defs:
                    proj_defs.add(caller)
                    work.append(caller)
        # 3. Walk from every declaration root carrying closure environments for
        #    outer `let` bindings and applied `lam` beta redexes, and probe
        #    declaration values (peeling leading lambdas) / `proj`-carrying
        #    helper calls with the closure machine so `helper (BoxB.mk 0)` or
        #    `fun n => let y := BoxB.mk n; helper y` cannot hide a bad `proj`.
        next_scope = 1
        for root_eid, root_line, is_value in self.decl_roots:
            if is_value:
                root_body = root_eid
                root_env: Any = None
                for _ in range(64):
                    rk, rp, _ = self.exprs[root_body]
                    if rk == "mdata":
                        root_body = rp["expr"]
                    elif rk == "lam":
                        root_env = (None, root_env)
                        root_body = rp["body"]
                    else:
                        break
                res = self._run_closure_machine(
                    root_body, init_env=root_env, fuel=512
                )
                if res is not None and res[0] == "bad_proj":
                    key = (res[1], root_line, res[2])
                    if key not in reported:
                        reported.add(key)
                        self.add("V2", res[1], root_line, res[2])
            seen: set[tuple[int, int]] = {(root_eid, 0)}
            stack: list[tuple[int, Any, int, bool]] = [(root_eid, None, 0, False)]
            steps = 0
            while stack:
                steps += 1
                if steps > 200000:
                    self.add("V2", "audit_fuel_exhausted", root_line,
                             "contextual proj walk exhausted fuel")
                    break
                cur, env, sid, in_head = stack.pop()
                kind, pay, eline = self.exprs[cur]

                def push(cid: int, cenv: Any, csid: int, chead: bool) -> None:
                    key = (cid, 0 if cenv is None else csid)
                    if key not in seen:
                        seen.add(key)
                        stack.append((cid, cenv, key[1], chead))

                if kind == "proj":
                    if env is not None:
                        self._check_proj_node(
                            cur, pay, eline, env, reported, check_static=False
                        )
                    push(pay["struct"], env, sid, False)
                elif kind == "letE":
                    push(pay["type"], env, sid, False)
                    push(pay["value"], env, sid, False)
                    b_sid = next_scope
                    next_scope += 1
                    push(pay["body"], ((pay["value"], env), env), b_sid, False)
                elif kind in ("lam", "forallE"):
                    push(pay["type"], env, sid, False)
                    if env is None:
                        push(pay["body"], None, 0, False)
                    else:
                        b_sid = next_scope
                        next_scope += 1
                        push(pay["body"], (None, env), b_sid, False)
                elif kind == "mdata":
                    push(pay["expr"], env, sid, in_head)
                elif kind == "app":
                    if not in_head:
                        spine = self.peel_app_spine(cur)
                        if spine is None:
                            self.add("V2", "audit_fuel_exhausted", eline,
                                     "app spine peel exhausted fuel")
                            break
                        h_eid, app_args = spine
                        hk, hp, _ = self.exprs[h_eid]
                        if hk == "lam":
                            for a_eid in app_args:
                                push(a_eid, env, sid, False)
                            lam_cur = h_eid
                            b_env = env
                            b_sid = sid
                            idx_a = 0
                            while idx_a < len(app_args):
                                lk, lp, _ = self.exprs[lam_cur]
                                if lk == "mdata":
                                    lam_cur = lp["expr"]
                                    continue
                                if lk != "lam":
                                    break
                                push(lp["type"], b_env, b_sid, False)
                                b_env = ((app_args[idx_a], env), b_env)
                                b_sid = next_scope
                                next_scope += 1
                                lam_cur = lp["body"]
                                idx_a += 1
                            if idx_a < len(app_args):
                                # Over-applied lambda (e.g.
                                # `((fun f => f) projHelper) (BoxB.mk n)`):
                                # probe the full application via the closure
                                # machine before walking `lam_cur`.
                                res = self._run_closure_machine(
                                    cur, init_env=env, fuel=512
                                )
                                if res is not None and res[0] == "bad_proj":
                                    key = (res[1], eline, res[2])
                                    if key not in reported:
                                        reported.add(key)
                                        self.add("V2", res[1], eline, res[2])
                            push(lam_cur, b_env, b_sid, False)
                            continue
                        if hk == "const" and hp["name"] in proj_defs:
                            res = self._run_closure_machine(
                                cur, init_env=env, fuel=512
                            )
                            if res is not None and res[0] == "bad_proj":
                                key = (res[1], eline, res[2])
                                if key not in reported:
                                    reported.add(key)
                                    self.add("V2", res[1], eline, res[2])
                        elif hk in ("letE", "proj") or (
                            hk == "bvar" and env is not None
                        ):
                            # Reducible application head (`letE`, `proj`, or a
                            # bound variable inside `let` / higher-order beta
                            # scope, e.g. `((let f := projHelper; f) ...)` or
                            # `((FnWrap.mk projHelper).0 ...)`).
                            res = self._run_closure_machine(
                                cur, init_env=env, fuel=512
                            )
                            if res is not None and res[0] == "bad_proj":
                                key = (res[1], eline, res[2])
                                if key not in reported:
                                    reported.add(key)
                                    self.add("V2", res[1], eline, res[2])
                    push(pay["arg"], env, sid, False)
                    push(pay["fn"], env, sid, True)


def validate_export_ndjson_strict(
    raw: bytes | Path,
) -> NdjsonValidationResult:
    """Strict fail-closed validator for Lean NDJSON export streams.

    Enforces V5 (raw-byte UTF-8, lexical UTF-16 surrogate scanner, canonical
    ASCII `natVal`), V3 (no duplicate keys at any depth, no non-finite or
    non-canonical JSON numbers, a `meta` header on line 1 only, closed
    single-kind top-level and inner record schemas, define-before-use for
    every id, no aliased names, no duplicate declarations), V2
    (inductive/constructor prefix, `_nested` ban, table consistency, nested
    container prefixing, recursor rules, `proj` integrity), V4 (canonical
    syntactic constructor return-type and recursive argument universe levels,
    no unnormalized `imax 0 _`), and V1 (`Bool.true` export sanity).
    """
    data = raw.read_bytes() if isinstance(raw, Path) else raw
    if not data:
        return NdjsonValidationResult(
            ok=False,
            violations=[NdjsonViolation(
                "V3", "v3_empty_export", 1, "empty NDJSON export stream",
            )],
            stats={},
        )
    # Split raw lines preserving 1-based line numbers; allow one trailing LF.
    raw_lines = data.split(b"\n")
    if raw_lines and raw_lines[-1] == b"":
        raw_lines = raw_lines[:-1]
    checker = _ExportChecker()
    if not raw_lines:
        checker.add("V3", "v3_blank_line", 1, "NDJSON export has no records")
        raw_lines = []
    for lineno, raw_line in enumerate(raw_lines, 1):
        checker.read_line(lineno, raw_line)
    checker.check_semantics()
    stats = {
        "lines": len(raw_lines),
        "names": len(checker.names) - 1,
        "levels": len(checker.levels),
        "exprs": len(checker.exprs),
        "declarations": len(checker.decl_kinds),
        "inductives": len(checker.inductives),
        "ctors": len(checker.ctors),
        "recs": len(checker.recs),
        "dialect": "+".join(sorted(checker.dialects)) or "none",
    }
    return NdjsonValidationResult(
        ok=not checker.violations,
        violations=checker.violations,
        stats=stats,
    )


# ---------------------------------------------------------------------------
# NDJSON fixtures: verbatim reference-exporter output and the upstream
# reproducer transformations
# ---------------------------------------------------------------------------

# Verbatim `leanexport Foo -- Foo` output (export format 3.1.0) for the
# `nanoda_lib#95` reproducer source:
#   universe u
#   inductive Foo (α : Sort u) : Sort (max 1 u) where
#   | mk : α → Foo α
REAL_EXPORT_FOO_NDJSON = r'''
{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}
{"in":1,"str":{"pre":0,"str":"Foo"}}
{"in":2,"str":{"pre":0,"str":"u"}}
{"il":1,"param":2}
{"in":3,"str":{"pre":0,"str":"α"}}
{"ie":0,"sort":1}
{"il":2,"succ":0}
{"il":3,"max":[2,1]}
{"ie":1,"sort":3}
{"forallE":{"binderInfo":"default","body":1,"name":3,"type":0},"ie":2}
{"in":4,"str":{"pre":1,"str":"mk"}}
{"in":5,"str":{"pre":0,"str":"a"}}
{"in":6,"str":{"pre":5,"str":"_@"}}
{"in":7,"str":{"pre":6,"str":"_internal"}}
{"in":8,"str":{"pre":7,"str":"_hyg"}}
{"in":9,"num":{"i":0,"pre":8}}
{"bvar":0,"ie":3}
{"const":{"name":1,"us":[1]},"ie":4}
{"bvar":1,"ie":5}
{"app":{"arg":5,"fn":4},"ie":6}
{"forallE":{"binderInfo":"default","body":6,"name":9,"type":3},"ie":7}
{"forallE":{"binderInfo":"implicit","body":7,"name":3,"type":0},"ie":8}
{"in":10,"str":{"pre":1,"str":"rec"}}
{"in":11,"str":{"pre":0,"str":"u_1"}}
{"il":4,"param":11}
{"in":12,"str":{"pre":0,"str":"motive"}}
{"in":13,"str":{"pre":0,"str":"t"}}
{"app":{"arg":3,"fn":4},"ie":9}
{"ie":10,"sort":4}
{"forallE":{"binderInfo":"default","body":10,"name":13,"type":9},"ie":11}
{"in":14,"str":{"pre":0,"str":"mk"}}
{"const":{"name":4,"us":[1]},"ie":12}
{"bvar":2,"ie":13}
{"app":{"arg":13,"fn":12},"ie":14}
{"app":{"arg":3,"fn":14},"ie":15}
{"app":{"arg":15,"fn":5},"ie":16}
{"forallE":{"binderInfo":"default","body":16,"name":9,"type":5},"ie":17}
{"app":{"arg":13,"fn":4},"ie":18}
{"app":{"arg":3,"fn":13},"ie":19}
{"forallE":{"binderInfo":"default","body":19,"name":13,"type":18},"ie":20}
{"forallE":{"binderInfo":"default","body":20,"name":14,"type":17},"ie":21}
{"forallE":{"binderInfo":"implicit","body":21,"name":12,"type":11},"ie":22}
{"forallE":{"binderInfo":"implicit","body":22,"name":3,"type":0},"ie":23}
{"app":{"arg":3,"fn":5},"ie":24}
{"ie":25,"lam":{"binderInfo":"default","body":24,"name":9,"type":13}}
{"ie":26,"lam":{"binderInfo":"default","body":25,"name":14,"type":17}}
{"ie":27,"lam":{"binderInfo":"default","body":26,"name":12,"type":11}}
{"ie":28,"lam":{"binderInfo":"default","body":27,"name":3,"type":0}}
{"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[2],"name":4,"numFields":1,"numParams":1,"type":8}],"recs":[{"all":[1],"isUnsafe":false,"k":false,"levelParams":[11,2],"name":10,"numIndices":0,"numMinors":1,"numMotives":1,"numParams":1,"rules":[{"ctor":4,"nfields":1,"rhs":28}],"type":23}],"types":[{"all":[1],"ctors":[4],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[2],"name":1,"numIndices":0,"numNested":0,"numParams":1,"type":2}]}}
'''

# Verbatim `leanexport Two -- two_eq` output (export format 3.1.0) for the
# `nanoda_lib#96` reproducer source:
#   def two : Nat := 2
#   theorem two_eq : two = 2 := rfl
REAL_EXPORT_TWO_NDJSON = r'''
{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}
{"in":1,"str":{"pre":0,"str":"Eq"}}
{"in":2,"str":{"pre":0,"str":"u_1"}}
{"il":1,"param":2}
{"in":3,"str":{"pre":0,"str":"α"}}
{"ie":0,"sort":1}
{"in":4,"str":{"pre":0,"str":"a"}}
{"in":5,"str":{"pre":4,"str":"_@"}}
{"in":6,"str":{"pre":5,"str":"_internal"}}
{"in":7,"str":{"pre":6,"str":"_hyg"}}
{"in":8,"num":{"i":0,"pre":7}}
{"bvar":0,"ie":1}
{"bvar":1,"ie":2}
{"ie":3,"sort":0}
{"forallE":{"binderInfo":"default","body":3,"name":8,"type":2},"ie":4}
{"forallE":{"binderInfo":"default","body":4,"name":8,"type":1},"ie":5}
{"forallE":{"binderInfo":"implicit","body":5,"name":3,"type":0},"ie":6}
{"in":9,"str":{"pre":1,"str":"refl"}}
{"const":{"name":1,"us":[1]},"ie":7}
{"app":{"arg":2,"fn":7},"ie":8}
{"app":{"arg":1,"fn":8},"ie":9}
{"app":{"arg":1,"fn":9},"ie":10}
{"forallE":{"binderInfo":"default","body":10,"name":4,"type":1},"ie":11}
{"forallE":{"binderInfo":"implicit","body":11,"name":3,"type":0},"ie":12}
{"in":10,"str":{"pre":1,"str":"rec"}}
{"in":11,"str":{"pre":0,"str":"u"}}
{"il":2,"param":11}
{"in":12,"str":{"pre":0,"str":"motive"}}
{"in":13,"str":{"pre":0,"str":"t"}}
{"bvar":2,"ie":13}
{"app":{"arg":13,"fn":7},"ie":14}
{"app":{"arg":2,"fn":14},"ie":15}
{"app":{"arg":1,"fn":15},"ie":16}
{"ie":17,"sort":2}
{"forallE":{"binderInfo":"default","body":17,"name":13,"type":16},"ie":18}
{"forallE":{"binderInfo":"default","body":18,"name":8,"type":2},"ie":19}
{"in":14,"str":{"pre":0,"str":"refl"}}
{"app":{"arg":2,"fn":1},"ie":20}
{"const":{"name":9,"us":[1]},"ie":21}
{"app":{"arg":13,"fn":21},"ie":22}
{"app":{"arg":2,"fn":22},"ie":23}
{"app":{"arg":23,"fn":20},"ie":24}
{"bvar":3,"ie":25}
{"bvar":4,"ie":26}
{"app":{"arg":26,"fn":7},"ie":27}
{"app":{"arg":25,"fn":27},"ie":28}
{"app":{"arg":1,"fn":28},"ie":29}
{"app":{"arg":2,"fn":25},"ie":30}
{"app":{"arg":1,"fn":30},"ie":31}
{"forallE":{"binderInfo":"default","body":31,"name":13,"type":29},"ie":32}
{"forallE":{"binderInfo":"implicit","body":32,"name":8,"type":25},"ie":33}
{"forallE":{"binderInfo":"default","body":33,"name":14,"type":24},"ie":34}
{"forallE":{"binderInfo":"implicit","body":34,"name":12,"type":19},"ie":35}
{"forallE":{"binderInfo":"implicit","body":35,"name":8,"type":1},"ie":36}
{"forallE":{"binderInfo":"implicit","body":36,"name":3,"type":0},"ie":37}
{"ie":38,"lam":{"binderInfo":"default","body":1,"name":14,"type":24}}
{"ie":39,"lam":{"binderInfo":"default","body":38,"name":12,"type":19}}
{"ie":40,"lam":{"binderInfo":"default","body":39,"name":8,"type":1}}
{"ie":41,"lam":{"binderInfo":"implicit","body":40,"name":3,"type":0}}
{"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[2],"name":9,"numFields":0,"numParams":2,"type":12}],"recs":[{"all":[1],"isUnsafe":false,"k":true,"levelParams":[11,2],"name":10,"numIndices":1,"numMinors":1,"numMotives":1,"numParams":2,"rules":[{"ctor":9,"nfields":0,"rhs":41}],"type":37}],"types":[{"all":[1],"ctors":[9],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[2],"name":1,"numIndices":1,"numNested":0,"numParams":2,"type":6}]}}
{"in":15,"str":{"pre":0,"str":"Nat"}}
{"il":3,"succ":0}
{"ie":42,"sort":3}
{"in":16,"str":{"pre":15,"str":"zero"}}
{"in":17,"str":{"pre":15,"str":"succ"}}
{"const":{"name":15,"us":[]},"ie":43}
{"in":18,"str":{"pre":0,"str":"n"}}
{"forallE":{"binderInfo":"default","body":43,"name":18,"type":43},"ie":44}
{"in":19,"str":{"pre":15,"str":"rec"}}
{"forallE":{"binderInfo":"default","body":17,"name":13,"type":43},"ie":45}
{"in":20,"str":{"pre":0,"str":"zero"}}
{"const":{"name":16,"us":[]},"ie":46}
{"app":{"arg":46,"fn":1},"ie":47}
{"in":21,"str":{"pre":0,"str":"succ"}}
{"in":22,"str":{"pre":0,"str":"n_ih"}}
{"app":{"arg":1,"fn":13},"ie":48}
{"const":{"name":17,"us":[]},"ie":49}
{"app":{"arg":2,"fn":49},"ie":50}
{"app":{"arg":50,"fn":25},"ie":51}
{"forallE":{"binderInfo":"default","body":51,"name":22,"type":48},"ie":52}
{"forallE":{"binderInfo":"default","body":52,"name":18,"type":43},"ie":53}
{"app":{"arg":1,"fn":25},"ie":54}
{"forallE":{"binderInfo":"default","body":54,"name":13,"type":43},"ie":55}
{"forallE":{"binderInfo":"default","body":55,"name":21,"type":53},"ie":56}
{"forallE":{"binderInfo":"default","body":56,"name":20,"type":47},"ie":57}
{"forallE":{"binderInfo":"implicit","body":57,"name":12,"type":45},"ie":58}
{"ie":59,"lam":{"binderInfo":"default","body":2,"name":21,"type":53}}
{"ie":60,"lam":{"binderInfo":"default","body":59,"name":20,"type":47}}
{"ie":61,"lam":{"binderInfo":"default","body":60,"name":12,"type":45}}
{"app":{"arg":1,"fn":2},"ie":62}
{"const":{"name":19,"us":[2]},"ie":63}
{"app":{"arg":25,"fn":63},"ie":64}
{"app":{"arg":13,"fn":64},"ie":65}
{"app":{"arg":2,"fn":65},"ie":66}
{"app":{"arg":1,"fn":66},"ie":67}
{"app":{"arg":67,"fn":62},"ie":68}
{"ie":69,"lam":{"binderInfo":"default","body":68,"name":18,"type":43}}
{"ie":70,"lam":{"binderInfo":"default","body":69,"name":21,"type":53}}
{"ie":71,"lam":{"binderInfo":"default","body":70,"name":20,"type":47}}
{"ie":72,"lam":{"binderInfo":"default","body":71,"name":12,"type":45}}
{"inductive":{"ctors":[{"cidx":0,"induct":15,"isUnsafe":false,"levelParams":[],"name":16,"numFields":0,"numParams":0,"type":43},{"cidx":1,"induct":15,"isUnsafe":false,"levelParams":[],"name":17,"numFields":1,"numParams":0,"type":44}],"recs":[{"all":[15],"isUnsafe":false,"k":false,"levelParams":[11],"name":19,"numIndices":0,"numMinors":2,"numMotives":1,"numParams":0,"rules":[{"ctor":16,"nfields":0,"rhs":61},{"ctor":17,"nfields":1,"rhs":72}],"type":58}],"types":[{"all":[15],"ctors":[16,17],"isRec":true,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":15,"numIndices":0,"numNested":0,"numParams":0,"type":42}]}}
{"in":23,"str":{"pre":0,"str":"OfNat"}}
{"il":4,"succ":2}
{"ie":73,"sort":4}
{"in":24,"str":{"pre":0,"str":"x"}}
{"in":25,"str":{"pre":24,"str":"_@"}}
{"in":26,"str":{"pre":25,"str":"Init"}}
{"in":27,"str":{"pre":26,"str":"Prelude"}}
{"in":28,"num":{"i":1822880135,"pre":27}}
{"in":29,"str":{"pre":28,"str":"_hygCtx"}}
{"in":30,"str":{"pre":29,"str":"_hyg"}}
{"in":31,"num":{"i":3,"pre":30}}
{"forallE":{"binderInfo":"default","body":73,"name":31,"type":43},"ie":74}
{"forallE":{"binderInfo":"default","body":74,"name":3,"type":73},"ie":75}
{"in":32,"str":{"pre":23,"str":"mk"}}
{"in":33,"str":{"pre":0,"str":"ofNat"}}
{"const":{"name":23,"us":[2]},"ie":76}
{"app":{"arg":13,"fn":76},"ie":77}
{"app":{"arg":2,"fn":77},"ie":78}
{"forallE":{"binderInfo":"default","body":78,"name":33,"type":2},"ie":79}
{"forallE":{"binderInfo":"implicit","body":79,"name":31,"type":43},"ie":80}
{"forallE":{"binderInfo":"implicit","body":80,"name":3,"type":73},"ie":81}
{"in":34,"str":{"pre":23,"str":"rec"}}
{"app":{"arg":2,"fn":76},"ie":82}
{"app":{"arg":1,"fn":82},"ie":83}
{"forallE":{"binderInfo":"default","body":0,"name":13,"type":83},"ie":84}
{"in":35,"str":{"pre":0,"str":"mk"}}
{"const":{"name":32,"us":[2]},"ie":85}
{"app":{"arg":25,"fn":85},"ie":86}
{"app":{"arg":13,"fn":86},"ie":87}
{"app":{"arg":1,"fn":87},"ie":88}
{"app":{"arg":88,"fn":2},"ie":89}
{"forallE":{"binderInfo":"default","body":89,"name":33,"type":13},"ie":90}
{"app":{"arg":25,"fn":76},"ie":91}
{"app":{"arg":13,"fn":91},"ie":92}
{"forallE":{"binderInfo":"default","body":48,"name":13,"type":92},"ie":93}
{"forallE":{"binderInfo":"default","body":93,"name":35,"type":90},"ie":94}
{"forallE":{"binderInfo":"implicit","body":94,"name":12,"type":84},"ie":95}
{"forallE":{"binderInfo":"implicit","body":95,"name":31,"type":43},"ie":96}
{"forallE":{"binderInfo":"implicit","body":96,"name":3,"type":73},"ie":97}
{"ie":98,"lam":{"binderInfo":"default","body":62,"name":33,"type":25}}
{"ie":99,"lam":{"binderInfo":"default","body":98,"name":35,"type":90}}
{"ie":100,"lam":{"binderInfo":"default","body":99,"name":12,"type":84}}
{"ie":101,"lam":{"binderInfo":"default","body":100,"name":31,"type":43}}
{"ie":102,"lam":{"binderInfo":"default","body":101,"name":3,"type":73}}
{"inductive":{"ctors":[{"cidx":0,"induct":23,"isUnsafe":false,"levelParams":[11],"name":32,"numFields":1,"numParams":2,"type":81}],"recs":[{"all":[23],"isUnsafe":false,"k":false,"levelParams":[2,11],"name":34,"numIndices":0,"numMinors":1,"numMotives":1,"numParams":2,"rules":[{"ctor":32,"nfields":1,"rhs":102}],"type":97}],"types":[{"all":[23],"ctors":[32],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[11],"name":23,"numIndices":0,"numNested":0,"numParams":2,"type":75}]}}
{"in":36,"str":{"pre":23,"str":"ofNat"}}
{"in":37,"str":{"pre":0,"str":"self"}}
{"forallE":{"binderInfo":"instImplicit","body":13,"name":37,"type":83},"ie":103}
{"forallE":{"binderInfo":"default","body":103,"name":31,"type":43},"ie":104}
{"forallE":{"binderInfo":"implicit","body":104,"name":3,"type":73},"ie":105}
{"ie":106,"proj":{"idx":0,"struct":1,"typeName":23}}
{"ie":107,"lam":{"binderInfo":"instImplicit","body":106,"name":37,"type":83}}
{"ie":108,"lam":{"binderInfo":"default","body":107,"name":31,"type":43}}
{"ie":109,"lam":{"binderInfo":"default","body":108,"name":3,"type":73}}
{"def":{"all":[36],"hints":"abbrev","levelParams":[11],"name":36,"safety":"safe","type":105,"value":109}}
{"in":38,"str":{"pre":0,"str":"instOfNatNat"}}
{"const":{"name":23,"us":[0]},"ie":110}
{"app":{"arg":43,"fn":110},"ie":111}
{"app":{"arg":1,"fn":111},"ie":112}
{"forallE":{"binderInfo":"default","body":112,"name":18,"type":43},"ie":113}
{"const":{"name":32,"us":[0]},"ie":114}
{"app":{"arg":43,"fn":114},"ie":115}
{"app":{"arg":1,"fn":115},"ie":116}
{"app":{"arg":1,"fn":116},"ie":117}
{"ie":118,"lam":{"binderInfo":"default","body":117,"name":18,"type":43}}
{"def":{"all":[38],"hints":{"regular":1},"levelParams":[],"name":38,"safety":"safe","type":113,"value":118}}
{"in":39,"str":{"pre":0,"str":"two"}}
{"const":{"name":36,"us":[0]},"ie":119}
{"app":{"arg":43,"fn":119},"ie":120}
{"ie":121,"natVal":"2"}
{"app":{"arg":121,"fn":120},"ie":122}
{"const":{"name":38,"us":[]},"ie":123}
{"app":{"arg":121,"fn":123},"ie":124}
{"app":{"arg":124,"fn":122},"ie":125}
{"def":{"all":[39],"hints":{"regular":2},"levelParams":[],"name":39,"safety":"safe","type":43,"value":125}}
{"in":40,"str":{"pre":0,"str":"rfl"}}
{"const":{"name":1,"us":[2]},"ie":126}
{"app":{"arg":2,"fn":126},"ie":127}
{"app":{"arg":1,"fn":127},"ie":128}
{"app":{"arg":1,"fn":128},"ie":129}
{"forallE":{"binderInfo":"implicit","body":129,"name":4,"type":1},"ie":130}
{"forallE":{"binderInfo":"implicit","body":130,"name":3,"type":17},"ie":131}
{"const":{"name":9,"us":[2]},"ie":132}
{"app":{"arg":2,"fn":132},"ie":133}
{"app":{"arg":1,"fn":133},"ie":134}
{"ie":135,"lam":{"binderInfo":"implicit","body":134,"name":4,"type":1}}
{"ie":136,"lam":{"binderInfo":"implicit","body":135,"name":3,"type":17}}
{"def":{"all":[40],"hints":{"regular":1},"levelParams":[11],"name":40,"safety":"safe","type":131,"value":136}}
{"in":41,"str":{"pre":0,"str":"two_eq"}}
{"const":{"name":1,"us":[3]},"ie":137}
{"app":{"arg":43,"fn":137},"ie":138}
{"const":{"name":39,"us":[]},"ie":139}
{"app":{"arg":139,"fn":138},"ie":140}
{"app":{"arg":125,"fn":140},"ie":141}
{"const":{"name":40,"us":[3]},"ie":142}
{"app":{"arg":43,"fn":142},"ie":143}
{"app":{"arg":139,"fn":143},"ie":144}
{"thm":{"all":[41],"levelParams":[],"name":41,"type":141,"value":144}}
'''

ISSUE95_SOURCE = (
    "universe u\n"
    "inductive Foo (α : Sort u) : Sort (max 1 u) where\n"
    "| mk : α → Foo α\n"
)
ISSUE96_SOURCE = "def two : Nat := 2\ntheorem two_eq : two = 2 := rfl\n"
ISSUE16877_SOURCE = (
    'theorem s : "a" = "a" := rfl\n'
    "theorem n : nat_lit 10 = nat_lit 10 := rfl\n"
)


def real_export_foo() -> bytes:
    return (REAL_EXPORT_FOO_NDJSON.strip("\n") + "\n").encode("utf-8")


def real_export_two() -> bytes:
    return (REAL_EXPORT_TWO_NDJSON.strip("\n") + "\n").encode("utf-8")


def _dump_records(records: list[dict[str, Any]]) -> bytes:
    return ("\n".join(json.dumps(r) for r in records) + "\n").encode("utf-8")


def apply_issue96_dual_kind(raw: bytes) -> bytes:
    """The `nanoda_lib#96` transformation: the object holding `def two`
    additionally gets an ill-typed copy of `theorem two_eq` whose value is
    its own type."""
    objs = [json.loads(line) for line in raw.decode("utf-8").splitlines()]
    thm = dict(next(o["thm"] for o in objs if "thm" in o))
    thm["value"] = thm["type"]
    next(o for o in objs if "def" in o)["thm"] = thm
    return _dump_records(objs)


def apply_issue95_imax(raw: bytes) -> bytes:
    """The `nanoda_lib#95` transformation: add level `imax 0 u` and make the
    first `Foo.{u}` constant (the one in `Foo.mk`'s return type) use it,
    shifting later level ids so back-references stay continuous."""
    objs = [json.loads(line) for line in raw.decode("utf-8").splitlines()]
    i = next(
        k for k, o in enumerate(objs)
        if isinstance(o.get("const"), dict) and o["const"].get("name") == 1
    )
    n = max(o.get("il", 0) for o in objs[:i]) + 1

    def sh(x: int) -> int:
        return x + 1 if x >= n else x

    for o in objs[i:]:
        if "il" in o:
            o["il"] = sh(o["il"])
            if "succ" in o:
                o["succ"] = sh(o["succ"])
            for k in ("max", "imax"):
                if k in o:
                    o[k] = [sh(x) for x in o[k]]
        if "sort" in o:
            o["sort"] = sh(o["sort"])
        if "const" in o:
            o["const"]["us"] = [sh(x) for x in o["const"]["us"]]
    objs[i]["const"]["us"] = [n]
    objs.insert(i, {"il": n, "imax": [0, 1]})
    return _dump_records(objs)


def apply_issue16877_literal(raw: bytes, kind: str, x: str, y: str) -> bytes:
    """The `lean4#16877` transformation on a `Lit.lean` export: rewrite the
    literal on the left of `"a" = "a"` (or `10 = 10`) to raw JSON body `x`
    and give the right side a new literal `y`."""
    key = {"str": "strVal", "nat": "natVal"}[kind]
    old = {"str": "a", "nat": "10"}[kind]
    lines = raw.decode("utf-8", errors="surrogateescape").splitlines()
    mx = max(json.loads(line).get("ie", -1) for line in lines[1:])
    i = next(
        k for k, line in enumerate(lines)
        if line.endswith(f'"{key}":"{old}"}}')
    )
    k_id = json.loads(lines[i])["ie"]
    lines[i] = f'{{"ie":{k_id},"{key}":"{x}"}}'
    new = mx + 1
    lines.insert(i + 1, f'{{"ie":{new},"{key}":"{y}"}}')
    apps = {
        json.loads(line)["ie"]: json.loads(line)["app"]
        for line in lines if line.startswith('{"app"')
    }
    for j, line in enumerate(lines):
        if line.startswith('{"app"'):
            o = json.loads(line)
            if (
                o["app"]["arg"] == k_id
                and apps.get(o["app"]["fn"], {}).get("arg") == k_id
            ):
                o["app"]["arg"] = new
                lines[j] = json.dumps(o)
                break
    return ("\n".join(lines) + "\n").encode("utf-8", "surrogateescape")


META_RECORD: dict[str, Any] = {
    "meta": {
        "exporter": {"name": "storm-proto-fixture", "version": "0"},
        "format": {"version": "3.1.0"},
    }
}
META_LINE = (json.dumps(META_RECORD) + "\n").encode("utf-8")


def with_meta(body: bytes) -> bytes:
    """Prefix a headerless fixture body with a `meta` line."""
    return META_LINE + body


def _def(name: int, ty: int, value: int, lps: list[int] | None = None) -> dict[str, Any]:
    return {"def": {
        "name": name, "levelParams": lps or [], "type": ty, "value": value,
        "hints": "abbrev", "safety": "safe", "all": [name],
    }}


def _thm(name: int, ty: int, value: int, lps: list[int] | None = None) -> dict[str, Any]:
    return {"thm": {
        "name": name, "levelParams": lps or [], "type": ty, "value": value,
        "all": [name],
    }}


def _ind(name: int, ty: int, ctors: list[int], *, lps: list[int] | None = None,
         num_params: int = 0, num_indices: int = 0, is_rec: bool = False,
         num_nested: int = 0, all_names: list[int] | None = None) -> dict[str, Any]:
    return {
        "name": name, "levelParams": lps or [], "type": ty,
        "numParams": num_params, "numIndices": num_indices,
        "all": all_names or [name], "ctors": ctors, "numNested": num_nested,
        "isRec": is_rec, "isUnsafe": False, "isReflexive": False,
    }


def _ctor(name: int, ty: int, induct: int, *, cidx: int = 0,
          lps: list[int] | None = None, num_params: int = 0,
          num_fields: int = 0) -> dict[str, Any]:
    return {
        "name": name, "levelParams": lps or [], "type": ty, "induct": induct,
        "cidx": cidx, "numParams": num_params, "numFields": num_fields,
        "isUnsafe": False,
    }


def _rec(name: int, ty: int, all_names: list[int], rules: list[dict[str, int]],
         *, lps: list[int] | None = None, num_params: int = 0,
         num_motives: int = 1, num_minors: int = 0) -> dict[str, Any]:
    return {
        "name": name, "levelParams": lps or [], "type": ty, "all": all_names,
        "numParams": num_params, "numIndices": 0, "numMotives": num_motives,
        "numMinors": num_minors, "rules": rules, "k": False,
        "isUnsafe": False,
    }


def _group(dialect: str, types: list[dict[str, Any]],
           ctors: list[dict[str, Any]],
           recs: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """Render one mutual inductive group in the bundled or flat dialect."""
    if dialect == "bundled":
        return [{"inductive": {"types": types, "ctors": ctors, "recs": recs}}]
    if dialect != "flat":
        raise ValueError(f"unknown NDJSON dialect: {dialect}")
    return (
        [{"inductive": t} for t in types]
        + [{"ctor": c} for c in ctors]
        + [{"rec": r} for r in recs]
    )


def build_v2_nanoda97_ndjson(dialect: str = "bundled") -> bytes:
    """Structural reproduction of the 10-declaration `nanoda_lib#97` export:
    `False`, `False.rec`, `Cov`, the non-prefixed constructor `Mk`,
    `Cov.rec`, the nested inductive `Shadow`, `Shadow.step`, `Shadow.rec`,
    `Shadow.rec_1`, and `boom : False`, including the projection
    `Proj(Cov, 0, Mk ...)`.

    The upstream witness file is not public, so this fixture reproduces the
    declaration tables and the vulnerable shape (a non-prefixed constructor
    on a container that another inductive uses as a nested occurrence); the
    recursor types are placeholders and it is not a type-correct witness."""
    records: list[dict[str, Any]] = [
        META_RECORD,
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
    ]
    records += _group(
        dialect,
        [_ind(1, 0, [])],
        [],
        [_rec(2, 0, [1], [], lps=[3])],
    )
    records += _group(
        dialect,
        [_ind(4, 14, [5], lps=[3], num_params=2)],
        [_ctor(5, 17, 4, lps=[3], num_params=2, num_fields=1)],
        [_rec(6, 14, [4], [{"ctor": 5, "nfields": 1, "rhs": 28}],
              lps=[3], num_params=2, num_minors=1)],
    )
    records += _group(
        dialect,
        [_ind(7, 1, [8], is_rec=True, num_nested=1)],
        [_ctor(8, 22, 7, num_fields=1)],
        [
            _rec(9, 28, [7], [{"ctor": 8, "nfields": 1, "rhs": 28}],
                 lps=[3], num_motives=2, num_minors=2),
            _rec(10, 28, [7], [{"ctor": 5, "nfields": 1, "rhs": 28}],
                 lps=[3], num_motives=2, num_minors=2),
        ],
    )
    records.append(_thm(11, 7, 28))
    return _dump_records(records)


def build_v2_benign_rosetree_ndjson(dialect: str = "bundled") -> bytes:
    """Benign nested inductive NDJSON (`List` + `RoseTree` with prefixed
    constructors `List.nil` and `RoseTree.node`)."""
    records: list[dict[str, Any]] = [
        META_RECORD,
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
    ]
    records += _group(
        dialect,
        [_ind(1, 4, [2], num_params=1)],
        [_ctor(2, 5, 1, num_params=1)],
        [],
    )
    records += _group(
        dialect,
        [_ind(3, 0, [4], is_rec=True, num_nested=1)],
        [_ctor(4, 8, 3, num_fields=1)],
        [],
    )
    return _dump_records(records)


def build_v3_two_ndjson(*, dual_kind: bool = True) -> bytes:
    """`nanoda_lib#96` on the verbatim `Two.lean` export: the benign control
    (`dual_kind=False`) or the exact dual-kind reproducer in which one object
    holds `def two` and an ill-typed `thm two_eq` whose value is its type."""
    raw = real_export_two()
    return apply_issue96_dual_kind(raw) if dual_kind else raw


def build_v4_foo_ndjson(mode: str = "imax_0_u", dialect: str = "bundled") -> bytes:
    """Build `nanoda_lib#95` `Foo.{u}` NDJSON with canonical or non-canonical
    constructor return levels (synthetic variants; `real_export_foo` and
    `apply_issue95_imax` give the verbatim reproducer)."""
    records: list[dict[str, Any]] = [
        META_RECORD,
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
        {"il": 9, "max": [0, 0]},        # max 0 0 (disguised zero)
        {"il": 10, "imax": [9, 2]},      # imax (max 0 0) 1
        {"il": 11, "max": [1, 0]},       # max u 0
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
    elif mode == "max_u_0":
        ret_us = [11]
    elif mode == "imax_u_u":
        ret_us = [7]
    elif mode == "swapped":
        lparams = [1, 6]
        ret_us = [8, 1]
    elif mode == "wrong_arity":
        ret_us = [1, 1]
    elif mode == "induct_sort_imax_0":
        ret_us = [1]
        sort_lid = 4
    elif mode == "induct_sort_imax_disguised_zero":
        ret_us = [1]
        sort_lid = 10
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
    ])
    records += _group(
        dialect,
        [_ind(2, 4, [3], lps=lparams, num_params=1)],
        [_ctor(3, 8, 2, lps=lparams, num_params=1, num_fields=1)],
        [],
    )
    return _dump_records(records)


def _box_fixture(struct_records: list[dict[str, Any]], struct_eid: int,
                 *, alias_name: bool = False) -> bytes:
    """`BoxA` / `BoxB` single-field structures plus one projection
    `Proj(BoxA, 0, <struct_eid>)`; `struct_records` build the scrutinee from
    the shared expressions (ie 6 = `BoxB.mk`, ie 7 = `0`, ie 8 = `BoxB.mk 0`,
    ie 9 = `bvar 0`, ie 20 = `BoxA.mk 0`)."""
    records: list[dict[str, Any]] = [
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "BoxA"}},
        {"in": 2, "str": {"pre": 1, "str": "mk"}},
        {"in": 3, "str": {"pre": 0, "str": "BoxB"}},
        {"in": 4, "str": {"pre": 3, "str": "mk"}},
        {"in": 5, "str": {"pre": 0, "str": "Nat"}},
        {"in": 6, "str": {"pre": 0, "str": "x"}},
        {"in": 8, "str": {"pre": 0, "str": "alias"}},
        {"in": 9, "str": {"pre": 0, "str": "probe"}},
    ]
    if alias_name:
        # A second id for the existing name `BoxB.mk`.
        records.append({"in": 7, "str": {"pre": 3, "str": "mk"}})
    records += [
        {"il": 1, "succ": 0},
        {"ie": 0, "sort": 1},
        {"ie": 1, "const": {"name": 5, "us": []}},
        {"ie": 2, "const": {"name": 1, "us": []}},
        {"ie": 3, "const": {"name": 3, "us": []}},
        {"ie": 4, "forallE": {"name": 6, "type": 1, "body": 2, "binderInfo": "default"}},
        {"ie": 5, "forallE": {"name": 6, "type": 1, "body": 3, "binderInfo": "default"}},
        {"ie": 6, "const": {"name": 7 if alias_name else 4, "us": []}},
        {"ie": 7, "natVal": "0"},
        {"ie": 8, "app": {"fn": 6, "arg": 7}},
        {"ie": 9, "bvar": 0},
        {"ie": 19, "const": {"name": 2, "us": []}},
        {"ie": 20, "app": {"fn": 19, "arg": 7}},
    ]
    records += _group(
        "bundled",
        [_ind(1, 0, [2])], [_ctor(2, 4, 1, num_fields=1)], [],
    )
    records += _group(
        "bundled",
        [_ind(3, 0, [4])], [_ctor(4, 5, 3, num_fields=1)], [],
    )
    records.append(_def(8, 3, 8))
    records += struct_records
    records.append({"ie": 40, "proj": {"typeName": 1, "idx": 0, "struct": struct_eid}})
    records.append(_def(9, 1, 40))
    return _dump_records(records)


def build_v2_proj_fixture(variant: str) -> bytes:
    """Projection scrutinee variants. Mismatched (`BoxB` constructor under a
    `BoxA` projection): `direct`, `let_mdata_bvar`, `beta_identity`,
    `nested_let`, `alias_def`, `let_builds_ctor`, `alias_name_id`. Benign:
    `benign_direct`, `benign_let`, `benign_beta`."""
    lam = {"name": 6, "type": 3, "body": 9, "binderInfo": "default"}
    variants: dict[str, tuple[list[dict[str, Any]], int, bool]] = {
        "direct": ([], 8, False),
        "alias_name_id": ([], 8, True),
        "let_mdata_bvar": ([
            {"ie": 30, "mdata": {"data": {}, "expr": 9}},
            {"ie": 31, "letE": {"name": 6, "type": 3, "value": 8, "body": 30, "nondep": False}},
        ], 31, False),
        "beta_identity": ([
            {"ie": 30, "lam": lam},
            {"ie": 31, "app": {"fn": 30, "arg": 8}},
        ], 31, False),
        "nested_let": ([
            {"ie": 30, "letE": {"name": 6, "type": 3, "value": 9, "body": 9, "nondep": False}},
            {"ie": 31, "letE": {"name": 6, "type": 3, "value": 8, "body": 30, "nondep": False}},
        ], 31, False),
        "alias_def": ([
            {"ie": 31, "const": {"name": 8, "us": []}},
        ], 31, False),
        "let_builds_ctor": ([
            {"ie": 30, "app": {"fn": 6, "arg": 9}},
            {"ie": 31, "letE": {"name": 6, "type": 1, "value": 7, "body": 30, "nondep": False}},
        ], 31, False),
        "benign_direct": ([], 20, False),
        "benign_let": ([
            {"ie": 30, "mdata": {"data": {}, "expr": 9}},
            {"ie": 31, "letE": {"name": 6, "type": 2, "value": 20, "body": 30, "nondep": False}},
        ], 31, False),
        "benign_beta": ([
            {"ie": 30, "lam": {"name": 6, "type": 2, "body": 9, "binderInfo": "default"}},
            {"ie": 31, "app": {"fn": 30, "arg": 20}},
        ], 31, False),
    }
    recs, struct_eid, alias = variants[variant]
    return _box_fixture(recs, struct_eid, alias_name=alias)


def build_v1_bool_ndjson(variant: str = "canonical") -> bytes:
    """`Bool` export variants: `canonical`, `poly_def` (`def Bool.true.{u}`),
    `poly_inductive`, `single_ctor` (`inductive Bool | true`), `swapped`
    (constructor order), `dotted` (`«Bool.true»`), `nested_namespace`
    (`Spoof.Bool.true`), and `flat_split` (`«Spoof.Bool».true`)."""
    records: list[dict[str, Any]] = [
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "Bool"}},
        {"in": 2, "str": {"pre": 1, "str": "false"}},
        {"in": 3, "str": {"pre": 1, "str": "true"}},
        {"in": 4, "str": {"pre": 0, "str": "u"}},
        {"in": 5, "str": {"pre": 0, "str": "Bool.true"}},
        {"in": 6, "str": {"pre": 0, "str": "Spoof"}},
        {"in": 7, "str": {"pre": 6, "str": "Bool"}},
        {"in": 8, "str": {"pre": 7, "str": "true"}},
        {"in": 9, "str": {"pre": 0, "str": "Spoof.Bool"}},
        {"in": 10, "str": {"pre": 9, "str": "true"}},
        {"il": 1, "succ": 0},
        {"il": 2, "param": 4},
        {"il": 3, "succ": 2},
        {"ie": 0, "sort": 1},
        {"ie": 1, "const": {"name": 1, "us": []}},
        {"ie": 2, "sort": 3},
        {"ie": 3, "const": {"name": 1, "us": [2]}},
        {"ie": 4, "sort": 0},
    ]
    canonical = _group(
        "bundled",
        [_ind(1, 0, [2, 3])],
        [_ctor(2, 1, 1, cidx=0), _ctor(3, 1, 1, cidx=1)],
        [],
    )
    if variant == "canonical":
        records += canonical
    elif variant == "poly_def":
        records.append(_def(3, 2, 2, lps=[4]))
    elif variant == "poly_inductive":
        records += _group(
            "bundled",
            [_ind(1, 2, [3], lps=[4])],
            [_ctor(3, 3, 1, lps=[4])],
            [],
        )
    elif variant == "single_ctor":
        records += _group(
            "bundled", [_ind(1, 0, [3])], [_ctor(3, 1, 1)], [],
        )
    elif variant == "swapped":
        records += _group(
            "bundled",
            [_ind(1, 0, [3, 2])],
            [_ctor(3, 1, 1, cidx=0), _ctor(2, 1, 1, cidx=1)],
            [],
        )
    elif variant == "dotted":
        records += canonical
        records.append(_def(5, 4, 4))
    elif variant == "nested_namespace":
        records += canonical
        records.append(_def(8, 4, 4))
    elif variant == "flat_split":
        records += canonical
        records.append(_def(10, 4, 4))
    else:
        raise ValueError(f"unknown V1 fixture variant: {variant}")
    return _dump_records(records)


@dataclass(frozen=True)
class EvasionCase:
    """One pinned NDJSON regression: `expected_tag == ""` means the payload
    must be accepted (a benign control)."""
    vector: str
    round: str
    label: str
    build: Callable[[], bytes]
    expected_tag: str


def _lines(*lines: bytes) -> bytes:
    return with_meta(b"".join(line + b"\n" for line in lines))


def _mutate(base: bytes, fn: Callable[[list[dict[str, Any]]], None]) -> bytes:
    objs = [json.loads(line) for line in base.decode("utf-8").splitlines()]
    fn(objs)
    return _dump_records(objs)


def _decoy_duplicate_ctor() -> bytes:
    """`Foo.mk` with `imax 0 u` followed by a canonical decoy declaration of
    the same constructor (last-wins readers would only check the decoy)."""
    def fn(objs: list[dict[str, Any]]) -> None:
        objs.extend([
            {"ie": 15, "const": {"name": 2, "us": [1]}},
            {"ie": 16, "app": {"fn": 15, "arg": 3}},
            {"ie": 17, "forallE": {"name": 5, "type": 2, "body": 16, "binderInfo": "default"}},
            {"ie": 18, "forallE": {"name": 4, "type": 0, "body": 17, "binderInfo": "default"}},
            {"ctor": _ctor(3, 18, 2, lps=[1], num_params=1, num_fields=1)},
        ])
    return _mutate(build_v4_foo_ndjson("imax_0_u", "flat"), fn)


def _dangling_inductive_name() -> bytes:
    return _dump_records([
        META_RECORD,
        {"in": 2, "str": {"pre": 0, "str": "Mk"}},
        {"il": 1, "succ": 0},
        {"ie": 0, "sort": 1},
        {"ie": 1, "const": {"name": 2, "us": []}},
        {"inductive": {
            "types": [_ind(99, 0, [2])], "ctors": [_ctor(2, 1, 99)], "recs": [],
        }},
    ])


def _dotted_nested_inductive() -> bytes:
    return _dump_records([
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "_nested.Cov_1"}},
        {"in": 2, "str": {"pre": 1, "str": "mk"}},
        {"il": 1, "succ": 0},
        {"ie": 0, "sort": 1},
        {"ie": 1, "const": {"name": 1, "us": []}},
        {"inductive": {
            "types": [_ind(1, 0, [2])], "ctors": [_ctor(2, 1, 1)], "recs": [],
        }},
    ])


def _impl_nested_container() -> bytes:
    """`Evil._impl` with constructor `Evil.Mk._impl` (the companion shape
    exempt from the prefix rule) used as a nested container by `Shadow`."""
    return _dump_records([
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "Evil"}},
        {"in": 2, "str": {"pre": 1, "str": "_impl"}},
        {"in": 3, "str": {"pre": 1, "str": "Mk"}},
        {"in": 4, "str": {"pre": 3, "str": "_impl"}},
        {"in": 5, "str": {"pre": 0, "str": "Shadow"}},
        {"in": 6, "str": {"pre": 5, "str": "step"}},
        {"in": 7, "str": {"pre": 0, "str": "α"}},
        {"il": 1, "succ": 0},
        {"ie": 0, "sort": 1},
        {"ie": 1, "bvar": 0},
        {"ie": 2, "const": {"name": 2, "us": []}},
        {"ie": 3, "app": {"fn": 2, "arg": 1}},
        {"ie": 4, "forallE": {"name": 7, "type": 0, "body": 0, "binderInfo": "default"}},
        {"ie": 5, "forallE": {"name": 7, "type": 0, "body": 3, "binderInfo": "default"}},
        {"ie": 6, "const": {"name": 5, "us": []}},
        {"ie": 7, "app": {"fn": 2, "arg": 6}},
        {"ie": 8, "forallE": {"name": 7, "type": 7, "body": 6, "binderInfo": "default"}},
        {"inductive": {
            "types": [_ind(2, 4, [4], num_params=1)],
            "ctors": [_ctor(4, 5, 2, num_params=1)],
            "recs": [],
        }},
        {"inductive": {
            "types": [_ind(5, 0, [6], is_rec=True, num_nested=1)],
            "ctors": [_ctor(6, 8, 5, num_fields=1)],
            "recs": [],
        }},
    ])


def _foo_mutation(fn: Callable[[list[dict[str, Any]]], None]) -> Callable[[], bytes]:
    return lambda: _mutate(build_v4_foo_ndjson("canonical"), fn)


def _set_ctor_fields(num_fields: int) -> Callable[[list[dict[str, Any]]], None]:
    def fn(objs: list[dict[str, Any]]) -> None:
        objs[-1]["inductive"]["ctors"][0]["numFields"] = num_fields
    return fn


def _add_rec_rule(nfields: int) -> Callable[[list[dict[str, Any]]], None]:
    def fn(objs: list[dict[str, Any]]) -> None:
        objs.insert(-1, {"in": 7, "str": {"pre": 2, "str": "rec"}})
        objs[-1]["inductive"]["recs"].append(
            _rec(7, 4, [2], [{"ctor": 3, "nfields": nfields, "rhs": 2}],
                 lps=[1], num_params=1, num_minors=1)
        )
    return fn


def _return_arg_noncanonical() -> bytes:
    """`FooIdx.mk : FooIdx.{u} (FooIdx.{max 0 u} (Sort u))`: the
    non-canonical occurrence hides in a return-type index argument."""
    return _dump_records([
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "u"}},
        {"in": 2, "str": {"pre": 0, "str": "FooIdx"}},
        {"in": 3, "str": {"pre": 2, "str": "mk"}},
        {"in": 4, "str": {"pre": 0, "str": "i"}},
        {"il": 1, "param": 1},
        {"il": 2, "succ": 1},
        {"il": 3, "max": [0, 1]},
        {"ie": 0, "sort": 2},
        {"ie": 1, "forallE": {"name": 4, "type": 0, "body": 0, "binderInfo": "default"}},
        {"ie": 2, "const": {"name": 2, "us": [1]}},
        {"ie": 3, "const": {"name": 2, "us": [3]}},
        {"ie": 4, "sort": 1},
        {"ie": 5, "app": {"fn": 3, "arg": 4}},
        {"ie": 6, "app": {"fn": 2, "arg": 5}},
        {"inductive": {
            "types": [_ind(2, 1, [3], lps=[1], num_indices=1)],
            "ctors": [_ctor(3, 6, 2, lps=[1])],
            "recs": [],
        }},
    ])


def _rec_arg_noncanonical() -> bytes:
    return _dump_records([
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "u"}},
        {"in": 2, "str": {"pre": 0, "str": "Tree"}},
        {"in": 3, "str": {"pre": 2, "str": "node"}},
        {"in": 4, "str": {"pre": 0, "str": "sub"}},
        {"il": 1, "param": 1},
        {"il": 2, "succ": 1},
        {"il": 3, "imax": [0, 1]},
        {"ie": 0, "sort": 2},
        {"ie": 1, "const": {"name": 2, "us": [1]}},
        {"ie": 2, "const": {"name": 2, "us": [3]}},
        {"ie": 3, "forallE": {"name": 4, "type": 2, "body": 1, "binderInfo": "default"}},
        {"inductive": {
            "types": [_ind(2, 0, [3], lps=[1], is_rec=True)],
            "ctors": [_ctor(3, 3, 2, lps=[1], num_fields=1)],
            "recs": [],
        }},
    ])


def _v1_macro_scoped_bool_true() -> bytes:
    """Macro-scoped `Bool.true._@.Mod.1._hyg.0` shadow."""
    return _dump_records([
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "Bool"}},
        {"in": 2, "str": {"pre": 1, "str": "true"}},
        {"in": 3, "str": {"pre": 2, "str": "_@"}},
        {"in": 4, "str": {"pre": 3, "str": "Mod"}},
        {"in": 5, "num": {"pre": 4, "i": 1}},
        {"in": 6, "str": {"pre": 5, "str": "_hyg"}},
        {"in": 7, "num": {"pre": 6, "i": 0}},
        {"ie": 0, "sort": 0},
        {"axiom": {"name": 7, "levelParams": [], "type": 0, "isUnsafe": False}},
    ])


def _v1_private_inductive_bool() -> bytes:
    """`_private.Mod.0.Bool` shadowing the `Bool` inductive itself."""
    return _dump_records([
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "_private"}},
        {"in": 2, "str": {"pre": 1, "str": "Mod"}},
        {"in": 3, "num": {"pre": 2, "i": 0}},
        {"in": 4, "str": {"pre": 3, "str": "Bool"}},
        {"ie": 0, "sort": 0},
        {"inductive": {
            "types": [_ind(4, 0, [])], "ctors": [], "recs": [],
        }},
    ])


def _v1_nested_bool_false() -> bytes:
    return _dump_records([
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "Spoof"}},
        {"in": 2, "str": {"pre": 1, "str": "Bool"}},
        {"in": 3, "str": {"pre": 2, "str": "false"}},
        {"ie": 0, "sort": 0},
        {"axiom": {"name": 3, "levelParams": [], "type": 0, "isUnsafe": False}},
    ])


def _v2_outer_let_or_beta_proj(mode: str) -> bytes:
    """`Expr.proj BoxA 0 (bvar 0)` wrapped in an OUTER `let`, beta redex, or
    called through a helper `def` (none of which have the constructor inside
    the `proj` node's own `struct` subtree)."""
    records: list[dict[str, Any]] = [
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "Nat"}},
        {"in": 2, "str": {"pre": 0, "str": "BoxA"}},
        {"in": 3, "str": {"pre": 2, "str": "mk"}},
        {"in": 4, "str": {"pre": 0, "str": "BoxB"}},
        {"in": 5, "str": {"pre": 4, "str": "mk"}},
        {"in": 6, "str": {"pre": 0, "str": "bad"}},
        {"in": 7, "str": {"pre": 0, "str": "x"}},
        {"in": 8, "str": {"pre": 0, "str": "projHelper"}},
        {"il": 1, "succ": 0},
        {"ie": 1, "sort": 1},
        {"ie": 2, "const": {"name": 1, "us": []}},
        {"ie": 3, "const": {"name": 2, "us": []}},
        {"ie": 4, "const": {"name": 4, "us": []}},
        {"ie": 5, "forallE": {"name": 7, "type": 2, "body": 3, "binderInfo": "default"}},
        {"ie": 6, "forallE": {"name": 7, "type": 2, "body": 4, "binderInfo": "default"}},
        {"ie": 7, "natVal": "0"},
        {"ie": 8, "const": {"name": 5, "us": []}},
        {"ie": 9, "app": {"fn": 8, "arg": 7}},
        {"ie": 10, "bvar": 0},
        {"ie": 11, "proj": {"typeName": 2, "idx": 0, "struct": 10}},
    ]
    if mode == "outer_let":
        records.append({"ie": 12, "letE": {
            "name": 7, "type": 4, "value": 9, "body": 11, "nondep": False,
        }})
        val_eid = 12
    elif mode == "outer_beta":
        records.append({"ie": 12, "lam": {
            "name": 7, "type": 4, "body": 11, "binderInfo": "default",
        }})
        records.append({"ie": 13, "app": {"fn": 12, "arg": 9}})
        val_eid = 13
    elif mode == "helper_call":
        records.append({"ie": 12, "lam": {
            "name": 7, "type": 3, "body": 11, "binderInfo": "default",
        }})
        records.append({"ie": 13, "forallE": {
            "name": 7, "type": 3, "body": 2, "binderInfo": "default",
        }})
        records.append({"ie": 14, "const": {"name": 8, "us": []}})
        records.append({"ie": 15, "app": {"fn": 14, "arg": 9}})
        val_eid = 15
    else:
        raise ValueError(mode)
    records.append({"axiom": {"name": 1, "levelParams": [], "type": 1, "isUnsafe": False}})
    records += _group("bundled", [_ind(2, 1, [3])], [_ctor(3, 5, 2, num_fields=1)], [])
    records += _group("bundled", [_ind(4, 1, [5])], [_ctor(5, 6, 4, num_fields=1)], [])
    if mode == "helper_call":
        records.append(_def(8, 13, 12))
    records.append(_def(6, 2, val_eid))
    return _dump_records(records)


def _v2_iota_rec_proj() -> bytes:
    """Mismatched `Expr.proj BoxA 0 (Tag.rec ... (BoxB.mk 0) Tag.t)` hidden
    behind an iota-reducible recursor application."""
    records: list[dict[str, Any]] = [
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "Nat"}},
        {"in": 2, "str": {"pre": 0, "str": "BoxA"}},
        {"in": 3, "str": {"pre": 2, "str": "mk"}},
        {"in": 4, "str": {"pre": 0, "str": "BoxB"}},
        {"in": 5, "str": {"pre": 4, "str": "mk"}},
        {"in": 6, "str": {"pre": 0, "str": "Tag"}},
        {"in": 7, "str": {"pre": 6, "str": "t"}},
        {"in": 8, "str": {"pre": 6, "str": "rec"}},
        {"in": 9, "str": {"pre": 0, "str": "bad"}},
        {"in": 10, "str": {"pre": 0, "str": "x"}},
        {"il": 1, "succ": 0},
        {"ie": 1, "sort": 1},
        {"ie": 2, "const": {"name": 1, "us": []}},
        {"ie": 3, "const": {"name": 2, "us": []}},
        {"ie": 4, "const": {"name": 4, "us": []}},
        {"ie": 5, "const": {"name": 6, "us": []}},
        {"ie": 6, "forallE": {"name": 10, "type": 2, "body": 3, "binderInfo": "default"}},
        {"ie": 7, "forallE": {"name": 10, "type": 2, "body": 4, "binderInfo": "default"}},
        {"ie": 8, "natVal": "0"},
        {"ie": 9, "const": {"name": 5, "us": []}},
        {"ie": 10, "app": {"fn": 9, "arg": 8}},
        {"ie": 11, "const": {"name": 7, "us": []}},
        {"ie": 12, "const": {"name": 8, "us": []}},
        {"ie": 13, "bvar": 0},
        {"ie": 14, "lam": {"name": 10, "type": 1, "body": 13, "binderInfo": "default"}},
        {"ie": 15, "lam": {"name": 10, "type": 4, "body": 13, "binderInfo": "default"}},
        {"ie": 16, "app": {"fn": 12, "arg": 14}},
        {"ie": 17, "app": {"fn": 16, "arg": 10}},
        {"ie": 18, "app": {"fn": 17, "arg": 11}},
        {"ie": 19, "proj": {"typeName": 2, "idx": 0, "struct": 18}},
        {"axiom": {"name": 1, "levelParams": [], "type": 1, "isUnsafe": False}},
    ]
    records += _group("bundled", [_ind(2, 1, [3])], [_ctor(3, 6, 2, num_fields=1)], [])
    records += _group("bundled", [_ind(4, 1, [5])], [_ctor(5, 7, 4, num_fields=1)], [])
    records += _group(
        "bundled",
        [_ind(6, 1, [7])],
        [_ctor(7, 5, 6)],
        [_rec(8, 1, [6], [{"ctor": 7, "nfields": 0, "rhs": 15}], num_minors=1)],
    )
    records.append(_def(9, 2, 19))
    return _dump_records(records)


def _v2_impl_nested_via_alias() -> bytes:
    """`Evil._impl` nested container hidden behind `def Alias α := Evil._impl α`."""
    return _dump_records([
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "Evil"}},
        {"in": 2, "str": {"pre": 1, "str": "_impl"}},
        {"in": 3, "str": {"pre": 1, "str": "Mk"}},
        {"in": 4, "str": {"pre": 3, "str": "_impl"}},
        {"in": 5, "str": {"pre": 0, "str": "Alias"}},
        {"in": 6, "str": {"pre": 0, "str": "Shadow"}},
        {"in": 7, "str": {"pre": 6, "str": "step"}},
        {"in": 8, "str": {"pre": 0, "str": "α"}},
        {"il": 1, "succ": 0},
        {"ie": 0, "sort": 1},
        {"ie": 1, "bvar": 0},
        {"ie": 2, "const": {"name": 2, "us": []}},
        {"ie": 3, "app": {"fn": 2, "arg": 1}},
        {"ie": 4, "forallE": {"name": 8, "type": 0, "body": 0, "binderInfo": "default"}},
        {"ie": 5, "forallE": {"name": 8, "type": 0, "body": 3, "binderInfo": "default"}},
        {"ie": 6, "lam": {"name": 8, "type": 0, "body": 3, "binderInfo": "default"}},
        {"ie": 7, "const": {"name": 5, "us": []}},
        {"ie": 8, "const": {"name": 6, "us": []}},
        {"ie": 9, "app": {"fn": 7, "arg": 8}},
        {"ie": 10, "forallE": {"name": 8, "type": 9, "body": 8, "binderInfo": "default"}},
        {"inductive": {
            "types": [_ind(2, 4, [4], num_params=1)],
            "ctors": [_ctor(4, 5, 2, num_params=1)],
            "recs": [],
        }},
        _def(5, 4, 6),
        {"inductive": {
            "types": [_ind(6, 0, [7], is_rec=True, num_nested=1)],
            "ctors": [_ctor(7, 10, 6, num_fields=1)],
            "recs": [],
        }},
    ])


def _v2_impl_nested_empty_all() -> bytes:
    """`Shadow` sets `all: []` to try to evade both V2 nested container and V4
    mutual-block checks."""
    def fn(objs: list[dict[str, Any]]) -> None:
        objs[-1]["inductive"]["types"][0]["all"] = []
    return _mutate(_impl_nested_container(), fn)


def _v4_empty_all_rec_arg() -> bytes:
    def fn(objs: list[dict[str, Any]]) -> None:
        objs[-1]["inductive"]["types"][0]["all"] = []
    return _mutate(_rec_arg_noncanonical(), fn)


def _v4_imax_in_ctor_field() -> bytes:
    return _dump_records([
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "u"}},
        {"in": 2, "str": {"pre": 0, "str": "Bad"}},
        {"in": 3, "str": {"pre": 2, "str": "mk"}},
        {"in": 4, "str": {"pre": 0, "str": "x"}},
        {"il": 1, "param": 1},
        {"il": 2, "imax": [0, 1]},
        {"il": 3, "succ": 1},
        {"ie": 1, "sort": 3},
        {"ie": 2, "sort": 2},
        {"ie": 3, "const": {"name": 2, "us": [1]}},
        {"ie": 4, "forallE": {"name": 4, "type": 2, "body": 3, "binderInfo": "default"}},
        {"inductive": {
            "types": [_ind(2, 1, [3], lps=[1])],
            "ctors": [_ctor(3, 4, 2, lps=[1], num_fields=1)],
            "recs": [],
        }},
    ])


def _v4_imax_in_induct_param() -> bytes:
    return _dump_records([
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "u"}},
        {"in": 2, "str": {"pre": 0, "str": "Bad"}},
        {"in": 3, "str": {"pre": 2, "str": "mk"}},
        {"in": 4, "str": {"pre": 0, "str": "x"}},
        {"il": 1, "param": 1},
        {"il": 2, "imax": [0, 1]},
        {"il": 3, "succ": 1},
        {"ie": 1, "sort": 3},
        {"ie": 2, "sort": 2},
        {"ie": 3, "forallE": {"name": 4, "type": 2, "body": 1, "binderInfo": "default"}},
        {"ie": 4, "const": {"name": 2, "us": [1]}},
        {"ie": 5, "bvar": 0},
        {"ie": 6, "app": {"fn": 4, "arg": 5}},
        {"ie": 7, "forallE": {"name": 4, "type": 2, "body": 6, "binderInfo": "default"}},
        {"inductive": {
            "types": [_ind(2, 3, [3], lps=[1], num_params=1)],
            "ctors": [_ctor(3, 7, 2, lps=[1], num_params=1)],
            "recs": [],
        }},
    ])


def _v4_dag_shared_zero_imax() -> bytes:
    """DAG-shared `max(0, 0)^13` inside `imax _ u` (used to exhaust unmemoized
    `level_is_definitely_zero` fuel and fail open)."""
    records: list[dict[str, Any]] = [
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "u"}},
        {"in": 2, "str": {"pre": 0, "str": "Bad"}},
        {"in": 3, "str": {"pre": 2, "str": "mk"}},
        {"il": 1, "param": 1},
    ]
    prev = 0
    lid = 2
    for _ in range(13):
        records.append({"il": lid, "max": [prev, prev]})
        prev = lid
        lid += 1
    records.append({"il": lid, "imax": [prev, 1]})
    records.extend([
        {"ie": 1, "sort": lid},
        {"ie": 2, "const": {"name": 2, "us": [1]}},
        {"inductive": {
            "types": [_ind(2, 1, [3], lps=[1])],
            "ctors": [_ctor(3, 2, 2, lps=[1])],
            "recs": [],
        }},
    ])
    return _dump_records(records)


def _v4_sort_imax_second_zero() -> bytes:
    return _dump_records([
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "u"}},
        {"in": 2, "str": {"pre": 0, "str": "Bad"}},
        {"in": 3, "str": {"pre": 2, "str": "mk"}},
        {"il": 1, "param": 1},
        {"il": 2, "imax": [1, 0]},
        {"ie": 1, "sort": 2},
        {"ie": 2, "const": {"name": 2, "us": [1]}},
        {"inductive": {
            "types": [_ind(2, 1, [3], lps=[1])],
            "ctors": [_ctor(3, 2, 2, lps=[1])],
            "recs": [],
        }},
    ])


def _v3_dup_rec_rule() -> bytes:
    def fn(objs: list[dict[str, Any]]) -> None:
        objs.insert(-1, {"in": 7, "str": {"pre": 2, "str": "rec"}})
        rule = {"ctor": 3, "nfields": 1, "rhs": 2}
        objs[-1]["inductive"]["recs"].append(
            _rec(7, 4, [2], [rule, dict(rule)], lps=[1], num_params=1, num_minors=1)
        )
    return _mutate(build_v4_foo_ndjson("canonical"), fn)


# --- Round A2 NDJSON evasion builders ---


def _v1_escaped_macro_scoped_bool_true() -> bytes:
    """Single escaped component `«Bool.true._@.Mod.1»`."""
    return _dump_records([
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "Bool.true._@.Mod.1"}},
        {"ie": 0, "sort": 0},
        {"axiom": {"name": 1, "levelParams": [], "type": 0, "isUnsafe": False}},
    ])


def _v1_escaped_private_bool() -> bytes:
    """Single escaped component `«_private.Mod.0.Bool»`."""
    return _dump_records([
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "_private.Mod.0.Bool"}},
        {"ie": 0, "sort": 0},
        {"axiom": {"name": 1, "levelParams": [], "type": 0, "isUnsafe": False}},
    ])


def _v2_lam_helper_evasion(mode: str) -> bytes:
    """Mismatched `Expr.proj` inside a lambda via over-applied beta
    `((fun f => f) projHelper) (BoxB.mk n)` or `let y := BoxB.mk n; projHelper y`."""
    records: list[dict[str, Any]] = [
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "Nat"}},
        {"in": 2, "str": {"pre": 0, "str": "BoxA"}},
        {"in": 3, "str": {"pre": 2, "str": "mk"}},
        {"in": 4, "str": {"pre": 0, "str": "BoxB"}},
        {"in": 5, "str": {"pre": 4, "str": "mk"}},
        {"in": 6, "str": {"pre": 0, "str": "bad"}},
        {"in": 7, "str": {"pre": 0, "str": "x"}},
        {"in": 8, "str": {"pre": 0, "str": "projHelper"}},
        {"il": 1, "succ": 0},
        {"ie": 1, "sort": 1},
        {"ie": 2, "const": {"name": 1, "us": []}},
        {"ie": 3, "const": {"name": 2, "us": []}},
        {"ie": 4, "const": {"name": 4, "us": []}},
        {"ie": 5, "forallE": {"name": 7, "type": 2, "body": 3, "binderInfo": "default"}},
        {"ie": 6, "forallE": {"name": 7, "type": 2, "body": 4, "binderInfo": "default"}},
        {"ie": 7, "bvar": 0},
        {"ie": 8, "proj": {"typeName": 2, "idx": 0, "struct": 7}},
        {"ie": 9, "lam": {"name": 7, "type": 3, "body": 8, "binderInfo": "default"}},
        {"ie": 10, "forallE": {"name": 7, "type": 3, "body": 2, "binderInfo": "default"}},
        {"ie": 11, "const": {"name": 8, "us": []}},
        {"ie": 12, "const": {"name": 5, "us": []}},
        {"ie": 13, "app": {"fn": 12, "arg": 7}},
        {"ie": 14, "forallE": {"name": 7, "type": 2, "body": 2, "binderInfo": "default"}},
    ]
    if mode == "overapp_beta":
        records.extend([
            {"ie": 15, "lam": {"name": 7, "type": 10, "body": 7, "binderInfo": "default"}},
            {"ie": 16, "app": {"fn": 15, "arg": 11}},
            {"ie": 17, "app": {"fn": 16, "arg": 13}},
            {"ie": 18, "lam": {"name": 7, "type": 2, "body": 17, "binderInfo": "default"}},
        ])
        val_eid = 18
    elif mode == "lam_let":
        records.extend([
            {"ie": 15, "app": {"fn": 11, "arg": 7}},
            {"ie": 16, "letE": {
                "name": 7, "type": 4, "value": 13, "body": 15, "nondep": False,
            }},
            {"ie": 17, "lam": {"name": 7, "type": 2, "body": 16, "binderInfo": "default"}},
        ])
        val_eid = 17
    else:
        raise ValueError(mode)
    records.append({"axiom": {"name": 1, "levelParams": [], "type": 1, "isUnsafe": False}})
    records += _group("bundled", [_ind(2, 1, [3])], [_ctor(3, 5, 2, num_fields=1)], [])
    records += _group("bundled", [_ind(4, 1, [5])], [_ctor(5, 6, 4, num_fields=1)], [])
    records.append(_def(8, 10, 9))
    records.append(_def(6, 14, val_eid))
    return _dump_records(records)


def _v2_reversed_wrapper_chain(hops: int = 8, *, benign: bool = False) -> bytes:
    """A mismatched `Expr.proj` reached inside a lambda through a chain of
    `hops` wrapper definitions `w_k := fun x => w_(k-1) x` (with
    `w_0 := fun x => projHelper x`), declared in reverse dependency order,
    with the call in an argument position (`opaqueSucc (w_k (BoxB.mk n))`).
    `benign=True` passes `BoxA.mk n` instead (a well-formed projection).
    The reference reader accepts any declaration order, so a closure over
    the call graph must not depend on it."""
    records: list[dict[str, Any]] = [
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "Nat"}},
        {"in": 2, "str": {"pre": 0, "str": "BoxA"}},
        {"in": 3, "str": {"pre": 2, "str": "mk"}},
        {"in": 4, "str": {"pre": 0, "str": "BoxB"}},
        {"in": 5, "str": {"pre": 4, "str": "mk"}},
        {"in": 6, "str": {"pre": 0, "str": "bad"}},
        {"in": 7, "str": {"pre": 0, "str": "x"}},
        {"in": 8, "str": {"pre": 0, "str": "projHelper"}},
        {"in": 9, "str": {"pre": 0, "str": "opaqueSucc"}},
    ]
    wrapper_names = [100 + k for k in range(hops)]
    for k, nid in enumerate(wrapper_names):
        records.append({"in": nid, "str": {"pre": 0, "str": f"wrap{k}"}})
    records += [
        {"il": 1, "succ": 0},
        {"ie": 1, "sort": 1},
        {"ie": 2, "const": {"name": 1, "us": []}},
        {"ie": 3, "const": {"name": 2, "us": []}},
        {"ie": 4, "const": {"name": 4, "us": []}},
        {"ie": 5, "forallE": {"name": 7, "type": 2, "body": 3, "binderInfo": "default"}},
        {"ie": 6, "forallE": {"name": 7, "type": 2, "body": 4, "binderInfo": "default"}},
        {"ie": 7, "bvar": 0},
        {"ie": 8, "proj": {"typeName": 2, "idx": 0, "struct": 7}},
        {"ie": 9, "lam": {"name": 7, "type": 3, "body": 8, "binderInfo": "default"}},
        {"ie": 10, "forallE": {"name": 7, "type": 3, "body": 2, "binderInfo": "default"}},
        {"ie": 11, "const": {"name": 8, "us": []}},
        {"ie": 12, "const": {"name": 5, "us": []}},
        {"ie": 13, "app": {"fn": 12, "arg": 7}},
        {"ie": 14, "forallE": {"name": 7, "type": 2, "body": 2, "binderInfo": "default"}},
        {"ie": 15, "const": {"name": 3, "us": []}},
        {"ie": 16, "app": {"fn": 15, "arg": 7}},
    ]
    scrutinee = 16 if benign else 13
    # Wrapper k: fun x => (w_(k-1) or projHelper) x
    wrapper_vals: list[int] = []
    eid = 20
    callee = 11
    for nid in wrapper_names:
        records.append({"ie": eid, "app": {"fn": callee, "arg": 7}})
        records.append({"ie": eid + 1, "lam": {"name": 7, "type": 3, "body": eid, "binderInfo": "default"}})
        records.append({"ie": eid + 2, "const": {"name": nid, "us": []}})
        wrapper_vals.append(eid + 1)
        callee = eid + 2
        eid += 3
    # bad := fun n => opaqueSucc (w_last (BoxB.mk n)): the helper call sits
    # in an argument position, so only the helper closure exposes it.
    records.append({"ie": eid, "app": {"fn": callee, "arg": scrutinee}})
    records.append({"ie": eid + 1, "const": {"name": 9, "us": []}})
    records.append({"ie": eid + 2, "app": {"fn": eid + 1, "arg": eid}})
    records.append({"ie": eid + 3, "lam": {"name": 7, "type": 2, "body": eid + 2, "binderInfo": "default"}})
    bad_val = eid + 3
    records.append({"axiom": {"name": 1, "levelParams": [], "type": 1, "isUnsafe": False}})
    records.append({"axiom": {"name": 9, "levelParams": [], "type": 14, "isUnsafe": False}})
    records += _group("bundled", [_ind(2, 1, [3])], [_ctor(3, 5, 2, num_fields=1)], [])
    records += _group("bundled", [_ind(4, 1, [5])], [_ctor(5, 6, 4, num_fields=1)], [])
    records.append(_def(6, 14, bad_val))
    for nid, val in reversed(list(zip(wrapper_names, wrapper_vals))):
        records.append(_def(nid, 10, val))
    records.append(_def(8, 10, 9))
    return _dump_records(records)


def _v2_impl_nested_via_let() -> bytes:
    """`Evil._impl` nested container bound via `let C := Evil._impl; C Shadow`."""
    return _dump_records([
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "Evil"}},
        {"in": 2, "str": {"pre": 1, "str": "_impl"}},
        {"in": 3, "str": {"pre": 1, "str": "Mk"}},
        {"in": 4, "str": {"pre": 3, "str": "_impl"}},
        {"in": 5, "str": {"pre": 0, "str": "Shadow"}},
        {"in": 6, "str": {"pre": 5, "str": "step"}},
        {"in": 7, "str": {"pre": 0, "str": "α"}},
        {"il": 1, "succ": 0},
        {"ie": 0, "sort": 1},
        {"ie": 1, "bvar": 0},
        {"ie": 2, "const": {"name": 2, "us": []}},
        {"ie": 3, "app": {"fn": 2, "arg": 1}},
        {"ie": 4, "forallE": {"name": 7, "type": 0, "body": 0, "binderInfo": "default"}},
        {"ie": 5, "forallE": {"name": 7, "type": 0, "body": 3, "binderInfo": "default"}},
        {"ie": 6, "const": {"name": 5, "us": []}},
        {"ie": 7, "app": {"fn": 1, "arg": 6}},
        {"ie": 8, "letE": {
            "name": 7, "type": 4, "value": 2, "body": 7, "nondep": False,
        }},
        {"ie": 9, "forallE": {"name": 7, "type": 8, "body": 6, "binderInfo": "default"}},
        {"inductive": {
            "types": [_ind(2, 4, [4], num_params=1)],
            "ctors": [_ctor(4, 5, 2, num_params=1)],
            "recs": [],
        }},
        {"inductive": {
            "types": [_ind(5, 0, [6], is_rec=True, num_nested=1)],
            "ctors": [_ctor(6, 9, 5, num_fields=1)],
            "recs": [],
        }},
    ])


def _v4_rec_arg_behind_type_alias() -> bytes:
    """`def V4BadAlias.{u} := V4AliasInd.{imax 0 u}` hides a non-canonical
    recursive argument occurrence behind a type alias."""
    return _dump_records([
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "u"}},
        {"in": 2, "str": {"pre": 0, "str": "V4AliasInd"}},
        {"in": 3, "str": {"pre": 2, "str": "mk"}},
        {"in": 4, "str": {"pre": 0, "str": "V4BadAlias"}},
        {"in": 5, "str": {"pre": 0, "str": "x"}},
        {"il": 1, "param": 1},
        {"il": 2, "succ": 1},
        {"il": 3, "imax": [0, 1]},
        {"ie": 0, "sort": 2},
        {"ie": 1, "const": {"name": 2, "us": [3]}},
        {"ie": 2, "const": {"name": 4, "us": [1]}},
        {"ie": 3, "const": {"name": 2, "us": [1]}},
        {"ie": 4, "forallE": {"name": 5, "type": 2, "body": 3, "binderInfo": "default"}},
        _def(4, 0, 1, lps=[1]),
        {"inductive": {
            "types": [_ind(2, 0, [3], lps=[1], is_rec=True)],
            "ctors": [_ctor(3, 4, 2, lps=[1], num_fields=1)],
            "recs": [],
        }},
    ])


def _v4_imax_zero_behind_poly_alias() -> bytes:
    """`def V4HiddenSort.{a, b} := Sort (imax a b)` instantiated at `[0, u]`
    produces an unnormalized `imax 0 u` only after alias level substitution."""
    return _dump_records([
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "a"}},
        {"in": 2, "str": {"pre": 0, "str": "b"}},
        {"in": 3, "str": {"pre": 0, "str": "u"}},
        {"in": 4, "str": {"pre": 0, "str": "V4HiddenSort"}},
        {"in": 5, "str": {"pre": 0, "str": "V4HiddenInd"}},
        {"in": 6, "str": {"pre": 5, "str": "mk"}},
        {"in": 7, "str": {"pre": 0, "str": "x"}},
        {"il": 1, "param": 1},
        {"il": 2, "param": 2},
        {"il": 3, "imax": [1, 2]},
        {"il": 4, "succ": 3},
        {"il": 5, "param": 3},
        {"il": 6, "succ": 5},
        {"ie": 0, "sort": 4},
        {"ie": 1, "sort": 3},
        {"ie": 2, "sort": 6},
        {"ie": 3, "const": {"name": 4, "us": [0, 5]}},
        {"ie": 4, "const": {"name": 5, "us": [5]}},
        {"ie": 5, "forallE": {"name": 7, "type": 3, "body": 4, "binderInfo": "default"}},
        _def(4, 0, 1, lps=[1, 2]),
        {"inductive": {
            "types": [_ind(5, 2, [6], lps=[3])],
            "ctors": [_ctor(6, 5, 5, lps=[3], num_fields=1)],
            "recs": [],
        }},
    ])


def _v4_undeclared_level_param() -> bytes:
    """`V4FreeU.mk : Sort v → V4FreeU.{u}` references undeclared `v ∉ [u]`."""
    return _dump_records([
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "u"}},
        {"in": 2, "str": {"pre": 0, "str": "v"}},
        {"in": 3, "str": {"pre": 0, "str": "V4FreeU"}},
        {"in": 4, "str": {"pre": 3, "str": "mk"}},
        {"in": 5, "str": {"pre": 0, "str": "x"}},
        {"il": 1, "param": 1},
        {"il": 2, "param": 2},
        {"il": 3, "succ": 1},
        {"ie": 0, "sort": 3},
        {"ie": 1, "sort": 2},
        {"ie": 2, "const": {"name": 3, "us": [1]}},
        {"ie": 3, "forallE": {"name": 5, "type": 1, "body": 2, "binderInfo": "default"}},
        {"inductive": {
            "types": [_ind(3, 0, [4], lps=[1])],
            "ctors": [_ctor(4, 3, 3, lps=[1], num_fields=1)],
            "recs": [],
        }},
    ])


# --- Round A3 NDJSON evasion builders ---


def _v1_escaped_private_numeric_mod_bool() -> bytes:
    """Escaped private name with numeric module components
    `«_private.M.2026.A.0.Bool»`."""
    return _dump_records([
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "_private.M.2026.A.0.Bool"}},
        {"ie": 0, "sort": 0},
        {"axiom": {"name": 1, "levelParams": [], "type": 0, "isUnsafe": False}},
    ])


def _v1_empty_dot_segment_bool(raw_name: str) -> bytes:
    """Escaped name with consecutive or leading dots (`«Bool..true»`,
    `«.Bool»`) that flattens onto core `Bool` / `Bool.true`."""
    return _dump_records([
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": raw_name}},
        {"ie": 0, "sort": 0},
        {"axiom": {"name": 1, "levelParams": [], "type": 0, "isUnsafe": False}},
    ])


def _v2_arg_reducible_head_proj(mode: str) -> bytes:
    """Mismatched `Expr.proj` invoked via a `letE`- or `proj`-headed
    application in argument position:
    `opaqueSucc ((let f := projHelper; f) (BoxB.mk n))` or
    `opaqueSucc (((FnWrap.mk projHelper).0) (BoxB.mk n))`."""
    records: list[dict[str, Any]] = [
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "Nat"}},
        {"in": 2, "str": {"pre": 0, "str": "BoxA"}},
        {"in": 3, "str": {"pre": 2, "str": "mk"}},
        {"in": 4, "str": {"pre": 0, "str": "BoxB"}},
        {"in": 5, "str": {"pre": 4, "str": "mk"}},
        {"in": 6, "str": {"pre": 0, "str": "FnWrap"}},
        {"in": 7, "str": {"pre": 6, "str": "mk"}},
        {"in": 8, "str": {"pre": 0, "str": "opaqueSucc"}},
        {"in": 9, "str": {"pre": 0, "str": "projHelper"}},
        {"in": 10, "str": {"pre": 0, "str": "bad"}},
        {"in": 11, "str": {"pre": 0, "str": "x"}},
        {"in": 12, "str": {"pre": 0, "str": "f"}},
        {"il": 1, "succ": 0},
        {"ie": 1, "sort": 1},
        {"ie": 2, "const": {"name": 1, "us": []}},
        {"ie": 3, "const": {"name": 2, "us": []}},
        {"ie": 4, "const": {"name": 4, "us": []}},
        {"ie": 5, "const": {"name": 6, "us": []}},
        {"ie": 6, "forallE": {"name": 11, "type": 2, "body": 3, "binderInfo": "default"}},
        {"ie": 7, "forallE": {"name": 11, "type": 2, "body": 4, "binderInfo": "default"}},
        {"ie": 8, "forallE": {"name": 11, "type": 3, "body": 2, "binderInfo": "default"}},
        {"ie": 9, "forallE": {"name": 12, "type": 8, "body": 5, "binderInfo": "default"}},
        {"ie": 10, "forallE": {"name": 11, "type": 2, "body": 2, "binderInfo": "default"}},
        {"ie": 11, "bvar": 0},
        {"ie": 12, "proj": {"typeName": 2, "idx": 0, "struct": 11}},
        {"ie": 13, "lam": {"name": 11, "type": 3, "body": 12, "binderInfo": "default"}},
        {"ie": 14, "const": {"name": 5, "us": []}},
        {"ie": 15, "app": {"fn": 14, "arg": 11}},
        {"ie": 16, "const": {"name": 8, "us": []}},
        {"ie": 17, "const": {"name": 9, "us": []}},
        {"ie": 18, "const": {"name": 7, "us": []}},
        {"ie": 19, "app": {"fn": 18, "arg": 17}},
        {"ie": 20, "proj": {"typeName": 6, "idx": 0, "struct": 19}},
    ]
    if mode == "let_head":
        records.append({"ie": 21, "letE": {
            "name": 12, "type": 8, "value": 17, "body": 11, "nondep": False,
        }})
        head_eid = 21
    elif mode == "proj_head":
        head_eid = 20
    else:
        raise ValueError(mode)
    records.extend([
        {"ie": 22, "app": {"fn": head_eid, "arg": 15}},
        {"ie": 23, "app": {"fn": 16, "arg": 22}},
        {"ie": 24, "lam": {"name": 11, "type": 2, "body": 23, "binderInfo": "default"}},
        {"axiom": {"name": 1, "levelParams": [], "type": 1, "isUnsafe": False}},
        {"axiom": {"name": 8, "levelParams": [], "type": 10, "isUnsafe": False}},
    ])
    records += _group("bundled", [_ind(2, 1, [3])], [_ctor(3, 6, 2, num_fields=1)], [])
    records += _group("bundled", [_ind(4, 1, [5])], [_ctor(5, 7, 4, num_fields=1)], [])
    records += _group("bundled", [_ind(6, 1, [7])], [_ctor(7, 9, 6, num_fields=1)], [])
    records.append(_def(9, 8, 13))
    records.append(_def(10, 10, 24))
    return _dump_records(records)


def _v2_arg_bvar_head_proj(mode: str) -> bytes:
    """Mismatched `Expr.proj` called via a `bvar` head in argument position:
    `opaqueSucc (let f := projHelper; f (BoxB.mk n))` or
    `opaqueSucc ((fun f => f (BoxB.mk n)) projHelper)`."""
    records: list[dict[str, Any]] = [
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "Nat"}},
        {"in": 2, "str": {"pre": 0, "str": "BoxA"}},
        {"in": 3, "str": {"pre": 2, "str": "mk"}},
        {"in": 4, "str": {"pre": 0, "str": "BoxB"}},
        {"in": 5, "str": {"pre": 4, "str": "mk"}},
        {"in": 6, "str": {"pre": 0, "str": "bad"}},
        {"in": 7, "str": {"pre": 0, "str": "x"}},
        {"in": 8, "str": {"pre": 0, "str": "projHelper"}},
        {"in": 9, "str": {"pre": 0, "str": "opaqueSucc"}},
        {"il": 1, "succ": 0},
        {"ie": 1, "sort": 1},
        {"ie": 2, "const": {"name": 1, "us": []}},
        {"ie": 3, "const": {"name": 2, "us": []}},
        {"ie": 4, "const": {"name": 4, "us": []}},
        {"ie": 5, "forallE": {"name": 7, "type": 2, "body": 3, "binderInfo": "default"}},
        {"ie": 6, "forallE": {"name": 7, "type": 2, "body": 4, "binderInfo": "default"}},
        {"ie": 7, "bvar": 0},
        {"ie": 8, "proj": {"typeName": 2, "idx": 0, "struct": 7}},
        {"ie": 9, "lam": {"name": 7, "type": 3, "body": 8, "binderInfo": "default"}},
        {"ie": 10, "forallE": {"name": 7, "type": 3, "body": 2, "binderInfo": "default"}},
        {"ie": 11, "const": {"name": 8, "us": []}},
        {"ie": 12, "const": {"name": 5, "us": []}},
        {"ie": 13, "bvar": 1},
        {"ie": 14, "app": {"fn": 12, "arg": 13}},
        {"ie": 15, "app": {"fn": 7, "arg": 14}},
        {"ie": 20, "forallE": {"name": 7, "type": 2, "body": 2, "binderInfo": "default"}},
    ]
    if mode == "let_bvar":
        records.extend([
            {"ie": 16, "letE": {
                "name": 7, "type": 10, "value": 11, "body": 15, "nondep": False,
            }},
            {"ie": 17, "const": {"name": 9, "us": []}},
            {"ie": 18, "app": {"fn": 17, "arg": 16}},
            {"ie": 19, "lam": {"name": 7, "type": 2, "body": 18, "binderInfo": "default"}},
        ])
        val_eid = 19
    elif mode == "ho_beta":
        records.extend([
            {"ie": 16, "lam": {"name": 7, "type": 10, "body": 15, "binderInfo": "default"}},
            {"ie": 17, "app": {"fn": 16, "arg": 11}},
            {"ie": 18, "const": {"name": 9, "us": []}},
            {"ie": 19, "app": {"fn": 18, "arg": 17}},
            {"ie": 21, "lam": {"name": 7, "type": 2, "body": 19, "binderInfo": "default"}},
        ])
        val_eid = 21
    else:
        raise ValueError(mode)
    records.append({"axiom": {"name": 1, "levelParams": [], "type": 1, "isUnsafe": False}})
    records.append({"axiom": {"name": 9, "levelParams": [], "type": 20, "isUnsafe": False}})
    records += _group("bundled", [_ind(2, 1, [3])], [_ctor(3, 5, 2, num_fields=1)], [])
    records += _group("bundled", [_ind(4, 1, [5])], [_ctor(5, 6, 4, num_fields=1)], [])
    records.append(_def(8, 10, 9))
    records.append(_def(6, 20, val_eid))
    return _dump_records(records)


def _v2_rec_rhs_proj_in_arg_pos() -> bytes:
    """`Tag.rec` rule RHS contains `Expr.proj BoxA 0`, called in argument
    position `opaqueSucc (Tag.rec Type Type Tag.t (BoxB.mk n))`."""
    records: list[dict[str, Any]] = [
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "Nat"}},
        {"in": 2, "str": {"pre": 0, "str": "BoxA"}},
        {"in": 3, "str": {"pre": 2, "str": "mk"}},
        {"in": 4, "str": {"pre": 0, "str": "BoxB"}},
        {"in": 5, "str": {"pre": 4, "str": "mk"}},
        {"in": 6, "str": {"pre": 0, "str": "Tag"}},
        {"in": 7, "str": {"pre": 6, "str": "t"}},
        {"in": 8, "str": {"pre": 6, "str": "rec"}},
        {"in": 9, "str": {"pre": 0, "str": "bad"}},
        {"in": 10, "str": {"pre": 0, "str": "x"}},
        {"in": 11, "str": {"pre": 0, "str": "opaqueSucc"}},
        {"il": 1, "succ": 0},
        {"ie": 1, "sort": 1},
        {"ie": 2, "const": {"name": 1, "us": []}},
        {"ie": 3, "const": {"name": 2, "us": []}},
        {"ie": 4, "const": {"name": 4, "us": []}},
        {"ie": 5, "const": {"name": 6, "us": []}},
        {"ie": 6, "forallE": {"name": 10, "type": 2, "body": 3, "binderInfo": "default"}},
        {"ie": 7, "forallE": {"name": 10, "type": 2, "body": 4, "binderInfo": "default"}},
        {"ie": 8, "bvar": 0},
        {"ie": 9, "proj": {"typeName": 2, "idx": 0, "struct": 8}},
        {"ie": 10, "lam": {"name": 10, "type": 3, "body": 9, "binderInfo": "default"}},
        {"ie": 11, "lam": {"name": 10, "type": 1, "body": 10, "binderInfo": "default"}},
        {"ie": 12, "lam": {"name": 10, "type": 1, "body": 11, "binderInfo": "default"}},
        {"ie": 13, "const": {"name": 8, "us": []}},
        {"ie": 14, "const": {"name": 7, "us": []}},
        {"ie": 15, "const": {"name": 5, "us": []}},
        {"ie": 16, "app": {"fn": 15, "arg": 8}},
        {"ie": 17, "app": {"fn": 13, "arg": 1}},
        {"ie": 18, "app": {"fn": 17, "arg": 1}},
        {"ie": 19, "app": {"fn": 18, "arg": 14}},
        {"ie": 20, "app": {"fn": 19, "arg": 16}},
        {"ie": 21, "const": {"name": 11, "us": []}},
        {"ie": 22, "app": {"fn": 21, "arg": 20}},
        {"ie": 23, "lam": {"name": 10, "type": 2, "body": 22, "binderInfo": "default"}},
        {"ie": 24, "forallE": {"name": 10, "type": 2, "body": 2, "binderInfo": "default"}},
        {"axiom": {"name": 1, "levelParams": [], "type": 1, "isUnsafe": False}},
        {"axiom": {"name": 11, "levelParams": [], "type": 24, "isUnsafe": False}},
    ]
    records += _group("bundled", [_ind(2, 1, [3])], [_ctor(3, 6, 2, num_fields=1)], [])
    records += _group("bundled", [_ind(4, 1, [5])], [_ctor(5, 7, 4, num_fields=1)], [])
    records += _group(
        "bundled", [_ind(6, 1, [7])], [_ctor(7, 5, 6)],
        [_rec(8, 1, [6], [{"ctor": 7, "nfields": 0, "rhs": 12}], num_minors=1)],
    )
    records.append(_def(9, 24, 23))
    return _dump_records(records)


def _v2_impl_nested_let_under_forall() -> bytes:
    """`let T := Evil._impl; (Nat → T Shadow)` hides a nested container under
    an inner `forallE` where `T` is a bound variable."""
    return _dump_records([
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "Evil"}},
        {"in": 2, "str": {"pre": 1, "str": "_impl"}},
        {"in": 3, "str": {"pre": 1, "str": "Mk"}},
        {"in": 4, "str": {"pre": 3, "str": "_impl"}},
        {"in": 5, "str": {"pre": 0, "str": "Shadow"}},
        {"in": 6, "str": {"pre": 5, "str": "step"}},
        {"in": 7, "str": {"pre": 0, "str": "α"}},
        {"il": 1, "succ": 0},
        {"ie": 0, "sort": 1},
        {"ie": 1, "bvar": 0},
        {"ie": 2, "const": {"name": 2, "us": []}},
        {"ie": 3, "app": {"fn": 2, "arg": 1}},
        {"ie": 4, "forallE": {"name": 7, "type": 0, "body": 0, "binderInfo": "default"}},
        {"ie": 5, "forallE": {"name": 7, "type": 0, "body": 3, "binderInfo": "default"}},
        {"ie": 6, "const": {"name": 5, "us": []}},
        {"ie": 7, "bvar": 1},
        {"ie": 8, "app": {"fn": 7, "arg": 6}},
        {"ie": 9, "forallE": {"name": 7, "type": 0, "body": 8, "binderInfo": "default"}},
        {"ie": 10, "letE": {
            "name": 7, "type": 4, "value": 2, "body": 9, "nondep": False,
        }},
        {"ie": 11, "forallE": {"name": 7, "type": 10, "body": 6, "binderInfo": "default"}},
        {"inductive": {
            "types": [_ind(2, 4, [4], num_params=1)],
            "ctors": [_ctor(4, 5, 2, num_params=1)],
            "recs": [],
        }},
        {"inductive": {
            "types": [_ind(5, 0, [6], is_rec=True, num_nested=1)],
            "ctors": [_ctor(6, 11, 5, num_fields=1)],
            "recs": [],
        }},
    ])


def _v2_rec_rule_foreign_induct_ctor() -> bytes:
    """`BoxA.rec` carries a rule targeting `BoxB.mk` (foreign inductive)."""
    records: list[dict[str, Any]] = [
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "Nat"}},
        {"in": 2, "str": {"pre": 0, "str": "BoxA"}},
        {"in": 3, "str": {"pre": 2, "str": "mk"}},
        {"in": 4, "str": {"pre": 0, "str": "BoxB"}},
        {"in": 5, "str": {"pre": 4, "str": "mk"}},
        {"in": 6, "str": {"pre": 2, "str": "rec"}},
        {"in": 7, "str": {"pre": 0, "str": "x"}},
        {"il": 1, "succ": 0},
        {"ie": 1, "sort": 1},
        {"ie": 2, "const": {"name": 1, "us": []}},
        {"ie": 3, "const": {"name": 2, "us": []}},
        {"ie": 4, "const": {"name": 4, "us": []}},
        {"ie": 5, "forallE": {"name": 7, "type": 2, "body": 3, "binderInfo": "default"}},
        {"ie": 6, "forallE": {"name": 7, "type": 2, "body": 4, "binderInfo": "default"}},
        {"axiom": {"name": 1, "levelParams": [], "type": 1, "isUnsafe": False}},
    ]
    records += _group("bundled", [_ind(4, 1, [5])], [_ctor(5, 6, 4, num_fields=1)], [])
    records += _group(
        "bundled", [_ind(2, 1, [3])], [_ctor(3, 5, 2, num_fields=1)],
        [_rec(6, 1, [2], [{"ctor": 5, "nfields": 1, "rhs": 2}], num_minors=1)],
    )
    return _dump_records(records)


def _v3_inductive_both_nested_keys() -> bytes:
    """Inductive carrying contradictory `isNested` + `numNested` keys."""
    def fn(objs: list[dict[str, Any]]) -> None:
        objs[-1]["inductive"]["types"][0]["isNested"] = False
    return _mutate(build_v4_foo_ndjson("canonical"), fn)


def _v4_def_unnormalized_imax_zero() -> bytes:
    """Non-inductive `def BadDef.{u} := Sort (imax 0 u)`."""
    return _dump_records([
        META_RECORD,
        {"in": 1, "str": {"pre": 0, "str": "u"}},
        {"in": 2, "str": {"pre": 0, "str": "BadDef"}},
        {"il": 1, "param": 1},
        {"il": 2, "imax": [0, 1]},
        {"il": 3, "succ": 1},
        {"ie": 0, "sort": 3},
        {"ie": 1, "sort": 2},
        _def(2, 0, 1, lps=[1]),
    ])


_DEF1 = b'{"name":1,"levelParams":[],"type":0,"value":0,"hints":"abbrev","safety":"safe","all":[1]}'
_THM1 = b'{"name":1,"levelParams":[],"type":0,"value":0,"all":[1]}'
_THM2 = b'{"name":2,"levelParams":[],"type":0,"value":0,"all":[2]}'
_N1 = b'{"in":1,"str":{"pre":0,"str":"a"}}'
_N2 = b'{"in":2,"str":{"pre":0,"str":"b"}}'
_E0 = b'{"ie":0,"sort":0}'


def _strval(body: bytes) -> Callable[[], bytes]:
    return lambda: _lines(b'{"ie":0,"strVal":"' + body + b'"}')


def _natval(body: bytes) -> Callable[[], bytes]:
    return lambda: _lines(b'{"ie":0,"natVal":' + body + b'}')


def _raw(*lines: bytes) -> Callable[[], bytes]:
    return lambda: _lines(*lines)


# Every pinned NDJSON evasion payload and benign control, by vector and by
# the adversarial round that introduced it. The unittest suite and the
# `--report-json` evasion catalog both iterate this single table.
EVASION_CASES: tuple[EvasionCase, ...] = (
    # ---- V1 ----
    EvasionCase("V1", "A0", "bool_canonical_accepted",
                lambda: build_v1_bool_ndjson("canonical"), ""),
    EvasionCase("V1", "A0", "bool_true_universe_polymorphic_def",
                lambda: build_v1_bool_ndjson("poly_def"),
                "v1_export_bool_true_invariant"),
    EvasionCase("V1", "A0", "bool_universe_polymorphic_inductive",
                lambda: build_v1_bool_ndjson("poly_inductive"),
                "v1_export_bool_true_invariant"),
    EvasionCase("V1", "B1", "bool_single_ctor_inductive",
                lambda: build_v1_bool_ndjson("single_ctor"),
                "v1_export_bool_true_invariant"),
    EvasionCase("V1", "B1", "bool_swapped_ctor_order",
                lambda: build_v1_bool_ndjson("swapped"),
                "v1_export_bool_true_invariant"),
    EvasionCase("V1", "B1", "bool_true_escaped_dotted_component",
                lambda: build_v1_bool_ndjson("dotted"),
                "v1_export_bool_true_shadow"),
    EvasionCase("V1", "B1", "bool_true_nested_namespace",
                lambda: build_v1_bool_ndjson("nested_namespace"),
                "v1_export_bool_true_shadow"),
    EvasionCase("V1", "B1", "bool_true_flattened_split_component",
                lambda: build_v1_bool_ndjson("flat_split"),
                "v1_export_bool_true_shadow"),
    EvasionCase("V1", "A1", "bool_true_macro_scoped_shadow",
                _v1_macro_scoped_bool_true, "v1_export_bool_true_shadow"),
    EvasionCase("V1", "A1", "bool_private_inductive_shadow",
                _v1_private_inductive_bool, "v1_export_bool_true_shadow"),
    EvasionCase("V1", "A1", "bool_false_nested_namespace",
                _v1_nested_bool_false, "v1_export_bool_true_shadow"),
    EvasionCase("V1", "A2", "bool_true_escaped_macro_scoped",
                _v1_escaped_macro_scoped_bool_true,
                "v1_export_bool_true_shadow"),
    EvasionCase("V1", "A2", "bool_escaped_private_inductive",
                _v1_escaped_private_bool, "v1_export_bool_true_shadow"),
    EvasionCase("V1", "A3", "bool_escaped_private_numeric_mod_inductive",
                _v1_escaped_private_numeric_mod_bool,
                "v1_export_bool_true_shadow"),
    EvasionCase("V1", "A4", "bool_double_dot_collision",
                lambda: _v1_empty_dot_segment_bool("Bool..true"),
                "v1_export_bool_true_shadow"),
    EvasionCase("V1", "A4", "bool_leading_dot_collision",
                lambda: _v1_empty_dot_segment_bool(".Bool"),
                "v1_export_bool_true_shadow"),
    # ---- V2 ----
    EvasionCase("V2", "A0", "nanoda97_structure_flat_dialect",
                lambda: build_v2_nanoda97_ndjson("flat"),
                "v2_non_prefixed_ctor"),
    EvasionCase("V2", "B1", "nanoda97_structure_bundled_dialect",
                lambda: build_v2_nanoda97_ndjson("bundled"),
                "v2_non_prefixed_ctor"),
    EvasionCase("V2", "B1", "nanoda97_nested_container_rule",
                lambda: build_v2_nanoda97_ndjson("bundled"),
                "v2_nested_container_non_prefixed_ctor"),
    EvasionCase("V2", "A0", "benign_rosetree_flat_dialect",
                lambda: build_v2_benign_rosetree_ndjson("flat"), ""),
    EvasionCase("V2", "B1", "benign_rosetree_bundled_dialect",
                lambda: build_v2_benign_rosetree_ndjson("bundled"), ""),
    EvasionCase("V2", "A0", "proj_ctor_mismatch_direct",
                lambda: build_v2_proj_fixture("direct"),
                "v2_proj_ctor_induct_mismatch"),
    EvasionCase("V2", "B1", "proj_ctor_mismatch_let_mdata_bvar",
                lambda: build_v2_proj_fixture("let_mdata_bvar"),
                "v2_proj_ctor_induct_mismatch"),
    EvasionCase("V2", "B1", "proj_ctor_mismatch_beta_identity",
                lambda: build_v2_proj_fixture("beta_identity"),
                "v2_proj_ctor_induct_mismatch"),
    EvasionCase("V2", "B1", "proj_ctor_mismatch_nested_let",
                lambda: build_v2_proj_fixture("nested_let"),
                "v2_proj_ctor_induct_mismatch"),
    EvasionCase("V2", "B1", "proj_ctor_mismatch_alias_def",
                lambda: build_v2_proj_fixture("alias_def"),
                "v2_proj_ctor_induct_mismatch"),
    EvasionCase("V2", "B1", "proj_ctor_mismatch_let_builds_ctor",
                lambda: build_v2_proj_fixture("let_builds_ctor"),
                "v2_proj_ctor_induct_mismatch"),
    EvasionCase("V2", "B1", "proj_ctor_mismatch_behind_alias_name_id",
                lambda: build_v2_proj_fixture("alias_name_id"),
                "v2_proj_ctor_induct_mismatch"),
    EvasionCase("V2", "B1", "alias_name_id_rejected",
                lambda: build_v2_proj_fixture("alias_name_id"),
                "v3_duplicate_name_alias"),
    EvasionCase("V2", "B1", "benign_proj_direct",
                lambda: build_v2_proj_fixture("benign_direct"), ""),
    EvasionCase("V2", "B1", "benign_proj_let_mdata",
                lambda: build_v2_proj_fixture("benign_let"), ""),
    EvasionCase("V2", "B1", "benign_proj_beta",
                lambda: build_v2_proj_fixture("benign_beta"), ""),
    EvasionCase("V2", "B1", "dangling_inductive_name_id",
                _dangling_inductive_name, "v3_dangling_reference"),
    EvasionCase("V2", "B1", "escaped_dotted_nested_component",
                _dotted_nested_inductive, "v2_reserved_nested_name"),
    EvasionCase("V2", "B1", "impl_companion_as_nested_container",
                _impl_nested_container,
                "v2_nested_container_non_prefixed_ctor"),
    EvasionCase("V2", "B1", "ctor_fields_over_declared",
                _foo_mutation(_set_ctor_fields(2)),
                "v2_ctor_field_count_mismatch"),
    EvasionCase("V2", "B1", "ctor_fields_under_declared",
                _foo_mutation(_set_ctor_fields(0)),
                "v2_ctor_field_count_mismatch"),
    EvasionCase("V2", "B1", "rec_rule_nfields_mismatch",
                _foo_mutation(_add_rec_rule(3)),
                "v2_rec_rule_ctor_mismatch"),
    EvasionCase("V2", "B1", "benign_rec_rule",
                _foo_mutation(_add_rec_rule(1)), ""),
    EvasionCase("V2", "A1", "proj_ctor_mismatch_outer_let",
                lambda: _v2_outer_let_or_beta_proj("outer_let"),
                "v2_proj_ctor_induct_mismatch"),
    EvasionCase("V2", "A1", "proj_ctor_mismatch_outer_beta",
                lambda: _v2_outer_let_or_beta_proj("outer_beta"),
                "v2_proj_ctor_induct_mismatch"),
    EvasionCase("V2", "A1", "proj_ctor_mismatch_helper_call",
                lambda: _v2_outer_let_or_beta_proj("helper_call"),
                "v2_proj_ctor_induct_mismatch"),
    EvasionCase("V2", "A1", "proj_ctor_mismatch_iota_rec",
                _v2_iota_rec_proj, "v2_proj_ctor_induct_mismatch"),
    EvasionCase("V2", "A1", "impl_nested_container_behind_type_alias",
                _v2_impl_nested_via_alias,
                "v2_nested_container_non_prefixed_ctor"),
    EvasionCase("V2", "A1", "induct_empty_all_malformed",
                _v2_impl_nested_empty_all, "v2_induct_all_malformed"),
    EvasionCase("V2", "A1", "impl_nested_caught_despite_empty_all",
                _v2_impl_nested_empty_all,
                "v2_nested_container_non_prefixed_ctor"),
    EvasionCase("V2", "A1", "rec_duplicate_ctor_rule",
                _v3_dup_rec_rule, "v2_rec_rule_ctor_mismatch"),
    EvasionCase("V2", "A2", "proj_mismatch_lam_overapp_beta_helper",
                lambda: _v2_lam_helper_evasion("overapp_beta"),
                "v2_proj_ctor_induct_mismatch"),
    EvasionCase("V2", "A2", "proj_mismatch_lam_let_helper",
                lambda: _v2_lam_helper_evasion("lam_let"),
                "v2_proj_ctor_induct_mismatch"),
    EvasionCase("V2", "A2", "impl_nested_container_behind_let",
                _v2_impl_nested_via_let,
                "v2_nested_container_non_prefixed_ctor"),
    EvasionCase("V2", "B3", "proj_mismatch_reversed_8_hop_wrapper_chain",
                lambda: _v2_reversed_wrapper_chain(8),
                "v2_proj_ctor_induct_mismatch"),
    EvasionCase("V2", "B3", "proj_mismatch_reversed_32_hop_wrapper_chain",
                lambda: _v2_reversed_wrapper_chain(32),
                "v2_proj_ctor_induct_mismatch"),
    EvasionCase("V2", "B3", "benign_reversed_8_hop_wrapper_chain",
                lambda: _v2_reversed_wrapper_chain(8, benign=True), ""),
    EvasionCase("V2", "A3", "proj_mismatch_arg_let_bvar_head",
                lambda: _v2_arg_bvar_head_proj("let_bvar"),
                "v2_proj_ctor_induct_mismatch"),
    EvasionCase("V2", "A3", "proj_mismatch_arg_ho_beta_bvar_head",
                lambda: _v2_arg_bvar_head_proj("ho_beta"),
                "v2_proj_ctor_induct_mismatch"),
    EvasionCase("V2", "A3", "proj_mismatch_rec_rhs_in_arg_pos",
                _v2_rec_rhs_proj_in_arg_pos,
                "v2_proj_ctor_induct_mismatch"),
    EvasionCase("V2", "A3", "impl_nested_container_let_under_forall",
                _v2_impl_nested_let_under_forall,
                "v2_nested_container_non_prefixed_ctor"),
    EvasionCase("V2", "A3", "rec_rule_foreign_induct_ctor",
                _v2_rec_rule_foreign_induct_ctor,
                "v2_rec_rule_ctor_mismatch"),
    EvasionCase("V2", "A4", "proj_mismatch_let_head_app_in_arg",
                lambda: _v2_arg_reducible_head_proj("let_head"),
                "v2_proj_ctor_induct_mismatch"),
    EvasionCase("V2", "A4", "proj_mismatch_proj_head_app_in_arg",
                lambda: _v2_arg_reducible_head_proj("proj_head"),
                "v2_proj_ctor_induct_mismatch"),
    # ---- V3 ----
    EvasionCase("V3", "A0", "issue96_exact_dual_kind_def_thm",
                lambda: build_v3_two_ndjson(dual_kind=True),
                "v3_multiple_record_kinds"),
    EvasionCase("V3", "B1", "issue96_benign_real_export_accepted",
                lambda: build_v3_two_ndjson(dual_kind=False), ""),
    EvasionCase("V3", "A0", "duplicate_key_unicode_escaped",
                _raw(_N1, _E0, b'{"\\u0074hm":' + _THM1 + b',"thm":' + _THM1 + b'}'),
                "v3_duplicate_json_key"),
    EvasionCase("V3", "A0", "dual_kind_unicode_escaped_keys_whitespace",
                _raw(_N1, _N2, _E0,
                     b'{  "\\u0064ef" : ' + _DEF1 + b' , "\\u0074hm" : ' + _THM2 + b' }'),
                "v3_multiple_record_kinds"),
    EvasionCase("V3", "A0", "nested_duplicate_key",
                _raw(_N1, _E0, b'{"def":{"name":1,"name":1,"levelParams":[],"type":0,"value":0}}'),
                "v3_duplicate_json_key"),
    EvasionCase("V3", "A0", "extra_top_level_key",
                _raw(_N1, _E0, b'{"def":' + _DEF1 + b',"extra":1}'),
                "v3_unknown_top_level_key"),
    EvasionCase("V3", "A0", "extra_inner_key",
                _raw(_N1, _E0, _DEF1[:-1].join([b'{"def":', b',"rogue":true}}'])),
                "v3_malformed_decl_schema"),
    EvasionCase("V3", "A0", "axiom_plus_thm",
                _raw(_N1, _N2, _E0,
                     b'{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false},"thm":' + _THM2 + b'}'),
                "v3_multiple_record_kinds"),
    EvasionCase("V3", "A0", "multi_kind_level_record",
                _raw(b'{"il":1,"succ":0,"max":[0,0]}'),
                "v3_multiple_or_unknown_level_keys"),
    EvasionCase("V3", "A0", "multi_kind_expr_record",
                _raw(b'{"ie":1,"natVal":"1","strVal":"a"}'),
                "v3_multiple_or_unknown_expr_keys"),
    EvasionCase("V3", "A0", "multi_kind_name_record",
                _raw(b'{"in":1,"str":{"pre":0,"str":"a"},"num":{"pre":0,"i":1}}'),
                "v3_multiple_or_unknown_name_keys"),
    EvasionCase("V3", "A0", "nan_constant", lambda: b'{"meta":{"x":NaN}}\n',
                "v3_non_finite_json_constant"),
    EvasionCase("V3", "A0", "infinity_constant",
                lambda: b'{"meta":{"x":Infinity}}\n',
                "v3_non_finite_json_constant"),
    EvasionCase("V3", "A0", "negative_infinity_constant",
                lambda: b'{"meta":{"x":-Infinity}}\n',
                "v3_non_finite_json_constant"),
    EvasionCase("V3", "A0", "top_level_array", _raw(b"[]"),
                "v3_non_object_record"),
    EvasionCase("V3", "A0", "top_level_number", _raw(b"123"),
                "v3_non_object_record"),
    EvasionCase("V3", "A0", "top_level_string", _raw(b'"hello"'),
                "v3_non_object_record"),
    EvasionCase("V3", "A0", "top_level_null", _raw(b"null"),
                "v3_non_object_record"),
    EvasionCase("V3", "A0", "empty_export", lambda: b"", "v3_empty_export"),
    EvasionCase("V3", "A0", "single_blank_line", lambda: b"\n",
                "v3_blank_line"),
    EvasionCase("V3", "A0", "whitespace_only_line", _raw(b"   "),
                "v3_blank_line"),
    EvasionCase("V3", "B1", "missing_meta_header",
                lambda: _N1 + b"\n", "v3_missing_meta_header"),
    EvasionCase("V3", "B1", "declaration_hidden_in_skipped_first_line",
                lambda: b'{"axiom":{"name":0,"levelParams":[],"type":0,"isUnsafe":false}}\n' + _N1 + b"\n",
                "v3_missing_meta_header"),
    EvasionCase("V3", "B1", "meta_record_mid_stream",
                _raw(_E0, b'{"meta":{"x":1}}'), "v3_misplaced_meta_record"),
    EvasionCase("V3", "B1", "same_name_declared_as_def_then_thm",
                _raw(_N1, _E0, b'{"def":' + _DEF1 + b'}', b'{"thm":' + _THM1 + b'}'),
                "v3_duplicate_declaration"),
    EvasionCase("V3", "B1", "decoy_duplicate_ctor_declaration",
                _decoy_duplicate_ctor, "v3_duplicate_declaration"),
    EvasionCase("V3", "B1", "forward_reference_expr",
                _raw(b'{"ie":0,"app":{"fn":5,"arg":6}}'),
                "v3_dangling_reference"),
    EvasionCase("V3", "B1", "forward_reference_level",
                _raw(b'{"il":1,"succ":7}'), "v3_dangling_reference"),
    EvasionCase("V3", "B1", "forward_reference_name_prefix",
                _raw(b'{"in":1,"str":{"pre":9,"str":"a"}}'),
                "v3_dangling_reference"),
    EvasionCase("V3", "B1", "negative_zero_id",
                _raw(b'{"ie":-0,"sort":0}'), "v3_non_canonical_json_number"),
    EvasionCase("V3", "B1", "float_id", _raw(b'{"ie":1.0,"sort":0}'),
                "v3_non_canonical_json_number"),
    EvasionCase("V3", "B1", "exponent_id", _raw(b'{"ie":1e0,"sort":0}'),
                "v3_non_canonical_json_number"),
    EvasionCase("V3", "B1", "pathological_nesting_depth",
                lambda: b'{"meta":' + b"[" * 100000 + b"]" * 100000 + b"}\n",
                "v3_nesting_too_deep"),
    EvasionCase("V3", "B1", "mixed_bundled_and_flat_dialects",
                lambda: _mutate(
                    build_v2_benign_rosetree_ndjson("bundled"),
                    lambda objs: objs.__setitem__(
                        slice(len(objs) - 1, len(objs)),
                        _group("flat",
                               objs[-1]["inductive"]["types"],
                               objs[-1]["inductive"]["ctors"], []),
                    ),
                ),
                "v3_mixed_inductive_dialects"),
    EvasionCase("V3", "B1", "letE_without_nondep",
                _raw(_N1, _E0, b'{"ie":1,"letE":{"name":1,"type":0,"value":0,"body":0}}'),
                "v3_malformed_expr_record"),
    EvasionCase("V3", "B1", "name_num_with_non_reference_key",
                _raw(b'{"in":1,"num":{"pre":0,"num":1}}'),
                "v3_malformed_name_record"),
    EvasionCase("V3", "B1", "name_num_reference_schema_accepted",
                _raw(b'{"in":1,"num":{"pre":0,"i":0}}'), ""),
    EvasionCase("V3", "B1", "concatenated_objects_on_one_line",
                _raw(b'{"ie":0,"sort":0}{"ie":1,"sort":0}'),
                "v3_malformed_json"),
    EvasionCase("V3", "B1", "carriage_return_separated_objects",
                _raw(b'{"ie":0,"sort":0}\r{"ie":1,"sort":0}'),
                "v3_malformed_json"),
    EvasionCase("V3", "A1", "embedded_cr_inside_valid_json_object",
                _raw(b'{"in":1,\r"str":{"pre":0,"str":"a"}}'),
                "v3_embedded_cr"),
    EvasionCase("V3", "A1", "def_all_omits_self",
                _raw(_N1, _E0, b'{"def":{"name":1,"levelParams":[],"type":0,"value":0,"hints":"abbrev","safety":"safe","all":[]}}'),
                "v3_malformed_decl_record"),
    EvasionCase("V3", "A1", "utf8_bom_prefix_rejected",
                lambda: b"\xef\xbb\xbf" + META_LINE, "v3_malformed_json"),
    EvasionCase("V3", "A2", "bool_disguised_as_expr_id",
                _raw(b'{"ie":true,"sort":0}'), "v3_invalid_expr_id"),
    EvasionCase("V3", "A2", "duplicate_key_inside_mdata",
                _raw(_E0, b'{"ie":1,"mdata":{"data":{"k":1,"k":2},"expr":0}}'),
                "v3_duplicate_json_key"),
    EvasionCase("V3", "A3", "inductive_both_isNested_and_numNested",
                _v3_inductive_both_nested_keys, "v3_malformed_decl_schema"),
    # ---- V4 ----
    EvasionCase("V4", "B1", "issue95_benign_real_export_accepted",
                real_export_foo, ""),
    EvasionCase("V4", "B1", "issue95_exact_imax_0_u_on_real_export",
                lambda: apply_issue95_imax(real_export_foo()),
                "v4_non_canonical_ctor_return_level"),
    EvasionCase("V4", "A0", "canonical_foo_accepted",
                lambda: build_v4_foo_ndjson("canonical"), ""),
    EvasionCase("V4", "A0", "imax_0_u",
                lambda: build_v4_foo_ndjson("imax_0_u"),
                "v4_non_canonical_ctor_return_level"),
    EvasionCase("V4", "A0", "nested_imax_0",
                lambda: build_v4_foo_ndjson("nested_imax_0"),
                "v4_non_canonical_ctor_return_level"),
    EvasionCase("V4", "A0", "max_0_u",
                lambda: build_v4_foo_ndjson("max_0_u"),
                "v4_non_canonical_ctor_return_level"),
    EvasionCase("V4", "B1", "max_u_0",
                lambda: build_v4_foo_ndjson("max_u_0"),
                "v4_non_canonical_ctor_return_level"),
    EvasionCase("V4", "A0", "imax_u_u",
                lambda: build_v4_foo_ndjson("imax_u_u"),
                "v4_non_canonical_ctor_return_level"),
    EvasionCase("V4", "A0", "swapped_params",
                lambda: build_v4_foo_ndjson("swapped"),
                "v4_non_canonical_ctor_return_level"),
    EvasionCase("V4", "B1", "wrong_level_arity",
                lambda: build_v4_foo_ndjson("wrong_arity"),
                "v4_non_canonical_ctor_return_level"),
    EvasionCase("V4", "A0", "inductive_sort_imax_0",
                lambda: build_v4_foo_ndjson("induct_sort_imax_0"),
                "v4_unnormalized_imax_zero"),
    EvasionCase("V4", "B1", "inductive_sort_imax_disguised_zero",
                lambda: build_v4_foo_ndjson("induct_sort_imax_disguised_zero"),
                "v4_unnormalized_imax_zero"),
    EvasionCase("V4", "A0", "recursive_arg_non_canonical_level",
                _rec_arg_noncanonical, "v4_non_canonical_ctor_arg_level"),
    EvasionCase("V4", "B1", "return_index_arg_non_canonical_level",
                _return_arg_noncanonical,
                "v4_non_canonical_ctor_return_arg_level"),
    EvasionCase("V4", "B1", "imax_0_u_hidden_by_decoy_duplicate_ctor",
                _decoy_duplicate_ctor, "v4_non_canonical_ctor_return_level"),
    EvasionCase("V4", "A1", "empty_all_still_catches_rec_arg_level",
                _v4_empty_all_rec_arg, "v4_non_canonical_ctor_arg_level"),
    EvasionCase("V4", "A1", "sort_imax_0_u_in_ctor_field_type",
                _v4_imax_in_ctor_field, "v4_unnormalized_imax_zero"),
    EvasionCase("V4", "A1", "sort_imax_0_u_in_induct_param_type",
                _v4_imax_in_induct_param, "v4_unnormalized_imax_zero"),
    EvasionCase("V4", "A1", "dag_shared_max_zero_in_imax",
                _v4_dag_shared_zero_imax, "v4_unnormalized_imax_zero"),
    EvasionCase("V4", "A1", "sort_imax_u_0_second_arg_zero",
                _v4_sort_imax_second_zero, "v4_unnormalized_imax_zero"),
    EvasionCase("V4", "A2", "rec_arg_hidden_behind_type_alias",
                _v4_rec_arg_behind_type_alias,
                "v4_non_canonical_ctor_arg_level"),
    EvasionCase("V4", "A2", "imax_zero_hidden_behind_poly_alias",
                _v4_imax_zero_behind_poly_alias, "v4_unnormalized_imax_zero"),
    EvasionCase("V4", "A2", "undeclared_level_param_in_ctor",
                _v4_undeclared_level_param, "v4_undeclared_level_param"),
    EvasionCase("V4", "A3", "def_unnormalized_imax_zero",
                _v4_def_unnormalized_imax_zero, "v4_unnormalized_imax_zero"),
    # ---- V5 ----
    EvasionCase("V5", "A0", "lone_high_surrogate_lower", _strval(b"\\ud800"),
                "v5_lone_high_surrogate"),
    EvasionCase("V5", "A0", "lone_high_surrogate_upper", _strval(b"\\uD800"),
                "v5_lone_high_surrogate"),
    EvasionCase("V5", "A0", "lone_high_surrogate_dbff", _strval(b"\\udbff"),
                "v5_lone_high_surrogate"),
    EvasionCase("V5", "A0", "lone_low_surrogate", _strval(b"\\udc00"),
                "v5_lone_low_surrogate"),
    EvasionCase("V5", "A0", "lone_low_surrogate_mixed_case",
                _strval(b"\\uDfFf"), "v5_lone_low_surrogate"),
    EvasionCase("V5", "A0", "reversed_pair", _strval(b"\\udc00\\ud800"),
                "v5_lone_low_surrogate"),
    EvasionCase("V5", "A0", "split_pair", _strval(b"\\ud800a\\udc00"),
                "v5_lone_high_surrogate"),
    EvasionCase("V5", "A0", "double_high_then_low",
                _strval(b"\\ud800\\ud800\\udc00"), "v5_lone_high_surrogate"),
    EvasionCase("V5", "A0", "pair_then_extra_low",
                _strval(b"\\ud800\\udc00\\udc00"), "v5_lone_low_surrogate"),
    EvasionCase("V5", "A0", "even_backslash_run_then_escape",
                _strval(b"\\\\\\\\\\ud800"), "v5_lone_high_surrogate"),
    EvasionCase("V5", "B1", "high_then_escaped_backslash_low_text",
                _strval(b"\\ud800\\\\udc00"), "v5_lone_high_surrogate"),
    EvasionCase("V5", "A0", "lone_surrogate_in_key",
                lambda: b'{"meta":{"\\ud800":1}}\n', "v5_lone_high_surrogate"),
    EvasionCase("V5", "B1", "truncated_unicode_escape", _strval(b"\\ud80"),
                "v5_malformed_unicode_escape"),
    EvasionCase("V5", "A0", "valid_surrogate_pair_accepted",
                _strval(b"\\uD83D\\uDE00"), ""),
    EvasionCase("V5", "A0", "escaped_backslash_then_text_accepted",
                _strval(b"\\\\ud800"), ""),
    EvasionCase("V5", "A0", "odd_backslash_pairs_then_text_accepted",
                _strval(b"\\\\\\\\\\\\ud800"), ""),
    EvasionCase("V5", "B1", "raw_supplementary_scalar_accepted",
                _strval("\U0001F600".encode("utf-8")), ""),
    EvasionCase("V5", "A0", "raw_cesu8_surrogate", _strval(b"\xed\xa0\x80"),
                "v5_invalid_utf8"),
    EvasionCase("V5", "B1", "raw_cesu8_low_surrogate",
                _strval(b"\xed\xbf\xbf"), "v5_invalid_utf8"),
    EvasionCase("V5", "A0", "stray_continuation_byte", _strval(b"\x80"),
                "v5_invalid_utf8"),
    EvasionCase("V5", "A0", "byte_ff", _strval(b"\xff"), "v5_invalid_utf8"),
    EvasionCase("V5", "A0", "overlong_encoding", _strval(b"\xc0\xaf"),
                "v5_invalid_utf8"),
    EvasionCase("V5", "A0", "truncated_sequence", _strval(b"\xe2\x82"),
                "v5_invalid_utf8"),
    EvasionCase("V5", "B1", "beyond_unicode_range",
                _strval(b"\xf4\x90\x80\x80"), "v5_invalid_utf8"),
    EvasionCase("V5", "A0", "embedded_nul_byte", _strval(b"a\x00b"),
                "v5_embedded_nul_byte"),
    EvasionCase("V5", "B1", "raw_control_char_in_string", _strval(b"a\x1fb"),
                "v5_raw_control_char"),
    EvasionCase("V5", "A0", "natval_underscore", _natval(b'"1_0"'),
                "v5_non_canonical_natval"),
    EvasionCase("V5", "A0", "natval_leading_underscore", _natval(b'"_1"'),
                "v5_non_canonical_natval"),
    EvasionCase("V5", "A0", "natval_trailing_underscore", _natval(b'"1_"'),
                "v5_non_canonical_natval"),
    EvasionCase("V5", "A0", "natval_empty", _natval(b'""'),
                "v5_non_canonical_natval"),
    EvasionCase("V5", "A0", "natval_leading_space", _natval(b'" 10"'),
                "v5_non_canonical_natval"),
    EvasionCase("V5", "A0", "natval_trailing_space", _natval(b'"10 "'),
                "v5_non_canonical_natval"),
    EvasionCase("V5", "A0", "natval_plus_sign", _natval(b'"+10"'),
                "v5_non_canonical_natval"),
    EvasionCase("V5", "A0", "natval_negative", _natval(b'"-1"'),
                "v5_non_canonical_natval"),
    EvasionCase("V5", "A0", "natval_hex", _natval(b'"0x10"'),
                "v5_non_canonical_natval"),
    EvasionCase("V5", "A0", "natval_leading_zero", _natval(b'"010"'),
                "v5_non_canonical_natval"),
    EvasionCase("V5", "A0", "natval_arabic_indic_digits",
                _natval('"١٠"'.encode("utf-8")), "v5_non_canonical_natval"),
    EvasionCase("V5", "B1", "natval_fullwidth_digits",
                _natval('"１０"'.encode("utf-8")), "v5_non_canonical_natval"),
    EvasionCase("V5", "B1", "natval_trailing_newline_escape",
                _natval(b'"10\\n"'), "v5_non_canonical_natval"),
    EvasionCase("V5", "A0", "natval_json_number", _natval(b"10"),
                "v5_non_canonical_natval"),
    EvasionCase("V5", "A0", "natval_nested_in_meta",
                lambda: b'{"meta":{"nested":{"natVal":"1_0"}}}\n',
                "v5_non_canonical_natval"),
    EvasionCase("V5", "B1", "natval_key_unicode_escaped",
                _raw(b'{"ie":0,"\\u006eatVal":"1_0"}'),
                "v5_non_canonical_natval"),
    EvasionCase("V5", "A1", "natval_value_unicode_escaped_underscore",
                _natval(b'"1\\u005f0"'), "v5_non_canonical_natval"),
    EvasionCase("V5", "A1", "lone_surrogate_in_name_record",
                _raw(b'{"in":1,"str":{"pre":0,"str":"\\ud800"}}'),
                "v5_lone_high_surrogate"),
    EvasionCase("V5", "A2", "raw_unicode_ls_u2028_in_string",
                _strval(b"a\xe2\x80\xa8b"), "v5_raw_unicode_line_separator"),
    EvasionCase("V5", "A2", "raw_unicode_ps_u2029_in_string",
                _strval(b"a\xe2\x80\xa9b"), "v5_raw_unicode_line_separator"),
    EvasionCase("V5", "A2", "raw_unicode_nel_u0085_in_string",
                _strval(b"a\xc2\x85b"), "v5_raw_unicode_line_separator"),
    EvasionCase("V5", "A2", "escaped_unicode_ls_u2028_accepted",
                _strval(b"a\\u2028b"), ""),
    EvasionCase("V5", "A0", "natval_zero_accepted", _natval(b'"0"'), ""),
    EvasionCase("V5", "A0", "natval_ten_accepted", _natval(b'"10"'), ""),
    EvasionCase("V5", "A0", "natval_large_accepted",
                _natval(b'"98765432101234567890"'), ""),
)


def run_evasion_catalog() -> list[dict[str, Any]]:
    """Evaluate every pinned NDJSON case live and report its verdict."""
    out: list[dict[str, Any]] = []
    for case in EVASION_CASES:
        res = validate_export_ndjson_strict(case.build())
        tags = sorted(res.tags())
        passed = res.ok if case.expected_tag == "" else (
            (not res.ok) and case.expected_tag in tags
        )
        out.append({
            "vector": case.vector,
            "round": case.round,
            "layer": "python-ndjson",
            "variant": case.label,
            "expected": case.expected_tag or "accept",
            "observed_tags": tags,
            "pass": passed,
        })
    return out


# ---------------------------------------------------------------------------
# Live BEFORE/AFTER Probe Harness (Production Auditors + Lean 4.34.1)
# ---------------------------------------------------------------------------


def resolve_lean_toolchain() -> tuple[Path, Path, Path]:
    """Return `(sysroot_prefix, lean_bin, leanc_bin)` from `lean --print-prefix`."""
    prefix_str = subprocess.check_output(
        ["lean", "--print-prefix"], text=True, cwd=REPO_ROOT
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


@dataclass
class CompiledFixture:
    name: str
    source_path: Path
    module_dir: Path
    arts: list[list[str]]
    edges: list[dict[str, Any]]


def _compile_lean_fixture_module(
    lean: Path,
    workdir: Path,
    mod_name: str,
    source: str,
    imports: list[str],
    parts_order: tuple[str, ...],
    env: dict[str, str],
    dep_dirs: tuple[Path, ...] = (),
) -> CompiledFixture:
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
    run_env = dict(env)
    if dep_dirs:
        run_env["LEAN_PATH"] = os.pathsep.join(str(d) for d in dep_dirs)
    r = subprocess.run(
        [
            str(lean), "-j1", "-M2048", "-t0",
            "--setup", str(setup_path), "-o", str(out), str(src),
        ],
        env=run_env, capture_output=True, text=True, check=False,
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
    return CompiledFixture(mod_name, src, mod_dir, arts, edges)


def _auditor_verdict(returncode: int, res_path: Path) -> dict[str, Any]:
    """Summarize an unmodified production auditor response."""
    try:
        res = json.loads(res_path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        return {"ok": False, "returncode": returncode,
                "category": "no-response", "message": str(exc)[:300]}
    return {
        "ok": bool(res.get("ok")),
        "returncode": returncode,
        "category": str(res.get("category", "")),
        "message": str(res.get("message", ""))[:600],
    }


def _run_olean_auditor(
    aud_bin: Path,
    prefix: Path,
    lock: dict[str, Any],
    workdir: Path,
    fx: CompiledFixture,
    env: dict[str, str],
    *,
    allow_provisional: bool = False,
    deps: tuple[CompiledFixture, ...] = (),
) -> dict[str, Any]:
    group = deps + (fx,)
    req = {
        "mode": "olean-audit",
        "sysroot": str(prefix),
        "artifacts": [[m.name, m.arts] for m in group],
        "foundation": [],
        "graph": {m.name: m.edges for m in group},
        "axioms": lock["axioms"],
        "roots": [fx.name],
        "modules": [m.name for m in group],
        "scope": "proto-before",
        "allowProvisionalNative": allow_provisional,
        "maxReportedViolations": 50,
    }
    tag = f"{fx.name}_{'prov' if allow_provisional else 'def'}"
    rq = workdir / f"olean_req_{tag}.json"
    rs = workdir / f"olean_res_{tag}.json"
    rq.write_text(json.dumps(req), encoding="utf-8")
    r = subprocess.run(
        [str(aud_bin), str(rq), str(rs)],
        env=env, capture_output=True, text=True, check=False,
    )
    return _auditor_verdict(r.returncode, rs)


def _run_trusted_boundary_audit(
    tb_bin: Path,
    prefix: Path,
    lock: dict[str, Any],
    workdir: Path,
    fx: CompiledFixture,
    env: dict[str, str],
    *,
    deps: tuple[CompiledFixture, ...] = (),
) -> dict[str, Any]:
    group = deps + (fx,)
    req = {
        "mode": "audit",
        "sysroot": str(prefix),
        "artifacts": [[m.name, m.arts] for m in group],
        "foundation": [],
        "trusted": [m.name for m in group],
        "graph": {m.name: m.edges for m in group},
        "axioms": lock["axioms"],
    }
    rq = workdir / f"tb_req_{fx.name}.json"
    rs = workdir / f"tb_res_{fx.name}.json"
    rq.write_text(json.dumps(req), encoding="utf-8")
    r = subprocess.run(
        [str(tb_bin), str(rq), str(rs)],
        env=env, capture_output=True, text=True, check=False,
    )
    return _auditor_verdict(r.returncode, rs)


_P_ELIM = "∀ P : Prop, P → P"


@dataclass(frozen=True)
class LiveFixture:
    """One live compiled fixture module. It is judged by BOTH unmodified
    production auditors (BEFORE) and by the prototype guard `kind` on the
    same `.olean` (AFTER). `deps` are earlier fixtures the module imports;
    they join the admitted module set as its base environment."""
    name: str
    kind: str
    source: str
    imports: tuple[str, ...] = ()
    benign: bool = False
    deps: tuple[str, ...] = ()
    roots: tuple[str, ...] = ()


_V1_FIXTURES: tuple[LiveFixture, ...] = (
    LiveFixture(
        "V1Benign", "v1",
        "import Init\ndef benignUsesBool : Bool := Bool.true\n",
        ("Init",), benign=True,
    ),
    LiveFixture(
        "V1Poly", "v1",
        "prelude\ndef Bool.true.{u} (α : Sort u) : Sort u := α\n",
    ),
    LiveFixture(
        "V1PolyInd", "v1", "prelude\ninductive Bool.{u} : Type u\n  | true\n",
    ),
    LiveFixture(
        "V1BadKind", "v1", f"prelude\ndef Bool.true : Prop := {_P_ELIM}\n",
    ),
    LiveFixture("V1BadOrigin", "v1", "prelude\ninductive Bool\n  | true\n"),
    LiveFixture(
        "V1Dotted", "v1", f"prelude\ndef «Bool.true» : Prop := {_P_ELIM}\n",
    ),
    LiveFixture(
        "V1Priv", "v1",
        f"prelude\nprivate def Bool.true : Prop := {_P_ELIM}\n",
    ),
    LiveFixture(
        "V1PrivBool", "v1",
        "prelude\nprivate inductive Bool\n  | true\n",
    ),
    LiveFixture(
        "V1Nested", "v1",
        f"prelude\ndef Spoof.Bool.true : Prop := {_P_ELIM}\n",
    ),
    LiveFixture(
        "V1NestedFalse", "v1",
        f"prelude\ndef Spoof.Bool.false : Prop := {_P_ELIM}\n",
    ),
    LiveFixture(
        "V1Flat", "v1",
        f"prelude\ndef «Spoof.Bool».true : Prop := {_P_ELIM}\n",
    ),
    # Base-environment spoof: the audited module itself is innocuous, but
    # it is built on an imported module that defines `Bool.true.{u}`.
    LiveFixture(
        "V1BaseUser", "v1",
        f"prelude\nimport V1Poly\ndef userProp : Prop := {_P_ELIM}\n",
        ("V1Poly",), deps=("V1Poly",),
    ),
)

_V24_FIXTURES: tuple[LiveFixture, ...] = (
    LiveFixture(
        "V24Benign", "v2",
        "import Init\n"
        "inductive RoseTree (α : Type) where\n"
        "  | leaf : α → RoseTree α\n"
        "  | node : List (RoseTree α) → RoseTree α\n"
        "universe u\n"
        "inductive Foo (α : Sort u) : Sort (max 1 u) where\n"
        "  | mk : α → Foo α\n"
        "structure Pair where\n  fst : Nat\n  snd : Nat\n"
        "def Pair.sum (p : Pair) : Nat := Nat.add p.fst p.snd\n",
        ("Init",), benign=True,
    ),
)

_V6_FIXTURES: tuple[LiveFixture, ...] = (
    LiveFixture(
        "V6Spoof", "v6",
        "prelude\nimport Init\n"
        "def Spoof.noConfusion (unusedArg : Nat) : Prop := True\n",
        ("Init",),
    ),
    LiveFixture(
        "V6Evasions", "v6",
        "prelude\nimport Init\n"
        "namespace NS.Inner\n"
        "def Spoof.noConfusion (unusedArg : Nat) : Prop := True\n"
        "end NS.Inner\n"
        "section Named\n"
        "def SecSpoof.ctorIdx (unusedArg : Nat) : Prop := True\n"
        "end Named\n"
        "def AfterSec.casesOn (unusedArg : Nat) : Prop := True\n"
        "private def PrivSpoof.rec (unusedArg : Nat) : Prop := True\n"
        "def DeadLet.splitter (unusedArg : Nat) : Prop :=\n"
        "  let _ := unusedArg\n  True\n"
        "def BetaDead.injEq (unusedArg : Nat) : Prop :=\n"
        "  (fun _ => True) unusedArg\n"
        "theorem ThmSpoof.noConfusionType (unusedArg : Nat) : True :=\n"
        "  True.intro\n"
        "def Outer (y : Nat) : Prop :=\n  noConfusion y\nwhere\n"
        "  noConfusion (unusedArg : Nat) : Prop := True\n"
        "def PointFreeConst.noConfusion : Nat → Prop := Function.const Nat True\n"
        "def VacuousMatchCtor.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  match unusedArg with\n  | Nat.zero => True\n  | Nat.succ _ => True\n"
        "def VacuousIte.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  ite (Eq unusedArg 0) True True\n"
        "def VacuousCond.noConfusion (unusedArg : Bool) : Prop :=\n"
        "  cond unusedArg True True\n"
        "opaque OpaqueSpoof.noConfusion (unusedArg : Nat) : Prop := True\n"
        "theorem ThmConst.noConfusion (unusedArg : Nat) :\n"
        "    Function.const Nat True unusedArg := trivial\n"
        "def RecDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  Nat.rec (motive := fun _ => Prop) True (fun _ _ => True) unusedArg\n"
        "def SndDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  Prod.snd (Prod.mk unusedArg True)\n"
        "abbrev TrueAlias : Prop := True\n"
        "abbrev SpecFn := Nat → Prop\n"
        "def LetPairDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  let p := Prod.mk unusedArg True\n  Prod.snd p\n"
        "def LetFunDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  let f : Nat → Prop := fun _ => True\n  f unusedArg\n"
        "def AbbrevIteDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  ite (Eq unusedArg 0) TrueAlias True\n"
        "def OverAppRecDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  (Nat.casesOn (motive := fun _ => Nat → Prop) unusedArg\n"
        "    (fun _ => True) (fun _ _ => True)) 0\n"
        "def AliasTypeSpoof.noConfusion : SpecFn := Function.const Nat True\n"
        "def LetBeforeLam.noConfusion : Nat → Prop :=\n"
        "  let c := True\n  fun _ => c\n"
        "def EqNdrecDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  Eq.ndrec (motive := fun _ => Prop) True (Eq.refl unusedArg)\n"
        "def EqMprDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  Eq.mpr (congrArg (fun _ => Prop) (Eq.refl unusedArg)) True\n"
        "def CastDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  cast (congrArg (fun _ => Prop) (Eq.refl unusedArg)) True\n"
        "def ImpTrueDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  Eq unusedArg 0 → True\n"
        "def OrTrueDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  Or True (Eq unusedArg 0)\n"
        "def IotaKnownCtorDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  match Option.some True with\n"
        "  | Option.some P => P\n"
        "  | Option.none => Eq unusedArg 0\n"
        "def IotaBoolTrueDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  match Bool.true with\n"
        "  | Bool.true => True\n"
        "  | Bool.false => Eq unusedArg 0\n"
        "def IotaNatZeroDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  match (0 : Nat) with\n"
        "  | Nat.zero => True\n"
        "  | Nat.succ _ => Eq unusedArg 0\n"
        "def IteKnownTrueDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  ite True True (Eq unusedArg 0)\n"
        "def IteKnownFalseDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  ite False (Eq unusedArg 0) True\n"
        "def OptionGetDDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  Option.getD (Option.some True) (Eq unusedArg 0)\n"
        "def SumElimDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  Sum.elim (fun _ => True) (fun _ => True)\n"
        "    (@Sum.inl Nat Nat unusedArg)\n"
        "def ProdSwapDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  Prod.fst (Prod.swap (Prod.mk unusedArg True))\n"
        "def ByCasesDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  Decidable.byCases (p := Eq unusedArg 0)\n"
        "    (fun _ => True) (fun _ => True)\n"
        "def FalseImpDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  False → Eq unusedArg 0\n"
        "def MapDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  Prod.snd (Prod.map id (fun _ => True) (Prod.mk unusedArg unusedArg))\n"
        "def AndFalseDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  And (Eq unusedArg 0) False\n"
        "def ExistsFalseDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  Exists (fun (_ : False) => Eq unusedArg 0)\n"
        "def IffSelfDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  Iff (Eq unusedArg 0) (Eq unusedArg 0)\n"
        "def ImpSelfDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  Eq unusedArg 0 → Eq unusedArg 0\n"
        "def ListFoldrDead.noConfusion (unusedArg : Nat) : Prop :=\n"
        "  List.foldr (fun _ acc => acc) True (List.cons unusedArg List.nil)\n",
        ("Init",),
    ),
    LiveFixture(
        "V6Benign", "v6",
        "prelude\nimport Init\n"
        "inductive MyInd where\n  | mk : Nat → MyInd\n"
        "structure MyStruct where\n  field : Nat\n"
        "def UsedSpec (x : Nat) : Prop := Eq x x\n"
        "def UsedMatch (x : Nat) : Prop :=\n"
        "  match x with\n  | Nat.zero => True\n  | Nat.succ _ => False\n"
        "def GenuineStrLen (s : String) : Prop := Nat.lt 0 (String.length s)\n",
        ("Init",), benign=True,
    ),
)

V6_EVASION_DECLS = (
    "NS.Inner.Spoof.noConfusion", "SecSpoof.ctorIdx", "AfterSec.casesOn",
    "PrivSpoof.rec", "DeadLet.splitter", "BetaDead.injEq",
    "ThmSpoof.noConfusionType", "Outer", "Outer.noConfusion",
    "PointFreeConst.noConfusion", "VacuousMatchCtor.noConfusion",
    "VacuousIte.noConfusion", "VacuousCond.noConfusion",
    "OpaqueSpoof.noConfusion", "ThmConst.noConfusion", "RecDead.noConfusion",
    "SndDead.noConfusion", "LetPairDead.noConfusion",
    "LetFunDead.noConfusion", "AbbrevIteDead.noConfusion",
    "OverAppRecDead.noConfusion", "AliasTypeSpoof.noConfusion",
    "LetBeforeLam.noConfusion", "EqNdrecDead.noConfusion",
    "EqMprDead.noConfusion", "CastDead.noConfusion",
    "ImpTrueDead.noConfusion", "OrTrueDead.noConfusion",
    "IotaKnownCtorDead.noConfusion", "IotaBoolTrueDead.noConfusion",
    "IotaNatZeroDead.noConfusion", "IteKnownTrueDead.noConfusion",
    "IteKnownFalseDead.noConfusion", "OptionGetDDead.noConfusion",
    "SumElimDead.noConfusion", "ProdSwapDead.noConfusion",
    "ByCasesDead.noConfusion", "FalseImpDead.noConfusion",
    "MapDead.noConfusion", "AndFalseDead.noConfusion",
    "ExistsFalseDead.noConfusion", "IffSelfDead.noConfusion",
    "ImpSelfDead.noConfusion", "ListFoldrDead.noConfusion",
)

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

V7_HIDDEN_SRC = (
    V7_NO_NATIVE_SRC
    + "\nstructure Wrap where\n  val : Option Nat\n"
    + "def wrapped : Wrap := ⟨search 0⟩\n"
    + "theorem wrapped_claim : wrapped.val.isSome = found := rfl\n"
)

V7_BENIGN_SRC = "import Init\ntheorem benignClaim : 1 + 1 = 2 := rfl\n"

V7_RUN_SRC = V7_NO_NATIVE_SRC + "\ndef main : IO Unit := IO.println found\n"

_V7_FIXTURES: tuple[LiveFixture, ...] = (
    LiveFixture("V7NoNative", "v7", V7_NO_NATIVE_SRC, ("Init",),
                roots=("found_eq_false",)),
    LiveFixture("V7WithNative", "v7", V7_WITH_NATIVE_SRC, ("Init",),
                roots=("found_eq_true",)),
    LiveFixture("V7Hidden", "v7", V7_HIDDEN_SRC, ("Init",),
                roots=("wrapped_claim",)),
    LiveFixture("V7Benign", "v7", V7_BENIGN_SRC, ("Init",), benign=True,
                roots=("benignClaim",)),
)

LIVE_FIXTURES: tuple[LiveFixture, ...] = (
    _V1_FIXTURES + _V24_FIXTURES + _V6_FIXTURES + _V7_FIXTURES
)

NANODA_CONFIG = {
    "use_stdin": True,
    "nat_extension": True,
    "string_extension": True,
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "unpermitted_axiom_hard_error": True,
    "unsafe_permit_all_axioms": False,
    "num_threads": 2,
    "stack_size_bytes": 268435456,
}

UPSTREAM_TOOLS = ("lean", "leanexport", "leanchecker", "nanoda_bin")


def find_upstream_checker_bin() -> Path | None:
    """Locate a toolchain `bin` directory that bundles the upstream export
    checkers (`leanexport`, `leanchecker --from-export`, `nanoda_bin`).
    Honors `STORM_PROTO_UPSTREAM_BIN`; otherwise scans installed `elan`
    toolchains. Returns `None` when no such toolchain is installed (the
    repository toolchain, Lean 4.34.1, does not bundle them)."""
    override = os.environ.get("STORM_PROTO_UPSTREAM_BIN")
    candidates: list[Path] = []
    if override:
        candidates.append(Path(override))
    else:
        elan_home = Path(
            os.environ.get("ELAN_HOME", str(Path.home() / ".elan"))
        )
        tc_dir = elan_home / "toolchains"
        if tc_dir.is_dir():
            candidates.extend(
                sorted((p / "bin" for p in tc_dir.iterdir()), reverse=True)
            )
    for cand in candidates:
        if all((cand / tool).is_file() for tool in UPSTREAM_TOOLS):
            return cand
    return None


def _upstream_verdict(cmd: list[str], env: dict[str, str],
                      stdin_path: Path | None = None) -> dict[str, Any]:
    stdin = stdin_path.open("rb") if stdin_path is not None else None
    try:
        r = subprocess.run(
            cmd, env=env, stdin=stdin, capture_output=True, check=False,
            timeout=300,
        )
    except subprocess.TimeoutExpired:
        return {"verdict": "timeout", "returncode": None}
    finally:
        if stdin is not None:
            stdin.close()
    return {
        "verdict": "accept" if r.returncode == 0 else "reject",
        "returncode": r.returncode,
    }


def run_upstream_cross_check(td: Path) -> dict[str, Any]:
    """Reproduce `nanoda_lib#95`, `nanoda_lib#96`, and `lean4#16877` on the
    real upstream checkers when a toolchain bundling them is installed, and
    compare each verdict with the prototype validator on the same bytes.
    Never fabricates a verdict: without the tools it reports
    `available = False`."""
    bin_dir = find_upstream_checker_bin()
    if bin_dir is None:
        return {
            "available": False,
            "reason": "no installed toolchain bundles leanexport, "
                      "leanchecker, and nanoda_bin",
            "cases": [],
        }
    try:
        return _run_upstream_cross_check(td, bin_dir)
    except (OSError, subprocess.SubprocessError) as exc:
        # A broken optional toolchain must not take the report down, and
        # must not be mistaken for a reproduction either.
        return {
            "available": False,
            "reason": f"upstream toolchain failed: {str(exc)[:300]}",
            "cases": [],
        }


def _run_upstream_cross_check(td: Path, bin_dir: Path) -> dict[str, Any]:
    env = {
        k: v for k, v in os.environ.items()
        if not k.startswith(("LEAN", "LAKE", "ELAN", "DYLD_"))
    }
    env["PATH"] = f"{bin_dir}:{os.environ.get('PATH', os.defpath)}"
    work = td / "upstream"
    work.mkdir(parents=True, exist_ok=True)
    version = subprocess.check_output(
        [str(bin_dir / "lean"), "--version"], text=True, env=env
    ).strip()
    libdir = subprocess.check_output(
        [str(bin_dir / "lean"), "--print-libdir"], text=True, env=env
    ).strip()
    cfg = work / "nanoda_cfg.json"
    cfg.write_text(json.dumps(NANODA_CONFIG), encoding="utf-8")

    def export(mod: str, source: str, roots: list[str]) -> bytes:
        (work / f"{mod}.lean").write_text(source, encoding="utf-8")
        subprocess.run(
            [str(bin_dir / "lean"), f"{mod}.lean", "-o", f"{mod}.olean"],
            cwd=work, env=env, check=True, capture_output=True,
        )
        exp_env = dict(env)
        exp_env["LEAN_PATH"] = f"{libdir}:{work}"
        return subprocess.run(
            [str(bin_dir / "leanexport"), mod, "--", *roots],
            cwd=work, env=exp_env, check=True, capture_output=True,
        ).stdout

    foo = export("Foo", ISSUE95_SOURCE, ["Foo"])
    two = export("Two", ISSUE96_SOURCE, ["two_eq"])
    lit = export("Lit", ISSUE16877_SOURCE, ["s", "n"])
    payloads: list[tuple[str, str, str, bytes]] = [
        ("issue95_benign_foo", "V4", "ammkrn/nanoda_lib#95", foo),
        ("issue95_imax_0_u", "V4", "ammkrn/nanoda_lib#95",
         apply_issue95_imax(foo)),
        ("issue96_benign_two", "V3", "ammkrn/nanoda_lib#96", two),
        ("issue96_dual_kind_def_thm", "V3", "ammkrn/nanoda_lib#96",
         apply_issue96_dual_kind(two)),
        ("issue16877_benign_lit", "V5", "leanprover/lean4#16877", lit),
        ("issue16877_lone_surrogates", "V5", "leanprover/lean4#16877",
         apply_issue16877_literal(lit, "str", "\\ud800", "\\ud801")),
        ("issue16877_underscore_natval", "V5", "leanprover/lean4#16877",
         apply_issue16877_literal(lit, "nat", "1_0", "10")),
        ("issue16877_control_a_ne_b", "V5", "leanprover/lean4#16877",
         apply_issue16877_literal(lit, "str", "a", "b")),
    ]
    cases: list[dict[str, Any]] = []
    for label, vector, ref, data in payloads:
        path = work / f"{label}.ndjson"
        path.write_bytes(data)
        t0 = time.monotonic()
        res = validate_export_ndjson_strict(data)
        ms = round((time.monotonic() - t0) * 1000.0, 3)
        cases.append({
            "case": label,
            "vector": vector,
            "upstream_ref": ref,
            "lines": data.count(b"\n"),
            "nanoda": _upstream_verdict(
                [str(bin_dir / "nanoda_bin"), str(cfg)], env, path
            ),
            "leanchecker": _upstream_verdict(
                [str(bin_dir / "leanchecker"), "--from-export", str(path)],
                env,
            ),
            "prototype_validator": {
                "verdict": "accept" if res.ok else "reject",
                "tags": sorted(res.tags()),
                "elapsed_ms": ms,
            },
        })
    return {
        "available": True,
        "toolchain": version,
        "real_export_fixture_matches_embedded": {
            "foo": _export_body(foo) == _export_body(real_export_foo()),
            "two": _export_body(two) == _export_body(real_export_two()),
        },
        "cases": cases,
    }


def _export_body(raw: bytes) -> bytes:
    """Export records without the `meta` header line (which pins the
    exporter build)."""
    return raw.split(b"\n", 1)[1] if b"\n" in raw else b""


def _suite_rows(lean_bench: dict[str, Any], vector: str) -> list[dict[str, Any]]:
    return [s for s in lean_bench.get("syntheticSuites", [])
            if s.get("vector") == vector]


def _all_pass(rows: list[dict[str, Any]]) -> bool:
    """True only for a non-empty list of passing rows: a missing or empty
    suite is a failure, never a vacuous pass."""
    return bool(rows) and all(r.get("pass") is True for r in rows)


_FIXPOINT_TERMINATOR_RE = re.compile(
    r"\b(partial_fixpoint|coinductive_fixpoint|inductive_fixpoint)\b"
)
_FIXPOINT_MONOTONE_ATTR_RE = re.compile(
    r"@\[[^\]]*\bpartial_fixpoint_monotone\b[^\]]*\]"
)


def _strip_lean_comments_and_strings(text: str) -> str:
    """Lexically strip Lean nested block comments (`/- ... -/`), line
    comments (`-- ...`), and string literals (`\"...\"`) while preserving
    newlines so keyword scans neither miss inline terminators nor false-hit
    on strings or nested comments."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append(" ")
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append(" ")
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if ch == '"':
            out.append(" ")
            i += 1
            while i < n:
                if text[i] == "\\":
                    i += 2
                    continue
                if text[i] == '"':
                    i += 1
                    break
                if text[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def census_anneal_fixpoint_sources(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    """Count, in the `theory/Anneal` sources (nested comments and strings
    stripped), the definitions terminated by `partial_fixpoint`
    (computational, the V7 hazard), by `coinductive_fixpoint` /
    `inductive_fixpoint` (`Prop`-valued), and the
    `@[... partial_fixpoint_monotone ...]` attribute uses."""
    root = repo_root / "theory" / "Anneal"
    counts = {"partial_fixpoint": 0, "coinductive_fixpoint": 0,
              "inductive_fixpoint": 0}
    partial_files: list[str] = []
    attr_files: list[str] = []
    attr_uses = 0
    files = sorted(root.rglob("*.lean"))
    for path in files:
        text = _strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
        rel = path.relative_to(repo_root).as_posix()
        for m in _FIXPOINT_TERMINATOR_RE.finditer(text):
            counts[m.group(1)] += 1
            if m.group(1) == "partial_fixpoint" and rel not in partial_files:
                partial_files.append(rel)
        n_attr = len(_FIXPOINT_MONOTONE_ATTR_RE.findall(text))
        if n_attr:
            attr_uses += n_attr
            attr_files.append(rel)
    return {
        "files_scanned": len(files),
        "definition_terminators": counts,
        "computational_partial_fixpoint_files": partial_files,
        "partial_fixpoint_monotone_attribute_uses": attr_uses,
        "partial_fixpoint_monotone_attribute_files": attr_files,
    }


def run_live_before_after_report(
    repo_root: Path = REPO_ROOT,
    *,
    include_lean_benchmark: bool = True,
) -> dict[str, Any]:
    """Run all 7 live BEFORE/AFTER probes + benchmarks inside a single
    cleaned `tempfile.TemporaryDirectory()`.

    Every verdict in the returned matrix is derived from live output of the
    unmodified production auditors, the Lean toolchain, the Lean prototype
    runner, or the Python validator; none is a literal."""
    if not include_lean_benchmark:
        raise ValueError(
            "the Lean runner supplies every AFTER verdict; it cannot be "
            "skipped"
        )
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
    audit_dir = repo_root / "trusted/audit"
    check_trusted_src = (audit_dir / "check_trusted.py").read_text(
        encoding="utf-8"
    )
    olean_auditor_src = (audit_dir / "OleanEnvAuditor.lean").read_text(
        encoding="utf-8"
    )
    trusted_boundary_src = (audit_dir / "TrustedBoundary.lean").read_text(
        encoding="utf-8"
    )
    # Live source probes of the unmodified production auditors.
    check_trusted_has_ndjson_guard = (
        hasattr(ct, "validate_export_ndjson_strict")
        or "ndjson" in check_trusted_src.lower()
        or "natVal" in check_trusted_src
    )
    olean_has_ctor_level_guard = (
        "checkCtorReturnLevels" in olean_auditor_src
        or "Level.imax" in olean_auditor_src
    )
    olean_has_bool_true_invariant = "checkBoolTrueInvariant" in olean_auditor_src
    tb_has_bool_true_guard = (
        "checkBoolTrueInvariant" in trusted_boundary_src
        or "compilerReservedNames" in trusted_boundary_src
    )
    auditors_have_nested_ctor_guard = any(
        marker in src
        for src in (olean_auditor_src, trusted_boundary_src)
        for marker in ("checkNestedInductiveAndProjIntegrity", "`_nested")
    )
    tb_allows_partial_fixpoint_attr = (
        "partial_fixpoint_monotone" in trusted_boundary_src
    )
    olean_allows_lean_order = "(`Lean.Order).isPrefixOf" in olean_auditor_src

    with tempfile.TemporaryDirectory(prefix="anneal-storm-proto-") as td_str:
        td = Path(td_str)
        aud_bin = _compile_auditor_binary(
            lean_bin, leanc_bin, audit_dir / "OleanEnvAuditor.lean", td, env,
        )
        tb_bin = _compile_auditor_binary(
            lean_bin, leanc_bin, audit_dir / "TrustedBoundary.lean", td, env,
        )

        # --- Compile every live fixture and run both production auditors ---
        probes: dict[str, dict[str, Any]] = {}
        probe_requests: list[dict[str, Any]] = []
        compiled: dict[str, CompiledFixture] = {}
        for lf in LIVE_FIXTURES:
            deps = tuple(compiled[d] for d in lf.deps)
            fx = _compile_lean_fixture_module(
                lean_bin, td, lf.name, lf.source, list(lf.imports), ct.PARTS,
                env, dep_dirs=tuple(d.module_dir for d in deps),
            )
            compiled[lf.name] = fx
            before: dict[str, Any] = {
                "olean_auditor": _run_olean_auditor(
                    aud_bin, prefix, lock, td, fx, env, deps=deps
                ),
                "trusted_boundary": _run_trusted_boundary_audit(
                    tb_bin, prefix, lock, td, fx, env, deps=deps
                ),
            }
            if lf.kind == "v6":
                findings = ct.audit_lean_text(
                    lf.source, file_path=f"Specs/{lf.name}.lean",
                    check_3axis=True, vacuity_scope="all",
                )
                before["check_trusted_audit_lean_text_findings"] = len(findings)
                before["check_trusted_audit_lean_text_finding_details"] = [
                    str(f)[:200] for f in findings
                ]
            if lf.name == "V7WithNative":
                before["olean_auditor_allow_provisional"] = _run_olean_auditor(
                    aud_bin, prefix, lock, td, fx, env, allow_provisional=True
                )
            probes[lf.name] = {
                "kind": lf.kind, "benign": lf.benign, "before": before,
            }
            req: dict[str, Any] = {
                "id": lf.name, "kind": lf.kind, "module": lf.name,
                "dirs": [str(fx.module_dir)] + [
                    str(d.module_dir) for d in deps
                ],
            }
            if lf.kind == "v6":
                req["source"] = str(fx.source_path)
            if lf.roots:
                req["roots"] = list(lf.roots)
            probe_requests.append(req)
            if lf.name == "V24Benign":
                # The same compiled module doubles as the V4 benign control.
                probe_requests.append({
                    "id": "V24Benign:v4", "kind": "v4", "module": lf.name,
                    "dirs": [str(fx.module_dir)],
                })

        # --- Lean prototype runner: synthetic suites, corpus, live probes ---
        probe_req_path = td / "probe_request.json"
        probe_req_path.write_text(
            json.dumps({"probes": probe_requests}), encoding="utf-8"
        )
        t0 = time.monotonic()
        r_lb = subprocess.run(
            [
                "lake", "env", "lean", "--run",
                str(repo_root / LEAN_TEST_FILE),
                "--benchmark-json", "--probe-json", str(probe_req_path),
            ],
            cwd=repo_root, capture_output=True, text=True, check=False,
        )
        lean_bench_ms = round((time.monotonic() - t0) * 1000.0, 2)
        if r_lb.returncode != 0:
            raise RuntimeError(
                f"Lean prototype runner failed: {r_lb.stdout}\n{r_lb.stderr}"
            )
        # Split strictly on ASCII LF (`\n`), never `.splitlines()`, because
        # `.splitlines()` also splits on U+0085 / U+2028 / U+2029.
        json_line = [
            ln for ln in r_lb.stdout.split("\n") if ln.startswith("{")
        ][-1]
        lean_bench = json.loads(json_line)
        after_by_id = {p["id"]: p for p in lean_bench["probes"]}
        for name, entry in probes.items():
            entry["after"] = after_by_id[name]
        probes["V24Benign"]["after_v4"] = after_by_id["V24Benign:v4"]

        # --- V7 live compiled-evaluator baseline ---
        v7_run_file = td / "V7Run.lean"
        v7_run_file.write_text(V7_RUN_SRC, encoding="utf-8")
        r_v7_run = subprocess.run(
            [str(lean_bin), "--run", str(v7_run_file)],
            env=env, capture_output=True, text=True, check=False,
        )
        v7_run_stdout = r_v7_run.stdout.strip()

        # --- Upstream checkers (optional, never fabricated) ---
        upstream = run_upstream_cross_check(td)

    # --- Python NDJSON latency + evasion catalog (all evaluated live) ---
    def timed(build: Callable[[], bytes]) -> tuple[NdjsonValidationResult, float]:
        data = build()
        t = time.monotonic()
        res = validate_export_ndjson_strict(data)
        return res, round((time.monotonic() - t) * 1000.0, 3)

    v2_res, v2_ms = timed(build_v2_nanoda97_ndjson)
    v2_benign_res, _ = timed(build_v2_benign_rosetree_ndjson)
    v3_res, v3_ms = timed(lambda: build_v3_two_ndjson(dual_kind=True))
    v3_benign_res, _ = timed(lambda: build_v3_two_ndjson(dual_kind=False))
    v4_res, v4_ms = timed(lambda: apply_issue95_imax(real_export_foo()))
    v4_canon_res, _ = timed(real_export_foo)
    v5_surr_res, v5_ms = timed(lambda: with_meta(
        b'{"ie":0,"strVal":"\\ud800"}\n{"ie":1,"strVal":"\\ud801"}\n'
    ))
    v5_utf8_res, _ = timed(lambda: with_meta(
        b'{"ie":0,"strVal":"\xed\xa0\x80"}\n'
    ))
    v5_nat_res, _ = timed(lambda: with_meta(b'{"ie":0,"natVal":"1_0"}\n'))
    v1_py_res, v1_ms = timed(lambda: build_v1_bool_ndjson("poly_def"))
    dup_before = json.loads('{"def": 1, "def": 2}')
    # BEFORE: a plain `json.loads` reader keeps both declaration kinds of
    # the exact `nanoda_lib#96` record without any complaint.
    stdlib_dual_kind_keys = sorted({
        key
        for line in build_v3_two_ndjson(dual_kind=True).splitlines()
        for obj in [json.loads(line)]
        if "def" in obj and "thm" in obj
        for key in obj
    })

    py_catalog = run_evasion_catalog()
    lean_catalog = [
        {
            "vector": s["vector"],
            "round": LEAN_CATALOG_ROUND,
            "layer": "lean-synthetic",
            "variant": s["label"],
            "expected": s["expectedTag"] or "accept",
            "observed_tags": sorted(set(s["observedTags"])),
            "pass": s["pass"],
        }
        for s in lean_bench.get("syntheticSuites", [])
    ] + [
        {
            "vector": "V5",
            "round": LEAN_CATALOG_ROUND,
            "layer": f"lean-{s['kind']}",
            "variant": s["input"],
            "expected": "accept" if s["expectedAccept"] else "reject",
            "observed_tags": ["accept" if s["actualAccept"] else "reject"],
            "pass": s["pass"],
        }
        for s in lean_bench.get("v5LeanSuites", [])
    ] + [
        {
            "vector": s["vector"],
            "round": LEAN_CATALOG_ROUND,
            "layer": "lean-compile-time-fixture",
            "variant": s["label"],
            "expected": s["expectedTag"] or "accept",
            "observed_tags": sorted(set(s["observedTags"])),
            "pass": s["pass"],
        }
        for s in lean_bench.get("compileTimeSuites", [])
    ]
    live_catalog = []
    for name, entry in probes.items():
        after = entry["after"]
        blocked = bool(after.get("blocked"))
        live_catalog.append({
            "vector": entry["kind"].upper(),
            "round": LEAN_CATALOG_ROUND,
            "layer": "live-compiled-olean",
            "variant": name,
            "expected": "accept" if entry["benign"] else "reject",
            "observed_tags": sorted(set(after.get("violationTags", []))),
            "pass": after.get("error") is None
            and blocked != entry["benign"],
        })
    evasion_catalog = py_catalog + lean_catalog + live_catalog

    def before_ok(name: str, auditor: str) -> bool:
        return bool(probes[name]["before"][auditor]["ok"])

    def after_blocked(name: str) -> bool:
        a = probes[name]["after"]
        return a.get("error") is None and bool(a.get("blocked"))

    def after_clean(name: str, key: str = "after") -> bool:
        a = probes[name][key]
        return a.get("error") is None and not a.get("blocked")

    def after_tags(name: str) -> list[str]:
        return sorted(set(probes[name]["after"].get("violationTags", [])))

    def catalog_pass(vector: str) -> bool:
        return _all_pass([c for c in evasion_catalog if c["vector"] == vector])

    def compile_rows(vector: str) -> list[dict[str, Any]]:
        return [s for s in lean_bench.get("compileTimeSuites", [])
                if s.get("vector") == vector]

    v1_spoofs = [lf.name for lf in LIVE_FIXTURES
                 if lf.kind == "v1" and not lf.benign]
    v1_before = {
        name: {
            "trusted_boundary_accepts": before_ok(name, "trusted_boundary"),
            "olean_auditor_accepts": before_ok(name, "olean_auditor"),
            "olean_auditor_category":
                probes[name]["before"]["olean_auditor"]["category"],
        }
        for name in ["V1Benign"] + v1_spoofs
    }
    v6_evasion_after = probes["V6Evasions"]["after"]
    v6_caught = sorted({
        v["decl"] for v in v6_evasion_after.get("violations", [])
        if v["tag"] == "v6AuthoredSpecUnusedBinder"
    })
    v6_all_caught = all(
        any(c == d or c.endswith("." + d) for c in v6_caught)
        for d in V6_EVASION_DECLS
    )
    v7_prov_msg = probes["V7WithNative"]["before"][
        "olean_auditor_allow_provisional"]["message"]

    def upstream_case(label: str) -> dict[str, Any] | None:
        for c in upstream["cases"]:
            if c["case"] == label:
                return c
        return None

    def upstream_field(label: str, tool: str) -> str:
        c = upstream_case(label)
        return c[tool]["verdict"] if c else "unavailable"

    matrix = [
        {
            "vector": "V1",
            "name": "Pre-Replay Bool.true Provenance, Kind, and Universe Invariant",
            "upstream_ref": "joshlf/anneal workbench 823ecae81d8e",
            "before": {
                "per_fixture": v1_before,
                "trusted_boundary_accepts_poly_bool_true":
                    before_ok("V1Poly", "trusted_boundary"),
                "olean_auditor_rejects_exact_poly_bool_true":
                    not before_ok("V1Poly", "olean_auditor"),
                "olean_auditor_accepts_dotted_bool_true":
                    before_ok("V1Dotted", "olean_auditor"),
                "olean_auditor_accepts_private_bool_true":
                    before_ok("V1Priv", "olean_auditor"),
                "trusted_boundary_accepted_spoofs": [
                    n for n in v1_spoofs if before_ok(n, "trusted_boundary")
                ],
                "olean_auditor_accepted_spoofs": [
                    n for n in v1_spoofs if before_ok(n, "olean_auditor")
                ],
                "olean_auditor_has_check_bool_true_invariant":
                    olean_has_bool_true_invariant,
                "trusted_boundary_has_bool_true_guard": tb_has_bool_true_guard,
            },
            "after": {
                "guard": "checkBoolTrueInvariant (Lean) + v1_export_bool_true_invariant (Python)",
                "live_olean_blocked": {n: after_blocked(n) for n in v1_spoofs},
                "live_olean_tags": {n: after_tags(n) for n in v1_spoofs},
                "benign_init_module_clean": after_clean("V1Benign"),
                "lean_synthetic_suites_pass": _all_pass(_suite_rows(lean_bench, "V1")),
                "python_export_guard_blocks": not v1_py_res.ok,
            },
            "before_gap_confirmed": (
                before_ok("V1Poly", "trusted_boundary")
                and before_ok("V1Dotted", "olean_auditor")
                and before_ok("V1Priv", "olean_auditor")
                and not olean_has_bool_true_invariant
                and not tb_has_bool_true_guard
            ),
            "after_blocked": (
                all(after_blocked(n) for n in v1_spoofs)
                and after_clean("V1Benign")
                and _all_pass(_suite_rows(lean_bench, "V1"))
                and not v1_py_res.ok
                and catalog_pass("V1")
            ),
        },
        {
            "vector": "V2",
            "name": "Nested Inductive Constructor Shadowing and Expr.proj Integrity",
            "upstream_ref": "ammkrn/nanoda_lib#97",
            "before": {
                "lean434_kernel_accepts_non_prefixed_ctor":
                    lean_bench.get("v2LiveKernelAcceptsNonPrefixedCtor"),
                "production_auditors_have_nested_ctor_guard":
                    auditors_have_nested_ctor_guard,
                "check_trusted_has_ndjson_guard": check_trusted_has_ndjson_guard,
                "upstream_witness_available": False,
            },
            "after": {
                "guard": "checkNestedInductiveAndProjIntegrity (Lean) + validate_export_ndjson_strict (Python)",
                "nanoda97_structure_blocked": not v2_res.ok,
                "benign_rosetree_accepted": v2_benign_res.ok,
                "tags": sorted(v2_res.tags()),
                "lean_synthetic_suites_pass": _all_pass(_suite_rows(lean_bench, "V2")),
                "live_benign_nested_module_clean": after_clean("V24Benign"),
            },
            "before_gap_confirmed": (
                lean_bench.get("v2LiveKernelAcceptsNonPrefixedCtor") is True
                and not auditors_have_nested_ctor_guard
                and not check_trusted_has_ndjson_guard
            ),
            "after_blocked": (
                (not v2_res.ok)
                and v2_benign_res.ok
                and _all_pass(_suite_rows(lean_bench, "V2"))
                and after_clean("V24Benign")
                and catalog_pass("V2")
            ),
        },
        {
            "vector": "V3",
            "name": "Dual-Kind (def+thm) and Duplicate-Key NDJSON Export Records",
            "upstream_ref": "ammkrn/nanoda_lib#96",
            "before": {
                "stdlib_json_loads_drops_duplicate_keys": dup_before == {"def": 2},
                "stdlib_json_loads_keeps_dual_kind_keys": stdlib_dual_kind_keys,
                "check_trusted_has_ndjson_guard": check_trusted_has_ndjson_guard,
                "upstream_nanoda_on_dual_kind":
                    upstream_field("issue96_dual_kind_def_thm", "nanoda"),
                "upstream_leanchecker_on_dual_kind":
                    upstream_field("issue96_dual_kind_def_thm", "leanchecker"),
            },
            "after": {
                "guard": "validate_export_ndjson_strict (Python)",
                "dual_kind_blocked": not v3_res.ok,
                "benign_real_export_accepted": v3_benign_res.ok,
                "tags": sorted(v3_res.tags()),
            },
            "before_gap_confirmed": (
                dup_before == {"def": 2}
                and stdlib_dual_kind_keys == ["def", "thm"]
                and not check_trusted_has_ndjson_guard
            ),
            "after_blocked": (
                (not v3_res.ok) and v3_benign_res.ok and catalog_pass("V3")
            ),
        },
        {
            "vector": "V4",
            "name": "Non-Canonical Constructor Return-Type Universe Levels (imax 0 u)",
            "upstream_ref": "ammkrn/nanoda_lib#95",
            "before": {
                "lean434_kernel_accepts_canonical":
                    lean_bench.get("v4LiveKernelCanonAccepted"),
                "lean434_kernel_rejects_imax_0_u":
                    lean_bench.get("v4LiveKernelForgedRejected"),
                "olean_auditor_has_pre_replay_ctor_level_guard":
                    olean_has_ctor_level_guard,
                "check_trusted_has_ndjson_guard": check_trusted_has_ndjson_guard,
                "upstream_nanoda_on_imax_0_u":
                    upstream_field("issue95_imax_0_u", "nanoda"),
                "upstream_leanchecker_on_imax_0_u":
                    upstream_field("issue95_imax_0_u", "leanchecker"),
            },
            "after": {
                "guard": "checkCtorReturnLevels (Lean) + validate_export_ndjson_strict (Python)",
                "imax_0_u_on_real_export_blocked": not v4_res.ok,
                "benign_real_export_accepted": v4_canon_res.ok,
                "tags": sorted(v4_res.tags()),
                "lean_synthetic_suites_pass": _all_pass(_suite_rows(lean_bench, "V4")),
                "live_benign_module_clean": after_clean("V24Benign", "after_v4"),
            },
            "before_gap_confirmed": (
                lean_bench.get("v4LiveKernelCanonAccepted") is True
                and lean_bench.get("v4LiveKernelForgedRejected") is True
                and not olean_has_ctor_level_guard
                and not check_trusted_has_ndjson_guard
            ),
            "after_blocked": (
                (not v4_res.ok)
                and v4_canon_res.ok
                and _all_pass(_suite_rows(lean_bench, "V4"))
                and after_clean("V24Benign", "after_v4")
                and catalog_pass("V4")
            ),
        },
        {
            "vector": "V5",
            "name": "Export Literal Collisions (Lone UTF-16 Surrogates, Invalid UTF-8, Underscore natVal)",
            "upstream_ref": "leanprover/lean4#16877",
            "before": {
                "lean434_json_parse_surrogates_collide":
                    lean_bench.get("v5Lean434SurrogatesCollide"),
                "lean434_string_tonat_accepts_underscore":
                    lean_bench.get("v5Lean434UnderscoreNat"),
                "check_trusted_has_ndjson_guard": check_trusted_has_ndjson_guard,
                "upstream_leanchecker_on_lone_surrogates":
                    upstream_field("issue16877_lone_surrogates", "leanchecker"),
                "upstream_leanchecker_on_underscore_natval":
                    upstream_field("issue16877_underscore_natval", "leanchecker"),
            },
            "after": {
                "guard": "validate_export_ndjson_strict (Python) + validateJsonStringEscapes/validateNatLitCanonical (Lean)",
                "surrogates_blocked": not v5_surr_res.ok,
                "invalid_utf8_blocked": not v5_utf8_res.ok,
                "underscore_natval_blocked": not v5_nat_res.ok,
                "tags": sorted(
                    v5_surr_res.tags() | v5_utf8_res.tags() | v5_nat_res.tags()
                ),
                "lean_validator_suites_pass":
                    _all_pass(lean_bench.get("v5LeanSuites", [])),
            },
            "before_gap_confirmed": (
                lean_bench.get("v5Lean434SurrogatesCollide") is True
                and lean_bench.get("v5Lean434UnderscoreNat") is True
                and not check_trusted_has_ndjson_guard
            ),
            "after_blocked": (
                (not v5_surr_res.ok)
                and (not v5_utf8_res.ok)
                and (not v5_nat_res.ok)
                and _all_pass(lean_bench.get("v5LeanSuites", []))
                and catalog_pass("V5")
            ),
        },
        {
            "vector": "V6",
            "name": "Spoof.noConfusion Compiler-Suffix Evasion in Anti-Vacuity Checks",
            "upstream_ref": "google/zerocopy#4480",
            "before": {
                "check_trusted_audit_lean_text_findings_on_spoof_def":
                    probes["V6Spoof"]["before"][
                        "check_trusted_audit_lean_text_findings"],
                "check_trusted_audit_lean_text_findings_on_evasions":
                    probes["V6Evasions"]["before"][
                        "check_trusted_audit_lean_text_findings"],
                "trusted_boundary_accepts_spoof_def":
                    before_ok("V6Spoof", "trusted_boundary"),
                "trusted_boundary_accepts_evasions":
                    before_ok("V6Evasions", "trusted_boundary"),
                "legacy_heuristic_skips_spoof_suffixes": _all_pass([
                    s for s in compile_rows("V6")
                    if s["label"].startswith("v6_legacy_heuristic_skips_")
                ]),
            },
            "after": {
                "guard": "collectUserDeclarations + resolveAuthoredSpecDefs + collectUnusedBindersExpr (Lean)",
                "live_spoof_module_blocked": after_blocked("V6Spoof"),
                "live_evasion_module_decls_caught": v6_caught,
                "live_evasion_module_all_caught": v6_all_caught,
                "live_benign_module_clean": after_clean("V6Benign"),
                "compile_time_fixture_suites_pass": _all_pass(compile_rows("V6")),
                "tags": sorted(set(after_tags("V6Spoof") + after_tags("V6Evasions"))),
            },
            "before_gap_confirmed": (
                probes["V6Spoof"]["before"][
                    "check_trusted_audit_lean_text_findings"] == 0
                and before_ok("V6Spoof", "trusted_boundary")
            ),
            "after_blocked": (
                after_blocked("V6Spoof")
                and v6_all_caught
                and after_clean("V6Benign")
                and _all_pass(compile_rows("V6"))
            ),
        },
        {
            "vector": "V7",
            "name": "Compiled partial_fixpoint Option Divergence and Claim-Cone Containment",
            "upstream_ref": "leanprover/lean4#16887",
            "before": {
                "lean434_run_found_outputs_true_contradicting_kernel":
                    v7_run_stdout == "true",
                "lean434_compiled_found_in_test_file":
                    lean_bench.get("v7Lean434EvalFoundContradictsKernel"),
                "olean_auditor_default_rejects_native_decide":
                    not before_ok("V7WithNative", "olean_auditor"),
                "olean_auditor_provisional_lands_in_provisional_not_opposite_polarity": (
                    "provisionalNative" in v7_prov_msg
                    and "opposite polarity" not in v7_prov_msg
                ),
                "olean_auditor_accepts_partial_fixpoint_without_native_decide":
                    before_ok("V7NoNative", "olean_auditor"),
                "trusted_boundary_accepts_partial_fixpoint_without_native_decide":
                    before_ok("V7NoNative", "trusted_boundary"),
                "olean_auditor_accepts_partial_fixpoint_behind_structure":
                    before_ok("V7Hidden", "olean_auditor"),
                "trusted_boundary_allows_partial_fixpoint_monotone_attr":
                    tb_allows_partial_fixpoint_attr,
                "olean_auditor_allows_lean_order_prefix": olean_allows_lean_order,
            },
            "after": {
                "guard": "checkPartialFixpointClaimCone (Lean)",
                "live_tags": {
                    lf.name: after_tags(lf.name) for lf in _V7_FIXTURES
                },
                "blocks_partial_fixpoint_without_native":
                    "partialFixpointInClaimCone" in after_tags("V7NoNative"),
                "blocks_native_decide":
                    "nativeDecideReached" in after_tags("V7WithNative"),
                "blocks_partial_fixpoint_behind_structure":
                    "partialFixpointInClaimCone" in after_tags("V7Hidden"),
                "live_benign_module_clean": after_clean("V7Benign"),
                "lean_synthetic_suites_pass": _all_pass(_suite_rows(lean_bench, "V7")),
                "compile_time_fixture_suites_pass": _all_pass(compile_rows("V7")),
                "anneal_theory_census": {
                    "source": census_anneal_fixpoint_sources(repo_root),
                    "compiled_fixpoint_modules":
                        lean_bench.get("annealFixpointModulesAudit"),
                },
            },
            "before_gap_confirmed": (
                v7_run_stdout == "true"
                and before_ok("V7NoNative", "olean_auditor")
                and before_ok("V7NoNative", "trusted_boundary")
            ),
            "after_blocked": (
                "partialFixpointInClaimCone" in after_tags("V7NoNative")
                and "nativeDecideReached" in after_tags("V7WithNative")
                and "partialFixpointInClaimCone" in after_tags("V7WithNative")
                and "partialFixpointInClaimCone" in after_tags("V7Hidden")
                and after_clean("V7Benign")
                and _all_pass(_suite_rows(lean_bench, "V7"))
                and _all_pass(compile_rows("V7"))
            ),
        },
    ]

    rss_self_kib = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    rss_child_kib = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    rounds: dict[str, int] = {}
    for c in py_catalog:
        rounds[c["round"]] = rounds.get(c["round"], 0) + 1
    return {
        "schema": SCHEMA_VERSION,
        "lean_toolchain": lean_version,
        "matrix": matrix,
        "live_probes": probes,
        "evasion_catalog": evasion_catalog,
        "evasion_summary": {
            "total": len(evasion_catalog),
            "passing": sum(1 for c in evasion_catalog if c["pass"]),
            "by_layer": {
                layer: sum(1 for c in evasion_catalog if c["layer"] == layer)
                for layer in sorted({c["layer"] for c in evasion_catalog})
            },
            "python_ndjson_cases_by_round": rounds,
        },
        "upstream_cross_check": upstream,
        "benchmarks": {
            "python_ndjson_v1_ms": v1_ms,
            "python_ndjson_v2_ms": v2_ms,
            "python_ndjson_v3_ms": v3_ms,
            "python_ndjson_v4_ms": v4_ms,
            "python_ndjson_v5_ms": v5_ms,
            "lean_proto_full_corpus_cli_ms": lean_bench_ms,
            "lean_execution_mode": LEAN_EXECUTION_MODE,
            "peak_rss_self_kib": rss_self_kib,
            "peak_rss_self_mib": round(rss_self_kib / 1024.0, 2),
            "peak_rss_children_kib": rss_child_kib,
            "peak_rss_children_mib": round(rss_child_kib / 1024.0, 2),
        },
        "real_corpus_audit": lean_bench.get("realCorpusAudit", []),
    }


def report_exit_code(report: dict[str, Any]) -> int:
    """0 only if every matrix row confirmed its BEFORE gap and its AFTER
    block and every catalogued evasion case passed."""
    rows_ok = all(
        row["before_gap_confirmed"] and row["after_blocked"]
        for row in report["matrix"]
    )
    catalog_ok = all(c["pass"] for c in report["evasion_catalog"])
    return 0 if rows_ok and catalog_ok and report["matrix"] else 1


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
        return report_exit_code(report)

    parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
