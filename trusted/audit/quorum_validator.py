#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Strict `lean4export` 3.x NDJSON pre-validator and multi-checker quorum.

Python 3 standard library only. Three layers, each usable on its own:

1. `validate_ndjson_bytes` / `validate_ndjson_file` decide whether an export
   is well formed *before* any external kernel reads it. Independent checkers
   disagree on malformed input, so the quorum only ever sees input on which
   their parsers cannot diverge:
   * `con-leche#639` (`ac08fb47`): lone, reversed, or truncated `\\u`
     surrogate escapes are rejected lexically, before `json.loads` (which
     would accept them).
   * `con-leche#640` (`b3998526`): inductive blocks, recursors, quotients and
     `all` lists are checked for internal consistency.
   * `nanoda_lib#96`: one record is exactly one kind with exactly its keys;
     duplicate keys (also under escaped spellings) are rejected at any depth.
2. `run_quorum` runs every checker of a roster on one immutable snapshot of
   the validated bytes and accepts only a unanimous verdict (`lean4#16903`,
   `google/zerocopy#4647`). Each checker runs from a pinned file descriptor,
   in its own working directory, under a supervisor that contains its whole
   process tree; binaries and the snapshot are re-verified around every run.
3. `classify_omega_comparator_divergence` attaches a non-authoritative hint to
   a rejecting checker whose output shows the cross-module `by omega` private
   proof-name mismatch of `lean4#16909`. It never changes acceptance.

`--self-test` exercises all three layers with stand-in checkers.
"""

from __future__ import annotations

import argparse
import contextlib
import copy
import errno
import hashlib
import hmac
import json
import math
import os
import re
import secrets
import select
import selectors
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import threading
import time

sys.dont_write_bytecode = True


# --------------------------------------------------------------------------
# Limits and vocabulary
# --------------------------------------------------------------------------

MAX_EXPORT_BYTES = 1 << 31
MAX_REQUEST_BYTES = 1 << 24
# The deepest record of the format is
# `{"inductive":{"recs":[{"rules":[{...}]}]}}` (depth 6).
MAX_JSON_DEPTH = 8
MAX_ID = (1 << 63) - 1
MAX_UINT32 = 0xFFFFFFFF  # Lean's `ReducibilityHints.regular : UInt32`.
MAX_REPORTED_ERRORS = 64
# Parsing stops after this many errors: one bad record makes every later
# reference dangle, and nothing after that point is informative.
MAX_COUNTED_ERRORS = 4096

OUTPUT_CAP_BYTES = 64 * 1024
SUPERVISOR_REPORT_CAP_BYTES = 4096

DEFAULT_REQUIRED_KINDS = ("con-ron", "con-leche", "leanchecker-paranoid")
OPTIONAL_KINDS = ("nanoda_bin",)
KNOWN_KINDS = DEFAULT_REQUIRED_KINDS + OPTIONAL_KINDS
DEFAULT_PERMITTED_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
DEFAULT_TIMEOUT_SEC = 600.0
DEFAULT_SUPERVISOR_GRACE_SEC = 10.0

_FORMAT_VERSION_RE = re.compile(r"3\.(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)")
_NAT_RE = re.compile(r"0|[1-9][0-9]*")
_AUX_REC_RE = re.compile(r"rec_([1-9][0-9]{0,18})")
_SHA256_RE = re.compile(r"[0-9a-f]{64}")
_ENCODED_SURROGATE_RE = re.compile(rb"\xed[\xa0-\xbf][\x80-\xbf]")

_RECORD_KINDS = ("meta", "in", "il", "ie", "axiom", "def", "opaque", "thm", "quot", "inductive")
_NAME_CTORS = ("str", "num")
_LEVEL_CTORS = ("succ", "max", "imax", "param")
_EXPR_CTORS = ("bvar", "sort", "const", "app", "lam", "forallE", "letE", "proj",
               "natVal", "strVal", "mdata")
_BINDER_INFOS = frozenset({"default", "implicit", "strictImplicit", "instImplicit"})
_SAFETIES = frozenset({"unsafe", "safe", "partial"})
_QUOT_NAMES = {
    "type": (("s", "Quot"),),
    "ctor": (("s", "Quot"), ("s", "mk")),
    "lift": (("s", "Quot"), ("s", "lift")),
    "ind": (("s", "Quot"), ("s", "ind")),
}
# `Quot.{u}`, `Quot.mk.{u}`, `Quot.lift.{u, v}` and `Quot.ind.{u}`.
_QUOT_LEVEL_PARAMS = {"type": 1, "ctor": 1, "lift": 2, "ind": 1}
# Every object key of the format is an identifier; so is whatever an exporter
# would never need to escape.
_PLAIN_KEY_RE = re.compile(r"[A-Za-z0-9_]*")
# One JSON string (also an unterminated one) or one bracket. The string part is
# an unrolled loop: its cost is linear and it keeps no state per character.
_DEPTH_TOKEN_RE = re.compile(rb'"[^"\\]*(?:\\.[^"\\]*)*"?|[\[\]{}]', re.DOTALL)
_STRING_TOKEN_RE = re.compile(rb'"[^"\\]*(?:\\.[^"\\]*)*"', re.DOTALL)

# Field kinds: `name` is a declared, non-anonymous name id; `binder` also
# admits id 0 (anonymous binder names); `names` is a duplicate-free list of
# `name`s.
_AXIOM = {"name": "name", "levelParams": "names", "type": "expr", "isUnsafe": "bool"}
_DEF = {"name": "name", "levelParams": "names", "type": "expr", "value": "expr",
        "hints": "hints", "safety": "safety", "all": "names"}
_THM = {"name": "name", "levelParams": "names", "type": "expr", "value": "expr", "all": "names"}
_OPAQUE = {"name": "name", "levelParams": "names", "type": "expr", "value": "expr",
           "isUnsafe": "bool", "all": "names"}
_QUOT = {"name": "name", "levelParams": "names", "type": "expr", "kind": "quotkind"}
_IND_TYPE = {"name": "name", "levelParams": "names", "type": "expr", "numParams": "uint",
             "numIndices": "uint", "all": "names", "ctors": "names", "numNested": "uint",
             "isRec": "bool", "isUnsafe": "bool", "isReflexive": "bool"}
_IND_CTOR = {"name": "name", "levelParams": "names", "type": "expr", "induct": "name",
             "cidx": "uint", "numParams": "uint", "numFields": "uint", "isUnsafe": "bool"}
_IND_REC = {"name": "name", "levelParams": "names", "type": "expr", "all": "names",
            "numParams": "uint", "numIndices": "uint", "numMotives": "uint",
            "numMinors": "uint", "rules": "rules", "k": "bool", "isUnsafe": "bool"}
_REC_RULE = {"ctor": "name", "nfields": "uint", "rhs": "expr"}
_BINDER = {"name": "binder", "type": "expr", "body": "expr", "binderInfo": "binderinfo"}
_LET = {"name": "binder", "type": "expr", "value": "expr", "body": "expr", "nondep": "bool"}
_CONST = {"name": "name", "us": "levels"}
_APP = {"fn": "expr", "arg": "expr"}
_PROJ = {"typeName": "name", "idx": "uint", "struct": "expr"}
_MDATA = {"expr": "expr", "data": "mdata"}

_MISSING = object()


class QuorumError(Exception):
    """A fail-closed rejection carrying a stable machine-readable `code`."""

    def __init__(self, code: str, message: str):
        super().__init__(message)
        self.code = code


class QuorumRequestError(ValueError):
    """A `--quorum-check` request that is not a well-formed request object."""


class _Reject(Exception):
    """One line that cannot be parsed into a record at all."""

    def __init__(self, code: str, message: str):
        super().__init__(message)
        self.code = code


# --------------------------------------------------------------------------
# Layer 1: strict NDJSON pre-validation
# --------------------------------------------------------------------------

def _scan_unicode_escapes(raw: bytes) -> None:
    """Reject ill-formed `\\u` escapes in every JSON string of one line.

    `json.loads` decodes `"\\ud800"` to a lone surrogate instead of failing, and
    checkers differ on what they do with it (`con-leche#639`, `ac08fb47`). Only
    a high surrogate immediately followed by a low surrogate is a character;
    `"\\\\ud800"` is an escaped backslash followed by plain text and is fine.
    """
    hexdigits = b"0123456789abcdefABCDEF"

    def unit(at: int) -> int:
        digits = raw[at:at + 4]
        if len(digits) != 4 or any(d not in hexdigits for d in digits):
            raise _Reject("truncated_unicode_escape", "truncated or non-hexadecimal \\u escape")
        return int(digits, 16)

    i, n, in_string = 0, len(raw), False
    while i < n:
        byte = raw[i]
        if not in_string:
            in_string = byte == 0x22
            i += 1
        elif byte == 0x22:
            in_string = False
            i += 1
        elif byte != 0x5C:
            i += 1
        elif raw[i + 1:i + 2] != b"u":
            i += 2
        else:
            code = unit(i + 2)
            i += 6
            if 0xDC00 <= code <= 0xDFFF:
                raise _Reject("lone_low_surrogate_escape",
                              f"low surrogate escape \\u{code:04x} without a preceding high surrogate")
            if 0xD800 <= code <= 0xDBFF:
                if raw[i:i + 2] != b"\\u":
                    raise _Reject("lone_high_surrogate_escape",
                                  f"high surrogate escape \\u{code:04x} without a following low surrogate")
                low = unit(i + 2)
                if not 0xDC00 <= low <= 0xDFFF:
                    raise _Reject("lone_high_surrogate_escape",
                                  f"high surrogate escape \\u{code:04x} followed by \\u{low:04x}")
                i += 6


def _check_depth(raw: bytes) -> None:
    # Fewer opening brackets than the limit cannot nest deeper than it.
    if raw.count(b"{") + raw.count(b"[") <= MAX_JSON_DEPTH:
        return
    # Brackets inside strings do not nest; the scan steps over whole strings and
    # brackets instead of single bytes (an `inductive` record is easily 100
    # KiB).
    depth = 0
    for match in _DEPTH_TOKEN_RE.finditer(raw):
        first = raw[match.start()]
        if first in (0x7B, 0x5B):  # '{' or '['
            depth += 1
            if depth > MAX_JSON_DEPTH:
                raise _Reject("nesting_too_deep", f"JSON nesting deeper than {MAX_JSON_DEPTH}")
        elif first != 0x22:  # '}' or ']'
            depth -= 1
            if depth < 0:
                raise _Reject("invalid_json", "unbalanced closing bracket")


def _scan_escaped_keys(raw: bytes) -> None:
    """Reject an object key that spells an identifier with a backslash escape.

    `"\\u0064ef"` and `"def"` are one key to a conforming JSON parser and two
    keys to a parser that compares raw bytes, so the checkers of a quorum could
    read different records from one line. Every key of the format is an ASCII
    identifier that `lean4export` writes literally; an `mdata` key that really
    needs an escape (a quote, a control character) is still admitted.

    Call on a line that `json.loads` accepted: its strings are then exactly the
    non-overlapping matches of `_STRING_TOKEN_RE`, and a string followed by a
    colon is a key.
    """
    n = len(raw)
    for match in _STRING_TOKEN_RE.finditer(raw):
        end = match.end()
        after = end
        while after < n and raw[after] in b" \t\r\n":
            after += 1
        if after < n and raw[after] == 0x3A:
            start = match.start()
            if raw.find(b"\\", start, end) != -1:
                key = json.loads(raw[start:end].decode("utf-8", "strict"))
                if _PLAIN_KEY_RE.fullmatch(key):
                    raise _Reject("escaped_object_key",
                                  f"object key {key[:32]!r} is spelled with a backslash escape")


def _strict_object(pairs):
    # Keys arrive decoded, so `"\u0064ef"` and `"def"` collide here.
    out = {}
    for key, value in pairs:
        if key in out:
            raise _Reject("duplicate_key", f"duplicate JSON object key {key!r}")
        out[key] = value
    return out


def _strict_int(text: str) -> int:
    if text.startswith("-"):
        raise _Reject("negative_integer", f"negative integer {text[:24]!r}")
    if len(text) > 19 or int(text) > MAX_ID:
        raise _Reject("integer_out_of_range", f"integer above 2^63 - 1: {text[:24]!r}")
    return int(text)


def _reject_float(text: str):
    raise _Reject("non_integer_number", f"float or exponent {text[:24]!r}")


def _reject_constant(text: str):
    raise _Reject("non_finite_number", f"non-finite number {text!r}")


def _parse_line(raw: bytes):
    """Parse one LF-free record line into a duplicate-free JSON object."""
    if not raw:
        raise _Reject("blank_line", "blank line")
    if raw[:1] != b"{" or raw[-1:] != b"}":
        raise _Reject("not_a_bare_object", "record is not exactly one JSON object without surrounding whitespace")
    if b"\\u" in raw:
        _scan_unicode_escapes(raw)
    _check_depth(raw)
    try:
        text = raw.decode("utf-8", "strict")
    except UnicodeDecodeError as error:
        raise _Reject("invalid_utf8", f"invalid or overlong UTF-8: {error.reason}") from error
    try:
        obj = json.loads(text, object_pairs_hook=_strict_object, parse_int=_strict_int,
                         parse_float=_reject_float, parse_constant=_reject_constant)
    except RecursionError as error:
        raise _Reject("nesting_too_deep", "JSON nesting exhausted the parser") from error
    except ValueError as error:  # Includes `json.JSONDecodeError`.
        raise _Reject("invalid_json", f"invalid JSON: {error}") from error
    if type(obj) is not dict:
        raise _Reject("not_a_bare_object", "record is not a JSON object")
    if b"\\" in raw:
        _scan_escaped_keys(raw)
    return obj


class _ExportValidator:
    """Streaming validator; `feed` each line, then `finish`."""

    def __init__(self, allow_unsafe: bool):
        self.allow_unsafe = allow_unsafe
        self.errors: list[dict] = []
        self.error_count = 0
        self.line = 0
        self.records = 0
        self.format_version = None
        # Name id 0 is `Name.anonymous`; level id 0 is `Level.zero`.
        self.name_pre = [0]
        self.name_comp: list = [None]
        self.name_index: dict = {}
        self.levels = 1
        self.exprs = 0
        self.decls: dict[int, tuple[str, int]] = {}
        self.mutual: dict[int, tuple[str, tuple, int]] = {}
        self.quot_kinds: set[str] = set()

    # -- error reporting ----------------------------------------------------

    def err(self, code: str, message: str, line: int | None = None) -> None:
        self.error_count += 1
        if len(self.errors) < MAX_REPORTED_ERRORS:
            self.errors.append({"line": self.line if line is None else line,
                                "code": code, "message": message})

    # -- field validation ---------------------------------------------------

    def _exact(self, obj, where: str, keys) -> bool:
        if type(obj) is not dict:
            self.err("wrong_type", f"{where}: expected an object")
            return False
        for key in sorted(set(keys) - set(obj)):
            self.err("missing_key", f"{where}: missing key {key!r}")
        for key in sorted(set(obj) - set(keys)):
            self.err("unexpected_key", f"{where}: unexpected key {key!r}")
        return True

    def _fields(self, obj, where: str, spec: dict) -> dict:
        """Validate `obj` against `spec`; a missing or invalid field is `None`.

        Every field is checked even after an earlier one failed, so a missing
        or malformed `all` is always reported next to any other schema error.
        """
        out = dict.fromkeys(spec)
        if not self._exact(obj, where, spec):
            return out
        for key, kind in spec.items():
            value = obj.get(key, _MISSING)
            if value is not _MISSING:
                out[key] = self._value(value, f"{where}.{key}", kind)
        return out

    def _ref(self, value, where: str, limit: int, what: str, allow_zero: bool):
        if type(value) is not int:
            self.err("wrong_type", f"{where}: expected an integer {what} id")
            return None
        if value >= limit:
            self.err("dangling_reference", f"{where}: {what} id {value} is not defined yet")
            return None
        if value == 0 and not allow_zero:
            self.err("anonymous_name", f"{where}: the anonymous name (id 0) is not allowed here")
            return None
        return value

    def _value(self, value, where: str, kind: str):
        if kind == "name":
            return self._ref(value, where, len(self.name_pre), "name", False)
        if kind == "binder":
            return self._ref(value, where, len(self.name_pre), "name", True)
        if kind == "level":
            return self._ref(value, where, self.levels, "level", True)
        if kind == "expr":
            return self._ref(value, where, self.exprs, "expression", True)
        if kind == "uint":
            if type(value) is not int:
                self.err("wrong_type", f"{where}: expected a non-negative integer")
                return None
            return value
        if kind == "bool":
            if type(value) is not bool:
                self.err("wrong_type", f"{where}: expected a boolean")
                return None
            return value
        if kind == "str":
            if type(value) is not str:
                self.err("wrong_type", f"{where}: expected a string")
                return None
            return value
        if kind in ("names", "levels"):
            if type(value) is not list:
                self.err("wrong_type", f"{where}: expected an array")
                return None
            item = "name" if kind == "names" else "level"
            items = [self._value(v, f"{where}[{i}]", item) for i, v in enumerate(value)]
            if None in items:
                return None
            if kind == "names" and len(set(items)) != len(items):
                self.err("duplicate_name_in_list", f"{where}: a name is listed twice")
                return None
            return items
        if kind == "binderinfo":
            if type(value) is not str or value not in _BINDER_INFOS:
                self.err("unknown_binder_info", f"{where}: unknown binderInfo {value!r}")
                return None
            return value
        if kind == "safety":
            if type(value) is not str or value not in _SAFETIES:
                self.err("unknown_safety", f"{where}: unknown safety {value!r}")
                return None
            return value
        if kind == "quotkind":
            if type(value) is not str or value not in _QUOT_NAMES:
                self.err("unknown_quot_kind", f"{where}: unknown quot kind {value!r}")
                return None
            return value
        if kind == "hints":
            if type(value) is str and value in ("opaque", "abbrev"):
                return value
            if type(value) is dict and set(value) == {"regular"} and type(value["regular"]) is int:
                if value["regular"] > MAX_UINT32:
                    self.err("hints_regular_out_of_range",
                             f"{where}: regular height {value['regular']} exceeds UInt32")
                    return None
                return value
            self.err("unknown_hints", f"{where}: expected \"opaque\", \"abbrev\" or {{\"regular\": n}}")
            return None
        if kind == "rules":
            if type(value) is not list:
                self.err("wrong_type", f"{where}: expected an array")
                return None
            return [self._fields(rule, f"{where}[{i}]", _REC_RULE) for i, rule in enumerate(value)]
        if kind == "mdata":
            if type(value) is not dict or any(type(v) is not str for v in value.values()):
                self.err("wrong_type", f"{where}: expected an object of strings")
                return None
            return value
        raise AssertionError(f"unknown field kind {kind}")

    # -- names --------------------------------------------------------------

    def _name_path(self, name_id: int) -> tuple:
        path = []
        while name_id != 0:
            path.append(self.name_comp[name_id])
            name_id = self.name_pre[name_id]
        return tuple(reversed(path))

    def _show(self, name_id) -> str:
        if name_id is None:
            return "<invalid>"
        path = self._name_path(name_id)
        text = ".".join(str(value) for _, value in path[-8:])
        return ("..." if len(path) > 8 else "") + (text[:120] or "[anonymous]")

    def _declare(self, name_id, kind: str) -> None:
        if name_id is None:
            return
        if name_id in self.decls:
            previous_kind, previous_line = self.decls[name_id]
            self.err("duplicate_declaration",
                     f"{kind} {self._show(name_id)} was already declared as {previous_kind} "
                     f"on line {previous_line}")
        else:
            self.decls[name_id] = (kind, self.line)

    # -- records ------------------------------------------------------------

    def feed(self, raw: bytes) -> None:
        self.line += 1
        try:
            obj = _parse_line(raw)
        except _Reject as reject:
            self.err(reject.code, str(reject))
            return
        first = self.records == 0
        self.records += 1
        kinds = [kind for kind in _RECORD_KINDS if kind in obj]
        if len(kinds) != 1:
            if first:
                self.err("first_record_not_meta", "the first record must be the meta header")
            self.err("multiple_record_kinds" if kinds else "unknown_record_kind",
                     f"a record is exactly one kind; found {kinds or sorted(obj)[:4]}")
            return
        kind = kinds[0]
        if first and kind != "meta":
            self.err("first_record_not_meta", "the first record must be the meta header")
        if not first and kind == "meta":
            self.err("duplicate_meta", "more than one meta header")
        if kind in ("in", "il", "ie"):
            ctors = {"in": _NAME_CTORS, "il": _LEVEL_CTORS, "ie": _EXPR_CTORS}[kind]
            others = [key for key in obj if key != kind]
            if len(others) != 1 or others[0] not in ctors:
                self.err("bad_primitive_shape",
                         f"{kind} record must have exactly one of {list(ctors)}; found {sorted(others)[:4]}")
                return
            getattr(self, "_primitive_" + kind)(obj[kind], others[0], obj[others[0]])
            return
        for key in sorted(set(obj) - {kind}):
            self.err("unexpected_key", f"{kind} record: unexpected key {key!r}")
        getattr(self, "_decl_" + ("def_" if kind == "def" else kind))(obj[kind])

    def _sequential(self, index, expected: int, what: str) -> bool:
        if type(index) is not int:
            self.err("wrong_type", f"{what} index must be an integer")
            return False
        if index != expected:
            self.err("non_sequential_id", f"{what} id {index} is not the next id {expected}")
            return False
        return True

    def _primitive_in(self, index, ctor: str, body) -> None:
        if ctor == "str":
            fields = self._fields(body, "in.str", {"pre": "binder", "str": "str"})
            pre, value = fields["pre"], fields["str"]
            if value is not None and "\x00" in value:
                self.err("nul_in_name", "name component contains U+0000")
                value = None
            comp = None if value is None else ("s", value)
        else:
            fields = self._fields(body, "in.num", {"pre": "binder", "i": "uint"})
            pre, comp = fields["pre"], None if fields["i"] is None else ("n", fields["i"])
        if not self._sequential(index, len(self.name_pre), "name") or pre is None or comp is None:
            return
        key = (pre, comp)
        if key in self.name_index:
            self.err("duplicate_name",
                     f"name id {index} spells the same Lean name as id {self.name_index[key]}")
        else:
            self.name_index[key] = index
        self.name_pre.append(pre)
        self.name_comp.append(comp)

    def _primitive_il(self, index, ctor: str, body) -> None:
        if ctor == "succ":
            ok = self._value(body, "il.succ", "level") is not None
        elif ctor == "param":
            ok = self._value(body, "il.param", "name") is not None
        elif type(body) is list and len(body) == 2:
            ok = None not in [self._value(v, f"il.{ctor}[{i}]", "level") for i, v in enumerate(body)]
        else:
            self.err("wrong_type", f"il.{ctor}: expected an array of two level ids")
            ok = False
        if self._sequential(index, self.levels, "level") and ok:
            self.levels += 1

    def _primitive_ie(self, index, ctor: str, body) -> None:
        if ctor == "bvar":
            ok = self._value(body, "ie.bvar", "uint") is not None
        elif ctor == "sort":
            ok = self._value(body, "ie.sort", "level") is not None
        elif ctor == "natVal":
            ok = type(body) is str and _NAT_RE.fullmatch(body) is not None
            if not ok:
                self.err("non_canonical_nat", "ie.natVal: expected a canonical ASCII decimal string")
        elif ctor == "strVal":
            ok = self._value(body, "ie.strVal", "str") is not None
        else:
            spec = {"const": _CONST, "app": _APP, "lam": _BINDER, "forallE": _BINDER,
                    "letE": _LET, "proj": _PROJ, "mdata": _MDATA}[ctor]
            ok = None not in self._fields(body, "ie." + ctor, spec).values()
        if self._sequential(index, self.exprs, "expression") and ok:
            self.exprs += 1

    def _decl_meta(self, body) -> None:
        if not self._exact(body, "meta", ("exporter", "lean", "format")):
            return
        if "exporter" in body:
            self._fields(body["exporter"], "meta.exporter", {"name": "str", "version": "str"})
        if "lean" in body:
            self._fields(body["lean"], "meta.lean", {"githash": "str", "version": "str"})
        if "format" in body:
            version = self._fields(body["format"], "meta.format", {"version": "str"})["version"]
            if version is not None:
                if _FORMAT_VERSION_RE.fullmatch(version):
                    self.format_version = version
                else:
                    self.err("unsupported_format_version",
                             f"format version {version[:32]!r} is not 3.x.y")

    def _unsafe(self, flagged, what: str) -> None:
        if flagged and not self.allow_unsafe:
            self.err("unsafe_declaration", f"{what} is unsafe or partial")

    def _decl_axiom(self, body) -> None:
        fields = self._fields(body, "axiom", _AXIOM)
        self._declare(fields["name"], "axiom")
        self._unsafe(fields["isUnsafe"], f"axiom {self._show(fields['name'])}")

    def _mutual_decl(self, kind: str, fields: dict) -> None:
        name, peers = fields["name"], fields["all"]
        self._declare(name, kind)
        if peers is None:
            return
        if not peers or (name is not None and name not in peers):
            self.err("decl_all_missing_self",
                     f"{kind} {self._show(name)}: `all` is empty or omits the declaration itself")
        if name is not None:
            self.mutual.setdefault(name, (kind, tuple(peers), self.line))

    def _decl_def_(self, body) -> None:
        fields = self._fields(body, "def", _DEF)
        self._mutual_decl("def", fields)
        self._unsafe(fields["safety"] not in (None, "safe"), f"def {self._show(fields['name'])}")

    def _decl_thm(self, body) -> None:
        self._mutual_decl("thm", self._fields(body, "thm", _THM))

    def _decl_opaque(self, body) -> None:
        fields = self._fields(body, "opaque", _OPAQUE)
        self._mutual_decl("opaque", fields)
        self._unsafe(fields["isUnsafe"], f"opaque {self._show(fields['name'])}")

    def _decl_quot(self, body) -> None:
        fields = self._fields(body, "quot", _QUOT)
        name, kind = fields["name"], fields["kind"]
        self._declare(name, "quot")
        if kind is None:
            return
        if kind in self.quot_kinds:
            self.err("duplicate_quot_kind", f"quot kind {kind!r} appears more than once")
        self.quot_kinds.add(kind)
        if name is not None and self._name_path(name) != _QUOT_NAMES[kind]:
            self.err("quot_name_mismatch",
                     f"quot kind {kind!r} must be named "
                     f"{'.'.join(v for _, v in _QUOT_NAMES[kind])}, not {self._show(name)}")
        # A checker that takes the stored universe parameters at face value and
        # one that rebuilds the quotient constants itself must not see different
        # arities.
        lps = fields["levelParams"]
        if lps is not None and len(lps) != _QUOT_LEVEL_PARAMS[kind]:
            self.err("quot_level_params_mismatch",
                     f"quot kind {kind!r} has {_QUOT_LEVEL_PARAMS[kind]} universe parameter(s), "
                     f"not {len(lps)}")

    def _objects(self, body: dict, key: str, spec: dict) -> list[dict]:
        value = body.get(key, _MISSING)
        if value is _MISSING:
            return []
        if type(value) is not list:
            self.err("wrong_type", f"inductive.{key}: expected an array")
            return []
        return [self._fields(item, f"inductive.{key}[{i}]", spec) for i, item in enumerate(value)]

    def _decl_inductive(self, body) -> None:
        if not self._exact(body, "inductive", ("types", "ctors", "recs")):
            return
        types = self._objects(body, "types", _IND_TYPE)
        ctors = self._objects(body, "ctors", _IND_CTOR)
        recs = self._objects(body, "recs", _IND_REC)
        for group, kind in ((types, "inductive"), (ctors, "constructor"), (recs, "recursor")):
            for item in group:
                self._declare(item["name"], kind)
        if not types:
            self.err("empty_inductive_types", "inductive block without types")
        if not recs:
            self.err("empty_inductive_recs", "inductive block without recursors")
        if not types:
            return
        first = types[0]
        block = [t["name"] for t in types]
        block_known = None not in block and len(set(block)) == len(block)
        label = self._show(first["name"])

        # Block-level metadata: one mutual block, one set of kernel flags.
        for t in types:
            if t["all"] is not None:
                if block_known:
                    if t["all"] != block:
                        self.err("inductive_all_mismatch",
                                 f"{self._show(t['name'])}: `all` differs from the block's types in block order")
                elif not t["all"] or (t["name"] is not None and t["name"] not in t["all"]):
                    self.err("inductive_all_mismatch",
                             f"{self._show(t['name'])}: `all` is empty or omits the type itself")
            for field in ("levelParams", "numParams", "numNested", "isRec", "isReflexive"):
                if None not in (t[field], first[field]) and t[field] != first[field]:
                    self.err("mutual_field_mismatch",
                             f"{self._show(t['name'])}: {field} differs from {label}")
            if t["isRec"] is False and (t["isReflexive"] or (t["numNested"] or 0) > 0):
                self.err("nested_or_reflexive_not_rec",
                         f"{self._show(t['name'])}: nested or reflexive type with isRec = false")
        flags = [item["isUnsafe"] for item in types + ctors + recs if item["isUnsafe"] is not None]
        self._unsafe(any(flags), f"inductive block {label}")
        if any(flags) and not all(flags):
            self.err("inductive_safety_mismatch",
                     f"inductive block {label} mixes safe and unsafe types, constructors or recursors")

        # Constructors: each belongs to exactly one type, at its claimed index.
        ctor_by_name = {}
        for c in ctors:
            if c["name"] is not None:
                ctor_by_name.setdefault(c["name"], c)
        claimed: set[int] = set()
        ctor_lists_known = all(t["ctors"] is not None for t in types)
        total_ctors = sum(len(t["ctors"] or ()) for t in types)
        for t in types:
            for idx, cname in enumerate(t["ctors"] or ()):
                c = ctor_by_name.get(cname)
                if c is None:
                    self.err("missing_constructor",
                             f"{self._show(t['name'])} lists {self._show(cname)} without a constructor record")
                    continue
                if cname in claimed:
                    self.err("constructor_claimed_twice", f"{self._show(cname)} is listed by two types")
                claimed.add(cname)
                if None not in (c["induct"], t["name"]) and c["induct"] != t["name"]:
                    self.err("constructor_induct_mismatch",
                             f"{self._show(cname)}: induct is not {self._show(t['name'])}")
                if c["cidx"] is not None and c["cidx"] != idx:
                    self.err("constructor_cidx_mismatch",
                             f"{self._show(cname)}: cidx {c['cidx']} is not its position {idx}")
                if None not in (c["numParams"], t["numParams"]) and c["numParams"] != t["numParams"]:
                    self.err("constructor_num_params_mismatch",
                             f"{self._show(cname)}: numParams differs from its type")
                if None not in (c["levelParams"], t["levelParams"]) and c["levelParams"] != t["levelParams"]:
                    self.err("constructor_level_params_mismatch",
                             f"{self._show(cname)}: levelParams differ from its type")
        for c in ctors:
            if c["name"] is not None and c["name"] not in claimed:
                self.err("orphan_constructor", f"{self._show(c['name'])} is listed by no type of the block")

        # Recursors: `<T>.rec` per type plus `<first>.rec_k` per nested type.
        nested = first["numNested"]
        if recs and nested is not None and len(recs) != len(types) + nested:
            self.err("rec_count_mismatch",
                     f"inductive block {label}: {len(recs)} recursors for {len(types)} types "
                     f"and numNested = {nested}")
        type_by_name = {t["name"]: t for t in types if t["name"] is not None}
        expected_minors = next((r["numMinors"] for r in recs if r["numMinors"] is not None), None)
        seen_roles: set = set()
        for r in recs:
            rname, role = r["name"], None
            shown = self._show(rname)
            if rname is not None:
                pre, comp = self.name_pre[rname], self.name_comp[rname]
                aux = _AUX_REC_RE.fullmatch(comp[1]) if comp[0] == "s" else None
                if comp == ("s", "rec") and pre in type_by_name:
                    role = ("primary", pre)
                elif aux and block_known and pre == block[0] and nested is not None \
                        and 1 <= int(aux.group(1)) <= nested:
                    role = ("aux", int(aux.group(1)))
                else:
                    self.err("bad_recursor_name",
                             f"{shown} is neither <T>.rec for a type of the block nor "
                             f"<first>.rec_k with 1 <= k <= numNested")
                if role is not None and role in seen_roles:
                    self.err("duplicate_recursor", f"{shown}: recursor appears twice")
                seen_roles.add(role)
            if r["all"] is not None:
                if block_known:
                    if r["all"] != block:
                        self.err("recursor_all_mismatch", f"{shown}: `all` differs from the block's types")
                elif not r["all"]:
                    self.err("recursor_all_mismatch", f"{shown}: `all` is empty")
            lps, block_lps = r["levelParams"], first["levelParams"]
            if None not in (lps, block_lps) and lps != block_lps and lps[1:] != block_lps:
                self.err("recursor_level_params_mismatch",
                         f"{shown}: levelParams are neither the block's nor one motive universe plus the block's")
            if None not in (r["numParams"], first["numParams"]) and r["numParams"] != first["numParams"]:
                self.err("recursor_num_params_mismatch", f"{shown}: numParams differs from the block")
            if None not in (r["numMotives"], nested) and r["numMotives"] != len(types) + nested:
                self.err("recursor_num_motives_mismatch",
                         f"{shown}: numMotives is not len(types) + numNested")
            if None not in (r["numMinors"], nested) and ctor_lists_known and (
                    r["numMinors"] != total_ctors if nested == 0 else r["numMinors"] < total_ctors):
                self.err("recursor_num_minors_mismatch",
                         f"{shown}: numMinors {r['numMinors']} does not cover the block's "
                         f"{total_ctors} constructors")
            if expected_minors is not None and r["numMinors"] is not None and r["numMinors"] != expected_minors:
                self.err("recursor_num_minors_mismatch",
                         f"{shown}: numMinors {r['numMinors']} differs from other recursors in the block")
            rules = r["rules"]
            if rules is not None and r["numMinors"] is not None and len(rules) > r["numMinors"]:
                self.err("recursor_num_minors_mismatch",
                         f"{shown}: {len(rules)} reduction rules exceed numMinors {r['numMinors']}")
            rule_ctors = None if rules is None else [rule["ctor"] for rule in rules]
            if role is not None and role[0] == "primary":
                parent = type_by_name[role[1]]
                if None not in (r["numIndices"], parent["numIndices"]) \
                        and r["numIndices"] != parent["numIndices"]:
                    self.err("recursor_num_indices_mismatch", f"{shown}: numIndices differs from its type")
                if rule_ctors is not None and parent["ctors"] is not None:
                    if rule_ctors != parent["ctors"]:
                        self.err("recursor_rules_mismatch",
                                 f"{shown}: rules are not one per constructor in constructor order")
                    else:
                        for rule in rules:
                            c = ctor_by_name.get(rule["ctor"])
                            if c is not None and None not in (rule["nfields"], c["numFields"]) \
                                    and rule["nfields"] != c["numFields"]:
                                self.err("recursor_rule_nfields_mismatch",
                                         f"{shown}: rule for {self._show(rule['ctor'])} has the wrong nfields")
            elif rule_ctors is not None and None not in rule_ctors \
                    and len(set(rule_ctors)) != len(rule_ctors):
                self.err("duplicate_rule_constructor", f"{shown}: two rules for one constructor")
            if r["k"]:
                only = ctor_by_name.get(first["ctors"][0]) if first["ctors"] and len(first["ctors"]) == 1 else None
                if (len(types) != 1 or nested != 0 or first["isRec"] is True
                        or only is None or only["numFields"] != 0):
                    self.err("invalid_k_flag",
                             f"{shown}: k requires a single non-nested, non-recursive type with one field-less constructor")
        for t in types:
            if t["name"] is not None and recs and ("primary", t["name"]) not in seen_roles:
                self.err("missing_primary_recursor", f"{self._show(t['name'])} has no <T>.rec in the block")

    def finish(self) -> None:
        if self.records == 0:
            return
        # Lean allows `def` (e.g. a `Prop`-valued def/instance) and `thm` in one
        # mutual block; `opaque` only pairs with `opaque`.
        mutual_compat = {
            "def": frozenset({"def", "thm"}),
            "thm": frozenset({"def", "thm"}),
            "opaque": frozenset({"opaque"}),
        }
        for name, (kind, peers, line) in self.mutual.items():
            for peer in peers:
                if peer == name:
                    continue
                if peer in self.mutual:
                    peer_kind, peer_all, _ = self.mutual[peer]
                    if peer_kind not in mutual_compat[kind]:
                        self.err("decl_all_kind_mismatch",
                                 f"{kind} {self._show(name)}: mutual peer {self._show(peer)} is a {peer_kind}",
                                 line)
                    elif peer_all != peers:
                        self.err("decl_all_peer_mismatch",
                                 f"{kind} {self._show(name)}: mutual peer {self._show(peer)} "
                                 f"has a different `all`", line)
                elif peer in self.decls and self.decls[peer][0] not in mutual_compat[kind]:
                    self.err("decl_all_kind_mismatch",
                             f"{kind} {self._show(name)}: mutual peer {self._show(peer)} "
                             f"is a {self.decls[peer][0]}", line)
                # A peer absent from the stream is a partial export.

    def result(self, digest: str, size: int) -> dict:
        return {
            "ok": self.error_count == 0,
            "errorCount": self.error_count,
            "errors": self.errors,
            "sha256": digest,
            "bytes": size,
            "records": self.records,
            "names": len(self.name_pre) - 1,
            "levels": self.levels - 1,
            "exprs": self.exprs,
            "declarations": len(self.decls),
            "formatVersion": self.format_version,
            "allowUnsafe": self.allow_unsafe,
        }


def validate_ndjson_bytes(data, *, allow_unsafe: bool = False) -> dict:
    """Validate the raw bytes of a `lean4export` 3.x NDJSON export.

    Returns `{"ok", "errorCount", "errors": [{"line", "code", "message"}],
    "sha256", ...}`; line 0 marks a whole-file error. Raw bytes are judged
    first and records are split on LF bytes only: `str.splitlines()` also
    splits on U+2028, U+2029 and U+0085, which are legal inside JSON strings.
    """
    if not isinstance(data, (bytes, bytearray, memoryview)):
        raise TypeError("validate_ndjson_bytes expects bytes")
    data = bytes(data)
    validator = _ExportValidator(bool(allow_unsafe))
    whole = []
    if not data:
        whole.append(("empty_export", "empty export"))
    if data.startswith(b"\xef\xbb\xbf"):
        whole.append(("utf8_bom", "UTF-8 byte order mark"))
    if b"\x00" in data:
        whole.append(("nul_byte", "NUL byte"))
    if b"\r" in data:
        whole.append(("carriage_return", "carriage return"))
    if _ENCODED_SURROGATE_RE.search(data):
        whole.append(("utf8_encoded_surrogate", "UTF-8-encoded surrogate (ED A0..BF xx, including CESU-8 pairs)"))
    if data and not data.endswith(b"\n"):
        whole.append(("missing_trailing_newline", "final record is not LF-terminated"))
    for code, message in whole:
        validator.err(code, message, 0)
    if not whole:
        lines = data.split(b"\n")
        lines.pop()  # The empty tail after the final LF.
        for raw in lines:
            validator.feed(raw)
            if validator.error_count >= MAX_COUNTED_ERRORS:
                break
        validator.finish()
    return validator.result(hashlib.sha256(data).hexdigest(), len(data))


# --------------------------------------------------------------------------
# Canonical files and pinned descriptors
# --------------------------------------------------------------------------

def verify_canonical_regular_file(path) -> os.stat_result:
    """`lstat` every component of an absolute, normalized path.

    No component may be a symlink and the last one must be a regular file.
    Nothing is opened, so a FIFO at any position cannot block the caller.
    """
    if not isinstance(path, str) or not path or "\x00" in path:
        raise QuorumError("non_canonical_path", f"not a path string: {path!r}")
    if not path.startswith("/") or path.startswith("//") or os.path.normpath(path) != path:
        raise QuorumError("non_canonical_path", f"path is not absolute and normalized: {path}")
    parts = path.split("/")[1:]
    current, st = "", None
    for position, part in enumerate(parts):
        current += "/" + part
        try:
            st = os.lstat(current)
        except OSError as error:
            raise QuorumError("path_not_found", f"cannot inspect {current}: {error.strerror}") from error
        if stat.S_ISLNK(st.st_mode):
            raise QuorumError("symlink_component", f"symlink in path: {current}")
        if position < len(parts) - 1 and not stat.S_ISDIR(st.st_mode):
            raise QuorumError("non_directory_component", f"not a directory: {current}")
    if st is None or not stat.S_ISREG(st.st_mode):
        raise QuorumError("not_regular_file", f"not a regular file: {path}")
    return st


def verify_canonical_binary(path) -> os.stat_result:
    """A canonical regular file (see above) with an execute bit."""
    st = verify_canonical_regular_file(path)
    if not st.st_mode & 0o111:
        raise QuorumError("not_executable", f"no execute permission: {path}")
    return st


def _open_pinned(path: str, *, binary: bool) -> tuple[int, os.stat_result]:
    """Open a canonical regular file once; the descriptor pins that inode.

    The type is checked before `open(2)`, and `O_NONBLOCK` keeps even a file
    swapped for a FIFO in between from blocking it.
    """
    before = verify_canonical_binary(path) if binary else verify_canonical_regular_file(path)
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except OSError as error:
        raise QuorumError("cannot_open", f"cannot open {path}: {error.strerror}") from error
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode) or (st.st_dev, st.st_ino) != (before.st_dev, before.st_ino):
            raise QuorumError("file_changed_during_open", f"file changed while opening: {path}")
    except BaseException:
        os.close(fd)
        raise
    return fd, st


def _sha256_fd(fd: int) -> str:
    digest, offset = hashlib.sha256(), 0
    while True:
        chunk = os.pread(fd, 1 << 20, offset)
        if not chunk:
            return digest.hexdigest()
        digest.update(chunk)
        offset += len(chunk)


def _read_all(fd: int, limit: int) -> bytes:
    chunks, total = [], 0
    while True:
        chunk = os.pread(fd, 1 << 20, total)
        if not chunk:
            return b"".join(chunks)
        chunks.append(chunk)
        total += len(chunk)
        if total > limit:
            raise QuorumError("export_too_large", f"export exceeds {limit} bytes")


def _write_all(fd: int, data: bytes) -> None:
    view = memoryview(data)
    while view:
        view = view[os.write(fd, view):]


def _read_export(path) -> bytes:
    fd, st = _open_pinned(path, binary=False)
    try:
        if st.st_size > MAX_EXPORT_BYTES:
            raise QuorumError("export_too_large", f"export exceeds {MAX_EXPORT_BYTES} bytes")
        return _read_all(fd, MAX_EXPORT_BYTES)
    finally:
        os.close(fd)


def validate_ndjson_file(path, *, allow_unsafe: bool = False) -> dict:
    """`validate_ndjson_bytes` on a canonical regular file."""
    try:
        data = _read_export(path)
    except QuorumError as error:
        validator = _ExportValidator(bool(allow_unsafe))
        validator.err(error.code, str(error), 0)
        return validator.result("", 0)
    return validate_ndjson_bytes(data, allow_unsafe=allow_unsafe)


# --------------------------------------------------------------------------
# Layer 3: `lean4#16909` diagnostic classifier
# --------------------------------------------------------------------------

_PRIVATE_PROOF_RE = re.compile(
    r"_private\.([^\s.`'\"()\[\]{},;:]{1,128}(?:\.[^\s.`'\"()\[\]{},;:]{1,128}){0,31}?)"
    r"\.0\.([^\s`'\"()\[\]{},;:]{0,512}?_proof_[0-9]{1,9})")


def classify_omega_comparator_divergence(text) -> dict | None:
    """Recognize the cross-module `by omega` divergence of `lean4#16909`.

    A proof found by `omega` is stored under a private name that embeds the
    module that elaborated it, so two builds of one theorem can disagree on
    `_private.<ModA>.0.<decl>._proof_n` against `_private.<ModB>.0.<decl>._proof_n`.
    Returns a hint when `text` names such proofs under at least two different
    modules, and `None` otherwise (in particular when every name shares one
    module). The hint explains a rejection; it is never evidence for accepting.
    """
    if not isinstance(text, str):
        return None
    modules: dict[str, str] = {}
    for match in _PRIVATE_PROOF_RE.finditer(text[:2 * OUTPUT_CAP_BYTES]):
        modules.setdefault(match.group(1), match.group(0))
    if len(modules) < 2:
        return None
    return {
        "kind": "lean4#16909",
        "authoritative": False,
        "modules": sorted(modules)[:8],
        "examples": [modules[m][:200] for m in sorted(modules)[:2]],
        "summary": "private `_proof_` auxiliaries of different modules were compared; "
                   "a cross-module `by omega` proof-name divergence is a likely cause",
    }


# --------------------------------------------------------------------------
# Layer 2: contained multi-checker quorum
# --------------------------------------------------------------------------

_CLEAN_ENV = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LANG": "C"}
# After its supervisor is gone, a checker's output pipes are read this much
# longer before a still-open pipe counts as an escaped process holding it.
_PIPE_GRACE_SEC = 1.0
# Upper bound on the time a supervisor spends killing and reaping after its
# checker ended.
_SWEEP_BUDGET_SEC = 5.0

# Runs as `python3 -I -S -c`. It becomes a child subreaper, so every orphan of
# the checker is re-parented to it instead of escaping to init, and it drops
# `dumpable`, so the checker (same user) cannot reach the report pipe or the
# token through `/proc/<pid>`. The one-time token arrives on stdin, never in
# argv or the environment, and authenticates the single JSON report.
_SUPERVISOR_SOURCE = r'''
import ctypes, json, os, signal, subprocess, sys, time

def stat_of(pid):
    try:
        with open("/proc/%d/stat" % pid, "rb") as handle:
            raw = handle.read()
        rparen = raw.rfind(b")")
        if rparen < 0:
            return None
        fields = raw[rparen + 2:].split()
        state = fields[0].decode("ascii")
        # A thread-group leader that exited while other threads run on reads "Z",
        # but that process is alive: only one without live threads is a zombie.
        if state == "Z" and int(fields[17]) > 1:
            state = "L"
        return state, int(fields[1]), int(fields[2]), int(fields[3])
    except (OSError, IndexError, ValueError):
        return None

def live_targets(me, sid):
    table = {}
    for entry in os.listdir("/proc"):
        if entry.isdigit():
            info = stat_of(int(entry))
            if info is not None:
                table[int(entry)] = info
    children = {}
    for pid, info in table.items():
        children.setdefault(info[1], []).append(pid)
    found, pending = set(), list(children.get(me, []))
    while pending:
        pid = pending.pop()
        if pid not in found:
            found.add(pid)
            pending.extend(children.get(pid, []))
    if sid is not None:
        for pid, info in table.items():
            if pid != me and (info[2] == sid or info[3] == sid):
                found.add(pid)
    live = [pid for pid in found if table[pid][0] != "Z"]
    return live, len(live) != len(found)

def reap(tracked_pid):
    reaped_tracked = False
    while True:
        try:
            pid, _ = os.waitpid(-1, os.WNOHANG)
        except ChildProcessError:
            return reaped_tracked
        if pid == 0:
            return reaped_tracked
        if tracked_pid is not None and pid == tracked_pid:
            reaped_tracked = True

def sweep(me, sid, budget):
    killed, deadline = set(), time.monotonic() + budget
    while True:
        if reap(sid):
            sid = None
        live, has_zombies = live_targets(me, sid)
        if not live and not has_zombies:
            return len(killed), 0
        if time.monotonic() >= deadline:
            if not live:
                if reap(sid):
                    sid = None
                live, has_zombies = live_targets(me, sid)
                if not live and not has_zombies:
                    return len(killed), 0
            return len(killed), len(live) if live else 1
        for pid in live:
            try:
                os.kill(pid, signal.SIGKILL)
                killed.add(pid)
            except OSError:
                pass
        time.sleep(0.001 if not live else 0.01)

def main():
    token, _, body = sys.stdin.buffer.read(1 << 16).partition(b"\n")
    report = {"token": token.decode("ascii", "replace"), "exit_code": None, "signal": None,
              "timed_out": False, "leftover_processes": -1, "killed_processes": 0, "error": None}

    def emit():
        payload = memoryview(json.dumps(report, separators=(",", ":")).encode("ascii")[:4096])
        while payload:
            payload = payload[os.write(1, payload):]
        return 0

    try:
        spec = json.loads(body)
        # An ignored SIGCHLD survives `exec`. The kernel then discards the exit
        # status of every child, the checker's included. Resetting it here
        # also clears `SA_NOCLDWAIT`.
        signal.signal(signal.SIGCHLD, signal.SIG_DFL)
        prctl = ctypes.CDLL(None, use_errno=True).prctl
        prctl.argtypes = [ctypes.c_int] + [ctypes.c_ulong] * 4
        prctl.restype = ctypes.c_int
        PR_SET_DUMPABLE, PR_SET_CHILD_SUBREAPER = 4, 36
        if prctl(PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0) != 0 or prctl(PR_SET_DUMPABLE, 0, 0, 0, 0) != 0:
            raise OSError("prctl")
        if stat_of(os.getpid()) is None:
            raise OSError("procfs")
    except Exception:
        report["error"] = "checker_supervision_unavailable"
        return emit()
    out_fd, err_fd, bin_fd = spec["stdout_fd"], spec["stderr_fd"], spec["binary_fd"]
    try:
        child = subprocess.Popen(
            spec["argv"], cwd=spec["cwd"], env=spec["env"], stdin=subprocess.DEVNULL,
            stdout=out_fd, stderr=err_fd, pass_fds=(bin_fd,),
            start_new_session=True, close_fds=True)
    except OSError as error:
        report["error"] = "spawn_failed:" + (error.strerror or "error")
        report["leftover_processes"] = 0
        return emit()
    finally:
        os.close(out_fd)
        os.close(err_fd)
        os.close(bin_fd)
    # The checker is reaped with `waitpid` itself. `Popen.wait` reads a lost
    # exit status (`ECHILD`) as exit code 0, which is how a checker accepts.
    child_reaped, deadline, delay = False, time.monotonic() + spec["timeout"], 0.0005
    while True:
        try:
            pid, status = os.waitpid(child.pid, os.WNOHANG)
        except ChildProcessError:
            # Reaped elsewhere: its PID is no longer this checker's to signal.
            child_reaped = True
            child.returncode = -1
            report["error"] = "status_discarded"
            break
        if pid != 0:
            child_reaped = True
            code = child.returncode = os.waitstatus_to_exitcode(status)
            if code < 0:
                report["signal"] = -code
            else:
                report["exit_code"] = code
            break
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            report["timed_out"] = True
            break
        time.sleep(min(delay, remaining))
        delay = min(delay * 2, 0.05)
    report["killed_processes"], report["leftover_processes"] = sweep(
        os.getpid(), None if child_reaped else child.pid, spec["sweep"])
    return emit()

sys.exit(main())
'''


def _proc_stat(pid: int):
    """`(state, ppid, pgrp, session)` of a process, or `None`.

    The state is `"Z"` only for a process without live threads. A thread-group
    leader that exited while other threads run on reads `Z` in procfs although
    the process is alive and killable; it is reported as `"L"`.
    """
    try:
        with open(f"/proc/{pid}/stat", "rb") as handle:
            raw = handle.read()
        rparen = raw.rfind(b")")
        if rparen < 0:
            return None
        fields = raw[rparen + 2:].split()
        state = fields[0].decode("ascii")
        if state == "Z" and int(fields[17]) > 1:
            state = "L"
        return state, int(fields[1]), int(fields[2]), int(fields[3])
    except (OSError, IndexError, ValueError):
        return None


def _proc_table() -> dict[int, tuple]:
    table = {}
    try:
        entries = os.listdir("/proc")
    except OSError:
        return table
    for entry in entries:
        if entry.isdigit():
            info = _proc_stat(int(entry))
            if info is not None:
                table[int(entry)] = info
    return table


def _kill_process_tree(root_pid: int, rounds: int = 500) -> None:
    """Kill every descendant of `root_pid`, their process groups and sessions,
    and only then `root_pid` itself.

    The order matters when the root is a stopped or hung supervisor: its
    children are only discoverable as its descendants while it is alive.
    """
    own_pid = os.getpid()
    protected_groups = {0, 1, os.getpgrp(), os.getsid(0)}
    for _ in range(rounds):
        table = _proc_table()
        children: dict[int, list[int]] = {}
        for pid, info in table.items():
            children.setdefault(info[1], []).append(pid)
        descendants, pending = set(), list(children.get(root_pid, []))
        while pending:
            pid = pending.pop()
            if pid not in descendants:
                descendants.add(pid)
                pending.extend(children.get(pid, []))
        groups = ({root_pid} | {g for pid in descendants for g in table[pid][2:4]}) - protected_groups
        targets = [pid for pid, info in table.items()
                   if pid not in (own_pid, root_pid, 1) and info[0] != "Z"
                   and (pid in descendants or info[2] in groups or info[3] in groups)]
        if not targets:
            break
        for pid in targets:
            with contextlib.suppress(OSError):
                os.kill(pid, signal.SIGKILL)
        time.sleep(0.01)
    with contextlib.suppress(OSError):
        os.kill(root_pid, signal.SIGKILL)


def _kill_pinned(pid: int, pidfd: int | None, pidfd_send) -> bool:
    """SIGKILL the process `pid`, through `pidfd` where one pins it; whether
    a signal was sent.

    A process that exited is never signalled by its number, which may name
    another process by then. A descriptor that cannot signal (under a seccomp
    filter, say) still shows whether its process exited: until it has, that
    number is this process and no other.
    """
    if pidfd is None:
        with contextlib.suppress(OSError):
            os.kill(pid, signal.SIGKILL)
            return True
        return False
    try:
        pidfd_send(pidfd, signal.SIGKILL)
        return True
    except ProcessLookupError:
        return False
    except OSError:
        pass
    try:
        poller = select.poll()
        poller.register(pidfd, select.POLLIN)
        if poller.poll(0):
            return False
        os.kill(pid, signal.SIGKILL)
        return True
    except (OSError, AttributeError):  # `AttributeError`: no `select.poll`.
        return False


def _kill_by_cwd(work_dir: str) -> int:
    """Best effort after a supervisor died: kill processes with a thread still
    running in (or under) the checker's private working directory. A checker
    that left it (or made itself non-dumpable) is not found, which is why the
    quorum aborts instead of trusting this sweep."""
    killed = 0
    prefix = work_dir + "/"
    deleted = work_dir + " (deleted)"
    pidfd_open = getattr(os, "pidfd_open", None)
    pidfd_send = getattr(signal, "pidfd_send_signal", None)
    for pid, info in _proc_table().items():
        if pid in (os.getpid(), 1) or info[0] == "Z":
            continue
        # Pin the process before anything is read about it. Whatever the
        # number `pid` names by the time a working directory matches, the
        # signal goes to the process pinned here or to none.
        pidfd = None
        if pidfd_open is not None and pidfd_send is not None:
            try:
                pidfd = pidfd_open(pid)
            except OSError as error:
                # Gone, or the number now names a thread of another process.
                if error.errno in (errno.ESRCH, errno.EINVAL):
                    continue
                # No descriptor to be had (a kernel before 5.3, a seccomp
                # filter, the descriptor limit). The process is signalled by
                # number below, where a PID reused between the `readlink` and
                # the signal cannot be excluded.
        try:
            # Thread by thread: a thread-group leader that exited has no `cwd`
            # of its own while the other threads of the process run on.
            try:
                tasks = os.listdir(f"/proc/{pid}/task")
            except OSError:
                continue
            for tid in tasks:
                try:
                    cwd = os.readlink(f"/proc/{pid}/task/{tid}/cwd")
                except OSError:
                    continue
                if cwd == work_dir or cwd.startswith(prefix) or cwd == deleted:
                    killed += _kill_pinned(pid, pidfd, pidfd_send)
                    break
        finally:
            if pidfd is not None:
                with contextlib.suppress(OSError):
                    os.close(pidfd)
    return killed


class _Stream:
    def __init__(self, fd: int, cap: int):
        self.fd, self.cap, self.data, self.truncated = fd, cap, bytearray(), False


def _poll_child(proc: subprocess.Popen) -> str:
    """Non-blocking reap of `proc` that never turns `ECHILD` into exit code 0.

    Returns `"running"`, `"exited"` (with `proc.returncode` set to the real
    status), or `"status_lost"` when `ECHILD` shows the child was auto-reaped
    or reaped externally (for example under `SA_NOCLDWAIT` or a custom
    `SIGCHLD` reaper). In `"status_lost"`, `proc.returncode` is set to `-1` so
    neither `Popen.__del__` nor tree-kill touches the potentially reused PID.
    """
    if proc.returncode is not None:
        return "exited"
    try:
        pid, status = os.waitpid(proc.pid, os.WNOHANG)
    except ChildProcessError:
        proc.returncode = -1
        return "status_lost"
    if pid == 0:
        return "running"
    proc.returncode = os.waitstatus_to_exitcode(status)
    return "exited"


def _drain(proc: subprocess.Popen, streams: dict[str, _Stream], hard_deadline: float) -> str | None:
    """Read every pipe to EOF on this thread, keeping at most `cap` bytes of
    each (the rest is read and dropped so that no writer ever blocks).
    Returns `None`, `"hard_deadline"`, `"pipes_held_open"`, or `"status_lost"`."""
    with selectors.DefaultSelector() as selector:
        for name, stream in streams.items():
            os.set_blocking(stream.fd, False)
            selector.register(stream.fd, selectors.EVENT_READ, name)
        exited_at = None
        while selector.get_map():
            now = time.monotonic()
            if now >= hard_deadline:
                return "hard_deadline"
            state = _poll_child(proc)
            if state == "status_lost":
                return "status_lost"
            if state == "exited":
                exited_at = now if exited_at is None else exited_at
                if now - exited_at > _PIPE_GRACE_SEC:
                    return "pipes_held_open"
            for key, _ in selector.select(timeout=min(0.05, hard_deadline - now)):
                try:
                    chunk = os.read(key.fd, 65536)
                except BlockingIOError:
                    continue
                except OSError:
                    chunk = b""
                if not chunk:
                    selector.unregister(key.fd)
                    continue
                stream = streams[key.data]
                room = stream.cap - len(stream.data)
                stream.data += chunk[:max(room, 0)]
                stream.truncated = stream.truncated or len(chunk) > room
    return None


def _run_supervised(binary_fd: int, args: list[str], work_dir: str, timeout_sec: float,
                    grace_sec: float) -> dict:
    """Run one checker from its pinned descriptor under the supervisor.

    Returns `{"errors", "exitCode", "signal", "timedOut", "killedProcesses",
    "stdout", "stderr", "outputTruncated"}`; an error starting with
    `checker_supervisor_failed:` means the process tree may not be contained.
    """
    result = {"errors": [], "exitCode": None, "signal": None, "timedOut": False,
              "killedProcesses": 0, "stdout": "", "stderr": "", "outputTruncated": False}
    token = secrets.token_hex(32)
    pipes: dict[str, tuple[int, int]] = {}
    try:
        for name in ("report", "stdout", "stderr", "supervisor"):
            pipes[name] = os.pipe()
    except OSError as error:
        for rfd, wfd in pipes.values():
            with contextlib.suppress(OSError):
                os.close(rfd)
            with contextlib.suppress(OSError):
                os.close(wfd)
        result["errors"].append(f"checker_supervision_unavailable:{error.strerror or 'pipe'}")
        return result
    read_fds = {name: pair[0] for name, pair in pipes.items()}
    write_fds = {name: pair[1] for name, pair in pipes.items()}
    # The supervisor gets `timeout_sec` for the checker plus half of the grace
    # period to kill and reap; past the whole grace period it counts as hung.
    spec = {"argv": [f"/proc/self/fd/{binary_fd}", *args], "cwd": work_dir, "env": _CLEAN_ENV,
            "stdout_fd": write_fds["stdout"], "stderr_fd": write_fds["stderr"],
            "binary_fd": binary_fd, "timeout": timeout_sec,
            "sweep": min(_SWEEP_BUDGET_SEC, grace_sec / 2)}
    hard_deadline = time.monotonic() + timeout_sec + grace_sec
    proc = None
    try:
        try:
            proc = subprocess.Popen(
                [sys.executable, "-I", "-S", "-c", _SUPERVISOR_SOURCE], stdin=subprocess.PIPE,
                stdout=write_fds["report"], stderr=write_fds["supervisor"],
                pass_fds=(binary_fd, write_fds["stdout"], write_fds["stderr"]),
                close_fds=True, start_new_session=True, env=_CLEAN_ENV, cwd="/")
        except OSError as error:
            result["errors"].append(f"checker_supervision_unavailable:{error.strerror or 'spawn'}")
            return result
        finally:
            for fd in write_fds.values():
                os.close(fd)
        with contextlib.suppress(OSError):
            proc.stdin.write(token.encode("ascii") + b"\n" + json.dumps(spec).encode("ascii"))
        with contextlib.suppress(OSError):
            proc.stdin.close()
        streams = {
            "report": _Stream(read_fds["report"], SUPERVISOR_REPORT_CAP_BYTES),
            "stdout": _Stream(read_fds["stdout"], OUTPUT_CAP_BYTES),
            "stderr": _Stream(read_fds["stderr"], OUTPUT_CAP_BYTES),
            "supervisor": _Stream(read_fds["supervisor"], SUPERVISOR_REPORT_CAP_BYTES),
        }
        failure = _drain(proc, streams, hard_deadline)
        if failure is None:
            wait_until = max(hard_deadline, time.monotonic() + 0.1)
            delay = 0.0005
            while True:
                state = _poll_child(proc)
                if state == "exited":
                    break
                if state == "status_lost":
                    failure = "status_lost"
                    break
                remaining = wait_until - time.monotonic()
                if remaining <= 0:
                    failure = "hard_deadline"
                    break
                time.sleep(min(delay, remaining))
                delay = min(delay * 2, 0.02)
        if failure == "hard_deadline":
            # `_poll_child` reaps without blocking. Once the supervisor has been
            # reaped (or its status was lost to `ECHILD`), its PID (and, after a
            # `setsid`, the process group and session of that number) may belong
            # to an unrelated process: nothing is signalled by that number any
            # more. Always follow with a working-directory sweep too, in case
            # the supervisor died (zombie) right before the tree kill so its
            # session-separated checker had already reparented away from
            # `proc.pid`.
            if _poll_child(proc) == "running":
                _kill_process_tree(proc.pid)
            _kill_by_cwd(work_dir)
            result["errors"].append("checker_supervisor_failed:hard_deadline_exceeded")
        elif failure == "pipes_held_open":
            _kill_by_cwd(work_dir)
            result["errors"].append("checker_supervisor_failed:output_pipes_held_open")
        elif failure == "status_lost":
            _kill_by_cwd(work_dir)
            result["errors"].append("checker_supervisor_failed:child_status_discarded")
        if proc.returncode is None:
            try:
                _, status = os.waitpid(proc.pid, 0)
                proc.returncode = os.waitstatus_to_exitcode(status)
            except ChildProcessError:
                proc.returncode = -1
                if failure is None:
                    failure = "status_lost"
                    _kill_by_cwd(work_dir)
                    result["errors"].append("checker_supervisor_failed:child_status_discarded")
        result["stdout"] = bytes(streams["stdout"].data).decode("utf-8", "replace")
        result["stderr"] = bytes(streams["stderr"].data).decode("utf-8", "replace")
        result["outputTruncated"] = streams["stdout"].truncated or streams["stderr"].truncated
        if failure is not None:
            return result
        report = None
        if not streams["report"].truncated:
            with contextlib.suppress(ValueError, _Reject):
                report = json.loads(bytes(streams["report"].data).decode("ascii"),
                                    object_pairs_hook=_strict_object, parse_constant=_reject_constant)
        keys = {"token", "exit_code", "signal", "timed_out", "leftover_processes",
                "killed_processes", "error"}
        status_consistent = (
            type(report) is dict
            and (report.get("error") is not None
                 or report.get("timed_out") is True
                 or (report.get("exit_code") is None) != (report.get("signal") is None))
        )
        if (proc.returncode != 0 or type(report) is not dict or set(report) != keys
                or type(report["token"]) is not str
                or not hmac.compare_digest(report["token"], token)
                or type(report["timed_out"]) is not bool
                or type(report["leftover_processes"]) is not int
                or type(report["killed_processes"]) is not int or report["killed_processes"] < 0
                or not (report["error"] is None or type(report["error"]) is str)
                or any(not (report[k] is None or type(report[k]) is int) for k in ("exit_code", "signal"))
                or not status_consistent):
            _kill_by_cwd(work_dir)
            result["errors"].append(
                f"checker_supervisor_failed:no_authenticated_report(exit={proc.returncode})")
            return result
        if report["error"] == "checker_supervision_unavailable":
            result["errors"].append("checker_supervision_unavailable")
            return result
        if report["error"] == "status_discarded":
            # The supervisor lost its checker's exit status: whatever reaped
            # the checker was not the supervisor, so nothing it reports about
            # that process tree is relied on.
            _kill_by_cwd(work_dir)
            result["errors"].append("checker_supervisor_failed:checker_status_discarded")
            return result
        if report["error"] is not None:
            result["errors"].append("checker_" + report["error"][:200])
            return result
        result["killedProcesses"] = report["killed_processes"]
        result["exitCode"], result["signal"] = report["exit_code"], report["signal"]
        result["timedOut"] = report["timed_out"]
        if report["leftover_processes"] != 0:
            result["errors"].append(
                f"checker_supervisor_failed:leftover_processes={report['leftover_processes']}")
        elif report["timed_out"]:
            result["errors"].append("checker_timed_out")
        return result
    finally:
        if proc is not None and _poll_child(proc) == "running":
            _kill_process_tree(proc.pid)
            try:
                _, status = os.waitpid(proc.pid, 0)
                proc.returncode = os.waitstatus_to_exitcode(status)
            except ChildProcessError:
                proc.returncode = -1
        for fd in read_fds.values():
            os.close(fd)


def _make_removable(root: str) -> None:
    """Give the owner back `rwx` on every directory under `root` so that a
    read-only snapshot can be deleted. No symlink is followed, `root` included:
    `chmod` and `os.walk` both follow a symlinked root, and a checker may have
    put one where its directory was."""
    if os.path.islink(root):
        return
    with contextlib.suppress(OSError):
        os.chmod(root, 0o700)
    for directory, names, _files in os.walk(root, followlinks=False):
        for name in names:
            path = os.path.join(directory, name)
            with contextlib.suppress(OSError):
                if not os.path.islink(path):
                    os.chmod(path, 0o700)


def _open_dir_removable(name: str, dir_fd: int | None = None) -> int | None:
    """Open the directory `name`, never a symlink, and give its owner `rwx`
    back; `None` when it is not a directory that can be opened.

    A `chmod 0000` directory cannot be opened for reading. It is reached through
    an `O_PATH` descriptor, which needs no permission on the directory itself,
    and both the `chmod` and the reopening go through that descriptor: a symlink
    swapped in under `name` in the meantime is never followed.
    """
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_NONBLOCK
    try:
        try:
            fd = os.open(name, flags, dir_fd=dir_fd)
        except PermissionError:
            path_fd = os.open(name, os.O_PATH | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=dir_fd)
            try:
                os.chmod(f"/proc/self/fd/{path_fd}", 0o700)
                fd = os.open(f"/proc/self/fd/{path_fd}", os.O_RDONLY | os.O_DIRECTORY | os.O_NONBLOCK)
            finally:
                os.close(path_fd)
        try:
            os.fchmod(fd, 0o700)
        except OSError:
            os.close(fd)
            raise
    except (OSError, AttributeError):  # `AttributeError`: a platform without `O_PATH`.
        return None
    return fd


def _empty_directory(fd: int) -> bool:
    """Remove everything below the directory open as `fd`, and close `fd`.
    Whether the traversal ran to its end.

    Every step is relative to a descriptor: `unlink` and `rmdir` never follow a
    symlink and no path grows towards `PATH_MAX`. Only the directory being
    emptied is held open, so a tree deeper than `RLIMIT_NOFILE` is removed as
    well; the way back up is `..`, accepted only when it is the directory the
    traversal came down from.
    """
    # Per level above `fd`: (identity of that directory, name of the way down,
    # names left in it).
    trail: list[tuple[tuple[int, int], str, list[str]]] = []
    try:
        here = os.fstat(fd)
        here_id, names = (here.st_dev, here.st_ino), os.listdir(fd)
        while True:
            if names:
                name = names.pop()
                try:
                    is_dir = stat.S_ISDIR(os.lstat(name, dir_fd=fd).st_mode)
                except OSError:
                    continue
                if not is_dir:
                    with contextlib.suppress(OSError):
                        os.unlink(name, dir_fd=fd)
                    continue
                child = _open_dir_removable(name, dir_fd=fd)
                if child is None:
                    # If `name` was swapped from a directory to a symlink or
                    # non-directory after `lstat`, unlink it descriptor-relative
                    # right away without following.
                    try:
                        if not stat.S_ISDIR(os.lstat(name, dir_fd=fd).st_mode):
                            with contextlib.suppress(OSError):
                                os.unlink(name, dir_fd=fd)
                    except OSError:
                        pass
                    continue
                try:
                    child_st, child_names = os.fstat(child), os.listdir(child)
                except OSError:
                    os.close(child)
                    continue
                trail.append((here_id, name, names))
                parent, fd = fd, child
                here_id, names = (child_st.st_dev, child_st.st_ino), child_names
                os.close(parent)
            elif trail:
                here_id, name, names = trail.pop()
                child, fd = fd, os.open("..", os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_NONBLOCK,
                                        dir_fd=fd)
                os.close(child)
                up = os.fstat(fd)
                if (up.st_dev, up.st_ino) != here_id:
                    # The tree was rearranged under the traversal: nothing is
                    # touched from wherever `..` now leads.
                    return False
                with contextlib.suppress(OSError):
                    os.rmdir(name, dir_fd=fd)
            else:
                return True
    except OSError:
        return False
    finally:
        with contextlib.suppress(OSError):
            os.close(fd)


_SUPPORTS_DIR_FD_CLEANUP = (
    {os.open, os.stat, os.unlink, os.rmdir} <= os.supports_dir_fd
    and os.listdir in os.supports_fd
    and hasattr(os, "O_PATH")
)
# Traversals of one tree before cleanup gives up on it. A second one is only
# ever needed for a tree that a process still alive rearranges or refills.
_CLEANUP_PASSES = 4


def _remove_tree(root: str) -> None:
    """Delete a temporary directory that a checker could reach. Whatever is
    found in its place that is not a directory (a symlink to a directory the
    user owns, say) is unlinked and never followed."""
    try:
        mode = os.lstat(root).st_mode
    except OSError:
        return
    if not stat.S_ISDIR(mode):
        with contextlib.suppress(OSError):
            os.unlink(root)
        return
    if _SUPPORTS_DIR_FD_CLEANUP and os.path.isdir("/proc/self/fd"):
        # Descriptor-relative only. A path-based `chmod` or `rmtree` would
        # follow whatever a checker swapped in, so there is no falling back
        # to one: a traversal that was cut short starts over from `root`.
        for _ in range(_CLEANUP_PASSES):
            root_fd = _open_dir_removable(root)
            if root_fd is None:
                # Not (or no longer) a directory that can be opened. A symlink
                # or other non-directory in its place is unlinked unfollowed.
                try:
                    if not stat.S_ISDIR(os.lstat(root).st_mode):
                        with contextlib.suppress(OSError):
                            os.unlink(root)
                except OSError:
                    pass
                return
            _empty_directory(root_fd)
            with contextlib.suppress(OSError):
                os.rmdir(root)
            if not os.path.lexists(root):
                return
        return
    _make_removable(root)
    shutil.rmtree(root, ignore_errors=True)


# `SA_NOCLDWAIT`, and the number of the Linux `rt_sigaction` system call on
# 64-bit x86 and Arm. The kernel is asked directly, so that the layout a libc
# gives its own `struct sigaction` does not matter. The kernel's is the
# handler, the `unsigned long` flags, the restorer, and the mask (8 bytes,
# which is the `sigsetsize` passed).
_SA_NOCLDWAIT = 0x2
_RT_SIGACTION_NRS = {"x86_64": 13, "aarch64": 134}
_RT_SIGACTION_NR = (
    _RT_SIGACTION_NRS.get(os.uname().machine)
    if sys.platform.startswith("linux") and sys.maxsize > 2 ** 32
    else None
)
_SIGACTION_KNOWN = _RT_SIGACTION_NR is not None


def _kernel_sigchld() -> tuple[int, int] | None:
    """`(handler, flags)` of SIGCHLD as `rt_sigaction(2)` reports them (handler
    0 is `SIG_DFL`, 1 is `SIG_IGN`), or `None` where that cannot be asked."""
    if _RT_SIGACTION_NR is None:
        return None
    try:
        import ctypes
        syscall = ctypes.CDLL(None, use_errno=True).syscall
        syscall.argtypes = [ctypes.c_long, ctypes.c_int, ctypes.c_void_p,
                            ctypes.c_void_p, ctypes.c_size_t]
        syscall.restype = ctypes.c_long
        # Kernel `struct sigaction` is 32 bytes; 64 bytes leaves margin.
        old = ctypes.create_string_buffer(64)
        if syscall(_RT_SIGACTION_NR, signal.SIGCHLD, None, old, 8) != 0:
            return None
        handler = int.from_bytes(old.raw[0:8], sys.byteorder)
        flags = int.from_bytes(old.raw[8:16], sys.byteorder)
        return handler, flags
    except Exception:  # No `syscall` in this libc, or no usable `ctypes`.
        return None


def _proc_sigchld() -> tuple[bool, bool] | None:
    """`(ignored, caught)` for SIGCHLD from the `SigIgn` and `SigCgt` masks
    of this thread's `/proc` status, or `None` where they cannot be read."""
    try:
        with open("/proc/thread-self/status", "rb") as handle:
            fields = dict(line.split(b":", 1) for line in handle.read().splitlines() if b":" in line)
        bit = 1 << (signal.SIGCHLD - 1)
        return bool(int(fields[b"SigIgn"], 16) & bit), bool(int(fields[b"SigCgt"], 16) & bit)
    except (OSError, KeyError, ValueError):
        return None


def _sigchld_problem() -> str | None:
    """Reason this process cannot reliably observe child exit statuses, or `None`.

    An ignored SIGCHLD, and `SA_NOCLDWAIT` under any handler, make the kernel
    discard child exit statuses; a handler may reap children before `waitpid`
    observes them. `signal.getsignal` only knows what Python installed or
    found at start-up, so the kernel is asked as well: C code (an extension
    module, `ctypes`) changes the disposition without Python noticing. On
    Linux a disposition that cannot be read, or on which `/proc` and
    `sigaction(2)` disagree, counts as a problem too.
    """
    sigchld = getattr(signal, "SIGCHLD", None)
    if sigchld is None:
        return None
    handler = signal.getsignal(sigchld)
    if handler == signal.SIG_IGN:
        return "sigchld_ignored"
    if handler != signal.SIG_DFL:
        return "sigchld_not_default"
    if not sys.platform.startswith("linux"):
        return None
    masks = _proc_sigchld()
    if masks is None:
        return "sigchld_unverifiable"
    ignored, caught = masks
    flags = 0
    if _SIGACTION_KNOWN:
        action = _kernel_sigchld()
        if action is None or (action[0] == 1) != ignored or (action[0] > 1) != caught:
            return "sigchld_unverifiable"
        flags = action[1]
    if ignored:
        return "sigchld_ignored"
    if caught:
        return "sigchld_not_default"
    if flags & _SA_NOCLDWAIT:
        return "sigchld_nocldwait"
    return None


def _dumpable(value: int | None = None) -> int | None:
    """The `dumpable` attribute of this process (`prctl(2)`), after setting it
    to `value` when one is given; `None` where that is unavailable or fails."""
    try:
        import ctypes
        prctl = ctypes.CDLL(None, use_errno=True).prctl
        prctl.argtypes = [ctypes.c_int] + [ctypes.c_ulong] * 4
        prctl.restype = ctypes.c_int
        pr_get_dumpable, pr_set_dumpable = 3, 4
        if value is not None and prctl(pr_set_dumpable, value, 0, 0, 0) != 0:
            return None
        current = prctl(pr_get_dumpable, 0, 0, 0, 0)
        return current if current >= 0 else None
    except Exception:  # No `prctl` in this libc, or no usable `ctypes`.
        return None


class _ReadOnlyDir:
    """A `0o500` temporary directory holding exactly one `0o400` file."""

    def __init__(self, prefix: str, filename: str, data: bytes):
        self.dir = os.path.realpath(tempfile.mkdtemp(prefix=prefix))
        self.path = os.path.join(self.dir, filename)
        self.filename = filename
        self.sha256 = hashlib.sha256(data).hexdigest()
        try:
            fd = os.open(self.path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
            try:
                _write_all(fd, data)
                os.fchmod(fd, 0o400)
                st = os.fstat(fd)
            finally:
                os.close(fd)
            os.chmod(self.dir, 0o500)
            dir_st = os.lstat(self.dir)
        except BaseException:
            self.close()
            raise
        self.file_id = (st.st_dev, st.st_ino)
        self.dir_id = (dir_st.st_dev, dir_st.st_ino)

    def problems(self) -> list[str]:
        """Symlink-free integrity check; empty when the directory is intact."""
        found = []
        try:
            dir_st = os.lstat(self.dir)
            if not stat.S_ISDIR(dir_st.st_mode) or (dir_st.st_dev, dir_st.st_ino) != self.dir_id:
                return ["directory_replaced"]
            if stat.S_IMODE(dir_st.st_mode) != 0o500:
                found.append(f"directory_mode={stat.S_IMODE(dir_st.st_mode):o}")
            file_st = os.lstat(self.path)
            if not stat.S_ISREG(file_st.st_mode) or (file_st.st_dev, file_st.st_ino) != self.file_id:
                return found + ["file_replaced"]
            if stat.S_IMODE(file_st.st_mode) != 0o400:
                found.append(f"file_mode={stat.S_IMODE(file_st.st_mode):o}")
            if file_st.st_nlink != 1:
                found.append(f"file_nlink={file_st.st_nlink}")
            # Reading needs the owner bits a checker may have cleared.
            if not found:
                if sorted(os.listdir(self.dir)) != [self.filename]:
                    found.append("directory_entries_changed")
                fd = os.open(self.path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
                try:
                    opened = os.fstat(fd)
                    if (opened.st_dev, opened.st_ino) != self.file_id or _sha256_fd(fd) != self.sha256:
                        found.append("file_content_changed")
                finally:
                    os.close(fd)
        except OSError as error:
            found.append(f"unreadable:{error.strerror}")
        return found

    def close(self) -> None:
        _remove_tree(self.dir)


class _PinnedBinary:
    """One roster entry: a descriptor opened once, its inode, digest and mode."""

    def __init__(self, name: str, kind: str, path: str, pinned_sha256: str):
        self.name, self.kind, self.path, self.pinned_sha256 = name, kind, path, pinned_sha256
        self.fd, st = _open_pinned(path, binary=True)
        self.file_id = (st.st_dev, st.st_ino)
        self.mode = stat.S_IMODE(st.st_mode)
        self.sha256 = _sha256_fd(self.fd)

    def changed(self) -> str | None:
        """Why the pinned inode or its canonical path no longer is what was verified, or `None`."""
        st = os.fstat(self.fd)
        if not stat.S_ISREG(st.st_mode):
            return "not_regular"
        if stat.S_IMODE(st.st_mode) != self.mode or not st.st_mode & 0o111:
            return f"mode={stat.S_IMODE(st.st_mode):o}"
        if _sha256_fd(self.fd) != self.sha256:
            return "content"
        try:
            path_st = verify_canonical_binary(self.path)
        except QuorumError as error:
            return f"path_{error.code}"
        if (path_st.st_dev, path_st.st_ino) != self.file_id:
            return "path_replaced"
        if stat.S_IMODE(path_st.st_mode) != self.mode:
            return f"mode={stat.S_IMODE(path_st.st_mode):o}"
        return None

    def close(self) -> None:
        with contextlib.suppress(OSError):
            os.close(self.fd)


def _checker_args(kind: str, export: str, config: str | None) -> list[str]:
    if kind == "con-ron":
        return ["--verified", export]
    if kind == "con-leche":
        return [export]
    if kind == "leanchecker-paranoid":
        return ["--silent", "--from-export", export]
    return [config]  # nanoda_bin takes only its configuration file.


def _positive_finite(value, name: str) -> float:
    if type(value) not in (int, float) or not math.isfinite(value) or value <= 0:
        raise ValueError(f"{name} must be a positive finite number, got {value!r}")
    return float(value)


# Held while checkers of one quorum can be alive (see `run_quorum`).
_QUORUM_LOCK = threading.Lock()


def run_quorum(export_path, checkers, *, required_kinds=None, allow_unsafe: bool = False,
               timeout_sec=DEFAULT_TIMEOUT_SEC, permitted_axioms=DEFAULT_PERMITTED_AXIOMS,
               supervisor_grace_sec=DEFAULT_SUPERVISOR_GRACE_SEC) -> dict:
    """Validate an export, then require every checker of the roster to accept it.

    `checkers` is a list of `{"name", "kind", "path", "sha256"}`: a canonical
    path to a regular executable and the lowercase SHA-256 it must have.
    `required_kinds` defaults to `DEFAULT_REQUIRED_KINDS`; an explicit override
    is recorded in the report. The report's `"accepted"` is true only when the
    export is valid, the roster is admissible, and every checker exits 0
    without any containment or integrity error. Policy rejections are
    reported, not raised; `ValueError` is reserved for a bad `timeout_sec`.
    """
    timeout = _positive_finite(timeout_sec, "timeout_sec")
    grace = _positive_finite(supervisor_grace_sec, "supervisor_grace_sec")
    overridden = required_kinds is not None
    report = {
        "accepted": False,
        "errors": [],
        "export": export_path if isinstance(export_path, str) else repr(export_path),
        "exportSha256": None,
        "validation": None,
        "requiredKinds": list(DEFAULT_REQUIRED_KINDS),
        "requiredKindsOverridden": overridden,
        "allowUnsafe": bool(allow_unsafe),
        "timeoutSec": timeout,
        "checkersRun": 0,
        "checkers": [],
    }
    errors = report["errors"]

    # 1. The export: one read of a canonical regular file, then validation of
    #    exactly those bytes. An invalid export runs no checker.
    try:
        data = _read_export(export_path)
    except QuorumError as error:
        errors.append(f"export_rejected:{error.code}")
        return report
    validation = validate_ndjson_bytes(data, allow_unsafe=allow_unsafe)
    report["validation"], report["exportSha256"] = validation, validation["sha256"]
    if not validation["ok"]:
        errors.append("export_validation_failed")
        return report

    # 2. The roster: known, distinct kinds and names, and independent binaries.
    if overridden:
        if (type(required_kinds) not in (list, tuple) or not required_kinds
                or any(type(k) is not str or k not in KNOWN_KINDS for k in required_kinds)
                or len(set(required_kinds)) != len(required_kinds)):
            errors.append("invalid_required_kinds")
            return report
        report["requiredKinds"] = list(required_kinds)
    if (type(permitted_axioms) not in (list, tuple)
            or any(type(a) is not str or not a or "\x00" in a for a in permitted_axioms)):
        errors.append("invalid_permitted_axioms")
        return report
    if type(checkers) not in (list, tuple):
        errors.append("malformed_checker_roster")
        return report
    names, kinds = set(), set()
    for position, entry in enumerate(checkers):
        if (type(entry) is not dict or set(entry) != {"name", "kind", "path", "sha256"}
                or any(type(v) is not str for v in entry.values())):
            errors.append(f"malformed_checker_entry:{position}")
            continue
        if not entry["name"]:
            errors.append(f"empty_checker_name:{position}")
        elif entry["name"] in names:
            errors.append(f"duplicate_checker_name:{entry['name'][:64]}")
        names.add(entry["name"])
        if entry["kind"] not in KNOWN_KINDS:
            errors.append(f"unknown_checker_kind:{entry['kind'][:64]}")
        elif entry["kind"] in kinds:
            errors.append(f"duplicate_checker_kind:{entry['kind']}")
        kinds.add(entry["kind"])
        if not _SHA256_RE.fullmatch(entry["sha256"]):
            errors.append(f"invalid_checker_sha256:{entry['name'][:64]}")
    for kind in report["requiredKinds"]:
        if kind not in kinds:
            errors.append(f"missing_required_checker:{kind}")
    if errors:
        return report

    with contextlib.ExitStack() as stack:
        roster: list[_PinnedBinary] = []
        for entry in checkers:
            try:
                pinned = _PinnedBinary(entry["name"], entry["kind"], entry["path"], entry["sha256"])
            except QuorumError as error:
                errors.append(f"checker_binary_rejected:{entry['name'][:64]}:{error.code}")
                continue
            stack.callback(pinned.close)
            roster.append(pinned)
            if pinned.sha256 != pinned.pinned_sha256:
                errors.append(f"checker_binary_sha256_mismatch:{pinned.name[:64]}")
        by_digest: dict[str, str] = {}
        for pinned in roster:
            if pinned.sha256 in by_digest:
                errors.append(f"duplicate_checker_binary:{by_digest[pinned.sha256][:64]},{pinned.name[:64]}")
            by_digest.setdefault(pinned.sha256, pinned.name)
        if errors:
            return report

        # 3. The checkers run as this user. While this process is dumpable, one
        #    of them can read its memory (`/proc/<pid>/mem`: the report tokens),
        #    reopen its pipe ends (`/proc/<pid>/fd`) and, where the ptrace scope
        #    admits it, attach to it. It is not dumpable while a checker can be
        #    alive; without that guarantee no checker is started. If a checker
        #    leaves an uncontained descendant behind (or exits abnormally), the
        #    process stays non-dumpable rather than exposing itself on return.
        #    That attribute is the whole process's, so quorums of several
        #    threads take turns: one that finished would otherwise make the
        #    process dumpable again under the checkers of one still running.
        stack.enter_context(_QUORUM_LOCK)
        maybe_uncontained = False
        # An ignored SIGCHLD (inherited across `exec`), `SA_NOCLDWAIT`, or a
        # SIGCHLD handler can make children vanish before `waitpid` observes
        # them: `subprocess` would then report exit code 0, and a supervisor's
        # PID could be reused while it is still believed to be alive. The
        # supervisor restores the default for itself; this process refuses to
        # run a checker unless the kernel holds the plain default disposition
        # (`_sigchld_problem`). Should that change while a checker runs, the
        # direct `os.waitpid` fails closed on `ECHILD`.
        sigchld_issue = _sigchld_problem()
        if sigchld_issue is not None:
            errors.append(f"checker_supervision_unavailable:{sigchld_issue}")
            return report
        if sys.platform.startswith("linux"):
            was_dumpable = _dumpable()
            if was_dumpable is None or _dumpable(0) != 0:
                errors.append("checker_supervision_unavailable:prctl")
                return report
            if was_dumpable == 1:
                stack.callback(lambda: _dumpable(1) if not maybe_uncontained else None)

        # 4. One read-only snapshot of the validated bytes for every checker.
        snapshot = _ReadOnlyDir("anneal-quorum-snap-", "export.ndjson", data)
        snapshots = [snapshot]
        stack.callback(lambda: [s.close() for s in snapshots])
        uncontained = None
        modified: set[str] = set()
        for pinned in roster:
            entry_report = {
                "name": pinned.name, "kind": pinned.kind, "path": pinned.path,
                "sha256": pinned.sha256, "ran": False, "accepted": False, "errors": [],
                "exitCode": None, "signal": None, "timedOut": False, "killedProcesses": 0,
                "outputTruncated": False, "stdout": "", "stderr": "", "diagnosticHints": [],
            }
            report["checkers"].append(entry_report)
            if uncontained is not None:
                entry_report["errors"].append(f"quorum_aborted_uncontained_checker:{uncontained[:64]}")
                continue
            # Immediately before executing: the pinned inode must still be the
            # verified one (an earlier checker may have rewritten or chmod-ed
            # it).
            drift = pinned.changed()
            if drift is not None:
                entry_report["errors"].append(f"checker_binary_modified_since_verification:{drift}")
                continue
            with contextlib.ExitStack() as run:
                work_dir = os.path.realpath(tempfile.mkdtemp(prefix="anneal-quorum-work-"))
                run.callback(_remove_tree, work_dir)
                work_st = os.lstat(work_dir)
                config, config_dir = None, None
                if pinned.kind == "nanoda_bin":
                    settings = {
                        "export_file_path": snapshot.path, "use_stdin": False, "num_threads": 1,
                        "permitted_axioms": list(permitted_axioms),
                        "unpermitted_axiom_hard_error": True,
                        "nat_extension": True, "string_extension": True,
                        "print_success_message": True,
                    }
                    config_dir = _ReadOnlyDir("anneal-quorum-conf-", "config.json",
                                              json.dumps(settings, indent=2).encode("utf-8"))
                    run.callback(config_dir.close)
                    config = config_dir.path
                entry_report["ran"] = True
                report["checkersRun"] += 1
                maybe_uncontained = True
                outcome = _run_supervised(pinned.fd, _checker_args(pinned.kind, snapshot.path, config),
                                          work_dir, timeout, grace)
                entry_report["errors"].extend(outcome.pop("errors"))
                entry_report.update(outcome)
                if any(e.startswith("checker_supervisor_failed:") for e in entry_report["errors"]):
                    uncontained = pinned.name
                maybe_uncontained = uncontained is not None
                # Immediately after it exits: whatever changed, this checker
                # was the only one running. A modified binary is charged once;
                # its own pre-execution check then refuses to run it.
                for other in roster:
                    drift = None if other.name in modified else other.changed()
                    if drift is not None:
                        modified.add(other.name)
                        entry_report["errors"].append(
                            f"checker_modified_quorum_binaries:{other.name[:64]}:{drift}")
                # The snapshot (and nanoda config, if any) is judged before the
                # working directory is removed: a hard link parked there still
                # counts in `st_nlink`.
                damage = snapshot.problems()
                if damage:
                    entry_report["errors"].append("checker_tampered_snapshot:" + ",".join(damage)[:200])
                    snapshot = _ReadOnlyDir("anneal-quorum-snap-", "export.ndjson", data)
                    snapshots.append(snapshot)
                if config_dir is not None:
                    config_damage = config_dir.problems()
                    if config_damage:
                        entry_report["errors"].append(
                            "checker_tampered_config:" + ",".join(config_damage)[:200])
                # A checker has no business replacing its working directory.
                # Whatever stands there now is removed without being followed.
                try:
                    now = os.lstat(work_dir)
                    kept = (stat.S_ISDIR(now.st_mode)
                            and (now.st_dev, now.st_ino) == (work_st.st_dev, work_st.st_ino))
                except OSError:
                    kept = False
                if not kept:
                    entry_report["errors"].append("checker_replaced_working_directory")
            rejected = entry_report["exitCode"] != 0
            entry_report["accepted"] = not entry_report["errors"] and not rejected
            if rejected and entry_report["ran"]:
                hint = classify_omega_comparator_divergence(
                    entry_report["stderr"] + "\n" + entry_report["stdout"])
                if hint is not None:
                    entry_report["diagnosticHints"].append(hint)
        report["accepted"] = bool(roster) and all(c["accepted"] for c in report["checkers"])
    return report


_REQUEST_KEYS = {"export", "checkers", "requiredKinds", "allowUnsafe", "timeoutSec",
                 "permittedAxioms", "supervisorGraceSec"}


def run_quorum_request(request) -> dict:
    """`run_quorum` for a JSON request object:
    `{"export", "checkers", "requiredKinds"?, "allowUnsafe"?, "timeoutSec"?,
    "permittedAxioms"?, "supervisorGraceSec"?}`. A request of the wrong shape
    raises `QuorumRequestError`; everything else is a reported rejection."""
    if type(request) is not dict or not {"export", "checkers"} <= set(request):
        raise QuorumRequestError("a quorum request is an object with `export` and `checkers`")
    unknown = sorted(set(request) - _REQUEST_KEYS)
    if unknown:
        raise QuorumRequestError(f"unknown quorum request field {unknown[0]!r}")
    if type(request["export"]) is not str:
        raise QuorumRequestError("quorum request field `export` must be a string")
    if type(request["checkers"]) is not list:
        raise QuorumRequestError("quorum request field `checkers` must be an array")
    if type(request.get("allowUnsafe", False)) is not bool:
        raise QuorumRequestError("quorum request field `allowUnsafe` must be a boolean")
    for key in ("requiredKinds", "permittedAxioms"):
        if key in request and (type(request[key]) is not list
                               or any(type(v) is not str for v in request[key])):
            raise QuorumRequestError(f"quorum request field `{key}` must be an array of strings")
    options = {}
    if "requiredKinds" in request:
        options["required_kinds"] = request["requiredKinds"]
    if "permittedAxioms" in request:
        options["permitted_axioms"] = request["permittedAxioms"]
    if "timeoutSec" in request:
        options["timeout_sec"] = request["timeoutSec"]
    if "supervisorGraceSec" in request:
        options["supervisor_grace_sec"] = request["supervisorGraceSec"]
    try:
        return run_quorum(request["export"], request["checkers"],
                          allow_unsafe=request.get("allowUnsafe", False), **options)
    except ValueError as error:
        raise QuorumRequestError(str(error)) from error


def _open_regular_request(path) -> tuple[int, os.stat_result]:
    """Open a request path without following symlinks or blocking on a FIFO."""
    try:
        path_str = os.fspath(path)
    except TypeError as error:
        raise QuorumError("non_canonical_path", f"not a path: {path!r}") from error
    if not isinstance(path_str, str) or not path_str or "\x00" in path_str:
        raise QuorumError("non_canonical_path", f"invalid path: {path!r}")
    if path_str.startswith("/"):
        return _open_pinned(path_str, binary=False)
    parts = path_str.split("/")
    if any(part in ("", ".", "..") for part in parts):
        raise QuorumError("non_canonical_path", f"non-canonical relative path: {path_str}")
    current, st = "", None
    for position, part in enumerate(parts):
        current = part if position == 0 else current + "/" + part
        try:
            st = os.lstat(current)
        except OSError as error:
            raise QuorumError("path_not_found", f"cannot inspect {current}: {error.strerror}") from error
        if stat.S_ISLNK(st.st_mode):
            raise QuorumError("symlink_component", f"symlink in path: {current}")
        if position < len(parts) - 1 and not stat.S_ISDIR(st.st_mode):
            raise QuorumError("non_directory_component", f"not a directory: {current}")
    if st is None or not stat.S_ISREG(st.st_mode):
        raise QuorumError("not_regular_file", f"not a regular file: {path_str}")
    try:
        fd = os.open(path_str, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except OSError as error:
        raise QuorumError("cannot_open", f"cannot open {path_str}: {error.strerror}") from error
    try:
        opened = os.fstat(fd)
        if not stat.S_ISREG(opened.st_mode) or (opened.st_dev, opened.st_ino) != (st.st_dev, st.st_ino):
            raise QuorumError("file_changed_during_open", f"file changed while opening: {path_str}")
    except BaseException:
        os.close(fd)
        raise
    return fd, opened


def load_request(path) -> dict:
    """Read a request file as strict JSON (non-symlink regular file, no FIFO
    hang, bounded size, no NUL or lone surrogates, no duplicate keys, no
    non-finite numbers); raises `QuorumRequestError`."""
    try:
        fd, st = _open_regular_request(path)
        try:
            if st.st_size > MAX_REQUEST_BYTES:
                raise QuorumRequestError(f"quorum request exceeds {MAX_REQUEST_BYTES} bytes")
            raw = _read_all(fd, MAX_REQUEST_BYTES)
        finally:
            os.close(fd)
        if b"\x00" in raw:
            raise QuorumRequestError("quorum request contains a NUL byte")
        if _ENCODED_SURROGATE_RE.search(raw):
            raise QuorumRequestError("quorum request contains a UTF-8-encoded surrogate")
        if b"\\u" in raw:
            _scan_unicode_escapes(raw)
        obj = json.loads(raw.decode("utf-8", "strict"), object_pairs_hook=_strict_object,
                         parse_constant=_reject_constant)
        if type(obj) is not dict:
            raise QuorumRequestError("quorum request must be a JSON object")
        return obj
    except QuorumRequestError:
        raise
    except (OSError, ValueError, QuorumError, _Reject, RecursionError) as error:
        raise QuorumRequestError(f"cannot read quorum request: {error}") from error


# --------------------------------------------------------------------------
# Built-in self-test
# --------------------------------------------------------------------------

def _encode(records) -> bytes:
    """Serialize records the way `lean4export` does; `bytes` entries are raw lines."""
    return b"".join(
        (r if isinstance(r, bytes) else
         json.dumps(r, separators=(",", ":"), ensure_ascii=False).encode("utf-8")) + b"\n"
        for r in records)


class _ExportBuilder:
    """Builds a small well-formed export; `labels` maps a label to its record."""

    def __init__(self):
        self.records: list = [{"meta": {
            "exporter": {"name": "lean4export", "version": "3.1.0"},
            "lean": {"githash": "0000000", "version": "4.34.1"},
            "format": {"version": "3.1.0"}}}]
        self.names: dict[tuple, int] = {(): 0}
        self.levels, self.exprs = 1, 0
        self.labels: dict[str, int] = {}

    def name(self, *parts) -> int:
        key: tuple = ()
        for part in parts:
            parent = self.names[key]
            key += (part,)
            if key not in self.names:
                self.names[key] = len(self.names)
                body = ({"num": {"pre": parent, "i": part}} if isinstance(part, int)
                        else {"str": {"pre": parent, "str": part}})
                self.records.append({**body, "in": self.names[key]})
        return self.names[key]

    def level(self, ctor: str, body) -> int:
        self.records.append({ctor: body, "il": self.levels})
        self.levels += 1
        return self.levels - 1

    def expr(self, ctor: str, body) -> int:
        self.records.append({ctor: body, "ie": self.exprs})
        self.exprs += 1
        return self.exprs - 1

    def raw_expr(self, line: bytes) -> int:
        self.records.append(line.replace(b"@", str(self.exprs).encode("ascii")))
        self.exprs += 1
        return self.exprs - 1

    def decl(self, label: str, kind: str, body) -> None:
        self.labels[label] = len(self.records)
        self.records.append({kind: body})


def _ind(name, lps, ty, params, indices, peers, ctors, nested=0, rec=False, reflexive=False,
         unsafe=False) -> dict:
    return {"name": name, "levelParams": lps, "type": ty, "numParams": params,
            "numIndices": indices, "all": peers, "ctors": ctors, "numNested": nested,
            "isRec": rec, "isUnsafe": unsafe, "isReflexive": reflexive}


def _ctor(name, lps, ty, induct, cidx, params, fields, unsafe=False) -> dict:
    return {"name": name, "levelParams": lps, "type": ty, "induct": induct, "cidx": cidx,
            "numParams": params, "numFields": fields, "isUnsafe": unsafe}


def _rec(name, lps, ty, peers, params, indices, motives, minors, rules, k=False,
         unsafe=False) -> dict:
    return {"name": name, "levelParams": lps, "type": ty, "all": peers, "numParams": params,
            "numIndices": indices, "numMotives": motives, "numMinors": minors,
            "rules": [{"ctor": c, "nfields": n, "rhs": ty} for c, n in rules],
            "k": k, "isUnsafe": unsafe}


def _valid_export() -> _ExportBuilder:
    b = _ExportBuilder()
    u = b.name("u")
    lu = b.level("param", u)
    l1 = b.level("succ", 0)
    b.level("max", [l1, lu])
    b.level("imax", [0, lu])
    prop, type0 = b.expr("sort", 0), b.expr("sort", l1)
    nat, zero, succ, nat_rec = (b.name("Nat"), b.name("Nat", "zero"), b.name("Nat", "succ"),
                                b.name("Nat", "rec"))
    nat_c = b.expr("const", {"name": nat, "us": []})
    # Binder names may be anonymous (id 0); nothing else may.
    arrow = b.expr("forallE", {"name": 0, "type": nat_c, "body": nat_c, "binderInfo": "default"})
    b.decl("nat", "inductive", {
        "types": [_ind(nat, [], type0, 0, 0, [nat], [zero, succ], rec=True)],
        "ctors": [_ctor(zero, [], nat_c, nat, 0, 0, 0), _ctor(succ, [], arrow, nat, 1, 0, 1)],
        "recs": [_rec(nat_rec, [u], type0, [nat], 0, 0, 1, 2, [(zero, 0), (succ, 1)])]})
    x = b.name("x")
    var = b.expr("bvar", 0)
    ident = b.expr("lam", {"name": x, "type": nat_c, "body": var, "binderInfo": "instImplicit"})
    lit = b.expr("natVal", "18446744073709551616")
    b.expr("bvar", MAX_ID)
    b.expr("app", {"fn": ident, "arg": lit})
    b.expr("letE", {"name": 0, "type": nat_c, "value": lit, "body": var, "nondep": False})
    b.expr("proj", {"typeName": nat, "idx": 0, "struct": lit})
    b.expr("mdata", {"expr": lit, "data": {"note": "value"}})
    # U+2028, U+2029 and U+0085 are ordinary string content, not line breaks.
    b.expr("strVal", "line\u2028separator\u2029and\u0085nel")
    # A UTF-16 surrogate pair and an escaped backslash before `ud800` are fine.
    b.raw_expr(b'{"strVal":"\\ud83d\\ude00 \\\\ud800","ie":@}')
    b.name("_private", "Mod", 0, "helper")
    f, g, absent = b.name("f"), b.name("g"), b.name("absentPeer")
    b.decl("f", "def", {"name": f, "levelParams": [u], "type": arrow, "value": ident,
                        "hints": {"regular": MAX_UINT32}, "safety": "safe", "all": [f, g]})
    b.decl("g", "def", {"name": g, "levelParams": [u], "type": arrow, "value": ident,
                        "hints": "abbrev", "safety": "safe", "all": [f, g]})
    h = b.name("h")
    # A mutual peer that the (partial) export does not contain is permitted.
    b.decl("h", "def", {"name": h, "levelParams": [], "type": nat_c, "value": lit,
                        "hints": "opaque", "safety": "safe", "all": [h, absent]})
    thm, opq, axm = b.name("thm"), b.name("opq"), b.name("axm")
    b.decl("thm", "thm", {"name": thm, "levelParams": [], "type": prop, "value": lit, "all": [thm]})
    b.decl("opq", "opaque", {"name": opq, "levelParams": [], "type": nat_c, "value": lit,
                             "isUnsafe": False, "all": [opq]})
    b.decl("axm", "axiom", {"name": axm, "levelParams": [], "type": prop, "isUnsafe": False})
    v = b.name("v")
    for kind, path in (("type", ("Quot",)), ("ctor", ("Quot", "mk")), ("lift", ("Quot", "lift")),
                       ("ind", ("Quot", "ind"))):
        b.decl("quot_" + kind, "quot", {"name": b.name(*path), "levelParams": [u, v] if kind == "lift" else [u],
                                        "type": type0, "kind": kind})
    a, bb = b.name("A"), b.name("B")
    a_mk, b_mk = b.name("A", "mk"), b.name("B", "mk")
    a_rec, b_rec = b.name("A", "rec"), b.name("B", "rec")
    b.decl("mutual", "inductive", {
        "types": [_ind(a, [], type0, 0, 0, [a, bb], [a_mk], rec=True),
                  _ind(bb, [], type0, 0, 0, [a, bb], [b_mk], rec=True)],
        "ctors": [_ctor(a_mk, [], arrow, a, 0, 0, 1), _ctor(b_mk, [], arrow, bb, 0, 0, 1)],
        # Recursors may appear in any order.
        "recs": [_rec(b_rec, [u], type0, [a, bb], 0, 0, 2, 2, [(b_mk, 1)]),
                 _rec(a_rec, [u], type0, [a, bb], 0, 0, 2, 2, [(a_mk, 1)])]})
    tree, node = b.name("Tree"), b.name("Tree", "node")
    tree_rec, tree_rec1 = b.name("Tree", "rec"), b.name("Tree", "rec_1")
    nil, cons = b.name("List", "nil"), b.name("List", "cons")
    b.decl("nested", "inductive", {
        "types": [_ind(tree, [], type0, 0, 0, [tree], [node], nested=1, rec=True)],
        "ctors": [_ctor(node, [], arrow, tree, 0, 0, 1)],
        "recs": [_rec(tree_rec1, [u], type0, [tree], 0, 0, 2, 3, [(nil, 0), (cons, 2)]),
                 _rec(tree_rec, [u], type0, [tree], 0, 0, 2, 3, [(node, 1)])]})
    unit, star, unit_rec = b.name("TrueLike"), b.name("TrueLike", "intro"), b.name("TrueLike", "rec")
    b.decl("klike", "inductive", {
        "types": [_ind(unit, [], prop, 0, 0, [unit], [star])],
        "ctors": [_ctor(star, [], prop, unit, 0, 0, 0)],
        # A recursor that only eliminates into `Prop` has no motive universe.
        "recs": [_rec(unit_rec, [], prop, [unit], 0, 0, 1, 1, [(star, 0)], k=True)]})
    return b


class _SelfTest:
    def __init__(self):
        self.checks = 0

    def check(self, condition, label: str, detail="") -> None:
        self.checks += 1
        if not condition:
            raise AssertionError(f"{label}: {detail}"[:2000])

    def rejects(self, label: str, data: bytes, *codes: str, allow_unsafe: bool = False) -> None:
        result = validate_ndjson_bytes(data, allow_unsafe=allow_unsafe)
        found = {e["code"] for e in result["errors"]}
        self.check(not result["ok"] and set(codes) <= found, label, f"wanted {codes}, got {sorted(found)}")

    def accepts(self, label: str, data: bytes, allow_unsafe: bool = False) -> None:
        result = validate_ndjson_bytes(data, allow_unsafe=allow_unsafe)
        self.check(result["ok"], label, result["errors"][:3])


def _self_test_ndjson(t: _SelfTest) -> None:
    base = _valid_export()
    good = _encode(base.records)
    t.accepts("valid export", good)
    summary = validate_ndjson_bytes(good)
    t.check(summary["formatVersion"] == "3.1.0" and summary["declarations"] == 27, "export summary", summary)

    def edited(label: str, edit) -> bytes:
        """A copy of the valid export with one labelled declaration edited."""
        records = copy.deepcopy(base.records)
        (body,) = records[base.labels[label]].values()
        edit(body)
        return _encode(records)

    def appended(*lines: bytes) -> bytes:
        return good + b"".join(line + b"\n" for line in lines)

    def setter(path: str, value):
        """`setter("types.0.numParams", 1)` assigns inside a declaration body."""
        def edit(body):
            *parents, last = path.split(".")
            for part in parents:
                body = body[int(part) if part.isdigit() else part]
            if value is _MISSING:
                del body[int(last) if last.isdigit() else last]
            else:
                body[int(last) if last.isdigit() else last] = value
        return edit

    next_name, next_expr = len(base.names), base.exprs

    def name_line(text: bytes) -> bytes:
        return b'{"in":%d,"str":{"pre":0,"str":%s}}' % (next_name, text)

    # Raw bytes come first: BOM, NUL, CR, blank lines, the final LF.
    t.rejects("UTF-8 BOM", b"\xef\xbb\xbf" + good, "utf8_bom")
    t.rejects("NUL byte", good.replace(b"Nat", b"N\x00t", 1), "nul_byte")
    t.rejects("CRLF line endings", good.replace(b"\n", b"\r\n"), "carriage_return")
    t.rejects("blank line", good.replace(b"\n", b"\n\n", 1), "blank_line")
    t.rejects("missing final LF", good[:-1], "missing_trailing_newline")
    t.rejects("empty export", b"", "empty_export")
    t.rejects("UTF-8-encoded surrogate", appended(name_line(b'"\xed\xa0\x80"')), "utf8_encoded_surrogate")
    t.rejects("CESU-8 surrogate pair", appended(name_line(b'"\xed\xa0\xbd\xed\xb8\x80"')),
              "utf8_encoded_surrogate")
    t.rejects("overlong UTF-8", appended(name_line(b'"\xc0\xaf"')), "invalid_utf8")
    t.rejects("invalid UTF-8", appended(name_line(b'"\xff"')), "invalid_utf8")
    t.check(len(good.split(b"\n")) == len(base.records) + 1 and len(good.decode().splitlines()) > len(base.records),
            "records are split on LF only", "U+2028/U+2029/U+0085 fixture is not live")

    # `con-leche#639` (`ac08fb47`): surrogate escapes, scanned before
    # `json.loads`.
    for label, text, code in (
            ("lone high surrogate", b'"\\ud800"', "lone_high_surrogate_escape"),
            ("lone high surrogate (upper bound)", b'"\\uDBFF"', "lone_high_surrogate_escape"),
            ("lone low surrogate", b'"\\udc00"', "lone_low_surrogate_escape"),
            ("reversed surrogate pair", b'"\\ude00\\ud83d"', "lone_low_surrogate_escape"),
            ("high surrogate + non-surrogate", b'"\\ud800\\u0041"', "lone_high_surrogate_escape"),
            ("high surrogate + high surrogate", b'"\\ud800\\ud800"', "lone_high_surrogate_escape"),
            ("truncated second escape", b'"\\ud83d\\ude0"', "truncated_unicode_escape"),
            ("truncated escape", b'"\\ud8"', "truncated_unicode_escape"),
            ("escaped backslash then lone surrogate", b'"\\\\\\ud800"', "lone_high_surrogate_escape")):
        t.rejects(label, appended(name_line(text)), code)
    t.rejects("lone surrogate in an object key",
              appended(b'{"ie":%d,"mdata":{"expr":0,"data":{"\\ud800":"v"}}}' % next_expr),
              "lone_high_surrogate_escape")
    t.rejects("lone surrogate in a nested value",
              appended(b'{"ie":%d,"mdata":{"expr":0,"data":{"k":"\\udfff"}}}' % next_expr),
              "lone_low_surrogate_escape")
    t.accepts("valid surrogate pair as a name", appended(name_line(b'"\\ud83d\\ude00"')))
    t.accepts("escaped backslash before ud800", appended(name_line(b'"\\\\ud800"')))
    t.rejects("escaped NUL in a name", appended(name_line(b'"a\\u0000b"')), "nul_in_name")

    # Strict JSON (`nanoda_lib#96`): duplicate keys at any depth, numbers.
    t.rejects("duplicate key", appended(b'{"in":%d,"in":%d,"str":{"pre":0,"str":"dup"}}' % (next_name, next_name)),
              "duplicate_key")
    t.rejects("duplicate nested key", appended(b'{"in":%d,"str":{"pre":0,"pre":0,"str":"dup"}}' % next_name),
              "duplicate_key")
    t.rejects("duplicate key under an escaped spelling",
              appended(b'{"in":%d,"str":{"pre":0,"str":"dup"},"\\u0069n":%d}' % (next_name, next_name)),
              "duplicate_key")
    # A key is spelled literally: a parser that compares raw key bytes would
    # not see the record that a conforming parser sees.
    t.rejects("record kind spelled with an escape",
              appended(b'{"\\u0069n":%d,"str":{"pre":0,"str":"esc"}}' % next_name), "escaped_object_key")
    t.rejects("constructor key spelled with an escape",
              appended(b'{"in":%d,"\\u0073tr":{"pre":0,"str":"esc"}}' % next_name), "escaped_object_key")
    t.rejects("nested key spelled with an escape, before a spaced colon",
              appended(b'{"in":%d,"str":{"pre":0,"s\\u0074r" :"esc"}}' % next_name), "escaped_object_key")
    t.rejects("declaration key spelled with an escape",
              edited("axm", lambda body: None).replace(b'"isUnsafe"', b'"is\\u0055nsafe"', 1), "escaped_object_key")
    t.accepts("escaped quote and backslash in an mdata key",
              appended(b'{"ie":%d,"mdata":{"expr":0,"data":{"a\\"b\\\\c":"v"}}}' % next_expr))
    t.accepts("escapes in a value that precedes a key",
              appended(b'{"ie":%d,"mdata":{"expr":0,"data":{"k":"a\\"\\u0041:","l":"v"}}}' % next_expr))
    t.accepts("string value resembling an escaped key and colon",
              appended(b'{"ie":%d,"strVal":"\\"\\\\u0069n\\":1,\\"foo\\":\\"bar\\\\\\""}' % next_expr))
    t.accepts("mdata key ending in escaped backslash",
              appended(b'{"ie":%d,"mdata":{"expr":0,"data":{"foo\\\\":"bar"}}}' % next_expr))
    t.rejects("escaped key after value ending in escaped backslash",
              appended(b'{"ie":%d,"mdata":{"expr":0,"data":{"k":"v\\\\","\\u006c":"w"}}}' % next_expr),
              "escaped_object_key")
    t.rejects("escaped key followed by tab and colon",
              appended(b'{"ie":%d,"mdata":{"expr":0,"data":{"\\u006b"\t:"v"}}}' % next_expr),
              "escaped_object_key")
    for label, number, code in (
            ("NaN", b"NaN", "non_finite_number"), ("Infinity", b"Infinity", "non_finite_number"),
            ("-Infinity", b"-Infinity", "non_finite_number"), ("float", b"1.0", "non_integer_number"),
            ("exponent", b"1e2", "non_integer_number"), ("negative", b"-1", "negative_integer"),
            ("negative zero", b"-0", "negative_integer"),
            ("id above 2^63 - 1", b"9223372036854775808", "integer_out_of_range"),
            ("huge integer", b"1" * 5000, "integer_out_of_range"),
            ("leading zero", b"01", "invalid_json")):
        t.rejects(label, appended(b'{"ie":%d,"bvar":%s}' % (next_expr, number)), code)
    valid_line = b'{"ie":%d,"bvar":1}' % next_expr
    t.accepts("plain record", appended(valid_line))
    t.rejects("leading whitespace", appended(b" " + valid_line), "not_a_bare_object")
    t.rejects("trailing whitespace", appended(valid_line + b" "), "not_a_bare_object")
    t.rejects("trailing token", appended(valid_line + b"{}"), "invalid_json")
    t.rejects("trailing garbage", appended(valid_line + b"x"), "not_a_bare_object")
    t.rejects("top-level array", appended(b"[1]"), "not_a_bare_object")
    t.rejects("nesting depth", appended(
        b'{"ie":%d,"mdata":{"expr":0,"data":{"k":%s1%s}}}' % (next_expr, b"[" * 9, b"]" * 9)),
        "nesting_too_deep")
    t.rejects("unbounded nesting", appended(b'{"ie":%d,"bvar":%s1%s}' % (next_expr, b"[" * 100000, b"]" * 100000)),
              "nesting_too_deep")

    # Framing: exactly one `meta` header, first, with a 3.x.y format version.
    t.rejects("first record is not meta", _encode(base.records[1:]), "first_record_not_meta")
    t.rejects("second meta header", good + _encode(base.records[:1]), "duplicate_meta")
    for version in ("2.0.0", "3.1", "3.01.0", "4.0.0", "3.1.0-rc1", ""):
        records = copy.deepcopy(base.records)
        records[0]["meta"]["format"]["version"] = version
        t.rejects(f"format version {version!r}", _encode(records), "unsupported_format_version")
    records = copy.deepcopy(base.records)
    records[0]["meta"]["extra"] = {}
    t.rejects("meta with an extra key", _encode(records), "unexpected_key")
    records = copy.deepcopy(base.records)
    records[0]["meta"]["format"]["version"] = "3.0.7"
    t.accepts("format version 3.0.7", _encode(records))

    # One record is exactly one kind with exactly its keys (`nanoda_lib#96`).
    records = copy.deepcopy(base.records)
    records[base.labels["f"]]["thm"] = copy.deepcopy(records[base.labels["thm"]]["thm"])
    t.rejects("dual-kind record (def + thm)", _encode(records), "multiple_record_kinds")
    records = copy.deepcopy(base.records)
    records[base.labels["f"]]["in"] = 99
    t.rejects("dual-kind record (def + in)", _encode(records), "multiple_record_kinds")
    t.rejects("unknown record kind", appended(b'{"ctor":{}}'), "unknown_record_kind")
    t.rejects("primitive with two constructors", appended(b'{"ie":%d,"bvar":0,"sort":0}' % next_expr),
              "bad_primitive_shape")
    t.rejects("extra key", edited("f", setter("extra", 1)), "unexpected_key")
    t.rejects("missing key", edited("f", setter("value", _MISSING)), "missing_key")
    t.rejects("bool for int", edited("nat", setter("types.0.numParams", True)), "wrong_type")
    t.rejects("bool for cidx", edited("nat", setter("ctors.0.cidx", False)), "wrong_type")
    t.rejects("int for bool", edited("nat", setter("types.0.isRec", 1)), "wrong_type")
    t.rejects("int for isUnsafe", edited("axm", setter("isUnsafe", 0)), "wrong_type")
    t.rejects("string for id", edited("f", setter("type", "0")), "wrong_type")
    t.rejects("unknown binderInfo", appended(
        b'{"ie":%d,"lam":{"name":0,"type":0,"body":0,"binderInfo":"explicit"}}' % next_expr),
        "unknown_binder_info")
    t.rejects("unknown hints", edited("f", setter("hints", "regular")), "unknown_hints")
    t.rejects("hints with extra key", edited("f", setter("hints", {"regular": 1, "x": 1})), "unknown_hints")
    t.rejects("hints.regular above UInt32", edited("f", setter("hints", {"regular": MAX_UINT32 + 1})),
              "hints_regular_out_of_range")
    t.rejects("unknown safety", edited("f", setter("safety", "total")), "unknown_safety")
    t.rejects("unknown quot kind", edited("quot_ind", setter("kind", "rec")), "unknown_quot_kind")
    for text in (b'"01"', b'"-1"', b'"1 "', b'""', b'"\xd9\xa1\xd9\xa2"', b'"0x10"', b"5"):
        t.rejects(f"natVal {text!r}", appended(b'{"ie":%d,"natVal":%s}' % (next_expr, text)), "non_canonical_nat")
    t.rejects("non-sequential id", appended(b'{"ie":%d,"bvar":0}' % (next_expr + 1)), "non_sequential_id")
    t.rejects("redefined id", appended(b'{"ie":0,"bvar":0}'), "non_sequential_id")
    t.rejects("dangling reference", appended(b'{"ie":%d,"app":{"fn":%d,"arg":0}}' % (next_expr, next_expr)),
              "dangling_reference")

    # Names and declarations are unique; the anonymous name is only a binder.
    t.rejects("two ids for one name", appended(name_line(b'"Nat"')), "duplicate_name")
    t.rejects("def reusing a constructor name", edited("h", setter("name", base.names[("Nat", "zero")])),
              "duplicate_declaration")
    t.rejects("axiom reusing a recursor name", edited("axm", setter("name", base.names[("Nat", "rec")])),
              "duplicate_declaration")
    t.rejects("anonymous declaration name", edited("thm", setter("name", 0)), "anonymous_name")
    t.rejects("anonymous level parameter", edited("f", setter("levelParams", [0])), "anonymous_name")
    t.rejects("anonymous entry in all", edited("f", setter("all", [base.names[("f",)], 0])), "anonymous_name")
    t.rejects("anonymous il.param", appended(b'{"il":%d,"param":0}' % base.levels), "anonymous_name")
    t.rejects("anonymous const name", appended(b'{"ie":%d,"const":{"name":0,"us":[]}}' % next_expr),
              "anonymous_name")
    t.rejects("anonymous proj typeName",
              appended(b'{"ie":%d,"proj":{"typeName":0,"idx":0,"struct":0}}' % next_expr), "anonymous_name")
    t.rejects("duplicate level parameter", edited("f", setter("levelParams", [1, 1])), "duplicate_name_in_list")

    # `all` on definitions, theorems and opaques (`con-leche#640`, `b3998526`).
    f_id, g_id, h_id, thm_id, opq_id = (base.names[("f",)], base.names[("g",)], base.names[("h",)],
                                        base.names[("thm",)], base.names[("opq",)])
    t.rejects("missing all is reported next to another error",
              edited("f", lambda body: (body.pop("all"), body.update(safety="total"))),
              "missing_key", "unknown_safety")
    t.rejects("bad all is reported next to another error",
              edited("f", lambda body: body.update(all="f", hints=7)), "wrong_type", "unknown_hints")
    t.rejects("empty all is not suppressed when name is anonymous",
              edited("thm", lambda body: body.update(name=0, all=[])),
              "anonymous_name", "decl_all_missing_self")
    for label in ("thm", "opq"):
        t.rejects(f"{label} without all", edited(label, setter("all", _MISSING)), "missing_key")
    t.rejects("all omits the declaration", edited("f", setter("all", [g_id])), "decl_all_missing_self")
    t.rejects("empty all", edited("thm", setter("all", [])), "decl_all_missing_self")
    t.rejects("mutual peers disagree on all", edited("g", setter("all", [g_id, f_id])), "decl_all_peer_mismatch")
    t.rejects("mutual def/thm peers with mismatched all", edited("thm", setter("all", [thm_id, h_id])),
              "decl_all_peer_mismatch")
    t.rejects("mutual peer of incompatible kind (opaque + thm)",
              edited("opq", setter("all", [opq_id, thm_id])), "decl_all_kind_mismatch")
    t.rejects("mutual peer is an inductive type", edited("h", setter("all", [h_id, base.names[("Nat",)]])),
              "decl_all_kind_mismatch")
    # Valid mutual `def` + `thm` block sharing `all` (Lean 4 allows
    # `Prop`-valued mutual defs/theorems).
    m_def, m_thm = next_name, next_name + 1
    t.accepts("valid mutual def + thm block", appended(
        b'{"in":%d,"str":{"pre":0,"str":"mutDef"}}' % m_def,
        b'{"in":%d,"str":{"pre":0,"str":"mutThm"}}' % m_thm,
        b'{"def":{"name":%d,"levelParams":[],"type":0,"value":0,"hints":"abbrev","safety":"safe","all":[%d,%d]}}'
        % (m_def, m_def, m_thm),
        b'{"thm":{"name":%d,"levelParams":[],"type":0,"value":0,"all":[%d,%d]}}'
        % (m_thm, m_def, m_thm)))

    # Inductive blocks (`con-leche#640`, `b3998526`, and beyond).
    a_id, b_id = base.names[("A",)], base.names[("B",)]
    t.rejects("type without all", edited("nat", setter("types.0.all", _MISSING)), "missing_key")
    t.rejects("recursor without all", edited("nat", setter("recs.0.all", _MISSING)), "missing_key")
    t.rejects("type all out of block order", edited("mutual", setter("types.1.all", [b_id, a_id])),
              "inductive_all_mismatch")
    t.rejects("type/recursor empty all not suppressed when block name is invalid",
              edited("mutual", lambda body: (
                  body["types"][0].update(name=0),
                  body["types"][1].update(all=[]),
                  body["recs"][0].update(all=[]))),
              "anonymous_name", "inductive_all_mismatch", "recursor_all_mismatch")
    t.rejects("recursor all differs", edited("mutual", setter("recs.0.all", [a_id])), "recursor_all_mismatch")
    for field, value in (("levelParams", [1]), ("numParams", 1), ("numNested", 1), ("isRec", False),
                         ("isReflexive", True)):
        t.rejects(f"mutual types disagree on {field}", edited("mutual", setter(f"types.1.{field}", value)),
                  "mutual_field_mismatch")
    t.rejects("nested but not recursive", edited("nested", setter("types.0.isRec", False)),
              "nested_or_reflexive_not_rec")
    t.rejects("reflexive but not recursive",
              edited("klike", lambda body: body["types"][0].update(isReflexive=True)),
              "nested_or_reflexive_not_rec")
    t.rejects("constructor at the wrong cidx", edited("nat", setter("ctors.1.cidx", 0)),
              "constructor_cidx_mismatch")
    t.rejects("constructor of another type", edited("mutual", setter("ctors.0.induct", b_id)),
              "constructor_induct_mismatch")
    t.rejects("constructor numParams", edited("nat", setter("ctors.0.numParams", 1)),
              "constructor_num_params_mismatch")
    t.rejects("constructor levelParams", edited("nat", setter("ctors.0.levelParams", [1])),
              "constructor_level_params_mismatch")
    t.rejects("constructor missing from the block", edited("nat", lambda body: body["ctors"].pop()),
              "missing_constructor")
    t.rejects("constructor listed by no type", edited("nat", lambda body: body["types"][0]["ctors"].pop()),
              "orphan_constructor")
    t.rejects("constructor listed by two types",
              edited("mutual", lambda body: body["types"][1]["ctors"].append(body["types"][0]["ctors"][0])),
              "constructor_claimed_twice")
    t.rejects("no recursors", edited("nat", setter("recs", [])), "empty_inductive_recs")
    t.rejects("no types", edited("nat", setter("types", [])), "empty_inductive_types")
    t.rejects("too few recursors", edited("mutual", lambda body: body["recs"].pop()),
              "rec_count_mismatch", "missing_primary_recursor")
    t.rejects("nested block without its auxiliary recursor", edited("nested", lambda body: body["recs"].pop(0)),
              "rec_count_mismatch")
    t.rejects("recursor with a foreign name", edited("nat", setter("recs.0.name", base.names[("u",)])),
              "bad_recursor_name")
    t.rejects("auxiliary recursor index out of range",
              edited("nested", setter("types.0.numNested", 0)), "bad_recursor_name", "rec_count_mismatch")
    t.rejects("recursor twice", edited("mutual", lambda body: body["recs"][1].update(name=body["recs"][0]["name"])),
              "duplicate_recursor")
    t.rejects("recursor levelParams",
              edited("nat", setter("recs.0.levelParams", [base.names[("u",)], base.names[("Nat",)]])),
              "recursor_level_params_mismatch")
    t.rejects("recursor numParams", edited("nat", setter("recs.0.numParams", 1)), "recursor_num_params_mismatch")
    t.rejects("recursor numMotives", edited("mutual", setter("recs.0.numMotives", 1)),
              "recursor_num_motives_mismatch")
    t.rejects("recursor numMinors", edited("mutual", setter("recs.0.numMinors", 3)),
              "recursor_num_minors_mismatch")
    t.rejects("nested recursor numMinors below the block", edited("nested", setter("recs.1.numMinors", 0)),
              "recursor_num_minors_mismatch")
    t.rejects("nested recursors disagree on numMinors", edited("nested", setter("recs.1.numMinors", 4)),
              "recursor_num_minors_mismatch")
    t.rejects("recursor rules exceed numMinors",
              edited("nested", lambda body: (
                  body["recs"][0].update(numMinors=1),
                  body["recs"][1].update(numMinors=1))),
              "recursor_num_minors_mismatch")
    t.rejects("primary recursor numIndices", edited("nat", setter("recs.0.numIndices", 1)),
              "recursor_num_indices_mismatch")
    t.rejects("rules out of constructor order", edited("nat", lambda body: body["recs"][0]["rules"].reverse()),
              "recursor_rules_mismatch")
    t.rejects("rule missing", edited("nat", lambda body: body["recs"][0]["rules"].pop()),
              "recursor_rules_mismatch")
    t.rejects("rule nfields", edited("nat", setter("recs.0.rules.1.nfields", 0)),
              "recursor_rule_nfields_mismatch")
    t.rejects("auxiliary recursor with a duplicate rule",
              edited("nested", lambda body: body["recs"][0]["rules"].append(body["recs"][0]["rules"][0])),
              "duplicate_rule_constructor")
    t.rejects("k on a two-constructor type", edited("nat", setter("recs.0.k", True)), "invalid_k_flag")
    t.rejects("k on a mutual block", edited("mutual", setter("recs.0.k", True)), "invalid_k_flag")
    t.rejects("k with a constructor field", edited("klike", setter("ctors.0.numFields", 1)), "invalid_k_flag")
    t.rejects("k on a recursive type", edited("klike", setter("types.0.isRec", True)), "invalid_k_flag")

    # Quotients: canonical names, each kind once.
    t.rejects("quot kind under another name", edited("quot_ctor", setter("kind", "lift")),
              "quot_name_mismatch", "duplicate_quot_kind")
    t.rejects("forged quotient declaration", edited("quot_type", setter("name", base.names[("absentPeer",)])),
              "quot_name_mismatch")
    # `Quot.{u}`, `Quot.mk.{u}`, `Quot.lift.{u, v}`, `Quot.ind.{u}`: nothing
    # else.
    u_id, v_id = base.names[("u",)], base.names[("v",)]
    for label, lps in (("quot_type", []), ("quot_type", [u_id, v_id]), ("quot_ctor", []),
                       ("quot_lift", [u_id]), ("quot_lift", []), ("quot_ind", [u_id, v_id])):
        t.rejects(f"{label} with {len(lps)} universe parameters", edited(label, setter("levelParams", lps)),
                  "quot_level_params_mismatch")

    # Safety gate.
    for label, edit in (("unsafe def", ("f", setter("safety", "unsafe"))),
                        ("partial def", ("h", setter("safety", "partial"))),
                        ("unsafe axiom", ("axm", setter("isUnsafe", True))),
                        ("unsafe opaque", ("opq", setter("isUnsafe", True)))):
        t.rejects(label, edited(*edit), "unsafe_declaration")
        t.accepts(label + " with allow_unsafe", edited(*edit), allow_unsafe=True)
    unsafe_ctor = edited("nat", setter("ctors.0.isUnsafe", True))
    t.rejects("unsafe constructor (lean4#16894)", unsafe_ctor, "unsafe_declaration", "inductive_safety_mismatch")
    t.rejects("unsafe constructor of a safe type, even with allow_unsafe", unsafe_ctor,
              "inductive_safety_mismatch", allow_unsafe=True)
    t.rejects("unsafe recursor of a safe type, even with allow_unsafe",
              edited("nat", setter("recs.0.isUnsafe", True)), "inductive_safety_mismatch", allow_unsafe=True)

    def all_unsafe(body):
        for item in body["types"] + body["ctors"] + body["recs"]:
            item["isUnsafe"] = True
    t.accepts("uniformly unsafe block with allow_unsafe", edited("nat", all_unsafe), allow_unsafe=True)
    t.rejects("uniformly unsafe block", edited("nat", all_unsafe), "unsafe_declaration")

    capped = validate_ndjson_bytes(good + b"x\n" * (MAX_COUNTED_ERRORS * 2))
    t.check(len(capped["errors"]) == MAX_REPORTED_ERRORS and capped["errorCount"] == MAX_COUNTED_ERRORS,
            "error reporting is bounded", (len(capped["errors"]), capped["errorCount"]))


def _self_test_files(t: _SelfTest, scratch: str) -> None:
    good = _encode(_valid_export().records)
    export = os.path.join(scratch, "export.ndjson")
    with open(export, "wb") as handle:
        handle.write(good)
    t.check(validate_ndjson_file(export)["ok"], "valid export file")
    link, fifo = os.path.join(scratch, "link.ndjson"), os.path.join(scratch, "fifo.ndjson")
    os.symlink(export, link)
    os.mkfifo(fifo)
    linked_dir = os.path.join(scratch, "linked-dir")
    os.symlink(scratch, linked_dir)

    def code_of(path) -> str:
        started = time.monotonic()
        try:
            verify_canonical_regular_file(path)
        except QuorumError as error:
            t.check(time.monotonic() - started < 5, "path check never blocks", path)
            return error.code
        return "ok"

    t.check(code_of(export) == "ok", "canonical regular file")
    t.check(code_of(link) == "symlink_component", "symlinked file", code_of(link))
    t.check(code_of(os.path.join(linked_dir, "export.ndjson")) == "symlink_component", "symlinked directory")
    t.check(code_of(fifo) == "not_regular_file", "FIFO is rejected before open(2)", code_of(fifo))
    t.check(code_of(scratch) == "not_regular_file", "directory")
    t.check(code_of(os.path.join(export, "below")) == "non_directory_component", "file used as a directory")
    t.check(code_of(os.path.join(scratch, "missing")) == "path_not_found", "missing file")
    for path in ("export.ndjson", scratch + "/./export.ndjson", scratch + "//export.ndjson",
                 scratch + "/../" + os.path.basename(scratch) + "/export.ndjson", "/" + export, "", None):
        t.check(code_of(path) == "non_canonical_path", "non-canonical path", path)
    for path, code in ((link, "symlink_component"), (fifo, "not_regular_file")):
        result = validate_ndjson_file(path)
        t.check(not result["ok"] and result["errors"][0]["code"] == code, "validate_ndjson_file", result)
    try:
        verify_canonical_binary(export)
        t.check(False, "non-executable binary")
    except QuorumError as error:
        t.check(error.code == "not_executable", "non-executable binary", error.code)


def _self_test_classifier(t: _SelfTest) -> None:
    cross = ("declaration mismatch: `_private.Lib.Arith.0.Lib.bound._proof_1` vs "
             "`_private.App.Main.0.Lib.bound._proof_1`")
    hint = classify_omega_comparator_divergence(cross)
    t.check(hint is not None and hint["kind"] == "lean4#16909" and hint["authoritative"] is False
            and hint["modules"] == ["App.Main", "Lib.Arith"], "cross-module omega divergence", hint)
    same = ("declaration mismatch: `_private.Lib.Arith.0.Lib.bound._proof_1` vs "
            "`_private.Lib.Arith.0.Lib.bound._proof_2`")
    t.check(classify_omega_comparator_divergence(same) is None, "same-module names are not a divergence")
    for text in ("", "kernel type mismatch", "_private.Lib.0.x and _private.App.0.y",
                 "(_private.ModA.0.x,_private.ModB.0.y._proof_1)", None, b"bytes"):
        t.check(classify_omega_comparator_divergence(text) is None, "unrelated output", text)
    comma_cross = "(_private.ModA.0.x._proof_1,_private.ModB.0.x._proof_1)"
    comma_hint = classify_omega_comparator_divergence(comma_cross)
    t.check(comma_hint is not None and comma_hint["modules"] == ["ModA", "ModB"],
            "comma-separated cross-module omega divergence", comma_hint)


def _gone(pid: int) -> bool:
    info = _proc_stat(pid)
    return info is None or info[0] == "Z"


def _self_test_quorum(t: _SelfTest, scratch: str) -> None:
    good = _encode(_valid_export().records)
    export = os.path.join(scratch, "quorum.ndjson")
    with open(export, "wb") as handle:
        handle.write(good)
    good_sha = hashlib.sha256(good).hexdigest()
    counter = [0]

    def binary(body: str, *, python: bool = False) -> dict:
        """A stand-in checker with unique bytes: `{"path", "sha256"}`."""
        counter[0] += 1
        text = (f"#!{sys.executable} -I\n" if python else "#!/bin/sh\n") + f"# stand-in {counter[0]}\n" + body
        path = os.path.join(scratch, f"checker-{counter[0]}")
        with open(path, "w", encoding="utf-8") as handle:
            handle.write(text)
        os.chmod(path, 0o700)
        return {"path": path, "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest()}

    def roster(ron="exit 0\n", leche="exit 0\n", lean="exit 0\n", python=()) -> list[dict]:
        """The three required kinds; names in `python` are Python scripts, the rest `/bin/sh`."""
        return [{"name": "ron", "kind": "con-ron", **binary(ron, python="ron" in python)},
                {"name": "leche", "kind": "con-leche", **binary(leche, python="leche" in python)},
                {"name": "lean", "kind": "leanchecker-paranoid", **binary(lean, python="lean" in python)}]

    def run(checkers, **options) -> dict:
        options.setdefault("timeout_sec", 20)
        return run_quorum(options.pop("export", export), checkers, **options)

    def errors_of(report: dict, name: str) -> list[str]:
        return next(c for c in report["checkers"] if c["name"] == name)["errors"]

    def has(errors: list[str], prefix: str) -> bool:
        return any(e.startswith(prefix) for e in errors)

    # `timeout_sec` is validated before anything else happens.
    for bad in (0, -1, float("inf"), float("nan"), True, "5", None):
        try:
            run(roster(), timeout_sec=bad)
            t.check(False, "invalid timeout_sec accepted", bad)
        except ValueError:
            t.check(True, "invalid timeout_sec")

    if not sys.platform.startswith("linux"):
        # No `/proc` or `prctl`: the supervisor cannot contain a checker.
        report = run(roster())
        t.check(not report["accepted"] and all(has(c["errors"], "checker_supervision_unavailable")
                                               for c in report["checkers"]),
                "fails closed without supervision", report["checkers"])
        return

    # Unanimous pass: every kind sees its own argv, cwd and a clean environment.
    probe = 'echo "args=$*"; echo "cwd=$(pwd)"; env | sort\nexit 0\n'
    nanoda = (
        "import json, os, stat, sys\n"
        "config = json.load(open(sys.argv[1]))\n"
        "holder = os.stat(os.path.dirname(sys.argv[1]))\n"
        "ok = (len(sys.argv) == 2 and config['unpermitted_axiom_hard_error'] is True\n"
        "      and config['use_stdin'] is False and stat.S_IMODE(holder.st_mode) == 0o500\n"
        "      and stat.S_IMODE(os.stat(sys.argv[1]).st_mode) == 0o400\n"
        "      and os.path.isfile(config['export_file_path'])\n"
        "      and config['permitted_axioms'] == ['propext', 'Classical.choice', 'Quot.sound']\n"
        "      and dict(os.environ) == {'PATH': '/usr/bin:/bin', 'LC_ALL': 'C', 'LANG': 'C'})\n"
        "sys.exit(0 if ok else 7)\n")
    checkers = roster(probe, probe, probe) + [{"name": "nanoda", "kind": "nanoda_bin", **binary(nanoda, python=True)}]
    saved_canary = os.environ.get("ANNEAL_CANARY_ENV")
    os.environ["ANNEAL_CANARY_ENV"] = "leak"
    try:
        report = run(checkers)
    finally:
        if saved_canary is None:
            os.environ.pop("ANNEAL_CANARY_ENV", None)
        else:
            os.environ["ANNEAL_CANARY_ENV"] = saved_canary
    t.check(report["accepted"] and report["checkersRun"] == 4 and report["exportSha256"] == good_sha
            and not report["requiredKindsOverridden"], "unanimous quorum", report)
    outputs = {c["name"]: c["stdout"].splitlines() for c in report["checkers"]}
    snapshot = outputs["leche"][0][len("args="):]
    t.check(outputs["ron"][0] == f"args=--verified {snapshot}"
            and outputs["lean"][0] == f"args=--silent --from-export {snapshot}"
            and os.path.basename(snapshot) == "export.ndjson"
            and os.path.basename(os.path.dirname(snapshot)).startswith("anneal-quorum-snap-"),
            "checker invocations", outputs)
    cwds = [outputs[name][1][len("cwd="):] for name in ("ron", "leche", "lean")]
    t.check(len(set(cwds)) == 3 and all(os.path.basename(c).startswith("anneal-quorum-work-") for c in cwds)
            and len({os.path.dirname(c) for c in cwds} | {os.path.dirname(os.path.dirname(snapshot))}) == 1
            and not any(os.path.lexists(p) for p in cwds + [snapshot]),
            "independent working directories, removed afterwards", cwds)
    environment = {line.split("=", 1)[0] for line in outputs["ron"][2:]}
    t.check(environment <= {"PATH", "LC_ALL", "LANG", "PWD", "OLDPWD", "SHLVL", "_"}
            and "ANNEAL_CANARY_ENV" not in environment
            and "PATH=/usr/bin:/bin" in outputs["ron"],
            "clean checker environment", outputs["ron"])

    # A rejecting checker fails the quorum; the `lean4#16909` hint is attached
    # to it alone and changes nothing.
    noisy = ("echo 'mismatch: _private.Lib.Arith.0.Lib.bound._proof_1 vs "
             "_private.App.Main.0.Lib.bound._proof_1' >&2\n")
    report = run(roster(ron=noisy + "exit 0\n", leche=noisy + "exit 1\n"))
    by_name = {c["name"]: c for c in report["checkers"]}
    t.check(not report["accepted"] and report["checkersRun"] == 3 and by_name["leche"]["exitCode"] == 1
            and not by_name["leche"]["accepted"] and by_name["ron"]["accepted"] and by_name["lean"]["accepted"],
            "one rejecting checker", report)
    t.check([h["kind"] for h in by_name["leche"]["diagnosticHints"]] == ["lean4#16909"]
            and by_name["ron"]["diagnosticHints"] == [] and by_name["lean"]["diagnosticHints"] == [],
            "omega hint only on the rejecting checker", by_name)
    report = run(roster(lean="kill -SEGV $$\n"))
    t.check(not report["accepted"] and next(c for c in report["checkers"] if c["name"] == "lean")["signal"] == 11,
            "checker killed by a signal", report["checkers"])

    # An invalid export runs no checker at all.
    marker = os.path.join(scratch, "ran-marker")
    touching = roster(*[f"touch {marker}\nexit 0\n"] * 3)
    for label, data in (("lone surrogate", good + b'{"in":%d,"str":{"pre":0,"str":"\\ud800"}}\n'
                         % len(_valid_export().names)),
                        ("duplicate key", good + b'{"ie":0,"ie":0,"bvar":0}\n'),
                        ("missing final LF", good[:-1])):
        bad_export = os.path.join(scratch, "bad.ndjson")
        with open(bad_export, "wb") as handle:
            handle.write(data)
        report = run(touching, export=bad_export)
        t.check(not report["accepted"] and report["checkersRun"] == 0 and report["checkers"] == []
                and report["errors"] == ["export_validation_failed"] and not os.path.exists(marker),
                f"invalid export ({label}) runs no checker", report)
    fifo, link = os.path.join(scratch, "export-fifo"), os.path.join(scratch, "export-link")
    os.mkfifo(fifo)
    os.symlink(export, link)
    for path, code in ((fifo, "not_regular_file"), (link, "symlink_component"), ("relative.ndjson", "non_canonical_path")):
        started = time.monotonic()
        report = run(touching, export=path)
        t.check(report["errors"] == [f"export_rejected:{code}"] and report["checkersRun"] == 0
                and time.monotonic() - started < 5 and not os.path.exists(marker),
                "non-canonical export", report)

    # Roster admission: kinds, names, pinned digests, independent binaries.
    def admission(label: str, checkers, needle: str, **options) -> None:
        report = run(checkers, **options)
        t.check(not report["accepted"] and report["checkersRun"] == 0 and has(report["errors"], needle)
                and not os.path.exists(marker), label, report["errors"])

    base = touching
    same = binary(f"touch {marker}\nexit 0\n")
    admission("duplicate checker binary", [base[0], {**base[1], **same}, {**base[2], **same}],
              "duplicate_checker_binary:leche,lean")
    admission("unknown kind", [base[0], base[1], {**base[2], "kind": "lean4checker"}], "unknown_checker_kind:")
    admission("duplicate kind", base + [{**base[0], "name": "ron2"}], "duplicate_checker_kind:con-ron")
    admission("duplicate name", [base[0], base[1], {**base[2], "name": "ron"}], "duplicate_checker_name:ron")
    admission("empty name", [base[0], base[1], {**base[2], "name": ""}], "empty_checker_name:")
    admission("missing required kind", base[:2], "missing_required_checker:leanchecker-paranoid")
    admission("extra key", [base[0], base[1], {**base[2], "args": "-x"}], "malformed_checker_entry:2")
    admission("roster is not a list", {"ron": base[0]}, "malformed_checker_roster")
    admission("digest mismatch", [base[0], base[1], {**base[2], "sha256": "0" * 64}],
              "checker_binary_sha256_mismatch:lean")
    admission("uppercase digest", [base[0], base[1], {**base[2], "sha256": base[2]["sha256"].upper()}],
              "invalid_checker_sha256:lean")
    plain = binary("exit 0\n")
    os.chmod(plain["path"], 0o600)
    admission("non-executable binary", [base[0], base[1], {**base[2], **plain}],
              "checker_binary_rejected:lean:not_executable")
    binary_link, binary_fifo = os.path.join(scratch, "binary-link"), os.path.join(scratch, "binary-fifo")
    os.symlink(base[2]["path"], binary_link)
    os.mkfifo(binary_fifo, 0o700)
    admission("symlinked binary", [base[0], base[1], {**base[2], "path": binary_link}],
              "checker_binary_rejected:lean:symlink_component")
    started = time.monotonic()
    admission("FIFO binary", [base[0], base[1], {**base[2], "path": binary_fifo}],
              "checker_binary_rejected:lean:not_regular_file")
    t.check(time.monotonic() - started < 5, "a FIFO binary never blocks open(2)")
    admission("relative binary path", [base[0], base[1], {**base[2], "path": "checker"}],
              "checker_binary_rejected:lean:non_canonical_path")
    admission("invalid required_kinds", base, "invalid_required_kinds", required_kinds=["con-ron", "con-ron"])
    admission("unhashable required_kinds entry", base, "invalid_required_kinds", required_kinds=[{}])
    admission("unknown required kind", base, "invalid_required_kinds", required_kinds=["lean4checker"])
    admission("NUL in permitted_axioms", base, "invalid_permitted_axioms", permitted_axioms=["prop\x00ext"])
    admission("required optional kind is missing", base, "missing_required_checker:nanoda_bin",
              required_kinds=list(KNOWN_KINDS))
    report = run(roster()[:1], required_kinds=("con-ron",))
    t.check(report["accepted"] and report["requiredKindsOverridden"] and report["requiredKinds"] == ["con-ron"],
            "explicit required_kinds override is recorded", report)

    # Snapshot integrity: content, modes and hard links, judged before the
    # working directory is removed; later checkers get a clean snapshot.
    verify = ("import hashlib, os, stat, sys\n"
              "path = sys.argv[-1]\n"
              f"clean = hashlib.sha256(open(path, 'rb').read()).hexdigest() == '{good_sha}'\n"
              "modes = (stat.S_IMODE(os.stat(path).st_mode), stat.S_IMODE(os.stat(os.path.dirname(path)).st_mode))\n"
              "sys.exit(0 if clean and modes == (0o400, 0o500) and os.stat(path).st_nlink == 1 else 9)\n")
    for label, attack, detail in (
            ("rewritten", 'chmod 700 "$(dirname "$1")"; chmod 600 "$1"; echo forged > "$1"\n', "mode"),
            ("rewritten with restored modes",
             'chmod 600 "$1"; echo forged > "$1"; chmod 400 "$1"\n', "file_content_changed"),
            ("chmod file", 'chmod 444 "$1"\n', "file_mode=444"),
            ("chmod directory", 'chmod 700 "$(dirname "$1")"\n', "directory_mode=700"),
            ("hard link", 'ln "$1" ./parked\n', "file_nlink=2"),
            ("extra entry", 'd="$(dirname "$1")"; chmod 700 "$d"; touch "$d/extra"; chmod 500 "$d"\n',
             "directory_entries_changed"),
            ("replaced file",
             'd="$(dirname "$1")"; chmod 700 "$d"; cp "$1" "$d/copy"; mv -f "$d/copy" "$1"; chmod 500 "$d"\n',
             "file_replaced")):
        report = run(roster(leche=attack + "exit 0\n", lean=verify, python=("lean",)))
        by_name = {c["name"]: c for c in report["checkers"]}
        t.check(not report["accepted"] and has(by_name["leche"]["errors"], "checker_tampered_snapshot:")
                and detail in ",".join(by_name["leche"]["errors"])
                and by_name["leche"]["exitCode"] == 0 and by_name["ron"]["accepted"]
                and by_name["lean"]["accepted"] and by_name["lean"]["exitCode"] == 0,
                f"snapshot tamper ({label}) is charged and repaired", report["checkers"])

    # Binary integrity: content, mode, and unlink+replace, before and after
    # every checker.
    for label, attack, drift in (
            ("rewrite", "printf '#!/bin/sh\\nexit 0\\n# forged\\n' > {victim}\n", "content"),
            ("chmod", "chmod 755 {victim}\n", "mode=755"),
            ("unlink and replace",
             "rm -f {victim} && printf '#!/bin/sh\\nexit 0\\n' > {victim} && chmod 700 {victim}\n",
             "path_replaced")):
        checkers = roster()
        checkers[0] = {**checkers[0], **binary(attack.format(victim=checkers[2]["path"]) + "exit 0\n")}
        report = run(checkers)
        by_name = {c["name"]: c for c in report["checkers"]}
        t.check(not report["accepted"]
                and by_name["ron"]["errors"] == [f"checker_modified_quorum_binaries:lean:{drift}"]
                and by_name["leche"]["accepted"]
                and by_name["lean"]["errors"] == [f"checker_binary_modified_since_verification:{drift}"]
                and not by_name["lean"]["ran"] and report["checkersRun"] == 2,
                f"binary {label} tamper is charged and the binary is refused", report["checkers"])

    # `nanoda_bin` config integrity: tampering with config.json is caught before
    # cleanup.
    nanoda_tamper = 'chmod 444 "$1"\nexit 0\n'
    report = run(roster() + [{"name": "nanoda", "kind": "nanoda_bin", **binary(nanoda_tamper)}])
    by_name = {c["name"]: c for c in report["checkers"]}
    t.check(not report["accepted"] and has(by_name["nanoda"]["errors"], "checker_tampered_config:file_mode=444"),
            "nanoda config tamper is rejected", report["checkers"])

    # A directory swapped for a symlink is never followed when it is cleaned
    # up (`chmod` and `os.walk` follow a symlinked root): neither the snapshot
    # directory nor the checker's own working directory.
    victim, inner = os.path.join(scratch, "victim"), os.path.join(scratch, "victim", "inner")
    os.makedirs(inner)
    for path in (inner, victim):
        os.chmod(path, 0o755)

    def victim_intact() -> bool:
        return [stat.S_IMODE(os.lstat(p).st_mode) for p in (victim, inner)] == [0o755, 0o755]

    swap_snapshot = f'd="$(dirname "$1")"; chmod 700 "$d"; rm -rf "$d"; ln -s {victim} "$d"\nexit 0\n'
    report = run(roster(leche=swap_snapshot, lean=verify, python=("lean",)))
    by_name = {c["name"]: c for c in report["checkers"]}
    t.check(not report["accepted"]
            and by_name["leche"]["errors"] == ["checker_tampered_snapshot:directory_replaced"]
            and by_name["lean"]["accepted"] and victim_intact(),
            "snapshot directory swapped for a symlink is charged, repaired and not followed", report["checkers"])
    swap_cwd = f'w="$(pwd)"; cd /; rm -rf "$w"; ln -s {victim} "$w"\nexit 0\n'
    report = run(roster(ron=swap_cwd))
    by_name = {c["name"]: c for c in report["checkers"]}
    t.check(not report["accepted"] and by_name["ron"]["errors"] == ["checker_replaced_working_directory"]
            and by_name["leche"]["accepted"] and by_name["lean"]["accepted"] and victim_intact(),
            "working directory swapped for a symlink is charged and not followed", report["checkers"])
    report = run(roster(ron='rmdir "$(pwd)"\nexit 0\n'))
    t.check(not report["accepted"] and errors_of(report, "ron") == ["checker_replaced_working_directory"],
            "removed working directory is charged", report["checkers"])

    # Nested `chmod 0000` directories (including beyond PATH_MAX = 4096 bytes),
    # symlinks inside `chmod 0000` subdirs, hard links to external files, and
    # swapped `nanoda_bin` config directories are all cleaned safely without
    # modifying outside targets or leaving temp dirs behind.
    outside_file = os.path.join(scratch, "outside-hardlink-target")
    with open(outside_file, "w", encoding="utf-8") as handle:
        handle.write("keep")
    os.chmod(outside_file, 0o644)
    nasty_work = (
        "import os, sys\n"
        f"os.link({outside_file!r}, 'hardlinked')\n"
        "os.mkdir('locked_sym')\n"
        f"os.symlink({victim!r}, os.path.join('locked_sym', 'vlink'))\n"
        "os.chmod('locked_sym', 0)\n"
        "root = os.getcwd()\n"
        "for _ in range(550):\n"
        "    os.mkdir('abcdefgh')\n"
        "    os.chdir('abcdefgh')\n"
        "os.mkdir('leaf')\n"
        "open(os.path.join('leaf', 'f'), 'w').close()\n"
        "os.chmod('leaf', 0)\n"
        "os.chdir(root)\n"
        "os.chmod(root, 0)\n"
        "sys.exit(0)\n")
    report = run(roster(ron=nasty_work, python=("ron",)))
    t.check(report["accepted"] and victim_intact()
            and stat.S_IMODE(os.lstat(outside_file).st_mode) == 0o644
            and os.lstat(outside_file).st_nlink == 1,
            "PATH_MAX chmod-0000 dir, locked symlink, and hard link cleaned safely",
            (report["checkers"], oct(stat.S_IMODE(os.lstat(outside_file).st_mode)), os.lstat(outside_file).st_nlink))
    swap_conf = f'd="$(dirname "$1")"; chmod 700 "$d"; rm -rf "$d"; ln -s {victim} "$d"\nexit 0\n'
    report = run(roster() + [{"name": "nanoda", "kind": "nanoda_bin", **binary(swap_conf)}])
    by_name = {c["name"]: c for c in report["checkers"]}
    t.check(not report["accepted"] and by_name["nanoda"]["errors"] == ["checker_tampered_config:directory_replaced"]
            and victim_intact(),
            "nanoda config directory swapped for a symlink is charged and not followed", report["checkers"])

    # The quorum process is out of reach of its checkers, which run as the same
    # user: not dumpable while one can be alive, and as before afterwards.
    dumpable_before = _dumpable()
    spy = f"if cat /proc/{os.getpid()}/environ > /dev/null 2>&1; then exit 9; fi\nexit 0\n"
    report = run(roster(lean=spy))
    t.check(report["accepted"] and dumpable_before is not None and _dumpable() == dumpable_before,
            "checkers cannot read the quorum process through /proc", (report["checkers"], dumpable_before, _dumpable()))

    # Nor through another thread's quorum: `dumpable` is the whole process's.
    # A quorum that started first and finishes first would restore it under
    # the checker of a later one that found the process non-dumpable already
    # (and so restores nothing), unless the two take turns.
    if dumpable_before == 1:
        slow_spy = f"sleep 1\nif cat /proc/{os.getpid()}/environ > /dev/null 2>&1; then exit 9; fi\nexit 0\n"
        turns = {"first": roster(ron="sleep 0.3\nexit 0\n"), "later": roster(ron=slow_spy)}
        concurrent: dict[str, dict] = {}
        threads = [threading.Thread(target=lambda name=name: concurrent.update({name: run(turns[name])}))
                   for name in turns]
        threads[0].start()
        time.sleep(0.1)
        threads[1].start()
        for thread in threads:
            thread.join()
        t.check(set(concurrent) == set(turns) and all(r["accepted"] for r in concurrent.values())
                and _dumpable() == 1,
                "a quorum that finished does not expose the process to another thread's checkers",
                ({name: r["checkers"] for name, r in concurrent.items()}, _dumpable()))

    # Containment: a daemon in its own session is killed and reaped.
    pid_file = os.path.join(scratch, "daemon.pid")
    daemon = ("import os, sys, time\n"
              "first = os.fork()\n"
              "if first == 0:\n"
              "    os.setsid()\n"
              "    if os.fork() == 0:\n"
              f"        open('{pid_file}', 'w').write(str(os.getpid()))\n"
              "        time.sleep(600)\n"
              "    os._exit(0)\n"
              "os.waitpid(first, 0)\n"
              f"while not os.path.exists('{pid_file}') or not open('{pid_file}').read():\n"
              "    time.sleep(0.01)\n"
              "sys.exit(0)\n")
    started = time.monotonic()
    report = run(roster(ron=daemon, python=("ron",)))
    daemon_pid = int(open(pid_file).read())
    by_name = {c["name"]: c for c in report["checkers"]}
    t.check(report["accepted"] and by_name["ron"]["killedProcesses"] >= 1 and _gone(daemon_pid)
            and time.monotonic() - started < 20, "daemonized descendant is contained", report["checkers"])

    # A checker that outlives `timeout_sec` is killed with its whole group.
    sleeper_file = os.path.join(scratch, "sleeper.pid")
    report = run(roster(leche=f"echo $$ > {sleeper_file}\nsleep 600 &\nsleep 600\n"), timeout_sec=1)
    by_name = {c["name"]: c for c in report["checkers"]}
    t.check(not report["accepted"] and by_name["leche"]["errors"] == ["checker_timed_out"]
            and by_name["leche"]["timedOut"] and by_name["leche"]["exitCode"] is None
            and by_name["lean"]["accepted"] and _gone(int(open(sleeper_file).read())),
            "timeout kills the checker", report["checkers"])

    # A supervisor that is stopped by its checker: its whole subtree is killed
    # before it is, and no later checker runs.
    stopped_file = os.path.join(scratch, "stopped.pid")
    stopper = f"echo $$ > {stopped_file}\nsleep 600 &\necho $! >> {stopped_file}\nkill -STOP $PPID\nsleep 600\n"
    started = time.monotonic()
    report = run(roster(ron=stopper), timeout_sec=1, supervisor_grace_sec=1)
    by_name = {c["name"]: c for c in report["checkers"]}
    survivors = [int(p) for p in open(stopped_file).read().split()]
    t.check(not report["accepted"] and len(survivors) == 2 and all(_gone(p) for p in survivors)
            and by_name["ron"]["errors"] == ["checker_supervisor_failed:hard_deadline_exceeded"]
            and all(by_name[n]["errors"] == ["quorum_aborted_uncontained_checker:ron"] and not by_name[n]["ran"]
                    for n in ("leche", "lean"))
            and report["checkersRun"] == 1 and time.monotonic() - started < 15,
            "stopped supervisor: subtree killed, quorum aborted", report["checkers"])

    # A supervisor that is killed by its checker: no authenticated report,
    # any lingering child in a working-directory subdir is swept by
    # `_kill_by_cwd`, and the quorum process stays non-dumpable on return while
    # uncontained descendants could still exist.
    sub_pid_file = os.path.join(scratch, "subdir-sleeper.pid")
    kill_sup = (f"mkdir sub && cd sub\n"
                "sleep 600 &\n"
                f"echo $! > {sub_pid_file}\n"
                "kill -KILL $PPID\n"
                "exit 0\n")
    report = run(roster(leche=kill_sup), supervisor_grace_sec=2)
    by_name = {c["name"]: c for c in report["checkers"]}
    sub_pid = int(open(sub_pid_file).read().strip())
    wait_until = time.monotonic() + 2.0
    while not _gone(sub_pid) and time.monotonic() < wait_until:
        time.sleep(0.01)
    t.check(not report["accepted"] and by_name["ron"]["accepted"]
            and has(by_name["leche"]["errors"], "checker_supervisor_failed:")
            and by_name["lean"]["errors"] == ["quorum_aborted_uncontained_checker:leche"]
            and not by_name["lean"]["ran"] and report["checkersRun"] == 2
            and _gone(sub_pid) and _dumpable() == 0,
            "killed supervisor aborts remaining checkers, sweeps subdir child, and stays non-dumpable",
            (report["checkers"], sub_pid, _dumpable()))

    # A supervisor that has already been reaped when the hard deadline passes:
    # its PID may have been reused, so nothing is signalled by that number.
    real_drain, real_kill_tree, signalled = _drain, _kill_process_tree, []

    def reaped_then_deadline(proc, streams, hard_deadline):
        real_drain(proc, streams, hard_deadline)
        proc.wait()
        return "hard_deadline"

    globals().update(_drain=reaped_then_deadline, _kill_process_tree=lambda pid, rounds=500: signalled.append(pid))
    try:
        report = run(roster())
    finally:
        globals().update(_drain=real_drain, _kill_process_tree=real_kill_tree)
    by_name = {c["name"]: c for c in report["checkers"]}
    t.check(not report["accepted"] and signalled == [] and report["checkersRun"] == 1
            and by_name["ron"]["errors"] == ["checker_supervisor_failed:hard_deadline_exceeded"]
            and by_name["lean"]["errors"] == ["quorum_aborted_uncontained_checker:ron"],
            "a reaped supervisor's PID is never signalled", (signalled, report["checkers"]))

    # A process whose thread-group leader exited while another thread runs on
    # reads `Z` in `/proc/<pid>/stat` and has no `/proc/<pid>/cwd`, yet it is
    # alive. No sweep takes it for a zombie, and each of them kills it.
    linger_script = os.path.join(scratch, "linger.py")
    with open(linger_script, "w", encoding="utf-8") as handle:
        handle.write(
            "import ctypes, os, signal, sys, threading, time\n"
            "marker, action = sys.argv[1], sys.argv[2]\n"
            "null = os.open(os.devnull, os.O_WRONLY)\n"
            "os.dup2(null, 1)\n"
            "os.dup2(null, 2)\n"
            "def note(text):\n"
            "    with open(marker + '.tmp', 'w') as handle:\n"
            "        handle.write(text)\n"
            "    os.rename(marker + '.tmp', marker)\n"
            "def linger():\n"
            "    while open('/proc/self/stat', 'rb').read().rpartition(b') ')[2][:1] != b'Z':\n"
            "        time.sleep(0.005)\n"
            "    note(str(os.getpid()))\n"
            "    if action == 'kill-parent':\n"
            "        os.kill(os.getppid(), signal.SIGKILL)\n"
            "    time.sleep(600)\n"
            "try:\n"
            "    leave = ctypes.CDLL(None).pthread_exit\n"
            "except (AttributeError, OSError):\n"
            "    note('unsupported')\n"
            "    os._exit(0)\n"
            "threading.Thread(target=linger).start()\n"
            "leave(None)\n")

    def lingering_pid(marker: str, alive=lambda: False) -> int | None:
        """The PID a `linger.py` process reported, or `None` where the leader of a
        thread group cannot exit on its own (no `pthread_exit`)."""
        deadline = time.monotonic() + 20
        while not os.path.exists(marker):
            if time.monotonic() >= deadline or not alive():
                return None
            time.sleep(0.01)
        with open(marker, encoding="utf-8") as handle:
            text = handle.read()
        return int(text) if text.isdigit() else None

    def wait_gone(pid: int, seconds: float = 2.0) -> bool:
        deadline = time.monotonic() + seconds
        while not _gone(pid) and time.monotonic() < deadline:
            time.sleep(0.01)
        return _gone(pid)

    tree_marker = os.path.join(scratch, "linger-tree.pid")
    tree = subprocess.Popen(
        [sys.executable, "-I", "-c",
         "import os, sys\n"
         "child = os.fork()\n"
         "if child == 0:\n"
         "    os.execv(sys.executable, [sys.executable, '-I', *sys.argv[1:], 'stay'])\n"
         "os.waitpid(child, 0)\n", linger_script, tree_marker],
        stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)
    try:
        tree_pid = lingering_pid(tree_marker, lambda: tree.poll() is None)
        tree_stat = None if tree_pid is None else _proc_stat(tree_pid)
        _kill_process_tree(tree.pid)
    finally:
        tree.kill()
        tree.wait()
    if tree_pid is not None:
        t.check(tree_stat is not None and tree_stat[0] == "L" and wait_gone(tree_pid),
                "process with an exited thread-group leader is alive, and killed with its tree",
                (tree_stat, _proc_stat(tree_pid)))

        grand_marker = os.path.join(scratch, "linger-grandchild.pid")
        grandchild = (
            "import os, sys, time\n"
            "child = os.fork()\n"
            "if child == 0:\n"
            f"    os.execv(sys.executable, [sys.executable, '-I', {linger_script!r}, {grand_marker!r}, 'stay'])\n"
            f"while not os.path.exists({grand_marker!r}) and os.waitpid(child, os.WNOHANG)[0] == 0:\n"
            "    time.sleep(0.01)\n"
            "sys.exit(0)\n")
        report = run(roster(ron=grandchild, python=("ron",)))
        by_name = {c["name"]: c for c in report["checkers"]}
        grand_pid = lingering_pid(grand_marker)
        t.check(report["accepted"] and grand_pid is not None and by_name["ron"]["killedProcesses"] >= 1
                and _gone(grand_pid),
                "descendant with an exited thread-group leader is killed by the supervisor",
                (report["checkers"], grand_pid))

        killer_marker = os.path.join(scratch, "linger-killer.pid")
        killer = ("import os, sys\n"
                  f"os.execv(sys.executable, [sys.executable, '-I', {linger_script!r}, {killer_marker!r}, "
                  "'kill-parent'])\n")
        report = run(roster(ron=killer, python=("ron",)), supervisor_grace_sec=2)
        by_name = {c["name"]: c for c in report["checkers"]}
        killer_pid = lingering_pid(killer_marker)
        t.check(not report["accepted"] and killer_pid is not None
                and has(by_name["ron"]["errors"], "checker_supervisor_failed:") and wait_gone(killer_pid),
                "checker with an exited thread-group leader is found by its working directory",
                (report["checkers"], killer_pid))

    # An ignored SIGCHLD is inherited across `exec`: the kernel then discards
    # every exit status and `subprocess` reads a rejecting checker as exit 0.
    # This process runs no checker that way, the supervisor restores the
    # default for itself, and so does the command line.
    rejecting = roster(leche="exit 1\n")
    previous_sigchld = signal.signal(signal.SIGCHLD, signal.SIG_IGN)
    try:
        report = run(rejecting)
    finally:
        signal.signal(signal.SIGCHLD, previous_sigchld)
    t.check(not report["accepted"] and report["checkersRun"] == 0
            and report["errors"] == ["checker_supervision_unavailable:sigchld_ignored"],
            "no checker runs while SIGCHLD is ignored", report)
    ignore_sigchld = ("import os, signal, sys\n"
                      "signal.signal(signal.SIGCHLD, signal.SIG_IGN)\n"
                      "os.execv(sys.executable, [sys.executable, *sys.argv[1:]])\n")
    null_fds = [os.open(os.devnull, os.O_RDWR) for _ in range(3)]
    try:
        spec = {"argv": ["/bin/sh", "-c", "exit 3"], "cwd": scratch, "env": _CLEAN_ENV,
                "stdout_fd": null_fds[0], "stderr_fd": null_fds[1], "binary_fd": null_fds[2],
                "timeout": 20, "sweep": 1}
        finished = subprocess.run(
            [sys.executable, "-I", "-S", "-c", ignore_sigchld, "-I", "-S", "-c", _SUPERVISOR_SOURCE],
            input=b"token\n" + json.dumps(spec).encode("ascii"), capture_output=True, timeout=60,
            pass_fds=null_fds, check=False)
    finally:
        for fd in null_fds:
            os.close(fd)
    try:
        supervised = json.loads(finished.stdout)
    except ValueError:
        supervised = None
    t.check(finished.returncode == 0 and type(supervised) is dict and supervised.get("token") == "token"
            and supervised.get("exit_code") == 3 and supervised.get("leftover_processes") == 0,
            "supervisor reports the real exit status under an inherited ignored SIGCHLD",
            (finished.returncode, finished.stdout[-400:], finished.stderr[-400:]))
    sigchld_request = os.path.join(scratch, "sigchld-request.json")
    with open(sigchld_request, "w", encoding="utf-8") as handle:
        json.dump({"export": export, "checkers": rejecting, "timeoutSec": 20}, handle)
    finished = subprocess.run(
        [sys.executable, "-I", "-c", ignore_sigchld, "-B", os.path.abspath(__file__), "--quorum-check",
         sigchld_request], capture_output=True, text=True, timeout=120, check=False)
    try:
        by_name = {c["name"]: c for c in json.loads(finished.stdout)["checkers"]}
    except (ValueError, KeyError, TypeError):
        by_name = {}
    t.check(finished.returncode == 1 and set(by_name) == {"ron", "leche", "lean"}
            and by_name["leche"]["ran"] and by_name["leche"]["exitCode"] == 1 and not by_name["leche"]["accepted"]
            and by_name["ron"]["accepted"] and by_name["lean"]["accepted"],
            "command line rejects with the real exit status under an inherited ignored SIGCHLD",
            (finished.returncode, finished.stdout[-800:], finished.stderr[-400:]))

    # A non-default SIGCHLD handler (which could reap children asynchronously)
    # is also refused by `run_quorum`, and `ECHILD` during supervision fails
    # closed as `child_status_discarded` without signalling the reaped PID.
    previous_sigchld = signal.signal(signal.SIGCHLD, lambda _s, _f: None)
    try:
        report = run(rejecting)
    finally:
        signal.signal(signal.SIGCHLD, previous_sigchld)
    t.check(not report["accepted"] and report["checkersRun"] == 0
            and report["errors"] == ["checker_supervision_unavailable:sigchld_not_default"],
            "no checker runs while a custom SIGCHLD handler is installed", report)

    real_waitpid, real_kill_tree, echild_signalled = os.waitpid, _kill_process_tree, []

    def echild_waitpid(pid, options):
        if options == os.WNOHANG:
            # Reap the child first so the test leaks no zombie, then mimic
            # `SA_NOCLDWAIT` / external reaping by raising `ChildProcessError`.
            with contextlib.suppress(ChildProcessError):
                real_waitpid(pid, 0)
            raise ChildProcessError(errno.ECHILD, "No child processes")
        return real_waitpid(pid, options)

    os.waitpid = echild_waitpid
    globals().update(_kill_process_tree=lambda pid, rounds=500: echild_signalled.append(pid))
    try:
        report = run(roster())
    finally:
        os.waitpid = real_waitpid
        globals().update(_kill_process_tree=real_kill_tree)
    by_name = {c["name"]: c for c in report["checkers"]}
    t.check(not report["accepted"] and echild_signalled == [] and report["checkersRun"] == 1
            and by_name["ron"]["errors"] == ["checker_supervisor_failed:child_status_discarded"]
            and by_name["lean"]["errors"] == ["quorum_aborted_uncontained_checker:ron"],
            "ECHILD during supervisor wait fails closed without signalling the PID",
            (echild_signalled, report["checkers"]))

    # The kernel's disposition counts, not what Python remembers of it. C code
    # that ignores SIGCHLD, or that sets `SA_NOCLDWAIT` under the default
    # handler, leaves `signal.getsignal` at `SIG_DFL`: no checker runs then
    # either, and `signal.signal(SIGCHLD, SIG_DFL)` (the command line, the
    # supervisor) clears both.
    import ctypes
    import io
    libc = ctypes.CDLL(None, use_errno=True)
    libc.signal.argtypes = [ctypes.c_int, ctypes.c_void_p]
    libc.signal.restype = ctypes.c_void_p
    libc.syscall.argtypes = [ctypes.c_long, ctypes.c_int, ctypes.c_void_p,
                             ctypes.c_void_p, ctypes.c_size_t]
    libc.syscall.restype = ctypes.c_long

    def c_level_ignore() -> bool:
        libc.signal(signal.SIGCHLD, 1)  # `SIG_IGN`
        return True

    def c_level_nocldwait() -> bool:
        if _RT_SIGACTION_NR is None:
            return False
        action = ctypes.create_string_buffer(32)  # Handler 0: `SIG_DFL`.
        action[8:16] = _SA_NOCLDWAIT.to_bytes(8, sys.byteorder)
        return libc.syscall(_RT_SIGACTION_NR, signal.SIGCHLD, action, None, 8) == 0

    def kernel_discards_status() -> bool:
        """Whether the kernel discards the exit status of a child right now.
        This asks no structure layout: it is what the guard exists for."""
        probe = subprocess.Popen(["/bin/sh", "-c", "exit 0"], stdin=subprocess.DEVNULL)
        try:
            _, status = os.waitpid(probe.pid, 0)
        except ChildProcessError:
            probe.returncode = -1
            return True
        probe.returncode = os.waitstatus_to_exitcode(status)
        return False

    t.check(not kernel_discards_status(), "the kernel keeps exit statuses by default")
    for label, install, reason in (("ignored", c_level_ignore, "sigchld_ignored"),
                                   ("SA_NOCLDWAIT", c_level_nocldwait, "sigchld_nocldwait")):
        try:
            installed = install()
            python_view = signal.getsignal(signal.SIGCHLD)
            discarded = installed and kernel_discards_status()
            report = run(rejecting) if installed else None
        finally:
            signal.signal(signal.SIGCHLD, signal.SIG_DFL)
        if installed:
            t.check(discarded and python_view == signal.SIG_DFL
                    and not report["accepted"] and report["checkersRun"] == 0
                    and report["errors"] == [f"checker_supervision_unavailable:{reason}"]
                    and _sigchld_problem() is None and not kernel_discards_status(),
                    f"no checker runs while C code has SIGCHLD {label}",
                    (discarded, python_view, report, _sigchld_problem()))
        captured = io.StringIO()
        try:
            installed = install()
            with contextlib.redirect_stdout(captured):
                exit_code = main(["--quorum-check", sigchld_request])
        finally:
            signal.signal(signal.SIGCHLD, signal.SIG_DFL)
        try:
            by_name = {c["name"]: c for c in json.loads(captured.getvalue())["checkers"]}
        except (ValueError, KeyError, TypeError):
            by_name = {}
        if installed:
            t.check(exit_code == 1 and set(by_name) == {"ron", "leche", "lean"}
                    and by_name["leche"]["exitCode"] == 1 and not by_name["leche"]["accepted"]
                    and by_name["ron"]["accepted"] and by_name["lean"]["accepted"],
                    f"command line reads the real exit status after C code had SIGCHLD {label}",
                    (exit_code, captured.getvalue()[-800:]))

    # A disposition that changes after the check (another thread, C code)
    # makes the kernel itself discard the supervisor's status. Nothing is
    # accepted, and the PID that may be someone else's is not signalled.
    real_problem, discarded_signalled = _sigchld_problem, []
    globals().update(_sigchld_problem=lambda: None,
                     _kill_process_tree=lambda pid, rounds=500: discarded_signalled.append(pid))
    try:
        c_level_ignore()
        report = run(roster())
    finally:
        signal.signal(signal.SIGCHLD, signal.SIG_DFL)
        globals().update(_sigchld_problem=real_problem, _kill_process_tree=real_kill_tree)
    by_name = {c["name"]: c for c in report["checkers"]}
    t.check(not report["accepted"] and discarded_signalled == [] and report["checkersRun"] == 1
            and by_name["ron"]["errors"] == ["checker_supervisor_failed:child_status_discarded"]
            and by_name["lean"]["errors"] == ["quorum_aborted_uncontained_checker:ron"],
            "a status the kernel discarded mid-run fails closed without signalling the PID",
            (discarded_signalled, report["checkers"]))

    # Unreadable `/proc` or a failing/disagreeing `rt_sigaction` fails closed.
    real_proc_sig, real_kern_sig = _proc_sigchld, _kernel_sigchld
    for label, patch_map in (
            ("unreadable /proc", {"_proc_sigchld": lambda: None}),
            ("failing rt_sigaction", {"_kernel_sigchld": lambda: None}),
            ("disagreeing rt_sigaction", {"_kernel_sigchld": lambda: (1, 0)})):
        if label != "unreadable /proc" and not _SIGACTION_KNOWN:
            continue
        globals().update(**patch_map)
        try:
            verdict = _sigchld_problem()
        finally:
            globals().update(_proc_sigchld=real_proc_sig, _kernel_sigchld=real_kern_sig)
        t.check(verdict == "sigchld_unverifiable",
                f"SIGCHLD guard fails closed on {label}", verdict)

    # Partial `os.pipe()` failure in `_run_supervised` leaks no descriptors.
    real_os_pipe, pipe_calls = os.pipe, [0]

    def failing_pipe():
        pipe_calls[0] += 1
        if pipe_calls[0] == 3:
            raise OSError(errno.EMFILE, "Too many open files")
        return real_os_pipe()

    pipe_open_before = len(os.listdir("/proc/self/fd"))
    os.pipe = failing_pipe
    try:
        pipe_report = run(roster())
    finally:
        os.pipe = real_os_pipe
    pipe_leaked = len(os.listdir("/proc/self/fd")) - pipe_open_before
    pipe_by_name = {c["name"]: c for c in pipe_report["checkers"]}
    t.check(not pipe_report["accepted"] and pipe_leaked == 0
            and has(pipe_by_name["ron"]["errors"], "checker_supervision_unavailable:")
            and pipe_by_name["leche"]["accepted"] and pipe_by_name["lean"]["accepted"],
            "partial os.pipe() failure leaks no descriptors",
            (pipe_leaked, pipe_report["checkers"]))

    # A supervisor that loses its checker's exit status says so. It never
    # reports exit code 0, which is what an accepting checker looks like. Here
    # the line that restores its default disposition ignores SIGCHLD instead.
    real_supervisor = _SUPERVISOR_SOURCE
    deaf_supervisor = real_supervisor.replace("signal.signal(signal.SIGCHLD, signal.SIG_DFL)",
                                              "signal.signal(signal.SIGCHLD, signal.SIG_IGN)")
    globals().update(_SUPERVISOR_SOURCE=deaf_supervisor)
    try:
        report = run(roster())
    finally:
        globals().update(_SUPERVISOR_SOURCE=real_supervisor)
    by_name = {c["name"]: c for c in report["checkers"]}
    t.check(deaf_supervisor != real_supervisor and not report["accepted"] and report["checkersRun"] == 1
            and by_name["ron"]["exitCode"] is None
            and by_name["ron"]["errors"] == ["checker_supervisor_failed:checker_status_discarded"]
            and by_name["lean"]["errors"] == ["quorum_aborted_uncontained_checker:ron"],
            "a supervisor that lost its checker's exit status never reports exit code 0",
            report["checkers"])

    # Cleanup holds one descriptor, not one per level: a tree deeper than
    # `RLIMIT_NOFILE` (with a `chmod 0000` leaf) is removed as well.
    import resource
    deep = os.path.join(scratch, "deeper-than-nofile")
    os.mkdir(deep)
    level = os.open(deep, os.O_RDONLY | os.O_DIRECTORY)
    try:
        for _ in range(160):
            os.mkdir("d", dir_fd=level)
            below = os.open("d", os.O_RDONLY | os.O_DIRECTORY, dir_fd=level)
            os.close(level)
            level = below
        os.mkdir("locked", dir_fd=level)
        os.close(os.open("locked/f", os.O_WRONLY | os.O_CREAT, 0o600, dir_fd=level))
        os.chmod("locked", 0, dir_fd=level)
    finally:
        os.close(level)
    soft_nofile, hard_nofile = resource.getrlimit(resource.RLIMIT_NOFILE)
    resource.setrlimit(resource.RLIMIT_NOFILE, (64, hard_nofile))
    try:
        _remove_tree(deep)
    finally:
        resource.setrlimit(resource.RLIMIT_NOFILE, (soft_nofile, hard_nofile))
    t.check(not os.path.lexists(deep), "tree deeper than RLIMIT_NOFILE is removed")

    # On Linux (`dir_fd` + `O_PATH` + `/proc/self/fd`), `_remove_tree` never
    # falls back to path-based `_make_removable` or `shutil.rmtree` when
    # `_empty_directory` aborts on a rearranged tree or when `root` is swapped
    # for a symlink mid-cleanup. A traversal that was cut short starts over
    # from the root instead, so the rest of the tree is not left behind.
    fallback_calls: list[str] = []
    real_make_rem, real_rmtree = _make_removable, shutil.rmtree
    rearranged = os.path.join(scratch, "rearranged-root")
    sub = os.path.join(rearranged, "sub")
    moved_parent = os.path.join(scratch, "moved-parent")
    moved_sub = os.path.join(moved_parent, "sub")
    os.makedirs(sub)
    os.mkdir(moved_parent)
    keep_file = os.path.join(rearranged, "keep")
    with open(keep_file, "w", encoding="utf-8") as handle:
        handle.write("untouched\n")
    real_listdir = os.listdir
    root_id = (os.lstat(rearranged).st_dev, os.lstat(rearranged).st_ino)
    sub_id = (os.lstat(sub).st_dev, os.lstat(sub).st_ino)
    moved_once = False

    def move_on_sub_listdir(target):
        nonlocal moved_once
        entries = real_listdir(target)
        if isinstance(target, int):
            st = os.fstat(target)
            if (st.st_dev, st.st_ino) == root_id:
                # Ensure `sub` is popped before `keep` regardless of dirent
                # order.
                return ["keep", "sub"]
            if not moved_once and (st.st_dev, st.st_ino) == sub_id:
                moved_once = True
                os.rename(sub, moved_sub)
        return entries

    os.listdir = move_on_sub_listdir
    globals().update(_make_removable=lambda p: fallback_calls.append(f"make_removable:{p}"))
    shutil.rmtree = lambda p, *a, **kw: fallback_calls.append(f"rmtree:{p}")
    try:
        _remove_tree(rearranged)
    finally:
        os.listdir = real_listdir
        globals().update(_make_removable=real_make_rem)
        shutil.rmtree = real_rmtree
    t.check(moved_once and fallback_calls == [] and os.path.isdir(moved_sub)
            and not os.path.lexists(rearranged),
            "rearranged tree is removed by a second descriptor-relative pass, never a path-based one",
            (moved_once, fallback_calls, os.path.isdir(moved_sub), os.path.lexists(rearranged)))
    _remove_tree(moved_parent)

    # A tree that is rearranged under every traversal is given up on after
    # `_CLEANUP_PASSES` of them, again without a path-based step.
    restless = os.path.join(scratch, "restless-root")
    restless_out = os.path.join(scratch, "restless-out")
    os.makedirs(os.path.join(restless, "sub"))
    os.mkdir(restless_out)
    restless_id = (os.lstat(restless).st_dev, os.lstat(restless).st_ino)
    passes = 0

    def always_move(target):
        nonlocal passes
        if isinstance(target, int):
            st = os.fstat(target)
            if (st.st_dev, st.st_ino) == restless_id:
                passes += 1
            elif os.path.isdir(os.path.join(restless, "sub")):
                os.rename(os.path.join(restless, "sub"), os.path.join(restless_out, f"sub-{passes}"))
                os.mkdir(os.path.join(restless, "sub"))
        return real_listdir(target)

    os.listdir = always_move
    globals().update(_make_removable=lambda p: fallback_calls.append(f"make_removable:{p}"))
    shutil.rmtree = lambda p, *a, **kw: fallback_calls.append(f"rmtree:{p}")
    try:
        _remove_tree(restless)
    finally:
        os.listdir = real_listdir
        globals().update(_make_removable=real_make_rem)
        shutil.rmtree = real_rmtree
    t.check(passes == _CLEANUP_PASSES and fallback_calls == [] and os.path.isdir(restless)
            and sorted(real_listdir(restless_out)) == [f"sub-{n}" for n in range(1, _CLEANUP_PASSES + 1)],
            "a tree rearranged under every pass is given up on after a bounded number of them",
            (passes, fallback_calls, real_listdir(restless_out)))
    _remove_tree(restless)
    _remove_tree(restless_out)

    # Whatever a checker can leave behind goes without a path-based step and
    # without leaking a descriptor: FIFOs and sockets are unlinked, never
    # opened; symlinks are never followed; non-empty read-only and
    # `chmod 0000` directories are emptied.
    litter = os.path.join(scratch, "litter")
    os.makedirs(os.path.join(litter, "read-only", "locked"))
    for special in (os.path.join(litter, "fifo"), os.path.join(litter, "read-only", "locked", "fifo")):
        os.mkfifo(special)
    os.mknod(os.path.join(litter, "read-only", "socket"), stat.S_IFSOCK | 0o600)
    os.symlink(victim, os.path.join(litter, "read-only", "to-victim"))
    os.symlink(os.path.join(scratch, "nowhere"), os.path.join(litter, "dangling"))
    with open(os.path.join(litter, "read-only", "locked", "file"), "w", encoding="utf-8") as handle:
        handle.write("x\n")
    os.chmod(os.path.join(litter, "read-only", "locked"), 0)
    os.chmod(os.path.join(litter, "read-only"), 0o555)
    os.chmod(litter, 0o555)
    open_descriptors = len(real_listdir("/proc/self/fd"))
    globals().update(_make_removable=lambda p: fallback_calls.append(f"make_removable:{p}"))
    shutil.rmtree = lambda p, *a, **kw: fallback_calls.append(f"rmtree:{p}")
    try:
        _remove_tree(litter)
    finally:
        globals().update(_make_removable=real_make_rem)
        shutil.rmtree = real_rmtree
    leaked_descriptors = len(real_listdir("/proc/self/fd")) - open_descriptors
    t.check(not os.path.lexists(litter) and fallback_calls == [] and leaked_descriptors == 0 and victim_intact(),
            "FIFOs, sockets, symlinks, read-only and chmod-0000 directories are removed without a leak",
            (os.path.lexists(litter), fallback_calls, leaked_descriptors, victim_intact()))

    swap_root = os.path.join(scratch, "swap-root")
    swap_victim = os.path.join(scratch, "swap-victim")
    swap_victim_file = os.path.join(swap_victim, "secret")
    os.mkdir(swap_root)
    os.mkdir(swap_victim)
    with open(swap_victim_file, "w", encoding="utf-8") as handle:
        handle.write("keep\n")
    os.chmod(swap_victim, 0o500)
    real_open_rem = _open_dir_removable
    swap_fallback: list[str] = []

    def swap_to_symlink(name, dir_fd=None):
        if name == swap_root and dir_fd is None:
            os.rmdir(swap_root)
            os.symlink(swap_victim, swap_root)
        return real_open_rem(name, dir_fd=dir_fd)

    globals().update(_open_dir_removable=swap_to_symlink,
                     _make_removable=lambda p: swap_fallback.append(f"make_removable:{p}"))
    shutil.rmtree = lambda p, *a, **kw: swap_fallback.append(f"rmtree:{p}")
    try:
        _remove_tree(swap_root)
    finally:
        globals().update(_open_dir_removable=real_open_rem, _make_removable=real_make_rem)
        shutil.rmtree = real_rmtree
    victim_mode = stat.S_IMODE(os.lstat(swap_victim).st_mode)
    t.check(not os.path.lexists(swap_root) and swap_fallback == []
            and victim_mode == 0o500 and os.path.exists(swap_victim_file),
            "root swapped for a symlink is unlinked without following or path-based fallback",
            (os.path.lexists(swap_root), swap_fallback, oct(victim_mode)))

    # A child directory swapped to a symlink between `lstat` and open inside
    # `_empty_directory` is unlinked descriptor-relative immediately on pass 1.
    child_swap_root = os.path.join(scratch, "child-swap-root")
    child_swap_sub = os.path.join(child_swap_root, "sub")
    os.makedirs(child_swap_sub)
    child_swap_passes = [0]

    def swap_child_to_symlink(name, dir_fd=None):
        if dir_fd is None and name == child_swap_root:
            child_swap_passes[0] += 1
        elif dir_fd is not None and name == "sub" and os.path.isdir(child_swap_sub):
            os.rmdir(child_swap_sub)
            os.symlink(swap_victim, child_swap_sub)
        return real_open_rem(name, dir_fd=dir_fd)

    globals().update(_open_dir_removable=swap_child_to_symlink,
                     _make_removable=lambda p: swap_fallback.append(f"make_removable:{p}"))
    shutil.rmtree = lambda p, *a, **kw: swap_fallback.append(f"rmtree:{p}")
    try:
        _remove_tree(child_swap_root)
    finally:
        globals().update(_open_dir_removable=real_open_rem, _make_removable=real_make_rem)
        shutil.rmtree = real_rmtree
    victim_mode = stat.S_IMODE(os.lstat(swap_victim).st_mode)
    t.check(not os.path.lexists(child_swap_root) and child_swap_passes[0] == 1
            and swap_fallback == [] and victim_mode == 0o500 and os.path.exists(swap_victim_file),
            "child dir swapped to symlink mid-walk is unlinked on pass 1 without following",
            (os.path.lexists(child_swap_root), child_swap_passes, swap_fallback, oct(victim_mode)))
    _remove_tree(swap_victim)

    # `_kill_by_cwd` skips true zombies and pins each candidate with
    # `pidfd_open` before it reads anything about it. The signal goes through
    # that descriptor; a process is signalled by its number only where no
    # descriptor is to be had, or where the descriptor cannot signal but still
    # shows its process alive. A process that exited is never signalled by
    # number, and no descriptor is leaked.
    if hasattr(os, "pidfd_open") and hasattr(signal, "pidfd_send_signal"):
        cwd_dir = os.path.join(scratch, "cwd-pidfd")
        os.mkdir(cwd_dir)
        real_pidfd_open, real_pidfd_send, real_os_kill = os.pidfd_open, signal.pidfd_send_signal, os.kill

        def sweep_stray(pidfd_open=None, pidfd_send=None):
            """`_kill_by_cwd` against one process waiting in `cwd_dir`: `(its
            count, PIDs signalled by number, descriptors leaked, the
            process)`."""
            stray = subprocess.Popen([sys.executable, "-I", "-c", "import time; time.sleep(60)"],
                                     cwd=cwd_dir, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                     stderr=subprocess.DEVNULL)
            by_number: list[int] = []

            def counting_kill(pid, sig):
                by_number.append(pid)
                real_os_kill(pid, sig)

            os.kill = counting_kill
            if pidfd_open is not None:
                os.pidfd_open = pidfd_open
            if pidfd_send is not None:
                signal.pidfd_send_signal = lambda fd, sig: pidfd_send(stray, fd, sig)
            open_descriptors = len(os.listdir("/proc/self/fd"))
            try:
                count = _kill_by_cwd(cwd_dir)
                leaked = len(os.listdir("/proc/self/fd")) - open_descriptors
            finally:
                os.kill, os.pidfd_open, signal.pidfd_send_signal = real_os_kill, real_pidfd_open, real_pidfd_send
            return count, by_number, leaked, stray

        def ended(stray):
            """How a signalled `stray` ended; `None` (and killed here) if it did not."""
            try:
                return stray.wait(timeout=10)
            except subprocess.TimeoutExpired:
                stray.kill()
                stray.wait()
                return None

        def unavailable(pid, flags=0):
            raise OSError(errno.ENOSYS, "pidfd_open")

        def exhausted(pid, flags=0):
            raise OSError(errno.EMFILE, "pidfd_open")

        def vanished(pid, flags=0):
            raise ProcessLookupError(errno.ESRCH, "pidfd_open")

        def cannot_signal(stray, fd, sig):
            raise PermissionError(errno.EPERM, "pidfd_send_signal")

        def exits_first(stray, fd, sig):
            real_os_kill(stray.pid, signal.SIGKILL)
            stray.wait()
            raise PermissionError(errno.EPERM, "pidfd_send_signal")

        count, by_number, leaked, stray = sweep_stray()
        t.check(count == 1 and by_number == [] and leaked == 0 and ended(stray) == -signal.SIGKILL,
                "_kill_by_cwd signals through the pinned descriptor, not by number",
                (count, by_number, leaked, stray.returncode))
        for label, hook in (("no pidfd_open", unavailable), ("no descriptor left", exhausted)):
            count, by_number, leaked, stray = sweep_stray(pidfd_open=hook)
            t.check(count == 1 and by_number == [stray.pid] and leaked == 0 and ended(stray) == -signal.SIGKILL,
                    f"_kill_by_cwd falls back to the number ({label})",
                    (count, by_number, leaked, stray.returncode))
        count, by_number, leaked, stray = sweep_stray(pidfd_send=cannot_signal)
        t.check(count == 1 and by_number == [stray.pid] and leaked == 0 and ended(stray) == -signal.SIGKILL,
                "a descriptor that cannot signal vouches for the number while its process lives",
                (count, by_number, leaked, stray.returncode))
        count, by_number, leaked, stray = sweep_stray(pidfd_send=exits_first)
        t.check(count == 0 and by_number == [] and leaked == 0 and stray.returncode == -signal.SIGKILL,
                "a process that exited is never signalled by its number", (count, by_number, leaked))
        count, by_number, leaked, stray = sweep_stray(pidfd_open=vanished)
        survived = stray.poll() is None
        stray.kill()
        stray.wait()
        t.check(count == 0 and by_number == [] and leaked == 0 and survived,
                "a PID that names no process any more is skipped", (count, by_number, leaked, survived))
        _remove_tree(cwd_dir)

    # A checker cannot forge the supervisor's report: its stdout is another
    # pipe.
    forged = ('echo \'{"token":"","exit_code":0,"signal":null,"timed_out":false,'
              '"leftover_processes":0,"killed_processes":0,"error":null}\'\nexit 3\n')
    report = run(roster(lean=forged))
    t.check(not report["accepted"] and next(c for c in report["checkers"] if c["name"] == "lean")["exitCode"] == 3,
            "forged report on stdout is only output", report["checkers"])

    # Output is drained without blocking the checker and capped per stream.
    flood = "import sys\nsys.stdout.write('o' * 300000)\nsys.stderr.write('e' * 300000)\nsys.exit(0)\n"
    report = run(roster(ron=flood, python=("ron",)))
    by_name = {c["name"]: c for c in report["checkers"]}
    t.check(report["accepted"] and by_name["ron"]["outputTruncated"] and not by_name["lean"]["outputTruncated"]
            and len(by_name["ron"]["stdout"]) == OUTPUT_CAP_BYTES and len(by_name["ron"]["stderr"]) == OUTPUT_CAP_BYTES,
            "output is capped at 64 KiB per stream", {k: len(by_name["ron"][k]) for k in ("stdout", "stderr")})

    # The request API used by `check_trusted.py --quorum-check`.
    request = {"export": export, "checkers": roster(), "timeoutSec": 20}
    t.check(run_quorum_request(request)["accepted"], "request API")
    for label, broken in (("not an object", [request]), ("missing export", {"checkers": []}),
                          ("unknown field", {**request, "shell": True}),
                          ("export is not a string", {**request, "export": 7}),
                          ("checkers is not an array", {**request, "checkers": {}}),
                          ("allowUnsafe is not a boolean", {**request, "allowUnsafe": 1}),
                          ("requiredKinds is not an array", {**request, "requiredKinds": "con-ron"}),
                          ("bad timeout", {**request, "timeoutSec": 0}),
                          ("boolean timeout", {**request, "timeoutSec": True})):
        try:
            run_quorum_request(broken)
            t.check(False, f"malformed request ({label}) accepted")
        except QuorumRequestError:
            t.check(True, "malformed request")
    request_path = os.path.join(scratch, "request.json")
    with open(request_path, "w", encoding="utf-8") as handle:
        json.dump(request, handle)
    t.check(load_request(request_path) == request, "request file")
    req_link, req_fifo = os.path.join(scratch, "req-link.json"), os.path.join(scratch, "req-fifo.json")
    os.symlink(request_path, req_link)
    os.mkfifo(req_fifo)
    for bad_label, bad_path in (("symlinked request", req_link), ("FIFO request", req_fifo),
                                ("directory request", scratch)):
        started = time.monotonic()
        try:
            load_request(bad_path)
            t.check(False, f"{bad_label} accepted")
        except QuorumRequestError:
            t.check(time.monotonic() - started < 5, bad_label)
    for bad_label, raw_text in (
            ("duplicate key", '{"export": "a", "export": "b", "checkers": []}'),
            ("lone surrogate", '{"export": "\\ud800", "checkers": []}'),
            ("top-level array", "[]")):
        with open(request_path, "w", encoding="utf-8") as handle:
            handle.write(raw_text)
        try:
            load_request(request_path)
            t.check(False, f"request with {bad_label} accepted")
        except QuorumRequestError:
            t.check(True, f"request with {bad_label}")


def self_test() -> int:
    """Run the built-in regression fixtures; every temporary directory is removed."""
    t = _SelfTest()
    temp_root = tempfile.gettempdir()

    def leftovers() -> set[str]:
        return {name for name in os.listdir(temp_root) if name.startswith("anneal-quorum-")}

    before = leftovers()
    try:
        with tempfile.TemporaryDirectory(prefix="anneal-quorum-selftest-") as scratch:
            scratch = os.path.realpath(scratch)
            _self_test_ndjson(t)
            _self_test_files(t, scratch)
            _self_test_classifier(t)
            _self_test_quorum(t, scratch)
        t.check(leftovers() <= before, "temporary directories are removed", sorted(leftovers() - before))
    except AssertionError as error:
        print(f"SELF-TEST FAILED: {error}", file=sys.stderr)
        return 1
    print(f"PASS: quorum_validator self-test ({t.checks} checks)")
    return 0


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--validate-export", metavar="PATH",
                      help="validate a lean4export 3.x NDJSON export; exit 0 if valid, 1 if not")
    mode.add_argument("--quorum-check", metavar="REQUEST_JSON",
                      help="run the checker quorum described by a JSON request; "
                           "exit 0 if accepted, 1 if rejected, 2 on an operational error")
    mode.add_argument("--self-test", action="store_true", help="run the built-in regression fixtures")
    parser.add_argument("--allow-unsafe", action="store_true",
                        help="with --validate-export: admit unsafe and partial declarations")
    args = parser.parse_args(argv)
    # As a command, always reset SIGCHLD to the plain default: that clears an
    # inherited `SIG_IGN` and whatever start-up code left in the kernel (see
    # `run_quorum`). Only the main thread may change a disposition; from any
    # other, `run_quorum` refuses instead.
    if hasattr(signal, "SIGCHLD"):
        with contextlib.suppress(ValueError):
            signal.signal(signal.SIGCHLD, signal.SIG_DFL)
    if args.self_test:
        return self_test()
    try:
        if args.validate_export is not None:
            result = validate_ndjson_file(os.path.abspath(args.validate_export), allow_unsafe=args.allow_unsafe)
            verdict = result["ok"]
        else:
            result = run_quorum_request(load_request(args.quorum_check))
            verdict = result["accepted"]
    except (QuorumRequestError, OSError) as error:
        print(f"quorum_validator: {error}", file=sys.stderr)
        return 2
    print(json.dumps(result, indent=2, sort_keys=True))
    return 0 if verdict else 1


if __name__ == "__main__":
    raise SystemExit(main())
