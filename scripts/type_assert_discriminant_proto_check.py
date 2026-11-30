#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Checks for the type/assert/discriminant/abort intrinsic prototype.

Four independent checks, each reported and all required for exit status 0:

1. `dialects`: parse `RustIntrinsicKind` and `classifyRustIntrinsic?` of both
   Trusted MIR dialects, confirm none of the 11 target intrinsics is modeled,
   and compare the dialects: intrinsic kinds, the helpers the intrinsics would
   reuse, and the constructors and fields of every data type. Differences are
   reported in full; the check passes only when they are exactly the recorded
   baseline, so a new difference (or a repaired one) is never silent.
2. `vendored`: the vendored Miri dispatcher has an arm for each target
   intrinsic at the recorded line, every vendored file the prototype relies on
   matches the vendoring manifest byte for byte, and `trusted/`,
   `lean-miri/vendor/` and `minirust/` do not differ from the base ref.
3. `zerocopy`: a census of the target intrinsics and of the standard-library
   wrappers that expand to them in the `zerocopy` crate sources, split into
   production code, test-only code and comments.
4. `proto`: the prototype Lean test has no `sorry`, `admit`, `native_decide`
   or `axiom`, its coverage table names at least one theorem for each of the
   11 intrinsics, and its trailing audit checks axioms and that the covering
   theorems run the vendored dispatcher.

Run from anywhere:

    python3 -B scripts/type_assert_discriminant_proto_check.py [--json]

The `zerocopy` repository is found next to this repository (or one level
further up); `--zerocopy-repo` or the `ZEROCOPY_REPO` environment variable
overrides that.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

TARGET_INTRINSICS = [
    "size_of",
    "align_of",
    "offset_of",
    "variant_count",
    "needs_drop",
    "discriminant_value",
    "assert_inhabited",
    "assert_zero_valid",
    "assert_mem_uninitialized_valid",
    "abort_immediate",
    "float_to_int_unchecked",
]

DIALECTS = ["V2026_06_01", "V2026_08_01"]

# `RustIntrinsicKind` constructor a model of each target intrinsic would use,
# and every `core::intrinsics` path that reaches it. The vendored dispatcher
# spells the abort intrinsic `abort_immediate`; the pinned standard library
# spells it `core::intrinsics::abort`. Both are checked.
TARGET_KIND_NAMES = {
    "size_of": ["sizeOf"],
    "align_of": ["alignOf"],
    "offset_of": ["offsetOf"],
    "variant_count": ["variantCount"],
    "needs_drop": ["needsDrop"],
    "discriminant_value": ["discriminantValue"],
    "assert_inhabited": ["assertInhabited"],
    "assert_zero_valid": ["assertZeroValid"],
    "assert_mem_uninitialized_valid": ["assertMemUninitializedValid"],
    "abort_immediate": ["abortImmediate", "abort"],
    "float_to_int_unchecked": ["floatToIntUnchecked"],
}
TARGET_PATHS = {
    name: ["core::intrinsics::" + name] for name in TARGET_INTRINSICS
}
TARGET_PATHS["abort_immediate"].append("core::intrinsics::abort")

# Recorded differences between the two dialects. A change in either direction
# fails the check until this baseline is updated deliberately.
BASELINE_KIND_COUNT = {"V2026_06_01": 27, "V2026_08_01": 25}
BASELINE_KINDS_ONLY_IN = {
    "V2026_06_01": ["copyNonOverlapping", "writeBytes"],
    "V2026_08_01": [],
}
HELPERS = [
    "evalNullaryOp",
    "evalPlaceDiscriminant",
    "evalFloatCast",
    "decodeValueFromBytes",
    "validateLoadedValue",
    "intrinsicRigidTyByteSize",
    "intrinsicRigidTyAlign",
    "resolveOffsetOfPath",
]
# Helpers the later dialect does not define.
BASELINE_HELPERS_MISSING = {
    "V2026_06_01": [],
    "V2026_08_01": ["evalNullaryOp", "resolveOffsetOfPath"],
}
# Helpers defined in both dialects whose definitions differ after renaming the
# dialect namespace.
BASELINE_HELPER_BODIES_DIFFER: list[str] = [
    "decodeValueFromBytes",
    "evalPlaceDiscriminant",
]
# Data types (`<file>::<name>`) declared in one dialect only, and data types
# whose constructors or fields differ, with the members only one side has.
BASELINE_TYPES_ONLY_IN: dict[str, list[str]] = {
    "V2026_06_01": ["MirSemantics/Terminators.lean::WriteBytesAction"],
    "V2026_08_01": [],
}
BASELINE_TYPE_MEMBERS_ONLY_IN: dict[str, dict[str, list[str]]] = {
    "Layout.lean::TypeLayout": {"V2026_06_01": ["variantDiscriminants"], "V2026_08_01": []},
    "MirSemantics/State.lean::Value": {"V2026_06_01": ["uninit"], "V2026_08_01": []},
    "MirSemantics/Terminators.lean::RustIntrinsicKind": {
        "V2026_06_01": ["copyNonOverlapping", "writeBytes"],
        "V2026_08_01": [],
    },
}
# `isAbortingPanicDefPath` already routes this path to an abort in both
# dialects, outside `RustIntrinsicKind`.
ABORT_DEF_PATH = "core::intrinsics::abort"

VENDORED_INTRINSICS = "lean-miri/vendor/Miri/Interpreter/Intrinsics.lean"
VENDORED_PIN = "lean-miri/UPSTREAM_PIN.json"
# 1-based line of the dispatch arm of each target intrinsic in
# `Intrinsics.eval`.
BASELINE_ARM_LINE = {
    "size_of": 353,
    "align_of": 353,
    "offset_of": 359,
    "variant_count": 366,
    "needs_drop": 371,
    "discriminant_value": 456,
    "abort_immediate": 498,
    "assert_inhabited": 512,
    "assert_zero_valid": 512,
    "assert_mem_uninitialized_valid": 512,
    "float_to_int_unchecked": 513,
}
# Other vendored anchors the prototype relies on: (file, regex, 1-based line).
BASELINE_ANCHORS = [
    (VENDORED_INTRINSICS, r"^def eval \[PointerProvenance P\]", 332),
    (VENDORED_INTRINSICS, r'^\s*\| "breakpoint" => arity args 0;', 499),
    (
        "lean-miri/vendor/Miri/Interpreter/IntrinsicFloat.lean",
        r"^def toIntegerChecked ",
        83,
    ),
    (
        "lean-miri/vendor/Miri/Interpreter/Math/Dispatch.lean",
        r'^\s*else if name == "float_to_int_unchecked" then',
        109,
    ),
    (
        "lean-miri/vendor/Miri/Interpreter/Discriminant.lean",
        r"^def discriminantForVariant ",
        49,
    ),
    (
        "lean-miri/vendor/Miri/Interpreter/Discriminant.lean",
        r"^def readDiscriminant ",
        94,
    ),
    (
        "lean-miri/vendor/Miri/Interpreter/ValidityVisitor.lean",
        r"^def visit ",
        344,
    ),
    ("lean-miri/vendor/Miri/Memory/Validity.lean", r"^def checkScalar ", 1227),
    (
        "lean-miri/vendor/Miri/Interpreter/MemoryOperand.lean",
        r"^def readImmediate ",
        359,
    ),
    (
        "lean-miri/vendor/Miri/Memory/AllocationAccess.lean",
        r"^def getPtrAlloc ",
        128,
    ),
]
# Vendored files whose definitions the prototype test runs. Each must match
# the vendoring manifest.
VENDORED_USED = sorted(
    {rel for rel, _, _ in BASELINE_ANCHORS}
    | {
        "lean-miri/vendor/Miri/Interpreter/DynamicLayout.lean",
        "lean-miri/vendor/Miri/TreeBorrows/MachineMemoryHooks.lean",
    }
)
ISOLATED_DIRS = ["trusted/", "lean-miri/vendor/", "minirust/"]

PROTO_TEST = "tests/mir/TypeAssertDiscriminantProtoTests.lean"
PROTO_FORBIDDEN = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\bnative_decide\b",
    r"\baxiom\b",
    r"\bofReduceBool\b",
    r"\btrustCompiler\b",
    r"_unsafe_rec\b",
    r"\bunsafe\b",
    r"\bimplemented_by\b",
    r"\bextern\b",
    r"\bpartial\b",
    r"\bopaque\b",
]

# Words of a `cfg` predicate that mark an item as test-only.
TEST_CFG_WORDS = ("test", "kani")
ZEROCOPY_REQUIRED_FILES = ["byteorder.rs", "error.rs", "impls.rs"]


def read_text(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def run_git(repo: Path, *args: str) -> tuple[int, str]:
    try:
        proc = subprocess.run(
            ["git", "-C", str(repo), *args],
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            check=False,
        )
    except OSError:
        return 127, ""
    return proc.returncode, proc.stdout.decode("utf-8", errors="replace")


# --------------------------------------------------------------------------
# Lean source helpers
# --------------------------------------------------------------------------


def strip_lean(text: str, *, keep_strings: bool) -> str:
    """Blank out Lean comments (and optionally string literals).

    Line structure is preserved: every removed character other than a newline
    becomes a space. Block comments nest. Character literals are left alone
    (the audited sources contain none that hold a quote or a dash).
    """
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_string = False
    in_line_comment = False
    while i < n:
        c = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line_comment:
            if c == "\n":
                in_line_comment = False
                out.append(c)
            else:
                out.append(" ")
            i += 1
        elif depth > 0:
            if c == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif c == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append(c if c == "\n" else " ")
                i += 1
        elif in_string:
            if c == "\\" and nxt:
                out.append(text[i : i + 2] if keep_strings else "  ")
                i += 2
            elif c == '"':
                in_string = False
                out.append(c)
                i += 1
            else:
                out.append(c if keep_strings or c == "\n" else " ")
                i += 1
        elif c == "-" and nxt == "-":
            in_line_comment = True
            out.append("  ")
            i += 2
        elif c == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
        elif c == '"':
            in_string = True
            out.append(c)
            i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


TOP_LEVEL = re.compile(
    r"^(?:/--|/-!|@\[|def |theorem |inductive |structure |abbrev |instance "
    r"|mutual\b|end\b|namespace |section\b|open |private |protected |noncomputable "
    r"|set_option |unroll_loops |local |run_cmd\b|example\b|#)"
)


def lean_def_block(text: str, name: str) -> tuple[int, str] | None:
    """The source of top-level `def name` (1-based line, text up to the next
    top-level item), or `None`."""
    lines = text.split("\n")
    pattern = re.compile(r"^def " + re.escape(name) + r"(?![\w?'.!])")
    for index, line in enumerate(lines):
        if pattern.match(line):
            end = index + 1
            while end < len(lines) and not TOP_LEVEL.match(lines[end]):
                end += 1
            block = "\n".join(lines[index:end]).rstrip()
            return index + 1, block
    return None


def find_helper(trusted_root: Path, dialect: str, name: str) -> dict[str, Any] | None:
    root = trusted_root / dialect
    for path in sorted(root.rglob("*.lean")):
        found = lean_def_block(strip_lean(read_text(path), keep_strings=True), name)
        if found is not None:
            line, block = found
            normalized = re.sub(r"V\d{4}_\d{2}_\d{2}", "DIALECT", block)
            normalized = re.sub(r"[ \t]+", " ", normalized)
            return {
                "file": path.relative_to(root).as_posix(),
                "line": line,
                "sha256": hashlib.sha256(normalized.encode("utf-8")).hexdigest(),
            }
    return None


def dialect_declarations(trusted_root: Path, dialect: str) -> dict[str, list[str]]:
    """The constructors of every top-level `inductive` and the fields of every
    `structure` of a dialect, keyed by `<file>::<name>`."""
    root = trusted_root / dialect
    out: dict[str, list[str]] = {}
    for path in sorted(root.rglob("*.lean")):
        lines = strip_lean(read_text(path), keep_strings=True).split("\n")
        rel = path.relative_to(root).as_posix()
        i = 0
        while i < len(lines):
            m = re.match(r"^(inductive|structure)\s+([\w.']+)", lines[i])
            if not m:
                i += 1
                continue
            member = re.compile(
                r"^\s*\|\s*([\w']+)" if m.group(1) == "inductive" else r"^  ([\w']+)\s*:"
            )
            members: list[str] = []
            i += 1
            while i < len(lines) and not TOP_LEVEL.match(lines[i]):
                hit = member.match(lines[i])
                if hit:
                    members.append(hit.group(1))
                i += 1
            out[f"{rel}::{m.group(2)}"] = members
    return out


def parse_dialect(trusted_root: Path, dialect: str) -> dict[str, Any]:
    path = trusted_root / dialect / "MirSemantics" / "Terminators.lean"
    code = strip_lean(read_text(path), keep_strings=True)
    lines = code.split("\n")

    kinds: list[str] = []
    start = next(
        (i for i, l in enumerate(lines) if re.match(r"^inductive RustIntrinsicKind\b", l)),
        None,
    )
    if start is None:
        raise ValueError(f"{path}: `inductive RustIntrinsicKind` not found")
    i = start + 1
    while i < len(lines) and not TOP_LEVEL.match(lines[i]):
        m = re.match(r"^\s*\|\s*(\w+)\s*:\s*RustIntrinsicKind\s*$", lines[i])
        if m:
            kinds.append(m.group(1))
        elif lines[i].strip():
            raise ValueError(f"{path}:{i + 1}: unexpected line in RustIntrinsicKind")
        i += 1

    found = lean_def_block(code, "classifyRustIntrinsic?")
    if found is None:
        raise ValueError(f"{path}: `def classifyRustIntrinsic?` not found")
    classify_line, block = found
    paths = re.findall(
        r'stringEq\s+defPath\s+"([^"]+)"\s+with\s*\|\s*true\s*=>\s*\.some\s+\.(\w+)',
        block,
    )
    string_count = len(re.findall(r'"[^"]*"', block))

    abort_block = lean_def_block(code, "isAbortingPanicDefPath")
    return {
        "file": path.as_posix(),
        "kinds": kinds,
        "classify_line": classify_line,
        "classify_paths": [{"path": p, "kind": k} for p, k in paths],
        "classify_string_literals": string_count,
        "aborting_def_paths": (
            re.findall(r'"([^"]+)"', abort_block[1]) if abort_block else None
        ),
    }


def check_dialects(repo: Path) -> dict[str, Any]:
    trusted_root = repo / "trusted" / "lean" / "Trusted" / "Rustc"
    errors: list[str] = []
    notes: list[str] = []
    parsed: dict[str, Any] = {}
    for dialect in DIALECTS:
        try:
            parsed[dialect] = parse_dialect(trusted_root, dialect)
        except (OSError, ValueError) as exc:
            errors.append(str(exc))
    if errors:
        return {"ok": False, "errors": errors}

    summary: dict[str, Any] = {}
    for dialect in DIALECTS:
        info = parsed[dialect]
        kinds = info["kinds"]
        mapped = [entry["kind"] for entry in info["classify_paths"]]
        paths = [entry["path"] for entry in info["classify_paths"]]
        if len(set(kinds)) != len(kinds):
            errors.append(f"{dialect}: duplicate RustIntrinsicKind constructor")
        if len(set(paths)) != len(paths):
            errors.append(f"{dialect}: duplicate classifyRustIntrinsic? path")
        if sorted(mapped) != sorted(kinds):
            errors.append(
                f"{dialect}: constructors and classified kinds differ: "
                f"unclassified={sorted(set(kinds) - set(mapped))} "
                f"unknown={sorted(set(mapped) - set(kinds))}"
            )
        if info["classify_string_literals"] != len(paths):
            errors.append(
                f"{dialect}: classifyRustIntrinsic? has {info['classify_string_literals']} "
                f"string literals but {len(paths)} parsed paths"
            )
        if len(kinds) != BASELINE_KIND_COUNT[dialect]:
            errors.append(
                f"{dialect}: {len(kinds)} RustIntrinsicKind constructors, "
                f"baseline records {BASELINE_KIND_COUNT[dialect]}"
            )
        modeled = []
        for name in TARGET_INTRINSICS:
            hit_kinds = [k for k in TARGET_KIND_NAMES[name] if k in kinds]
            hit_paths = [p for p in TARGET_PATHS[name] if p in paths]
            if hit_kinds or hit_paths:
                modeled.append({"intrinsic": name, "kinds": hit_kinds, "paths": hit_paths})
        if modeled:
            errors.append(f"{dialect}: target intrinsics already modeled: {modeled}")
        aborting = info["aborting_def_paths"]
        if aborting is None:
            errors.append(f"{dialect}: `def isAbortingPanicDefPath` not found")
        elif ABORT_DEF_PATH not in aborting:
            errors.append(f"{dialect}: isAbortingPanicDefPath no longer lists {ABORT_DEF_PATH}")
        summary[dialect] = {
            "kind_count": len(kinds),
            "kinds": kinds,
            "classify_line": info["classify_line"],
            "paths": paths,
            "target_intrinsics_modeled": modeled,
            "abort_def_path_is_aborting_panic": bool(aborting and ABORT_DEF_PATH in aborting),
        }

    first, second = DIALECTS
    only_in = {
        first: sorted(set(parsed[first]["kinds"]) - set(parsed[second]["kinds"])),
        second: sorted(set(parsed[second]["kinds"]) - set(parsed[first]["kinds"])),
    }
    for dialect in DIALECTS:
        if only_in[dialect] != sorted(BASELINE_KINDS_ONLY_IN[dialect]):
            errors.append(
                f"kinds only in {dialect}: {only_in[dialect]}, baseline records "
                f"{sorted(BASELINE_KINDS_ONLY_IN[dialect])}"
            )
    shared = [k for k in parsed[first]["kinds"] if k in parsed[second]["kinds"]]
    path_of = {
        d: {e["kind"]: e["path"] for e in parsed[d]["classify_paths"]} for d in DIALECTS
    }
    path_mismatch = sorted(
        k for k in shared if path_of[first].get(k) != path_of[second].get(k)
    )
    if path_mismatch:
        errors.append(f"shared kinds classified from different paths: {path_mismatch}")
    order_first = [k for k in parsed[first]["kinds"] if k in shared]
    order_second = [k for k in parsed[second]["kinds"] if k in shared]
    if order_first != order_second:
        errors.append("shared RustIntrinsicKind constructors are declared in different orders")

    helpers: dict[str, Any] = {}
    missing: dict[str, list[str]] = {d: [] for d in DIALECTS}
    bodies_differ: list[str] = []
    files_differ: list[str] = []
    for name in HELPERS:
        found = {d: find_helper(trusted_root, d, name) for d in DIALECTS}
        for dialect in DIALECTS:
            if found[dialect] is None:
                missing[dialect].append(name)
        entry: dict[str, Any] = {d: found[d] for d in DIALECTS}
        if all(found[d] is not None for d in DIALECTS):
            same_body = found[first]["sha256"] == found[second]["sha256"]
            same_file = found[first]["file"] == found[second]["file"]
            entry["same_definition"] = same_body
            entry["same_file"] = same_file
            if not same_body:
                bodies_differ.append(name)
            if not same_file:
                files_differ.append(name)
        helpers[name] = entry
    for dialect in DIALECTS:
        if sorted(missing[dialect]) != sorted(BASELINE_HELPERS_MISSING[dialect]):
            errors.append(
                f"helpers missing in {dialect}: {sorted(missing[dialect])}, baseline records "
                f"{sorted(BASELINE_HELPERS_MISSING[dialect])}"
            )
    if sorted(bodies_differ) != sorted(BASELINE_HELPER_BODIES_DIFFER):
        errors.append(
            f"helpers whose definitions differ between dialects: {sorted(bodies_differ)}, "
            f"baseline records {sorted(BASELINE_HELPER_BODIES_DIFFER)}"
        )

    declarations = {d: dialect_declarations(trusted_root, d) for d in DIALECTS}
    types_only_in = {
        first: sorted(set(declarations[first]) - set(declarations[second])),
        second: sorted(set(declarations[second]) - set(declarations[first])),
    }
    members_only_in: dict[str, dict[str, list[str]]] = {}
    for key in sorted(set(declarations[first]) & set(declarations[second])):
        ours, theirs = declarations[first][key], declarations[second][key]
        if ours != theirs:
            members_only_in[key] = {
                first: [x for x in ours if x not in theirs],
                second: [x for x in theirs if x not in ours],
            }
    if types_only_in != {d: sorted(BASELINE_TYPES_ONLY_IN[d]) for d in DIALECTS}:
        errors.append(
            f"data types declared in one dialect only: {types_only_in}, baseline records "
            f"{BASELINE_TYPES_ONLY_IN}"
        )
    if members_only_in != BASELINE_TYPE_MEMBERS_ONLY_IN:
        errors.append(
            f"data types whose members differ between dialects: {members_only_in}, "
            f"baseline records {BASELINE_TYPE_MEMBERS_ONLY_IN}"
        )

    drift = {
        "kinds_only_in": only_in,
        "helpers_missing": {d: sorted(missing[d]) for d in DIALECTS},
        "helpers_with_different_definitions": sorted(bodies_differ),
        "helpers_in_different_files": sorted(files_differ),
        "data_types_only_in": types_only_in,
        "data_type_members_only_in": members_only_in,
    }
    notes.append(
        "KNOWN DRIFT (matches the recorded baseline, not masked): "
        + json.dumps(drift, sort_keys=True)
    )
    notes.append(
        f"`{ABORT_DEF_PATH}` is not a RustIntrinsicKind but is already an aborting panic "
        "entry point (`isAbortingPanicDefPath`) in both dialects."
    )

    # Audit `trusted/rustc-capture` using comment/string-stripped Rust bodies.
    capture_root = repo / "trusted" / "rustc-capture" / "src"
    capture_baseline: dict[str, Any] | None = None
    try:
        layout_lower = read_text(capture_root / "rustc_2026_06_01" / "layout_lower.rs")
        mir_lower = read_text(capture_root / "rustc_2026_06_01" / "mir_lower.rs")
        driver = read_text(capture_root / "rustc_2026_06_01" / "driver.rs")
        lean_emit = read_text(capture_root / "lean_emit.rs")
    except OSError as exc:
        errors.append(f"rustc-capture sources not readable: {exc}")
    else:
        variants_fn = rust_fn_body(layout_lower, "lower_variants_shape") or ""
        query_fn = rust_fn_body(mir_lower, "query_post_cleanup_mir") or ""
        callee_fn = rust_fn_body(mir_lower, "should_capture_non_local_callee") or ""
        driver_code = mask(driver, lex_rust(driver), CODE)
        emit_code = mask(lean_emit, lex_rust(lean_emit), CODE)
        emit_strings = mask(lean_emit, lex_rust(lean_emit), STRING)
        capture_baseline = {
            "captures_optimized_mir": (
                "tcx.optimized_mir(" in query_fn and "tcx.optimized_mir(" in driver_code
            ),
            "skips_intrinsics_in_non_local_callee_capture": (
                "tcx.is_intrinsic(" in callee_fn
            ),
            "drops_tag_encoding_in_lower_variants_shape": bool(
                re.search(
                    r"Variants::Multiple\s*\{\s*tag,\s*tag_field,\s*variants,\s*\.\.\s*\}",
                    variants_fn,
                )
            ),
            "emits_variant_discriminants": (
                "variantDiscriminants" in emit_code or "variantDiscriminants" in emit_strings
            ),
        }
        expected_capture_baseline = {
            "captures_optimized_mir": True,
            "skips_intrinsics_in_non_local_callee_capture": True,
            "drops_tag_encoding_in_lower_variants_shape": True,
            "emits_variant_discriminants": False,
        }
        if capture_baseline != expected_capture_baseline:
            errors.append(
                f"rustc-capture baseline changed: got {capture_baseline}, "
                f"expected {expected_capture_baseline}"
            )

    return {
        "ok": not errors,
        "errors": errors,
        "notes": notes,
        "dialects": summary,
        "shared_kind_count": len(shared),
        "data_type_count": {d: len(declarations[d]) for d in DIALECTS},
        "drift": drift,
        "helpers": helpers,
        "capture_baseline": capture_baseline,
    }


# --------------------------------------------------------------------------
# Vendored dispatcher anchors and isolation
# --------------------------------------------------------------------------


def check_vendored(repo: Path, base_ref: str) -> dict[str, Any]:
    errors: list[str] = []
    notes: list[str] = []
    path = repo / VENDORED_INTRINSICS
    try:
        raw = path.read_bytes()
    except OSError as exc:
        return {"ok": False, "errors": [str(exc)]}
    lines = raw.decode("utf-8").split("\n")

    arms: dict[str, Any] = {}
    for name in TARGET_INTRINSICS:
        pattern = re.compile(r'^\s*\|.*"' + re.escape(name) + r'".*=>')
        hits = [i + 1 for i, line in enumerate(lines) if pattern.match(line)]
        arms[name] = {"lines": hits, "text": lines[hits[0] - 1].strip() if hits else None}
        if hits != [BASELINE_ARM_LINE[name]]:
            errors.append(
                f"{VENDORED_INTRINSICS}: arm of \"{name}\" at lines {hits}, "
                f"baseline records [{BASELINE_ARM_LINE[name]}]"
            )
    # The standard-library spelling of the abort intrinsic has no arm.
    abort_arm = [
        i + 1 for i, line in enumerate(lines) if re.match(r'^\s*\|.*"abort".*=>', line)
    ]
    if abort_arm:
        errors.append(f'{VENDORED_INTRINSICS}: unexpected arm for "abort" at {abort_arm}')

    anchors = []
    for rel, regex, expected in BASELINE_ANCHORS:
        try:
            anchor_lines = read_text(repo / rel).split("\n")
        except OSError as exc:
            errors.append(str(exc))
            continue
        hits = [i + 1 for i, line in enumerate(anchor_lines) if re.search(regex, line)]
        anchors.append({"file": rel, "pattern": regex, "lines": hits})
        if hits != [expected]:
            errors.append(f"{rel}: /{regex}/ at lines {hits}, baseline records [{expected}]")

    digest = hashlib.sha256(raw).hexdigest()
    manifest: dict[str, str] = {}
    upstream_pins: dict[str, str] = {}
    try:
        pin = json.loads(read_text(repo / VENDORED_PIN))
        manifest = {entry["path"]: entry["sha256"] for entry in pin["vendor_tree"]["files"]}
        upstream_pins = {
            key: str(pin["upstream_pins"][key]) for key in ("rustc_commit", "miri_commit")
        }
    except (OSError, KeyError, TypeError, ValueError) as exc:
        errors.append(f"{VENDORED_PIN}: {exc!r}")
    vendored_files: dict[str, Any] = {}
    for rel in VENDORED_USED:
        try:
            file_digest = hashlib.sha256((repo / rel).read_bytes()).hexdigest()
        except OSError as exc:
            errors.append(str(exc))
            continue
        recorded = manifest.get(Path(rel).relative_to("lean-miri/vendor").as_posix())
        vendored_files[rel] = {"sha256": file_digest, "matches_manifest": recorded == file_digest}
        if recorded is None:
            errors.append(f"{VENDORED_PIN}: no manifest entry for {rel}")
        elif recorded != file_digest:
            errors.append(f"{rel}: sha256 {file_digest} differs from the vendoring manifest")
    manifest_digest = manifest.get(
        Path(VENDORED_INTRINSICS).relative_to("lean-miri/vendor").as_posix()
    )

    isolation: dict[str, Any] = {"base_ref": base_ref}
    code, _ = run_git(repo, "rev-parse", "--verify", "--quiet", base_ref + "^{commit}")
    if code != 0:
        errors.append(
            f"cannot resolve base ref `{base_ref}` (pass --base-ref); isolation not checked"
        )
        isolation["checked"] = False
    else:
        isolation["checked"] = True
        code, out = run_git(repo, "diff", "--name-only", base_ref, "--", *ISOLATED_DIRS)
        changed = sorted(l for l in out.split("\n") if l)
        code2, out2 = run_git(repo, "status", "--porcelain", "--", *ISOLATED_DIRS)
        dirty = sorted(l for l in out2.split("\n") if l)
        isolation["changed_vs_base"] = changed
        isolation["uncommitted"] = dirty
        if code != 0 or code2 != 0:
            errors.append("git diff/status failed")
        if changed:
            errors.append(f"files under {ISOLATED_DIRS} differ from {base_ref}: {changed}")
        if dirty:
            errors.append(f"uncommitted changes under {ISOLATED_DIRS}: {dirty}")
    notes.append(
        'abort naming: the dispatcher has an arm for "abort_immediate" and none for "abort"; '
        f"both Trusted dialects list `{ABORT_DEF_PATH}` as an aborting path (the vendored "
        "interpreter follows a later rustc, which renamed the intrinsic)"
    )
    return {
        "ok": not errors,
        "errors": errors,
        "notes": notes,
        "arms": arms,
        "anchors": anchors,
        "dispatcher_sha256": digest,
        "matches_vendoring_manifest": manifest_digest == digest,
        "vendored_files": vendored_files,
        "upstream_pins": upstream_pins,
        "isolation": isolation,
    }


# --------------------------------------------------------------------------
# Rust lexing for the zerocopy census
# --------------------------------------------------------------------------

CODE, COMMENT, STRING = "c", "m", "s"


def lex_rust(text: str) -> str:
    """Classify every character of Rust source as code, comment or string.

    Handles line comments, nested block comments, string and byte-string
    literals with escapes, raw strings with any number of hashes, character
    and byte literals, and lifetimes (which are code, not characters).
    """
    n = len(text)
    kinds = [CODE] * n
    i = 0

    def is_ident(ch: str) -> bool:
        return ch.isalnum() or ch == "_"

    while i < n:
        c = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if c == "/" and nxt == "/":
            j = text.find("\n", i)
            j = n if j < 0 else j
            for k in range(i, j):
                kinds[k] = COMMENT
            i = j
        elif c == "/" and nxt == "*":
            depth = 1
            j = i + 2
            while j < n and depth > 0:
                if text.startswith("/*", j):
                    depth += 1
                    j += 2
                elif text.startswith("*/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            for k in range(i, j):
                kinds[k] = COMMENT
            i = j
        elif c == '"' or (
            c in "bc" and nxt == '"' and (i == 0 or not is_ident(text[i - 1]))
        ):
            j = i + (1 if c == '"' else 2)
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            j = min(j + 1, n)
            for k in range(i, j):
                kinds[k] = STRING
            i = j
        elif (c == "r" or (c in "bc" and nxt == "r")) and (
            i == 0 or not is_ident(text[i - 1])
        ):
            j = i + (1 if c == "r" else 2)
            hashes = 0
            while j < n and text[j] == "#":
                hashes += 1
                j += 1
            if j < n and text[j] == '"':
                close = '"' + "#" * hashes
                end = text.find(close, j + 1)
                end = n if end < 0 else end + len(close)
                for k in range(i, end):
                    kinds[k] = STRING
                i = end
            else:
                i += 1
        elif c == "'" or (c == "b" and nxt == "'" and (i == 0 or not is_ident(text[i - 1]))):
            j = i + (1 if c == "'" else 2)
            if j < n and text[j] == "\\":
                end = text.find("'", j + 2)
                end = n if end < 0 else end + 1
                for k in range(i, end):
                    kinds[k] = STRING
                i = end
            elif j + 1 < n and text[j + 1] == "'" and text[j] != "'":
                for k in range(i, j + 2):
                    kinds[k] = STRING
                i = j + 2
            else:
                # A lifetime or a loop label.
                i = j
        else:
            i += 1
    return "".join(kinds)


def mask(text: str, kinds: str, keep: str) -> str:
    return "".join(
        ch if (kind == keep or ch == "\n") else " " for ch, kind in zip(text, kinds)
    )


def match_delim(code: str, start: int, open_ch: str, close_ch: str) -> int:
    """Index just past the delimiter that closes the one at `start`."""
    depth = 0
    i = start
    while i < len(code):
        if code[i] == open_ch:
            depth += 1
        elif code[i] == close_ch:
            depth -= 1
            if depth == 0:
                return i + 1
        i += 1
    return len(code)


def cfg_is_test_only(predicate: str) -> bool:
    """Whether a `cfg(...)` predicate can only hold in a test build.

    `test` (or `kani`) must appear outside every `not(...)`; a predicate such
    as `any(test, feature = "x")` is not test-only and is treated as
    production code.
    """
    predicate = re.sub(r"\s+", "", predicate)

    def test_only(p: str) -> bool:
        if p in TEST_CFG_WORDS:
            return True
        m = re.fullmatch(r"(all|any|not)\((.*)\)", p)
        if not m:
            return False
        parts = split_top(m.group(2))
        if m.group(1) == "all":
            return any(test_only(q) for q in parts)
        if m.group(1) == "any":
            return bool(parts) and all(test_only(q) for q in parts)
        return False

    return test_only(predicate)


def split_top(text: str) -> list[str]:
    parts: list[str] = []
    depth = 0
    cur = ""
    for ch in text:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        if ch == "," and depth == 0:
            if cur:
                parts.append(cur)
            cur = ""
        else:
            cur += ch
    if cur:
        parts.append(cur)
    return parts


ATTR = re.compile(r"#\s*(!?)\s*\[")


def match_angle(code: str, start: int) -> int:
    """Index just past the `>` that closes the `<` at `start`.

    Skips balanced `(...)`, `[...]`, `{...}` and ignores operators `<<`, `<=`,
    `<-`, `->`, `=>`, `>=` so turbofish types like `::<fn() -> Option<u8>>()`
    do not close early on `->`.
    """
    depth = 0
    i = start
    n = len(code)
    while i < n:
        ch = code[i]
        if ch == "(":
            i = match_delim(code, i, "(", ")")
        elif ch == "[":
            i = match_delim(code, i, "[", "]")
        elif ch == "{":
            i = match_delim(code, i, "{", "}")
        elif ch == "<":
            if code[i + 1 : i + 2] in ("<", "=", "-"):
                i += 2
            else:
                depth += 1
                i += 1
        elif ch == ">":
            if code[i - 1 : i] in ("-", "=") or code[i + 1 : i + 2] == "=":
                i += 1
            else:
                depth -= 1
                i += 1
                if depth == 0:
                    return i
        else:
            i += 1
    return n


def scan_item_end(code: str, start: int) -> tuple[int, bool]:
    """The end of the item that starts at `start`: just past its body block, or
    just past its terminating `;` (then the flag is set).

    Balanced `(...)` and `[...]` are skipped, and so is a `{...}` inside
    generic angle brackets: `Foo<{ N }>` is a const generic argument, not the
    body. `<<`, `<=`, `<-`, `->`, `=>` and `>=` are operators, not brackets.
    """
    i = start
    n = len(code)
    angle = 0
    while i < n:
        ch = code[i]
        if ch == "(":
            i = match_delim(code, i, "(", ")")
        elif ch == "[":
            i = match_delim(code, i, "[", "]")
        elif ch == "{":
            end = match_delim(code, i, "{", "}")
            if angle == 0:
                return end, False
            i = end
        elif ch == ";":
            return i + 1, True
        elif ch == "<":
            if code[i + 1 : i + 2] in ("<", "=", "-"):
                i += 2
            else:
                angle += 1
                i += 1
        elif ch == ">":
            if angle > 0 and code[i - 1 : i] not in ("-", "=") and code[i + 1 : i + 2] != "=":
                angle -= 1
            i += 1
        else:
            i += 1
    return n, False


def rust_fn_body(text: str, name: str) -> str | None:
    """Return the comment/string-stripped source of `fn <name>(...) { ... }`."""
    code = mask(text, lex_rust(text), CODE)
    m = re.search(r"\bfn\s+" + re.escape(name) + r"\b", code)
    if not m:
        return None
    end, _ = scan_item_end(code, m.start())
    return code[m.start() : end]


def test_regions(code: str) -> tuple[list[tuple[int, int]], list[str], bool]:
    """Character ranges of test-only items (and test-only `cfg_attr` payloads),
    the modules declared test-only out of line (`#[cfg(test)] mod name;`), and
    whether the whole file is gated by an inner `#![cfg(test)]`."""
    regions: list[tuple[int, int]] = []
    out_of_line: list[str] = []
    whole_file = False
    pos = 0
    while True:
        m = ATTR.search(code, pos)
        if not m:
            break
        attr_end = match_delim(code, m.end() - 1, "[", "]")
        body = code[m.end() : attr_end - 1].strip()
        pos = attr_end
        cfg_attr = re.fullmatch(r"cfg_attr\s*\((.*)\)", body, re.S)
        if cfg_attr:
            parts = split_top(cfg_attr.group(1))
            if parts and cfg_is_test_only(parts[0]):
                # Only the conditional attribute payload (e.g. a Kani contract)
                # is test/verification-only; the attached item remains live.
                regions.append((m.start(), attr_end))
            continue
        gated = False
        cfg = re.fullmatch(r"cfg\s*\((.*)\)", body, re.S)
        if cfg and cfg_is_test_only(cfg.group(1)):
            gated = True
        elif re.fullmatch(r"(?:\w+\s*::\s*)*test", body) or body.startswith("kani::proof"):
            gated = True
        if not gated:
            continue
        if m.group(1) == "!":
            whole_file = True
            continue
        # Skip the item's remaining attributes, then find its extent.
        item = attr_end
        while True:
            more = ATTR.match(code, skip_ws(code, item))
            if not more:
                break
            item = match_delim(code, more.end() - 1, "[", "]")
        item = skip_ws(code, item)
        end, ended_with_semi = scan_item_end(code, item)
        if ended_with_semi:
            decl = re.match(r"(?:pub(?:\s*\([^)]*\))?\s+)?mod\s+(\w+)\s*;", code[item:end])
            if decl:
                out_of_line.append(decl.group(1))
        regions.append((m.start(), end))
        pos = max(pos, end)
    return regions, out_of_line, whole_file


def skip_ws(code: str, i: int) -> int:
    while i < len(code) and code[i].isspace():
        i += 1
    return i


# (name, regex on code-only text, the target intrinsics a use reaches).
#
# Per the pinned `library/core`: `mem::zeroed` calls `assert_zero_valid` and
# then `MaybeUninit::zeroed().assume_init()`; `mem::uninitialized` calls
# `assert_mem_uninitialized_valid` and then `assume_init`; every
# `MaybeUninit::assume_init*` calls `assert_inhabited`. `MaybeUninit::zeroed`
# and `MaybeUninit::uninit` only produce the bytes and assert nothing.
#
# The census is textual: a receiver such as `CoreMaybeUninit` (an alias of
# `core::mem::MaybeUninit`) and the crate's own `MaybeUninit` wrapper both match
# the `MaybeUninit::*` patterns, and a method named `assume_init` matches
# whatever type defines it.
CENSUS_PATTERNS: list[tuple[str, str, list[str]]] = [
    ("size_of", r"\bsize_of\b", ["size_of"]),
    ("align_of", r"\balign_of\b", ["align_of"]),
    ("offset_of", r"\boffset_of\b", ["offset_of"]),
    ("variant_count", r"\bvariant_count\b", ["variant_count"]),
    ("needs_drop", r"\bneeds_drop\b", ["needs_drop"]),
    ("discriminant", r"\bdiscriminant(?:_value)?\b", ["discriminant_value"]),
    ("abort", r"\babort(?:_immediate)?\b", ["abort_immediate"]),
    ("to_int_unchecked", r"\b(?:float_)?to_int_unchecked\b", ["float_to_int_unchecked"]),
    ("assert_inhabited", r"\bassert_inhabited\b", ["assert_inhabited"]),
    ("assert_zero_valid", r"\bassert_zero_valid\b", ["assert_zero_valid"]),
    (
        "assert_mem_uninitialized_valid",
        r"\bassert_mem_uninitialized_valid\b",
        ["assert_mem_uninitialized_valid"],
    ),
    ("mem::zeroed", r"\bmem\s*::\s*zeroed\b", ["assert_zero_valid", "assert_inhabited"]),
    (
        "mem::uninitialized",
        r"\bmem\s*::\s*uninitialized\b",
        ["assert_mem_uninitialized_valid", "assert_inhabited"],
    ),
    ("assume_init", r"\bassume_init(?:_ref|_mut|_read|_drop)?\b", ["assert_inhabited"]),
    (
        "MaybeUninit::zeroed",
        r"\b\w*MaybeUninit\b\s*(?:::\s*<[^;{}]*?>\s*)?::\s*zeroed\b",
        [],
    ),
    (
        "MaybeUninit::uninit",
        r"\b\w*MaybeUninit\b\s*(?:::\s*<[^;{}]*?>\s*)?::\s*uninit\b",
        [],
    ),
]

def occurrence_shape(code: str, start: int, end: int) -> str:
    """`call` (a call or macro invocation), `import` (inside a `use` item),
    `definition` (the name being defined) or `path` (any other mention)."""
    before = code[max(0, start - 600) : start]
    # Inside a `use` tree: since the last `;`, a `use` keyword followed only by
    # path syntax (identifiers, `::`, braces, commas, `*`, `as`).
    statement = before.rsplit(";", 1)[-1]
    if re.search(r"\buse\s+[\w:{},*\s]*$", statement):
        return "import"
    if re.search(r"\b(?:fn|macro_rules!|const|static|mod|type)\s+$", before):
        return "definition"
    i = end
    while i < len(code) and code[i].isspace():
        i += 1
    if code.startswith("::", i):
        i = skip_ws(code, i + 2)
        if i < len(code) and code[i] == "<":
            i = skip_ws(code, match_angle(code, i))
    if i < len(code) and code[i] == "!":
        i = skip_ws(code, i + 1)
    if i < len(code) and code[i] == "(":
        return "call"
    return "path"


def zerocopy_sources(
    repo: Path, rev: str
) -> tuple[dict[str, str], dict[str, Any]] | None:
    """The crate's `.rs` sources (relative path -> text) and where they came
    from: `rev` in git when it resolves, the working tree otherwise."""
    for src_dir in ("zerocopy/src", "src"):
        code, out = run_git(repo, "rev-parse", "--verify", "--quiet", rev + "^{commit}")
        if code == 0:
            commit = out.strip()
            code, listing = run_git(repo, "ls-tree", "-r", "--name-only", commit, "--", src_dir)
            files = sorted(p for p in listing.split("\n") if p.endswith(".rs"))
            if code == 0 and files:
                sources = {}
                for path in files:
                    code, text = run_git(repo, "show", f"{commit}:{path}")
                    if code != 0:
                        return None
                    sources[Path(path).relative_to(src_dir).as_posix()] = text
                return sources, {"source": "git", "rev": rev, "commit": commit, "dir": src_dir}
    for src_dir in ("zerocopy/src", "src"):
        root = repo / src_dir
        if root.is_dir():
            sources = {
                p.relative_to(root).as_posix(): read_text(p) for p in sorted(root.rglob("*.rs"))
            }
            if sources:
                return sources, {"source": "working-tree", "dir": src_dir}
    return None


def locate_zerocopy(repo: Path, override: str | None) -> tuple[Path | None, list[str]]:
    tried: list[str] = []
    candidates: list[Path] = []
    if override:
        candidates.append(Path(override))
    elif os.environ.get("ZEROCOPY_REPO"):
        candidates.append(Path(os.environ["ZEROCOPY_REPO"]))
    else:
        candidates += [repo.parent / "zerocopy", repo.parent.parent / "zerocopy"]
    for cand in candidates:
        tried.append(describe(cand, repo))
        has_crate = (cand / "zerocopy" / "src").is_dir() or (cand / "src").is_dir()
        if has_crate or (cand / ".git").exists():
            return cand, tried
    return None, tried


def describe(path: Path, repo: Path) -> str:
    """A path for reports, relative to this repository when possible."""
    try:
        return os.path.relpath(path, repo)
    except ValueError:
        return path.name


def census_file(text: str, whole_file_test: bool) -> tuple[dict[str, Any], list[str]]:
    """Count every pattern in one file by where it occurs.

    Returns the counts and a list of partition violations: the code, comment
    and string views partition the text, so the three counts must add up to
    the count on the raw text.
    """
    kinds = lex_rust(text)
    code = mask(text, kinds, CODE)
    comments = mask(text, kinds, COMMENT)
    strings = mask(text, kinds, STRING)
    regions, _, inner = test_regions(code)
    whole = whole_file_test or inner

    def in_test(pos: int) -> bool:
        return whole or any(a <= pos < b for a, b in regions)

    counts: dict[str, Any] = {}
    violations: list[str] = []
    for name, regex, _ in CENSUS_PATTERNS:
        pattern = re.compile(regex)
        entry: dict[str, Any] = {
            "production": {"call": 0, "import": 0, "definition": 0, "path": 0},
            "test": 0,
            "comment": 0,
            "string": 0,
            "production_call_lines": [],
        }
        code_hits = 0
        for m in pattern.finditer(code):
            code_hits += 1
            if in_test(m.start()):
                entry["test"] += 1
            else:
                shape = occurrence_shape(code, m.start(), m.end())
                entry["production"][shape] += 1
                if shape == "call":
                    entry["production_call_lines"].append(text.count("\n", 0, m.start()) + 1)
        entry["comment"] = len(pattern.findall(comments))
        entry["string"] = len(pattern.findall(strings))
        raw = len(pattern.findall(text))
        if code_hits + entry["comment"] + entry["string"] != raw:
            violations.append(
                f"{name}: {raw} raw occurrences but {code_hits} code + {entry['comment']} "
                f"comment + {entry['string']} string"
            )
        if raw > 0:
            counts[name] = entry
    return counts, violations


# (source, pattern name, expected production shapes, test, comment, string).
LEXER_SELF_TESTS: list[tuple[str, str, dict[str, int], int, int, int]] = [
    ('let s = "size_of // text"; // size_of\n', "size_of", {}, 0, 1, 1),
    ('let s = r#"size_of " quote"#; size_of::<u8>();', "size_of", {"call": 1}, 0, 0, 1),
    ("let c = '\"'; let d = '\\''; size_of::<u8>();", "size_of", {"call": 1}, 0, 0, 0),
    ("fn f<'a>(x: &'a str) -> usize { align_of::<&'a u8>() }", "align_of", {"call": 1}, 0, 0, 0),
    ("/* a /* size_of */ size_of */ size_of::<T>()", "size_of", {"call": 1}, 0, 2, 0),
    ("/// docs mention size_of\nfn g() { let f = size_of::<u8>; }", "size_of",
     {"path": 1}, 0, 1, 0),
    ("use core::mem::{align_of, size_of};", "size_of", {"import": 1}, 0, 0, 0),
    ("pub const fn size_of<T>() -> usize { 0 }", "size_of", {"definition": 1}, 0, 0, 0),
    (
        "#[cfg(test)]\nmod tests { fn t() { size_of::<u8>(); } }\nfn p() { size_of::<u8>(); }",
        "size_of",
        {"call": 1},
        1,
        0,
        0,
    ),
    (
        '#[cfg(any(feature = "alloc", test))]\nfn p() { size_of::<u8>(); }',
        "size_of",
        {"call": 1},
        0,
        0,
        0,
    ),
    ("#[cfg(not(test))]\nfn p() { align_of::<u8>(); }", "align_of", {"call": 1}, 0, 0, 0),
    ("#[cfg(any(test, kani))]\nfn h() { align_of::<u8>(); }", "align_of", {}, 1, 0, 0),
    ("#[test]\n#[should_panic]\nfn t() { align_of::<u8>(); }", "align_of", {}, 1, 0, 0),
    (
        "#![cfg(test)]\nfn t() { size_of::<u8>(); }",
        "size_of",
        {},
        1,
        0,
        0,
    ),
    ("let x = CoreMaybeUninit::<T>::uninit();", "MaybeUninit::uninit", {"call": 1}, 0, 0, 0),
    ("unsafe { mem::zeroed() }", "mem::zeroed", {"call": 1}, 0, 0, 0),
    ("unsafe { c.assume_initialized() }", "assume_init", {}, 0, 0, 0),
    ("offset_of!(T, field); size_of_val(&x);", "offset_of", {"call": 1}, 0, 0, 0),
    ("offset_of!(T, field); size_of_val(&x);", "size_of", {}, 0, 0, 0),
    ("core::intrinsics::abort(); // abort", "abort", {"call": 1}, 0, 1, 0),
    (
        "#[cfg_attr(kani, kani::ensures(|r| r == size_of::<T>()))]\nfn p() { size_of::<u8>(); }",
        "size_of",
        {"call": 1},
        1,
        0,
        0,
    ),
    (
        "#[test]\nfn t(_x: [u8; 4]) { size_of::<u32>(); }\nfn p() { size_of::<u8>(); }",
        "size_of",
        {"call": 1},
        1,
        0,
        0,
    ),
    (
        "#[cfg(test)]\nconst C: [usize; 2] = [size_of::<u8>(), size_of::<u16>()];",
        "size_of",
        {},
        2,
        0,
        0,
    ),
    (
        "#[cfg(test)]\nimpl Foo<{ 2 }> { fn t() { size_of::<u8>(); } }\n"
        "fn p() { size_of::<u16>(); }",
        "size_of",
        {"call": 1},
        1,
        0,
        0,
    ),
    (
        "#[test]\nfn t() -> Option<u8> { size_of::<u8>(); None }\nfn p() { size_of::<u8>(); }",
        "size_of",
        {"call": 1},
        1,
        0,
        0,
    ),
    (
        "#[cfg(kani)]\nconst B: bool = 1 << 3 < size_of::<u8>();\nfn p() { size_of::<u8>(); }",
        "size_of",
        {"call": 1},
        1,
        0,
        0,
    ),
    ("let n = size_of::<fn() -> u8>();", "size_of", {"call": 1}, 0, 0, 0),
    ("let n = size_of::<fn() -> Option<u8>>();", "size_of", {"call": 1}, 0, 0, 0),
    ("let n = align_of::<[u8; { 1 + 1 }]>();", "align_of", {"call": 1}, 0, 0, 0),
    (
        "#[cfg(test)]\nconst B: bool = 1 < 2 && size_of::<u8>() >= 1;\nfn p() { size_of::<u8>(); }",
        "size_of",
        {"call": 1},
        1,
        0,
        0,
    ),
]


def lexer_self_test() -> list[str]:
    """Failures of the census lexer on fixed snippets (empty when sound)."""
    failures: list[str] = []
    for source, name, shapes, test, comment, string in LEXER_SELF_TESTS:
        counts, violations = census_file(source, False)
        entry = counts.get(name)
        got = (
            (
                {k: v for k, v in entry["production"].items() if v},
                entry["test"],
                entry["comment"],
                entry["string"],
            )
            if entry
            else ({}, 0, 0, 0)
        )
        if got != (shapes, test, comment, string) or violations:
            failures.append(
                f"{source!r} / {name}: expected {(shapes, test, comment, string)}, got {got}"
                + (f", violations {violations}" if violations else "")
            )
    # `rust_fn_body` must strip comments/strings and isolate only the named function.
    fn_sample = (
        "/// tcx.optimized_mir(fake)\n"
        'fn other() { let _ = "tcx.optimized_mir(str)"; tcx.optimized_mir(x); }\n'
        "pub fn target<'tcx>(a: &str) -> bool { /* tcx.optimized_mir(cmt) */ true }\n"
    )
    body = rust_fn_body(fn_sample, "target")
    if body is None or "tcx.optimized_mir" in body or "true" not in body:
        failures.append(f"rust_fn_body failed comment/string/item isolation: {body!r}")
    return failures


def check_zerocopy(repo: Path, override: str | None, rev: str, skip: bool) -> dict[str, Any]:
    if skip:
        return {"ok": True, "skipped": True, "errors": [], "notes": ["skipped on request"]}
    errors: list[str] = []
    notes: list[str] = []
    zc, tried = locate_zerocopy(repo, override)
    if zc is None:
        return {
            "ok": False,
            "errors": [
                f"zerocopy repository not found (tried {tried}); pass --zerocopy-repo "
                "or set ZEROCOPY_REPO"
            ],
        }
    loaded = zerocopy_sources(zc, rev)
    if loaded is None:
        return {"ok": False, "errors": [f"no Rust sources found in {describe(zc, repo)}"]}
    sources, origin = loaded
    origin["repo"] = describe(zc, repo)
    if origin["source"] != "git":
        notes.append(f"`{rev}` does not resolve; the census reads the working tree")

    # First pass: which files are test-only because of `#[cfg(test)] mod x;`.
    test_files: set[str] = set()
    for rel, text in sources.items():
        kinds = lex_rust(text)
        _, out_of_line, _ = test_regions(mask(text, kinds, CODE))
        base = Path(rel).parent
        if Path(rel).name not in ("lib.rs", "mod.rs", "main.rs"):
            base = base / Path(rel).stem
        for name in out_of_line:
            test_files.add((base / f"{name}.rs").as_posix())
            prefix = (base / name).as_posix() + "/"
            test_files.update(p for p in sources if p.startswith(prefix))

    for failure in lexer_self_test():
        errors.append(f"census lexer self-test failed: {failure}")

    per_file: dict[str, Any] = {}
    totals: dict[str, Any] = {}
    for rel in sorted(sources):
        counts, violations = census_file(sources[rel], rel in test_files)
        for violation in violations:
            errors.append(f"{rel}: census partition violated: {violation}")
        per_file[rel] = counts
        for name, entry in counts.items():
            total = totals.setdefault(
                name,
                {
                    "production": {"call": 0, "import": 0, "definition": 0, "path": 0},
                    "test": 0,
                    "comment": 0,
                    "string": 0,
                },
            )
            for shape, value in entry["production"].items():
                total["production"][shape] += value
            total["test"] += entry["test"]
            total["comment"] += entry["comment"]
            total["string"] += entry["string"]

    for required in ZEROCOPY_REQUIRED_FILES:
        if required not in sources:
            errors.append(f"expected source file `{required}` is missing")

    by_intrinsic: dict[str, Any] = {
        name: {"production_calls": 0, "production_other": 0, "test": 0, "comment": 0, "string": 0}
        for name in TARGET_INTRINSICS
    }
    for name, _, reaches in CENSUS_PATTERNS:
        if name not in totals:
            continue
        for intrinsic in reaches:
            agg = by_intrinsic[intrinsic]
            agg["production_calls"] += totals[name]["production"]["call"]
            agg["production_other"] += sum(
                v for k, v in totals[name]["production"].items() if k != "call"
            )
            agg["test"] += totals[name]["test"]
            agg["comment"] += totals[name]["comment"]
            agg["string"] += totals[name]["string"]

    return {
        "ok": not errors,
        "errors": errors,
        "notes": notes,
        "origin": origin,
        "file_count": len(sources),
        "lexer_self_tests": len(LEXER_SELF_TESTS),
        "test_only_files": sorted(test_files),
        "totals": {name: totals[name] for name, _, _ in CENSUS_PATTERNS if name in totals},
        "by_intrinsic": by_intrinsic,
        "required_files": {name: per_file.get(name, {}) for name in ZEROCOPY_REQUIRED_FILES},
        "per_file": per_file,
    }


# --------------------------------------------------------------------------
# Optional empirical probe against the pinned rustc
# --------------------------------------------------------------------------

# Each case runs in its own process: a failing assertion is `panic_nounwind`
# (non-zero exit with `"attempted to "` on stderr) and `abort()` traps with a
# signal. Calling `core::intrinsics::assert_*` directly avoids materializing
# invalid runtime values or triggering `Box::drop` UB on non-dereferenceable
# pointers, so `Box<T>` and `&!` can be probed cleanly too.
# (case, Rust statement, kind ["assert"|"abort"], default outcome, strict outcome).
RUSTC_ASSERT_CASES: list[tuple[str, str, str, str, str]] = [
    ("assert_zero_valid Result<NonZero<u8>, NonZero<u8>>",
     "assert_zero_valid::<Result<NonZeroU8, NonZeroU8>>()", "assert", "returns", "aborts"),
    ("assert_zero_valid LargeZeroBad",
     "assert_zero_valid::<LargeZeroBad>()", "assert", "returns", "aborts"),
    ("assert_zero_valid (u32, NonZero<u8>)",
     "assert_zero_valid::<(u32, NonZeroU8)>()", "assert", "aborts", "aborts"),
    ("assert_zero_valid [NonZero<u8>; 1]",
     "assert_zero_valid::<[NonZeroU8; 1]>()", "assert", "returns", "aborts"),
    ("assert_zero_valid NonZeroEnum",
     "assert_zero_valid::<NonZeroEnum>()", "assert", "aborts", "aborts"),
    ("assert_zero_valid Neg16",
     "assert_zero_valid::<Neg16>()", "assert", "returns", "aborts"),
    ("assert_zero_valid bool",
     "assert_zero_valid::<bool>()", "assert", "returns", "returns"),
    ("assert_zero_valid char",
     "assert_zero_valid::<char>()", "assert", "returns", "returns"),
    ("assert_zero_valid Option<NonNull<u32>>",
     "assert_zero_valid::<Option<NonNull<u32>>>()", "assert", "returns", "returns"),
    ("assert_zero_valid &()",
     "assert_zero_valid::<&()>()", "assert", "aborts", "aborts"),
    ("assert_zero_valid Box<()>",
     "assert_zero_valid::<Box<()>>()", "assert", "aborts", "aborts"),
    ("assert_mem_uninitialized_valid Option<&u32>",
     "assert_mem_uninitialized_valid::<Option<&u32>>()", "assert", "returns", "aborts"),
    ("assert_mem_uninitialized_valid Option<Box<u32>>",
     "assert_mem_uninitialized_valid::<Option<Box<u32>>>()", "assert", "returns", "aborts"),
    ("assert_mem_uninitialized_valid &()",
     "assert_mem_uninitialized_valid::<&()>()", "assert", "returns", "aborts"),
    ("assert_mem_uninitialized_valid Box<()>",
     "assert_mem_uninitialized_valid::<Box<()>>()", "assert", "returns", "aborts"),
    ("assert_mem_uninitialized_valid Box<u32>",
     "assert_mem_uninitialized_valid::<Box<u32>>()", "assert", "aborts", "aborts"),
    ("assert_mem_uninitialized_valid &Align64Zst",
     "assert_mem_uninitialized_valid::<&Align64Zst>()", "assert", "aborts", "aborts"),
    ("assert_mem_uninitialized_valid Box<Align64Zst>",
     "assert_mem_uninitialized_valid::<Box<Align64Zst>>()", "assert", "aborts", "aborts"),
    ("assert_mem_uninitialized_valid &!",
     "assert_mem_uninitialized_valid::<&!>()", "assert", "returns", "aborts"),
    ("assert_mem_uninitialized_valid Box<!>",
     "assert_mem_uninitialized_valid::<Box<!>>()", "assert", "returns", "aborts"),
    ("assert_mem_uninitialized_valid PartialEmpty",
     "assert_mem_uninitialized_valid::<PartialEmpty>()", "assert", "returns", "aborts"),
    ("assert_mem_uninitialized_valid PresentNever",
     "assert_mem_uninitialized_valid::<PresentNever>()", "assert", "aborts", "aborts"),
    ("assert_mem_uninitialized_valid u8",
     "assert_mem_uninitialized_valid::<u8>()", "assert", "returns", "aborts"),
    ("assert_mem_uninitialized_valid MaybeUninit<u8>",
     "assert_mem_uninitialized_valid::<MaybeUninit<u8>>()", "assert", "returns", "returns"),
    ("assert_mem_uninitialized_valid char",
     "assert_mem_uninitialized_valid::<char>()", "assert", "aborts", "aborts"),
    ("assert_mem_uninitialized_valid Result<NonZero<u8>, NonZero<u8>>",
     "assert_mem_uninitialized_valid::<Result<NonZeroU8, NonZeroU8>>()",
     "assert", "returns", "aborts"),
    ("assert_inhabited &!",
     "assert_inhabited::<&!>()", "assert", "returns", "returns"),
    ("assert_inhabited Box<!>",
     "assert_inhabited::<Box<!>>()", "assert", "returns", "returns"),
    ("assert_inhabited NeverWithByte",
     "assert_inhabited::<NeverWithByte>()", "assert", "aborts", "aborts"),
    ("assert_inhabited (u8, !)",
     "assert_inhabited::<(u8, !)>()", "assert", "aborts", "aborts"),
    ("abort()",
     "abort()", "abort", "traps", "traps"),
]
# (expression printed by the probe, value in the prototype's Lean tests).
RUSTC_LAYOUT_FACTS: list[tuple[str, int]] = [
    ("offset_of!((u8, Guarded), 0)", 0),
    ("offset_of!((u8, Guarded), 1)", 4),
    ("offset_of!((u8, Guarded, u8), 0)", 4),
    ("offset_of!((u8, Guarded, u8), 1)", 0),
    ("offset_of!((u8, Guarded, u8), 2)", 5),
    ("size_of::<NeverWithByte>()", 1),
    ("offset_of!(NeverWithByte, A.0)", 0),
    ("offset_of!(NeverWithByte, B.1)", 1),
    ("size_of::<AllAbsent>()", 0),
    ("offset_of!(AllAbsent, B.1)", 0),
    ("offset_of!(Option<!>, Some.0)", 0),
    ("size_of::<PartialEmpty>()", 2),
    ("offset_of!(PartialEmpty, B.0)", 1),
    ("size_of::<PresentNever>()", 8),
    ("offset_of!(PresentNever, B.0)", 4),
    ("offset_of!(PresentNever, B.1)", 1),
    ("size_of::<LargeZeroBad>()", 24),
    ("offset_of!(LargeZeroBad, A.0)", 1),
    ("size_of::<Option<(u32, NonZeroU8)>>()", 8),
    ("align_of::<Align64Zst>()", 64),
    ("variant_count::<Option<!>>()", 2),
    ("variant_count::<Box<u32>>()", 1),
    ("needs_drop::<Box<()>>() as usize", 1),
    ("needs_drop::<Box<!>>() as usize", 1),
    ("needs_drop::<[Guarded; 0]>() as usize", 0),
    ("needs_drop::<*mut Guarded>() as usize", 0),
    ("discriminant_value(&Ordering::Less) as u8 as usize", 255),
    ("discriminant_value(&Neg16::A) as u16 as usize", 65534),
    ("discriminant_value(&Neg16::B) as u16 as usize", 300),
    ("discriminant_value(&Some((42u32, NonZeroU8::new(7).unwrap()))) as usize", 1),
    ("discriminant_value(&42u32) as usize", 0),
    ("float_to_int_unchecked::<f32, u8>(-0.9_f32) as usize", 0),
    ("float_to_int_unchecked::<f32, u8>(-0.0_f32) as usize", 0),
    ("float_to_int_unchecked::<f32, u8>(255.99_f32) as usize", 255),
    ("float_to_int_unchecked::<f32, i32>(-2147483776.0_f32) as u32 as usize", 2147483648),
    ("float_to_int_unchecked::<f32, i32>(f32::from_bits(0x4EFFFFFF)) as usize", 2147483520),
]
# Probe facts whose expected value is also stated by a kernel-checked theorem
# of the prototype test: (probe expression, the theorem's statement). `proto`
# checks, without a Rust toolchain, that each statement is present in the Lean
# file, so the probe's constants cannot drift away from the proven table.
RUSTC_FACT_LEAN_STATEMENTS: dict[str, str] = {
    "offset_of!((u8, Guarded), 0)": "pOffsetOf tTupU8Guarded 0 0 = .ok 0",
    "offset_of!((u8, Guarded), 1)": "pOffsetOf tTupU8Guarded 0 1 = .ok 4",
    "offset_of!((u8, Guarded, u8), 0)": "pOffsetOf tReorderedTup 0 0 = .ok 4",
    "offset_of!((u8, Guarded, u8), 1)": "pOffsetOf tReorderedTup 0 1 = .ok 0",
    "offset_of!((u8, Guarded, u8), 2)": "pOffsetOf tReorderedTup 0 2 = .ok 5",
    "size_of::<NeverWithByte>()": 'pEval "size_of" [tNeverWithByte] [] tUsize = .ok 1',
    "offset_of!(NeverWithByte, A.0)": "pOffsetOf tNeverWithByte 0 0 = .ok 0",
    "offset_of!(NeverWithByte, B.1)": "pOffsetOf tNeverWithByte 1 1 = .ok 1",
    "size_of::<AllAbsent>()": 'pEval "size_of" [tAllAbsent] [] tUsize = .ok 0',
    "offset_of!(AllAbsent, B.1)": "pOffsetOf tAllAbsent 1 1 = .ok 0",
    "offset_of!(Option<!>, Some.0)": "pOffsetOf tOptNever 1 0 = .ok 0",
    "variant_count::<Option<!>>()": 'pEval "variant_count" [tOptNever] [] tUsize = .ok 2',
    "variant_count::<Box<u32>>()": 'pEval "variant_count" [tBoxU32] [] tUsize = .ok 1',
    "float_to_int_unchecked::<f32, i32>(-2147483776.0_f32) as u32 as usize":
        "pF2I tF32 tI32 0xCF000000 = .ok 2147483648",
}

RUSTC_PROBE_PRELUDE = """#![feature(never_type, core_intrinsics, offset_of_enum, variant_count)]
#![allow(dead_code, deprecated, invalid_value, unused_must_use,
         internal_features, enum_intrinsics_non_enums)]
use core::cmp::Ordering;
use core::intrinsics::{
    abort, assert_inhabited, assert_mem_uninitialized_valid, assert_zero_valid,
    discriminant_value, float_to_int_unchecked,
};
use std::mem::{align_of, needs_drop, offset_of, size_of, variant_count, MaybeUninit};
use std::num::NonZeroU8;
use std::ptr::NonNull;
struct Guarded(u32);
impl Drop for Guarded { fn drop(&mut self) {} }
enum NeverWithByte { A(!), B(u8, !) }
enum AllAbsent { A(!), B((), !) }
#[repr(C, u8)] enum PartialEmpty { A(u8), B(!) }
enum PresentNever { A(u8), B(u32, !) }
enum LargeZeroBad { A(NonZeroU8, u64, u64), B(u8) }
#[repr(u8)] enum NonZeroEnum { A = 1, B = 2 }
#[repr(i16)] enum Neg16 { A = -2, B = 300, C = 7 }
#[repr(align(64))] struct Align64Zst;
"""


def check_rustc_probe(toolchain: str) -> dict[str, Any]:
    """Compile and run UB-free probes with `rustc +<toolchain>`: the outcome of
    each validity assertion and `abort()` under the default and strict checks,
    plus layout/intrinsic facts the prototype relies on."""
    errors: list[str] = []
    cases = "\n".join(
        f"        {i} => {{ {stmt}; }}"
        for i, (_, stmt, _, _, _) in enumerate(RUSTC_ASSERT_CASES)
    )
    facts = "\n".join(
        f'    println!("{{}}", unsafe {{ {expr} }});' for expr, _ in RUSTC_LAYOUT_FACTS
    )
    source = (
        RUSTC_PROBE_PRELUDE
        + "fn main() {\n"
        + "    let arg = std::env::args().nth(1).unwrap();\n"
        + '    if arg == "layout" {\n' + facts + "\n        return;\n    }\n"
        + "    unsafe { match arg.parse::<u32>().unwrap() {\n"
        + cases
        + "\n        _ => {}\n    } }\n"
        + '    println!("returned");\n}\n'
    )
    outcomes: list[dict[str, Any]] = []
    layout: list[dict[str, Any]] = []
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "probe.rs"
        src.write_text(source, encoding="utf-8")
        binaries = {}
        for mode, flags in (("default", []), ("strict", ["-Zstrict-init-checks"])):
            exe = Path(tmp) / f"probe_{mode}"
            try:
                proc = subprocess.run(
                    ["rustc", f"+{toolchain}", "--edition", "2021", *flags, str(src),
                     "-o", str(exe)],
                    stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False, timeout=300,
                )
            except (OSError, subprocess.TimeoutExpired) as exc:
                return {"ok": False, "errors": [f"cannot run rustc +{toolchain}: {exc!r}"]}
            if proc.returncode != 0:
                tail = proc.stderr.decode("utf-8", errors="replace").strip().splitlines()[-3:]
                return {"ok": False, "errors": [f"probe does not compile ({mode}): {tail}"]}
            binaries[mode] = exe

        def run(exe: Path, arg: str) -> tuple[int | None, str, str]:
            try:
                proc = subprocess.run(
                    [str(exe), arg], stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                    check=False, timeout=60,
                )
            except (OSError, subprocess.TimeoutExpired) as exc:
                return None, "", repr(exc)
            return (
                proc.returncode,
                proc.stdout.decode("utf-8", errors="replace"),
                proc.stderr.decode("utf-8", errors="replace"),
            )

        def classify(kind: str, rc: int | None, out: str, err: str) -> str:
            if rc is None:
                return f"error({err})"
            if rc == 0 and out.strip() == "returned":
                return "returns"
            if kind == "assert" and rc != 0 and "attempted to " in err:
                return "aborts"
            if kind == "abort" and rc < 0 and not out.strip():
                return "traps"
            return f"unexpected(rc={rc})"

        for i, (name, _, kind, want_default, want_strict) in enumerate(RUSTC_ASSERT_CASES):
            got = {
                mode: classify(kind, *run(exe, str(i)))
                for mode, exe in binaries.items()
            }
            outcomes.append({"case": name, **got})
            if (got["default"], got["strict"]) != (want_default, want_strict):
                errors.append(
                    f"{name}: rustc gives default={got['default']} strict={got['strict']}, "
                    f"the prototype expects default={want_default} strict={want_strict}"
                )
        rc, out, err = run(binaries["default"], "layout")
        if rc != 0:
            errors.append(f"layout probe failed: rc={rc} stderr={err.strip()!r}")
        else:
            values = out.split()
            padded = values + [""] * len(RUSTC_LAYOUT_FACTS)
            for (expr, want), got_text in zip(RUSTC_LAYOUT_FACTS, padded):
                layout.append({"expr": expr, "rustc": got_text, "table": want})
                if got_text != str(want):
                    errors.append(f"{expr}: rustc gives {got_text!r}, the type table has {want}")
    return {
        "ok": not errors, "errors": errors, "notes": [], "toolchain": toolchain,
        "assertions": outcomes, "layout": layout,
    }


# --------------------------------------------------------------------------
# Prototype test audit
# --------------------------------------------------------------------------


def check_proto(repo: Path) -> dict[str, Any]:
    errors: list[str] = []
    path = repo / PROTO_TEST
    try:
        text = read_text(path)
    except OSError as exc:
        return {"ok": False, "errors": [str(exc)]}
    code = strip_lean(text, keep_strings=False)
    code_with_strings = strip_lean(text, keep_strings=True)

    forbidden: dict[str, list[int]] = {}
    for regex in PROTO_FORBIDDEN:
        lines = sorted(
            {code.count("\n", 0, m.start()) + 1 for m in re.finditer(regex, code)}
        )
        if lines:
            forbidden[regex] = lines
            errors.append(f"{PROTO_TEST}: forbidden token /{regex}/ at lines {lines}")

    if re.search(r"^import Miri\s*$", code, re.M):
        errors.append(f"{PROTO_TEST}: imports the umbrella `Miri` module")

    theorems = re.findall(r"^theorem\s+([\w.']+)", code, re.M)
    if len(set(theorems)) != len(theorems):
        errors.append(f"{PROTO_TEST}: duplicate theorem names")

    coverage: dict[str, list[str]] = {}
    block = lean_def_block(code_with_strings, "pCoverage")
    if block is None:
        errors.append(f"{PROTO_TEST}: coverage table `def pCoverage` not found")
    else:
        for m in re.finditer(r'\(\s*"([^"]+)"\s*,\s*\[([^\]]*)\]\s*\)', block[1]):
            coverage[m.group(1)] = re.findall(r"``([\w.']+)", m.group(2))
        if sorted(coverage) != sorted(TARGET_INTRINSICS):
            errors.append(
                f"{PROTO_TEST}: coverage table lists {sorted(coverage)}, "
                f"expected exactly {sorted(TARGET_INTRINSICS)}"
            )
    for name in TARGET_INTRINSICS:
        listed = coverage.get(name, [])
        if not listed:
            errors.append(f"{PROTO_TEST}: no theorem covers `{name}`")
        unknown = [t for t in listed if t not in theorems]
        if unknown:
            errors.append(f"{PROTO_TEST}: coverage of `{name}` names unknown theorems {unknown}")
        if f'"{name}"' not in code_with_strings:
            errors.append(f"{PROTO_TEST}: `\"{name}\"` is never passed to the dispatcher")

    if not re.search(r"^run_cmd\b", code, re.M) or "collectAxioms" not in code:
        errors.append(f"{PROTO_TEST}: no `run_cmd` axiom audit")
    audit = code[code.rfind("\nrun_cmd") :]
    required_audit_refs = [
        "``Miri.Interpreter.Intrinsics.eval",
        "``Miri.Interpreter.readImmediate",
        "``Miri.Interpreter.Discriminant.readDiscriminant",
        "``Miri.Interpreter.ValidityVisitor.visit",
        "``Miri.Interpreter.IntrinsicFloat.toIntegerChecked",
        "``MiniRustSpec.Interp.evalIntrinsic",
        "pCoverage",
    ]
    missing_audit = [ref for ref in required_audit_refs if ref not in audit]
    if missing_audit:
        errors.append(
            f"{PROTO_TEST}: the `run_cmd` audit is missing engine-reach checks for {missing_audit}"
        )
    if "Intrinsics.eval" not in code:
        errors.append(f"{PROTO_TEST}: never calls `Intrinsics.eval`")

    # The rustc probe's expected values must be the ones the Lean test proves.
    flat = re.sub(r"\s+", " ", code_with_strings)
    probe_exprs = {expr for expr, _ in RUSTC_LAYOUT_FACTS}
    tied = 0
    for expr, statement in RUSTC_FACT_LEAN_STATEMENTS.items():
        if expr not in probe_exprs:
            errors.append(f"rustc probe has no fact `{expr}` (stale Lean tie)")
        elif statement not in flat:
            errors.append(
                f"{PROTO_TEST}: no theorem states `{statement}`, which the rustc probe "
                f"expects for `{expr}`"
            )
        else:
            tied += 1

    return {
        "ok": not errors,
        "errors": errors,
        "notes": [],
        "theorem_count": len(theorems),
        "forbidden_tokens": forbidden,
        "coverage": {name: coverage.get(name, []) for name in TARGET_INTRINSICS},
        "covered": sum(1 for name in TARGET_INTRINSICS if coverage.get(name)),
        "kernel_decide_count": len(re.findall(r"decide \+kernel", code)),
        "rustc_facts_tied_to_lean": tied,
    }


# --------------------------------------------------------------------------
# Reporting
# --------------------------------------------------------------------------


def render(result: dict[str, Any]) -> str:
    out: list[str] = []
    checks = result["checks"]

    def header(name: str, title: str) -> None:
        check = checks[name]
        status = "SKIPPED" if check.get("skipped") else ("PASS" if check["ok"] else "FAIL")
        out.append(f"[{status}] {title}")
        for error in check.get("errors", []):
            out.append(f"    error: {error}")
        for note in check.get("notes", []):
            out.append(f"    note: {note}")

    header("dialects", "Trusted dialect parity and target intrinsics unmodeled")
    d = checks["dialects"]
    if "dialects" in d:
        for dialect in DIALECTS:
            info = d["dialects"][dialect]
            out.append(
                f"    {dialect}: {info['kind_count']} RustIntrinsicKind constructors, "
                f"{len(info['paths'])} classified paths, "
                f"{len(info['target_intrinsics_modeled'])}/11 target intrinsics modeled"
            )
        for name in HELPERS:
            entry = d["helpers"][name]
            cells = []
            for dialect in DIALECTS:
                found = entry[dialect]
                cells.append(
                    f"{dialect}={found['file']}:{found['line']}" if found else f"{dialect}=MISSING"
                )
            same = entry.get("same_definition")
            suffix = "" if same is None else (" same" if same else " DIFFERENT definition")
            out.append(f"    helper {name}: {', '.join(cells)}{suffix}")
        counts = d["data_type_count"]
        out.append(
            "    data types: "
            + ", ".join(f"{dialect}={counts[dialect]}" for dialect in DIALECTS)
            + f"; only in one dialect: {d['drift']['data_types_only_in']}"
        )
        for key, sides in d["drift"]["data_type_members_only_in"].items():
            out.append(f"    data type {key}: members only in {sides}")
        cap = d.get("capture_baseline")
        if cap is not None:
            out.append(
                "    rustc-capture baseline: "
                f"optimized_mir={cap['captures_optimized_mir']}, "
                f"skips_intrinsics={cap['skips_intrinsics_in_non_local_callee_capture']}, "
                f"drops_tag_encoding={cap['drops_tag_encoding_in_lower_variants_shape']}, "
                f"emits_variant_discriminants={cap['emits_variant_discriminants']}"
            )

    header("vendored", "Vendored dispatcher anchors and isolation")
    v = checks["vendored"]
    if "arms" in v:
        for name in TARGET_INTRINSICS:
            out.append(f"    \"{name}\": line {v['arms'][name]['lines']}")
        iso = v["isolation"]
        out.append(
            f"    isolation vs {iso['base_ref']}: changed={iso.get('changed_vs_base')} "
            f"uncommitted={iso.get('uncommitted')}"
        )
        files = v["vendored_files"]
        matching = sum(1 for entry in files.values() if entry["matches_manifest"])
        out.append(f"    vendored files matching the manifest: {matching}/{len(VENDORED_USED)}")
        pins = v["upstream_pins"]
        out.append(
            f"    upstream pins: rustc {pins.get('rustc_commit')}, miri {pins.get('miri_commit')}"
        )

    header("zerocopy", "zerocopy first-customer census")
    z = checks["zerocopy"]
    if "totals" in z:
        origin = z["origin"]
        where = origin.get("commit", "working tree")
        out.append(
            f"    sources: {origin['repo']}/{origin['dir']} @ {where} "
            f"({z['file_count']} files)"
        )
        out.append(f"    lexer self-tests: {z['lexer_self_tests']} passed")
        out.append(
            "    pattern: production call/import/definition/path | test | comment | string"
        )
        for name, total in z["totals"].items():
            p = total["production"]
            out.append(
                f"    {name}: {p['call']}/{p['import']}/{p['definition']}/{p['path']} | "
                f"{total['test']} | {total['comment']} | {total['string']}"
            )
        out.append(
            "    per intrinsic: production calls / other production / test / comment / string"
        )
        for name in TARGET_INTRINSICS:
            agg = z["by_intrinsic"][name]
            out.append(
                f"    {name}: {agg['production_calls']} / {agg['production_other']} / "
                f"{agg['test']} / {agg['comment']} / {agg['string']}"
            )
        for required in ZEROCOPY_REQUIRED_FILES:
            entry = z["required_files"][required]
            cells = [
                f"{name}={e['production']['call']}c+"
                f"{sum(v for k, v in e['production'].items() if k != 'call')}o/"
                f"{e['test']}t/{e['comment']}m/{e['string']}s"
                for name, e in entry.items()
            ]
            out.append(f"    {required}: {', '.join(cells) if cells else 'no occurrences'}")

    if "rustc_probe" in checks:
        header("rustc_probe", "Empirical probe against the pinned rustc (--rustc-probe)")
        r = checks["rustc_probe"]
        if "assertions" in r:
            disagreeing = sum(1 for e in r["errors"] if "rustc gives default" in e)
            agreed = len(r["assertions"]) - disagreeing
            out.append(
                f"    {r['toolchain']}: {agreed}/{len(r['assertions'])} assertion cases and "
                f"{sum(1 for x in r['layout'] if x['rustc'] == str(x['table']))}/"
                f"{len(r['layout'])} layout facts agree with the prototype"
            )

    header("proto", "Prototype Lean test audit")
    p = checks["proto"]
    if "theorem_count" in p:
        out.append(
            f"    {p['theorem_count']} theorems, {p['kernel_decide_count']} kernel `decide`, "
            f"{p['covered']}/11 intrinsics covered, "
            f"forbidden tokens: {p['forbidden_tokens'] or 'none'}"
        )
        out.append(
            f"    rustc probe facts stated by Lean theorems: {p['rustc_facts_tied_to_lean']}/"
            f"{len(RUSTC_FACT_LEAN_STATEMENTS)}"
        )

    out.append("OK: all checks passed" if result["ok"] else "FAILED")
    return "\n".join(out)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--json", action="store_true", help="print machine-readable JSON")
    parser.add_argument(
        "--repo-root",
        default=None,
        help="repository root (default: the parent of this script's directory)",
    )
    parser.add_argument(
        "--zerocopy-repo",
        default=None,
        help="path of the zerocopy repository (default: $ZEROCOPY_REPO, then a sibling)",
    )
    parser.add_argument(
        "--zerocopy-rev", default="origin/main", help="revision to read (default: origin/main)"
    )
    parser.add_argument(
        "--skip-zerocopy", action="store_true", help="skip the zerocopy census"
    )
    parser.add_argument(
        "--base-ref", default="origin/unstable", help="ref the isolated directories must match"
    )
    parser.add_argument(
        "--rustc-probe",
        action="store_true",
        help="also compile and run probes with the pinned rustc (off by default)",
    )
    parser.add_argument(
        "--rustc-toolchain",
        default=None,
        help="toolchain for --rustc-probe (default: the channel in rust-toolchain.toml)",
    )
    args = parser.parse_args(argv)

    repo = Path(args.repo_root) if args.repo_root else Path(__file__).resolve().parent.parent
    checks = {
        "dialects": check_dialects(repo),
        "vendored": check_vendored(repo, args.base_ref),
        "zerocopy": check_zerocopy(repo, args.zerocopy_repo, args.zerocopy_rev, args.skip_zerocopy),
        "proto": check_proto(repo),
    }
    if args.rustc_probe:
        toolchain = args.rustc_toolchain
        if toolchain is None:
            try:
                tc_text = read_text(repo / "rust-toolchain.toml")
            except OSError:
                tc_text = ""
            pinned = re.search(r'^channel\s*=\s*"([^"]+)"', tc_text, re.M)
            toolchain = pinned.group(1) if pinned else "nightly"
        checks["rustc_probe"] = check_rustc_probe(toolchain)
    result = {
        "ok": all(check["ok"] for check in checks.values()),
        "target_intrinsics": TARGET_INTRINSICS,
        "checks": checks,
    }
    if args.json:
        print(json.dumps(result, indent=2, sort_keys=True))
    else:
        print(render(result))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
