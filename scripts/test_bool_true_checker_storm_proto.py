#!/usr/bin/env python3
#
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Deterministic BEFORE/AFTER and adversarial tests for the 7-vector suite.

Tests all 7 vectors (V1-V7) against unmodified production auditors and our
prototype Lean + Python guards, plus evasion variants and the `--report-json`
benchmark schema. All temporary files live inside
`tempfile.TemporaryDirectory()`.
"""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

SCRIPTS_DIR = Path(__file__).resolve().parent
SCRIPT = SCRIPTS_DIR / "bool_true_checker_storm_proto.py"

if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import bool_true_checker_storm_proto as proto  # noqa: E402


class TestStrictNdjsonGuards(unittest.TestCase):
    """Pure Python NDJSON export guard tests covering V1, V2, V3, V4, V5."""

    # --- V1 export defense-in-depth ---

    def test_v1_export_rejects_poly_or_nonctor_bool_true(self) -> None:
        raw = "\n".join(json.dumps(r) for r in [
            {"in": 1, "str": {"pre": 0, "str": "Bool"}},
            {"in": 2, "str": {"pre": 1, "str": "true"}},
            {"in": 3, "str": {"pre": 0, "str": "u"}},
            {"il": 1, "param": 3},
            {"ie": 0, "sort": 1},
            {"def": {"name": 2, "levelParams": [3], "type": 0, "value": 0}},
        ]).encode("utf-8") + b"\n"
        res = proto.validate_export_ndjson_strict(raw)
        self.assertFalse(res.ok)
        self.assertIn("v1_export_bool_true_invariant", res.tags())

    def test_v1_export_rejects_poly_bool_inductive(self) -> None:
        raw = "\n".join(json.dumps(r) for r in [
            {"in": 1, "str": {"pre": 0, "str": "Bool"}},
            {"in": 2, "str": {"pre": 1, "str": "true"}},
            {"in": 3, "str": {"pre": 0, "str": "u"}},
            {"il": 1, "param": 3},
            {"il": 2, "succ": 1},
            {"ie": 0, "sort": 2},
            {"ie": 1, "const": {"name": 1, "us": [1]}},
            {"inductive": {
                "name": 1, "levelParams": [3], "type": 0, "numParams": 0,
                "numIndices": 0, "all": [1], "ctors": [2], "isRec": False,
                "isUnsafe": False, "isReflexive": False, "isNested": False,
            }},
            {"ctor": {
                "name": 2, "levelParams": [3], "type": 1, "induct": 1,
                "cidx": 0, "numParams": 0, "numFields": 0, "isUnsafe": False,
            }},
        ]).encode("utf-8") + b"\n"
        res = proto.validate_export_ndjson_strict(raw)
        self.assertFalse(res.ok)
        self.assertIn("v1_export_bool_true_invariant", res.tags())

    # --- V2: nanoda_lib#97 nested inductive ctor shadowing & proj ---

    def test_v2_rejects_nanoda97_10_decl_export(self) -> None:
        res = proto.validate_export_ndjson_strict(proto.build_v2_nanoda97_ndjson())
        self.assertFalse(res.ok)
        self.assertIn("v2_non_prefixed_ctor", res.tags())
        self.assertEqual(res.stats["declarations"], 10)

    def test_v2_accepts_benign_nested_rosetree(self) -> None:
        res = proto.validate_export_ndjson_strict(
            proto.build_v2_benign_rosetree_ndjson()
        )
        self.assertTrue(res.ok, res.violations)

    def test_v2_rejects_nested_reserved_name_and_shadow_collision(self) -> None:
        raw = "\n".join(json.dumps(r) for r in [
            {"in": 1, "str": {"pre": 0, "str": "_nested"}},
            {"in": 2, "str": {"pre": 1, "str": "Cov_1"}},
            {"in": 3, "str": {"pre": 0, "str": "Cov"}},
            {"in": 4, "str": {"pre": 3, "str": "mk"}},
            {"il": 1, "succ": 0},
            {"ie": 0, "sort": 1},
            {"ie": 1, "const": {"name": 3, "us": []}},
            {"inductive": {
                "name": 3, "levelParams": [], "type": 0, "numParams": 0,
                "numIndices": 0, "all": [3], "ctors": [4], "isRec": False,
                "isUnsafe": False, "isReflexive": False, "isNested": False,
            }},
            {"inductive": {
                "name": 2, "levelParams": [], "type": 0, "numParams": 0,
                "numIndices": 0, "all": [2], "ctors": [4], "isRec": False,
                "isUnsafe": False, "isReflexive": False, "isNested": False,
            }},
            {"ctor": {
                "name": 4, "levelParams": [], "type": 1, "induct": 3,
                "cidx": 0, "numParams": 0, "numFields": 0, "isUnsafe": False,
            }},
        ]).encode("utf-8") + b"\n"
        res = proto.validate_export_ndjson_strict(raw)
        self.assertFalse(res.ok)
        self.assertIn("v2_reserved_nested_name", res.tags())
        self.assertIn("v2_ctor_shadow_collision", res.tags())

    def test_v2_rejects_mismatched_proj_through_mdata_and_let(self) -> None:
        raw = "\n".join(json.dumps(r) for r in [
            {"in": 1, "str": {"pre": 0, "str": "BoxA"}},
            {"in": 2, "str": {"pre": 1, "str": "mk"}},
            {"in": 3, "str": {"pre": 0, "str": "BoxB"}},
            {"in": 4, "str": {"pre": 3, "str": "mk"}},
            {"in": 5, "str": {"pre": 0, "str": "Nat"}},
            {"in": 6, "str": {"pre": 0, "str": "x"}},
            {"il": 1, "succ": 0},
            {"ie": 0, "sort": 1},
            {"ie": 1, "const": {"name": 5, "us": []}},
            {"ie": 2, "const": {"name": 1, "us": []}},
            {"ie": 3, "const": {"name": 3, "us": []}},
            {"ie": 4, "forallE": {"name": 6, "type": 1, "body": 2, "binderInfo": "default"}},
            {"ie": 5, "forallE": {"name": 6, "type": 1, "body": 3, "binderInfo": "default"}},
            {"ie": 6, "const": {"name": 4, "us": []}},
            {"ie": 7, "natVal": "0"},
            {"ie": 8, "app": {"fn": 6, "arg": 7}},
            {"ie": 9, "bvar": 0},
            {"ie": 10, "letE": {"name": 6, "type": 3, "value": 8, "body": 9}},
            {"ie": 11, "mdata": {"data": {}, "expr": 10}},
            {"ie": 12, "proj": {"typeName": 1, "idx": 0, "struct": 11}},
            {"ie": 13, "proj": {"typeName": 1, "idx": 1, "struct": 11}},
            {"ie": 14, "proj": {"typeName": 1, "idx": 0, "struct": 6}},
            {"inductive": {
                "name": 1, "levelParams": [], "type": 0, "numParams": 0,
                "numIndices": 0, "all": [1], "ctors": [2], "isRec": False,
                "isUnsafe": False, "isReflexive": False, "isNested": False,
            }},
            {"ctor": {
                "name": 2, "levelParams": [], "type": 4, "induct": 1,
                "cidx": 0, "numParams": 0, "numFields": 1, "isUnsafe": False,
            }},
            {"inductive": {
                "name": 3, "levelParams": [], "type": 0, "numParams": 0,
                "numIndices": 0, "all": [3], "ctors": [4], "isRec": False,
                "isUnsafe": False, "isReflexive": False, "isNested": False,
            }},
            {"ctor": {
                "name": 4, "levelParams": [], "type": 5, "induct": 3,
                "cidx": 0, "numParams": 0, "numFields": 1, "isUnsafe": False,
            }},
        ]).encode("utf-8") + b"\n"
        res = proto.validate_export_ndjson_strict(raw)
        self.assertFalse(res.ok)
        self.assertIn("v2_proj_ctor_induct_mismatch", res.tags())
        self.assertIn("v2_proj_index_oob", res.tags())
        self.assertIn("v2_proj_ctor_arity_mismatch", res.tags())

    # --- V3: nanoda_lib#96 dual-kind & duplicate-key NDJSON ---

    def test_v3_rejects_dual_kind_def_and_thm(self) -> None:
        res = proto.validate_export_ndjson_strict(
            proto.build_v3_two_ndjson(dual_kind=True)
        )
        self.assertFalse(res.ok)
        self.assertIn("v3_multiple_record_kinds", res.tags())

    def test_v3_accepts_benign_two_control(self) -> None:
        res = proto.validate_export_ndjson_strict(
            proto.build_v3_two_ndjson(dual_kind=False)
        )
        self.assertTrue(res.ok, res.violations)

    def test_v3_rejects_duplicate_unicode_escaped_and_extra_keys(self) -> None:
        cases = [
            # Duplicate top-level key via unicode escape (`\u0074hm` == `thm`)
            (
                b'{"\\u0074hm":{"name":1,"levelParams":[],"type":0,"value":0},'
                b'"thm":{"name":1,"levelParams":[],"type":0,"value":0}}\n',
                "v3_duplicate_json_key",
            ),
            # Dual-kind via unicode escapes + extra whitespace
            (
                b'{  "\\u0064ef" : {"name":1,"levelParams":[],"type":0,"value":0} , '
                b'"\\u0074hm" : {"name":2,"levelParams":[],"type":0,"value":0} }\n',
                "v3_multiple_record_kinds",
            ),
            # Nested duplicate key inside a declaration object
            (
                b'{"def":{"name":1,"name":2,"levelParams":[],"type":0,"value":0}}\n',
                "v3_duplicate_json_key",
            ),
            # Extra unknown top-level key
            (
                b'{"def":{"name":1,"levelParams":[],"type":0,"value":0},"extra":1}\n',
                "v3_unknown_top_level_key",
            ),
            # Extra unknown inner key inside def
            (
                b'{"def":{"name":1,"levelParams":[],"type":0,"value":0,"rogue":true}}\n',
                "v3_malformed_decl_schema",
            ),
            # Multi-kind level record
            (
                b'{"il":1,"succ":0,"max":[0,0]}\n',
                "v3_multiple_or_unknown_level_keys",
            ),
            # Multi-kind expr record
            (
                b'{"ie":1,"natVal":"1","strVal":"a"}\n',
                "v3_multiple_or_unknown_expr_keys",
            ),
            # Multi-kind name record
            (
                b'{"in":1,"str":{"pre":0,"str":"a"},"num":{"pre":0,"num":1}}\n',
                "v3_multiple_or_unknown_name_keys",
            ),
            # Non-finite JSON constants
            (b'{"meta":{"x":NaN}}\n', "v3_non_finite_json_constant"),
            (b'{"meta":{"x":Infinity}}\n', "v3_non_finite_json_constant"),
            (b'{"meta":{"x":-Infinity}}\n', "v3_non_finite_json_constant"),
            # Non-object top-level JSON records
            (b'[]\n', "v3_non_object_record"),
            (b'123\n', "v3_non_object_record"),
            (b'"hello"\n', "v3_non_object_record"),
            (b'null\n', "v3_non_object_record"),
            # Blank line & empty export
            (b'', "v3_empty_export"),
            (b'\n', "v3_blank_line"),
            (b'{"meta":{}}\n   \n', "v3_blank_line"),
        ]
        for payload, expected_tag in cases:
            with self.subTest(payload=payload, expected_tag=expected_tag):
                res = proto.validate_export_ndjson_strict(payload)
                self.assertFalse(res.ok, f"expected rejection for {payload!r}")
                self.assertIn(expected_tag, res.tags())

    # --- V4: nanoda_lib#95 non-canonical constructor return levels ---

    def test_v4_accepts_canonical_foo(self) -> None:
        res = proto.validate_export_ndjson_strict(
            proto.build_v4_foo_ndjson("canonical")
        )
        self.assertTrue(res.ok, res.violations)

    def test_v4_rejects_all_non_canonical_level_variants(self) -> None:
        cases = [
            ("imax_0_u", "v4_non_canonical_ctor_return_level"),
            ("nested_imax_0", "v4_non_canonical_ctor_return_level"),
            ("max_0_u", "v4_non_canonical_ctor_return_level"),
            ("imax_u_u", "v4_non_canonical_ctor_return_level"),
            ("swapped", "v4_non_canonical_ctor_return_level"),
            ("induct_sort_imax_0", "v4_unnormalized_imax_zero"),
        ]
        for mode, expected_tag in cases:
            with self.subTest(mode=mode):
                res = proto.validate_export_ndjson_strict(
                    proto.build_v4_foo_ndjson(mode)
                )
                self.assertFalse(res.ok, f"expected rejection for V4 {mode}")
                self.assertIn(expected_tag, res.tags())

    def test_v4_rejects_recursive_arg_non_canonical_level(self) -> None:
        raw = "\n".join(json.dumps(r) for r in [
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
                "name": 2, "levelParams": [1], "type": 0, "numParams": 0,
                "numIndices": 0, "all": [2], "ctors": [3], "isRec": True,
                "isUnsafe": False, "isReflexive": False, "isNested": False,
            }},
            {"ctor": {
                "name": 3, "levelParams": [1], "type": 3, "induct": 2,
                "cidx": 0, "numParams": 0, "numFields": 1, "isUnsafe": False,
            }},
        ]).encode("utf-8") + b"\n"
        res = proto.validate_export_ndjson_strict(raw)
        self.assertFalse(res.ok)
        self.assertIn("v4_non_canonical_ctor_arg_level", res.tags())

    # --- V5: lean4#16877 surrogates, invalid UTF-8, and natVal ---

    def test_v5_rejects_lone_reversed_split_triple_and_parity_surrogates(self) -> None:
        bad_lines = [
            (b'{"ie":0,"strVal":"\\ud800"}\n', "v5_lone_high_surrogate"),
            (b'{"ie":0,"strVal":"\\uD800"}\n', "v5_lone_high_surrogate"),
            (b'{"ie":0,"strVal":"\\udbff"}\n', "v5_lone_high_surrogate"),
            (b'{"ie":0,"strVal":"\\udc00"}\n', "v5_lone_low_surrogate"),
            (b'{"ie":0,"strVal":"\\uDfFf"}\n', "v5_lone_low_surrogate"),
            (b'{"ie":0,"strVal":"\\udc00\\ud800"}\n', "v5_lone_low_surrogate"),
            (b'{"ie":0,"strVal":"\\ud800a\\udc00"}\n', "v5_lone_high_surrogate"),
            (b'{"ie":0,"strVal":"\\ud800\\ud800\\udc00"}\n', "v5_lone_high_surrogate"),
            (b'{"ie":0,"strVal":"\\ud800\\udc00\\udc00"}\n', "v5_lone_low_surrogate"),
            # Even backslashes (`\\\\`) followed by real `\ud800` escape!
            (b'{"ie":0,"strVal":"\\\\\\\\\\ud800"}\n', "v5_lone_high_surrogate"),
            # Lone surrogate in a JSON key name, not just strVal
            (b'{"meta":{"\\ud800":1}}\n', "v5_lone_high_surrogate"),
        ]
        for payload, expected_tag in bad_lines:
            with self.subTest(payload=payload):
                res = proto.validate_export_ndjson_strict(payload)
                self.assertFalse(res.ok, f"expected rejection for {payload!r}")
                self.assertIn(expected_tag, res.tags())

    def test_v5_accepts_valid_surrogate_pairs_and_escaped_backslashes(self) -> None:
        good_lines = [
            b'{"ie":0,"strVal":"\\uD83D\\uDE00"}\n',        # Valid U+1F600 pair
            b'{"ie":0,"strVal":"\\\\ud800"}\n',            # Literal `\ud800`
            b'{"ie":0,"strVal":"\\\\\\\\\\\\ud800"}\n',    # 3 literal `\` + `ud800`
            b'{"ie":0,"natVal":"0"}\n',
            b'{"ie":0,"natVal":"10"}\n',
            b'{"ie":0,"natVal":"98765432101234567890"}\n',
        ]
        for payload in good_lines:
            with self.subTest(payload=payload):
                res = proto.validate_export_ndjson_strict(payload)
                self.assertTrue(res.ok, f"unexpected FP on {payload!r}: {res.violations}")

    def test_v5_rejects_raw_invalid_utf8_and_nul_bytes(self) -> None:
        bad_bytes = [
            (b'{"ie":0,"strVal":"\xed\xa0\x80"}\n', "v5_invalid_utf8"),   # CESU-8
            (b'{"ie":0,"strVal":"\x80"}\n', "v5_invalid_utf8"),           # Stray cont
            (b'{"ie":0,"strVal":"\xff"}\n', "v5_invalid_utf8"),           # 0xFF
            (b'{"ie":0,"strVal":"\xc0\xaf"}\n', "v5_invalid_utf8"),       # Overlong
            (b'{"ie":0,"strVal":"\xe2\x82"}\n', "v5_invalid_utf8"),       # Truncated
            (b'{"ie":0,"strVal":"a\x00b"}\n', "v5_embedded_nul_byte"),    # NUL
        ]
        for payload, expected_tag in bad_bytes:
            with self.subTest(payload=payload):
                res = proto.validate_export_ndjson_strict(payload)
                self.assertFalse(res.ok)
                self.assertIn(expected_tag, res.tags())

    def test_v5_rejects_non_canonical_natval_all_positions(self) -> None:
        bad_nats = [
            b'{"ie":0,"natVal":"1_0"}\n',
            b'{"ie":0,"natVal":"_1"}\n',
            b'{"ie":0,"natVal":"1_"}\n',
            b'{"ie":0,"natVal":""}\n',
            b'{"ie":0,"natVal":" 10"}\n',
            b'{"ie":0,"natVal":"10 "}\n',
            b'{"ie":0,"natVal":"+10"}\n',
            b'{"ie":0,"natVal":"-1"}\n',
            b'{"ie":0,"natVal":"0x10"}\n',
            b'{"ie":0,"natVal":"010"}\n',
            '{"ie":0,"natVal":"١٠"}\n'.encode("utf-8"),
            b'{"ie":0,"natVal":10}\n',
            # Nested natVal inside meta object
            b'{"meta":{"nested":{"natVal":"1_0"}}}\n',
        ]
        for payload in bad_nats:
            with self.subTest(payload=payload):
                res = proto.validate_export_ndjson_strict(payload)
                self.assertFalse(res.ok, f"expected rejection for {payload!r}")
                self.assertIn("v5_non_canonical_natval", res.tags())

    def test_cli_validate_ndjson_flag(self) -> None:
        with tempfile.TemporaryDirectory(prefix="anneal-cli-ndjson-") as td:
            good_path = Path(td) / "good.ndjson"
            bad_path = Path(td) / "bad.ndjson"
            good_path.write_bytes(proto.build_v3_two_ndjson(dual_kind=False))
            bad_path.write_bytes(proto.build_v3_two_ndjson(dual_kind=True))

            r_good = subprocess.run(
                [sys.executable, "-B", str(SCRIPT), "--validate-ndjson", str(good_path)],
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(r_good.returncode, 0, r_good.stderr)
            self.assertTrue(json.loads(r_good.stdout)["ok"])

            r_bad = subprocess.run(
                [sys.executable, "-B", str(SCRIPT), "--validate-ndjson", str(bad_path)],
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(r_bad.returncode, 1, r_bad.stderr)
            self.assertFalse(json.loads(r_bad.stdout)["ok"])


class TestLiveBeforeAfterMatrixAndBenchmarks(unittest.TestCase):
    """Live BEFORE/AFTER checks against unmodified production auditors,
    Lean 4.34.1, and real compiled corpora (`Init.Prelude`, `Trusted`,
    `Anneal.NatBitwise`)."""

    report: dict = {}

    @classmethod
    def setUpClass(cls) -> None:
        cls.report = proto.run_live_before_after_report(
            include_lean_benchmark=True
        )

    def test_report_schema_and_all_7_vectors_confirmed(self) -> None:
        self.assertEqual(self.report["schema"], proto.SCHEMA_VERSION)
        self.assertIn("4.34.1", self.report["lean_toolchain"])
        matrix = self.report["matrix"]
        self.assertEqual([row["vector"] for row in matrix], [
            "V1", "V2", "V3", "V4", "V5", "V6", "V7"
        ])
        for row in matrix:
            with self.subTest(vector=row["vector"]):
                self.assertTrue(row["before_gap_confirmed"], row)
                self.assertTrue(row["after_blocked"], row)

    def test_v1_live_before_gaps_confirmed(self) -> None:
        v1 = next(r for r in self.report["matrix"] if r["vector"] == "V1")
        b = v1["before"]
        self.assertTrue(b["trusted_boundary_accepts_poly_bool_true"])
        self.assertTrue(b["olean_auditor_rejects_exact_poly_bool_true"])
        self.assertTrue(b["olean_auditor_accepts_dotted_bool_true"])
        self.assertTrue(b["olean_auditor_accepts_private_bool_true"])

    def test_v4_and_v5_live_lean434_baselines(self) -> None:
        v4 = next(r for r in self.report["matrix"] if r["vector"] == "V4")
        self.assertTrue(v4["before"]["lean434_kernel_accepts_canonical"])
        self.assertTrue(v4["before"]["lean434_kernel_rejects_imax_0_u"])

        v5 = next(r for r in self.report["matrix"] if r["vector"] == "V5")
        self.assertTrue(v5["before"]["lean434_json_parse_surrogates_collide"])
        self.assertTrue(v5["before"]["lean434_string_tonat_accepts_underscore"])

    def test_v6_live_before_gaps_confirmed(self) -> None:
        v6 = next(r for r in self.report["matrix"] if r["vector"] == "V6")
        self.assertEqual(
            v6["before"]["check_trusted_audit_lean_text_findings_on_spoof_def"],
            0,
        )
        self.assertTrue(v6["before"]["trusted_boundary_accepts_spoof_def"])

    def test_v7_live_before_gaps_and_provisional_behavior(self) -> None:
        v7 = next(r for r in self.report["matrix"] if r["vector"] == "V7")
        b = v7["before"]
        self.assertTrue(b["lean434_run_found_outputs_true_contradicting_kernel"])
        self.assertTrue(b["olean_auditor_default_rejects_native_decide"])
        self.assertTrue(
            b["olean_auditor_provisional_lands_in_provisional_not_opposite_polarity"]
        )
        self.assertTrue(
            b["olean_auditor_accepts_partial_fixpoint_without_native_decide"]
        )
        self.assertTrue(
            b["trusted_boundary_accepts_partial_fixpoint_without_native_decide"]
        )

    def test_real_corpus_zero_false_positives_and_metrics(self) -> None:
        corpora = {c["corpus"]: c for c in self.report["real_corpus_audit"]}
        self.assertEqual(
            set(corpora.keys()), {"Init.Prelude", "Trusted", "Anneal.NatBitwise"}
        )
        self.assertGreater(corpora["Init.Prelude"]["declarations"], 2000)
        self.assertGreater(corpora["Trusted"]["declarations"], 10000)
        self.assertGreater(corpora["Anneal.NatBitwise"]["declarations"], 0)
        for name, entry in corpora.items():
            with self.subTest(corpus=name):
                self.assertEqual(entry["v1Violations"], 0)
                self.assertEqual(entry["v2Violations"], 0)
                self.assertEqual(entry["v4Violations"], 0)
                self.assertEqual(
                    entry["v7ComputationalPartialFixpointViolations"], 0
                )
        # Confirm `Trusted.ITree.Diverges` coinductive_fixpoint is explicitly
        # separated from computational `partial_fixpoint`.
        self.assertGreater(
            corpora["Trusted"]["v7AllLeanOrderDiagnosticHits"], 0
        )
        bench = self.report["benchmarks"]
        self.assertGreater(bench["peak_rss_self_kib"], 0)
        self.assertGreater(bench["lean_proto_full_corpus_cli_ms"], 0.0)


if __name__ == "__main__":
    unittest.main()
