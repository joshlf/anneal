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

import contextlib
import io
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True

SCRIPTS_DIR = Path(__file__).resolve().parent
SCRIPT = SCRIPTS_DIR / "bool_true_checker_storm_proto.py"

if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import bool_true_checker_storm_proto as proto  # noqa: E402


def _records(raw: bytes) -> list[dict]:
    return [json.loads(line) for line in raw.decode("utf-8").splitlines()]


class TestStrictNdjsonGuards(unittest.TestCase):
    """Pure Python NDJSON export guard tests covering V1, V2, V3, V4, V5."""

    # --- The pinned evasion / benign-control catalog (all rounds) ---

    def test_every_pinned_evasion_case(self) -> None:
        for case in proto.EVASION_CASES:
            with self.subTest(vector=case.vector, round=case.round,
                              label=case.label):
                res = proto.validate_export_ndjson_strict(case.build())
                if case.expected_tag == "":
                    self.assertTrue(
                        res.ok, f"false positive: {res.violations[:3]}"
                    )
                else:
                    self.assertFalse(res.ok, "evasion payload was accepted")
                    self.assertIn(case.expected_tag, res.tags())

    def test_catalog_is_balanced_and_labels_are_unique(self) -> None:
        labels = [(c.vector, c.label) for c in proto.EVASION_CASES]
        self.assertEqual(len(labels), len(set(labels)))
        for vector in ("V1", "V2", "V3", "V4", "V5"):
            cases = [c for c in proto.EVASION_CASES if c.vector == vector]
            with self.subTest(vector=vector):
                # Each vector pins rejections AND benign controls, so a
                # validator that rejects everything cannot pass.
                self.assertTrue(any(c.expected_tag for c in cases))
                self.assertTrue(any(not c.expected_tag for c in cases))
                self.assertTrue(any(c.round == "B1" for c in cases))
                self.assertTrue(any(c.round == "A1" for c in cases))
                self.assertTrue(any(c.round == "A2" for c in cases))
        self.assertTrue(any(c.round == "B3" for c in proto.EVASION_CASES))
        self.assertTrue(any(c.round == "A3" for c in proto.EVASION_CASES))
        rows = proto.run_evasion_catalog()
        self.assertEqual(len(rows), len(proto.EVASION_CASES))
        self.assertTrue(all(r["pass"] for r in rows))

    # --- Real reference-exporter output (0 false positives) ---

    def test_real_reference_exports_are_accepted(self) -> None:
        for name, raw, decls in (
            ("foo", proto.real_export_foo(), 3),
            ("two", proto.real_export_two(), 15),
        ):
            with self.subTest(export=name):
                res = proto.validate_export_ndjson_strict(raw)
                self.assertTrue(res.ok, res.violations[:3])
                self.assertEqual(res.stats["dialect"], "bundled")
                self.assertEqual(res.stats["declarations"], decls)
                self.assertEqual(res.stats["lines"], raw.count(b"\n"))

    def test_real_export_uses_reference_record_shapes(self) -> None:
        recs = _records(proto.real_export_two())
        self.assertEqual(set(recs[0]), {"meta"})
        self.assertTrue(any(
            "num" in r and set(r["num"]) == {"pre", "i"} for r in recs
        ))
        bundles = [r["inductive"] for r in recs if "inductive" in r]
        self.assertTrue(bundles)
        for b in bundles:
            self.assertEqual(set(b), {"types", "ctors", "recs"})
        self.assertFalse(any("ctor" in r or "rec" in r for r in recs))

    # --- V2: nanoda_lib#97 nested inductive ctor shadowing & proj ---

    def test_v2_rejects_nanoda97_10_decl_structure(self) -> None:
        for dialect in ("bundled", "flat"):
            with self.subTest(dialect=dialect):
                res = proto.validate_export_ndjson_strict(
                    proto.build_v2_nanoda97_ndjson(dialect)
                )
                self.assertFalse(res.ok)
                self.assertEqual(res.stats["declarations"], 10)
                self.assertEqual(res.stats["dialect"], dialect)
                self.assertEqual(res.tags(), {
                    "v2_non_prefixed_ctor",
                    "v2_nested_container_non_prefixed_ctor",
                })

    def test_v2_accepts_benign_nested_rosetree(self) -> None:
        for dialect in ("bundled", "flat"):
            with self.subTest(dialect=dialect):
                res = proto.validate_export_ndjson_strict(
                    proto.build_v2_benign_rosetree_ndjson(dialect)
                )
                self.assertTrue(res.ok, res.violations)

    def test_v2_alias_name_id_cannot_hide_ctor_mismatch(self) -> None:
        res = proto.validate_export_ndjson_strict(
            proto.build_v2_proj_fixture("alias_name_id")
        )
        self.assertFalse(res.ok)
        # The alias is rejected AND the checks see through it.
        self.assertEqual(res.tags(), {
            "v3_duplicate_name_alias", "v2_proj_ctor_induct_mismatch",
        })

    def test_v2_proj_normalization_fails_closed_on_fuel(self) -> None:
        # A 3000-deep chain of `let x := <prev>; x` around `BoxB.mk 0`
        # exceeds the normalization fuel: reject, never guess.
        chain = []
        prev = 8
        for k in range(3000):
            eid = 100 + k
            chain.append({"ie": eid, "letE": {
                "name": 6, "type": 3, "value": prev, "body": 9,
                "nondep": False,
            }})
            prev = eid
        raw = proto._box_fixture(chain, prev)
        res = proto.validate_export_ndjson_strict(raw)
        self.assertFalse(res.ok)
        self.assertIn("audit_fuel_exhausted", res.tags())

    # --- V3: nanoda_lib#96 dual-kind & duplicate-key NDJSON ---

    def test_v3_exact_issue96_reproducer_shape(self) -> None:
        benign = _records(proto.build_v3_two_ndjson(dual_kind=False))
        dual = _records(proto.build_v3_two_ndjson(dual_kind=True))
        self.assertEqual(len(benign), len(dual))
        both = [r for r in dual if "def" in r and "thm" in r]
        self.assertEqual(len(both), 1)
        # The smuggled theorem is ill-typed: its value is its own type.
        self.assertEqual(both[0]["thm"]["value"], both[0]["thm"]["type"])
        real_thm = next(r["thm"] for r in benign if "thm" in r)
        self.assertEqual(both[0]["thm"]["name"], real_thm["name"])
        self.assertNotEqual(real_thm["value"], real_thm["type"])
        # BEFORE: a plain JSON reader keeps both keys without complaint.
        line = proto.build_v3_two_ndjson(dual_kind=True).splitlines()[
            dual.index(both[0])
        ]
        self.assertEqual(sorted(k for k in json.loads(line)), ["def", "thm"])
        # AFTER: the strict validator rejects exactly that record.
        res = proto.validate_export_ndjson_strict(
            proto.build_v3_two_ndjson(dual_kind=True)
        )
        self.assertEqual(res.tags(), {"v3_multiple_record_kinds"})
        self.assertEqual(
            [v.line for v in res.violations], [dual.index(both[0]) + 1]
        )

    def test_v3_stdlib_json_silently_drops_duplicate_keys(self) -> None:
        self.assertEqual(json.loads('{"def": 1, "def": 2}'), {"def": 2})
        with self.assertRaises(proto._StrictJsonError) as cm:
            proto.strict_json_loads('{"def": 1, "\\u0064ef": 2}')
        self.assertEqual(cm.exception.tag, "v3_duplicate_json_key")

    def test_v3_strict_json_rejects_non_canonical_numbers(self) -> None:
        for text, tag in (
            ("-0", "v3_non_canonical_json_number"),
            ("-1", "v3_non_canonical_json_number"),
            ("1.0", "v3_non_canonical_json_number"),
            ("1e3", "v3_non_canonical_json_number"),
            ("NaN", "v3_non_finite_json_constant"),
            ("[" * 50000 + "]" * 50000, "v3_nesting_too_deep"),
            ("01", "v3_malformed_json"),
            ("9" * 5000, "v3_malformed_json"),
        ):
            with self.subTest(text=text[:12]):
                with self.assertRaises(proto._StrictJsonError) as cm:
                    proto.strict_json_loads(text)
                self.assertEqual(cm.exception.tag, tag)
        self.assertEqual(proto.strict_json_loads("0"), 0)
        self.assertEqual(proto.strict_json_loads("12345678901234567890"),
                         12345678901234567890)

    # --- V4: nanoda_lib#95 non-canonical constructor return levels ---

    def test_v4_exact_issue95_reproducer_shape(self) -> None:
        base = _records(proto.real_export_foo())
        forged = _records(proto.apply_issue95_imax(proto.real_export_foo()))
        self.assertEqual(len(forged), len(base) + 1)
        added = [r for r in forged if r.get("imax") == [0, 1]]
        self.assertEqual(len(added), 1)
        lid = added[0]["il"]
        users = [r for r in forged
                 if "const" in r and r["const"]["us"] == [lid]]
        self.assertEqual(len(users), 1)
        self.assertEqual(users[0]["const"]["name"], 1)
        res = proto.validate_export_ndjson_strict(
            proto.apply_issue95_imax(proto.real_export_foo())
        )
        self.assertFalse(res.ok)
        self.assertEqual(res.tags(), {
            "v4_non_canonical_ctor_return_level", "v4_unnormalized_imax_zero",
        })

    def test_v4_level_zero_fuel_exhaustion_fails_closed(self) -> None:
        # A 2500-deep chain of `max 0 prev` inside `imax _ u` exceeds
        # `level_is_definitely_zero`'s default fuel (2048) and must fail
        # closed with `audit_fuel_exhausted` rather than returning False.
        records: list[dict] = [
            proto.META_RECORD,
            {"in": 1, "str": {"pre": 0, "str": "u"}},
            {"in": 2, "str": {"pre": 0, "str": "DeepZero"}},
            {"in": 3, "str": {"pre": 2, "str": "mk"}},
            {"il": 1, "param": 1},
        ]
        prev = 0
        lid = 2
        for _ in range(2500):
            records.append({"il": lid, "max": [0, prev]})
            prev = lid
            lid += 1
        records.append({"il": lid, "imax": [prev, 1]})
        records.extend([
            {"ie": 1, "sort": lid},
            {"ie": 2, "const": {"name": 2, "us": [1]}},
            {"inductive": {
                "types": [proto._ind(2, 1, [3], lps=[1])],
                "ctors": [proto._ctor(3, 2, 2, lps=[1])],
                "recs": [],
            }},
        ])
        res = proto.validate_export_ndjson_strict(proto._dump_records(records))
        self.assertFalse(res.ok)
        self.assertIn("audit_fuel_exhausted", res.tags())

    # --- V5: lean4#16877 surrogates, invalid UTF-8, and natVal ---

    def test_v5_scanner_reports_exact_columns(self) -> None:
        vs = proto.scan_json_string_escapes('{"a":"x\\ud800"}', 7)
        self.assertEqual([(v.tag, v.line) for v in vs],
                         [("v5_lone_high_surrogate", 7)])
        self.assertIn("column 8", vs[0].detail)
        self.assertEqual(
            proto.scan_json_string_escapes('{"a":"\\\\ud800"}', 1), []
        )

    def test_v5_invalid_utf8_reports_byte_offset(self) -> None:
        res = proto.validate_export_ndjson_strict(
            proto.with_meta(b'{"ie":0,"strVal":"ab\xff"}\n')
        )
        self.assertEqual(res.tags(), {"v5_invalid_utf8"})
        self.assertIn("byte 20", res.violations[0].detail)
        self.assertEqual(res.violations[0].line, 2)

    # --- Robustness: the validator returns a verdict, it never raises ---

    def test_validator_never_raises_on_mutated_real_exports(self) -> None:
        rng = random.Random(20261130)
        base = proto.real_export_two()
        accepted = 0
        for _ in range(400):
            data = bytearray(base)
            for _ in range(rng.randint(1, 4)):
                pos = rng.randrange(len(data))
                op = rng.randrange(3)
                if op == 0:
                    data[pos] = rng.randrange(256)
                elif op == 1:
                    del data[pos]
                else:
                    data.insert(pos, rng.randrange(256))
            res = proto.validate_export_ndjson_strict(bytes(data))
            self.assertIsInstance(res.ok, bool)
            accepted += res.ok
        # Random corruption is overwhelmingly rejected; it is accepted only
        # when it yields another well-formed export (for example a changed
        # binder-name character).
        self.assertLess(accepted, 20)

    # --- CLI ---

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

    def test_cli_report_json_and_benchmark_exit_codes(self) -> None:
        good_row = {"before_gap_confirmed": True, "after_blocked": True}
        good = {"matrix": [good_row], "evasion_catalog": [{"pass": True}]}
        cases = [
            (good, 0),
            ({"matrix": [dict(good_row, after_blocked=False)],
              "evasion_catalog": [{"pass": True}]}, 1),
            ({"matrix": [dict(good_row, before_gap_confirmed=False)],
              "evasion_catalog": [{"pass": True}]}, 1),
            ({"matrix": [good_row], "evasion_catalog": [{"pass": False}]}, 1),
            ({"matrix": [], "evasion_catalog": []}, 1),
        ]
        for flag in ("--report-json", "--benchmark"):
            for report, want in cases:
                with self.subTest(flag=flag, want=want):
                    out = io.StringIO()
                    with mock.patch.object(
                        proto, "run_live_before_after_report",
                        return_value=report,
                    ), contextlib.redirect_stdout(out):
                        rc = proto.main([flag])
                    self.assertEqual(rc, want)
                    self.assertEqual(json.loads(out.getvalue()), report)

    def test_report_refuses_to_skip_the_lean_runner(self) -> None:
        with self.assertRaises(ValueError):
            proto.run_live_before_after_report(include_lean_benchmark=False)

    def test_v7_census_handles_inline_nested_comments_and_compound_attrs(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory(prefix="anneal-v7-census-") as td:
            root = Path(td)
            mod_dir = root / "theory" / "Anneal"
            mod_dir.mkdir(parents=True)
            (mod_dir / "Sample.lean").write_text(
                '/- outer /- inner -/ partial_fixpoint -/\n'
                '-- partial_fixpoint\n'
                'def msg : String := "partial_fixpoint @[partial_fixpoint_monotone]"\n'
                'def inlineLoop (n : Nat) : Option Nat := inlineLoop n partial_fixpoint\n'
                '@[simp, partial_fixpoint_monotone] theorem m1 : True := trivial\n'
                '@[local partial_fixpoint_monotone] theorem m2 : True := trivial\n',
                encoding="utf-8",
            )
            res = proto.census_anneal_fixpoint_sources(root)
            self.assertEqual(res["files_scanned"], 1)
            self.assertEqual(res["definition_terminators"]["partial_fixpoint"], 1)
            self.assertEqual(
                res["computational_partial_fixpoint_files"],
                ["theory/Anneal/Sample.lean"],
            )
            self.assertEqual(res["partial_fixpoint_monotone_attribute_uses"], 2)


class TestLiveBeforeAfterMatrixAndBenchmarks(unittest.TestCase):
    """Live BEFORE/AFTER checks against unmodified production auditors,
    Lean 4.34.1, and real compiled corpora (`Init.Prelude`, `Trusted`,
    `Anneal.NatBitwise`)."""

    report: dict = {}

    @classmethod
    def setUpClass(cls) -> None:
        cls.report = proto.run_live_before_after_report()

    def row(self, vector: str) -> dict:
        return next(r for r in self.report["matrix"] if r["vector"] == vector)

    def probe(self, name: str) -> dict:
        return self.report["live_probes"][name]

    def test_report_schema_and_all_7_vectors_confirmed(self) -> None:
        self.assertEqual(self.report["schema"], proto.SCHEMA_VERSION)
        self.assertIn("4.34.1", self.report["lean_toolchain"])
        matrix = self.report["matrix"]
        self.assertEqual([row["vector"] for row in matrix], [
            "V1", "V2", "V3", "V4", "V5", "V6", "V7"
        ])
        for row in matrix:
            with self.subTest(vector=row["vector"]):
                self.assertIs(row["before_gap_confirmed"], True, row)
                self.assertIs(row["after_blocked"], True, row)
        self.assertEqual(proto.report_exit_code(self.report), 0)
        # The report must survive a JSON round trip unchanged.
        self.assertEqual(json.loads(json.dumps(self.report)), self.report)

    def test_every_live_fixture_has_before_and_after_verdicts(self) -> None:
        expected = {lf.name for lf in proto.LIVE_FIXTURES}
        self.assertEqual(len(expected), len(proto.LIVE_FIXTURES))
        for vector in ("v1", "v2", "v6", "v7"):
            kinds = [lf for lf in proto.LIVE_FIXTURES if lf.kind == vector]
            # Every live vector has spoofs AND a benign control (V2/V4
            # spoofs cannot be compiled from source; see the synthetic
            # suites), so neither "block all" nor "allow all" can pass.
            self.assertTrue(any(lf.benign for lf in kinds), vector)
            if vector != "v2":
                self.assertTrue(any(not lf.benign for lf in kinds), vector)
        self.assertEqual(set(self.report["live_probes"]), expected)
        for name, entry in self.report["live_probes"].items():
            with self.subTest(fixture=name):
                for auditor in ("olean_auditor", "trusted_boundary"):
                    self.assertIsInstance(
                        entry["before"][auditor]["ok"], bool
                    )
                after = entry["after"]
                self.assertIsNone(after["error"], after)
                self.assertGreater(after["declarations"], 0)
                # Benign fixtures stay clean; every spoof is blocked.
                self.assertEqual(after["blocked"], not entry["benign"], after)

    def test_v1_live_before_gaps_confirmed(self) -> None:
        b = self.row("V1")["before"]
        self.assertTrue(b["trusted_boundary_accepts_poly_bool_true"])
        self.assertTrue(b["olean_auditor_rejects_exact_poly_bool_true"])
        self.assertTrue(b["olean_auditor_accepts_dotted_bool_true"])
        self.assertTrue(b["olean_auditor_accepts_private_bool_true"])
        self.assertFalse(b["olean_auditor_has_check_bool_true_invariant"])
        self.assertFalse(b["trusted_boundary_has_bool_true_guard"])
        # Both production auditors accept the benign control.
        self.assertTrue(self.probe("V1Benign")["before"]["olean_auditor"]["ok"])
        self.assertTrue(
            self.probe("V1Benign")["before"]["trusted_boundary"]["ok"]
        )

    def test_v1_live_after_blocks_every_spoof_with_specific_tags(self) -> None:
        tags = self.row("V1")["after"]["live_olean_tags"]
        want = {
            "V1Poly": "v1BoolTrueNonEmptyLevelParams",
            "V1PolyInd": "v1BoolInductiveMalformed",
            "V1BadKind": "v1BoolTrueBadKind",
            "V1BadOrigin": "v1BoolTrueBadOrigin",
            "V1Dotted": "v1BoolTrueDottedCollision",
            "V1Priv": "v1BoolTruePrivateShadow",
            "V1PrivBool": "v1BoolTruePrivateShadow",
            "V1Nested": "v1BoolTrueNamespaceShadow",
            "V1NestedFalse": "v1BoolTrueNamespaceShadow",
            "V1Flat": "v1BoolTrueDottedCollision",
            "V1BaseUser": "v1BoolTrueBadOrigin",
        }
        self.assertEqual(set(tags), set(want))
        for name, tag in want.items():
            with self.subTest(fixture=name):
                self.assertIn(tag, tags[name])
        # The base-environment spoof is caught in the BASE snapshot: the
        # audited module itself declares nothing reserved.
        self.assertNotIn("v1BoolTrueTargetRedefinesCore", tags["V1BaseUser"])
        self.assertIn("v1BoolTrueNonEmptyLevelParams", tags["V1BaseUser"])
        self.assertTrue(self.row("V1")["after"]["benign_init_module_clean"])

    def test_v1_trusted_boundary_accepts_every_spoof_before(self) -> None:
        b = self.row("V1")["before"]
        spoofs = sorted(
            lf.name for lf in proto.LIVE_FIXTURES
            if lf.kind == "v1" and not lf.benign
        )
        # `TrustedBoundary` has no reserved-name table at all: it accepts
        # all spoofs, including the base-environment one.
        self.assertEqual(sorted(b["trusted_boundary_accepted_spoofs"]), spoofs)
        # `OleanEnvAuditor` rejects exact reserved names but accepts every
        # escaped, private, nested, or flattened spelling.
        self.assertEqual(
            sorted(b["olean_auditor_accepted_spoofs"]),
            ["V1Dotted", "V1Flat", "V1Nested", "V1NestedFalse", "V1Priv",
             "V1PrivBool"],
        )

    def test_v2_live_kernel_baseline_and_benign_module(self) -> None:
        v2 = self.row("V2")
        self.assertIs(
            v2["before"]["lean434_kernel_accepts_non_prefixed_ctor"], True
        )
        self.assertFalse(
            v2["before"]["production_auditors_have_nested_ctor_guard"]
        )
        self.assertTrue(v2["after"]["live_benign_nested_module_clean"])
        self.assertTrue(v2["after"]["lean_synthetic_suites_pass"])

    def test_v4_and_v5_live_lean434_baselines(self) -> None:
        v4 = self.row("V4")
        self.assertIs(v4["before"]["lean434_kernel_accepts_canonical"], True)
        self.assertIs(v4["before"]["lean434_kernel_rejects_imax_0_u"], True)
        self.assertFalse(
            v4["before"]["olean_auditor_has_pre_replay_ctor_level_guard"]
        )
        self.assertTrue(v4["after"]["live_benign_module_clean"])

        v5 = self.row("V5")
        self.assertIs(
            v5["before"]["lean434_json_parse_surrogates_collide"], True
        )
        self.assertIs(
            v5["before"]["lean434_string_tonat_accepts_underscore"], True
        )
        self.assertFalse(v5["before"]["check_trusted_has_ndjson_guard"])
        self.assertTrue(v5["after"]["lean_validator_suites_pass"])

    def test_v6_live_before_gaps_confirmed(self) -> None:
        v6 = self.row("V6")
        self.assertEqual(
            v6["before"]["check_trusted_audit_lean_text_findings_on_spoof_def"],
            0,
        )
        self.assertTrue(v6["before"]["trusted_boundary_accepts_spoof_def"])
        self.assertTrue(v6["before"]["legacy_heuristic_skips_spoof_suffixes"])

    def test_v6_live_after_catches_every_evasion_and_no_genuine_aux(self) -> None:
        v6 = self.row("V6")
        self.assertTrue(v6["after"]["live_spoof_module_blocked"])
        self.assertTrue(v6["after"]["live_evasion_module_all_caught"])
        caught = v6["after"]["live_evasion_module_decls_caught"]
        self.assertEqual(len(caught), len(proto.V6_EVASION_DECLS))
        self.assertTrue(v6["after"]["live_benign_module_clean"])
        self.assertTrue(v6["after"]["compile_time_fixture_suites_pass"])
        # The benign module really contains compiler-generated auxiliaries.
        self.assertGreater(self.probe("V6Benign")["after"]["declarations"], 10)

    def test_v7_live_before_gaps_and_provisional_behavior(self) -> None:
        b = self.row("V7")["before"]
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
        self.assertTrue(
            b["trusted_boundary_allows_partial_fixpoint_monotone_attr"]
        )
        self.assertTrue(b["olean_auditor_allows_lean_order_prefix"])

    def test_v7_live_after_blocks_hidden_fixpoints_only(self) -> None:
        a = self.row("V7")["after"]
        self.assertTrue(a["blocks_partial_fixpoint_without_native"])
        self.assertTrue(a["blocks_native_decide"])
        self.assertTrue(a["blocks_partial_fixpoint_behind_structure"])
        self.assertTrue(a["live_benign_module_clean"])
        self.assertEqual(a["live_tags"]["V7Benign"], [])
        self.assertNotIn("nativeDecideReached", a["live_tags"]["V7NoNative"])


    def test_v7_anneal_theory_has_no_computational_partial_fixpoint(self) -> None:
        census = self.row("V7")["after"]["anneal_theory_census"]
        src = census["source"]
        self.assertGreater(src["files_scanned"], 100)
        # `theory/Anneal` uses Lean's fixpoint machinery only for
        # `Prop`-valued `coinductive_fixpoint` / `inductive_fixpoint`
        # definitions (with `@[partial_fixpoint_monotone]` lemmas), never
        # for a computational `partial_fixpoint` definition.
        self.assertEqual(src["definition_terminators"]["partial_fixpoint"], 0)
        self.assertEqual(src["computational_partial_fixpoint_files"], [])
        self.assertGreater(
            src["definition_terminators"]["coinductive_fixpoint"], 0
        )
        self.assertGreater(src["partial_fixpoint_monotone_attribute_uses"], 0)
        compiled = census["compiled_fixpoint_modules"]
        self.assertIsNone(compiled["error"], compiled)
        audit = compiled["audit"]
        self.assertGreater(audit["declarations"], 0)
        self.assertEqual(audit["v7ComputationalPartialFixpointViolations"], 0)
        # The compiled modules do reach `Lean.Order.*` through their
        # `Prop`-level fixpoints, which the default guard deliberately
        # separates from computational `partial_fixpoint`.
        self.assertGreater(audit["v7AllLeanOrderDiagnosticHits"], 0)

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
                self.assertGreater(entry["elapsedMs"], 0.0)
                self.assertEqual(
                    set(entry["guardMs"]),
                    {"v1", "v2", "v2TablesOnly", "v4", "v7"},
                )
                for ms in entry["guardMs"].values():
                    self.assertGreaterEqual(ms, 0.0)
        # Confirm `Trusted.ITree.Diverges` coinductive_fixpoint is explicitly
        # separated from computational `partial_fixpoint`.
        self.assertGreater(
            corpora["Trusted"]["v7AllLeanOrderDiagnosticHits"], 0
        )
        bench = self.report["benchmarks"]
        self.assertGreater(bench["peak_rss_self_kib"], 0)
        self.assertGreater(bench["peak_rss_children_kib"], 0)
        self.assertGreater(bench["lean_proto_full_corpus_cli_ms"], 0.0)
        self.assertEqual(
            bench["lean_execution_mode"], proto.LEAN_EXECUTION_MODE
        )
        for key in ("python_ndjson_v1_ms", "python_ndjson_v2_ms",
                    "python_ndjson_v3_ms", "python_ndjson_v4_ms",
                    "python_ndjson_v5_ms"):
            self.assertGreaterEqual(bench[key], 0.0)

    def test_evasion_catalog_is_live_and_complete(self) -> None:
        catalog = self.report["evasion_catalog"]
        failing = [c for c in catalog if not c["pass"]]
        self.assertEqual(failing, [])
        summary = self.report["evasion_summary"]
        self.assertEqual(summary["total"], len(catalog))
        self.assertEqual(summary["passing"], len(catalog))
        for layer in ("python-ndjson", "lean-synthetic",
                      "lean-compile-time-fixture", "live-compiled-olean",
                      "lean-natVal", "lean-jsonStringEscapes"):
            with self.subTest(layer=layer):
                self.assertGreater(summary["by_layer"].get(layer, 0), 0)
        # Every vector has catalogued evidence.
        self.assertEqual(
            {c["vector"] for c in catalog},
            {"V1", "V2", "V3", "V4", "V5", "V6", "V7"},
        )
        self.assertEqual(
            summary["by_layer"]["python-ndjson"], len(proto.EVASION_CASES)
        )
        self.assertGreaterEqual(
            summary["python_ndjson_cases_by_round"].get("A4", 0), 4
        )

    def test_upstream_checkers_reproduce_issues_when_installed(self) -> None:
        up = self.report["upstream_cross_check"]
        if not up["available"]:
            self.assertEqual(up["cases"], [])
            self.skipTest(f"upstream export checkers unavailable: {up['reason']}")
        cases = {c["case"]: c for c in up["cases"]}
        # The embedded fixtures are the real exporter output, byte for byte
        # after the `meta` header.
        self.assertEqual(
            up["real_export_fixture_matches_embedded"],
            {"foo": True, "two": True},
        )
        # (nanoda, leanchecker, prototype validator)
        want = {
            "issue95_benign_foo": ("accept", "accept", "accept"),
            "issue95_imax_0_u": ("accept", "reject", "reject"),
            "issue96_benign_two": ("accept", "accept", "accept"),
            "issue96_dual_kind_def_thm": ("accept", "reject", "reject"),
            "issue16877_benign_lit": ("accept", "accept", "accept"),
            "issue16877_lone_surrogates": ("reject", "accept", "reject"),
            "issue16877_underscore_natval": ("reject", "accept", "reject"),
            "issue16877_control_a_ne_b": ("reject", "reject", "accept"),
        }
        self.assertEqual(set(cases), set(want))
        for label, (nanoda, leanchecker, validator) in want.items():
            with self.subTest(case=label):
                c = cases[label]
                self.assertEqual(c["nanoda"]["verdict"], nanoda)
                self.assertEqual(c["leanchecker"]["verdict"], leanchecker)
                self.assertEqual(
                    c["prototype_validator"]["verdict"], validator
                )
        # The validator rejects every payload that at least one upstream
        # checker wrongly accepts, and accepts every benign real export.
        self.assertGreater(cases["issue16877_benign_lit"]["lines"], 5000)


if __name__ == "__main__":
    unittest.main()
