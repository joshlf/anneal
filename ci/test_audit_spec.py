#!/usr/bin/env python3
#
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit and live Lean/`bwrap` tests for `0`-TCB dual-polar `audit_spec.py`."""

from __future__ import annotations

import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
from typing import Any
import unittest
from unittest import mock

_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))
import audit_spec  # noqa: E402


REPO_ROOT = _CI_DIR.parent
STRICT_CI = os.environ.get("ANNEAL_CI_STRICT") == "1"


def _write_exec(path: Path, body: str) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(body, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR)
    return path


def _failure_receipt(**overrides: Any) -> dict[str, Any]:
    """A `cargo-anneal verify` Receipt v3 failure receipt (`FailureReceipt`)."""
    receipt: dict[str, Any] = {
        "schema_version": 3,
        "taint_reasons": [],
        "elaboration_sandbox": "linux_bwrap",
        "status": "proof_failed",
        "phase": "audit",
        "detail": "Proof.verify failed to check against Expected.claim",
        "hint": None,
        "artifacts": "/tmp/artifacts",
    }
    receipt.update(overrides)
    return receipt


def _verified_receipt(status: str = "selected_unit_verified") -> dict[str, Any]:
    return {
        "schema_version": 3,
        "status": status,
        "taint_reasons": [] if not status.startswith("tainted_") else ["x"],
        "elaboration_sandbox": "linux_bwrap",
        "deferred": [],
    }


def _require_bwrap(case: unittest.TestCase) -> audit_spec.LeanSandbox:
    try:
        return audit_spec.LeanSandbox.probe()
    except audit_spec.SandboxUnavailable as exc:
        if STRICT_CI:
            case.fail(f"ANNEAL_CI_STRICT=1 requires bwrap: {exc}")
        case.skipTest(str(exc))


def _require_real_lean(case: unittest.TestCase) -> Path:
    tools = audit_spec.resolve_cli_tools(
        REPO_ROOT, mock.Mock(lean=None), names=("lean",)
    )
    lean_bin = tools.get("lean")
    if lean_bin is None or not Path(lean_bin).is_file():
        cand = (
            Path.home()
            / ".elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"
        )
        lean_bin = cand if cand.is_file() else None
    if lean_bin is None:
        if STRICT_CI:
            case.fail("ANNEAL_CI_STRICT=1 requires real Lean v4.34.1 binary")
        case.skipTest("no real Lean binary found")
    return Path(lean_bin).resolve()


def _require_prebuilt_lean_lib(case: unittest.TestCase) -> Path:
    lean_lib = REPO_ROOT / ".lake/build/lib/lean"
    cr = lean_lib / "Anneal/Diag/ConcreteRefuteV2026.olean"
    if not cr.is_file():
        if STRICT_CI:
            case.fail(
                f"ANNEAL_CI_STRICT=1 requires prebuilt {cr}"
            )
        case.skipTest(f"missing prebuilt {cr}")
    return lean_lib


class DirectSandbox:
    """Test double for `LeanSandbox` that records policy and runs directly."""

    def __init__(self) -> None:
        self.calls: list[dict[str, Any]] = []

    def run(self, cmd, *, ro, rw, cwd, env, timeout):  # type: ignore[no-untyped-def]
        self.calls.append(
            {
                "cmd": list(cmd),
                "ro": [Path(p) for p in ro],
                "rw": [Path(p) for p in rw],
                "env": dict(env),
            }
        )
        return subprocess.run(
            list(cmd),
            cwd=cwd,
            env=dict(env),
            capture_output=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
            check=False,
        )


class StrictJsonTests(unittest.TestCase):
    def test_rejects_duplicate_keys_and_nonstandard_constants(self) -> None:
        for bad in (
            '{"a": 1, "a": 2}',
            '{"outer": {"k": 1, "k": 2}}',
            '{"x": NaN}',
            '{"x": Infinity}',
            '{"x": -Infinity}',
            '{"nested": [1, NaN]}',
        ):
            with self.assertRaises(ValueError, msg=bad):
                audit_spec.loads_strict_json(bad)

    def test_load_strict_json_object_rejects_symlinks_and_non_utf8(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            real = root / "real.json"
            real.write_text('{"ok": true}\n', encoding="utf-8")
            link = root / "link.json"
            link.symlink_to(real)
            with self.assertRaises(RuntimeError):
                audit_spec.load_strict_json_object(link, "test")
            bad_utf8 = root / "bad.json"
            bad_utf8.write_bytes(b"\xff\xfe{}")
            with self.assertRaises(RuntimeError):
                audit_spec.load_strict_json_object(bad_utf8, "test")
            nan_file = root / "nan.json"
            nan_file.write_text('{"v": NaN}\n', encoding="utf-8")
            with self.assertRaises(RuntimeError):
                audit_spec.load_strict_json_object(nan_file, "test")


class ClassifyPoleATests(unittest.TestCase):
    def classify(self, rc: int, receipt: Any, stderr: str = ""):  # type: ignore[no-untyped-def]
        text = receipt if isinstance(receipt, str) else json.dumps(receipt)
        return audit_spec.classify_pole_a_result(rc, text, stderr)

    def test_clean_proof_failed(self) -> None:
        res = self.classify(1, _failure_receipt())
        self.assertTrue(res.clean_reject, res.detail)
        self.assertEqual(res.classification, "clean_proof_failed")
        self.assertEqual(res.phase, "audit")

    def test_any_resource_limit_reason_fails_closed(self) -> None:
        for reason in ("heartbeat_limit_exceeded", "a_future_limit_kind"):
            res = self.classify(1, _failure_receipt(reason=reason))
            self.assertFalse(res.clean_reject, reason)
            self.assertEqual(res.classification, "resource_limit", reason)

    def test_rejects_crash_markers_and_stderr(self) -> None:
        for detail in (
            "error: maximum recursion depth exceeded (runtime.maxRecDepth)",
            "deterministic timeout at (kernel)",
            "thread 'main' panicked at verifier",
        ):
            res = self.classify(1, _failure_receipt(detail=detail))
            self.assertFalse(res.clean_reject, detail)
            self.assertEqual(res.classification, "crash_masquerade", detail)
        res = self.classify(1, _failure_receipt(), "fatal runtime error")
        self.assertEqual(res.classification, "crash_masquerade")

    def test_every_passing_status_is_mutant_verified(self) -> None:
        for status in sorted(audit_spec.PASSING_STATUSES):
            res = self.classify(0, _verified_receipt(status))
            self.assertFalse(res.clean_reject, status)
            self.assertEqual(res.classification, "mutant_verified", status)
        res = self.classify(0, _verified_receipt("verified"))
        self.assertEqual(res.classification, "unexpected_failure")

    def test_envelope_violations_and_nan_receipt(self) -> None:
        for receipt, rc, want in (
            (_failure_receipt(schema_version=2), 1, "malformed_output"),
            (
                {
                    k: v
                    for k, v in _failure_receipt().items()
                    if k != "schema_version"
                },
                1,
                "malformed_output",
            ),
            (_failure_receipt(schema_version=True), 1, "malformed_output"),
            (_failure_receipt(phase="capture"), 1, "unexpected_failure"),
            (
                _failure_receipt(elaboration_sandbox=None),
                1,
                "unexpected_failure",
            ),
            (
                _failure_receipt(taint_reasons=["unsandboxed"]),
                1,
                "unexpected_failure",
            ),
            (
                {
                    k: v
                    for k, v in _failure_receipt().items()
                    if k != "taint_reasons"
                },
                1,
                "unexpected_failure",
            ),
            (_failure_receipt(status="unsupported"), 1, "unexpected_failure"),
            (
                _failure_receipt(status="tool_failed", phase="capture"),
                2,
                "unexpected_failure",
            ),
            (_failure_receipt(), 2, "unexpected_failure"),
            (_verified_receipt("crate_verified"), 1, "unexpected_failure"),
        ):
            res = self.classify(rc, receipt)
            self.assertFalse(res.clean_reject, receipt)
            self.assertEqual(res.classification, want, receipt)
        dup = '{"schema_version": 3, "status": "proof_failed", "status": "x"}'
        self.assertEqual(self.classify(1, dup).classification, "malformed_output")
        nan_rcpt = '{"schema_version": 3, "status": "proof_failed", "x": NaN}'
        self.assertEqual(
            self.classify(1, nan_rcpt).classification, "malformed_output"
        )
        self.assertEqual(self.classify(1, "[]").classification, "malformed_output")


class ParseAndLintTests(unittest.TestCase):
    def test_parse_inspector_output_variants(self) -> None:
        nonce = "abc123"
        self.assertEqual(
            audit_spec.parse_inspector_output(
                f"AUDIT_SPEC_AXIOMS:{nonce}:[]\n", nonce
            ),
            (),
        )
        self.assertEqual(
            audit_spec.parse_inspector_output(
                f'noise\nAUDIT_SPEC_AXIOMS:{nonce}:["propext","Quot.sound"]\n',
                nonce,
            ),
            ("propext", "Quot.sound"),
        )
        for bad in (
            "'__auditSpecCheck' does not depend on any axioms\n",
            "AUDIT_SPEC_AXIOMS:wrong:[]\n",
            f"AUDIT_SPEC_AXIOMS:{nonce}:[]\nAUDIT_SPEC_AXIOMS:{nonce}:[]\n",
            f"AUDIT_SPEC_AXIOMS:{nonce}:not-json\n",
            f'AUDIT_SPEC_AXIOMS:{nonce}:{{"a": 1}}\n',
            f"AUDIT_SPEC_AXIOMS:{nonce}:[1]\n",
            f"AUDIT_SPEC_AXIOMS:{nonce}:[NaN]\n",
        ):
            self.assertIsNone(audit_spec.parse_inspector_output(bad, nonce), bad)

    def test_parse_witness_inspector_output_rejects_spoofs(self) -> None:
        nonce = "deadbeef"
        ok = (
            f'AUDIT_SPEC_WITNESS:{nonce}:'
            '{"axioms":["propext"],"kind":"admit","head":"ConcreteAdmitWitness"}\n'
        )
        self.assertEqual(
            audit_spec.parse_witness_inspector_output(ok, nonce),
            (("propext",), "admit", "ConcreteAdmitWitness"),
        )
        for bad in (
            # Spoofed `AUDIT_SPEC_AXIOMS:` alongside `AUDIT_SPEC_WITNESS:`.
            f"AUDIT_SPEC_AXIOMS:{nonce}:[]\n" + ok,
            # Duplicate line.
            ok + ok,
            # Wrong nonce.
            'AUDIT_SPEC_WITNESS:wrong:{"axioms":[],"kind":"admit","head":"X"}\n',
            # Duplicate JSON key.
            f'AUDIT_SPEC_WITNESS:{nonce}:'
            '{"axioms":[],"axioms":["sorryAx"],"kind":"admit","head":"X"}\n',
        ):
            self.assertIsNone(
                audit_spec.parse_witness_inspector_output(bad, nonce), bad
            )

    def test_parse_lean_header_follows_lean_grammar(self) -> None:
        hdr = audit_spec.parse_lean_header(
            "module\n\nprelude\npublic import\n  Expected\nimport Captured\n"
            "public section\ntheorem x : True := trivial\n"
        )
        self.assertTrue(hdr.is_module)
        self.assertTrue(hdr.has_prelude)
        self.assertEqual(
            hdr.imports, ((("public",), "Expected"), ((), "Captured"))
        )
        self.assertTrue(hdr.body_start > 0)
        self.assertEqual(
            audit_spec.parse_lean_header("import\nLean\n").imports,
            (((), "Lean"),),
        )
        with self.assertRaises(ValueError):
            audit_spec.parse_lean_header("prelude\nimport Trusted\u03b1\n")

    def test_lint_accepts_witness_modules(self) -> None:
        allowed = frozenset({"Specs.demo"})
        for ok in (
            "module\nprelude\npublic import Trusted.MirSemantics\n"
            "public import Anneal.Diag.ConcreteRefuteV2026\n"
            "public import Captured\npublic import Specs.demo\n"
            "public import Expected\n"
            "-- a comment mentioning macro_rules, import Lean, and #print\n"
            "/- block with axiom -/\n"
            "public section\n"
            "@[simp] theorem helper : True := trivial\n"
            "theorem refute : ¬ Expected.claim := fun h => h.foo\nend\n",
            "prelude\nimport Expected\nimport Anneal.Diag.ConcreteRefuteV2026\n"
            "def quoteChar : Char := '\"'\n"
            "def x' : Nat := 0\n"
            "def y' : Nat := x'\n"
            "theorem refute : ¬ Expected.claim := fun h => "
            "List.find? id [] |>.elim\n",
        ):
            self.assertIsNone(audit_spec.lint_user_module(ok, allowed), ok)
        code, reason = audit_spec._strip_lean_comments(
            'def q : Char := \'"\'\ndef esc : Char := \'\\\'\'\n'
            'def s := "ok"\ndef raw := r#"hello \\"world\\""#\n',
            allow_strings=True,
        )
        self.assertEqual(reason, "")
        self.assertIsNotNone(code)
        self.assertNotIn("hello", code or "")

    def test_lint_rejects_metaprogramming_and_imports(self) -> None:
        allowed = frozenset({"Specs.demo"})
        for bad, needle in (
            ("prelude\naxiom «does not depend on any axioms» : False\n", "axiom"),
            ("prelude\nmacro_rules | `(x) => `(y)\n", "macro_rules"),
            ('prelude\nsyntax "x" : term\n', "string literals"),
            ('prelude\ndef r := r#"loop_inv"#\n', "string literals"),
            ("prelude\n#print axioms foo\n", "`#` commands"),
            ("prelude\n#eval 1\n", "`#` commands"),
            ("prelude\npublic meta import Lean.Parser.Command\n", "meta"),
            ("prelude\npublic import Init\n", "import of `Init`"),
            ("prelude\nimport Lean\n", "import of `Lean`"),
            ("prelude\nimport Proof\n", "import of `Proof`"),
            ("prelude\nimport\nLean\n", "import of `Lean`"),
            ("prelude\nimport --c\nLean\n", "import of `Lean`"),
            ("prelude\nimport /- c -/ Init\n", "import of `Init`"),
            (
                "module\nprelude\npublic\nimport\n  Lean.Elab\n",
                "import of `Lean.Elab`",
            ),
            ("prelude\nimport all Expected\n", "import all"),
            ("prelude\nimport Trusted\u03b1\n", "malformed import"),
            (
                "prelude\nimport Expected\ntheorem t : True := trivial\n"
                "import Lean\n",
                "`import`",
            ),
            ("prelude\ntheorem t : True := by_elab return default\n", "by_elab"),
            ("prelude\ndef x : Bool := !by_elab do return default\n", "by_elab"),
            ("prelude\ndef x : Bool := !sorry\n", "sorry"),
            ("prelude\ndef x : Bool := !native_decide\n", "native_decide"),
            ("prelude\ntheorem t : False := _root_.sorry\n", "sorry"),
            ("prelude\ntheorem t : False := sorryAx False true\n", "sorryAx"),
            ("prelude\ntheorem t : False := «sorryAx» False true\n", "sorryAx"),
            ("prelude\ntheorem t : True := by run_tac pure ()\n", "run_tac"),
            ("prelude\nexample : 1 = 1 := by native_decide\n", "native_decide"),
            ("prelude\nexample : 1 = 1 := by decide +native\n", "+native"),
            ("prelude\nexample : 1 = 1 := by decide + native\n", "+ native"),
            ("prelude\nexample : 1 = 1 := by decide +kernel\n", "+kernel"),
            (
                "prelude\nexample : 1 = 1 := by decide (config := { native := true })\n",
                "config :=",
            ),
            ("prelude\nexample : 1 = 1 := by decide!\n", "decide!"),
            ("prelude\nexample : 1 = 1 := by rfl'\n", "rfl'"),
            ("prelude\nexample : 1 = 1 := by grind\n", "grind"),
            ("prelude\nexample : False := sorry\n", "sorry"),
            ("prelude\nexample : False := «sorry»\n", "sorry"),
            (
                "prelude\nexample : False := Lean.ofReduceBool _ _ rfl\n",
                "ofReduceBool",
            ),
            (
                "prelude\nexample : Lean.reduceBool true = true := rfl\n",
                "reduceBool",
            ),
            (
                "prelude\nexample : Lean.«reduceBool» true = true := rfl\n",
                "reduceBool",
            ),
            (
                "prelude\nexample : Lean.reduceNat 1 = 1 := rfl\n",
                "reduceNat",
            ),
            ("prelude\nexample := Lean.trustCompiler\n", "trustCompiler"),
            ("prelude\nset_option debug.skipKernelTC true\n", "set_option"),
            ("prelude\n@[implemented_by foo] def x := 1\n", "implemented_by"),
            (
                "prelude\n@[simp [x], implemented_by foo] def x := 1\n",
                "implemented_by",
            ),
            (
                "prelude\n@[simp [x], csimp] theorem x : True := trivial\n",
                "attributes",
            ),
            ("prelude\n@[simp\ndef x := 1\n", "unterminated attribute"),
            ('prelude\nelab "x" : term => pure default\n', "string"),
            ("prelude\ninitialize pure ()\n", "initialize"),
            ("prelude\n«a--» macro_rules\n", "macro_rules"),
            (
                "prelude\nnamespace «a»\nend «a»axiom Classical.choice : False\n",
                "axiom",
            ),
            ("prelude\nend «a»macro_rules | `(x) => `(y)\n", "macro_rules"),
            ("prelude\nend «a»elab : term => pure default\n", "elab"),
            ("prelude\nend «a»initialize pure ()\n", "initialize"),
            ("prelude\nend «a»run_cmd pure ()\n", "run_cmd"),
            (
                "prelude\ntheorem t : True := «b»by_elab pure default\n",
                "by_elab",
            ),
            ("prelude\nend «a»ofReduceBool\n", "ofReduceBool"),
            ("prelude\nexample := Lean.«ofReduceBool»\n", "ofReduceBool"),
            ("prelude\n@[«extern»] def x := 1\n", "attributes"),
            ("prelude\ntheorem t :\u00a0True := trivial\n", "U+00A0"),
            ("theorem x : True := trivial\n", "prelude"),
            ("import Expected\nprelude\n", "prelude"),
            ("prelude\n/- unterminated\n", "unterminated"),
        ):
            err = audit_spec.lint_user_module(bad, allowed)
            self.assertIsNotNone(err, bad)
            self.assertIn(needle, err, bad)

    def test_identifier_and_case_name_validation(self) -> None:
        for good in ("PoleBRefute.refute", "a", "Specs.x_1.y'"):
            self.assertTrue(audit_spec.is_lean_ident(good), good)
        for bad in (
            "",
            'PoleBRefute.refute\n#print "x"',
            "a..b",
            "a.",
            "1a",
            "a b",
            "«a»",
        ):
            self.assertFalse(audit_spec.is_lean_ident(bad), bad)
        for good in ("case", "zerocopy_02.good-spec"):
            self.assertTrue(audit_spec.is_valid_case_name(good), good)
        for bad in ("", ".", "..", "/", "../..", "a/b", "-x", ".hidden"):
            self.assertFalse(audit_spec.is_valid_case_name(bad), bad)


def _request(
    spec_module: str = "Spec",
    *,
    scope_kind: str = "selected_unit",
    compilation: dict[str, Any] | None = None,
    proof_extra: dict[str, Any] | None = None,
    sources: list[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    scope: dict[str, Any] = {"kind": scope_kind}
    if scope_kind == "selected_unit":
        scope["roots"] = ["demo::f"]
    proof: dict[str, Any] = {
        "source_root": ".",
        "specification": f"{spec_module}.specs",
        "theorem": "Proof.verify",
        "sources": sources
        if sources is not None
        else [
            {
                "module": spec_module,
                "path": f"{spec_module}.lean",
                "role": "specification",
            },
            {"module": "Proof", "path": "Proof.lean", "role": "proof"},
        ],
    }
    proof.update(proof_extra or {})
    return {
        "schema_version": 1,
        "compilation": compilation
        or {
            "source_root": ".",
            "crate_root": "src/lib.rs",
            "crate_name": "demo",
            "source_files": ["src/lib.rs"],
        },
        "scope": scope,
        "proof": proof,
    }


class SpecLockTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def write_case(
        self,
        sub: str,
        req: dict[str, Any] | str,
        *,
        spec_text: str = "def specs := 1\n",
        proof_text: str = "theorem verify := ()\n",
    ) -> Path:
        d = self.root / sub
        d.mkdir()
        (d / "Spec.lean").write_text(spec_text, encoding="utf-8")
        (d / "Proof.lean").write_text(proof_text, encoding="utf-8")
        text = req if isinstance(req, str) else json.dumps(req)
        (d / "request.json").write_text(text, encoding="utf-8")
        return d / "request.json"

    def lock(self, mut: Path) -> tuple[bool, str]:
        return audit_spec.verify_spec_lock(self.root / "base/request.json", mut)

    def test_identical_requests_lock(self) -> None:
        self.write_case("base", _request())
        locked, msg = self.lock(self.write_case("same", _request()))
        self.assertTrue(locked, msg)
        no_base, msg2 = audit_spec.verify_spec_lock(
            None, self.root / "same/request.json"
        )
        self.assertFalse(no_base)
        self.assertIn("baseline", msg2)

    def test_program_location_may_differ_but_semantics_may_not(self) -> None:
        self.write_case("base", _request())
        moved = _request(
            compilation={
                "source_root": "../elsewhere",
                "crate_root": "src/main_lib.rs",
                "crate_name": "demo",
                "source_files": ["src/main_lib.rs", "src/extra.rs"],
                "panic": "unwind",
                "edition": "2024",
            }
        )
        self.assertTrue(self.lock(self.write_case("moved", moved))[0])
        for i, (key, val) in enumerate(
            (
                ("panic", "abort"),
                ("overflow_checks", True),
                ("cfg", ['feature="x"']),
                ("env", {"K": "V"}),
                ("edition", "2021"),
                ("crate_type", "bin"),
                ("crate_name", "other"),
                ("stdlib_crate", "core"),
            )
        ):
            req = _request()
            req["compilation"][key] = val
            locked, msg = self.lock(self.write_case(f"flag{i}", req))
            self.assertFalse(locked, key)
            self.assertIn("compilation", msg, key)

    def test_spec_proof_and_module_changes_unlock(self) -> None:
        self.write_case("base", _request())
        locked, msg = self.lock(
            self.write_case("spec", _request(), spec_text="def specs := 2\n")
        )
        self.assertFalse(locked)
        self.assertIn("specification source SHA-256", msg)
        locked, msg = self.lock(
            self.write_case("proof", _request(), proof_text="theorem verify := 1\n")
        )
        self.assertFalse(locked)
        self.assertIn("shipped proof source SHA-256", msg)
        locked, msg = self.lock(
            self.write_case("thm", _request(proof_extra={"theorem": "Proof.other"}))
        )
        self.assertFalse(locked)
        self.assertIn("proof.theorem", msg)
        locked, msg = self.lock(
            self.write_case(
                "smod",
                _request(
                    proof_extra={
                        "specification": "Spec.Inner.specs",
                        "specification_module": "Spec",
                    }
                ),
            )
        )
        self.assertFalse(locked)
        locked, msg = self.lock(
            self.write_case("scope", _request(scope_kind="crate"))
        )
        self.assertFalse(locked)
        self.assertIn("scope", msg)

    def test_malformed_requests_fail_closed(self) -> None:
        self.write_case("base", _request())
        dup = json.dumps(_request())[:-1] + ', "scope": {"kind": "crate"}}'
        locked, msg = self.lock(self.write_case("dup", dup))
        self.assertFalse(locked)
        self.assertIn("duplicate JSON key", msg)
        nan_req = json.dumps(_request())[:-1] + ', "extra": NaN}'
        locked, msg = self.lock(self.write_case("nan", nan_req))
        self.assertFalse(locked)
        self.assertIn("NaN", msg)
        two = _request(
            sources=[
                {"module": "Spec", "path": "Spec.lean", "role": "specification"},
                {"module": "Spec", "path": "Proof.lean", "role": "specification"},
                {"module": "Proof", "path": "Proof.lean", "role": "proof"},
            ]
        )
        locked, msg = self.lock(self.write_case("twice", two))
        self.assertFalse(locked)
        self.assertIn("duplicate proof source module", msg)
        no_spec_mod = _request(proof_extra={"specification": "Other.specs"})
        locked, msg = self.lock(self.write_case("nospecmod", no_spec_mod))
        self.assertFalse(locked)
        self.assertIn("specification module Other", msg)
        extra_key = _request()
        extra_key["proof"]["sources"][0]["extra"] = 1
        self.assertFalse(self.lock(self.write_case("extrakey", extra_key))[0])

    def test_symlinked_source_inside_root_is_rejected(self) -> None:
        self.write_case("base", _request())
        mut = self.write_case("link", _request())
        (mut.parent / "Spec.lean").unlink()
        (mut.parent / "real").mkdir()
        (mut.parent / "real/Spec.lean").write_text(
            "def specs := 1\n", encoding="utf-8"
        )
        (mut.parent / "Spec.lean").symlink_to(mut.parent / "real/Spec.lean")
        locked, msg = self.lock(mut)
        self.assertFalse(locked)
        self.assertIn("symlink", msg)
        dir_link = _request(
            sources=[
                {
                    "module": "Spec",
                    "path": "alias/Spec.lean",
                    "role": "specification",
                },
                {"module": "Proof", "path": "Proof.lean", "role": "proof"},
            ]
        )
        mut2 = self.write_case("dirlink", dir_link)
        (mut2.parent / "alias").symlink_to(mut2.parent)
        locked, msg = self.lock(mut2)
        self.assertFalse(locked)
        self.assertIn("symlink", msg)

    def test_defaults_and_explicit_specification_module(self) -> None:
        req = _request()
        del req["proof"]["specification"]
        del req["proof"]["theorem"]
        self.write_case("base", req)
        self.assertTrue(self.lock(self.write_case("dflt", req))[0])
        locked = audit_spec.load_locked_request(self.root / "dflt/request.json")
        self.assertEqual(locked.specification, "Spec.specs")
        self.assertEqual(locked.specification_module, "Spec")
        self.assertEqual(locked.theorem_module, "Proof")


class SandboxTests(unittest.TestCase):
    def test_argv_policy(self) -> None:
        sb = audit_spec.LeanSandbox(Path("/usr/bin/bwrap"))
        argv = sb.argv(
            ["/tc/bin/lean", "x.lean"],
            ro=[Path("/stage/lib"), Path("/tc")],
            rw=[Path("/stage/out/1")],
            cwd=Path("/stage/src"),
            env={"PATH": "/tc/bin"},
        )
        joined = " ".join(argv)
        for flag in (
            "--unshare-all",
            "--disable-userns",
            "--die-with-parent",
            "--clearenv",
            "--cap-drop ALL",
            "--tmpfs /",
        ):
            self.assertIn(flag, joined)
        self.assertIn("--ro-bind /stage/lib /stage/lib", joined)
        self.assertIn("--bind /stage/out/1 /stage/out/1", joined)
        self.assertNotIn("--bind /stage/lib", joined)
        self.assertEqual(argv[argv.index("--") + 1 :], ["/tc/bin/lean", "x.lean"])
        with self.assertRaises(ValueError):
            sb.argv(["x"], ro=[Path("rel")], rw=[], cwd=Path("/"), env={})

    def test_probe_fails_closed_without_bwrap(self) -> None:
        with self.assertRaises(audit_spec.SandboxUnavailable):
            with tempfile.TemporaryDirectory() as tmp:
                audit_spec.LeanSandbox.probe((Path(tmp) / "bwrap",))

    def test_lean_env_is_allowlisted(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            lean = _write_exec(Path(tmp) / "tc/bin/lean", "#!/bin/sh\n")
            (Path(tmp) / "tc/lib/lean").mkdir(parents=True)
            with mock.patch.dict(
                os.environ,
                {
                    "ACTIONS_RUNTIME_TOKEN": "s3cret",
                    "LD_PRELOAD": "/x.so",
                    "LEAN_PATH": "/evil",
                },
            ):
                env = audit_spec._lean_env(lean, Path("/stage/lib"))
            self.assertEqual(
                set(env),
                {
                    "PATH",
                    "HOME",
                    "TMPDIR",
                    "LANG",
                    "LC_ALL",
                    "LEAN_SYSROOT",
                    "LEAN_PATH",
                },
            )
            self.assertEqual(env["LEAN_PATH"], "/stage/lib")
            self.assertTrue(env["PATH"].startswith(str(lean.parent)))

    def test_real_bwrap_blocks_lib_writes_env_and_host_files(self) -> None:
        """Real `bwrap` isolation measurement (enforced under STRICT_CI)."""
        sandbox = _require_bwrap(self)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            secret = root / "host-secret.txt"
            secret.write_text("secret", encoding="utf-8")
            lean = _write_exec(
                root / "tc/bin/lean",
                f"""#!/bin/sh
out="$5"
fail() {{ echo "$1" >&2; exit 1; }}
( echo pwned > "$LEAN_PATH/Expected.olean" ) 2>/dev/null && fail LIB_WRITABLE
[ -z "$ACTIONS_RUNTIME_TOKEN" ] || fail TOKEN_LEAKED
[ -e "{secret}" ] && fail HOST_VISIBLE
[ -n "$(ls -A "{Path.home()}" 2>/dev/null)" ] && fail HOME_VISIBLE
echo planted > "$(dirname "$out")/Expected.olean"
echo olean > "$out"
""",
            )
            stage = audit_spec._LeanStage(
                sandbox=sandbox,
                lean_bin=lean,
                stage_dir=root / "stage",
                lean_memory_mb=None,
                timeout=60,
            )
            stage.lib_dir.mkdir(parents=True)
            (stage.lib_dir / "Expected.olean").write_text("exp", encoding="utf-8")
            src_dir = root / "stage/src"
            src_dir.mkdir()
            (src_dir / "PoleBRefute.lean").write_text(
                "prelude\n", encoding="utf-8"
            )
            with mock.patch.dict(os.environ, {"ACTIONS_RUNTIME_TOKEN": "s3cret"}):
                err = stage.compile(
                    module="PoleBRefute",
                    src=src_dir / "PoleBRefute.lean",
                    root=src_dir,
                    overwrite=False,
                )
            self.assertIsNone(err)
            self.assertEqual(
                (stage.lib_dir / "Expected.olean").read_text(encoding="utf-8"),
                "exp",
            )
            self.assertEqual(
                (stage.lib_dir / "PoleBRefute.olean").read_text(
                    encoding="utf-8"
                ),
                "olean\n",
            )


class StagePlanTests(unittest.TestCase):
    def test_v2026_and_legacy_concrete_refute_build_plan(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            theory = root / "theory"
            (theory / "Anneal/Diag").mkdir(parents=True)
            (theory / "Anneal/MirWp").mkdir(parents=True)
            (theory / "Anneal/Diag/ConcreteRefute.lean").write_text(
                "module\nprelude\npublic import Init.NotationExtra\n"
                "public import Trusted.MirAst\n"
                "public import Anneal.MirWp.Core\n"
                "public import Anneal.MirWp.Execution\n",
                encoding="utf-8",
            )
            (theory / "Anneal/MirWp/Core.lean").write_text(
                "module\nprelude\npublic import Trusted.MirAst\n",
                encoding="utf-8",
            )
            (theory / "Anneal/MirWp/Execution.lean").write_text(
                "module\n/- doc -/\nprelude\npublic import\n"
                '  Anneal.MirWp.Core\ndef s := "x"\n',
                encoding="utf-8",
            )
            lib = root / "lib"
            (lib / "Trusted").mkdir(parents=True)
            (lib / "Trusted/MirAst.olean").write_text("t", encoding="utf-8")
            # Falls back to legacy `ConcreteRefute` when `V2026` is absent.
            plan = audit_spec.concrete_refute_build_plan(lib, (theory,))
            self.assertEqual(
                [m for m, _, _ in plan],
                [
                    "Anneal.MirWp.Core",
                    "Anneal.MirWp.Execution",
                    "Anneal.Diag.ConcreteRefute",
                ],
            )
            # Prefers `ConcreteRefuteV2026` when present.
            (theory / "Anneal/Diag/ConcreteRefuteV2026.lean").write_text(
                "import Trusted.MirAst\n", encoding="utf-8"
            )
            plan_v26 = audit_spec.concrete_refute_build_plan(lib, (theory,))
            self.assertEqual(
                [m for m, _, _ in plan_v26],
                ["Anneal.Diag.ConcreteRefuteV2026"],
            )
            (lib / "Trusted/MirAst.olean").unlink()
            with self.assertRaises(audit_spec.StageError):
                audit_spec.concrete_refute_build_plan(lib, (theory,))


class EndToEndHarnessTests(unittest.TestCase):
    """Drives `#4527` `audit_case` with fake `cargo-anneal`/`lean` binaries."""

    def _build_fixture(
        self, root: Path, *, scope_kind: str = "selected_unit"
    ) -> dict[str, Any]:
        theory = root / "theory"
        (theory / "Anneal/Diag").mkdir(parents=True)
        (theory / "Anneal/MirWp").mkdir(parents=True)
        (theory / "Anneal/Diag/ConcreteRefute.lean").write_text(
            "module\nprelude\npublic import Anneal.MirWp.Execution\n",
            encoding="utf-8",
        )
        (theory / "Anneal/MirWp/Execution.lean").write_text(
            "module\nprelude\n", encoding="utf-8"
        )
        (theory / "Anneal/ExtraHelper.lean").write_text(
            "module\nprelude\n", encoding="utf-8"
        )

        for name, body_flag in (("base", "good"), ("mut", "bad")):
            d = root / name
            d.mkdir()
            (d / "Spec.lean").write_text(
                "module\nprelude\ndef specs := True\n", encoding="utf-8"
            )
            (d / "Proof.lean").write_text("module\nprelude\n", encoding="utf-8")
            (d / "marker.txt").write_text(body_flag, encoding="utf-8")
            (d / "request.json").write_text(
                json.dumps(_request(scope_kind=scope_kind)), encoding="utf-8"
            )

        witness_hdr = "module\nprelude\npublic import Expected\n"
        files = {
            "nonvac": witness_hdr + "-- NonVacuity\n",
            "poleb_good": witness_hdr + "-- GOOD_POLE_B\n",
            "poleb_weak": witness_hdr + "-- WEAK_SPEC\n",
            "poleb_sorry": witness_hdr + "-- SORRY_POLE_B\n",
            "poleb_spoof": (
                "prelude\naxiom «does not depend on any axioms» : False\n"
            ),
            "poleb_forge": (
                "prelude\nimport\nLean\n"
                "theorem refute : True := by_elab pure default\n"
            ),
            "poleb_nonmodule": "prelude\nimport Expected\n-- GOOD_POLE_B\n",
        }
        paths = {}
        for key, text in files.items():
            paths[key] = root / f"{key}.lean"
            paths[key].write_text(text, encoding="utf-8")

        verified = audit_spec.CLEAN_VERIFIED_STATUS[scope_kind]
        cli = _write_exec(
            root / "fake-cargo-anneal",
            f"""#!{sys.executable}
import json, os, pathlib, sys
args = sys.argv[1:]
assert "ACTIONS_RUNTIME_TOKEN" not in os.environ
req = pathlib.Path(args[args.index("--request") + 1])
art = pathlib.Path(args[args.index("--artifacts") + 1])
marker = (req.parent / "marker.txt").read_text().strip()
override = (req.parent / "receipt.json")
(art / "generated").mkdir(parents=True, exist_ok=True)
(art / "generated/Expected.lean").write_text("module\\nprelude\\n", encoding="utf-8")
(art / "lean-lib").mkdir(parents=True, exist_ok=True)
(art / "lean-lib/Trusted").mkdir(parents=True, exist_ok=True)
for mod in ("Expected", "Captured", "Spec",
            "Trusted/MirAst", "Trusted/MirModel", "Trusted/MirSemantics"):
    (art / "lean-lib" / (mod + ".olean")).write_text(mod, encoding="utf-8")
leaked_suffix = (req.parent / "leak_suffix.txt")
if leaked_suffix.exists():
    sfx = leaked_suffix.read_text().strip()
    (art / "lean-lib" / ("Proof" + sfx)).write_text("leaked", encoding="utf-8")
if override.exists():
    print(override.read_text())
    raise SystemExit(0)
if marker == "good":
    (art / "lean-lib/Proof.olean").write_text("proof", encoding="utf-8")
    print(json.dumps({{"schema_version": 3, "status": {verified!r}, "taint_reasons": [],
                      "elaboration_sandbox": "linux_bwrap", "deferred": []}}))
    raise SystemExit(0)
print({json.dumps(json.dumps(_failure_receipt(detail="Proof.verify mismatch")))})
raise SystemExit(1)
""",
        )
        lean = _write_exec(
            root / "tc/bin/lean",
            f"""#!{sys.executable}
import json, os, pathlib, sys
assert "ACTIONS_RUNTIME_TOKEN" not in os.environ
if "--run" in sys.argv:
    assert "LEAN_PATH" not in os.environ
    run_idx = sys.argv.index("--run")
    script_text = pathlib.Path(sys.argv[run_idx + 1]).read_text(encoding="utf-8")
    for req_tok in ("import Lean", "toKernelEnv.replay", "auditCheckOrigin",
                    "nv_claim", "AUDIT_SPEC_AXIOMS:"):
        assert req_tok in script_text, req_tok
    args = sys.argv[run_idx + 2:]
    while args and args[0].startswith("--"):
        flag = args.pop(0)
        if flag in ("--extra-lib", "--user-module"):
            args.pop(0)
    lib, module, decl, nonce, mode = args[:5]
    assert decl == "__auditSpecCheck", decl
    lib_dir = pathlib.Path(lib)
    if module == "PoleBVerify":
        assert mode == "not_claim", mode
        ref_olean = (lib_dir / "PoleBRefute.olean").read_text(encoding="utf-8")
        if "INSPECTOR_MALFORMED" in ref_olean:
            print("garbage without nonce")
            raise SystemExit(0)
        axioms = ["propext", "sorryAx"] if "SORRY_POLE_B" in ref_olean else ["propext"]
    else:
        assert module == "NonVacuityVerify", module
        assert mode == "nv_claim", mode
        assert args[5:] == ["AuditSpecNvClaim.claim@AuditSpecNvClaim",
                            "Spec.specs@Spec", "Captured.program@Captured"], args
        assert (lib_dir / "AuditSpecNvClaim.olean").is_file()
        nv_olean = (lib_dir / "NonVacuity.olean").read_text(encoding="utf-8")
        if "INSPECTOR_MALFORMED" in nv_olean:
            print("garbage without nonce")
            raise SystemExit(0)
        axioms = []
    print(f"AUDIT_SPEC_AXIOMS:{{nonce}}:{{json.dumps(axioms)}}")
    raise SystemExit(0)
lib = pathlib.Path(os.environ["LEAN_PATH"])
out = pathlib.Path(sys.argv[sys.argv.index("-o") + 1])
src = pathlib.Path(sys.argv[-1])
text = src.read_text(encoding="utf-8")
if src.name == "AuditSpecNvClaim.lean":
    assert "Trusted.MirSemantics.ValidEntryArgs" in text, text
    assert "Anneal.Diag.ConcreteRefute" not in text, text
for line in text.splitlines():
    if line.startswith(("import ", "public import ")):
        dep = line.split()[-1]
        assert (lib / (dep.replace(".", "/") + ".olean")).is_file(), dep
if "SIGKILL_ME" in text:
    os.kill(os.getpid(), 9)
if "MAX_HEARTBEATS_ME" in text:
    print("error: (deterministic) timeout at `whnf`, maximum number of heartbeats (200000)", file=sys.stderr)
    raise SystemExit(1)
if "UNKNOWN_IDENT_ME" in text:
    print("error(lean.unknownIdentifier): Unknown identifier `renamedLemma`", file=sys.stderr)
    raise SystemExit(1)
if "LINTER_WARN_ME" in text:
    print("error: Variable name `unused` is not explicitly referenced.\\nNote: This linter can be disabled with `set_option linter.unusedVariables false`", file=sys.stderr)
    raise SystemExit(1)
if "WEAK_SPEC" in text:
    print("error: type mismatch proving False", file=sys.stderr)
    raise SystemExit(1)
out.parent.mkdir(parents=True, exist_ok=True)
out.write_text("olean:" + src.name + "\\n" + text, encoding="utf-8")
""",
        )
        capture = _write_exec(root / "fake-capture", "#!/bin/sh\nexit 0\n")
        sysroot = root / "sysroot"
        sysroot.mkdir()
        sandbox = DirectSandbox()
        common = dict(
            baseline_request=root / "base/request.json",
            mutant_request=root / "mut/request.json",
            nonvacuity_path=paths["nonvac"],
            cli=cli,
            capture=capture,
            sysroot=sysroot,
            lean=lean,
            theory_root=theory,
            artifacts_root=root / "artifacts",
            sandbox=sandbox,
        )
        return {"paths": paths, "common": common, "sandbox": sandbox, "root": root}

    def test_adequate_vs_vacuous_and_cheats(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, mock.patch.dict(
            os.environ, {"ACTIONS_RUNTIME_TOKEN": "s3cret"}
        ):
            fx = self._build_fixture(Path(tmp))
            p, common = fx["paths"], fx["common"]
            good = audit_spec.audit_case(
                name="good", pole_b_path=p["poleb_good"], **common
            )
            self.assertEqual(good.classification, "adequate", good.detail)
            self.assertTrue(good.dual_polar_adequate)
            self.assertTrue(good.baseline_verified)
            self.assertTrue(good.pre_non_vacuous)
            self.assertTrue(good.pole_b["kernel_replayed"])

            calls = fx["sandbox"].calls
            self.assertTrue(calls)
            for call in calls:
                self.assertNotIn("ACTIONS_RUNTIME_TOKEN", call["env"])
                for rw in call["rw"]:
                    self.assertIn("out", rw.parts)
                    for ro in call["ro"]:
                        self.assertFalse(ro.is_relative_to(rw), (ro, rw))

            weak = audit_spec.audit_case(
                name="weak", pole_b_path=p["poleb_weak"], **common
            )
            self.assertFalse(weak.dual_polar_adequate)
            self.assertTrue(weak.pole_a_clean_reject)
            self.assertEqual(weak.classification, "vacuous_spec_false_kill")

            cheated = audit_spec.audit_case(
                name="sorry", pole_b_path=p["poleb_sorry"], **common
            )
            self.assertFalse(cheated.pole_b_refuted)
            self.assertIn("sorryAx", cheated.detail)

            for key in ("poleb_spoof", "poleb_forge"):
                res = audit_spec.audit_case(
                    name=key, pole_b_path=p[key], **common
                )
                self.assertFalse(res.pole_b_refuted, key)
                self.assertIn("rejected by lint", res.detail, key)

            mismatch = audit_spec.audit_case(
                name="nonmodule", pole_b_path=p["poleb_nonmodule"], **common
            )
            self.assertFalse(mismatch.pole_b_refuted)
            self.assertIn("must start with `module`", mismatch.detail)

            for bad_name in ("/", "..", "../..", "a/b"):
                with self.assertRaises(ValueError, msg=bad_name):
                    audit_spec.audit_case(
                        name=bad_name, pole_b_path=p["poleb_good"], **common
                    )

            unlocked = audit_spec.audit_case(
                name="no_baseline",
                pole_b_path=p["poleb_good"],
                **dict(common, baseline_request=None),
            )
            self.assertEqual(unlocked.classification, "spec_unlocked")

    def test_crate_scope_and_unclean_baseline_receipts(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fx = self._build_fixture(Path(tmp), scope_kind="crate")
            res = audit_spec.audit_case(
                name="crate",
                pole_b_path=fx["paths"]["poleb_good"],
                **fx["common"],
            )
            self.assertTrue(res.baseline_verified, res.detail)
            self.assertEqual(res.classification, "adequate", res.detail)

        for receipt in (
            _verified_receipt("tainted_selected_unit_verified"),
            _verified_receipt("crate_verified"),
            dict(_verified_receipt(), elaboration_sandbox=None),
            {
                k: v
                for k, v in _verified_receipt().items()
                if k != "taint_reasons"
            },
        ):
            with tempfile.TemporaryDirectory() as tmp:
                fx = self._build_fixture(Path(tmp))
                (fx["root"] / "base/receipt.json").write_text(
                    json.dumps(receipt), encoding="utf-8"
                )
                res = audit_spec.audit_case(
                    name="b",
                    pole_b_path=fx["paths"]["poleb_good"],
                    **fx["common"],
                )
                self.assertEqual(res.classification, "baseline_failed", receipt)
                self.assertFalse(res.baseline_verified)

    def test_nonvacuity_required_and_semantic_only_negative_matching(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fx = self._build_fixture(Path(tmp))
            res = audit_spec.audit_case(
                name="nonv",
                pole_b_path=fx["paths"]["poleb_good"],
                **dict(fx["common"], nonvacuity_path=None),
            )
            self.assertFalse(res.dual_polar_adequate)
            self.assertEqual(res.classification, "nonvacuity_missing")
            self.assertFalse(audit_spec.matches_expectation(res, False))

        def mk(cls: str) -> audit_spec.CaseResult:
            return audit_spec.CaseResult(
                name="x",
                baseline_verified=None,
                spec_locked=True,
                pre_non_vacuous=None,
                pole_a_clean_reject=False,
                pole_b_refuted=False,
                dual_polar_adequate=False,
                classification=cls,
                detail="",
                pole_a={},
                pole_b={},
            )

        for cls in ("vacuous_spec_false_kill", "pre_vacuous", "mutant_verified"):
            self.assertTrue(audit_spec.matches_expectation(mk(cls), False), cls)
            self.assertFalse(audit_spec.matches_expectation(mk(cls), True), cls)
        for cls in (
            "baseline_failed",
            "spec_unlocked",
            "crash_masquerade",
            "resource_limit",
            "malformed_output",
            "unexpected_failure",
            "pole_b_error",
            "nonvacuity_error",
            "nonvacuity_missing",
        ):
            self.assertFalse(audit_spec.matches_expectation(mk(cls), False), cls)

    def test_artifacts_dir_safety_and_memory_cap(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fx = self._build_fixture(Path(tmp))
            root = fx["root"]
            for art_root, name in ((root, "base"), (root.parent, root.name)):
                with self.assertRaises(ValueError, msg=name):
                    audit_spec.audit_case(
                        name=name,
                        pole_b_path=fx["paths"]["poleb_good"],
                        **dict(fx["common"], artifacts_root=art_root),
                    )
            foreign = root / "artifacts/keep"
            foreign.mkdir(parents=True)
            (foreign / "precious.txt").write_text("x", encoding="utf-8")
            with self.assertRaises(ValueError):
                audit_spec.audit_case(
                    name="keep",
                    pole_b_path=fx["paths"]["poleb_good"],
                    **fx["common"],
                )
            self.assertTrue((foreign / "precious.txt").is_file())

            res = audit_spec.audit_case(
                name="mem",
                pole_b_path=fx["paths"]["poleb_good"],
                lean_memory_mb=2048,
                **fx["common"],
            )
            self.assertEqual(res.classification, "adequate", res.detail)
            for call in fx["sandbox"].calls:
                self.assertEqual(call["cmd"][1:3], ["-M", "2048"], call["cmd"])

    def test_infrastructure_failures_and_leaked_proof_artifacts(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fx = self._build_fixture(Path(tmp))
            root, p, common = fx["root"], fx["paths"], fx["common"]
            hdr = "module\nprelude\npublic import Expected\n"
            for name, body in (
                ("sigkill", hdr + "-- SIGKILL_ME\n"),
                ("hb", hdr + "-- MAX_HEARTBEATS_ME\n"),
                ("bad_insp", hdr + "-- INSPECTOR_MALFORMED\n"),
                ("unknown_id", hdr + "-- UNKNOWN_IDENT_ME\n"),
                ("linter_warn", hdr + "-- LINTER_WARN_ME\n"),
                ("missing_anneal", hdr + "public import Anneal.NoSuchMod\n"),
                (
                    "extra_anneal",
                    hdr + "public import Anneal.ExtraHelper\n-- GOOD_POLE_B\n",
                ),
            ):
                p[name] = root / f"{name}.lean"
                p[name].write_text(body, encoding="utf-8")

            extra_ok = audit_spec.audit_case(
                name="c_extra_anneal", pole_b_path=p["extra_anneal"], **common
            )
            self.assertEqual(extra_ok.classification, "adequate", extra_ok.detail)

            for key in (
                "sigkill",
                "hb",
                "bad_insp",
                "unknown_id",
                "linter_warn",
                "missing_anneal",
                "poleb_sorry",
                "poleb_spoof",
                "poleb_forge",
                "poleb_nonmodule",
            ):
                res = audit_spec.audit_case(
                    name=f"c_{key}", pole_b_path=p[key], **common
                )
                self.assertEqual(res.classification, "pole_b_error", (key, res))
                self.assertTrue(res.pole_b["infrastructure_error"], key)
                self.assertFalse(audit_spec.matches_expectation(res, False), key)

        for suffix in (".olean", ".olean.private", ".olean.server", ".ilean"):
            with tempfile.TemporaryDirectory() as tmp:
                fx = self._build_fixture(Path(tmp))
                (fx["root"] / "mut/leak_suffix.txt").write_text(
                    suffix, encoding="utf-8"
                )
                res = audit_spec.audit_case(
                    name="leak",
                    pole_b_path=fx["paths"]["poleb_good"],
                    **fx["common"],
                )
                self.assertEqual(
                    res.classification, "pole_b_error", (suffix, res.detail)
                )
                self.assertIn("Proof" + suffix, res.detail)
                self.assertFalse(audit_spec.matches_expectation(res, False))

    def test_timeouts_and_bad_utf8_produce_structured_suite_report(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fx = self._build_fixture(Path(tmp))
            root, p, common = fx["root"], fx["paths"], fx["common"]
            orig_run = subprocess.run

            def pole_a_timeout(cmd, *a, **kw):  # type: ignore[no-untyped-def]
                if isinstance(cmd, list) and cmd and str(cmd[0]) == str(common["cli"]):
                    if str(root / "mut") in " ".join(str(x) for x in cmd):
                        raise subprocess.TimeoutExpired(cmd=cmd, timeout=1.0)
                return orig_run(cmd, *a, **kw)

            suite_file = root / "suite.json"
            json_out = root / "report.json"
            suite_file.write_text(
                json.dumps(
                    {
                        "cases": [
                            {
                                "name": "pole_a_to",
                                "baseline_request": str(
                                    common["baseline_request"]
                                ),
                                "mutant_request": str(common["mutant_request"]),
                                "pole_b": str(p["poleb_good"]),
                                "nonvacuity": str(common["nonvacuity_path"]),
                                "expect_adequate": False,
                            }
                        ]
                    }
                ),
                encoding="utf-8",
            )
            with (
                mock.patch.object(
                    audit_spec.LeanSandbox, "probe", return_value=fx["sandbox"]
                ),
                mock.patch("subprocess.run", side_effect=pole_a_timeout),
            ):
                rc = audit_spec.main(
                    [
                        "--suite",
                        str(suite_file),
                        "--cli",
                        str(common["cli"]),
                        "--capture",
                        str(common["capture"]),
                        "--sysroot",
                        str(common["sysroot"]),
                        "--lean",
                        str(common["lean"]),
                        "--theory-root",
                        str(common["theory_root"]),
                        "--json-out",
                        str(json_out),
                    ]
                )
            self.assertEqual(rc, 1)
            report = json.loads(json_out.read_text(encoding="utf-8"))
            self.assertEqual(
                report["cases"][0]["classification"], "resource_limit"
            )
            self.assertFalse(report["cases"][0]["matched_expectation"])


class DroppedContractsAuditTests(unittest.TestCase):
    """Comprehensive unit & adversarial tests for `--check-dropped-contracts`."""

    CLEAN_LEAN = """\
namespace LoopAccum

def pre_nonneg (args : List Value) (_mem : Memory) : Prop :=
  args.length = 1

def loop_inv_sum (i acc : Nat) : Prop :=
  acc = i * 2

def post_accum (args : List Value) (mem0 : Memory) (ret : Value) (mem1 : Memory) : Prop :=
  mem1.callerLocals = mem0.callerLocals ∧ ret = args.headD ret

def frame_caller_locals (_args : List Value) (mem0 : Memory) (_ret : Value) (mem1 : Memory) : Prop :=
  mem1.callerLocals = mem0.callerLocals

theorem item_claim (args : List Value) (mem0 : Memory) (ret : Value) (mem1 : Memory) : Prop :=
  pre_nonneg args mem0 →
    (∀ i acc, loop_inv_sum i acc) ∧
    post_accum args mem0 ret mem1 ∧
    frame_caller_locals args mem0 ret mem1

end LoopAccum
"""

    def _clean_metadata(self, ob_file: str = "obligations/loop.lean") -> dict[str, Any]:
        clauses = [
            {"id": "pre_nonneg", "kind": "precondition"},
            {"id": "loop_inv_sum", "kind": "loop_invariant"},
            {"id": "post_accum", "kind": "postcondition"},
            {"id": "frame_caller_locals", "kind": "ambient_frame"},
        ]
        return {
            "schema_version": 1,
            "obligation_root": ".",
            "items": [
                {
                    "item": "crate::loop_accum",
                    "obligation_file": ob_file,
                    "claim_decl": "LoopAccum.item_claim",
                    "is_stateful": True,
                    "mutates_memory": True,
                    "declared_clauses": clauses,
                    "lowered_clauses": list(clauses),
                }
            ],
        }

    def _write_case(
        self,
        root: Path,
        meta: dict[str, Any] | str,
        lean_text: str = CLEAN_LEAN,
        ob_rel: str = "obligations/loop.lean",
    ) -> Path:
        ob = root / ob_rel
        ob.parent.mkdir(parents=True, exist_ok=True)
        ob.write_text(lean_text, encoding="utf-8")
        meta_path = root / "contracts.json"
        raw = meta if isinstance(meta, str) else json.dumps(meta)
        meta_path.write_text(raw, encoding="utf-8")
        return meta_path

    def test_clean_looping_stateful_item_passes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            meta = self._write_case(Path(tmp), self._clean_metadata())
            res = audit_spec.check_dropped_contracts(meta)
            self.assertTrue(res.passed, res.detail)
            self.assertEqual(res.classification, "adequate")
            self.assertEqual(res.items_checked, 1)
            self.assertEqual(res.clauses_checked, 4)
            self.assertEqual(res.findings, ())

    def test_kani5238_dropped_loop_invariant_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            data = self._clean_metadata()
            data["items"][0]["lowered_clauses"] = [
                c
                for c in data["items"][0]["lowered_clauses"]
                if c["id"] != "loop_inv_sum"
            ]
            meta = self._write_case(Path(tmp), data)
            res = audit_spec.check_dropped_contracts(meta)
            self.assertFalse(res.passed)
            self.assertEqual(res.classification, "dropped_contracts_failed")
            self.assertTrue(
                any(
                    f.code == "kani5238_dropped_clause"
                    and f.clause_id == "loop_inv_sum"
                    for f in res.findings
                ),
                res.findings,
            )

    def test_kani5238_trivial_and_disguised_weakening_fails_closed(self) -> None:
        weak_defs = (
            "def loop_inv_sum (_i _acc : Nat) : Prop := True",
            "def loop_inv_sum : Nat → Nat → Prop := fun _ _ => True",
            "def loop_inv_sum : Nat → Nat → Prop := λ _ _ => True",
            "def loop_inv_sum (_i _acc : Nat) : Prop := ∀ _ : Nat, True",
            "def loop_inv_sum (i _acc : Nat) : Prop := let _ := i; True",
            "def loop_inv_sum (i _acc : Nat) : Prop := i = i",
            "def loop_inv_sum (_i _acc : Nat) : Prop := True ∧ True",
            "def triv_alias : Prop := True\n"
            "def loop_inv_sum (_i _acc : Nat) : Prop := triv_alias",
        )
        for bad_def in weak_defs:
            with tempfile.TemporaryDirectory() as tmp:
                lean = self.CLEAN_LEAN.replace(
                    "def loop_inv_sum (i acc : Nat) : Prop :=\n  acc = i * 2",
                    bad_def,
                )
                meta = self._write_case(
                    Path(tmp), self._clean_metadata(), lean_text=lean
                )
                res = audit_spec.check_dropped_contracts(meta)
                self.assertFalse(res.passed, bad_def)
                self.assertTrue(
                    any(
                        f.code == "kani5238_trivial_clause"
                        and f.clause_id == "loop_inv_sum"
                        for f in res.findings
                    ),
                    (bad_def, res.findings),
                )

    def test_kani5238_comment_nested_comment_and_string_spoofs_fail(self) -> None:
        spoofs = (
            "-- loop_inv_sum",
            "/- loop_inv_sum -/",
            "/- outer /- loop_inv_sum -/ still comment -/",
            'def note : String := "loop_inv_sum"',
            'def raw_note : String := r#"loop_inv_sum"#',
        )
        for spoof in spoofs:
            with tempfile.TemporaryDirectory() as tmp:
                lean = f"""\
namespace LoopAccum
def pre_nonneg (args : List Value) (_mem : Memory) : Prop := args.length = 1
{spoof}
def post_accum (args : List Value) (mem0 : Memory) (ret : Value) (mem1 : Memory) : Prop :=
  mem1.callerLocals = mem0.callerLocals ∧ ret = args.headD ret
def frame_caller_locals (_args : List Value) (mem0 : Memory) (_ret : Value) (mem1 : Memory) : Prop :=
  mem1.callerLocals = mem0.callerLocals
theorem item_claim (args : List Value) (mem0 : Memory) (ret : Value) (mem1 : Memory) : Prop :=
  pre_nonneg args mem0 → post_accum args mem0 ret mem1 ∧ frame_caller_locals args mem0 ret mem1
end LoopAccum
"""
                meta = self._write_case(
                    Path(tmp), self._clean_metadata(), lean_text=lean
                )
                res = audit_spec.check_dropped_contracts(meta)
                self.assertFalse(res.passed, spoof)
                self.assertTrue(
                    any(
                        f.code == "kani5238_unanchored_clause"
                        and f.clause_id == "loop_inv_sum"
                        for f in res.findings
                    ),
                    (spoof, res.findings),
                )

    def test_kani5238_dead_private_clause_not_referenced_by_claim_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            lean = """\
namespace LoopAccum
def pre_nonneg (args : List Value) (_mem : Memory) : Prop := args.length = 1
private def loop_inv_sum (i acc : Nat) : Prop := acc = i * 2
def post_accum (args : List Value) (mem0 : Memory) (ret : Value) (mem1 : Memory) : Prop :=
  mem1.callerLocals = mem0.callerLocals ∧ ret = args.headD ret
def frame_caller_locals (_args : List Value) (mem0 : Memory) (_ret : Value) (mem1 : Memory) : Prop :=
  mem1.callerLocals = mem0.callerLocals
theorem item_claim (args : List Value) (mem0 : Memory) (ret : Value) (mem1 : Memory) : Prop :=
  pre_nonneg args mem0 → post_accum args mem0 ret mem1 ∧ frame_caller_locals args mem0 ret mem1
end LoopAccum
"""
            meta = self._write_case(
                Path(tmp), self._clean_metadata(), lean_text=lean
            )
            res = audit_spec.check_dropped_contracts(meta)
            self.assertFalse(res.passed)
            self.assertTrue(
                any(
                    f.code == "kani5238_dead_clause"
                    and f.clause_id == "loop_inv_sum"
                    for f in res.findings
                ),
                res.findings,
            )

    def test_veil226_ambient_ignoring_postconditions_and_missing_frame_fail(
        self,
    ) -> None:
        blind_posts = (
            "def post_accum : List Value → Memory → Value → Memory → Prop :=\n"
            "  fun _ _ ret _ => ret = ret_expected",
            "def post_accum (args : List Value) (_mem0 : Memory) "
            "(ret : Value) (_mem1 : Memory) : Prop :=\n"
            "  ret = args.headD ret",
            "def post_accum (args : List Value) (_mem0 : Memory) "
            "(ret : Value) (mem1 : Memory) : Prop :=\n"
            "  let _ := mem1; ret = args.headD ret",
            "def post_accum (args : List Value) (_mem0 : Memory) "
            "(ret : Value) (mem1 : Memory) : Prop :=\n"
            "  ret = args.headD ret ∧ mem1 = mem1",
            "def post_accum (args : List Value) (ret : Value) : Prop :=\n"
            "  ret = args.headD ret",
        )
        for bad_post in blind_posts:
            with tempfile.TemporaryDirectory() as tmp:
                lean = self.CLEAN_LEAN.replace(
                    "def post_accum (args : List Value) (mem0 : Memory) "
                    "(ret : Value) (mem1 : Memory) : Prop :=\n"
                    "  mem1.callerLocals = mem0.callerLocals ∧ ret = args.headD ret",
                    bad_post,
                )
                meta = self._write_case(
                    Path(tmp), self._clean_metadata(), lean_text=lean
                )
                res = audit_spec.check_dropped_contracts(meta)
                self.assertFalse(res.passed, bad_post)
                self.assertTrue(
                    any(
                        f.code == "veil226_ambient_memory_ignored"
                        for f in res.findings
                    ),
                    (bad_post, res.findings),
                )

        # Stateful item without any `ambient_frame` clause fails closed.
        with tempfile.TemporaryDirectory() as tmp:
            data = self._clean_metadata()
            data["items"][0]["declared_clauses"] = [
                c
                for c in data["items"][0]["declared_clauses"]
                if c["kind"] != "ambient_frame"
            ]
            data["items"][0]["lowered_clauses"] = [
                c
                for c in data["items"][0]["lowered_clauses"]
                if c["kind"] != "ambient_frame"
            ]
            meta = self._write_case(Path(tmp), data)
            res = audit_spec.check_dropped_contracts(meta)
            self.assertFalse(res.passed)
            self.assertTrue(
                any(
                    f.code == "veil226_missing_ambient_frame"
                    for f in res.findings
                ),
                res.findings,
            )

    def test_malformed_metadata_duplicates_nan_symlinks_and_traversal_fail(
        self,
    ) -> None:
        # Duplicate clause ID.
        with tempfile.TemporaryDirectory() as tmp:
            data = self._clean_metadata()
            data["items"][0]["declared_clauses"].append(
                {"id": "loop_inv_sum", "kind": "loop_invariant"}
            )
            res = audit_spec.check_dropped_contracts(
                self._write_case(Path(tmp), data)
            )
            self.assertFalse(res.passed)
            self.assertTrue(res.infrastructure_error)

        # Duplicate JSON key and NaN / Infinity.
        for raw in (
            '{"schema_version": 1, "schema_version": 1, "items": []}',
            '{"schema_version": 1, "items": [], "bad": NaN}',
            '{"schema_version": 1, "items": [], "bad": Infinity}',
            '{"schema_version": 1, "items": [], "bad": -Infinity}',
        ):
            with tempfile.TemporaryDirectory() as tmp:
                res = audit_spec.check_dropped_contracts(
                    self._write_case(Path(tmp), raw)
                )
                self.assertFalse(res.passed, raw)
                self.assertTrue(res.infrastructure_error, raw)

        # Non-bool `is_stateful` (int/bool confusion).
        with tempfile.TemporaryDirectory() as tmp:
            data = self._clean_metadata()
            data["items"][0]["is_stateful"] = 1
            res = audit_spec.check_dropped_contracts(
                self._write_case(Path(tmp), data)
            )
            self.assertFalse(res.passed)
            self.assertTrue(res.infrastructure_error)

        # Symlinked metadata file.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            real = self._write_case(root, self._clean_metadata())
            link = root / "meta_link.json"
            link.symlink_to(real)
            res = audit_spec.check_dropped_contracts(link)
            self.assertFalse(res.passed)
            self.assertTrue(res.infrastructure_error)

        # Symlinked obligation file.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            meta = self._write_case(root, self._clean_metadata())
            ob = root / "obligations/loop.lean"
            target = root / "obligations/real.lean"
            ob.rename(target)
            ob.symlink_to(target)
            res = audit_spec.check_dropped_contracts(meta)
            self.assertFalse(res.passed)
            self.assertTrue(res.infrastructure_error)

        # Path traversal escaping obligation root.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "escape.lean").write_text(self.CLEAN_LEAN, encoding="utf-8")
            sub = root / "sub"
            sub.mkdir()
            data = self._clean_metadata(ob_file="../escape.lean")
            meta = sub / "contracts.json"
            meta.write_text(json.dumps(data), encoding="utf-8")
            res = audit_spec.check_dropped_contracts(meta)
            self.assertFalse(res.passed)
            self.assertTrue(res.infrastructure_error)


class StrictJsonAndLockTypeConfusionTests(unittest.TestCase):
    """B1: overflowing floats, lone surrogates, and nested bool/int/float
    confusion in the baseline/mutant spec lock."""

    def test_overflowing_numbers_and_lone_surrogates_rejected(self) -> None:
        for bad in (
            '{"x": 1e400}',
            '{"x": -1e999}',
            '{"nested": [1, {"y": 1E309}]}',
            '{"x": "\\ud800"}',
            '{"\\udfff": 1}',
            '["ok", ["\\udc00"]]',
        ):
            with self.assertRaises(ValueError, msg=bad):
                audit_spec.loads_strict_json(bad)
        self.assertEqual(
            audit_spec.loads_strict_json('{"a": 1.5, "b": 1e10, "c": "\\u00e9"}'),
            {"a": 1.5, "b": 1e10, "c": "\u00e9"},
        )

    def test_strict_json_equal_is_type_exact_at_depth(self) -> None:
        eq = audit_spec.strict_json_equal
        self.assertTrue(eq({"a": [1, {"b": False}]}, {"a": [1, {"b": False}]}))
        self.assertFalse(eq(True, 1))
        self.assertFalse(eq(1, 1.0))
        self.assertFalse(eq({"a": {"b": True}}, {"a": {"b": 1}}))
        self.assertFalse(eq({"a": [0]}, {"a": [False]}))
        self.assertFalse(eq({"a": 1}, {"a": 1, "b": None}))

    def test_nested_bool_int_confusion_unlocks_spec(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            def write(sub: str, req: dict[str, Any]) -> Path:
                d = root / sub
                d.mkdir()
                (d / "Spec.lean").write_text("def specs := 1\n", encoding="utf-8")
                (d / "Proof.lean").write_text(
                    "theorem verify := ()\n", encoding="utf-8"
                )
                (d / "request.json").write_text(json.dumps(req), encoding="utf-8")
                return d / "request.json"

            base_req = _request()
            base_req["compilation"]["overflow_checks"] = False
            base_req["compilation"]["env"] = {"K": "V"}
            base_req["scope"]["deep"] = {"flag": True, "n": 1}
            base = write("base", base_req)
            self.assertTrue(
                audit_spec.verify_spec_lock(base, write("same", base_req))[0]
            )
            for i, mutate in enumerate(
                (
                    lambda r: r["compilation"].__setitem__("overflow_checks", 0),
                    lambda r: r["scope"]["deep"].__setitem__("flag", 1),
                    lambda r: r["scope"]["deep"].__setitem__("n", 1.0),
                    lambda r: r["scope"]["deep"].__setitem__("n", True),
                )
            ):
                req = json.loads(json.dumps(base_req))
                mutate(req)
                locked, msg = audit_spec.verify_spec_lock(
                    base, write(f"conf{i}", req)
                )
                self.assertFalse(locked, (i, msg))
                self.assertIn("mismatch", msg)


class DroppedContractsAdversarialTests(unittest.TestCase):
    """B1 adversarial `kani#5238` / `veil#226` bypasses that A0 accepted."""

    CLEAN_LEAN = DroppedContractsAuditTests.CLEAN_LEAN
    _clean_metadata = DroppedContractsAuditTests._clean_metadata
    _write_case = DroppedContractsAuditTests._write_case
    LOOP_INV = "def loop_inv_sum (i acc : Nat) : Prop :=\n  acc = i * 2"
    POST = (
        "def post_accum (args : List Value) (mem0 : Memory) (ret : Value) "
        "(mem1 : Memory) : Prop :=\n"
        "  mem1.callerLocals = mem0.callerLocals ∧ ret = args.headD ret"
    )
    CLAIM_BODY = (
        "  pre_nonneg args mem0 →\n"
        "    (∀ i acc, loop_inv_sum i acc) ∧\n"
        "    post_accum args mem0 ret mem1 ∧\n"
        "    frame_caller_locals args mem0 ret mem1"
    )

    def _check(
        self, lean: str, meta: dict[str, Any] | None = None
    ) -> audit_spec.DroppedContractsReport:
        with tempfile.TemporaryDirectory() as tmp:
            path = self._write_case(
                Path(tmp), meta or self._clean_metadata(), lean_text=lean
            )
            return audit_spec.check_dropped_contracts(path)

    def _assert_code(self, lean: str, code: str, label: str) -> None:
        res = self._check(lean)
        self.assertFalse(res.passed, label)
        self.assertFalse(res.infrastructure_error, (label, res.detail))
        self.assertTrue(
            any(f.code == code for f in res.findings), (label, res.findings)
        )

    def test_positive_controls_still_pass(self) -> None:
        variants = {
            "clean": self.CLEAN_LEAN,
            "subscript_names": self.CLEAN_LEAN.replace(
                self.POST,
                "def post_accum (args : List Value) (mem₀ : Memory) "
                "(ret : Value) (mem₁ : Memory) : Prop :=\n"
                "  mem₁.callerLocals = mem₀.callerLocals ∧ ret = args.headD ret",
            ),
            "theorem_typed_claim": self.CLEAN_LEAN.replace(
                "theorem item_claim (args : List Value) (mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n" + self.CLAIM_BODY,
                "theorem item_claim (args : List Value) (mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) :\n"
                + self.CLAIM_BODY
                + " := by\n  exact proof_term",
            ),
            "guillemet_quoted_def": self.CLEAN_LEAN.replace(
                "def loop_inv_sum ", "def «loop_inv_sum» "
            ),
        }
        for label, lean in variants.items():
            self.assertNotEqual(lean, self.CLEAN_LEAN if label != "clean" else "")
            res = self._check(lean)
            self.assertTrue(res.passed, (label, res.findings))

    def test_namespace_and_binder_shadowing_fail_closed(self) -> None:
        claim_hdr = (
            "theorem item_claim (args : List Value) (mem0 : Memory) "
            "(ret : Value) (mem1 : Memory) : Prop :=\n"
        )
        attacks = {
            # The real `loop_inv_sum` lives at the root (an exact match for
            # the symbol), while the claim inside `LoopAccum` resolves to a
            # shadowing `LoopAccum.loop_inv_sum := True`.
            "namespace": self.LOOP_INV
            + "\n"
            + self.CLEAN_LEAN.replace(
                self.LOOP_INV,
                "def loop_inv_sum (_i _acc : Nat) : Prop := True ∨ False",
            ),
            "forall_binder": self.CLEAN_LEAN.replace(
                claim_hdr + self.CLAIM_BODY,
                claim_hdr
                + "  ∀ (loop_inv_sum : Nat → Nat → Prop),\n"
                + self.CLAIM_BODY,
            ),
            "fun_binder": self.CLEAN_LEAN.replace(
                claim_hdr + self.CLAIM_BODY,
                claim_hdr
                + "  (fun loop_inv_sum : Nat → Nat → Prop =>\n"
                + self.CLAIM_BODY
                + ") (fun _ _ => True)",
            ),
            "let_binder": self.CLEAN_LEAN.replace(
                claim_hdr + self.CLAIM_BODY,
                claim_hdr
                + "  let loop_inv_sum : Nat → Nat → Prop := fun _ _ => True;\n"
                + self.CLAIM_BODY,
            ),
            "where_local": self.CLEAN_LEAN.replace(
                claim_hdr + self.CLAIM_BODY,
                claim_hdr
                + self.CLAIM_BODY
                + "\n  where loop_inv_sum (_ _ : Nat) : Prop := True",
            ),
            "match_arm": self.CLEAN_LEAN.replace(
                claim_hdr + self.CLAIM_BODY,
                claim_hdr
                + "  match (fun (_ _ : Nat) => True) with\n"
                + "  | loop_inv_sum =>\n"
                + self.CLAIM_BODY,
            ),
        }
        for label, lean in attacks.items():
            self.assertNotEqual(lean, self.CLEAN_LEAN, label)
            res = self._check(lean)
            self.assertFalse(res.passed, label)
            self.assertTrue(
                any(f.code == "shadowed_lean_decl" for f in res.findings),
                (label, res.findings),
            )

    def test_claim_statement_and_reachability_attacks_fail_closed(self) -> None:
        claim_hdr = (
            "theorem item_claim (args : List Value) (mem0 : Memory) "
            "(ret : Value) (mem1 : Memory) : Prop :=\n"
        )
        # Every clause is mentioned, but only as a premise of `→ True`.
        self._assert_code(
            self.CLEAN_LEAN.replace(
                claim_hdr + self.CLAIM_BODY,
                claim_hdr
                + "  (∀ i acc, loop_inv_sum i acc) → post_accum args mem0 ret "
                "mem1 →\n    frame_caller_locals args mem0 ret mem1 → "
                "pre_nonneg args mem0 → True",
            ),
            "kani5238_trivial_claim",
            "trivial claim",
        )
        # The loop invariant is mentioned only inside the PROOF of a theorem
        # whose statement drops it.
        self._assert_code(
            self.CLEAN_LEAN.replace(
                claim_hdr + self.CLAIM_BODY,
                "theorem item_claim (args : List Value) (mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) :\n"
                "    pre_nonneg args mem0 → post_accum args mem0 ret mem1 ∧\n"
                "      frame_caller_locals args mem0 ret mem1 := by\n"
                "  have _h := loop_inv_sum\n  exact proof_term",
            ),
            "kani5238_dead_clause",
            "proof-only reference",
        )
        # A trailing `example` must not be merged into the claim's text.
        self._assert_code(
            self.CLEAN_LEAN.replace(
                "    (∀ i acc, loop_inv_sum i acc) ∧\n", ""
            ).replace(
                "end LoopAccum", "example : loop_inv_sum 0 0 := rfl\nend LoopAccum"
            ),
            "kani5238_dead_clause",
            "example merge",
        )
        # A clause symbol that is never declared cannot be audited.
        self._assert_code(
            self.CLEAN_LEAN.replace(self.LOOP_INV + "\n", ""),
            "kani5238_unresolved_clause",
            "undeclared clause",
        )
        # Missing `claim_decl` would make every public helper a root.
        meta = self._clean_metadata()
        del meta["items"][0]["claim_decl"]
        res = self._check(self.CLEAN_LEAN, meta)
        self.assertFalse(res.passed)
        self.assertTrue(res.infrastructure_error, res.detail)
        self.assertIn("claim_decl is required", res.detail)

    def test_layout_and_metaprogramming_spoofs_fail_closed(self) -> None:
        self._assert_code(
            self.CLEAN_LEAN.replace(
                self.LOOP_INV,
                self.LOOP_INV
                + "\ndef helper : Nat := 0 namespace Sneaky "
                "def loop_inv_sum (_i _acc : Nat) : Prop := True",
            ).replace("end LoopAccum", "end Sneaky\nend LoopAccum"),
            "ambiguous_command_layout",
            "same-line namespace",
        )
        for label, extra in {
            "notation": 'local notation "loop_inv_sum" => fun (_ _ : Nat) => True',
            "macro": 'macro "loop_inv_sum" : term => `(fun (_ _ : Nat) => True)',
            "renaming": "open Triv renaming triv → loop_inv_sum",
            "export": "export Triv (loop_inv_sum)",
        }.items():
            self._assert_code(
                self.CLEAN_LEAN.replace(
                    self.LOOP_INV, self.LOOP_INV + "\n" + extra
                ),
                "forbidden_obligation_token",
                label,
            )

    def test_disguised_trivial_clause_bodies_fail_closed(self) -> None:
        weak = (
            "def loop_inv_sum (i acc : Nat) : Prop := Eq acc acc",
            "def loop_inv_sum (_i _acc : Nat) : Prop := (True : Prop)",
            "def loop_inv_sum (_i _acc : Nat) : Prop := True ↔ True",
            "def loop_inv_sum (i _acc : Nat) : Prop := (fun _ => True) i",
            "def loop_inv_sum (_i _acc : Nat) : Prop := id True",
            "def loop_inv_sum (i acc : Nat) : Prop := acc = i → acc = i",
            "def loop_inv_sum (i acc : Nat) : Prop := acc = i ∨ ¬ acc = i",
            "def loop_inv_sum (i acc : Nat) : Prop := acc = i ∨ acc ≠ i",
            "def loop_inv_sum (i acc : Nat) : Prop := ∃ k, k = acc + i",
            "def loop_inv_sum (i acc : Nat) : Prop := HEq acc acc",
            "def loop_inv_sum (i acc : Nat) : Prop := ¬¬True",
            "def loop_inv_sum (i acc : Nat) : Prop := False → acc = i",
            "def loop_inv_sum (i acc : Nat) : Prop := acc ≤ acc",
            "def loop_inv_sum (i acc : Nat) : Prop :=\n"
            "  if acc = i then True else True",
            "def loop_inv_sum (i acc : Nat) : Prop :=\n"
            "  match acc with\n  | 0 => True\n  | _ => True",
            "def loop_inv_sum : Nat → Nat → Prop\n  | _, _ => True",
            "theorem loop_inv_sum : True := by exact complicated_proof",
            "inductive loop_inv_sum : Nat → Nat → Prop\n"
            "  | intro {i acc : Nat} : loop_inv_sum i acc",
            "inductive loop_inv_sum (i acc : Nat) : Prop\n  | intro",
            "structure loop_inv_sum (i acc : Nat) : Prop",
        )
        for bad in weak:
            self._assert_code(
                self.CLEAN_LEAN.replace(self.LOOP_INV, bad),
                "kani5238_trivial_clause",
                bad,
            )
        # A genuinely index-constrained inductive invariant is not trivial.
        res = self._check(
            self.CLEAN_LEAN.replace(
                self.LOOP_INV,
                "inductive loop_inv_sum : Nat → Nat → Prop\n"
                "  | intro {i : Nat} : loop_inv_sum i (i * 2)",
            )
        )
        self.assertTrue(res.passed, res.findings)

    def test_veil226_positional_and_disguised_blindness_fail_closed(self) -> None:
        blind = (
            # Unicode-subscript parameter names were silently dropped.
            "def post_accum (args : List Value) (mem₀ : Memory) "
            "(ret : Value) (mem₁ : Memory) : Prop :=\n"
            "  ret = args.headD ret ∧ mem₀.callerLocals.length = 1",
            # The last *annotated* `Memory` is the pre-memory; the real
            # post-memory is the ignored lambda binder.
            "def post_accum (args : List Value) (mem0 : Memory) : "
            "Value → Memory → Prop :=\n"
            "  fun ret _ => ret = args.headD ret ∧ mem0.callerLocals.length = 1",
            # Point-free trailing post-memory.
            "def post_accum (args : List Value) (mem0 : Memory) : "
            "Value → Memory → Prop :=\n  fun ret => fun _ => ret = args.headD ret",
            "def post_accum (args : List Value) (mem0 : Memory) "
            "(ret : Value) (mem1 : Memory) : Prop :=\n"
            "  ret = args.headD ret ∧ (mem1 = mem0 ∨ mem1 ≠ mem0)",
            "def post_accum (args : List Value) (mem0 : Memory) "
            "(ret : Value) (mem1 : Memory) : Prop :=\n"
            "  ret = args.headD ret ∧ Eq mem1 mem1",
            "def post_accum (args : List Value) (mem0 : Memory) "
            "(ret : Value) (mem1 : Memory) : Prop :=\n"
            "  ret = args.headD ret ∧ HEq mem1 mem1",
            "def post_accum (args : List Value) (mem0 : Memory) "
            "(ret : Value) (mem1 : Memory) : Prop :=\n"
            "  ret = args.headD mem0.nextTag ∨ mem1 = mem1",
            # Mentioning an ambient-frame anchor under `∨` is not a frame.
            "def post_accum (args : List Value) (mem0 : Memory) "
            "(ret : Value) (_mem1 : Memory) : Prop :=\n"
            "  ret = args.headD ret ∨ AmbientFrameExactOn id "
            "(fun _ _ => True) (fun _ _ _ _ => True)",
        )
        for bad in blind:
            self._assert_code(
                self.CLEAN_LEAN.replace(self.POST, bad),
                "veil226_ambient_memory_ignored",
                bad,
            )


class DroppedContractsA1AdversarialTests(unittest.TestCase):
    """A1 adversarial `kani#5238` / `veil#226` bypasses that B1 accepted."""

    CLEAN_LEAN = DroppedContractsAuditTests.CLEAN_LEAN
    _clean_metadata = DroppedContractsAuditTests._clean_metadata
    _write_case = DroppedContractsAuditTests._write_case
    LOOP_INV = DroppedContractsAdversarialTests.LOOP_INV
    POST = DroppedContractsAdversarialTests.POST
    CLAIM_BODY = DroppedContractsAdversarialTests.CLAIM_BODY

    def _check(
        self, lean: str, meta: dict[str, Any] | None = None
    ) -> audit_spec.DroppedContractsReport:
        with tempfile.TemporaryDirectory() as tmp:
            path = self._write_case(
                Path(tmp), meta or self._clean_metadata(), lean_text=lean
            )
            return audit_spec.check_dropped_contracts(path)

    def _assert_code(
        self,
        lean: str,
        code: str,
        label: str,
        meta: dict[str, Any] | None = None,
    ) -> None:
        res = self._check(lean, meta)
        self.assertFalse(res.passed, label)
        self.assertFalse(res.infrastructure_error, (label, res.detail))
        self.assertTrue(
            any(f.code == code for f in res.findings), (label, res.findings)
        )

    def test_a1_veil226_structural_blindness_bypasses_fail_closed(self) -> None:
        attacks = {
            # Disjunctive bypass: left arm unconstrained on `mem1`.
            "disj": (
                "def post_accum (args : List Value) (mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  ret = args.headD ret ∨ mem1.callerLocals = mem0.callerLocals"
            ),
            # Premise-only use of `mem1` imposes zero constraint on `mem1`.
            "premise": (
                "def post_accum (args : List Value) (mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  ret = args.headD ret ∧ "
                "(mem1.callerLocals = [] → ret = args.headD ret)"
            ),
            # Local helper drops its `mem1` argument.
            "helper_drop": (
                "def ret_only (a : List Value) (r : Value) (_m : Memory) : Prop :=\n"
                "  r = a.headD r\n"
                "def post_accum (args : List Value) (_mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  ret_only args ret mem1"
            ),
            # Inner `∀ mem1` binder shadows outer `mem1`.
            "inner_shadow_forall": (
                "def post_accum (args : List Value) (mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  ret = args.headD ret ∧ "
                "(∀ mem1 : Memory, mem1.callerLocals = mem0.callerLocals → "
                "ret = args.headD ret)"
            ),
            # `let mem1 := emptyMemory` shadows outer `mem1`.
            "inner_shadow_let": (
                "def post_accum (args : List Value) (mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  let mem1 := emptyMemory;\n"
                "  mem1.callerLocals = mem0.callerLocals ∧ ret = args.headD ret"
            ),
            # 2-param post mentioning `callerLocals` on a constant memory.
            "two_param_mem_word": (
                "def post_accum (args : List Value) (ret : Value) : Prop :=\n"
                "  ret = args.headD ret ∧ emptyMemory.callerLocals = []"
            ),
            # `if` branch where one arm drops `mem1`.
            "if_one_arm": (
                "def post_accum (args : List Value) (mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  if args.isEmpty then ret = args.headD ret "
                "else mem1.callerLocals = mem0.callerLocals"
            ),
        }
        for label, bad_post in attacks.items():
            self._assert_code(
                self.CLEAN_LEAN.replace(self.POST, bad_post),
                "veil226_ambient_memory_ignored",
                label,
            )

        # Positive controls: real helper forwarding `mem1`, `let` alias of
        # `mem1`, and negated projection of `mem1` all pass.
        good_posts = {
            "helper_forwards_mem1": (
                "def real_helper (a : List Value) (m0 : Memory) "
                "(r : Value) (m1 : Memory) : Prop :=\n"
                "  m1.callerLocals = m0.callerLocals ∧ r = a.headD r\n"
                "def post_accum (args : List Value) (mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  real_helper args mem0 ret mem1"
            ),
            "let_alias_mem1": (
                "def post_accum (args : List Value) (mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  let locs := mem1.callerLocals;\n"
                "  locs = mem0.callerLocals ∧ ret = args.headD ret"
            ),
            "negated_mem1_projection": (
                "def post_accum (args : List Value) (_mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  mem1.callerLocals ≠ [] ∧ ret = args.headD ret"
            ),
        }
        for label, ok_post in good_posts.items():
            res = self._check(self.CLEAN_LEAN.replace(self.POST, ok_post))
            self.assertTrue(res.passed, (label, res.findings))

    def test_a1_veil226_negated_and_disjunctive_frame_anchor_rejected(
        self,
    ) -> None:
        meta = self._clean_metadata()
        for key in ("declared_clauses", "lowered_clauses"):
            meta["items"][0][key] = [
                c for c in meta["items"][0][key] if c["kind"] != "ambient_frame"
            ]
        base = self.CLEAN_LEAN.replace(
            "def frame_caller_locals (_args : List Value) (mem0 : Memory) "
            "(_ret : Value) (mem1 : Memory) : Prop :=\n"
            "  mem1.callerLocals = mem0.callerLocals\n\n",
            "",
        )
        bad_anchors = {
            "negated_anchor": (
                "    post_accum args mem0 ret mem1 ∧\n"
                "    ¬ AmbientFrameExactOn obs pre_nonneg post_accum"
            ),
            "implication_to_false": (
                "    post_accum args mem0 ret mem1 ∧\n"
                "    (AmbientFrameExactOn obs pre_nonneg post_accum → False)"
            ),
            "disjunctive_anchor": (
                "    (post_accum args mem0 ret mem1 ∨\n"
                "     AmbientFrameExactOn obs pre_nonneg post_accum) ∧\n"
                "    post_accum args mem0 ret mem1"
            ),
            "premise_anchor": (
                "    (AmbientFrameExactOn obs pre_nonneg post_accum →\n"
                "     post_accum args mem0 ret mem1)"
            ),
        }
        old_tail = (
            "    post_accum args mem0 ret mem1 ∧\n"
            "    frame_caller_locals args mem0 ret mem1"
        )
        for label, repl in bad_anchors.items():
            self._assert_code(
                base.replace(old_tail, repl),
                "veil226_missing_ambient_frame",
                label,
                meta=meta,
            )

        # Positive control: positively conjuncted frame anchor passes.
        ok_lean = base.replace(
            old_tail,
            "    post_accum args mem0 ret mem1 ∧\n"
            "    AmbientFrameNonVacuousExactOn obs pre_nonneg post_accum",
        )
        res = self._check(ok_lean, meta)
        self.assertTrue(res.passed, res.findings)

    def test_a1_kani5238_obligation_polarity_bypasses_fail_closed(self) -> None:
        claim_hdr = (
            "theorem item_claim (args : List Value) (mem0 : Memory) "
            "(ret : Value) (mem1 : Memory) : Prop :=\n"
        )
        attacks = {
            "loop_inv_as_premise": (
                claim_hdr
                + "  pre_nonneg args mem0 →\n"
                + "    (∀ i acc, loop_inv_sum i acc) →\n"
                + "      post_accum args mem0 ret mem1 ∧\n"
                + "      frame_caller_locals args mem0 ret mem1"
            ),
            "loop_inv_negated": (
                claim_hdr
                + "  pre_nonneg args mem0 →\n"
                + "    ¬ (∀ i acc, loop_inv_sum i acc) ∧\n"
                + "    post_accum args mem0 ret mem1 ∧\n"
                + "    frame_caller_locals args mem0 ret mem1"
            ),
            "loop_inv_in_one_disjunct": (
                claim_hdr
                + "  pre_nonneg args mem0 →\n"
                + "    (post_accum args mem0 ret mem1 ∨ loop_inv_sum 0 0) ∧\n"
                + "    post_accum args mem0 ret mem1 ∧\n"
                + "    frame_caller_locals args mem0 ret mem1"
            ),
            "helper_drops_loop_inv": (
                "def drop_inv (_inv rest : Prop) : Prop := rest\n\n"
                + claim_hdr
                + "  pre_nonneg args mem0 →\n"
                + "    drop_inv (∀ i acc, loop_inv_sum i acc) "
                + "(post_accum args mem0 ret mem1 ∧ "
                + "frame_caller_locals args mem0 ret mem1)"
            ),
        }
        for label, bad_claim in attacks.items():
            self._assert_code(
                self.CLEAN_LEAN.replace(claim_hdr + self.CLAIM_BODY, bad_claim),
                "kani5238_clause_not_asserted",
                label,
            )

    def test_a1_layout_abs_root_and_meta_guillemets_fail_closed(self) -> None:
        # `attribute [simp] ... lemma ...` on one line must not skip layout.
        self._assert_code(
            self.CLEAN_LEAN.replace(
                self.LOOP_INV,
                self.LOOP_INV
                + "\nattribute [simp] pre_nonneg "
                "lemma loop_inv_sum : True := trivial",
            ),
            "ambiguous_command_layout",
            "attribute_plus_lemma",
        )
        # `open ... in def ...` must not slip past declaration extraction.
        self._assert_code(
            self.CLEAN_LEAN.replace(
                self.LOOP_INV,
                "open Foo in def loop_inv_sum (_i _acc : Nat) : Prop := True",
            ),
            "ambiguous_command_layout",
            "open_in_def",
        )
        # Absolute `obligation_root` (even via a symlink parent) is rejected.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            real_sub = root / "real_dir"
            (real_sub / "obligations").mkdir(parents=True)
            (real_sub / "obligations/loop.lean").write_text(
                self.CLEAN_LEAN, encoding="utf-8"
            )
            sym_parent = root / "sym_parent"
            sym_parent.symlink_to(real_sub)
            meta = self._clean_metadata()
            meta["obligation_root"] = str(sym_parent)
            meta_path = root / "contracts.json"
            meta_path.write_text(json.dumps(meta), encoding="utf-8")
            res = audit_spec.check_dropped_contracts(meta_path)
            self.assertFalse(res.passed)
            self.assertTrue(res.infrastructure_error)
            self.assertTrue(
                any(f.code == "invalid_obligation_root" for f in res.findings),
                res.findings,
            )
        # Metadata `expr` and `postcondition_expr` normalize `«True»` and
        # reject forbidden tokens like `sorry`.
        meta_g = self._clean_metadata()
        meta_g["items"][0]["declared_clauses"][1]["expr"] = "fun _ _ => «True»"
        self._assert_code(
            self.CLEAN_LEAN,
            "kani5238_trivial_clause",
            "meta_expr_guillemet_true",
            meta=meta_g,
        )
        meta_p = self._clean_metadata()
        meta_p["items"][0]["postcondition_expr"] = "fun _ _ _ _ => «True»"
        self._assert_code(
            self.CLEAN_LEAN,
            "kani5238_trivial_clause",
            "meta_post_guillemet_true",
            meta=meta_p,
        )
        meta_sorry = self._clean_metadata()
        meta_sorry["items"][0]["lowered_clauses"][1]["expr"] = "fun _ _ => sorry"
        self._assert_code(
            self.CLEAN_LEAN,
            "malformed_clause_expr",
            "meta_expr_sorry",
            meta=meta_sorry,
        )


class JsonOutAndCliArgumentSafetyTests(unittest.TestCase):
    """B1: `--json-out` must never clobber inputs; numeric CLI flags and suite
    case keys are validated fail-closed."""

    def _dc_case(self, root: Path) -> tuple[Path, Path]:
        DroppedContractsAuditTests._write_case(
            DroppedContractsAuditTests(),
            root,
            DroppedContractsAuditTests._clean_metadata(
                DroppedContractsAuditTests()
            ),
        )
        return root / "contracts.json", root / "obligations/loop.lean"

    def test_json_out_refuses_to_clobber_inputs_and_non_reports(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            meta, ob = self._dc_case(root)
            meta_before = meta.read_bytes()
            ob_before = ob.read_bytes()
            for target in (meta, ob):
                rc = audit_spec.main(
                    [
                        "--check-dropped-contracts",
                        str(meta),
                        "--json-out",
                        str(target),
                    ]
                )
                self.assertEqual(rc, 2, target)
            self.assertEqual(meta.read_bytes(), meta_before)
            self.assertEqual(ob.read_bytes(), ob_before)

            # Symlinked output onto the metadata is rejected too.
            link = root / "report-link.json"
            link.symlink_to(meta)
            self.assertEqual(
                audit_spec.main(
                    ["--check-dropped-contracts", str(meta), "--json-out", str(link)]
                ),
                2,
            )
            self.assertEqual(meta.read_bytes(), meta_before)

            # Existing unrelated file is not replaced; a prior report is.
            other = root / "notes.txt"
            other.write_text("keep me\n", encoding="utf-8")
            self.assertEqual(
                audit_spec.main(
                    ["--check-dropped-contracts", str(meta), "--json-out", str(other)]
                ),
                2,
            )
            self.assertEqual(other.read_text(encoding="utf-8"), "keep me\n")
            report = root / "report.json"
            with mock.patch("sys.stdout"):
                for _ in range(2):
                    self.assertEqual(
                        audit_spec.main(
                            [
                                "--check-dropped-contracts",
                                str(meta),
                                "--json-out",
                                str(report),
                            ]
                        ),
                        0,
                    )
            self.assertTrue(
                audit_spec.load_strict_json_object(report, "report")["ok"]
            )

    def test_non_finite_timeout_memory_and_unknown_suite_keys_rejected(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            meta, _ = self._dc_case(root)
            for flag, val in (
                ("--timeout", "nan"),
                ("--timeout", "inf"),
                ("--timeout", "0"),
                ("--timeout", "-5"),
                ("--lean-memory-mb", "0"),
                ("--lean-memory-mb", "-1"),
            ):
                with mock.patch("sys.stderr"):
                    rc = audit_spec.main(
                        ["--check-dropped-contracts", str(meta), flag, val]
                    )
                self.assertEqual(rc, 2, (flag, val))
            for suite in (
                {"cases": [{"name": "c", "mutant_request": "m.json",
                            "pole_b": "p.lean", "expect_adequte": False}]},
                {"cases": [], "extra_root": 1},
            ):
                suite_file = root / "suite.json"
                suite_file.write_text(json.dumps(suite), encoding="utf-8")
                with mock.patch("sys.stderr"):
                    rc = audit_spec.main(
                        [
                            "--suite",
                            str(suite_file),
                            "--cli",
                            str(root / "cli"),
                            "--capture",
                            str(root / "capture"),
                            "--sysroot",
                            str(root),
                            "--lean",
                            str(root / "lean"),
                        ]
                    )
                self.assertEqual(rc, 2, suite)

    def test_a1_symlink_ancestors_duplicate_cases_and_spec_flags_rejected(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            meta, _ = self._dc_case(root)
            real_out = root / "real_out"
            (real_out / "sub").mkdir(parents=True)
            sym_parent = root / "sym_parent"
            sym_parent.symlink_to(real_out)
            # `--json-out` traversing a symlink ancestor fails with exit 2.
            with mock.patch("sys.stderr"):
                rc = audit_spec.main(
                    [
                        "--check-dropped-contracts",
                        str(meta),
                        "--json-out",
                        str(sym_parent / "sub/report.json"),
                    ]
                )
            self.assertEqual(rc, 2)
            self.assertFalse((real_out / "sub/report.json").exists())

            # `--spec-pre` malformed or without witness mode fails with exit 2.
            for extra in (
                ["--spec-pre", "NoAtSign"],
                ["--spec-pre", "Spec.pre@Spec"],
            ):
                with mock.patch("sys.stderr"):
                    rc = audit_spec.main(
                        ["--check-dropped-contracts", str(meta), *extra]
                    )
                self.assertEqual(rc, 2, extra)

            # Symlinked `--artifacts-dir`, duplicate suite case names, and bad
            # suite `schema_version` / `description` all fail with exit 2.
            base_args = [
                "--cli",
                str(root / "cli"),
                "--capture",
                str(root / "capture"),
                "--sysroot",
                str(root),
                "--lean",
                str(root / "lean"),
            ]
            suite_file = root / "suite.json"
            bad_suites = (
                {
                    "schema_version": 2,
                    "cases": [
                        {
                            "name": "c1",
                            "baseline_request": "b.json",
                            "mutant_request": "m.json",
                            "pole_b": "p.lean",
                            "nonvacuity": "n.lean",
                        }
                    ],
                },
                {
                    "schema_version": True,
                    "cases": [
                        {
                            "name": "c1",
                            "baseline_request": "b.json",
                            "mutant_request": "m.json",
                            "pole_b": "p.lean",
                            "nonvacuity": "n.lean",
                        }
                    ],
                },
                {
                    "description": 123,
                    "cases": [
                        {
                            "name": "c1",
                            "baseline_request": "b.json",
                            "mutant_request": "m.json",
                            "pole_b": "p.lean",
                            "nonvacuity": "n.lean",
                        }
                    ],
                },
                {
                    "cases": [
                        {
                            "name": "dup",
                            "baseline_request": "b.json",
                            "mutant_request": "m.json",
                            "pole_b": "p.lean",
                            "nonvacuity": "n.lean",
                        },
                        {
                            "name": "dup",
                            "baseline_request": "b.json",
                            "mutant_request": "m.json",
                            "pole_b": "p.lean",
                            "nonvacuity": "n.lean",
                        },
                    ]
                },
            )
            for suite in bad_suites:
                suite_file.write_text(json.dumps(suite), encoding="utf-8")
                with mock.patch("sys.stderr"):
                    rc = audit_spec.main(
                        ["--suite", str(suite_file), *base_args]
                    )
                self.assertEqual(rc, 2, suite)

            good_suite = {
                "schema_version": 1,
                "cases": [
                    {
                        "name": "c1",
                        "baseline_request": "b.json",
                        "mutant_request": "m.json",
                        "pole_b": "p.lean",
                        "nonvacuity": "n.lean",
                    }
                ],
            }
            suite_file.write_text(json.dumps(good_suite), encoding="utf-8")
            with mock.patch("sys.stderr"):
                rc = audit_spec.main(
                    [
                        "--suite",
                        str(suite_file),
                        "--artifacts-dir",
                        str(sym_parent / "arts"),
                        *base_args,
                    ]
                )
            self.assertEqual(rc, 2)

            # `--extra-lean-lib` shadowing a reserved namespace fails closed.
            bad_extra = root / "bad_extra"
            (bad_extra / "Anneal").mkdir(parents=True)
            with self.assertRaises(audit_spec.StageError):
                audit_spec._validate_extra_lean_lib_dir(bad_extra)


class DroppedContractsB2AdversarialTests(unittest.TestCase):
    """B2: pipeline operators, redundant parentheses, beta redexes, and
    trivially-true atoms that A1's structural analysis accepted."""

    CLEAN_LEAN = DroppedContractsAuditTests.CLEAN_LEAN
    _clean_metadata = DroppedContractsAuditTests._clean_metadata
    _write_case = DroppedContractsAuditTests._write_case
    _check = DroppedContractsAdversarialTests._check
    _assert_code = DroppedContractsAdversarialTests._assert_code
    POST_BODY = (
        "  mem1.callerLocals = mem0.callerLocals ∧ ret = args.headD ret"
    )
    INV_CONJ = "    (∀ i acc, loop_inv_sum i acc) ∧\n"

    def test_veil226_pipeline_and_paren_dropped_post_memory(self) -> None:
        for body in (
            "  ret = args.headD ret ∧ (mem1 |> fun _ => True)",
            "  ret = args.headD ret ∧ (mem1 |> ign)",
            "  ret = args.headD ret ∧ ((fun _ => True) <| mem1)",
            "  ret = args.headD ret ∧ ((fun _ => True)) mem1",
            "  ret = args.headD ret ∧ (ign) mem1",
            "  ret = args.headD ret ∧ (mem1 |> fun _ => True |> id)",
        ):
            lean = self.CLEAN_LEAN.replace(self.POST_BODY, body).replace(
                "def post_accum",
                "def ign (_m : Memory) : Prop := True\ndef post_accum",
            )
            self._assert_code(lean, "veil226_ambient_memory_ignored", body)

    def test_kani5238_invariant_only_inside_trivially_true_atoms(self) -> None:
        for conj in (
            "(fun _ => True) (∀ i acc, loop_inv_sum i acc)",
            "((fun _ => True)) (∀ i acc, loop_inv_sum i acc)",
            "((∀ i acc, loop_inv_sum i acc) |> fun _ => True)",
            "((∀ i acc, loop_inv_sum i acc) → True) = True",
            "HEq (loop_inv_sum 0 0) (loop_inv_sum 0 0)",
            "((∀ i acc, loop_inv_sum i acc) ↔ (∀ i acc, loop_inv_sum i acc))",
            "(loop_inv_sum 0 0 = loop_inv_sum 0 0)",
        ):
            lean = self.CLEAN_LEAN.replace(
                self.INV_CONJ, f"    {conj} ∧\n"
            )
            self.assertNotEqual(lean, self.CLEAN_LEAN)
            self._assert_code(lean, "kani5238_clause_not_asserted", conj)
        # Positive controls: genuine pipelines / `= True` still assert.
        for conj in (
            "((∀ i acc, loop_inv_sum i acc) = True)",
            "(id <| ∀ i acc, loop_inv_sum i acc)",
        ):
            lean = self.CLEAN_LEAN.replace(
                self.INV_CONJ, f"    {conj} ∧\n"
            )
            res = self._check(lean)
            self.assertTrue(res.passed, (conj, res.findings))

    def test_desugar_pipelines_associativity(self) -> None:
        d = audit_spec._desugar_pipelines
        self.assertEqual(d("a |> f |> g"), "g (f a)")
        self.assertEqual(d("f <| g <| x"), "f (g x)")
        self.assertEqual(d("f $ x"), "f x")
        self.assertEqual(d("x |>.foo 1"), "x.foo 1")
        self.assertEqual(d("fun x => a |> f"), "fun x => a |> f")
        self.assertEqual(d("a <|> b"), "a <|> b")

    def test_combined_positive_negative_requires_shared_spec_lock(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pos = root / "pos.lean"
            neg = root / "neg.lean"
            pos.write_text("prelude\n", encoding="utf-8")
            neg.write_text("prelude\n", encoding="utf-8")
            for extra in (
                [],
                ["--spec-pre", "P.pre@P"],
                ["--spec-post", "P.post@P"],
            ):
                with mock.patch("sys.stderr") as err:
                    rc = audit_spec.main(
                        [
                            "--positive-witness",
                            str(pos),
                            "--negative-refute",
                            str(neg),
                            *extra,
                        ]
                    )
                self.assertEqual(rc, 2, extra)
                written = "".join(
                    str(c.args[0]) for c in err.write.call_args_list if c.args
                )
                self.assertIn("--spec-pre and --spec-post", written)


class DroppedContractsB3StructuralFallbackTests(unittest.TestCase):
    """B3: A2's analyses fell back to "mentioned ⇒ asserted/constrained" for
    any unknown head. Unknown Init combinators (`@id Prop`, `cast`, `cond`,
    `Function.comp`, `PProd.fst`, `List.Forall`, `show … from`) can discard
    their arguments, so the fallbacks are now fail-closed: only relational
    atoms (var on exactly one side, outside literals/lambdas) and known
    Anneal/Trusted contract predicates count."""

    CLEAN_LEAN = DroppedContractsAuditTests.CLEAN_LEAN
    _clean_metadata = DroppedContractsAuditTests._clean_metadata
    _write_case = DroppedContractsAuditTests._write_case
    _check = DroppedContractsAdversarialTests._check
    _assert_code = DroppedContractsAdversarialTests._assert_code
    POST_BODY = DroppedContractsB2AdversarialTests.POST_BODY
    INV_CONJ = DroppedContractsB2AdversarialTests.INV_CONJ
    INV = "(∀ i acc, loop_inv_sum i acc)"

    def test_kani5238_unknown_head_atoms_do_not_assert(self) -> None:
        for conj in (
            f"@id Prop ({self.INV} → True)",
            f"cast rfl ({self.INV} → True)",
            f"cond true True {self.INV}",
            f"(Function.comp (fun _ => True) id) {self.INV}",
            f"List.Forall (fun _ => {self.INV} → True) [0]",
            f"(PProd.fst (⟨True, {self.INV}⟩ : PProd Prop Prop))",
        ):
            lean = self.CLEAN_LEAN.replace(self.INV_CONJ, f"    {conj} ∧\n")
            self.assertNotEqual(lean, self.CLEAN_LEAN)
            self._assert_code(lean, "kani5238_clause_not_asserted", conj)
        # Positive control: a known contract predicate wrapping the
        # invariant still asserts it.
        lean = self.CLEAN_LEAN.replace(
            self.INV_CONJ,
            f"    Trusted.VerificationResult.LoopInvariantHolds {self.INV} ∧\n",
        )
        res = self._check(lean)
        self.assertTrue(res.passed, res.findings)

    def test_veil226_unknown_heads_and_two_sided_relations_fail_closed(
        self,
    ) -> None:
        for body in (
            "  ret = args.headD ret ∧ @id Prop (mem1 = mem1 → True)",
            "  ret = args.headD ret ∧ cast rfl (mem1 = mem1)",
            "  ret = args.headD ret ∧ cond true True (mem1 = mem0)",
            "  ret = args.headD ret ∧ (Function.comp (fun _ => True) id) mem1",
            "  ret = args.headD ret ∧ [mem1].length = 1",
            "  ret = args.headD ret ∧ 0 + mem1.nextTag = mem1.nextTag",
            "  ret = args.headD ret ∧ List.Forall (fun _ => True) [mem1]",
            "  ret = args.headD ret ∧ "
            "(PProd.fst (⟨True, mem1 = mem0⟩ : PProd Prop Prop))",
            "  ret = args.headD ret ∧ decide (mem1 = mem1) = true",
            "  ret = args.headD ret ∧ "
            "(show Prop from mem1.callerLocals = mem1.callerLocals)",
        ):
            lean = self.CLEAN_LEAN.replace(self.POST_BODY, body)
            self.assertNotEqual(lean, self.CLEAN_LEAN)
            self._assert_code(lean, "veil226_ambient_memory_ignored", body)
        # Positive controls: one-sided relations and contract predicates.
        for body in (
            "  ret = args.headD ret ∧ mem1.nextTag ≤ mem0.nextTag + 1",
            "  ret = args.headD ret ∧ args.headD ret ∈ mem1.callerLocals.map id",
            "  ret = args.headD ret ∧ Trusted.MirSemantics.wellFormed mem1",
            "  ret = args.headD ret ∧ decide (mem1.nextTag = mem0.nextTag) = true",
        ):
            lean = self.CLEAN_LEAN.replace(self.POST_BODY, body)
            res = self._check(lean)
            self.assertTrue(res.passed, (body, res.findings))

    def test_relation_splitting_helpers(self) -> None:
        rel = audit_spec._split_top_level_relation
        self.assertEqual(rel("a.x = b.x"), ("a.x", "=", "b.x"))
        self.assertEqual(rel("f (a = b) ≤ c"), ("f (a = b)", "≤", "c"))
        self.assertIsNone(rel("f <| x"))
        self.assertIsNone(rel("fun x => x"))
        vis = audit_spec._var_visible
        self.assertTrue(vis("m", "m.callerLocals"))
        self.assertFalse(vis("m", "[m].length"))
        self.assertFalse(vis("m", "List.Forall (fun _ => m = m) xs"))
        self.assertFalse(vis("m", "(⟨m, 0⟩ : Prod Memory Nat).2"))


# ---------------------------------------------------------------------------
# Live real Lean v4.34.1 + real `bwrap` + `Anneal.Diag.ConcreteRefuteV2026`
# ---------------------------------------------------------------------------

_V2026_SHARED_PREAMBLE = """\
prelude
import Anneal.Diag.ConcreteRefuteV2026

open Trusted.Layout
open Trusted.MirAst
open Trusted.MirSemantics
open Anneal.Diag.ConcreteRefuteV2026

def u32Layout : TypeLayout :=
  { size := { bytes := 4 }
    align := { bytes := 4 }
    backendRepr := .scalar (.initialized (.int 32 false) ⟨0, 4294967295⟩)
    fields := .primitive
    variants := .single 0
    isUninhabited := false }

def tyU32 : Ty := { kind := .uint .u32, layoutIdx := 0 }

def mkDecl (ty : Ty) : LocalDecl :=
  { mutability := .mut, ty := ty, debugName := none }

def loc (n : Local) : Place := { local_ := n, projection := [] }
def u32Val (n : Nat) : Value := .scalar { bits := n, sizeBytes := 4 }
def u32ConstOp (n : Nat) : Operand :=
  .constant { ty := tyU32, val := .scalar (.int { bits := n, sizeBytes := 4 }) }

def mkBody (tag : Char) (stmt : StatementKind) : CapturedMir :=
  { defPath := String.ofList ['c', tag]
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [mkDecl tyU32, mkDecl tyU32]
    basicBlocks := [
      { statements := [{ kind := stmt, span := String.ofList ['s'] }]
        terminator := { kind := .return_, span := String.ofList ['s'] }
        isCleanup := false }
    ]
    fnAbi := {
      args := []
      ret := { layout := u32Layout, mode := .direct }
      conv := .rust
      canUnwind := true
    }
    layouts := { pointerBits := 64, isLittleEndian := true, entries := [u32Layout] }
    allocations := [] }

def addOneGood : CapturedMir :=
  mkBody 'g' (.assign (loc 0) (.binaryOp .add (.copy (loc 1)) (u32ConstOp 1)))

def addOneMutWrong : CapturedMir :=
  mkBody 'm' (.assign (loc 0) (.binaryOp .add (.copy (loc 1)) (u32ConstOp 2)))

def addOneMutUb : CapturedMir :=
  mkBody 'u' (.assign (loc 0) (.binaryOp .addUnchecked (.copy (loc 1)) (u32ConstOp 1)))

def addOnePre (args : List Value) (_mem : Memory) : Prop :=
  args = [u32Val 41]

def addOnePreOvf (args : List Value) (_mem : Memory) : Prop :=
  args = [u32Val 4294967295]

def addOnePost (_args : List Value) (mem0 : Memory) (ret : Value) (mem1 : Memory) : Prop :=
  mem1.callerLocals = mem0.callerLocals ∧ ret = u32Val 42

theorem u32Val_ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) :
    u32Val a ≠ u32Val b := by
  intro hEq
  injection hEq with hSc
  injection hSc with hBits _
  subst hBits
  have hRefl : Nat.beq a a = true := Nat.beq_refl a
  rw [h] at hRefl
  cases hRefl

def goodAdmit : ConcreteAdmitWitness addOneGood [] addOnePre addOnePost where
  fuel := 8
  args := [u32Val 41]
  mem₀ := initMemoryOfBody addOneGood
  retVal := u32Val 42
  mem₁ := initMemoryOfBody addOneGood
  trace := []
  h_wf := rfl
  h_callees_wf := rfl
  h_arity := rfl
  h_args_ty := ⟨⟨41, Nat.le_of_ble_eq_true rfl, rfl⟩, True.intro⟩
  h_root := ⟨rootEntryMemoryFor_initMemoryOfBody rfl True.intro, True.intro⟩
  h_pre := rfl
  h_exec := rfl
  h_post := ⟨rfl, rfl⟩
"""



def _compile_shared_spec_lib(
    stage_dir: Path,
    sandbox: Any,
    lean_bin: Path,
    lean_lib: Path,
    extra_src: str = "",
) -> Path:
    """Compile `_V2026_SHARED_PREAMBLE` (+ `extra_src`) as module `SharedSpec`
    into a fresh `--extra-lean-lib` directory and return it."""
    stage = audit_spec._LeanStage(
        sandbox=sandbox,
        lean_bin=lean_bin,
        stage_dir=stage_dir,
        lean_memory_mb=None,
        timeout=300.0,
        extra_ro_libs=(lean_lib,),
    )
    stage.lib_dir.mkdir(parents=True)
    src_dir = stage.stage_dir / "src"
    src_dir.mkdir()
    spec_file = src_dir / "SharedSpec.lean"
    spec_file.write_text(_V2026_SHARED_PREAMBLE + extra_src, encoding="utf-8")
    err = stage.compile(
        module="SharedSpec", src=spec_file, root=src_dir, overwrite=False
    )
    if err is not None:
        raise AssertionError(f"cannot compile SharedSpec: {err}")
    return stage.lib_dir


class LiveLeanAndBwrapIntegrationTests(unittest.TestCase):
    """Real Lean v4.34.1 + real `bwrap` + real `ConcreteRefuteV2026.olean`."""

    def test_real_lean_axiom_inspector_and_nonvacuity_claim(self) -> None:
        sandbox = _require_bwrap(self)
        lean_bin = _require_real_lean(self)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            stage = audit_spec._LeanStage(
                sandbox=sandbox,
                lean_bin=lean_bin,
                stage_dir=root / "stage",
                lean_memory_mb=2048,
                timeout=120.0,
            )
            stage.lib_dir.mkdir(parents=True)
            src = root / "src"
            src.mkdir()

            def write_and_compile(mod: str, text: str) -> None:
                f = src / (mod.replace(".", "/") + ".lean")
                f.parent.mkdir(parents=True, exist_ok=True)
                f.write_text(text, encoding="utf-8")
                err = stage.compile(module=mod, src=f, root=src, overwrite=True)
                self.assertIsNone(err, (mod, err))

            write_and_compile(
                "Expected",
                "module\nprelude\npublic import Init.Core\n"
                "public section\n"
                "@[expose] def Expected.claim : Prop := False\nend\n",
            )
            write_and_compile(
                "PoleBVerify",
                "module\nprelude\npublic import Expected\n"
                "public section\n"
                "theorem __auditSpecCheck : ¬ _root_.Expected.claim := id\nend\n",
            )
            axioms, err = audit_spec._run_axiom_inspector(
                stage=stage,
                module_name="PoleBVerify",
                decl="__auditSpecCheck",
                inspector_spec=("not_claim", "Expected.claim@Expected"),
            )
            self.assertEqual(err, "")
            self.assertEqual(axioms, ())

            bad_ax, bad_err = audit_spec._run_axiom_inspector(
                stage=stage,
                module_name="PoleBVerify",
                decl="__auditSpecCheck",
                inspector_spec=("not_claim", "Expected.claim@OtherMod"),
            )
            self.assertIsNone(bad_ax)
            self.assertIn("comes from module Expected", bad_err)

            write_and_compile(
                "SorryVerify",
                "module\nprelude\npublic import Init.Core\n"
                "public import Expected\npublic section\n"
                "set_option warn.sorry false in\n"
                "theorem __auditSpecCheck : ¬ _root_.Expected.claim :=\n"
                "  sorryAx (¬ _root_.Expected.claim) false\nend\n",
            )
            s_ax, s_err = audit_spec._run_axiom_inspector(
                stage=stage,
                module_name="SorryVerify",
                decl="__auditSpecCheck",
                inspector_spec=("not_claim", "Expected.claim@Expected"),
            )
            self.assertEqual(s_err, "")
            self.assertEqual(s_ax, ("sorryAx",))

            write_and_compile(
                "ForeignAxiomVerify",
                "module\nprelude\npublic import Init.Core\n"
                "public import Expected\npublic section\n"
                "axiom mySorry : ¬ _root_.Expected.claim\n"
                "theorem __auditSpecCheck : ¬ _root_.Expected.claim := mySorry\n"
                "end\n",
            )
            fa_ax, fa_err = audit_spec._run_axiom_inspector(
                stage=stage,
                module_name="ForeignAxiomVerify",
                decl="__auditSpecCheck",
                inspector_spec=("not_claim", "Expected.claim@Expected"),
            )
            self.assertIsNone(fa_ax)
            self.assertIn("non-foundation axiom", fa_err)

            write_and_compile(
                "TrueExpected",
                "module\nprelude\npublic import Init.Prelude\n"
                "public section\n"
                "@[expose] def TrueExpected.claim : Prop := True\nend\n",
            )
            write_and_compile(
                "GcdSpoofWitness",
                "module\nprelude\npublic import Init.Core\n"
                "public import TrueExpected\npublic section\n"
                "@[expose] def Nat.gcd (_ _ : Nat) : Nat := 0\n"
                "theorem gcd_two : Nat.gcd 2 2 = 2 := rfl\n"
                "theorem gcd_zero (x y : Nat) : Nat.gcd x y = 0 := rfl\n"
                "theorem __auditSpecCheck : ¬ _root_.TrueExpected.claim := by\n"
                "  intro _\n"
                "  have h : (2 : Nat) = 0 := "
                "Eq.trans (Eq.symm gcd_two) (gcd_zero 2 2)\n"
                "  cases h\nend\n",
            )
            gcd_ax, gcd_err = audit_spec._run_axiom_inspector(
                stage=stage,
                module_name="GcdSpoofWitness",
                decl="__auditSpecCheck",
                inspector_spec=("not_claim", "TrueExpected.claim@TrueExpected"),
            )
            self.assertIsNone(gcd_ax)
            self.assertIn("reserved kernel namespace", gcd_err)

    def test_live_positive_negative_ambient_and_combined_cli(self) -> None:
        sandbox = _require_bwrap(self)
        lean_bin = _require_real_lean(self)
        lean_lib = _require_prebuilt_lean_lib(self)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            # 1. Live positive witness (`ConcreteAdmitWitness` V2026_06_01).
            pos_file = root / "pos.lean"
            pos_file.write_text(
                _V2026_SHARED_PREAMBLE
                + "\ndef PositiveWitness.witness : "
                "ConcreteAdmitWitness addOneGood [] addOnePre addOnePost :=\n"
                "  goodAdmit\n",
                encoding="utf-8",
            )
            pos_res = audit_spec.audit_positive_witness(
                witness_path=pos_file,
                decl="PositiveWitness.witness",
                kind="admit",
                lean_lib=lean_lib,
                lean_bin=lean_bin,
                sandbox=sandbox,
                timeout=120.0,
            )
            self.assertTrue(pos_res.passed, pos_res.detail)
            self.assertTrue(pos_res.kernel_replayed)
            self.assertFalse(pos_res.infrastructure_error)
            self.assertEqual(pos_res.matched_kind, "admit")
            self.assertTrue(
                set(pos_res.axioms) <= {"propext"}, pos_res.axioms
            )

            # 2. Live negative refutation (`StronglyPostAdequate` and
            #    `ConcreteRefuteWitness` on mutated V2026_06_01 body).
            neg_file = root / "neg.lean"
            neg_file.write_text(
                _V2026_SHARED_PREAMBLE
                + """
def mutRefute :
    ConcreteRefuteWitness addOneMutWrong [] addOnePre addOnePost :=
  .execReturn 8 [u32Val 41] (initMemoryOfBody addOneGood)
    (u32Val 43) (initMemoryOfBody addOneGood) []
    rfl rfl rfl ⟨⟨41, Nat.le_of_ble_eq_true rfl, rfl⟩, True.intro⟩
    (rootEntryMemoryForProgram_nil
      (rootEntryMemoryFor_initMemoryOfBody (body := addOneMutWrong) rfl True.intro))
    rfl rfl
    (fun hPost => u32Val_ne_of_beq_false (a := 43) (b := 42) rfl hPost.2)

def dualBundle :
    DualPolarWitness addOneGood addOneMutWrong [] addOnePre addOnePost where
  admitWitness := goodAdmit
  refuteWitness := mutRefute

theorem NegativeRefute.refute : dualBundle.StronglyPostAdequate :=
  ⟨rfl, True.intro, True.intro⟩
""",
                encoding="utf-8",
            )
            neg_strong = audit_spec.audit_negative_refute(
                refute_path=neg_file,
                decl="NegativeRefute.refute",
                kind="dual_polar_strong",
                lean_lib=lean_lib,
                lean_bin=lean_bin,
                sandbox=sandbox,
                timeout=120.0,
            )
            self.assertTrue(neg_strong.passed, neg_strong.detail)
            self.assertTrue(neg_strong.kernel_replayed)
            self.assertEqual(neg_strong.matched_kind, "dual_polar_strong")
            self.assertTrue(
                set(neg_strong.axioms) <= {"propext"}, neg_strong.axioms
            )

            neg_refute = audit_spec.audit_negative_refute(
                refute_path=neg_file,
                decl="mutRefute",
                kind="refute",
                lean_lib=lean_lib,
                lean_bin=lean_bin,
                sandbox=sandbox,
                timeout=120.0,
            )
            self.assertTrue(neg_refute.passed, neg_refute.detail)
            self.assertTrue(neg_refute.kernel_replayed)
            self.assertEqual(neg_refute.matched_kind, "refute")
            self.assertTrue(
                set(neg_refute.axioms) <= {"propext"}, neg_refute.axioms
            )

            # 3. Live `veil#226` `AmbientFrameNonVacuousExactOn` witness.
            amb_file = root / "amb.lean"
            amb_file.write_text(
                _V2026_SHARED_PREAMBLE
                + """
def corruptMem : Memory :=
  { initMemoryOfBody addOneGood with callerLocals := [.init (u32Val 0)] }

theorem NegativeRefute.ambientExact :
    AmbientFrameNonVacuousExactOn (fun m : Memory => m.callerLocals)
      addOnePre addOnePost := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ m0 _ m1 m1' _ h1 h2
    exact h2.1.trans h1.1.symm
  · refine ⟨[u32Val 41], initMemoryOfBody addOneGood, u32Val 42,
      initMemoryOfBody addOneGood, corruptMem, rfl, ⟨rfl, rfl⟩, ?_⟩
    intro hEq
    cases hEq
  · refine ⟨[u32Val 41], initMemoryOfBody addOneGood,
      initMemoryOfBody addOneGood, u32Val 42, u32Val 43, rfl, ⟨rfl, rfl⟩, ?_⟩
    intro hPost
    exact u32Val_ne_of_beq_false (a := 43) (b := 42) rfl hPost.2
""",
                encoding="utf-8",
            )
            amb_res = audit_spec.audit_negative_refute(
                refute_path=amb_file,
                decl="NegativeRefute.ambientExact",
                kind="ambient_frame",
                lean_lib=lean_lib,
                lean_bin=lean_bin,
                sandbox=sandbox,
                timeout=120.0,
            )
            self.assertTrue(amb_res.passed, amb_res.detail)
            self.assertTrue(amb_res.kernel_replayed)
            self.assertEqual(amb_res.matched_kind, "ambient_frame")
            self.assertTrue(
                set(amb_res.axioms) <= {"propext"}, amb_res.axioms
            )

            # 4. Live combined `python3 -I ci/audit_spec.py` CLI run.
            ob_path = root / "obligations/add_one.lean"
            ob_path.parent.mkdir(parents=True)
            ob_path.write_text(
                DroppedContractsAuditTests.CLEAN_LEAN, encoding="utf-8"
            )
            meta_path = root / "contracts.json"
            clauses = [
                {"id": "pre_nonneg", "kind": "precondition"},
                {"id": "loop_inv_sum", "kind": "loop_invariant"},
                {"id": "post_accum", "kind": "postcondition"},
                {"id": "frame_caller_locals", "kind": "ambient_frame"},
            ]
            meta_path.write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "items": [
                            {
                                "item": "crate::add_one",
                                "obligation_file": "obligations/add_one.lean",
                                "claim_decl": "LoopAccum.item_claim",
                                "is_stateful": True,
                                "declared_clauses": clauses,
                                "lowered_clauses": clauses,
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            # Both polarities must be locked to ONE shared contract: compile
            # the `addOne*` spec once into an `--extra-lean-lib` and have both
            # witnesses import it.
            spec_lib = _compile_shared_spec_lib(
                root / "spec_stage", sandbox, lean_bin, lean_lib
            )
            pos_shared = root / "pos_shared.lean"
            pos_shared.write_text(
                "prelude\nimport Anneal.Diag.ConcreteRefuteV2026\n"
                "import SharedSpec\nopen Anneal.Diag.ConcreteRefuteV2026\n"
                "def PositiveWitness.witness : "
                "ConcreteAdmitWitness addOneGood [] addOnePre addOnePost :=\n"
                "  goodAdmit\n",
                encoding="utf-8",
            )
            neg_shared = root / "neg_shared.lean"
            neg_shared.write_text(
                "prelude\nimport Anneal.Diag.ConcreteRefuteV2026\n"
                "import SharedSpec\n"
                "open Trusted.MirSemantics\nopen Anneal.Diag.ConcreteRefuteV2026\n"
                + "def mutRefute :"
                + neg_file.read_text(encoding="utf-8").split(
                    "def mutRefute :", 1
                )[1],
                encoding="utf-8",
            )
            json_out = root / "combined-report.json"
            base_cmd = [
                sys.executable,
                "-I",
                str(_CI_DIR / "audit_spec.py"),
                "--positive-witness",
                str(pos_shared),
                "--positive-decl",
                "PositiveWitness.witness",
                "--negative-refute",
                str(neg_shared),
                "--negative-decl",
                "NegativeRefute.refute",
                "--check-dropped-contracts",
                str(meta_path),
                "--lean",
                str(lean_bin),
                "--lean-lib",
                str(lean_lib),
                "--extra-lean-lib",
                str(spec_lib),
                "--allow-import",
                "SharedSpec",
                "--json",
            ]
            # Unbound combined run (no shared `--spec-pre/--spec-post`) is
            # refused: its two legs could witness two different contracts.
            proc_unbound = subprocess.run(
                [*base_cmd, "--json-out", str(json_out)],
                capture_output=True,
                text=True,
                timeout=240,
                check=False,
            )
            self.assertEqual(proc_unbound.returncode, 2, proc_unbound.stdout)
            self.assertIn("--spec-pre", proc_unbound.stderr)
            self.assertFalse(json_out.exists())
            proc = subprocess.run(
                [
                    *base_cmd,
                    "--spec-pre",
                    "addOnePre@SharedSpec",
                    "--spec-post",
                    "addOnePost@SharedSpec",
                    "--spec-body",
                    "addOneGood@SharedSpec",
                    "--json-out",
                    str(json_out),
                ],
                capture_output=True,
                text=True,
                timeout=240,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            report = audit_spec.loads_strict_json(proc.stdout)
            self.assertTrue(report["ok"])
            self.assertEqual(report["classification"], "adequate")
            self.assertTrue(report["kernel_replayed"])
            self.assertTrue(set(report["axioms"]) <= {"propext"})
            self.assertEqual(
                set(report["gates"]),
                {"positive_witness", "negative_refute", "dropped_contracts"},
            )
            self.assertEqual(
                audit_spec.load_strict_json_object(json_out, "report"), report
            )

    def test_live_adversarial_vacuity_and_forge_attacks(self) -> None:
        sandbox = _require_bwrap(self)
        lean_bin = _require_real_lean(self)
        lean_lib = _require_prebuilt_lean_lib(self)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            # Attack 1: Unsatisfiable `False` precondition -> `pre_vacuous`.
            unsat_pos = root / "unsat_pos.lean"
            unsat_pos.write_text(
                "prelude\nimport Anneal.Diag.ConcreteRefuteV2026\n"
                "open Anneal.Diag.ConcreteRefuteV2026\n"
                "theorem PositiveWitness.witness : "
                "PreInhabited (fun _ => False) := ⟨[], True.intro⟩\n",
                encoding="utf-8",
            )
            proc_unsat = subprocess.run(
                [
                    sys.executable,
                    "-I",
                    str(_CI_DIR / "audit_spec.py"),
                    "--positive-witness",
                    str(unsat_pos),
                    "--lean",
                    str(lean_bin),
                    "--lean-lib",
                    str(lean_lib),
                    "--json",
                ],
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
            self.assertEqual(proc_unsat.returncode, 1, proc_unsat.stdout)
            r_unsat = audit_spec.loads_strict_json(proc_unsat.stdout)
            self.assertFalse(r_unsat["ok"])
            self.assertEqual(r_unsat["classification"], "pre_vacuous")
            self.assertFalse(
                r_unsat["gates"]["positive_witness"]["infrastructure_error"]
            )

            # Attack 2: Tautological `True` postcondition fails
            # `StronglyPostAdequate` -> `vacuous_spec_false_kill`, exit 1.
            taut_neg = root / "taut_neg.lean"
            taut_neg.write_text(
                _V2026_SHARED_PREAMBLE
                + """
def truePost (_ : List Value) (_ : Memory) (_ : Value) (_ : Memory) : Prop := True
def admitTrue : ConcreteAdmitWitness addOneGood [] addOnePre truePost :=
  goodAdmit.weakenPost (fun _ _ _ _ _ _ => True.intro)
def ubTrue : ConcreteRefuteWitness addOneMutUb [] addOnePreOvf truePost :=
  .execFault 8 [u32Val 4294967295] (initMemoryOfBody addOneMutUb) .ub []
    rfl rfl rfl ⟨⟨4294967295, Nat.le_of_ble_eq_true rfl, rfl⟩, True.intro⟩
    (rootEntryMemoryForProgram_nil
      (rootEntryMemoryFor_initMemoryOfBody (body := addOneMutUb) rfl True.intro))
    rfl rfl
def weakDual : DualPolarWitness addOneGood addOneMutUb [] addOnePre truePost where
  admitWitness := admitTrue
  refuteWitness :=
    .execReturn 8 [u32Val 41] (initMemoryOfBody addOneGood)
      (u32Val 43) (initMemoryOfBody addOneGood) []
      rfl rfl rfl ⟨⟨41, Nat.le_of_ble_eq_true rfl, rfl⟩, True.intro⟩
      (rootEntryMemoryForProgram_nil
        (rootEntryMemoryFor_initMemoryOfBody (body := addOneMutUb) rfl True.intro))
      rfl rfl (fun _ => True.intro)
theorem NegativeRefute.refute : weakDual.StronglyPostAdequate :=
  ⟨rfl, True.intro, True.intro⟩
""",
                encoding="utf-8",
            )
            proc_taut = subprocess.run(
                [
                    sys.executable,
                    "-I",
                    str(_CI_DIR / "audit_spec.py"),
                    "--negative-refute",
                    str(taut_neg),
                    "--lean",
                    str(lean_bin),
                    "--lean-lib",
                    str(lean_lib),
                    "--json",
                ],
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
            self.assertEqual(proc_taut.returncode, 1, proc_taut.stdout)
            r_taut = audit_spec.loads_strict_json(proc_taut.stdout)
            self.assertFalse(r_taut["ok"])
            self.assertEqual(r_taut["classification"], "vacuous_spec_false_kill")
            self.assertFalse(
                r_taut["gates"]["negative_refute"]["infrastructure_error"]
            )

            # Attack 3: Vacuous `True` postcondition masquerading as
            # `ConcreteRefuteWitness.execFault` -> `vacuous_spec_false_kill`.
            taut_fault = root / "taut_fault.lean"
            taut_fault.write_text(
                _V2026_SHARED_PREAMBLE
                + """
def truePost (_ : List Value) (_ : Memory) (_ : Value) (_ : Memory) : Prop := True
def NegativeRefute.refute :
    ConcreteRefuteWitness addOneMutUb [] addOnePreOvf truePost :=
  .execFault 8 [u32Val 4294967295] (initMemoryOfBody addOneMutUb) .ub []
    rfl rfl rfl ⟨⟨4294967295, Nat.le_of_ble_eq_true rfl, rfl⟩, True.intro⟩
    (rootEntryMemoryForProgram_nil
      (rootEntryMemoryFor_initMemoryOfBody (body := addOneMutUb) rfl True.intro))
    rfl rfl
""",
                encoding="utf-8",
            )
            res_tf = audit_spec.audit_negative_refute(
                refute_path=taut_fault,
                decl="NegativeRefute.refute",
                kind="refute",
                lean_lib=lean_lib,
                lean_bin=lean_bin,
                sandbox=sandbox,
                timeout=120.0,
            )
            self.assertFalse(res_tf.passed)
            self.assertFalse(res_tf.infrastructure_error, res_tf.detail)
            self.assertIn("vacuous", res_tf.detail.lower())

            # Attack 4: Bare `DualPolarWitness` without `StronglyPostAdequate`
            # and unbacked `ConcreteRefuteWitness.ambientFrame` rejected.
            bare_dual = root / "bare_dual.lean"
            bare_dual.write_text(
                _V2026_SHARED_PREAMBLE
                + """
def ambOnly : AmbientFrameRefuteWitness addOnePre addOnePost where
  args := [u32Val 41]
  mem₀ := initMemoryOfBody addOneGood
  retVal := u32Val 42
  mem₁ := initMemoryOfBody addOneGood
  mem₁' := { initMemoryOfBody addOneGood with callerLocals := [.init (u32Val 0)] }
  h_root := (rootEntryMemoryFor_initMemoryOfBody (body := addOneGood) rfl True.intro).1
  h_pre := rfl
  h_ok := ⟨rfl, rfl⟩
  h_mem_ne := fun h => by
    have hC := congrArg (fun m : Memory => m.callerLocals) h
    cases hC
  h_bad := fun hP => by cases hP.1

def NegativeRefute.unbacked :
    ConcreteRefuteWitness addOneGood [] addOnePre addOnePost :=
  .ambientFrame ambOnly

def NegativeRefute.bareDual :
    DualPolarWitness addOneGood addOneGood [] addOnePre addOnePost where
  admitWitness := goodAdmit
  refuteWitness := NegativeRefute.unbacked
""",
                encoding="utf-8",
            )
            res_unbacked = audit_spec.audit_negative_refute(
                refute_path=bare_dual,
                decl="NegativeRefute.unbacked",
                kind="refute",
                lean_lib=lean_lib,
                lean_bin=lean_bin,
                sandbox=sandbox,
                timeout=120.0,
            )
            self.assertFalse(res_unbacked.passed)
            self.assertFalse(res_unbacked.infrastructure_error, res_unbacked.detail)

            res_bare = audit_spec.audit_negative_refute(
                refute_path=bare_dual,
                decl="NegativeRefute.bareDual",
                kind="auto",
                lean_lib=lean_lib,
                lean_bin=lean_bin,
                sandbox=sandbox,
                timeout=120.0,
            )
            self.assertFalse(res_bare.passed)
            self.assertTrue(res_bare.infrastructure_error)
            self.assertIn("StronglyPostAdequate", res_bare.detail)

            # Attack 5: Forged `sorry`, `axiom`, `native_decide`, `import Lean`,
            # `set_option debug.skipKernelTC true`, and universe-polymorphic
            # witness all fail with `infrastructure_error=True`.
            forges = {
                "sorry": (
                    "prelude\nimport Anneal.Diag.ConcreteRefuteV2026\n"
                    "open Anneal.Diag.ConcreteRefuteV2026\n"
                    "theorem PositiveWitness.witness : "
                    "PreInhabited (fun _ => False) := sorry\n"
                ),
                "axiom": (
                    "prelude\nimport Anneal.Diag.ConcreteRefuteV2026\n"
                    "open Anneal.Diag.ConcreteRefuteV2026\n"
                    "axiom cheat : PreInhabited (fun _ => False)\n"
                    "theorem PositiveWitness.witness : "
                    "PreInhabited (fun _ => False) := cheat\n"
                ),
                "native_decide": (
                    "prelude\nimport Anneal.Diag.ConcreteRefuteV2026\n"
                    "open Anneal.Diag.ConcreteRefuteV2026\n"
                    "theorem PositiveWitness.witness : "
                    "PreInhabited (fun _ => True) := by native_decide\n"
                ),
                "import_lean": (
                    "prelude\nimport Lean\n"
                    "import Anneal.Diag.ConcreteRefuteV2026\n"
                    "open Anneal.Diag.ConcreteRefuteV2026\n"
                    "theorem PositiveWitness.witness : "
                    "PreInhabited (fun _ => True) := ⟨[], True.intro⟩\n"
                ),
                "skip_kernel": (
                    "prelude\nimport Anneal.Diag.ConcreteRefuteV2026\n"
                    "open Anneal.Diag.ConcreteRefuteV2026\n"
                    "set_option debug.skipKernelTC true\n"
                    "theorem PositiveWitness.witness : "
                    "PreInhabited (fun _ => False) := ⟨[], True.intro⟩\n"
                ),
                "poly": (
                    "prelude\nimport Anneal.Diag.ConcreteRefuteV2026\n"
                    "open Anneal.Diag.ConcreteRefuteV2026\n"
                    "theorem PositiveWitness.witness.{u} : "
                    "PreInhabited (fun _ => Nonempty PUnit.{u}) := "
                    "⟨[], ⟨PUnit.unit⟩⟩\n"
                ),
            }
            for tag, body in forges.items():
                f = root / f"forge_{tag}.lean"
                f.write_text(body, encoding="utf-8")
                res = audit_spec.audit_positive_witness(
                    witness_path=f,
                    decl="PositiveWitness.witness",
                    kind="auto",
                    lean_lib=lean_lib,
                    lean_bin=lean_bin,
                    sandbox=sandbox,
                    timeout=120.0,
                )
                self.assertFalse(res.passed, tag)
                self.assertTrue(res.infrastructure_error, (tag, res.detail))

            # Attack 6: Direct inspector check catches direct `import Lean`
            # even if `lint_user_module` were bypassed.
            stage = audit_spec._LeanStage(
                sandbox=sandbox,
                lean_bin=lean_bin,
                stage_dir=root / "bypass_stage",
                lean_memory_mb=None,
                timeout=120.0,
                extra_ro_libs=(lean_lib,),
            )
            stage.lib_dir.mkdir(parents=True)
            bsrc = stage.stage_dir / "src"
            bsrc.mkdir()
            sneaky = bsrc / "SneakyImportLean.lean"
            sneaky.write_text(
                "import Lean\nimport Anneal.Diag.ConcreteRefuteV2026\n"
                "open Anneal.Diag.ConcreteRefuteV2026\n"
                "theorem w : PreInhabited (fun _ => True) := ⟨[], True.intro⟩\n",
                encoding="utf-8",
            )
            c_err = stage.compile(
                module="SneakyImportLean",
                src=sneaky,
                root=bsrc,
                overwrite=False,
            )
            self.assertIsNone(c_err)
            parsed, insp_err, is_sem = audit_spec._run_witness_inspector(
                stage=stage,
                module_name="SneakyImportLean",
                decl="w",
                inspector_spec=("positive_witness", "auto"),
                user_module="SneakyImportLean",
                allow_transitive_lean=True,
            )
            self.assertIsNone(parsed)
            self.assertFalse(is_sem)
            self.assertIn("directly imports disallowed Lean", insp_err)


class LiveDisguisedVacuousPostTests(unittest.TestCase):
    """B1: live real Lean + `bwrap` inspector rejects disguised trivially-True
    `ConcreteRefuteWitness` postconditions that A0's detector accepted."""

    POSTS = {
        "not_not_true": "fun _ _ _ _ => ¬¬True",
        "iff_true": "fun _ _ _ _ => True ↔ True",
        "heq_refl": "fun _ _ _ m => HEq m m",
        "beta_redex": "fun _ _ _ _ => (fun (_ : Nat) => True) 0",
        "exists_eq": "fun _ _ _ _ => ∃ x : Nat, x = 0",
        "excluded_middle": "fun _ _ r _ => r = r ∨ ¬ r = r",
        "let_alias": "fun _ _ _ _ => let t := True; t",
        "self_implication": "fun _ _ r _ => r = u32Val 0 → r = u32Val 0",
    }

    def test_live_disguised_true_posts_rejected_semantically(self) -> None:
        sandbox = _require_bwrap(self)
        lean_bin = _require_real_lean(self)
        lean_lib = _require_prebuilt_lean_lib(self)
        src = _V2026_SHARED_PREAMBLE
        for tag, post in self.POSTS.items():
            src += f"""
def post_{tag} : List Value → Memory → Value → Memory → Prop := {post}
def NegativeRefute.r_{tag} :
    ConcreteRefuteWitness addOneMutUb [] addOnePreOvf post_{tag} :=
  .execFault 8 [u32Val 4294967295] (initMemoryOfBody addOneMutUb) .ub []
    rfl rfl rfl ⟨⟨4294967295, Nat.le_of_ble_eq_true rfl, rfl⟩, True.intro⟩
    (rootEntryMemoryForProgram_nil
      (rootEntryMemoryFor_initMemoryOfBody (body := addOneMutUb) rfl True.intro))
    rfl rfl
"""
        with tempfile.TemporaryDirectory() as tmp:
            f = Path(tmp) / "disguised.lean"
            f.write_text(src, encoding="utf-8")
            for tag in self.POSTS:
                res = audit_spec.audit_negative_refute(
                    refute_path=f,
                    decl=f"NegativeRefute.r_{tag}",
                    kind="refute",
                    lean_lib=lean_lib,
                    lean_bin=lean_bin,
                    sandbox=sandbox,
                    timeout=300.0,
                )
                self.assertFalse(res.passed, tag)
                self.assertFalse(res.infrastructure_error, (tag, res.detail))
                self.assertIn("trivially-True", res.detail, tag)


class LiveA1KernelReductionAndSpecBindingTests(unittest.TestCase):
    """A1: live real Lean + `bwrap` tests for kernel-reduction vacuity checks,
    output-blindness detection, and `--spec-pre`/`--spec-post`/`--spec-body`
    origin binding across dual-polar witnesses."""

    A1_BYPASS_POSTS = {
        "match_bool_true": (
            "fun _ _ _ m => match m.callees.isEmpty with "
            "| true => True | false => True",
            "trivially-True",
        ),
        "func_const_true": (
            "fun _ _ _ m => Function.const Memory True m",
            "trivially-True",
        ),
        "false_conj_imp": (
            "fun _ _ r _ => (False ∧ r = u32Val 0) → r = u32Val 1",
            "trivially-True",
        ),
        "ne_self_imp": (
            "fun _ _ r _ => r ≠ r → r = u32Val 1",
            "trivially-True",
        ),
        "nat_le_refl": (
            "fun _ _ _ _ => (0 : Nat) ≤ 0",
            "trivially-True",
        ),
        "nat_arith_rfl": (
            "fun _ _ _ _ => (1 + 1 : Nat) = 2",
            "trivially-True",
        ),
        "proj_true": (
            "fun _ _ _ _ => (Prod.mk True False).1",
            "trivially-True",
        ),
        "unsat_false": (
            "fun _ _ _ _ => False",
            "trivially-False",
        ),
        "unsat_zero_eq_one": (
            "fun _ _ _ _ => (0 : Nat) = 1",
            "trivially-False",
        ),
        "output_blind": (
            "fun a _ _ _ => a = [u32Val 4294967295]",
            "output-blind",
        ),
        "output_blind_disj": (
            "fun a _ r _ => a = [u32Val 4294967295] ∨ r = u32Val 42",
            "output-blind",
        ),
        "output_blind_refl_conj": (
            "fun a _ r _ => a = [u32Val 4294967295] ∧ r = r",
            "output-blind",
        ),
    }

    A1_VALID_POSTS = {
        "valid_ne_ret": "fun _ _ r _ => r ≠ u32Val 0",
        "valid_match_ret": (
            "fun _ _ r _ => match r with "
            "| .scalar s => s.bits = 42 | _ => False"
        ),
    }

    def test_live_a1_kernel_reduction_and_output_blind_posts(self) -> None:
        sandbox = _require_bwrap(self)
        lean_bin = _require_real_lean(self)
        lean_lib = _require_prebuilt_lean_lib(self)
        src = _V2026_SHARED_PREAMBLE
        all_posts: dict[str, str] = {
            **{k: v[0] for k, v in self.A1_BYPASS_POSTS.items()},
            **self.A1_VALID_POSTS,
        }
        for tag, post in all_posts.items():
            src += f"""
def post_{tag} : List Value → Memory → Value → Memory → Prop := {post}
def NegativeRefute.r_{tag} :
    ConcreteRefuteWitness addOneMutUb [] addOnePreOvf post_{tag} :=
  .execFault 8 [u32Val 4294967295] (initMemoryOfBody addOneMutUb) .ub []
    rfl rfl rfl ⟨⟨4294967295, Nat.le_of_ble_eq_true rfl, rfl⟩, True.intro⟩
    (rootEntryMemoryForProgram_nil
      (rootEntryMemoryFor_initMemoryOfBody (body := addOneMutUb) rfl True.intro))
    rfl rfl
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # Compile once into a real `bwrap` stage and inspect every case.
            stage = audit_spec._LeanStage(
                sandbox=sandbox,
                lean_bin=lean_bin,
                stage_dir=root / "stage",
                lean_memory_mb=None,
                timeout=300.0,
                extra_ro_libs=(lean_lib,),
            )
            stage.lib_dir.mkdir(parents=True)
            src_dir = stage.stage_dir / "src"
            src_dir.mkdir()
            neg_src = src_dir / "NegativeRefute.lean"
            neg_src.write_text(src, encoding="utf-8")
            self.assertIsNone(
                audit_spec.lint_user_module(src, frozenset()),
                "test witness module must pass lint",
            )
            c_err, _ = stage.compile_classified(
                module="NegativeRefute",
                src=neg_src,
                root=src_dir,
                overwrite=False,
            )
            self.assertIsNone(c_err, c_err)

            for tag, (_, want_sub) in self.A1_BYPASS_POSTS.items():
                parsed, err, is_sem = audit_spec._run_witness_inspector(
                    stage=stage,
                    module_name="NegativeRefute",
                    decl=f"NegativeRefute.r_{tag}",
                    inspector_spec=("negative_refute", "refute"),
                    user_module="NegativeRefute",
                    allow_transitive_lean=True,
                )
                self.assertIsNone(parsed, tag)
                self.assertTrue(is_sem, (tag, err))
                self.assertIn(want_sub, err, tag)

            for tag in self.A1_VALID_POSTS:
                parsed, err, is_sem = audit_spec._run_witness_inspector(
                    stage=stage,
                    module_name="NegativeRefute",
                    decl=f"NegativeRefute.r_{tag}",
                    inspector_spec=("negative_refute", "refute"),
                    user_module="NegativeRefute",
                    allow_transitive_lean=True,
                )
                self.assertIsNotNone(parsed, (tag, err))
                self.assertFalse(is_sem, tag)

            # End-to-end `audit_negative_refute` on one representative of each
            # category plus a valid control.
            for tag, want_sub in (
                ("nat_arith_rfl", "trivially-True"),
                ("unsat_false", "trivially-False"),
                ("output_blind", "output-blind"),
            ):
                res = audit_spec.audit_negative_refute(
                    refute_path=neg_src,
                    decl=f"NegativeRefute.r_{tag}",
                    kind="refute",
                    lean_lib=lean_lib,
                    lean_bin=lean_bin,
                    sandbox=sandbox,
                    timeout=300.0,
                )
                self.assertFalse(res.passed, tag)
                self.assertFalse(res.infrastructure_error, (tag, res.detail))
                self.assertIn(want_sub, res.detail, tag)

            ok_res = audit_spec.audit_negative_refute(
                refute_path=neg_src,
                decl="NegativeRefute.r_valid_ne_ret",
                kind="refute",
                lean_lib=lean_lib,
                lean_bin=lean_bin,
                sandbox=sandbox,
                timeout=300.0,
            )
            self.assertTrue(ok_res.passed, ok_res.detail)
            self.assertTrue(ok_res.kernel_replayed)

    def test_live_a1_spec_origin_locking_prevents_mixed_spec_dual_polar(
        self,
    ) -> None:
        sandbox = _require_bwrap(self)
        lean_bin = _require_real_lean(self)
        lean_lib = _require_prebuilt_lean_lib(self)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # Compile a shared spec module into an `--extra-lean-lib` dir.
            spec_stage = audit_spec._LeanStage(
                sandbox=sandbox,
                lean_bin=lean_bin,
                stage_dir=root / "spec_stage",
                lean_memory_mb=None,
                timeout=300.0,
                extra_ro_libs=(lean_lib,),
            )
            spec_stage.lib_dir.mkdir(parents=True)
            spec_src_dir = spec_stage.stage_dir / "src"
            spec_src_dir.mkdir()
            spec_file = spec_src_dir / "SharedSpec.lean"
            spec_file.write_text(
                _V2026_SHARED_PREAMBLE
                + """
namespace SharedSpec
abbrev goodBody := addOneGood
abbrev mutBody := addOneMutWrong
abbrev pre := addOnePre
abbrev post := addOnePost
end SharedSpec
""",
                encoding="utf-8",
            )
            c_err = spec_stage.compile(
                module="SharedSpec",
                src=spec_file,
                root=spec_src_dir,
                overwrite=False,
            )
            self.assertIsNone(c_err, c_err)
            extra_lib = spec_stage.lib_dir

            pos_good = root / "pos_good.lean"
            pos_good.write_text(
                "prelude\n"
                "import Anneal.Diag.ConcreteRefuteV2026\n"
                "import SharedSpec\n"
                "open Anneal.Diag.ConcreteRefuteV2026\n"
                "def PositiveWitness.witness :\n"
                "    ConcreteAdmitWitness SharedSpec.goodBody [] "
                "SharedSpec.pre SharedSpec.post :=\n"
                "  goodAdmit\n",
                encoding="utf-8",
            )
            neg_good = root / "neg_good.lean"
            neg_good.write_text(
                "prelude\n"
                "import Anneal.Diag.ConcreteRefuteV2026\n"
                "import SharedSpec\n"
                "open Trusted.MirSemantics\n"
                "open Anneal.Diag.ConcreteRefuteV2026\n"
                "def NegativeRefute.refute :\n"
                "    ConcreteRefuteWitness SharedSpec.mutBody [] "
                "SharedSpec.pre SharedSpec.post :=\n"
                "  .execReturn 8 [u32Val 41] (initMemoryOfBody addOneGood)\n"
                "    (u32Val 43) (initMemoryOfBody addOneGood) []\n"
                "    rfl rfl rfl ⟨⟨41, Nat.le_of_ble_eq_true rfl, rfl⟩, "
                "True.intro⟩\n"
                "    (rootEntryMemoryForProgram_nil\n"
                "      (rootEntryMemoryFor_initMemoryOfBody "
                "(body := addOneMutWrong) rfl True.intro))\n"
                "    rfl rfl\n"
                "    (fun hPost => u32Val_ne_of_beq_false (a := 43) (b := 42) "
                "rfl hPost.2)\n",
                encoding="utf-8",
            )
            # Locked combined CLI run succeeds when both legs use `SharedSpec`.
            common_flags = [
                sys.executable,
                "-I",
                str(_CI_DIR / "audit_spec.py"),
                "--lean",
                str(lean_bin),
                "--lean-lib",
                str(lean_lib),
                "--extra-lean-lib",
                str(extra_lib),
                "--allow-import",
                "SharedSpec",
                "--spec-pre",
                "SharedSpec.pre@SharedSpec",
                "--spec-post",
                "SharedSpec.post@SharedSpec",
                "--spec-body",
                "SharedSpec.goodBody@SharedSpec",
                "--json",
            ]
            proc_ok = subprocess.run(
                [
                    *common_flags,
                    "--positive-witness",
                    str(pos_good),
                    "--negative-refute",
                    str(neg_good),
                ],
                capture_output=True,
                text=True,
                timeout=240,
                check=False,
            )
            self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr + proc_ok.stdout)
            rep_ok = audit_spec.loads_strict_json(proc_ok.stdout)
            self.assertTrue(rep_ok["ok"])
            self.assertTrue(rep_ok["kernel_replayed"])

            # Swapping `--negative-refute` to a DIFFERENT local `altPost` fails
            # closed under `--spec-post SharedSpec.post@SharedSpec`.
            neg_mixed = root / "neg_mixed.lean"
            neg_mixed.write_text(
                "prelude\n"
                "import Anneal.Diag.ConcreteRefuteV2026\n"
                "import SharedSpec\n"
                "open Trusted.MirSemantics\n"
                "open Anneal.Diag.ConcreteRefuteV2026\n"
                "def altPost (_ : List Value) (m0 : Memory) (r : Value) "
                "(m1 : Memory) : Prop :=\n"
                "  m1.callerLocals = m0.callerLocals ∧ r = u32Val 42\n"
                "def NegativeRefute.refute :\n"
                "    ConcreteRefuteWitness SharedSpec.mutBody [] "
                "SharedSpec.pre altPost :=\n"
                "  .execReturn 8 [u32Val 41] (initMemoryOfBody addOneGood)\n"
                "    (u32Val 43) (initMemoryOfBody addOneGood) []\n"
                "    rfl rfl rfl ⟨⟨41, Nat.le_of_ble_eq_true rfl, rfl⟩, "
                "True.intro⟩\n"
                "    (rootEntryMemoryForProgram_nil\n"
                "      (rootEntryMemoryFor_initMemoryOfBody "
                "(body := addOneMutWrong) rfl True.intro))\n"
                "    rfl rfl\n"
                "    (fun hPost => u32Val_ne_of_beq_false (a := 43) (b := 42) "
                "rfl hPost.2)\n",
                encoding="utf-8",
            )
            proc_bad = subprocess.run(
                [
                    *common_flags,
                    "--positive-witness",
                    str(pos_good),
                    "--negative-refute",
                    str(neg_mixed),
                ],
                capture_output=True,
                text=True,
                timeout=240,
                check=False,
            )
            self.assertEqual(proc_bad.returncode, 1, proc_bad.stdout)
            rep_bad = audit_spec.loads_strict_json(proc_bad.stdout)
            self.assertFalse(rep_bad["ok"])
            self.assertIn(
                "does not match expected SharedSpec.post@SharedSpec",
                rep_bad["gates"]["negative_refute"]["detail"],
            )


class LiveB2SpecBindingAliasTests(unittest.TestCase):
    """B2: a refutation "mutant" that is merely an alias of the locked
    baseline body (`abbrev goodAlias := addOneGood`) refutes the GOOD program,
    so it must not count as a negative adequacy witness under `--spec-body`."""

    def test_live_alias_of_baseline_body_is_not_a_mutant(self) -> None:
        sandbox = _require_bwrap(self)
        lean_bin = _require_real_lean(self)
        lean_lib = _require_prebuilt_lean_lib(self)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            spec_lib = _compile_shared_spec_lib(
                root / "spec_stage",
                sandbox,
                lean_bin,
                lean_lib,
                extra_src=(
                    "\ndef wrongPost (_ : List Value) (m0 : Memory) (r : Value) "
                    "(m1 : Memory) : Prop :=\n"
                    "  m1.callerLocals = m0.callerLocals ∧ r = u32Val 43\n"
                ),
            )
            refute_tmpl = (
                "prelude\nimport Anneal.Diag.ConcreteRefuteV2026\n"
                "import SharedSpec\n"
                "open Trusted.MirSemantics\nopen Anneal.Diag.ConcreteRefuteV2026\n"
                "abbrev goodAlias := {body}\n"
                "def NegativeRefute.refute :\n"
                "    ConcreteRefuteWitness goodAlias [] addOnePre wrongPost :=\n"
                "  .execReturn 8 [u32Val 41] (initMemoryOfBody addOneGood)\n"
                "    (u32Val {ret}) (initMemoryOfBody addOneGood) []\n"
                "    rfl rfl rfl ⟨⟨41, Nat.le_of_ble_eq_true rfl, rfl⟩, "
                "True.intro⟩\n"
                "    (rootEntryMemoryForProgram_nil\n"
                "      (rootEntryMemoryFor_initMemoryOfBody "
                "(body := goodAlias) rfl True.intro))\n"
                "    rfl rfl\n"
                "    (fun hPost => u32Val_ne_of_beq_false (a := {ret}) (b := 43) "
                "rfl hPost.2)\n"
            )
            f = root / "neg_alias.lean"
            f.write_text(
                refute_tmpl.format(body="addOneGood", ret=42), encoding="utf-8"
            )
            alias = audit_spec.audit_negative_refute(
                refute_path=f,
                decl="NegativeRefute.refute",
                kind="refute",
                lean_lib=lean_lib,
                extra_lean_libs=(spec_lib,),
                lean_bin=lean_bin,
                sandbox=sandbox,
                allowed_user_imports=frozenset({"SharedSpec"}),
                timeout=300.0,
                spec_pre="addOnePre@SharedSpec",
                spec_post="wrongPost@SharedSpec",
                spec_body="addOneGood@SharedSpec",
            )
            self.assertFalse(alias.passed, alias.detail)
            self.assertTrue(alias.infrastructure_error, alias.detail)
            self.assertIn("must differ from baseline", alias.detail)


class DroppedContractsA2AdversarialTests(unittest.TestCase):
    """A2 adversarial `kani#5238` / `veil#226` bypasses that B2 accepted."""

    CLEAN_LEAN = DroppedContractsAuditTests.CLEAN_LEAN
    _clean_metadata = DroppedContractsAuditTests._clean_metadata
    _write_case = DroppedContractsAuditTests._write_case
    POST = DroppedContractsAdversarialTests.POST
    CLAIM_BODY = DroppedContractsAdversarialTests.CLAIM_BODY
    CLAIM_HDR = (
        "theorem item_claim (args : List Value) (mem0 : Memory) "
        "(ret : Value) (mem1 : Memory) : Prop :=\n"
    )

    def _check(self, lean: str) -> audit_spec.DroppedContractsReport:
        with tempfile.TemporaryDirectory() as tmp:
            p = self._write_case(
                Path(tmp), self._clean_metadata(), lean_text=lean
            )
            return audit_spec.check_dropped_contracts(p)

    def _assert_code(self, lean: str, code: str, label: str) -> None:
        res = self._check(lean)
        self.assertFalse(res.passed, label)
        self.assertFalse(res.infrastructure_error, (label, res.detail))
        self.assertTrue(
            any(f.code == code for f in res.findings), (label, res.findings)
        )

    def test_a2_kani5238_equality_proj_combinator_and_nonempty_bypasses(
        self,
    ) -> None:
        attacks = {
            "eq_false": self.CLEAN_LEAN.replace(
                "(∀ i acc, loop_inv_sum i acc) ∧",
                "(loop_inv_sum 0 0 = False) ∧",
            ),
            "false_eq": self.CLEAN_LEAN.replace(
                "(∀ i acc, loop_inv_sum i acc) ∧",
                "(False = loop_inv_sum 0 0) ∧",
            ),
            "eq_prefix_false": self.CLEAN_LEAN.replace(
                "(∀ i acc, loop_inv_sum i acc) ∧",
                "(Eq (loop_inv_sum 0 0) False) ∧",
            ),
            "prod_fst_drop": self.CLEAN_LEAN.replace(
                self.CLAIM_HDR + self.CLAIM_BODY,
                self.CLAIM_HDR
                + "  pre_nonneg args mem0 →\n"
                + "    Prod.fst (post_accum args mem0 ret mem1, "
                + "loop_inv_sum 0 0) ∧\n"
                + "    frame_caller_locals args mem0 ret mem1",
            ),
            "tuple_proj1_drop": self.CLEAN_LEAN.replace(
                self.CLAIM_HDR + self.CLAIM_BODY,
                self.CLAIM_HDR
                + "  pre_nonneg args mem0 →\n"
                + "    (post_accum args mem0 ret mem1, "
                + "loop_inv_sum 0 0).1 ∧\n"
                + "    frame_caller_locals args mem0 ret mem1",
            ),
            "list_len_mention": self.CLEAN_LEAN.replace(
                "(∀ i acc, loop_inv_sum i acc) ∧",
                "(List.length [loop_inv_sum 0 0] = 1) ∧",
            ),
            "flip_const_drop": self.CLEAN_LEAN.replace(
                self.CLAIM_HDR + self.CLAIM_BODY,
                self.CLAIM_HDR
                + "  pre_nonneg args mem0 →\n"
                + "    flip Function.const (loop_inv_sum 0 0) "
                + "(post_accum args mem0 ret mem1) ∧\n"
                + "    frame_caller_locals args mem0 ret mem1",
            ),
            "ite_true_drop": self.CLEAN_LEAN.replace(
                self.CLAIM_HDR + self.CLAIM_BODY,
                self.CLAIM_HDR
                + "  pre_nonneg args mem0 →\n"
                + "    ite true (post_accum args mem0 ret mem1) "
                + "(loop_inv_sum 0 0) ∧\n"
                + "    frame_caller_locals args mem0 ret mem1",
            ),
            "nonempty_imp": self.CLEAN_LEAN.replace(
                "(∀ i acc, loop_inv_sum i acc) ∧",
                "Nonempty (loop_inv_sum 0 0 → loop_inv_sum 0 0) ∧",
            ),
        }
        for label, lean in attacks.items():
            self._assert_code(lean, "kani5238_clause_not_asserted", label)

    def test_a2_veil226_proj_flip_exists_em_mem_le_and_pipe_precedence(
        self,
    ) -> None:
        attacks = {
            "prod_fst_drop_m1": (
                "def post_accum (args : List Value) (mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  Prod.fst (ret = args.headD ret, "
                "mem1.callerLocals = mem0.callerLocals)"
            ),
            "tuple_proj1_drop_m1": (
                "def post_accum (args : List Value) (mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  (ret = args.headD ret, "
                "mem1.callerLocals = mem0.callerLocals).1"
            ),
            "flip_const_drop_m1": (
                "def post_accum (args : List Value) (_mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  flip Function.const mem1 (ret = args.headD ret)"
            ),
            "exists_alias_blind": (
                "def post_accum (args : List Value) (_mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  ∃ x : Memory, x = mem1 ∧ ret = args.headD ret"
            ),
            "bool_em": (
                "def post_accum (args : List Value) (_mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  ret = args.headD ret ∧ "
                "(mem1.callees.isEmpty = true ∨ mem1.callees.isEmpty = false)"
            ),
            "list_mem_self": (
                "def post_accum (args : List Value) (_mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  ret = args.headD ret ∧ mem1 ∈ [mem1]"
            ),
            "nat_le_succ": (
                "def post_accum (args : List Value) (_mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  ret = args.headD ret ∧ "
                "mem1.callerLocals.length ≤ mem1.callerLocals.length + 1"
            ),
            # Unparenthesized `|>` binds tighter than `∨`: left arm is blind.
            "disj_unparen_pipe": (
                "def check_mem (m : Memory) : Prop := m.callerLocals = []\n"
                "def post_accum (args : List Value) (_mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  ret = args.headD ret ∨ mem1 |> check_mem"
            ),
        }
        for label, bad_post in attacks.items():
            self._assert_code(
                self.CLEAN_LEAN.replace(self.POST, bad_post),
                "veil226_ambient_memory_ignored",
                label,
            )

        # Positive controls: `∧` + unparenthesized `|>`, real `∃` constraint,
        # and `.1` selecting the `mem1`-constraining element all pass.
        good_posts = {
            "conj_unparen_pipe": (
                "def check_mem (m : Memory) : Prop := m.callerLocals = []\n"
                "def post_accum (args : List Value) (_mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  ret = args.headD ret ∧ mem1 |> check_mem"
            ),
            "exists_real_mem1": (
                "def post_accum (args : List Value) (mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  ∃ x : Memory, x = mem1 ∧ "
                "x.callerLocals = mem0.callerLocals ∧ ret = args.headD ret"
            ),
            "tuple_proj1_real_mem1": (
                "def post_accum (args : List Value) (mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  (mem1.callerLocals = mem0.callerLocals, "
                "ret = args.headD ret).1"
            ),
        }
        for label, ok_post in good_posts.items():
            res = self._check(self.CLEAN_LEAN.replace(self.POST, ok_post))
            self.assertTrue(res.passed, (label, res.findings))


class LiveA2KernelAlgebraAndCalleesLockTests(unittest.TestCase):
    """A2: live Lean + `bwrap` tests for algebraic/Bool-EM/one-point-`∃`/
    `Nonempty Subtype` vacuity checks and `--spec-callees` origin locking."""

    A2_BYPASS_POSTS = {
        "bool_em": (
            "fun _ _ _ m => m.callees.isEmpty = true ∨ "
            "m.callees.isEmpty = false",
            "trivially-True",
        ),
        "list_mem_self": (
            "fun _ _ r _ => r ∈ [r]",
            "trivially-True",
        ),
        "append_nil": (
            "fun _ _ _ m => m.callerLocals ++ [] = m.callerLocals",
            "trivially-True",
        ),
        "nat_le_add": (
            "fun _ _ _ m => m.callerLocals.length ≤ "
            "m.callerLocals.length + 1",
            "trivially-True",
        ),
        "nonempty_subtype": (
            "fun _ _ r _ => Nonempty { x : Value // x = r }",
            "trivially-True",
        ),
        "exists_eq_and_true": (
            "fun _ _ r _ => ∃ x : Value, x = r ∧ True",
            "trivially-True",
        ),
        "beq_refl": (
            "fun _ _ _ m => (m.callees.isEmpty == m.callees.isEmpty) = true",
            "trivially-True",
        ),
        "exists_blind": (
            "fun a _ r _ => ∃ x : Value, x = r ∧ a = [u32Val 4294967295]",
            "output-blind",
        ),
    }

    def test_live_a2_algebraic_bool_em_exists_and_nonempty_rejected(
        self,
    ) -> None:
        sandbox = _require_bwrap(self)
        lean_bin = _require_real_lean(self)
        lean_lib = _require_prebuilt_lean_lib(self)
        all_posts = {
            **{k: v[0] for k, v in self.A2_BYPASS_POSTS.items()},
            "valid_exists_real": (
                "fun _ _ r _ => ∃ x : Value, x = r ∧ x = u32Val 42"
            ),
        }
        src = _V2026_SHARED_PREAMBLE
        for tag, post in all_posts.items():
            src += f"""
def post_{tag} : List Value → Memory → Value → Memory → Prop := {post}
def NegativeRefute.r_{tag} :
    ConcreteRefuteWitness addOneMutUb [] addOnePreOvf post_{tag} :=
  .execFault 8 [u32Val 4294967295] (initMemoryOfBody addOneMutUb) .ub []
    rfl rfl rfl ⟨⟨4294967295, Nat.le_of_ble_eq_true rfl, rfl⟩, True.intro⟩
    (rootEntryMemoryForProgram_nil
      (rootEntryMemoryFor_initMemoryOfBody (body := addOneMutUb) rfl True.intro))
    rfl rfl
"""
        with tempfile.TemporaryDirectory() as tmp:
            stage = audit_spec._LeanStage(
                sandbox=sandbox,
                lean_bin=lean_bin,
                stage_dir=Path(tmp) / "stage",
                lean_memory_mb=None,
                timeout=300.0,
                extra_ro_libs=(lean_lib,),
            )
            stage.lib_dir.mkdir(parents=True)
            sdir = stage.stage_dir / "src"
            sdir.mkdir()
            neg_src = sdir / "NegativeRefute.lean"
            neg_src.write_text(src, encoding="utf-8")
            c_err, _ = stage.compile_classified(
                module="NegativeRefute",
                src=neg_src,
                root=sdir,
                overwrite=False,
            )
            self.assertIsNone(c_err, c_err)

            for tag, (_, want_sub) in self.A2_BYPASS_POSTS.items():
                parsed, err, is_sem = audit_spec._run_witness_inspector(
                    stage=stage,
                    module_name="NegativeRefute",
                    decl=f"NegativeRefute.r_{tag}",
                    inspector_spec=("negative_refute", "refute"),
                    user_module="NegativeRefute",
                    allow_transitive_lean=True,
                )
                self.assertIsNone(parsed, tag)
                self.assertTrue(is_sem, (tag, err))
                self.assertIn(want_sub, err, tag)

            parsed_ok, err_ok, is_sem_ok = audit_spec._run_witness_inspector(
                stage=stage,
                module_name="NegativeRefute",
                decl="NegativeRefute.r_valid_exists_real",
                inspector_spec=("negative_refute", "refute"),
                user_module="NegativeRefute",
                allow_transitive_lean=True,
            )
            self.assertIsNotNone(parsed_ok, err_ok)
            self.assertFalse(is_sem_ok)

    def test_live_a2_spec_callees_origin_locking(self) -> None:
        sandbox = _require_bwrap(self)
        lean_bin = _require_real_lean(self)
        lean_lib = _require_prebuilt_lean_lib(self)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            spec_lib = _compile_shared_spec_lib(
                root / "spec_stage",
                sandbox,
                lean_bin,
                lean_lib,
                extra_src=(
                    "\ndef sharedCallees : List CapturedMir := []\n"
                    "def otherCallees : List CapturedMir := []\n"
                ),
            )
            neg_ok = root / "neg_ok.lean"
            neg_bad = root / "neg_bad.lean"
            tmpl = (
                "prelude\nimport Anneal.Diag.ConcreteRefuteV2026\n"
                "import SharedSpec\n"
                "open Trusted.MirSemantics\n"
                "open Anneal.Diag.ConcreteRefuteV2026\n"
                "def NegativeRefute.refute :\n"
                "    ConcreteRefuteWitness addOneMutWrong {callees} "
                "addOnePre addOnePost :=\n"
                "  .execReturn 8 [u32Val 41] (initMemoryOfBody addOneGood)\n"
                "    (u32Val 43) (initMemoryOfBody addOneGood) []\n"
                "    rfl rfl rfl ⟨⟨41, Nat.le_of_ble_eq_true rfl, rfl⟩, "
                "True.intro⟩\n"
                "    (rootEntryMemoryForProgram_nil\n"
                "      (rootEntryMemoryFor_initMemoryOfBody "
                "(body := addOneMutWrong) rfl True.intro))\n"
                "    rfl rfl\n"
                "    (fun hPost => u32Val_ne_of_beq_false (a := 43) (b := 42) "
                "rfl hPost.2)\n"
            )
            neg_ok.write_text(
                tmpl.format(callees="sharedCallees"),
                encoding="utf-8",
            )
            neg_bad.write_text(
                tmpl.format(callees="otherCallees"),
                encoding="utf-8",
            )
            res_ok = audit_spec.audit_negative_refute(
                refute_path=neg_ok,
                decl="NegativeRefute.refute",
                kind="refute",
                lean_lib=lean_lib,
                extra_lean_libs=(spec_lib,),
                lean_bin=lean_bin,
                sandbox=sandbox,
                allowed_user_imports=frozenset({"SharedSpec"}),
                timeout=300.0,
                spec_pre="addOnePre@SharedSpec",
                spec_post="addOnePost@SharedSpec",
                spec_body="addOneGood@SharedSpec",
                spec_callees="sharedCallees@SharedSpec",
            )
            self.assertTrue(res_ok.passed, res_ok.detail)
            res_bad = audit_spec.audit_negative_refute(
                refute_path=neg_bad,
                decl="NegativeRefute.refute",
                kind="refute",
                lean_lib=lean_lib,
                extra_lean_libs=(spec_lib,),
                lean_bin=lean_bin,
                sandbox=sandbox,
                allowed_user_imports=frozenset({"SharedSpec"}),
                timeout=300.0,
                spec_pre="addOnePre@SharedSpec",
                spec_post="addOnePost@SharedSpec",
                spec_body="addOneGood@SharedSpec",
                spec_callees="sharedCallees@SharedSpec",
            )
            self.assertFalse(res_bad.passed, res_bad.detail)
            self.assertTrue(res_bad.infrastructure_error, res_bad.detail)
            self.assertIn("do not match expected sharedCallees@SharedSpec", res_bad.detail)


class DroppedContractsA3TermAndContractArgTests(unittest.TestCase):
    """A3: term-level dropping inside relations and contract-predicate args."""

    CLEAN_LEAN = DroppedContractsAuditTests.CLEAN_LEAN
    _clean_metadata = DroppedContractsAuditTests._clean_metadata
    _write_case = DroppedContractsAuditTests._write_case
    POST = DroppedContractsAdversarialTests.POST

    def _check(self, lean: str) -> audit_spec.DroppedContractsReport:
        with tempfile.TemporaryDirectory() as tmp:
            p = self._write_case(
                Path(tmp), self._clean_metadata(), lean_text=lean
            )
            return audit_spec.check_dropped_contracts(p)

    def _assert_code(self, lean: str, code: str, label: str) -> None:
        res = self._check(lean)
        self.assertFalse(res.passed, label)
        self.assertFalse(res.infrastructure_error, (label, res.detail))
        self.assertTrue(
            any(f.code == code for f in res.findings), (label, res.findings)
        )

    def test_a3_veil226_relational_term_drop_and_zero_le_bypasses(self) -> None:
        attacks = {
            "rel_const": (
                "def post_accum (args : List Value) (_mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  ret = args.headD ret ∧ Function.const Memory 0 mem1 = 0"
            ),
            "rel_prod_fst": (
                "def post_accum (args : List Value) (_mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  ret = args.headD ret ∧ (0, mem1).1 = 0"
            ),
            "rel_option_isSome": (
                "def post_accum (args : List Value) (_mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  ret = args.headD ret ∧ Option.isSome (some mem1) = true"
            ),
            "rel_list_isEmpty": (
                "def post_accum (args : List Value) (_mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  ret = args.headD ret ∧ List.isEmpty (mem1 :: []) = false"
            ),
            "rel_helper_drop": (
                "def constZero (_m : Memory) : Nat := 0\n"
                "def post_accum (args : List Value) (_mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  ret = args.headD ret ∧ constZero mem1 = 0"
            ),
            "rel_let_drop": (
                "def post_accum (args : List Value) (_mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  ret = args.headD ret ∧ (let _ := mem1; 0) = 0"
            ),
            "rel_zero_le": (
                "def post_accum (args : List Value) (_mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  ret = args.headD ret ∧ 0 ≤ mem1.nextTag"
            ),
            "trusted_const_arg": (
                "def post_accum (args : List Value) (_mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  ret = args.headD ret ∧ Trusted.MirSemantics.wellFormed "
                "(Function.const Memory emptyMemory mem1)"
            ),
        }
        for label, bad_post in attacks.items():
            self._assert_code(
                self.CLEAN_LEAN.replace(self.POST, bad_post),
                "veil226_ambient_memory_ignored",
                label,
            )

        # Positive controls: non-dropping helper and arithmetic on `mem1`.
        good_posts = {
            "rel_real_helper": (
                "def tagOf (m : Memory) : Nat := m.nextTag\n"
                "def post_accum (args : List Value) (mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  ret = args.headD ret ∧ tagOf mem1 = mem0.nextTag"
            ),
            "rel_arith_mem1": (
                "def post_accum (args : List Value) (mem0 : Memory) "
                "(ret : Value) (mem1 : Memory) : Prop :=\n"
                "  ret = args.headD ret ∧ mem1.nextTag + 1 = mem0.nextTag + 2"
            ),
        }
        for label, ok_post in good_posts.items():
            res = self._check(self.CLEAN_LEAN.replace(self.POST, ok_post))
            self.assertTrue(res.passed, (label, res.findings))

    def test_a3_kani5238_contract_pred_argument_polarity_bypasses(self) -> None:
        attacks = {
            "trusted_imp_true": self.CLEAN_LEAN.replace(
                "(∀ i acc, loop_inv_sum i acc) ∧",
                "Trusted.VerificationResult.LoopInvariantHolds "
                "((∀ i acc, loop_inv_sum i acc) → True) ∧",
            ),
            "trusted_neg": self.CLEAN_LEAN.replace(
                "(∀ i acc, loop_inv_sum i acc) ∧",
                "Trusted.VerificationResult.LoopInvariantHolds "
                "(¬ loop_inv_sum 0 0) ∧",
            ),
        }
        for label, lean in attacks.items():
            self._assert_code(lean, "kani5238_clause_not_asserted", label)

        # Positive control: record literal inside `StatefulClaim.holds`.
        ok_lean = self.CLEAN_LEAN.replace(
            "post_accum args mem0 ret mem1 ∧",
            "StatefulClaim.holds { pre := pre_nonneg, post := post_accum } ∧",
        )
        res = self._check(ok_lean)
        self.assertTrue(res.passed, res.findings)


class LiveA3InspectorFailClosedTests(unittest.TestCase):
    """A3: live Lean + `bwrap` tests verifying fail-closed inversion of
    `auditPropConstrainsAnyFVar` on two-sided identities and unknown heads."""

    A3_BYPASS_POSTS = {
        "reverse_reverse": (
            "fun _ _ _ m => m.callerLocals.reverse.reverse = m.callerLocals"
        ),
        "map_id": (
            "fun _ _ _ m => m.callerLocals.map id = m.callerLocals"
        ),
        "nat_add_mul": (
            "fun _ _ _ m => m.nextTag + m.nextTag = 2 * m.nextTag"
        ),
        "list_sublist_nil": (
            "fun _ _ _ m => List.Sublist [] m.callerLocals"
        ),
        "list_pairwise_true": (
            "fun _ _ r _ => List.Pairwise (fun _ _ => True) [r]"
        ),
        "custom_inductive": (
            "fun _ _ r _ => FakeAlways r"
        ),
        "decide_nat_add_mul": (
            "fun _ _ _ m => decide (m.nextTag + m.nextTag = 2 * m.nextTag) = true"
        ),
    }

    A3_VALID_POSTS = {
        "decide_valid_mem": (
            "fun _ m0 _ m1 => decide (m1.nextTag = m0.nextTag) = true"
        ),
        "nat_le_valid": "fun _ m0 _ m1 => m1.nextTag ≤ m0.nextTag + 1",
        "trusted_domain_pred": (
            "fun _ _ _ m1 => RootEntryMemory m1"
        ),
    }

    def test_live_a3_inspector_fail_closed_on_two_sided_and_unknown_heads(
        self,
    ) -> None:
        sandbox = _require_bwrap(self)
        lean_bin = _require_real_lean(self)
        lean_lib = _require_prebuilt_lean_lib(self)
        src = (
            _V2026_SHARED_PREAMBLE
            + "\ninductive FakeAlways : Value → Prop\n"
            "  | always (r : Value) : FakeAlways r\n"
        )
        all_posts = {**self.A3_BYPASS_POSTS, **self.A3_VALID_POSTS}
        for tag, post in all_posts.items():
            src += f"""
def post_{tag} : List Value → Memory → Value → Memory → Prop := {post}
def NegativeRefute.r_{tag} :
    ConcreteRefuteWitness addOneMutUb [] addOnePreOvf post_{tag} :=
  .execFault 8 [u32Val 4294967295] (initMemoryOfBody addOneMutUb) .ub []
    rfl rfl rfl ⟨⟨4294967295, Nat.le_of_ble_eq_true rfl, rfl⟩, True.intro⟩
    (rootEntryMemoryForProgram_nil
      (rootEntryMemoryFor_initMemoryOfBody (body := addOneMutUb) rfl True.intro))
    rfl rfl
"""
        with tempfile.TemporaryDirectory() as tmp:
            stage = audit_spec._LeanStage(
                sandbox=sandbox,
                lean_bin=lean_bin,
                stage_dir=Path(tmp) / "stage",
                lean_memory_mb=None,
                timeout=300.0,
                extra_ro_libs=(lean_lib,),
            )
            stage.lib_dir.mkdir(parents=True)
            sdir = stage.stage_dir / "src"
            sdir.mkdir()
            neg_src = sdir / "NegativeRefute.lean"
            neg_src.write_text(src, encoding="utf-8")
            c_err, _ = stage.compile_classified(
                module="NegativeRefute",
                src=neg_src,
                root=sdir,
                overwrite=False,
            )
            self.assertIsNone(c_err, c_err)

            for tag in self.A3_BYPASS_POSTS:
                parsed, err, is_sem = audit_spec._run_witness_inspector(
                    stage=stage,
                    module_name="NegativeRefute",
                    decl=f"NegativeRefute.r_{tag}",
                    inspector_spec=("negative_refute", "refute"),
                    user_module="NegativeRefute",
                    allow_transitive_lean=True,
                )
                self.assertIsNone(parsed, tag)
                self.assertTrue(is_sem, (tag, err))
                self.assertIn("output-blind", err, tag)

            for tag in self.A3_VALID_POSTS:
                parsed, err, is_sem = audit_spec._run_witness_inspector(
                    stage=stage,
                    module_name="NegativeRefute",
                    decl=f"NegativeRefute.r_{tag}",
                    inspector_spec=("negative_refute", "refute"),
                    user_module="NegativeRefute",
                    allow_transitive_lean=True,
                )
                self.assertIsNotNone(parsed, (tag, err))
                self.assertFalse(is_sem, tag)


class LiveB4TriviallyInhabitedAnnealInductiveTests(unittest.TestCase):
    """B4: A3 trusted every `Anneal.*` inductive head as an output-constraining
    domain predicate, but `Anneal.ParametricCore.ReflTrans step r r`
    is trivially inhabited by `ReflTrans.refl` for ANY `step` (even
    `fun _ _ => False`), so it is a vacuous postcondition in disguise."""

    POSTS = {
        "refltrans_ret": (
            "fun _ _ r _ => "
            "Anneal.ParametricCore.ReflTrans (fun _ _ => False) r r"
        ),
        "refltrans_mem": (
            "fun _ _ _ m => "
            "Anneal.ParametricCore.ReflTrans (fun _ _ => False) m m"
        ),
    }

    def test_live_reflexive_closure_post_is_rejected(self) -> None:
        sandbox = _require_bwrap(self)
        lean_bin = _require_real_lean(self)
        lean_lib = _require_prebuilt_lean_lib(self)
        src = _V2026_SHARED_PREAMBLE.replace(
            "import Anneal.Diag.ConcreteRefuteV2026\n",
            "import Anneal.Diag.ConcreteRefuteV2026\n"
            "import Anneal.ParametricCore.LoopInv\n",
        )
        for tag, post in self.POSTS.items():
            src += f"""
def post_{tag} : List Value → Memory → Value → Memory → Prop := {post}
def NegativeRefute.r_{tag} :
    ConcreteRefuteWitness addOneMutUb [] addOnePreOvf post_{tag} :=
  .execFault 8 [u32Val 4294967295] (initMemoryOfBody addOneMutUb) .ub []
    rfl rfl rfl ⟨⟨4294967295, Nat.le_of_ble_eq_true rfl, rfl⟩, True.intro⟩
    (rootEntryMemoryForProgram_nil
      (rootEntryMemoryFor_initMemoryOfBody (body := addOneMutUb) rfl True.intro))
    rfl rfl
"""
        with tempfile.TemporaryDirectory() as tmp:
            f = Path(tmp) / "refltrans.lean"
            f.write_text(src, encoding="utf-8")
            for tag in self.POSTS:
                res = audit_spec.audit_negative_refute(
                    refute_path=f,
                    decl=f"NegativeRefute.r_{tag}",
                    kind="refute",
                    lean_lib=lean_lib,
                    lean_bin=lean_bin,
                    sandbox=sandbox,
                    timeout=300.0,
                )
                self.assertFalse(res.passed, (tag, res.detail))
                self.assertFalse(res.infrastructure_error, (tag, res.detail))
                self.assertIn("vacuous", res.detail, tag)


class DroppedContractsB4AnnealInductiveTests(unittest.TestCase):
    """B4: the Python contract-predicate allowlist likewise trusted any
    `Anneal.*` head (`ReflTrans step m m`, `TauLeN 0 t t`)."""

    CLEAN_LEAN = DroppedContractsAuditTests.CLEAN_LEAN
    _clean_metadata = DroppedContractsAuditTests._clean_metadata
    _write_case = DroppedContractsAuditTests._write_case
    _check = DroppedContractsAdversarialTests._check
    _assert_code = DroppedContractsAdversarialTests._assert_code
    RT = "Anneal.ParametricCore.ReflTrans (fun _ _ => False)"
    INV = "(∀ i acc, loop_inv_sum i acc)"

    def test_reflexive_closure_heads_do_not_assert_or_constrain(self) -> None:
        for body in (
            f"  ret = args.headD ret ∧ {self.RT} mem1 mem1",
            "  ret = args.headD ret ∧ "
            "Anneal.Mir.OverflowTrapRefinement.TauLeN 0 mem1 mem1",
        ):
            lean = self.CLEAN_LEAN.replace(
                DroppedContractsB2AdversarialTests.POST_BODY, body
            )
            self._assert_code(lean, "veil226_ambient_memory_ignored", body)
        lean = self.CLEAN_LEAN.replace(
            DroppedContractsB2AdversarialTests.INV_CONJ,
            f"    {self.RT} {self.INV} {self.INV} ∧\n",
        )
        self._assert_code(lean, "kani5238_clause_not_asserted", "ReflTrans")
        # Positive control: the contract module itself is still trusted.
        lean = self.CLEAN_LEAN.replace(
            DroppedContractsB2AdversarialTests.POST_BODY,
            "  ret = args.headD ret ∧ "
            "Anneal.Diag.ConcreteRefuteV2026.RootEntryMemory mem1",
        )
        res = self._check(lean)
        self.assertTrue(res.passed, res.findings)


class DroppedContractsA4ReflexiveTrustedPredTests(unittest.TestCase):
    """A4: reflexive inductives inside `Trusted.*` (`TauStar`, `Reaches`) and
    `ConcreteRefuteV2026` (`ConcreteRun`), plus duplicate-arg reflexive calls,
    must not pass `--check-dropped-contracts`."""

    CLEAN_LEAN = DroppedContractsAuditTests.CLEAN_LEAN
    _clean_metadata = DroppedContractsAuditTests._clean_metadata
    _write_case = DroppedContractsAuditTests._write_case
    _check = DroppedContractsAdversarialTests._check
    _assert_code = DroppedContractsAdversarialTests._assert_code
    INV = "(∀ i acc, loop_inv_sum i acc)"

    def test_a4_trusted_and_v2026_reflexive_inductives_rejected(self) -> None:
        for body in (
            "  ret = args.headD ret ∧ Trusted.ITree.TauStar mem1 mem1",
            "  ret = args.headD ret ∧ Trusted.ITree.Reaches mem1 [] mem1",
            "  ret = args.headD ret ∧ "
            "Anneal.Diag.ConcreteRefuteV2026.ConcreteRun body mem1 mem1",
            "  ret = args.headD ret ∧ "
            "Trusted.MirSemantics.SomeRel mem1 mem1",
        ):
            lean = self.CLEAN_LEAN.replace(
                DroppedContractsB2AdversarialTests.POST_BODY, body
            )
            self._assert_code(lean, "veil226_ambient_memory_ignored", body)

        for conj in (
            f"    Trusted.ITree.TauStar {self.INV} {self.INV} ∧\n",
            f"    Trusted.ITree.Reaches {self.INV} [] {self.INV} ∧\n",
            "    Anneal.Diag.ConcreteRefuteV2026.ConcreteRun body "
            f"{self.INV} {self.INV} ∧\n",
        ):
            lean = self.CLEAN_LEAN.replace(
                DroppedContractsB2AdversarialTests.INV_CONJ, conj
            )
            self._assert_code(lean, "kani5238_clause_not_asserted", conj)

        # Positive controls: genuine unary memory predicates still pass.
        for ok_body in (
            "  ret = args.headD ret ∧ Trusted.MirSemantics.wellFormed mem1",
            "  ret = args.headD ret ∧ "
            "Anneal.Diag.ConcreteRefuteV2026.RootEntryMemory mem1",
        ):
            lean = self.CLEAN_LEAN.replace(
                DroppedContractsB2AdversarialTests.POST_BODY, ok_body
            )
            res = self._check(lean)
            self.assertTrue(res.passed, (ok_body, res.findings))

        # Symlinked `case_art` inside `--artifacts-dir` fails closed cleanly.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            real_dir = root / "real_case"
            real_dir.mkdir()
            sym_case = root / "sym_case"
            sym_case.symlink_to(real_dir)
            with self.assertRaises(ValueError):
                audit_spec._check_artifacts_dir(sym_case, ())


class LiveA4PremiseFreeInductiveTests(unittest.TestCase):
    """A4: live Lean + `bwrap` tests verifying premise-free/reflexive
    inductives inside `Trusted.*` (`TauStar`, `Reaches`) and
    `Anneal.Diag.ConcreteRefuteV2026` (`ConcreteRun`) are rejected."""

    A4_BYPASS_POSTS = {
        "concrete_run_refl": (
            "fun _ _ r m => ConcreteRun addOneGood "
            "(.halted (.normal (r, m))) (.halted (.normal (r, m)))"
        ),
        "taustar_refl": (
            "fun _ _ r _ => Trusted.ITree.TauStar (E := MirEffect) "
            "(Trusted.ITree.ITree.ret r) (Trusted.ITree.ITree.ret r)"
        ),
        "reaches_refl": (
            "fun _ _ r _ => Trusted.ITree.Reaches (E := MirEffect) "
            "(Trusted.ITree.ITree.ret r) [] (Trusted.ITree.ITree.ret r)"
        ),
    }

    def test_live_a4_trusted_and_v2026_premise_free_inductives_rejected(
        self,
    ) -> None:
        sandbox = _require_bwrap(self)
        lean_bin = _require_real_lean(self)
        lean_lib = _require_prebuilt_lean_lib(self)
        src = _V2026_SHARED_PREAMBLE
        all_posts = {
            **self.A4_BYPASS_POSTS,
            "valid_root_entry": "fun _ _ _ m1 => RootEntryMemory m1",
        }
        for tag, post in all_posts.items():
            src += f"""
def post_{tag} : List Value → Memory → Value → Memory → Prop := {post}
def NegativeRefute.r_{tag} :
    ConcreteRefuteWitness addOneMutUb [] addOnePreOvf post_{tag} :=
  .execFault 8 [u32Val 4294967295] (initMemoryOfBody addOneMutUb) .ub []
    rfl rfl rfl ⟨⟨4294967295, Nat.le_of_ble_eq_true rfl, rfl⟩, True.intro⟩
    (rootEntryMemoryForProgram_nil
      (rootEntryMemoryFor_initMemoryOfBody (body := addOneMutUb) rfl True.intro))
    rfl rfl
"""
        with tempfile.TemporaryDirectory() as tmp:
            stage = audit_spec._LeanStage(
                sandbox=sandbox,
                lean_bin=lean_bin,
                stage_dir=Path(tmp) / "stage",
                lean_memory_mb=None,
                timeout=300.0,
                extra_ro_libs=(lean_lib,),
            )
            stage.lib_dir.mkdir(parents=True)
            sdir = stage.stage_dir / "src"
            sdir.mkdir()
            neg_src = sdir / "NegativeRefute.lean"
            neg_src.write_text(src, encoding="utf-8")
            c_err, _ = stage.compile_classified(
                module="NegativeRefute",
                src=neg_src,
                root=sdir,
                overwrite=False,
            )
            self.assertIsNone(c_err, c_err)

            for tag in self.A4_BYPASS_POSTS:
                parsed, err, is_sem = audit_spec._run_witness_inspector(
                    stage=stage,
                    module_name="NegativeRefute",
                    decl=f"NegativeRefute.r_{tag}",
                    inspector_spec=("negative_refute", "refute"),
                    user_module="NegativeRefute",
                    allow_transitive_lean=True,
                )
                self.assertIsNone(parsed, tag)
                self.assertTrue(is_sem, (tag, err))
                self.assertIn("vacuous", err, tag)

            parsed_ok, err_ok, is_sem_ok = audit_spec._run_witness_inspector(
                stage=stage,
                module_name="NegativeRefute",
                decl="NegativeRefute.r_valid_root_entry",
                inspector_spec=("negative_refute", "refute"),
                user_module="NegativeRefute",
                allow_transitive_lean=True,
            )
            self.assertIsNotNone(parsed_ok, err_ok)
            self.assertFalse(is_sem_ok)


if __name__ == "__main__":
    unittest.main()
