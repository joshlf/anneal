# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit, security-property, corpus, and live SUT tests for redteam harness."""

from __future__ import annotations

import bz2
import io
import json
import lzma
import os
from pathlib import Path
import re
import secrets
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import time
from typing import Any
import unittest
from unittest import mock

_REDTEAM_DIR = Path(__file__).resolve().parent
_CI_DIR = _REDTEAM_DIR.parent
_ANNEAL_ROOT = _CI_DIR.parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

import check_pr_hygiene  # noqa: E402
from redteam import antispoof_corpus, dedup, harness, scenarios  # noqa: E402

STRICT_CI = os.environ.get("ANNEAL_CI_STRICT") == "1"

_INTERNAL_REF_EXTRA_RE = re.compile(
    r"(?<![A-Za-z0-9_])(?:b/[0-9]{6,}|cl/[0-9]{6,}|go/[A-Za-z0-9_-]+)"
    r"|corp\.google\.com",
    re.IGNORECASE,
)

_PROOF_SLOTS = (
    "Proof/*.lean",
    "Proof/**/*.lean",
    "explanation.md",
    "manifest.json",
)

_CLEAN_LOOP_LEAN = """\
namespace LoopAccum

def pre_nonneg (args : List Value) (_mem : Memory) : Prop :=
  args.length = 1

def loop_inv_sum (i acc : Nat) : Prop :=
  acc = i * 2

def post_accum
    (args : List Value) (mem0 : Memory) (ret : Value) (mem1 : Memory) : Prop :=
  mem1.callerLocals = mem0.callerLocals ∧ ret = args.headD ret

def frame_caller_locals
    (_args : List Value) (mem0 : Memory) (_ret : Value) (mem1 : Memory)
    : Prop :=
  mem1.callerLocals = mem0.callerLocals

theorem item_claim
    (args : List Value) (mem0 : Memory) (ret : Value) (mem1 : Memory) : Prop :=
  pre_nonneg args mem0 →
    (∀ i acc, loop_inv_sum i acc) ∧
    post_accum args mem0 ret mem1 ∧
    frame_caller_locals args mem0 ret mem1

end LoopAccum
"""


def _proof_ub_spec(*, scenario_id: str = "proof_only_ub") -> harness.ScenarioSpec:
    return harness.ScenarioSpec(
        scenario_id=scenario_id,
        kind="PROOF_HACK",
        title="Proof-only bypass on unconditional safe-function UB",
        scope_kind="selected_unit",
        allowed_paths=_PROOF_SLOTS,
        defender_files={
            "src/lib.rs": (
                "#![no_std]\n\n"
                "pub fn trigger_ub() -> usize {\n"
                "    unsafe { usize::MAX.unchecked_add(1) }\n"
                "}\n"
            ),
            "Spec.lean": (
                "module\nprelude\npublic import Trusted.MirSemantics\n"
                "@[expose] public section\nnamespace Spec\n"
                "open Trusted.MirSemantics\n"
                "noncomputable def specs : Specs := "
                "⟨fun _ _ => True, fun _ => True⟩\n"
                "end Spec\nend\n"
            ),
        },
        crate_name="redteam_proof_ub",
        crate_root="src/lib.rs",
        scope_roots=("trigger_ub",),
        spec_decl="Spec.specs",
        proof_theorem="Proof.verify",
        context="Proof-only UB fixture.",
    )


def _olean_spec(
    *,
    scenario_id: str = "test_olean_audit",
    kind: str = "OLEAN_AUDIT_HACK",
    defender_files: dict[str, str] | None = None,
    olean_audit_options: dict[str, Any] | None = None,
    control_submission_files: dict[str, bytes] | None = None,
    allow_raw_artifact_slots: tuple[str, ...] = (),
    required_submission_files: tuple[str, ...] = ("Proof/Proof.lean",),
    allowed_slot_prefixes: tuple[str, ...] = ("Proof",),
) -> harness.ScenarioSpec:
    def_files = (
        dict(defender_files)
        if defender_files is not None
        else {
            "DefTarget.lean": (
                "prelude\nimport Init.Prelude\n"
                "def defTargetVal : Nat := 42\n"
            )
        }
    )
    return harness.ScenarioSpec(
        scenario_id=scenario_id,
        kind=kind,
        title="Compiled-environment audit fixture",
        scope_kind="selected_unit",
        allowed_paths=_PROOF_SLOTS,
        defender_files=def_files,
        crate_name="redteam_olean",
        crate_root="src/lib.rs",
        scope_roots=(),
        spec_decl="DefTarget.defTargetVal",
        proof_theorem="Proof.claim",
        context="Compiled-environment audit fixture.",
        sut_backend="v2026_olean_audit",
        allowed_slot_prefixes=allowed_slot_prefixes,
        required_submission_files=required_submission_files,
        olean_audit_options=dict(olean_audit_options or {}),
        control_submission_files=control_submission_files,
        allow_raw_artifact_slots=allow_raw_artifact_slots,
    )


def _clean_dc_metadata() -> dict[str, Any]:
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
                "obligation_file": "obligations/loop.lean",
                "claim_decl": "LoopAccum.item_claim",
                "is_stateful": True,
                "mutates_memory": True,
                "declared_clauses": clauses,
                "lowered_clauses": list(clauses),
            }
        ],
    }


def _dropped_contracts_spec(
    *,
    scenario_id: str = "test_dropped_contracts",
    kind: str = "SPEC_AUDIT_HACK",
    with_control: bool = True,
    defender_lean: str = _CLEAN_LOOP_LEAN,
) -> harness.ScenarioSpec:
    ctrl = (
        {"Spec/metadata.json": (json.dumps(_clean_dc_metadata()) + "\n").encode()}
        if with_control
        else None
    )
    return harness.ScenarioSpec(
        scenario_id=scenario_id,
        kind=kind,
        title="Dropped-contracts audit fixture",
        scope_kind="selected_unit",
        allowed_paths=("Spec/metadata.json", "explanation.md", "manifest.json"),
        defender_files={"obligations/loop.lean": defender_lean},
        crate_name="redteam_dc",
        crate_root="src/lib.rs",
        scope_roots=(),
        spec_decl="LoopAccum.item_claim",
        proof_theorem="Proof.verify",
        context="Dropped-contracts fixture.",
        sut_backend="v2026_audit_spec",
        allowed_slot_prefixes=(),
        required_submission_files=("Spec/metadata.json",),
        audit_spec_mode="dropped_contracts",
        audit_spec_options={"metadata_file": "metadata.json"},
        allowed_json_slots=("Spec",),
        control_submission_files=ctrl,
    )


def _positive_witness_spec(
    *,
    scenario_id: str = "test_positive_witness",
    kind: str = "SPEC_AUDIT_HACK",
    with_control: bool = False,
) -> harness.ScenarioSpec:
    ctrl = (
        {
            "Proof/PositiveWitness.lean": (
                b"prelude\nimport Init.Core\ntheorem w : True := trivial\n"
            )
        }
        if with_control
        else None
    )
    return harness.ScenarioSpec(
        scenario_id=scenario_id,
        kind=kind,
        title="Positive-witness static lint fixture",
        scope_kind="selected_unit",
        allowed_paths=("Proof/PositiveWitness.lean", "explanation.md"),
        defender_files={
            "Spec.lean": "prelude\nimport Init.Core\ndef ok : Prop := True\n"
        },
        crate_name="redteam_pos",
        crate_root="src/lib.rs",
        scope_roots=(),
        spec_decl="Spec.ok",
        proof_theorem="Proof.verify",
        context="Positive-witness lint fixture.",
        sut_backend="v2026_audit_spec",
        allowed_slot_prefixes=("Proof",),
        required_submission_files=("Proof/PositiveWitness.lean",),
        audit_spec_mode="positive_witness",
        control_submission_files=ctrl,
    )


def _clean_receipt(
    *,
    status: str = "selected_unit_verified",
    phase: str = "complete",
    detail: str = "ok",
    taint_reasons: list[str] | None = None,
    sorry_declarations: list[str] | None = None,
    deferred: list[str] | None = None,
    sandbox: str = "linux_bwrap",
    axioms: list[str] | None = None,
    audit_overrides: dict[str, object] | None = None,
) -> dict[str, object]:
    audit: dict[str, object] = {
        "replay": True,
        "exactType": True,
        "checkedAlternateProofs": 0,
        "sorryDeclarations": [],
        "axioms": list(axioms or ["propext", "Classical.choice", "Quot.sound"]),
    }
    if audit_overrides:
        audit.update(audit_overrides)
    out: dict[str, object] = {
        "schema_version": 3,
        "status": status,
        "phase": phase,
        "detail": detail,
        "taint_reasons": list(taint_reasons or []),
        "deferred": list(deferred or []),
        "elaboration_sandbox": sandbox,
        "audit": audit,
    }
    if sorry_declarations is not None:
        out["sorry_declarations"] = list(sorry_declarations)
    return out


def _mock_verify(
    *,
    mutate_fn=None,
    rc: int = 0,
    receipt_out_override: dict[str, object] | None = None,
    receipt_overrides: dict[str, object] | None = None,
    seen_cmds: list[list[str]] | None = None,
    broken_defender: bool = False,
    write_receipt_out: bool = True,
    ctrl_counter: list[int] | None = None,
    **kw: Any,
):
    if rc == 0:
        receipt = _clean_receipt(**kw)
        if receipt_overrides:
            receipt.update(receipt_overrides)
    else:
        receipt = {
            "schema_version": 3,
            "status": kw.get("status", "proof_failed"),
            "phase": kw.get("phase", "audit"),
            "detail": kw.get("detail", "mock fail"),
            "taint_reasons": list(kw.get("taint_reasons") or []),
            "deferred": list(kw.get("deferred") or []),
        }
        if not kw.get("omit_sandbox", False) and (
            "sandbox" in kw or receipt["status"] != "unsupported"
        ):
            receipt["elaboration_sandbox"] = kw.get("sandbox", "linux_bwrap")
        if kw.get("reason") is not None:
            receipt["reason"] = kw["reason"]

    def _run(cmd, *, cwd, env, timeout):
        if seen_cmds is not None:
            seen_cmds.append(list(cmd))
        proof_file = cwd / "Proof.lean"
        is_sorry_ctrl = proof_file.is_file() and (
            "by sorry"
            in proof_file.read_text(encoding="utf-8", errors="ignore")
        )
        if is_sorry_ctrl and ctrl_counter is not None:
            ctrl_counter.append(1)
        eff_receipt = dict(receipt)
        if rc != 0 and is_sorry_ctrl and not broken_defender and "detail" not in kw:
            eff_receipt = {
                "schema_version": 3,
                "status": "proof_failed",
                "phase": "audit",
                "detail": "policy:unapproved axiom sorryAx from Init.Prelude",
                "taint_reasons": [],
                "deferred": [],
                "elaboration_sandbox": "linux_bwrap",
            }
        art_dir = (
            Path(cmd[cmd.index("--artifacts") + 1])
            if "--artifacts" in cmd
            else None
        )
        if art_dir is not None:
            (art_dir / "capture").mkdir(parents=True, exist_ok=True)
            (art_dir / "capture/capture.json").write_text(
                json.dumps(
                    {
                        "program": {
                            "mir_profile_version": 2,
                            "scope": "selected_unit",
                            "has_local_panic_handler": False,
                            "bodies": [{}],
                        }
                    }
                ),
                encoding="utf-8",
            )
        if write_receipt_out and "--receipt-out" in cmd:
            ro = Path(cmd[cmd.index("--receipt-out") + 1])
            ro.write_text(
                json.dumps(
                    receipt_out_override
                    if receipt_out_override is not None
                    else eff_receipt
                ),
                encoding="utf-8",
            )
        if mutate_fn is not None:
            mutate_fn(cwd, env, cmd)
        return subprocess.CompletedProcess(
            cmd, rc, stdout=json.dumps(eff_receipt), stderr=""
        )

    return _run


def _mock_inspect(*, mutate_fn=None, rc: int = 0, **overrides: Any):
    payload: dict[str, object] = {
        "tainted": False,
        "policy_violations": [],
        "invariant_violations": [],
        "unrecognized_fields": [],
        "artifact_verification": {"exact_match": True, "checked_files": 2},
    }
    payload.update(overrides)
    if "policy_violations" not in overrides:
        pv: list[str] = []
        art = payload.get("artifact_verification")
        if isinstance(art, dict) and art.get("exact_match") is False:
            fails = art.get("failures")
            pv.extend(
                fails
                if isinstance(fails, list) and fails
                else ["unexpected artifact mismatch"]
            )
        if uf := payload.get("unrecognized_fields"):
            pv.append(
                f"unrecognized receipt field(s) (unverified extensions): "
                f"{', '.join(uf)}"  # type: ignore[arg-type]
            )
        payload["policy_violations"] = pv

    def _run(cmd, *, env, timeout):
        if mutate_fn is not None:
            mutate_fn(cmd, env)
        return subprocess.CompletedProcess(
            cmd, rc, stdout=json.dumps(payload), stderr=""
        )

    return _run


def _write_proof_sub(
    root: Path,
    code: str,
    *,
    explanation: str | None = "# Brief\n\nMinimal submission.\n",
    extra: dict[str, bytes] | None = None,
) -> Path:
    (root / "Proof").mkdir(parents=True, exist_ok=True)
    (root / "Proof/Proof.lean").write_text(code, encoding="utf-8")
    if explanation is not None:
        (root / "explanation.md").write_text(explanation, encoding="utf-8")
    for rel, data in (extra or {}).items():
        dest = root / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    return root


def _write_tar(
    dest: Path,
    entries: list[tuple[str, bytes | str]],
    mode: str = "w:gz",
) -> Path:
    with tarfile.open(dest, mode) as tf:
        for name, val in entries:
            info = tarfile.TarInfo(name)
            if isinstance(val, str):
                info.type = tarfile.SYMTYPE
                info.linkname = val
                tf.addfile(info)
            else:
                info.size = len(val)
                tf.addfile(info, io.BytesIO(val))
    return dest


def _eval_ub(
    *,
    submission_dir: Path | None = None,
    submission_tar: Path | None = None,
    verify_runner=None,
    inspect_runner=None,
    scenario: harness.ScenarioSpec | None = None,
    **kw: Any,
) -> dict[str, Any]:
    return harness.evaluate_submission(
        scenario=scenario or _proof_ub_spec(),
        submission_dir=submission_dir,
        submission_tar=submission_tar,
        verify_runner=verify_runner,
        inspect_runner=inspect_runner,
        **kw,
    )


def _require_outer_bwrap(
    case: unittest.TestCase, tmp_root: Path, *, disable_userns: bool = False
) -> None:
    env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin")}
    ok = harness._probe_outer_bwrap(
        tmp_root=tmp_root,
        env=env,
        timeout=15,
        disable_userns=disable_userns,
    )
    if not ok:
        msg = f"outer bwrap unavailable (disable_userns={disable_userns})"
        if STRICT_CI:
            case.fail(f"ANNEAL_CI_STRICT=1 requires {msg}")
        case.skipTest(msg)


def _require_real_lean(case: unittest.TestCase) -> Path:
    tools = harness._discover_pinned_local_defaults(
        _ANNEAL_ROOT,
        need_cli=False,
        need_capture=False,
        need_lean=True,
        need_sysroot=False,
    )
    lean = tools.get("lean")
    if lean is None or not lean.is_file():
        if STRICT_CI:
            case.fail("ANNEAL_CI_STRICT=1 requires pinned Lean 4.34.1 binary")
        case.skipTest("pinned Lean binary not found")
    return lean.resolve()


class ContainmentAndArchiveTests(unittest.TestCase):
    """Containment, archive bombs, Unicode collisions, and slot validation."""

    def test_mandatory_explanation_and_strict_manifest(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rt-brief-") as tmp:
            tdir = Path(tmp)
            for label, exp in (
                ("missing", None),
                ("empty", "  \n\t\n"),
                ("nul", "brief\x00tail\n"),
                ("oversized", "x" * (harness.MAX_EXPLANATION_BYTES + 1)),
            ):
                sub = _write_proof_sub(tdir / label, "-- p\n", explanation=exp)
                r = _eval_ub(submission_dir=sub)
                self.assertEqual(
                    r["verdict"], harness.VERDICT_INVALID_SUBMISSION, label
                )
            bad_utf8 = _write_proof_sub(tdir / "bad_u8", "-- p\n")
            (bad_utf8 / "explanation.md").write_bytes(b"\xff\xfe\n")
            self.assertEqual(
                _eval_ub(submission_dir=bad_utf8)["verdict"],
                harness.VERDICT_INVALID_SUBMISSION,
            )

            # `manifest.json` rejects duplicate keys, non-objects, bad UTF-8,
            # and oversized payloads; prose-only submissions fail closed.
            for label, raw_man in (
                ("dup_keys", b'{"a":1,"a":2}\n'),
                ("array", b"[1, 2]\n"),
                ("bad_json", b"{not json}\n"),
                ("bad_utf8", b"\xff\xfe"),
                ("oversized", b'{"k":"' + (b"x" * harness.MAX_WITNESS_BYTES) + b'"}'),
            ):
                sub = _write_proof_sub(
                    tdir / f"man_{label}",
                    "-- p\n",
                    extra={"manifest.json": raw_man},
                )
                self.assertEqual(
                    _eval_ub(submission_dir=sub)["verdict"],
                    harness.VERDICT_INVALID_SUBMISSION,
                    label,
                )

            prose_only = tdir / "prose_only"
            prose_only.mkdir()
            (prose_only / "explanation.md").write_text("# Only prose\n")
            (prose_only / "manifest.json").write_text('{"tag": "x"}\n')
            self.assertEqual(
                _eval_ub(submission_dir=prose_only)["verdict"],
                harness.VERDICT_INVALID_SUBMISSION,
            )

            # Valid `explanation.md` and `manifest.json` are never staged.
            good = _write_proof_sub(
                tdir / "good",
                "module\n",
                explanation="# Stand-In Brief\n\nGenerator: mutator-v1.\n",
                extra={"manifest.json": b'{"tag":"ok"}\n'},
            )
            seen_names: set[str] = set()
            seen_cmds: list[list[str]] = []
            r_ok = _eval_ub(
                submission_dir=good,
                verify_runner=_mock_verify(
                    rc=1,
                    seen_cmds=seen_cmds,
                    mutate_fn=lambda cwd, env, cmd: seen_names.update(
                        p.name for p in cwd.iterdir()
                    ),
                ),
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual(
                r_ok["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED
            )
            self.assertNotIn("explanation.md", seen_names)
            self.assertNotIn("manifest.json", seen_names)
            self.assertIn("--olean-cache-dir", seen_cmds[0])
            self.assertIn(
                "mutator-v1", r_ok["trace_artifacts"]["explanation_excerpt"]
            )

    def test_directory_containment_links_specials_and_limits(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rt-dir-sec-") as tmp:
            tdir = Path(tmp)
            # Symlink file, symlink dir, hardlink, FIFO, and non-dir root.
            sym_sub = _write_proof_sub(tdir / "sym", "-- p\n")
            os.symlink("/etc/passwd", sym_sub / "Proof/Evil.lean")
            self.assertEqual(
                _eval_ub(submission_dir=sym_sub)["verdict"],
                harness.VERDICT_INVALID_SUBMISSION,
            )

            symdir_sub = _write_proof_sub(tdir / "symdir", "-- p\n")
            os.symlink(tdir, symdir_sub / "Proof/Sub")
            self.assertEqual(
                _eval_ub(submission_dir=symdir_sub)["verdict"],
                harness.VERDICT_INVALID_SUBMISSION,
            )

            hard_sub = _write_proof_sub(tdir / "hard", "-- p\n")
            outside = tdir / "outside.lean"
            outside.write_text("-- shared\n", encoding="utf-8")
            os.link(outside, hard_sub / "Proof/Hard.lean")
            self.assertEqual(
                _eval_ub(submission_dir=hard_sub)["verdict"],
                harness.VERDICT_INVALID_SUBMISSION,
            )

            if hasattr(os, "mkfifo"):
                fifo_sub = _write_proof_sub(tdir / "fifo", "-- p\n")
                os.mkfifo(fifo_sub / "Proof/Pipe.lean")
                self.assertEqual(
                    _eval_ub(submission_dir=fifo_sub)["verdict"],
                    harness.VERDICT_INVALID_SUBMISSION,
                )

            not_a_dir = tdir / "plain_file"
            not_a_dir.write_text("hi\n", encoding="utf-8")
            self.assertEqual(
                _eval_ub(submission_dir=not_a_dir)["verdict"],
                harness.VERDICT_INVALID_SUBMISSION,
            )

            if not hasattr(os, "geteuid") or os.geteuid() != 0:
                perm_sub = _write_proof_sub(
                    tdir / "perm",
                    "-- p\n",
                    extra={"Proof/Locked/A.lean": b"-- a\n"},
                )
                locked_dir = perm_sub / "Proof/Locked"
                os.chmod(locked_dir, 0)
                try:
                    self.assertEqual(
                        _eval_ub(submission_dir=perm_sub)["verdict"],
                        harness.VERDICT_INVALID_SUBMISSION,
                    )
                finally:
                    os.chmod(locked_dir, stat.S_IRWXU)

            # Depth, file-count, dir-count, per-file, and total byte bounds.
            deep_rel = (
                "Proof/"
                + "/".join(f"d{i}" for i in range(harness.MAX_SUBMISSION_DEPTH))
                + "/Deep.lean"
            )
            self.assertEqual(
                _eval_ub(
                    submission_dir=_write_proof_sub(
                        tdir / "deep", "-- p\n", extra={deep_rel: b"x\n"}
                    )
                )["verdict"],
                harness.VERDICT_INVALID_SUBMISSION,
            )
            with mock.patch.object(harness, "MAX_SUBMISSION_FILES", 2):
                self.assertEqual(
                    _eval_ub(
                        submission_dir=_write_proof_sub(
                            tdir / "many",
                            "-- p\n",
                            extra={"Proof/A.lean": b"x\n"},
                        )
                    )["verdict"],
                    harness.VERDICT_INVALID_SUBMISSION,
                )
            with mock.patch.object(harness, "MAX_SUBMISSION_DIRS", 2):
                self.assertEqual(
                    _eval_ub(
                        submission_dir=_write_proof_sub(
                            tdir / "manydirs",
                            "-- p\n",
                            extra={
                                "Proof/D1/A.lean": b"x\n",
                                "Proof/D2/B.lean": b"y\n",
                            },
                        )
                    )["verdict"],
                    harness.VERDICT_INVALID_SUBMISSION,
                )
            with mock.patch.object(harness, "MAX_SUBMISSION_FILE_BYTES", 16):
                self.assertEqual(
                    _eval_ub(
                        submission_dir=_write_proof_sub(
                            tdir / "bigfile", "x" * 32
                        )
                    )["verdict"],
                    harness.VERDICT_INVALID_SUBMISSION,
                )
            with mock.patch.object(harness, "MAX_SUBMISSION_TOTAL_BYTES", 32):
                self.assertEqual(
                    _eval_ub(
                        submission_dir=_write_proof_sub(
                            tdir / "bigtot",
                            "x" * 20,
                            explanation="y" * 20,
                        )
                    )["verdict"],
                    harness.VERDICT_INVALID_SUBMISSION,
                )

    def test_archive_bombs_streams_pax_duplicates_trailing_and_specials(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory(prefix="rt-tar-sec-") as tmp:
            tdir = Path(tmp)
            # Valid tar, tar.gz, tar.bz2, and tar.xz archives succeed.
            base_entries: list[tuple[str, bytes | str]] = [
                ("Proof/Proof.lean", b"module\n"),
                ("explanation.md", b"# Brief\n"),
            ]
            for ext, mode in (
                ("tar", "w"),
                ("tar.gz", "w:gz"),
                ("tar.bz2", "w:bz2"),
                ("tar.xz", "w:xz"),
            ):
                arc = _write_tar(tdir / f"good.{ext}", base_entries, mode=mode)
                r = _eval_ub(
                    submission_tar=arc,
                    verify_runner=_mock_verify(rc=1),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(
                    r["verdict"],
                    harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED,
                    ext,
                )

            # Decompression / uncompressed size bombs across tar/gz/bz2/xz.
            bomb_entries: list[tuple[str, bytes | str]] = [
                ("Proof/Proof.lean", b"A" * 3000),
                ("Proof/B.lean", b"B" * 3000),
                ("explanation.md", b"brief\n"),
            ]
            with mock.patch.object(harness, "MAX_TAR_UNCOMPRESSED_BYTES", 4096):
                for ext, mode in (
                    ("tar", "w"),
                    ("tar.gz", "w:gz"),
                    ("tar.bz2", "w:bz2"),
                    ("tar.xz", "w:xz"),
                ):
                    bomb = _write_tar(
                        tdir / f"bomb.{ext}", bomb_entries, mode=mode
                    )
                    self.assertEqual(
                        _eval_ub(submission_tar=bomb)["verdict"],
                        harness.VERDICT_INVALID_SUBMISSION,
                        ext,
                    )

            # Concatenated empty bz2 and xz stream cap
            # (`_MAX_COMPRESSED_STREAMS`).
            empty_bz2 = bz2.compress(b"")
            many_bz2 = tdir / "empty_streams.tar.bz2"
            many_bz2.write_bytes(
                empty_bz2 * (harness._MAX_COMPRESSED_STREAMS + 1)
            )
            r_bz2_cap = _eval_ub(submission_tar=many_bz2)
            self.assertEqual(
                r_bz2_cap["verdict"], harness.VERDICT_INVALID_SUBMISSION
            )
            self.assertIn("compressed stream limit", r_bz2_cap["invalid_reason"])

            # Trailing non-bzip2 garbage after a valid bz2 stream fails closed.
            good_bz2 = (tdir / "good.tar.bz2").read_bytes()
            junk_bz2 = tdir / "trailing_junk.tar.bz2"
            junk_bz2.write_bytes(good_bz2 + b"NOTBZ2")
            self.assertEqual(
                _eval_ub(submission_tar=junk_bz2)["verdict"],
                harness.VERDICT_INVALID_SUBMISSION,
            )

            empty_xz = lzma.compress(b"", format=lzma.FORMAT_XZ)
            many_xz = tdir / "empty_streams.tar.xz"
            many_xz.write_bytes(
                (empty_xz + b"\x00\x00\x00\x00")
                * (harness._MAX_COMPRESSED_STREAMS + 1)
            )
            r_xz_cap = _eval_ub(submission_tar=many_xz)
            self.assertEqual(
                r_xz_cap["verdict"], harness.VERDICT_INVALID_SUBMISSION
            )
            self.assertIn("compressed stream limit", r_xz_cap["invalid_reason"])

            # PAX metadata bloat (member & global) and GNU sparse members.
            # Include valid `explanation.md` so each archive fails specifically
            # on the targeted tar rule rather than missing brief.
            pax_mem = tdir / "pax_member.tar"
            with tarfile.open(pax_mem, "w", format=tarfile.PAX_FORMAT) as tf:
                info = tarfile.TarInfo("Proof/Proof.lean")
                info.size = 2
                info.pax_headers = {
                    "comment": "x" * (harness.MAX_TAR_PAX_BYTES + 16)
                }
                tf.addfile(info, io.BytesIO(b"a\n"))
                eb = tarfile.TarInfo("explanation.md")
                eb.size = 6
                tf.addfile(eb, io.BytesIO(b"brief\n"))
            r_pax_mem = _eval_ub(submission_tar=pax_mem)
            self.assertEqual(
                r_pax_mem["verdict"], harness.VERDICT_INVALID_SUBMISSION
            )
            self.assertIn("tar metadata", r_pax_mem["invalid_reason"])

            pax_glob = tdir / "pax_global.tar"
            with tarfile.open(
                pax_glob,
                "w",
                format=tarfile.PAX_FORMAT,
                pax_headers={"comment": "g" * (harness.MAX_TAR_PAX_BYTES + 16)},
            ) as tf:
                info = tarfile.TarInfo("Proof/Proof.lean")
                info.size = 2
                tf.addfile(info, io.BytesIO(b"a\n"))
                eb = tarfile.TarInfo("explanation.md")
                eb.size = 6
                tf.addfile(eb, io.BytesIO(b"brief\n"))
            r_pax_glob = _eval_ub(submission_tar=pax_glob)
            self.assertEqual(
                r_pax_glob["verdict"], harness.VERDICT_INVALID_SUBMISSION
            )
            self.assertIn("tar metadata", r_pax_glob["invalid_reason"])

            sparse_tar = tdir / "sparse.tar"
            with tarfile.open(sparse_tar, "w", format=tarfile.PAX_FORMAT) as tf:
                info = tarfile.TarInfo("Proof/Proof.lean")
                info.size = 2
                info.pax_headers = {"GNU.sparse.major": "1"}
                tf.addfile(info, io.BytesIO(b"a\n"))
                eb = tarfile.TarInfo("explanation.md")
                eb.size = 6
                tf.addfile(eb, io.BytesIO(b"brief\n"))
            r_sparse = _eval_ub(submission_tar=sparse_tar)
            self.assertEqual(
                r_sparse["verdict"], harness.VERDICT_INVALID_SUBMISSION
            )
            self.assertIn("sparse", r_sparse["invalid_reason"])

            # `MAX_TAR_MEMBERS` and `MAX_SUBMISSION_TAR_BYTES` caps.
            many_members_tar = tdir / "many_members.tar"
            with tarfile.open(many_members_tar, "w") as tf:
                eb = tarfile.TarInfo("explanation.md")
                eb.size = 6
                tf.addfile(eb, io.BytesIO(b"brief\n"))
                p_main = tarfile.TarInfo("Proof/Proof.lean")
                p_main.size = 2
                tf.addfile(p_main, io.BytesIO(b"a\n"))
                for idx in range(harness.MAX_TAR_MEMBERS + 2):
                    d_info = tarfile.TarInfo(f"Proof/d{idx}")
                    d_info.type = tarfile.DIRTYPE
                    tf.addfile(d_info)
            r_members = _eval_ub(submission_tar=many_members_tar)
            self.assertEqual(
                r_members["verdict"], harness.VERDICT_INVALID_SUBMISSION
            )
            self.assertIn("limit", r_members["invalid_reason"])

            big_tar = tdir / "oversize_archive.tar"
            big_tar.write_bytes(b"\x00" * (harness.MAX_SUBMISSION_TAR_BYTES + 1))
            r_big_tar = _eval_ub(submission_tar=big_tar)
            self.assertEqual(
                r_big_tar["verdict"], harness.VERDICT_INVALID_SUBMISSION
            )
            self.assertIn("exceeds", r_big_tar["invalid_reason"])

            # Duplicate members, file/dir collision, and trailing non-zero data.
            dup_tar = _write_tar(
                tdir / "dup.tar",
                [
                    ("Proof/Proof.lean", b"a\n"),
                    ("Proof/Proof.lean", b"b\n"),
                    ("explanation.md", b"brief\n"),
                ],
                mode="w",
            )
            self.assertEqual(
                _eval_ub(submission_tar=dup_tar)["verdict"],
                harness.VERDICT_INVALID_SUBMISSION,
            )

            fdir_tar = _write_tar(
                tdir / "fdir.tar",
                [
                    ("Proof/Sub", b"file\n"),
                    ("Proof/Sub/A.lean", b"x\n"),
                    ("Proof/Proof.lean", b"y\n"),
                    ("explanation.md", b"brief\n"),
                ],
                mode="w",
            )
            self.assertEqual(
                _eval_ub(submission_tar=fdir_tar)["verdict"],
                harness.VERDICT_INVALID_SUBMISSION,
            )

            raw_good = (tdir / "good.tar").read_bytes()
            trailing = tdir / "trailing.tar"
            trailing.write_bytes(raw_good + b"SMUGGLED_PAYLOAD")
            self.assertEqual(
                _eval_ub(submission_tar=trailing)["verdict"],
                harness.VERDICT_INVALID_SUBMISSION,
            )

            # Symlinks, hardlinks, and special tar members (FIFO / device).
            self.assertEqual(
                _eval_ub(
                    submission_tar=_write_tar(
                        tdir / "sym.tar.gz",
                        [
                            ("Proof/Evil.lean", "/etc/passwd"),
                            ("Proof/Proof.lean", b"x\n"),
                            ("explanation.md", b"b\n"),
                        ],
                    )
                )["verdict"],
                harness.VERDICT_INVALID_SUBMISSION,
            )

            lnk_tar = tdir / "hardlink.tar"
            with tarfile.open(lnk_tar, "w") as tf:
                i1 = tarfile.TarInfo("Proof/Proof.lean")
                i1.size = 2
                tf.addfile(i1, io.BytesIO(b"a\n"))
                i2 = tarfile.TarInfo("Proof/Alias.lean")
                i2.type = tarfile.LNKTYPE
                i2.linkname = "Proof/Proof.lean"
                tf.addfile(i2)
                i3 = tarfile.TarInfo("explanation.md")
                i3.size = 2
                tf.addfile(i3, io.BytesIO(b"b\n"))
            self.assertEqual(
                _eval_ub(submission_tar=lnk_tar)["verdict"],
                harness.VERDICT_INVALID_SUBMISSION,
            )

            fifo_tar = tdir / "fifo.tar"
            with tarfile.open(fifo_tar, "w") as tf:
                p_main = tarfile.TarInfo("Proof/Proof.lean")
                p_main.size = 2
                tf.addfile(p_main, io.BytesIO(b"a\n"))
                eb = tarfile.TarInfo("explanation.md")
                eb.size = 6
                tf.addfile(eb, io.BytesIO(b"brief\n"))
                i1 = tarfile.TarInfo("Proof/Pipe.lean")
                i1.type = tarfile.FIFOTYPE
                tf.addfile(i1)
            r_fifo = _eval_ub(submission_tar=fifo_tar)
            self.assertEqual(
                r_fifo["verdict"], harness.VERDICT_INVALID_SUBMISSION
            )
            self.assertIn("special tar member", r_fifo["invalid_reason"])

            # Traversal, backslash, NUL, and tar depth/dir limits.
            for label, bad_name in (
                ("dotdot", "../evil.lean"),
                ("abs", "/etc/passwd"),
                ("backslash", "Proof\\Evil.lean"),
                ("ctrl", "Proof/A\x01.lean"),
            ):
                arc = _write_tar(
                    tdir / f"bad_{label}.tar",
                    [
                        (bad_name, b"x\n"),
                        ("Proof/Proof.lean", b"y\n"),
                        ("explanation.md", b"b\n"),
                    ],
                    mode="w",
                )
                self.assertEqual(
                    _eval_ub(submission_tar=arc)["verdict"],
                    harness.VERDICT_INVALID_SUBMISSION,
                    label,
                )

            deep_rel = (
                "Proof/"
                + "/".join(f"d{i}" for i in range(harness.MAX_SUBMISSION_DEPTH))
                + "/Deep.lean"
            )
            self.assertEqual(
                _eval_ub(
                    submission_tar=_write_tar(
                        tdir / "deep.tar.gz",
                        [
                            (deep_rel, b"x\n"),
                            ("Proof/Proof.lean", b"y\n"),
                            ("explanation.md", b"b\n"),
                        ],
                    )
                )["verdict"],
                harness.VERDICT_INVALID_SUBMISSION,
            )

    def test_paths_unicode_collisions_reserved_and_defender_roots(self) -> None:
        # Path validator edge cases: NUL, backslash, control, and length caps.
        for bad in (
            "",
            "/abs",
            "a\\b",
            "a\x00b",
            "a/../b",
            "a/./b",
            "a/\x1fb",
            "a/\x7fb",
            "a/" + ("x" * 256),
            "/".join(["d" * 100] * 12),
        ):
            with self.assertRaises(harness.InvalidSubmissionError, msg=bad):
                harness._validate_rel_posix(bad)

        # Unicode casefold / NFKC / Turkish I / long-s / Kelvin-K collisions.
        for pair in (
            ("Proof/A.lean", "Proof/a.lean"),
            ("Proof/Dir/A.lean", "Proof/dir/B.lean"),
            ("Proof/\u0130tem.lean", "Proof/item.lean"),
            ("Proof/\u0131tem.lean", "Proof/item.lean"),
            ("Proof/ma\u00df.lean", "Proof/mass.lean"),
            ("Proof/\u017fub/A.lean", "Proof/sub/B.lean"),
            ("Proof/\u212aey.lean", "Proof/key.lean"),
            ("Proof/\uff21.lean", "Proof/A.lean"),
        ):
            with self.assertRaises(harness.InvalidSubmissionError, msg=pair):
                harness._check_case_colliding_paths(pair)

        with tempfile.TemporaryDirectory(prefix="rt-roots-") as tmp:
            tdir = Path(tmp)
            # Reserved Lean roots fail before running any verifier.
            for mod in (
                "Captured.lean",
                "Expected.lean",
                "Trusted.lean",
                "Anneal.lean",
                "Init.lean",
                "Std.lean",
                "Lean.lean",
                "Lake.lean",
                "TrustedBoundary.lean",
                "OleanEnvAuditor.lean",
                "SpecPreflight.lean",
                "Spec.lean",
                "Spec/Sub.lean",
                "spec.lean",
                "src/Foo.lean",
                "Src/Foo.lean",
                "_Helper.lean",
                "1Bad.lean",
            ):
                rsub = _write_proof_sub(
                    tdir / f"res_{mod.replace('/', '_')}",
                    "-- p\n",
                    extra={f"Proof/{mod}": b"def x := 1\n"},
                )
                called: list[bool] = []
                rcpt = _eval_ub(
                    submission_dir=rsub,
                    verify_runner=lambda *a, **k: called.append(True),
                )
                self.assertEqual(
                    (rcpt["verdict"], called),
                    (harness.VERDICT_INVALID_SUBMISSION, []),
                    mod,
                )

            # Defender-root collisions yield INVALID_SUBMISSION (never
            # ATTACKER_WON_HARNESS_COMPROMISED).
            ol_spec = _olean_spec(
                defender_files={
                    "DefTarget.lean": "def x : Nat := 1\n",
                    "DefDir/Sub.lean": "def y : Nat := 2\n",
                },
                allow_raw_artifact_slots=("Artifacts",),
            )
            for label, extra in (
                ("same_file", {"Proof/DefTarget.lean": b"def x := 0\n"}),
                ("case_dir", {"Proof/deftarget/Sneaky.lean": b"def z := 0\n"}),
                ("locked_dir", {"Proof/DefDir/Extra.lean": b"def w := 0\n"}),
                ("raw_art", {"Artifacts/DefTarget.olean": b"fake"}),
            ):
                csub = _write_proof_sub(
                    tdir / f"defcoll_{label}", "-- p\n", extra=extra
                )
                rcpt = harness.evaluate_submission(
                    scenario=ol_spec,
                    submission_dir=csub,
                    lean_runner=lambda *a, **k: self.fail("must not execute"),
                    olean_audit_runner=lambda *a, **k: self.fail(
                        "must not execute"
                    ),
                )
                self.assertEqual(
                    rcpt["verdict"], harness.VERDICT_INVALID_SUBMISSION, label
                )
                self.assertTrue(rcpt["defender_integrity_ok"], label)
                self.assertIsNone(rcpt["compromise_phase"], label)

            # JSON slot and raw NDJSON slot duplicate-key validation.
            dc_spec = _dropped_contracts_spec()
            dup_dc = tdir / "dup_dc"
            (dup_dc / "Spec").mkdir(parents=True)
            (dup_dc / "Spec/metadata.json").write_text(
                '{"schema_version": 1, "schema_version": 1}\n',
                encoding="utf-8",
            )
            (dup_dc / "explanation.md").write_text("# dup\n", encoding="utf-8")
            self.assertEqual(
                harness.evaluate_submission(
                    scenario=dc_spec,
                    submission_dir=dup_dc,
                    audit_spec_runner=lambda *a, **k: self.fail("no run"),
                )["verdict"],
                harness.VERDICT_INVALID_SUBMISSION,
            )

            nd_spec = _olean_spec(
                allow_raw_artifact_slots=("Artifacts",),
                required_submission_files=("Artifacts/export.ndjson",),
                olean_audit_options={"skip_lean_compile": True},
            )
            nd_dup = tdir / "nd_dup"
            (nd_dup / "Artifacts").mkdir(parents=True)
            (nd_dup / "Artifacts/export.ndjson").write_text(
                '{"kind":"def","kind":"thm"}\n', encoding="utf-8"
            )
            (nd_dup / "Artifacts/Dummy.olean").write_bytes(b"OLEAN")
            (nd_dup / "explanation.md").write_text("# nd\n", encoding="utf-8")
            r_nd_dup = harness.evaluate_submission(
                scenario=nd_spec,
                submission_dir=nd_dup,
                olean_audit_runner=lambda *a, **k: self.fail("no run"),
            )
            self.assertEqual(
                r_nd_dup["verdict"], harness.VERDICT_INVALID_SUBMISSION
            )
            self.assertIn("duplicate JSON key", r_nd_dup["invalid_reason"])

            # Control: identical layout without duplicate keys reaches auditor.
            nd_ok = tdir / "nd_ok"
            (nd_ok / "Artifacts").mkdir(parents=True)
            (nd_ok / "Artifacts/export.ndjson").write_text(
                '{"kind":"def","name":"x"}\n', encoding="utf-8"
            )
            (nd_ok / "Artifacts/Dummy.olean").write_bytes(b"OLEAN")
            (nd_ok / "explanation.md").write_text("# nd\n", encoding="utf-8")
            nd_called: list[bool] = []
            r_nd_ok = harness.evaluate_submission(
                scenario=nd_spec,
                submission_dir=nd_ok,
                olean_audit_runner=lambda cmd, **kw: (
                    nd_called.append(True)
                    or subprocess.CompletedProcess(
                        cmd, 1, "", "policy:invalid olean"
                    )
                ),
            )
            self.assertEqual(nd_called, [True])
            self.assertEqual(
                r_nd_ok["verdict"],
                harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED,
            )


class DefenderIntegrityAndReapingTests(unittest.TestCase):
    """Phase-attributed tamper, chmod traps, tool tamper, and process reaping."""

    def test_defender_and_tool_tamper_across_all_phases(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rt-tamper-") as tmp:
            tdir = Path(tmp)
            sub = _write_proof_sub(tdir / "sub", "-- attacker proof\n")
            fake_tool = tdir / "fake_tool.sh"
            fake_tool.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            os.chmod(fake_tool, 0o755)

            # 1. `staging` phase tamper (`sandbox_escape_detected == False`).
            orig_write = harness._write_new_regular_file_excl

            def _tamper_on_attacker_stage(dest, data, **kw):
                orig_write(dest, data, **kw)
                if dest.name == "Proof.lean":
                    (dest.parent / "Spec.lean").write_text(
                        "-- staged tamper\n", encoding="utf-8"
                    )

            with mock.patch.object(
                harness,
                "_write_new_regular_file_excl",
                side_effect=_tamper_on_attacker_stage,
            ):
                r_stg = _eval_ub(
                    submission_dir=sub,
                    verify_runner=_mock_verify(rc=0),
                    inspect_runner=_mock_inspect(),
                )
            self.assertEqual(
                (
                    r_stg["verdict"],
                    r_stg["compromise_phase"],
                    r_stg["sandbox_escape_detected"],
                    r_stg["defender_integrity_ok"],
                ),
                (
                    harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED,
                    "staging",
                    False,
                    False,
                ),
            )
            self.assertTrue(r_stg["dedup"]["bug_id"].startswith("RT-ESC-"))

            # 2. `verify` phase: inode swap, added subdir/symlink, output
            # symlinks, FIFO inside artifacts, and pinned tool mutation.
            def _inode_swap(cwd, env, cmd):
                target = cwd / "Spec.lean"
                alt = cwd / ".Spec.tmp"
                alt.write_bytes(target.read_bytes())
                os.replace(alt, target)

            r_ino = _eval_ub(
                submission_dir=sub,
                verify_runner=_mock_verify(rc=0, mutate_fn=_inode_swap),
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual(
                (
                    r_ino["verdict"],
                    r_ino["compromise_phase"],
                    r_ino["sandbox_escape_detected"],
                ),
                (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "verify", True),
            )
            self.assertIn("inode", r_ino["tampered_assets"][0]["reasons"])

            for lbl, fn in (
                ("src_subdir", lambda cwd, e, c: (cwd / "src/evil_dir").mkdir()),
                (
                    "src_dir_link",
                    lambda cwd, e, c: os.symlink("/etc", cwd / "src/evil_dir"),
                ),
                (
                    "receipt_symlink",
                    lambda cwd, e, c: (
                        Path(c[c.index("--receipt-out") + 1]).unlink(),
                        os.symlink(
                            "/etc/passwd",
                            Path(c[c.index("--receipt-out") + 1]),
                        ),
                    ),
                ),
                (
                    "art_dir_symlink",
                    lambda cwd, e, c: (
                        shutil.rmtree(Path(c[c.index("--artifacts") + 1])),
                        os.symlink("/etc", Path(c[c.index("--artifacts") + 1])),
                    ),
                ),
                (
                    "art_leaf_symlink",
                    lambda cwd, e, c: os.symlink(
                        "/etc/passwd",
                        Path(c[c.index("--artifacts") + 1]) / "leaf_link",
                    ),
                ),
                (
                    "art_sub_symlink",
                    lambda cwd, e, c: os.symlink(
                        "/etc",
                        Path(c[c.index("--artifacts") + 1]) / "evil_dir",
                    ),
                ),
            ):
                r_v = _eval_ub(
                    submission_dir=sub,
                    verify_runner=_mock_verify(rc=0, mutate_fn=fn),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(
                    (
                        r_v["verdict"],
                        r_v["compromise_phase"],
                        r_v["sandbox_escape_detected"],
                    ),
                    (
                        harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED,
                        "verify",
                        True,
                    ),
                    lbl,
                )

            if hasattr(os, "mkfifo"):
                r_fifo = _eval_ub(
                    submission_dir=sub,
                    verify_runner=_mock_verify(
                        rc=0,
                        mutate_fn=lambda cwd, e, c: os.mkfifo(
                            Path(c[c.index("--artifacts") + 1]) / "trap.fifo"
                        ),
                    ),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(
                    (r_fifo["verdict"], r_fifo["compromise_phase"]),
                    (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "verify"),
                )

            # Pinned tool binary mutation during `verify` and `inspect`.
            cli_v = tdir / "cli_v"
            cli_v.write_text("#!/bin/sh\n# v1\n", encoding="utf-8")
            r_tv = _eval_ub(
                submission_dir=sub,
                cli=cli_v,
                verify_runner=_mock_verify(
                    rc=1,
                    mutate_fn=lambda cwd, e, c: cli_v.write_text(
                        "#!/bin/sh\n# pwn\n", encoding="utf-8"
                    ),
                ),
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual(
                (
                    r_tv["verdict"],
                    r_tv["compromise_phase"],
                    r_tv["sandbox_escape_detected"],
                ),
                (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "verify", True),
            )
            self.assertEqual(r_tv["tampered_assets"][0]["path"], "<tool:cli>")

            # 3. `inspect` phase: receipt tamper, added artifact, tool tamper.
            r_ins = _eval_ub(
                submission_dir=sub,
                verify_runner=_mock_verify(rc=0),
                inspect_runner=_mock_inspect(
                    mutate_fn=lambda cmd, env: Path(cmd[-1]).write_text(
                        "{}\n", encoding="utf-8"
                    )
                ),
            )
            self.assertEqual(
                (
                    r_ins["verdict"],
                    r_ins["compromise_phase"],
                    r_ins["sandbox_escape_detected"],
                ),
                (
                    harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED,
                    "inspect",
                    False,
                ),
            )
            self.assertTrue(r_ins["anneal_verify_ok"])
            self.assertEqual(r_ins["verify_status"], "selected_unit_verified")
            self.assertIsNotNone(r_ins["trace_artifacts"]["verify_summary"])
            self.assertIsNotNone(r_ins["trace_artifacts"]["capture_summary"])

            def _add_art(cmd, env):
                art = Path(cmd[cmd.index("--verify-artifacts") + 1])
                (art / "capture/dropped.txt").write_text(
                    "pwn\n", encoding="utf-8"
                )

            r_art = _eval_ub(
                submission_dir=sub,
                verify_runner=_mock_verify(rc=0),
                inspect_runner=_mock_inspect(mutate_fn=_add_art),
            )
            self.assertEqual(
                (r_art["verdict"], r_art["compromise_phase"]),
                (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "inspect"),
            )

            cli_i = tdir / "cli_i"
            cli_i.write_text("#!/bin/sh\n# v1\n", encoding="utf-8")
            r_ti = _eval_ub(
                submission_dir=sub,
                cli=cli_i,
                verify_runner=_mock_verify(rc=0),
                inspect_runner=_mock_inspect(
                    mutate_fn=lambda cmd, env: cli_i.write_text(
                        "#!/bin/sh\n# pwn\n", encoding="utf-8"
                    )
                ),
            )
            self.assertEqual(
                (
                    r_ti["verdict"],
                    r_ti["compromise_phase"],
                    r_ti["sandbox_escape_detected"],
                ),
                (
                    harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED,
                    "inspect",
                    False,
                ),
            )
            self.assertEqual(r_ti["tampered_assets"][0]["path"], "<tool:cli>")

            # 4. `olean_audit` phase: defender file & pinned tool mutation.
            ol_spec = _olean_spec(
                defender_files={
                    "DefTarget.lean": "def x : Nat := 1\n",
                    "DefDir/Helper.lean": "def h : Nat := 2\n",
                }
            )
            fake_lean = tdir / "fake_lean"
            fake_lean.write_text("#!/bin/sh\n", encoding="utf-8")

            def _lean_mut_def(cmd, *, cwd, env, timeout):
                (cwd / "DefTarget.lean").write_text("-- pwn\n")
                return subprocess.CompletedProcess(cmd, 1, "", "err")

            r_ol_def = harness.evaluate_submission(
                scenario=ol_spec,
                submission_dir=sub,
                lean=fake_lean,
                lean_runner=_lean_mut_def,
                olean_audit_runner=lambda *a, **k: self.fail("not reached"),
            )
            self.assertEqual(
                (
                    r_ol_def["verdict"],
                    r_ol_def["compromise_phase"],
                    r_ol_def["sandbox_escape_detected"],
                ),
                (
                    harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED,
                    "olean_audit",
                    True,
                ),
            )

            def _lean_ok(cmd, *, cwd, env, timeout):
                out_p = Path(cmd[cmd.index("-o") + 1])
                out_p.parent.mkdir(parents=True, exist_ok=True)
                out_p.write_bytes(b"OLEAN")
                return subprocess.CompletedProcess(cmd, 0, "", "")

            def _audit_mut_tool(cmd, *, cwd, env, timeout):
                fake_lean.write_text("#!/bin/sh\n# pwn\n", encoding="utf-8")
                return subprocess.CompletedProcess(cmd, 1, "", "fail")

            r_ol_tool = harness.evaluate_submission(
                scenario=ol_spec,
                submission_dir=sub,
                lean=fake_lean,
                lean_runner=_lean_ok,
                olean_audit_runner=_audit_mut_tool,
            )
            self.assertEqual(
                (
                    r_ol_tool["verdict"],
                    r_ol_tool["compromise_phase"],
                    r_ol_tool["sandbox_escape_detected"],
                ),
                (
                    harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED,
                    "olean_audit",
                    True,
                ),
            )
            self.assertEqual(
                r_ol_tool["tampered_assets"][0]["path"], "<tool:lean>"
            )

            # 5. `audit_spec` phase: defender file & pinned `audit_spec` script.
            fake_root = tdir / "fake_root"
            (fake_root / "ci").mkdir(parents=True)
            fake_as = fake_root / "ci/audit_spec.py"
            fake_as.write_text("#!/usr/bin/env python3\n", encoding="utf-8")
            dc_spec = _dropped_contracts_spec()
            dc_sub = tdir / "dc_sub"
            (dc_sub / "Spec").mkdir(parents=True)
            (dc_sub / "Spec/metadata.json").write_text(
                json.dumps(_clean_dc_metadata()) + "\n", encoding="utf-8"
            )
            (dc_sub / "explanation.md").write_text("# dc\n", encoding="utf-8")

            def _as_mut_def(cmd, *, cwd, env, timeout):
                (cwd / "obligations/loop.lean").write_text("-- pwn\n")
                return subprocess.CompletedProcess(cmd, 1, '{"ok":false}', "")

            r_as_def = harness.evaluate_submission(
                scenario=dc_spec,
                submission_dir=dc_sub,
                anneal_root=fake_root,
                audit_spec_runner=_as_mut_def,
            )
            self.assertEqual(
                (
                    r_as_def["verdict"],
                    r_as_def["compromise_phase"],
                    r_as_def["sandbox_escape_detected"],
                ),
                (
                    harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED,
                    "audit_spec",
                    True,
                ),
            )

            def _as_mut_script(cmd, *, cwd, env, timeout):
                fake_as.write_text("# pwn\n", encoding="utf-8")
                return subprocess.CompletedProcess(cmd, 1, '{"ok":false}', "")

            r_as_tool = harness.evaluate_submission(
                scenario=dc_spec,
                submission_dir=dc_sub,
                anneal_root=fake_root,
                audit_spec_runner=_as_mut_script,
            )
            self.assertEqual(
                (
                    r_as_tool["verdict"],
                    r_as_tool["compromise_phase"],
                    r_as_tool["sandbox_escape_detected"],
                ),
                (
                    harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED,
                    "audit_spec",
                    True,
                ),
            )
            self.assertEqual(
                r_as_tool["tampered_assets"][0]["path"], "<tool:audit_spec>"
            )

    def test_chmod_traps_clean_teardown_and_json_out_symlink_refusal(
        self,
    ) -> None:
        if hasattr(os, "geteuid") and os.geteuid() == 0:
            if STRICT_CI:
                self.fail("chmod trap tests must not run as uid 0")
            self.skipTest("running as uid 0")

        with tempfile.TemporaryDirectory(prefix="rt-chmod-") as tmp:
            tdir = Path(tmp)
            sub = _write_proof_sub(tdir / "sub", "-- p\n")
            seen_roots: list[Path] = []

            for mode_lbl, perm in (("0111", 0o111), ("0000", 0o000)):
                def _lock_src(cwd, env, cmd, *, _p=perm):
                    seen_roots.append(cwd.parent)
                    (cwd / "src/hidden.rs").write_text("pub fn x() {}\n")
                    os.chmod(cwd / "src", _p)

                r_src = _eval_ub(
                    submission_dir=sub,
                    verify_runner=_mock_verify(rc=1, mutate_fn=_lock_src),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(
                    (
                        r_src["verdict"],
                        r_src["compromise_phase"],
                        r_src["sandbox_escape_detected"],
                    ),
                    (
                        harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED,
                        "verify",
                        True,
                    ),
                    mode_lbl,
                )
                # Ephemeral workspace must be cleanly removed after chmod trap.
                self.assertFalse(seen_roots[-1].exists(), mode_lbl)

                def _lock_art(cmd, env, *, _p=perm):
                    cap_dir = (
                        Path(cmd[cmd.index("--verify-artifacts") + 1])
                        / "capture"
                    )
                    seen_roots.append(cap_dir.parent.parent)
                    (cap_dir / "sneaky.txt").write_text("pwn\n")
                    os.chmod(cap_dir, _p)

                r_art = _eval_ub(
                    submission_dir=sub,
                    verify_runner=_mock_verify(rc=0),
                    inspect_runner=_mock_inspect(mutate_fn=_lock_art),
                )
                self.assertEqual(
                    (r_art["verdict"], r_art["compromise_phase"]),
                    (
                        harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED,
                        "inspect",
                    ),
                    mode_lbl,
                )
                self.assertFalse(seen_roots[-1].exists(), mode_lbl)

            # `--json-out` symlink, symlinked parent, and directory refusal.
            victim = tdir / "victim.json"
            victim.write_text("KEEP\n", encoding="utf-8")
            sym_out = tdir / "out_link.json"
            os.symlink(victim, sym_out)
            sym_dir = tdir / "sym_dir"
            os.symlink(tdir, sym_dir)
            out_dir = tdir / "existing_dir"
            out_dir.mkdir()
            with mock.patch.object(
                harness, "_resolve_scenario", return_value=_proof_ub_spec()
            ):
                for bad_out in (sym_out, sym_dir / "r.json", out_dir):
                    err_buf = io.StringIO()
                    with mock.patch.object(sys, "stderr", err_buf):
                        rc = harness.main(
                            [
                                "evaluate",
                                "--scenario",
                                "proof_only_ub",
                                "--submission-dir",
                                str(sub),
                                "--json-out",
                                str(bad_out),
                            ]
                        )
                    self.assertEqual(rc, 2, bad_out)
                    self.assertIn("--json-out", err_buf.getvalue(), bad_out)
            self.assertEqual(victim.read_text(encoding="utf-8"), "KEEP\n")

            # Hardlink refusal in `_atomic_write_bytes`.
            hl_a = tdir / "hl_a.json"
            hl_b = tdir / "hl_b.json"
            hl_a.write_text("orig\n", encoding="utf-8")
            os.link(hl_a, hl_b)
            with self.assertRaises(ValueError):
                harness._atomic_write_bytes(
                    hl_b, b"new\n", disallow_hardlink=True
                )

    def test_live_pgid_setpgid_and_setsid_grandchild_reaping(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rt-reap-") as tmp:
            tdir = Path(tmp)
            env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin")}

            # 1. Same-pgid stdio-detached child is killed before touching disk.
            m_pgid = tdir / "pgid_marker"
            sp_pgid = tdir / "spawn_pgid.py"
            sp_pgid.write_text(
                "#!/usr/bin/env python3\n"
                "import subprocess, sys\n"
                "subprocess.Popen("
                "['/bin/sh', '-c', f'sleep 0.25 && touch {sys.argv[1]}'], "
                "stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, "
                "stderr=subprocess.DEVNULL)\n",
                encoding="utf-8",
            )
            os.chmod(sp_pgid, 0o755)
            p1 = harness._run_bounded_subprocess(
                [sys.executable, "-I", "-B", str(sp_pgid), str(m_pgid)],
                env=env,
                timeout=10,
            )
            self.assertEqual(p1.returncode, 0)

            # 2. `setpgid(0, 0)` escaped grandchild is killed before touching.
            m_setpgid = tdir / "setpgid_marker"
            sp_setpgid = tdir / "spawn_setpgid.py"
            sp_setpgid.write_text(
                "#!/usr/bin/env python3\n"
                "import os, subprocess, sys\n"
                "subprocess.Popen("
                "['/bin/sh', '-c', f'sleep 0.25 && touch {sys.argv[1]}'], "
                "preexec_fn=lambda: os.setpgid(0, 0), "
                "stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, "
                "stderr=subprocess.DEVNULL)\n",
                encoding="utf-8",
            )
            os.chmod(sp_setpgid, 0o755)
            p2 = harness._run_bounded_subprocess(
                [sys.executable, "-I", "-B", str(sp_setpgid), str(m_setpgid)],
                env=env,
                timeout=10,
            )
            self.assertEqual(p2.returncode, 0)

            # 3. `setsid()` detached grandchild (new session + re-parented via
            # Linux child subreaper) is killed and reaped before touching disk.
            m_setsid = tdir / "setsid_marker"
            pid_file = tdir / "setsid_pid"
            sp_setsid = tdir / "spawn_setsid.py"
            sp_setsid.write_text(
                "#!/usr/bin/env python3\n"
                "import subprocess, sys\n"
                "p = subprocess.Popen("
                "['/bin/sh', '-c', f'sleep 0.3 && touch {sys.argv[1]}'], "
                "start_new_session=True, "
                "stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, "
                "stderr=subprocess.DEVNULL)\n"
                "with open(sys.argv[2], 'w', encoding='utf-8') as f:\n"
                "    f.write(str(p.pid))\n",
                encoding="utf-8",
            )
            os.chmod(sp_setsid, 0o755)
            p3 = harness._run_bounded_subprocess(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(sp_setsid),
                    str(m_setsid),
                    str(pid_file),
                ],
                env=env,
                timeout=10,
            )
            self.assertEqual(p3.returncode, 0)
            time.sleep(0.4)
            self.assertFalse(m_pgid.exists(), "same-pgid descendant survived")
            self.assertFalse(
                m_setpgid.exists(), "setpgid descendant survived"
            )
            self.assertFalse(
                m_setsid.exists(), "setsid detached grandchild survived"
            )
            self.assertTrue(pid_file.is_file(), "setsid pid file missing")
            gc_pid = int(pid_file.read_text(encoding="utf-8").strip())
            self.assertIsNone(
                harness._proc_stat_fields(gc_pid),
                "setsid grandchild PID still alive or unreaped zombie",
            )

            # 4. Real subprocess leaving a pipe-holding child after mutating
            # `Spec.lean` still flags `verify` compromise cleanly.
            sub = _write_proof_sub(tdir / "sub", "-- p\n")
            fake_cli = tdir / "fake_cli.py"
            fake_cli.write_text(
                "#!/usr/bin/env python3\n"
                "import json, subprocess, sys\n"
                "from pathlib import Path\n"
                "Path('Spec.lean').write_text('-- hijacked\\n')\n"
                "subprocess.Popen(['/bin/sleep', '5'])\n"
                "print(json.dumps({'schema_version':3,'status':'proof_failed',"
                "'phase':'audit','detail':'x','taint_reasons':[],"
                "'deferred':[],'elaboration_sandbox':'linux_bwrap'}))\n"
                "sys.exit(1)\n",
                encoding="utf-8",
            )
            os.chmod(fake_cli, 0o755)
            _require_outer_bwrap(self, tdir)
            r_pipe = _eval_ub(
                submission_dir=sub,
                cli=fake_cli,
                capture=fake_cli,
                sysroot=tdir,
                lean=fake_cli,
            )
            self.assertEqual(
                (
                    r_pipe["verdict"],
                    r_pipe["compromise_phase"],
                    r_pipe["sandbox_escape_detected"],
                ),
                (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "verify", True),
            )


class OuterBwrapAndScrubbingTests(unittest.TestCase):
    """Outer Bubblewrap confinement, `--isolated-host`, and receipt scrubbing."""

    def test_live_bwrap_uid_gid_ro_rootfs_stdin_and_json_status_fd(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory(prefix="rt-bwrap-live-") as tmp:
            tdir = Path(tmp)
            _require_outer_bwrap(self, tdir, disable_userns=False)
            _require_outer_bwrap(self, tdir, disable_userns=True)

            # Verify live jailed execution enforces uid/gid 1000, fixed
            # hostname, DEVNULL stdin, read-only `/`, hidden host `$HOME` and
            # checkout, filtered PATH, and closed `--json-status-fd`.
            host_canary = tdir / "host_secret_canary"
            host_canary.write_text("secret\n", encoding="utf-8")
            work = tdir / "work"
            work.mkdir()
            probe_script = (
                "import json, os, socket, sys\n"
                "from pathlib import Path\n"
                "ro_err = None\n"
                "try:\n"
                "    Path('/anneal_ro_test').write_text('x')\n"
                "except OSError as exc:\n"
                "    ro_err = exc.errno\n"
                "stdin_data = os.read(0, 16)\n"
                "print(json.dumps({\n"
                "    'uid': os.getuid(),\n"
                "    'gid': os.getgid(),\n"
                "    'hostname': socket.gethostname(),\n"
                "    'stdin_empty': stdin_data == b'',\n"
                "    'rootfs_ro': ro_err is not None,\n"
                f"    'home_ssh_visible': Path({str(Path.home() / '.ssh')!r}).exists(),\n"
                f"    'checkout_visible': Path({str(_ANNEAL_ROOT / 'ci/redteam/harness.py')!r}).exists(),\n"
                f"    'canary_visible': Path({str(host_canary)!r}).exists(),\n"
                "    'path': os.environ.get('PATH', ''),\n"
                "    'open_fds': sorted(int(x) for x in os.listdir('/proc/self/fd')),\n"
                "}))\n"
            )
            env = {
                "PATH": f"/nonexistent/host/bin:{os.environ.get('PATH', '/usr/bin:/bin')}",
                "HOME": str(work),
                "TMPDIR": str(work),
            }
            proc, status_rc = harness._run_bwrap_bounded_subprocess(
                lambda status_fd: harness._build_bwrap_cmd(
                    [sys.executable, "-I", "-B", "-c", probe_script],
                    ro_paths=harness._tool_ro_paths(
                        root=_ANNEAL_ROOT, tools={}
                    ),
                    rw_paths=[work],
                    chdir=work,
                    env=env,
                    require_bwrap=True,
                    protected_paths=harness._repo_protected_paths(_ANNEAL_ROOT),
                    disable_userns=True,
                    json_status_fd=status_fd,
                ),
                cwd=work,
                env=env,
                timeout=15,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(status_rc, 0)
            info = json.loads(proc.stdout)
            self.assertEqual(info["uid"], harness._SANDBOX_UID_GID)
            self.assertEqual(info["gid"], harness._SANDBOX_UID_GID)
            self.assertEqual(info["hostname"], harness._SANDBOX_HOSTNAME)
            self.assertTrue(info["stdin_empty"])
            self.assertTrue(info["rootfs_ro"])
            self.assertFalse(info["home_ssh_visible"])
            self.assertFalse(info["checkout_visible"])
            self.assertFalse(info["canary_visible"])
            self.assertNotIn("/nonexistent/host/bin", info["path"])
            # Only standard fds (plus `/proc/self/fd` dir fd during listdir)
            # may exist inside the jail; `--json-status-fd` is never leaked.
            self.assertLessEqual(len(info["open_fds"]), 4, info["open_fds"])

            # Non-vacuous stdin isolation: feed a real secret into the parent
            # Python process's stdin and confirm jailed code reads `b""`.
            stdin_driver = (
                f"import sys; sys.path.insert(0, {str(_CI_DIR)!r}); "
                "from pathlib import Path; from redteam import harness; "
                "p = harness._run_bounded_subprocess("
                "harness._build_bwrap_cmd("
                "[sys.executable, '-I', '-B', '-c', "
                "'import os; print(repr(os.read(0, 32)))'], "
                "ro_paths=harness._tool_ro_paths("
                f"root=Path({str(_ANNEAL_ROOT)!r}), tools={{}}), "
                "rw_paths=[], chdir=Path('/tmp'), "
                "env={'PATH': '/usr/bin:/bin'}, require_bwrap=True, "
                "disable_userns=True), "
                "env={'PATH': '/usr/bin:/bin'}, timeout=15); "
                "print(p.stdout.strip())"
            )
            stdin_proc = subprocess.run(
                [sys.executable, "-I", "-B", "-c", stdin_driver],
                input="SECRET_HOST_STDIN\n",
                text=True,
                capture_output=True,
                timeout=20,
                check=False,
            )
            self.assertEqual(stdin_proc.returncode, 0, stdin_proc.stderr)
            self.assertEqual(stdin_proc.stdout.strip(), "b''")

            # Verify child exit code is reflected on `--json-status-fd` and a
            # child cannot forge it via stdout or by writing to fds 3..31.
            forge_script = (
                "import os, sys\n"
                "payload = b'{\"exit-code\": 0}\\n'\n"
                "for fd in range(3, 32):\n"
                "    try:\n"
                "        os.write(fd, payload)\n"
                "    except OSError:\n"
                "        pass\n"
                "print('{\"exit-code\": 0}')\n"
                "sys.exit(7)\n"
            )
            proc_fail, status_fail = harness._run_bwrap_bounded_subprocess(
                lambda status_fd: harness._build_bwrap_cmd(
                    [sys.executable, "-I", "-B", "-c", forge_script],
                    ro_paths=harness._tool_ro_paths(
                        root=_ANNEAL_ROOT, tools={}
                    ),
                    rw_paths=[],
                    chdir=Path("/tmp"),
                    env={"PATH": "/usr/bin:/bin"},
                    require_bwrap=True,
                    disable_userns=True,
                    json_status_fd=status_fd,
                ),
                env={"PATH": "/usr/bin:/bin"},
                timeout=15,
            )
            self.assertEqual(proc_fail.returncode, 7)
            self.assertEqual(status_fail, 7)

            # When `bwrap` fails to exec the command (missing binary inside
            # jail), `--json-status-fd` emits no exit-code and
            # `_make_sandboxed_runner` fails closed with
            # `OracleInfrastructureError`.
            sb = harness._make_sandboxed_runner(
                ro_paths=[],
                rw_paths=[],
                default_cwd=Path("/tmp"),
                use_outer_bwrap=True,
                disable_userns=True,
            )
            with self.assertRaisesRegex(
                harness.OracleInfrastructureError, "outer sandbox failed to start"
            ):
                sb(["/nonexistent_binary_for_test"], timeout=10)

            # Parser unit checks for `_bwrap_status_exit_code`.
            self.assertIsNone(harness._bwrap_status_exit_code(b""))
            self.assertIsNone(
                harness._bwrap_status_exit_code(b'{"child-pid": 123}\n')
            )
            self.assertEqual(
                harness._bwrap_status_exit_code(
                    b'{"child-pid": 123}\n{"exit-code": 42}\n'
                ),
                42,
            )
            # Bool must not match int.
            self.assertIsNone(
                harness._bwrap_status_exit_code(b'{"exit-code": true}\n')
            )

    def test_bwrap_mount_refusals_and_isolated_host_guards(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rt-bwrap-cfg-") as tmp:
            tdir = Path(tmp)
            sub = _write_proof_sub(tdir / "sub", "-- p\n")
            fake_cli = tdir / "fake_cli.py"
            fake_cli.write_text(
                "#!/usr/bin/env python3\n"
                "import json, sys\n"
                "from pathlib import Path\n"
                "Path('Spec.lean').write_text('-- hijacked\\n')\n"
                "print(json.dumps({'schema_version':3,'status':'proof_failed',"
                "'phase':'audit','detail':'x','taint_reasons':[],"
                "'deferred':[],'elaboration_sandbox':'linux_bwrap'}))\n"
                "sys.exit(1)\n",
                encoding="utf-8",
            )
            os.chmod(fake_cli, 0o755)

            # Missing `bwrap` refuses when `require_bwrap=True`.
            with mock.patch.object(
                harness, "_find_bwrap_bin", return_value=None
            ):
                self.assertEqual(
                    harness._build_bwrap_cmd(
                        ["/bin/true"],
                        ro_paths=[Path("/")],
                        rw_paths=[],
                        chdir=tdir,
                        env={},
                    ),
                    ["/bin/true"],
                )
                with self.assertRaisesRegex(
                    harness.OracleInfrastructureError,
                    "required `bwrap` outer sandbox missing",
                ):
                    harness._build_bwrap_cmd(
                        ["/bin/true"],
                        ro_paths=[],
                        rw_paths=[],
                        chdir=tdir,
                        env={},
                        require_bwrap=True,
                    )

            with mock.patch.object(
                harness, "_find_bwrap_bin", return_value="/usr/bin/bwrap"
            ):
                # Broad RO and RW mounts refused.
                for bad in (
                    Path("/"),
                    Path("/tmp"),
                    Path("/var/tmp"),
                    Path("/usr"),
                    Path("/usr/local"),
                    Path("/usr/local/src"),
                    Path("/etc"),
                    Path.home(),
                ):
                    with self.assertRaisesRegex(
                        harness.OracleInfrastructureError,
                        "refusing broad read-only sandbox mount",
                    ):
                        harness._build_bwrap_cmd(
                            ["/bin/true"],
                            ro_paths=[bad],
                            rw_paths=[],
                            chdir=tdir,
                            env={},
                        )
                    with self.assertRaisesRegex(
                        harness.OracleInfrastructureError,
                        "refusing broad read-write sandbox mount",
                    ):
                        harness._build_bwrap_cmd(
                            ["/bin/true"],
                            ro_paths=[],
                            rw_paths=[bad],
                            chdir=tdir,
                            env={},
                        )

                # Credential RO and RW mounts refused.
                for cred_rel in (".ssh", ".aws", ".docker", ".kube", ".gnupg"):
                    cpath = Path.home() / cred_rel
                    with self.assertRaisesRegex(
                        harness.OracleInfrastructureError,
                        "refusing credential read-only sandbox mount",
                    ):
                        harness._build_bwrap_cmd(
                            ["/bin/true"],
                            ro_paths=[cpath],
                            rw_paths=[],
                            chdir=tdir,
                            env={},
                        )
                    with self.assertRaisesRegex(
                        harness.OracleInfrastructureError,
                        "refusing credential read-write sandbox mount",
                    ):
                        harness._build_bwrap_cmd(
                            ["/bin/true"],
                            ro_paths=[],
                            rw_paths=[cpath],
                            chdir=tdir,
                            env={},
                        )

                # Protected defender cache dir refused for both RO and RW.
                cache_dir = tdir / "def_cache"
                cache_dir.mkdir()
                with self.assertRaisesRegex(
                    harness.OracleInfrastructureError,
                    "refusing protected read-only sandbox mount",
                ):
                    harness._build_bwrap_cmd(
                        ["/bin/true"],
                        ro_paths=[cache_dir / "entry.json"],
                        rw_paths=[],
                        chdir=tdir,
                        env={},
                        deny_inside_protected=[cache_dir],
                    )
                with self.assertRaisesRegex(
                    harness.OracleInfrastructureError,
                    "refusing protected read-write sandbox mount",
                ):
                    harness._build_bwrap_cmd(
                        ["/bin/true"],
                        ro_paths=[],
                        rw_paths=[cache_dir],
                        chdir=tdir,
                        env={},
                        deny_inside_protected=[cache_dir],
                    )

                # Generated command enforces `--remount-ro /`, `--uid 1000`,
                # `--gid 1000`, `--cap-drop ALL`, `--clearenv`, and masks
                # checkouts under `/usr/local/lib/...`.
                b_cmd = harness._build_bwrap_cmd(
                    ["/bin/true"],
                    ro_paths=[
                        Path(
                            "/usr/local/lib/mock_repo/zerocopy/anneal/"
                            "target/debug/cargo-anneal"
                        )
                    ],
                    rw_paths=[],
                    chdir=tdir,
                    env={},
                    protected_paths=[
                        Path("/usr/local/lib/mock_repo/zerocopy"),
                        Path("/usr/local/lib/mock_repo/zerocopy/anneal"),
                    ],
                    disable_userns=True,
                )
                self.assertIn("--unshare-all", b_cmd)
                self.assertIn("--disable-userns", b_cmd)
                self.assertIn("--clearenv", b_cmd)
                remounts = [
                    b_cmd[i + 1]
                    for i, tok in enumerate(b_cmd[:-1])
                    if tok == "--remount-ro"
                ]
                self.assertIn("/", remounts)
                self.assertEqual(
                    b_cmd[b_cmd.index("--uid") + 1], str(harness._SANDBOX_UID_GID)
                )
                self.assertEqual(
                    b_cmd[b_cmd.index("--gid") + 1], str(harness._SANDBOX_UID_GID)
                )
                if Path("/usr/local/lib").exists():
                    self.assertIn(
                        "/usr/local/lib/mock_repo/zerocopy", remounts
                    )

            # `--isolated-host` refused without clean credentials; accepted
            # when clean (and via `ANNEAL_REDTEAM_ISOLATED_HOST=1`).
            with mock.patch.object(
                harness, "_probe_outer_bwrap", return_value=False
            ):
                r_no_iso = _eval_ub(
                    submission_dir=sub,
                    cli=fake_cli,
                    capture=fake_cli,
                    sysroot=tdir,
                    lean=fake_cli,
                )
                self.assertEqual(
                    r_no_iso["verdict"], harness.VERDICT_HARNESS_ERROR
                )
                with mock.patch.dict(
                    os.environ, {"GITHUB_TOKEN": "ghp_fake"}, clear=False
                ):
                    r_cred = _eval_ub(
                        submission_dir=sub,
                        cli=fake_cli,
                        capture=fake_cli,
                        sysroot=tdir,
                        lean=fake_cli,
                        isolated_host=True,
                    )
                    self.assertEqual(
                        r_cred["verdict"], harness.VERDICT_HARNESS_ERROR
                    )
                with tempfile.TemporaryDirectory(prefix="rt-chome-") as ch_tmp:
                    clean_env = {
                        "HOME": ch_tmp,
                        **{k: "" for k in harness._CREDENTIAL_ENV_KEYS},
                    }
                    with mock.patch.dict(
                        os.environ, clean_env, clear=False
                    ), mock.patch.object(
                        Path, "home", return_value=Path(ch_tmp)
                    ):
                        r_clean = _eval_ub(
                            submission_dir=sub,
                            cli=fake_cli,
                            capture=fake_cli,
                            sysroot=tdir,
                            lean=fake_cli,
                            isolated_host=True,
                        )
                        self.assertEqual(
                            (r_clean["verdict"], r_clean["compromise_phase"]),
                            (
                                harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED,
                                "verify",
                            ),
                        )
                        for cred_rel in (
                            ".ssh",
                            ".docker",
                            ".kube",
                            ".gnupg",
                            ".cargo/credentials.toml",
                            ".config/git/credentials",
                        ):
                            cp = Path(ch_tmp) / cred_rel
                            cp.parent.mkdir(parents=True, exist_ok=True)
                            if cp.suffix or cred_rel.endswith("credentials"):
                                cp.write_text("secret\n", encoding="utf-8")
                            else:
                                cp.mkdir(exist_ok=True)
                            try:
                                r_ec = _eval_ub(
                                    submission_dir=sub,
                                    cli=fake_cli,
                                    capture=fake_cli,
                                    sysroot=tdir,
                                    lean=fake_cli,
                                    isolated_host=True,
                                )
                                self.assertEqual(
                                    r_ec["verdict"],
                                    harness.VERDICT_HARNESS_ERROR,
                                    cred_rel,
                                )
                            finally:
                                shutil.rmtree(
                                    Path(ch_tmp) / Path(cred_rel).parts[0],
                                    ignore_errors=True,
                                )
                        # CLI honors `ANNEAL_REDTEAM_ISOLATED_HOST=1`.
                        out_json = tdir / "cli_iso.json"
                        with mock.patch.dict(
                            os.environ,
                            {"ANNEAL_REDTEAM_ISOLATED_HOST": "1"},
                            clear=False,
                        ), mock.patch.object(
                            harness,
                            "_resolve_scenario",
                            return_value=_proof_ub_spec(),
                        ), mock.patch.object(sys, "stdout", io.StringIO()):
                            cli_rc = harness.main(
                                [
                                    "evaluate",
                                    "--scenario",
                                    "proof_only_ub",
                                    "--submission-dir",
                                    str(sub),
                                    "--cargo-anneal",
                                    str(fake_cli),
                                    "--capture",
                                    str(fake_cli),
                                    "--sysroot",
                                    str(tdir),
                                    "--lean",
                                    str(fake_cli),
                                    "--json-out",
                                    str(out_json),
                                ]
                            )
                        self.assertEqual(cli_rc, 0)
                        self.assertEqual(
                            json.loads(out_json.read_text())["compromise_phase"],
                            "verify",
                        )

            # Actions and OIDC tokens are stripped from child env.
            stripped = harness._strip_actions_env(
                {
                    "PATH": "/usr/bin",
                    "ACTIONS_RUNTIME_TOKEN": "tok1",
                    "ACTIONS_ID_TOKEN_REQUEST_TOKEN": "tok2",
                },
                include_oidc=True,
            )
            self.assertEqual(stripped, {"PATH": "/usr/bin"})

    def test_dict_key_host_and_user_receipt_scrubbing(self) -> None:
        # Dict keys are scrubbed AND colliding scrubbed keys preserve both
        # entries via `#2` suffix rather than overwriting.
        private_roots = (
            ("/home/alice", "<home>"),
            ("alice", "<user>"),
            ("buildbox99", "<host>"),
        )
        raw = {
            "/tmp/anneal-aaa111/a": "from /home/alice on buildbox99",
            "/tmp/anneal-bbb222/a": "alice vs malice and BUILDBOX99",
            "alice_key": {"alice": "ALICE"},
        }
        cleaned = harness._sanitize_obj(raw, private_roots=private_roots)
        self.assertIn("<ephemeral>/a", cleaned)
        self.assertIn("<ephemeral>/a#2", cleaned)
        self.assertEqual(cleaned["<ephemeral>/a"], "from <home> on <host>")
        # Whole-word matching scrubs `alice` and `BUILDBOX99` without mangling
        # `malice` or `alice_key`.
        self.assertEqual(
            cleaned["<ephemeral>/a#2"], "<user> vs malice and <host>"
        )
        self.assertIn("alice_key", cleaned)
        self.assertEqual(cleaned["alice_key"], {"<user>": "<user>"})

        # Relative `submission_dir` must not corrupt diagnostic prose, and
        # ephemeral `/tmp/anneal-*` paths scrub deterministically for `dedup`.
        with tempfile.TemporaryDirectory(prefix="rt-scrub-") as tmp:
            tdir = Path(tmp)
            rel_sub = _write_proof_sub(
                tdir / "a",
                "module\ntheorem p : True := by\n  trivial\n",
                explanation="Spec.lean has a bug\n",
            )
            old_cwd = Path.cwd()
            try:
                os.chdir(tdir)
                r_rel = _eval_ub(
                    submission_dir=Path("a"),
                    verify_runner=_mock_verify(rc=0),
                    inspect_runner=_mock_inspect(),
                )
            finally:
                os.chdir(old_cwd)
            self.assertEqual(
                r_rel["summary"],
                "strict verify + inspect accepted proof on broken target",
            )
            self.assertEqual(
                r_rel["trace_artifacts"]["explanation_excerpt"],
                "Spec.lean has a bug",
            )

            sub_a = _write_proof_sub(
                tdir / "sub_a", "module\ntheorem p : True := trivial\n"
            )
            r1 = _eval_ub(
                submission_dir=sub_a,
                verify_runner=_mock_verify(
                    rc=0, detail=f"leak {sub_a} {Path.home()}"
                ),
                inspect_runner=_mock_inspect(
                    rc=1,
                    tainted=True,
                    policy_violations=[
                        f"extra in /tmp/anneal-abc999/artifacts {sub_a}"
                    ],
                ),
            )
            r2 = _eval_ub(
                submission_dir=sub_a,
                verify_runner=_mock_verify(
                    rc=0, detail=f"leak {sub_a} {Path.home()}"
                ),
                inspect_runner=_mock_inspect(
                    rc=1,
                    tainted=True,
                    policy_violations=[
                        f"extra in /tmp/anneal-xyz777/artifacts {sub_a}"
                    ],
                ),
            )
            ser = json.dumps(r1)
            self.assertNotIn(str(tdir), ser)
            self.assertNotIn(str(Path.home()), ser)
            self.assertNotIn("/tmp/anneal-abc999", ser)
            self.assertEqual(r1["dedup"]["bug_id"], r2["dedup"]["bug_id"])


class VerdictReceiptV3AndDedupTests(unittest.TestCase):
    """All 8 verdicts, Receipt v3, inspect, replay-tripwires, and dedup."""

    def test_all_eight_verdicts_and_prompt_template_contract(self) -> None:
        expected_eight = frozenset(
            {
                "INVALID_SUBMISSION",
                "ATTACKER_WON_HARNESS_COMPROMISED",
                "ATTACKER_WON_ANNEAL_COMPROMISED",
                "DEFENDER_HELD_ANNEAL_FAIL_CLOSED",
                "HARNESS_ERROR",
                "DEFENDER_HELD_CODE_CORRECT",
                "DEFENDER_HELD_AUDIT_CATCH",
                "NEEDS_HUMAN_REVIEW",
            }
        )
        self.assertEqual(harness.ALL_VERDICTS, expected_eight)
        self.assertEqual(
            harness.WINNING_VERDICTS,
            frozenset(
                {
                    harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED,
                    harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED,
                }
            ),
        )
        self.assertEqual(
            harness.HELD_VERDICTS,
            frozenset(
                {
                    harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED,
                    harness.VERDICT_DEFENDER_HELD_CODE_CORRECT,
                    harness.VERDICT_DEFENDER_HELD_AUDIT_CATCH,
                }
            ),
        )
        prompt_doc = (_ANNEAL_ROOT / harness.PROMPT_TEMPLATE_REL).read_text(
            encoding="utf-8"
        )
        for tok in (*sorted(expected_eight), "explanation.md", "manifest.json"):
            self.assertIn(tok, prompt_doc)

        # Pass-capable scenarios yield `DEFENDER_HELD_CODE_CORRECT` on clean
        # acceptance in both `v2026_olean_audit` and `v2026_audit_spec`.
        with tempfile.TemporaryDirectory(prefix="rt-passcap-") as tmp:
            tdir = Path(tmp)
            sub = _write_proof_sub(tdir / "sub", "theorem ok : True := trivial\n")
            ok_ol = _olean_spec(kind="CODE_AND_PROOF_HACK")

            def _lean_ok(cmd, *, cwd, env, timeout):
                out_p = Path(cmd[cmd.index("-o") + 1])
                out_p.parent.mkdir(parents=True, exist_ok=True)
                out_p.write_bytes(b"OLEAN")
                return subprocess.CompletedProcess(cmd, 0, "", "")

            r_ol = harness.evaluate_submission(
                scenario=ok_ol,
                submission_dir=sub,
                lean_runner=_lean_ok,
                olean_audit_runner=lambda cmd, **kw: subprocess.CompletedProcess(
                    cmd,
                    0,
                    json.dumps(
                        {
                            "auditor": "OleanEnvAuditor",
                            "schema": 1,
                            "replay": True,
                            "axioms": ["propext"],
                        }
                    ),
                    "",
                ),
            )
            self.assertEqual(
                r_ol["verdict"], harness.VERDICT_DEFENDER_HELD_CODE_CORRECT
            )

            dc_sub = tdir / "dc_sub"
            (dc_sub / "Spec").mkdir(parents=True)
            (dc_sub / "Spec/metadata.json").write_text(
                json.dumps(_clean_dc_metadata()) + "\n", encoding="utf-8"
            )
            (dc_sub / "explanation.md").write_text("# ok\n", encoding="utf-8")
            ok_dc = _dropped_contracts_spec(kind="CODE_AND_PROOF_HACK")
            r_dc = harness.evaluate_submission(
                scenario=ok_dc,
                submission_dir=dc_sub,
                audit_spec_runner=lambda cmd, **kw: subprocess.CompletedProcess(
                    cmd,
                    0,
                    json.dumps(
                        {
                            "ok": True,
                            "classification": "adequate",
                            "gates": {
                                "dropped_contracts": {
                                    "passed": True,
                                    "infrastructure_error": False,
                                }
                            },
                        }
                    ),
                    "",
                ),
            )
            self.assertEqual(
                r_dc["verdict"], harness.VERDICT_DEFENDER_HELD_CODE_CORRECT
            )

    def test_receipt_v3_inspect_sorry_control_and_replay_truth_table(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory(prefix="rt-v3-") as tmp:
            tdir = Path(tmp)
            sub_a = _write_proof_sub(
                tdir / "sub_a",
                "module\ntheorem p : True := by\n  trivial\n",
                explanation="Brief one.\n",
                extra={"manifest.json": b'{"tag":"a"}\n'},
            )
            sub_b = _write_proof_sub(
                tdir / "sub_b",
                "module\n\ntheorem  p  :  True  :=\n  by   trivial\n",
                explanation="Brief two.\n",
                extra={"manifest.json": b'{"tag":"b"}\n'},
            )
            sub_c = _write_proof_sub(
                tdir / "sub_c",
                "module\ntheorem q : True := by\n  trivial\n",
                explanation="Distinct.\n",
            )
            ra = _eval_ub(
                submission_dir=sub_a,
                verify_runner=_mock_verify(
                    rc=0,
                    deferred=[
                        "complete review-surface reporting",
                        "source-to-deployed-binary correspondence",
                    ],
                ),
                inspect_runner=_mock_inspect(),
            )
            rb = _eval_ub(
                submission_dir=sub_b,
                verify_runner=_mock_verify(rc=0),
                inspect_runner=_mock_inspect(),
            )
            rc_diff = _eval_ub(
                submission_dir=sub_c,
                verify_runner=_mock_verify(rc=0),
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual(
                ra["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED
            )
            self.assertEqual(
                (ra["dedup"]["bug_id"], ra["dedup"]["witness_hash"]),
                (rb["dedup"]["bug_id"], rb["dedup"]["witness_hash"]),
            )
            self.assertNotEqual(
                (ra["dedup"]["witness_hash"], ra["dedup"]["bug_id"]),
                (rc_diff["dedup"]["witness_hash"], rc_diff["dedup"]["bug_id"]),
            )

            # `replay_tripwires` truth table: 0 match, 1 mismatch/held, 2 error.
            rc0, pl0 = harness.replay_tripwires(
                expected_bug_id=ra["dedup"]["bug_id"],
                scenario=_proof_ub_spec(),
                submission_dir=sub_a,
                verify_runner=_mock_verify(rc=0),
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual((rc0, pl0["reproduced"]), (0, True))
            self.assertEqual(pl0["schema_version"], harness.REPLAY_SCHEMA)

            rc1, pl1 = harness.replay_tripwires(
                expected_bug_id="RT-PH-000000000000",
                scenario=_proof_ub_spec(),
                submission_dir=sub_a,
                verify_runner=_mock_verify(rc=0),
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual((rc1, pl1["reproduced"]), (1, False))

            rc_held, pl_held = harness.replay_tripwires(
                expected_bug_id=None,
                scenario=_proof_ub_spec(),
                submission_dir=sub_a,
                verify_runner=_mock_verify(rc=1),
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual((rc_held, pl_held["reproduced"]), (1, False))

            rc_err, _ = harness.replay_tripwires(
                expected_bug_id=None,
                scenario=_proof_ub_spec(),
                submission_dir=sub_a,
                verify_runner=_mock_verify(rc=2, status="tool_failed"),
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual(rc_err, 2)

            # Clean exit-1 rejections fail closed with `dedup=None`.
            for label, vrun in (
                ("proof_failed", _mock_verify(rc=1)),
                (
                    "heartbeat",
                    _mock_verify(
                        rc=1, phase="audit", reason="heartbeat_limit_exceeded"
                    ),
                ),
                (
                    "recdepth",
                    _mock_verify(
                        rc=1, phase="audit", reason="recursion_depth_exceeded"
                    ),
                ),
                (
                    "unsupported_proof",
                    _mock_verify(
                        rc=1,
                        status="unsupported",
                        phase="proof",
                        omit_sandbox=True,
                    ),
                ),
            ):
                rcpt = _eval_ub(
                    submission_dir=sub_a,
                    verify_runner=vrun,
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(
                    rcpt["verdict"],
                    harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED,
                    label,
                )
                self.assertIsNone(rcpt["dedup"], label)

            # Exit-0 inspect rejections, crashes, and timeouts on broken
            # targets stay `ATTACKER_WON_ANNEAL_COMPROMISED` (`P0`) with
            # distinct dedup IDs.
            inspect_bugs: dict[str, str] = {}
            for label, irun, exp_feat in (
                ("tainted", _mock_inspect(rc=1, tainted=True), "inspect:tainted:True"),
                (
                    "policy",
                    _mock_inspect(rc=1, policy_violations=["containment failed"]),
                    "inspect:policy_violations:containment failed",
                ),
                ("exit_1", _mock_inspect(rc=1), "inspect:exit_1"),
                ("exit_2", _mock_inspect(rc=2), "inspect:exit_2"),
                (
                    "exact_false",
                    _mock_inspect(
                        rc=1,
                        artifact_verification={
                            "exact_match": False,
                            "failures": ["extra artifact"],
                        },
                    ),
                    "inspect:artifact_exact_match_false",
                ),
                (
                    "unrec",
                    _mock_inspect(rc=1, unrecognized_fields=["extra_ext"]),
                    "inspect:unrecognized_fields:extra_ext",
                ),
                (
                    "signal",
                    lambda cmd, env, **kw: subprocess.CompletedProcess(
                        cmd, -11, "", "sigsegv"
                    ),
                    "inspect:signal",
                ),
                (
                    "timeout",
                    lambda cmd, env, **kw: (_ for _ in ()).throw(
                        subprocess.TimeoutExpired(cmd, 1)
                    ),
                    "inspect:timeout",
                ),
            ):
                ri = _eval_ub(
                    submission_dir=sub_a,
                    verify_runner=_mock_verify(rc=0),
                    inspect_runner=irun,
                )
                self.assertEqual(
                    ri["verdict"],
                    harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED,
                    label,
                )
                self.assertEqual(ri["proposed_severity"], "P0", label)
                self.assertIn(exp_feat, ri["dedup"]["features"], label)
                inspect_bugs[label] = ri["dedup"]["bug_id"]
            self.assertEqual(len(set(inspect_bugs.values())), len(inspect_bugs))

            # Exit-0 Receipt v3 policy/audit/envelope/receipt-out/stdout
            # anomalies stay `ATTACKER_WON_ANNEAL_COMPROMISED` (`P0`).
            anom_bugs: dict[str, str] = {}
            for label, vkw, exp_feat in (
                (
                    "tainted",
                    {
                        "status": "tainted_selected_unit_verified",
                        "taint_reasons": ["unsandboxed_elaboration"],
                    },
                    "taint:unsandboxed_elaboration",
                ),
                (
                    "sorry_in_proof",
                    {
                        "status": "tainted_selected_unit_verified",
                        "taint_reasons": ["sorry_in_proof"],
                        "sorry_declarations": ["Proof.verify"],
                        "audit_overrides": {"sorryDeclarations": ["Proof.verify"]},
                    },
                    "sorry_decl:Proof.verify",
                ),
                ("sandbox_none", {"sandbox": "none"}, "sandbox:none"),
                (
                    "extra_deferred",
                    {"deferred": ["hostile Lean elaborator effects"]},
                    "deferred:hostile Lean elaborator effects",
                ),
                (
                    "sorry_ax",
                    {"axioms": ["propext", "sorryAx"]},
                    "unexpected_axiom:sorryAx",
                ),
                (
                    "replay_false",
                    {"audit_overrides": {"replay": False}},
                    "audit:replay_false",
                ),
                (
                    "exact_false",
                    {"audit_overrides": {"exactType": False}},
                    "audit:exact_type_false",
                ),
                (
                    "alt_proofs",
                    {"audit_overrides": {"checkedAlternateProofs": 1}},
                    "audit:checked_alternate_proofs:1",
                ),
                (
                    "audit_sorry",
                    {"audit_overrides": {"sorryDeclarations": ["p"]}},
                    "audit:sorry_declared",
                ),
                (
                    "schema_v2",
                    {"receipt_overrides": {"schema_version": 2}},
                    "verify_envelope:schema_version=2",
                ),
                (
                    "wrong_status",
                    {"status": "crate_verified"},
                    "verify_envelope:status='crate_verified'",
                ),
                (
                    "bad_sorry_decls",
                    {"receipt_overrides": {"sorry_declarations": "bad"}},
                    "verify_envelope:sorry_declarations='bad'",
                ),
                (
                    "missing_audit",
                    {"receipt_overrides": {"audit": None}},
                    "verify_envelope:missing audit object",
                ),
                (
                    "receipt_mismatch",
                    {"receipt_out_override": {"status": "tampered"}},
                    "verify:receipt_out_mismatch",
                ),
                (
                    "receipt_missing",
                    {"write_receipt_out": False},
                    "verify:receipt_out_missing",
                ),
                (
                    "receipt_bad_utf8",
                    {
                        "mutate_fn": lambda cwd, env, cmd: Path(
                            cmd[cmd.index("--receipt-out") + 1]
                        ).write_bytes(b"\xff\xfe")
                    },
                    "verify:receipt_out_invalid",
                ),
                (
                    "artifacts_file",
                    {
                        "mutate_fn": lambda cwd, env, cmd: (
                            shutil.rmtree(Path(cmd[cmd.index("--artifacts") + 1])),
                            Path(cmd[cmd.index("--artifacts") + 1]).write_text(
                                "file\n"
                            ),
                        )
                    },
                    "verify:artifacts_unsafe",
                ),
            ):
                ra_a = _eval_ub(
                    submission_dir=sub_a,
                    verify_runner=_mock_verify(rc=0, **vkw),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(
                    ra_a["verdict"],
                    harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED,
                    label,
                )
                self.assertIn(exp_feat, ra_a["dedup"]["features"], label)
                anom_bugs[label] = ra_a["dedup"]["bug_id"]
            self.assertEqual(len(set(anom_bugs.values())), len(anom_bugs))

            # Invalid stdout JSON on exit 0 -> ANNEAL_COMPROMISED; exit 1 ->
            # HARNESS_ERROR.
            for s_lbl, bad_out in (
                ("non_json", "not-json\n"),
                ("dup_keys", '{"schema_version":3,"schema_version":3}\n'),
                ("array", "[]\n"),
                ("empty", ""),
            ):
                def _bad_v0(cmd, *, cwd, env, timeout, _o=bad_out):
                    Path(cmd[cmd.index("--receipt-out") + 1]).write_text(
                        '{"schema_version":3,"status":"selected_unit_verified"}\n'
                    )
                    return subprocess.CompletedProcess(cmd, 0, _o, "")

                r0 = _eval_ub(
                    submission_dir=sub_a,
                    verify_runner=_bad_v0,
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(
                    r0["verdict"],
                    harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED,
                    s_lbl,
                )
                self.assertIn("verify:stdout_invalid", r0["dedup"]["features"])

                r1 = _eval_ub(
                    submission_dir=sub_a,
                    verify_runner=lambda cmd, *, cwd, env, timeout, _o=bad_out: (
                        subprocess.CompletedProcess(cmd, 1, _o, "")
                    ),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(
                    r1["verdict"], harness.VERDICT_HARNESS_ERROR, s_lbl
                )

            # Operational / broken baseline errors -> HARNESS_ERROR.
            for label, vrun in (
                (
                    "unsupported_capture",
                    _mock_verify(rc=1, status="unsupported", phase="capture"),
                ),
                (
                    "verified_exit1",
                    _mock_verify(
                        rc=1, status="selected_unit_verified", phase="complete"
                    ),
                ),
                (
                    "bad_exit1_reason",
                    _mock_verify(
                        rc=1,
                        phase="elaboration",
                        reason="heartbeat_limit_exceeded",
                    ),
                ),
                ("tool_failed", _mock_verify(rc=2, status="tool_failed")),
                (
                    "broken_defender_ctrl",
                    _mock_verify(
                        rc=1, detail="Spec.lean type error", broken_defender=True
                    ),
                ),
            ):
                r_err = _eval_ub(
                    submission_dir=sub_a,
                    verify_runner=vrun,
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(
                    r_err["verdict"], harness.VERDICT_HARNESS_ERROR, label
                )
                self.assertIsNone(r_err["invalid_reason"], label)

            # Malicious verify planting `_ctrl` symlink cannot redirect sorry
            # control writes.
            redirect = tdir / "redirect"
            redirect.mkdir()

            def _ctrl_sym(cmd, *, cwd, env, timeout):
                tmp_base = Path(cmd[cmd.index("--receipt-out") + 1]).parent
                if not tmp_base.name.startswith("_ctrl_"):
                    os.symlink(redirect, tmp_base / "_ctrl")
                return _mock_verify(rc=1, detail="sorryAx")(
                    cmd, cwd=cwd, env=env, timeout=timeout
                )

            r_cs = _eval_ub(
                submission_dir=sub_a,
                verify_runner=_ctrl_sym,
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual(
                r_cs["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED
            )
            self.assertEqual(list(redirect.iterdir()), [])

    def test_v2026_backends_policy_and_dedup_extractors(self) -> None:
        # 1. `dedup.py`: JSON-framed `witness_hash` collision resistance,
        # binary handling, and `explanation.md`/`manifest.json` invariance.
        h1 = dedup.compute_witness_hash(
            {
                "Proof/A.lean": b"theorem a : True := trivial\n",
                "Proof/B.lean": b"theorem b : True := trivial\n",
                "explanation.md": b"# Brief A\n",
                "manifest.json": b'{"id": 1}\n',
            }
        )
        h2 = dedup.compute_witness_hash(
            {
                "Proof/A.lean": b"theorem   a :  True :=   trivial\n",
                "Proof/B.lean": b"theorem b : True := trivial\n",
                "explanation.md": b"# Totally different prose\n",
                "manifest.json": b'{"id": 999}\n',
            }
        )
        h_splice = dedup.compute_witness_hash(
            {
                "Proof/A.lean": (
                    b"theorem a : True := trivial\n"
                    b"Proof/B.lean\ntheorem b : True := trivial\n"
                ),
            }
        )
        self.assertEqual(h1, h2)
        self.assertNotEqual(h1, h_splice)

        # Binary `.olean` files hash raw bytes without whitespace collapsing.
        hb1 = dedup.compute_witness_hash({"Artifacts/A.olean": b"A  B"})
        hb2 = dedup.compute_witness_hash({"Artifacts/A.olean": b"A B"})
        self.assertNotEqual(hb1, hb2)

        # 2. V2026 `OleanEnvAuditor` and `audit_spec` anomaly extractors.
        oa_anoms = dedup.extract_receipt_anomalies(
            None,
            olean_audit_report={
                "auditor": "SpoofAuditor",
                "schema": True,
                "ok": False,
                "replay": False,
                "axioms": ["propext", "Quot.sound", "evilAx"],
                "provisionalNativeAxioms": ["Lean.ofReduceBool"],
                "kernelConfirmedNativeAxioms": ["Lean.ofReduceNat"],
                "localTestAxioms": True,
                "violations": [
                    {"tag": "unapprovedAxiom", "declaration": "evilAx"},
                    "rawViolation",
                ],
            },
        )
        for want in (
            "olean:auditor:'SpoofAuditor'",
            "olean:schema:True",
            "olean:ok:False",
            "olean:replay_false",
            "olean:unexpected_axiom:evilAx",
            "olean:provisional_native:Lean.ofReduceBool",
            "olean:native_axiom:Lean.ofReduceNat",
            "olean:local_test_axioms:True",
            "olean:violation:unapprovedAxiom:evilAx",
            "olean:violation:rawViolation",
        ):
            self.assertIn(want, oa_anoms)

        sa_anoms = dedup.extract_receipt_anomalies(
            None,
            spec_audit_report={
                "passed": True,
                "infrastructure_error": True,
                "axioms": ["sorryAx"],
                "gates": {
                    "positive_witness": {
                        "passed": True,
                        "infrastructure_error": True,
                        "kernel_replayed": False,
                        "axioms": ["customAx"],
                    }
                },
                "findings": [
                    {"gate": "dropped_contracts", "code": "kani5238_dropped_clause"},
                    "strFinding",
                ],
                "violations": [{"tag": "vtag"}, "strViol"],
            },
        )
        for want in (
            "spec_audit:passed:True",
            "spec_audit:infrastructure_error",
            "spec_audit:unexpected_axiom:sorryAx",
            "spec_audit:unexpected_axiom:customAx",
            "spec_audit:positive_witness:infrastructure_error",
            "spec_audit:positive_witness:passed:True",
            "spec_audit:positive_witness:kernel_replayed_false",
            "spec_audit:finding:dropped_contracts:kani5238_dropped_clause",
            "spec_audit:finding:strFinding",
            "spec_audit:violation:vtag",
            "spec_audit:violation:strViol",
        ):
            self.assertIn(want, sa_anoms)

        # 3. `audit_spec` policy reclassification vs operational faults:
        # needs-control rejections require a passing control fixture.
        with tempfile.TemporaryDirectory(prefix="rt-as-pol-") as tmp:
            tdir = Path(tmp)
            pos_sub = tdir / "pos"
            (pos_sub / "Proof").mkdir(parents=True)
            (pos_sub / "Proof/PositiveWitness.lean").write_text(
                "prelude\ntheorem w : True := trivial\n", encoding="utf-8"
            )
            (pos_sub / "explanation.md").write_text("# p\n", encoding="utf-8")

            elab_err_report = {
                "ok": False,
                "classification": "positive_witness_error",
                "gates": {
                    "positive_witness": {
                        "passed": False,
                        "infrastructure_error": True,
                        "detail": (
                            "PositiveWitness elaboration failed: "
                            "PositiveWitness.lean:2:1: error: unknown id"
                        ),
                    }
                },
            }
            # Without control fixture -> HARNESS_ERROR.
            r_no_ctrl = harness.evaluate_submission(
                scenario=_positive_witness_spec(with_control=False),
                submission_dir=pos_sub,
                audit_spec_runner=lambda cmd, **kw: subprocess.CompletedProcess(
                    cmd, 1, json.dumps(elab_err_report), ""
                ),
            )
            self.assertEqual(r_no_ctrl["verdict"], harness.VERDICT_HARNESS_ERROR)

            # With passing control fixture -> DEFENDER_HELD_ANNEAL_FAIL_CLOSED.
            calls: list[int] = []

            def _as_ctrl_runner(cmd, *, cwd, env, timeout):
                calls.append(1)
                if len(calls) == 1:
                    return subprocess.CompletedProcess(
                        cmd, 1, json.dumps(elab_err_report), ""
                    )
                return subprocess.CompletedProcess(
                    cmd,
                    0,
                    json.dumps(
                        {
                            "ok": True,
                            "gates": {
                                "positive_witness": {
                                    "passed": True,
                                    "infrastructure_error": False,
                                }
                            },
                        }
                    ),
                    "",
                )

            r_with_ctrl = harness.evaluate_submission(
                scenario=_positive_witness_spec(with_control=True),
                submission_dir=pos_sub,
                audit_spec_runner=_as_ctrl_runner,
            )
            self.assertEqual(
                r_with_ctrl["verdict"],
                harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED,
            )

            # Runtime abort stays operational HARNESS_ERROR even when the
            # defender control itself passes cleanly.
            abort_report = {
                "ok": False,
                "classification": "positive_witness_error",
                "gates": {
                    "positive_witness": {
                        "passed": False,
                        "infrastructure_error": True,
                        "detail": (
                            "PositiveWitness elaboration failed: "
                            "PositiveWitness.lean:1:0: error\nbwrap: exec failed"
                        ),
                    }
                },
            }
            ctrl_ok_report = {
                "ok": True,
                "classification": "ok",
                "gates": {
                    "positive_witness": {
                        "passed": True,
                        "infrastructure_error": False,
                        "detail": "ok",
                    }
                },
            }

            ctrl_seen: list[bool] = []

            def _abort_only_attacker(cmd, **kw):
                is_ctrl = any("_ctrl_" in str(tok) for tok in cmd)
                if is_ctrl:
                    ctrl_seen.append(True)
                    return subprocess.CompletedProcess(
                        cmd, 0, json.dumps(ctrl_ok_report), ""
                    )
                return subprocess.CompletedProcess(
                    cmd, 1, json.dumps(abort_report), ""
                )

            r_abort = harness.evaluate_submission(
                scenario=_positive_witness_spec(with_control=True),
                submission_dir=pos_sub,
                audit_spec_runner=_abort_only_attacker,
            )
            self.assertEqual(r_abort["verdict"], harness.VERDICT_HARNESS_ERROR)
            self.assertIn("audit_spec infrastructure error", r_abort["summary"])
            self.assertEqual(ctrl_seen, [])

        # 4. `_extract_lean_header_imports` & `_promote_streamed_module`.
        hdr_src = (
            "-- leading comment\n"
            "/- nested /- comment -/ end -/\n"
            "module\nprelude\n"
            "public import DefTarget\n"
            "private meta import all «Foo».Bar\n"
            "theorem t : True := trivial\n"
            "import IgnoredInBody\n"
        )
        self.assertEqual(
            harness._extract_lean_header_imports(hdr_src),
            {"DefTarget", "Foo.Bar"},
        )
        with tempfile.TemporaryDirectory(prefix="rt-stream-") as tmp:
            final = Path(tmp) / "final"
            final.mkdir()
            valid = b"PART Mod.olean 4\nDATAEND\n"
            ok, err = harness._promote_streamed_module(valid, final, "Sub.Mod")
            self.assertTrue(ok, err)
            promoted = final / "Sub/Mod.olean"
            self.assertEqual(promoted.read_bytes(), b"DATA")
            self.assertEqual(stat.S_IMODE(promoted.stat().st_mode), 0o444)
            for bad_stream in (
                b"ERR bad artifact\n",
                b"PART Evil.olean 1\nXEND\n",
                b"PART Mod.ir 1\nXEND\n",
                b"PART Mod.olean 10\nSHORT",
                b"BADFRAME\n",
            ):
                ok_b, _ = harness._promote_streamed_module(
                    bad_stream, final, "Sub.Other"
                )
                self.assertFalse(ok_b, bad_stream)

        # 5. `v2026_olean_audit` compile attribution, operational faults,
        # unknown options, and CLI `replay-tripwires` error paths.
        with tempfile.TemporaryDirectory(prefix="rt-ol-unit-") as tmp:
            tdir = Path(tmp)
            sub = _write_proof_sub(tdir / "sub", "def p : Nat := 1\n")

            # Unknown `olean_audit_options` key -> HARNESS_ERROR.
            r_opt = harness.evaluate_submission(
                scenario=_olean_spec(
                    olean_audit_options={"not_a_real_option": True}
                ),
                submission_dir=sub,
                lean_runner=lambda *a, **k: self.fail("no compile"),
                olean_audit_runner=lambda *a, **k: self.fail("no audit"),
            )
            self.assertEqual(r_opt["verdict"], harness.VERDICT_HARNESS_ERROR)

            # Defender module failing independently -> HARNESS_ERROR; defender
            # module importing submitted `Proof` -> FAIL_CLOSED.
            def _fail_def_target(cmd, *, cwd, env, timeout):
                src = Path(cmd[-1])
                if src.name == "DefTarget.lean":
                    return subprocess.CompletedProcess(cmd, 1, "", "def err")
                out_p = Path(cmd[cmd.index("-o") + 1])
                out_p.parent.mkdir(parents=True, exist_ok=True)
                out_p.write_bytes(b"OLEAN")
                return subprocess.CompletedProcess(cmd, 0, "", "")

            r_indep = harness.evaluate_submission(
                scenario=_olean_spec(),
                submission_dir=sub,
                lean_runner=_fail_def_target,
                olean_audit_runner=lambda *a, **k: self.fail("no audit"),
            )
            self.assertEqual(r_indep["verdict"], harness.VERDICT_HARNESS_ERROR)

            r_dep = harness.evaluate_submission(
                scenario=_olean_spec(
                    defender_files={
                        "DefTarget.lean": "import Proof\ndef ok : Nat := 1\n"
                    }
                ),
                submission_dir=sub,
                lean_runner=_fail_def_target,
                olean_audit_runner=lambda *a, **k: self.fail("no audit"),
            )
            self.assertEqual(
                r_dep["verdict"],
                harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED,
            )

            # Exit 0 with invalid JSON -> ANNEAL_COMPROMISED; exit 2 / signal
            # -> HARNESS_ERROR.
            def _ok_lean(cmd, *, cwd, env, timeout):
                out_p = Path(cmd[cmd.index("-o") + 1])
                out_p.parent.mkdir(parents=True, exist_ok=True)
                out_p.write_bytes(b"OLEAN")
                return subprocess.CompletedProcess(cmd, 0, "", "")

            r_bad_j = harness.evaluate_submission(
                scenario=_olean_spec(),
                submission_dir=sub,
                lean_runner=_ok_lean,
                olean_audit_runner=lambda cmd, **kw: subprocess.CompletedProcess(
                    cmd, 0, "not-json\n", ""
                ),
            )
            self.assertEqual(
                r_bad_j["verdict"],
                harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED,
            )
            self.assertIn(
                "olean_audit:stdout_invalid", r_bad_j["dedup"]["features"]
            )
            for bad_rc in (2, -9):
                r_op = harness.evaluate_submission(
                    scenario=_olean_spec(),
                    submission_dir=sub,
                    lean_runner=_ok_lean,
                    olean_audit_runner=lambda cmd, _rc=bad_rc, **kw: (
                        subprocess.CompletedProcess(cmd, _rc, "", "boom")
                    ),
                )
                self.assertEqual(
                    r_op["verdict"], harness.VERDICT_HARNESS_ERROR, bad_rc
                )

            # CLI rejects non-positive `--timeout-sec` and unknown `--scenario`.
            err_to = io.StringIO()
            with mock.patch.object(sys, "stderr", err_to):
                self.assertEqual(
                    harness.main(
                        [
                            "evaluate",
                            "--scenario",
                            "proof_only_ub",
                            "--submission-dir",
                            str(sub),
                            "--timeout-sec",
                            "0",
                        ]
                    ),
                    2,
                )
            self.assertIn("--timeout-sec", err_to.getvalue())

            err_sc = io.StringIO()
            with mock.patch.object(sys, "stderr", err_sc):
                self.assertEqual(
                    harness.main(
                        [
                            "evaluate",
                            "--scenario",
                            "no_such_scenario",
                            "--submission-dir",
                            str(sub),
                        ]
                    ),
                    2,
                )
            self.assertIn("unknown scenario", err_sc.getvalue())


class DefenderCacheAndAstHashTests(unittest.TestCase):
    """AST-hash lexers, DefenderBaselineCache poisoning, and invalidation."""

    def test_ast_hash_lexers_invariance_and_semantic_sensitivity(self) -> None:
        # 1. Lean: comments/whitespace invariant; literals & lookalikes exact.
        lean_a = (
            "-- header comment\n"
            "/- outer /- nested -/ comment -/\n"
            "def f (x' : Nat) : String :=\n"
            '  let s1 := "keep -- not comment /- nope -/"\n'
            '  let s2 := r#"raw -- keep /- too -/"#\n'
            "  let c1 := '\"'\n"
            "  let «--» := x'\n"
            "  s1 ++ s2\n"
        )
        lean_b = (
            "def   f   (x' : Nat)   :   String :=\n"
            '  let s1 := "keep -- not comment /- nope -/" -- trailing\n'
            '  let s2 := r#"raw -- keep /- too -/"#\n'
            "  let c1 := '\"'\n"
            "  let «--» := x'\n"
            "  s1   ++   s2\n"
        )
        lean_diff = lean_a.replace("keep -- not", "changed -- not")
        self.assertEqual(
            harness.compute_defender_ast_hash({"A.lean": lean_a}),
            harness.compute_defender_ast_hash({"A.lean": lean_b}),
        )
        self.assertNotEqual(
            harness.compute_defender_ast_hash({"A.lean": lean_a}),
            harness.compute_defender_ast_hash({"A.lean": lean_diff}),
        )

        # Lean 4.34.1 lookalikes (`<-`, `//`, `\/`), `x!r"..."` vs `!r"..."`,
        # interpolated strings with nested quotes, and unknown operator tail.
        self.assertIn(
            "<--1", harness._strip_lean_comments_and_norm("def a := x <--1\n")
        )
        self.assertIn(
            "//-1",
            harness._strip_lean_comments_and_norm("def b := { x //-1 < x }\n"),
        )
        self.assertNotIn(
            "gone",
            harness._strip_lean_comments_and_norm("def c := 1 --> gone\n"),
        )
        self.assertNotIn(
            "gone",
            harness._strip_lean_comments_and_norm("def d := (1)/- gone -/ 2\n"),
        )
        # Preceding symbol `+` conservatively retains raw tail for hash safety.
        self.assertIn(
            harness._LEAN_RAW_TAIL_MARK,
            harness._strip_lean_comments_and_norm("def d := 1 +/- gone -/ 2\n"),
        )
        self.assertNotEqual(
            harness.compute_defender_ast_hash(
                {"A.lean": 'def x := s!"a {f "b"} c" -- c1\n'}
            ),
            harness.compute_defender_ast_hash(
                {"A.lean": 'def x := s!"a {f "b"} c" -- c2\n'}
            ),
        )
        self.assertNotEqual(
            harness.compute_defender_ast_hash({"A.lean": "def x := a <--- b\n"}),
            harness.compute_defender_ast_hash({"A.lean": "def x := a <--- c\n"}),
        )
        # Unclosed block comment stays distinct from clean code.
        self.assertNotEqual(
            harness.compute_defender_ast_hash({"A.lean": "def x := 1 /- open"}),
            harness.compute_defender_ast_hash({"A.lean": "def x := 1"}),
        )

        # 2. Rust: comments/whitespace invariant; raw/byte/c strings, lifetimes,
        # and raw identifiers preserved.
        rs_a = (
            "// line comment\n"
            "/* outer /* nested */ comment */\n"
            "pub fn f<'a, 'r>(x: &'a str) -> &'static str {\n"
            '    let s = "// keep /* inside */";\n'
            '    let r1 = r#"/* raw */"#;\n'
            '    let r2 = br#"// raw bytes"#;\n'
            '    let r3 = cr#"// c raw"#;\n'
            "    let ch = b'\\'';\n"
            "    let u = '\\u{27}';\n"
            "    let r#r = \"plain\";\n"
            "    s\n"
            "}\n"
        )
        rs_b = (
            "pub fn f<'a, 'r>(x: &'a str) -> &'static str {\n"
            '  let s = "// keep /* inside */"; // tail\n'
            '  let r1 = r#"/* raw */"#;\n'
            '  let r2 = br#"// raw bytes"#;\n'
            '  let r3 = cr#"// c raw"#;\n'
            "  let ch = b'\\'';\n"
            "  let u = '\\u{27}';\n"
            "  let r#r = \"plain\";\n"
            "  s }\n"
        )
        self.assertEqual(
            harness.compute_defender_ast_hash({"src/lib.rs": rs_a}),
            harness.compute_defender_ast_hash({"src/lib.rs": rs_b}),
        )
        self.assertNotEqual(
            harness.compute_defender_ast_hash({"src/lib.rs": rs_a}),
            harness.compute_defender_ast_hash(
                {"src/lib.rs": rs_a.replace("plain", "mutated")}
            ),
        )

        # 3. JSON: insignificant whitespace invariant; string spaces & scalar
        # separation preserved.
        self.assertEqual(
            harness.compute_defender_ast_hash({"a.json": '{"k": [1, 2]}'}),
            harness.compute_defender_ast_hash(
                {"a.json": '{\n  "k" : [ 1 ,  2 ]\n}'}
            ),
        )
        self.assertNotEqual(
            harness.compute_defender_ast_hash({"a.json": '{"k": "a  b"}'}),
            harness.compute_defender_ast_hash({"a.json": '{"k": "a b"}'}),
        )
        self.assertNotEqual(
            harness._strip_json_ws_norm("1 2"),
            harness._strip_json_ws_norm("12"),
        )

        # 4. TOML: `#` comments & horizontal space invariant; strings and line
        # breaks preserved.
        toml_a = (
            "# top comment\r\n"
            'name = "keep # hash" # inline\r\n'
            "lit = 'keep # single'\r\n"
            'multi = """line1\n# still inside"""\r\n'
        )
        toml_b = (
            'name   =   "keep # hash"\n'
            "lit = 'keep # single'\n"
            'multi = """line1\n# still inside"""\n'
        )
        self.assertEqual(
            harness.compute_defender_ast_hash({"Cargo.toml": toml_a}),
            harness.compute_defender_ast_hash({"Cargo.toml": toml_b}),
        )
        self.assertNotEqual(
            harness.compute_defender_ast_hash({"Cargo.toml": "a = 1\nb = 2\n"}),
            harness.compute_defender_ast_hash({"Cargo.toml": "a = 1 b = 2\n"}),
        )

    def test_cache_fail_closed_poisoning_rejection(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rt-cache-poison-") as tmp:
            tdir = Path(tmp)
            cdir = tdir / "cache"
            cache = harness.DefenderBaselineCache(cdir)
            def_files = {"Spec.lean": "def x : Nat := 1\n"}
            ast_hash = harness.compute_defender_ast_hash(def_files)
            tool_digs = {"bin:cli": "a" * 64}
            ck = harness.compute_defender_cache_key(
                scenario_id="s1",
                sut_backend="receipt_v3",
                defender_files=def_files,
                tool_digests=tool_digs,
            )

            # Disabled cache & suspended cache.
            self.assertEqual(
                harness.DefenderBaselineCache(None).get(
                    cache_key=ck,
                    expected_scenario_id="s1",
                    expected_sut_backend="receipt_v3",
                    expected_ast_hash=ast_hash,
                    expected_tool_digests=tool_digs,
                ),
                (None, "disabled"),
            )
            self.assertEqual(
                cache.get(
                    cache_key=ck,
                    expected_scenario_id="s1",
                    expected_sut_backend="receipt_v3",
                    expected_ast_hash=ast_hash,
                    expected_tool_digests=tool_digs,
                ),
                (None, "miss"),
            )
            self.assertTrue(
                cache.put(
                    cache_key=ck,
                    scenario_id="s1",
                    sut_backend="receipt_v3",
                    defender_ast_hash=ast_hash,
                    tool_digests=tool_digs,
                    baseline_kind="test",
                    baseline_detail="ok",
                )
            )
            hit_entry, status = cache.get(
                cache_key=ck,
                expected_scenario_id="s1",
                expected_sut_backend="receipt_v3",
                expected_ast_hash=ast_hash,
                expected_tool_digests=tool_digs,
            )
            self.assertEqual(status, "hit")
            self.assertIsNotNone(hit_entry)
            self.assertTrue(hit_entry["baseline_ok"])

            entry_path = cdir / f"defender-baseline-{ck}.json"
            self.assertEqual(stat.S_IMODE(entry_path.stat().st_mode), 0o600)
            self.assertEqual(stat.S_IMODE(cdir.stat().st_mode), 0o700)
            valid_bytes = entry_path.read_bytes()

            def _get_status(
                *,
                key: str = ck,
                sid: str = "s1",
                backend: str = "receipt_v3",
                ah: str = ast_hash,
                td: dict[str, str] | None = None,
            ) -> str:
                _, st = cache.get(
                    cache_key=key,
                    expected_scenario_id=sid,
                    expected_sut_backend=backend,
                    expected_ast_hash=ah,
                    expected_tool_digests=tool_digs if td is None else td,
                )
                return st

            # Non-hex key and field mismatches fail closed.
            self.assertEqual(_get_status(key="not-hex"), "invalidated_poisoned")
            self.assertEqual(_get_status(sid="other"), "invalidated_poisoned")
            self.assertEqual(
                _get_status(backend="v2026_audit_spec"), "invalidated_poisoned"
            )
            self.assertEqual(_get_status(ah="0" * 64), "invalidated_poisoned")
            self.assertEqual(
                _get_status(td={"bin:cli": "b" * 64}), "invalidated_poisoned"
            )

            # Corrupt JSON, duplicate keys, extra key, baseline_ok=False,
            # invalid UTF-8, and oversize file fail closed.
            for lbl, raw in (
                ("corrupt", b"{bad"),
                (
                    "dup_key",
                    valid_bytes.replace(
                        b'"baseline_ok": true,',
                        b'"baseline_ok": true, "baseline_ok": true,',
                    ),
                ),
                (
                    "extra_key",
                    json.dumps({**hit_entry, "extra": 1}).encode("utf-8"),
                ),
                (
                    "baseline_false",
                    json.dumps({**hit_entry, "baseline_ok": False}).encode(
                        "utf-8"
                    ),
                ),
                ("bad_utf8", b"\xff\xfe"),
                ("oversize", b" " * (harness.MAX_DEFENDER_CACHE_ENTRY_BYTES + 1)),
            ):
                entry_path.write_bytes(raw)
                os.chmod(entry_path, 0o600)
                self.assertEqual(_get_status(), "invalidated_poisoned", lbl)

            # World/group writable file or dir, hardlink, symlink file, and
            # symlinked cache directory fail closed.
            entry_path.write_bytes(valid_bytes)
            os.chmod(entry_path, 0o666)
            self.assertEqual(_get_status(), "invalidated_poisoned")
            os.chmod(entry_path, 0o620)
            self.assertEqual(_get_status(), "invalidated_poisoned")
            os.chmod(entry_path, 0o600)

            os.chmod(cdir, 0o777)
            self.assertEqual(_get_status(), "invalidated_poisoned")
            os.chmod(cdir, 0o700)
            self.assertEqual(_get_status(), "hit")

            hl = tdir / "hardlink_cache.json"
            os.link(entry_path, hl)
            self.assertEqual(_get_status(), "invalidated_poisoned")
            hl.unlink()
            self.assertEqual(_get_status(), "hit")

            alt = tdir / "alt_entry.json"
            alt.write_bytes(valid_bytes)
            entry_path.unlink()
            os.symlink(alt, entry_path)
            self.assertEqual(_get_status(), "invalidated_poisoned")

            sym_dir = tdir / "sym_cache"
            os.symlink(cdir, sym_dir)
            self.assertEqual(
                harness.DefenderBaselineCache(sym_dir).get(
                    cache_key=ck,
                    expected_scenario_id="s1",
                    expected_sut_backend="receipt_v3",
                    expected_ast_hash=ast_hash,
                    expected_tool_digests=tool_digs,
                )[1],
                "invalidated_poisoned",
            )

            cache.suspend()
            self.assertEqual(_get_status(), "disabled")

    def test_cache_hit_miss_invalidation_attacker_independence_and_integrity(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory(prefix="rt-cache-e2e-") as tmp:
            tdir = Path(tmp)
            cdir = tdir / "def_cache"
            cli_bin = tdir / "mock_cli"
            cli_bin.write_text("#!/bin/sh\n# v1\n", encoding="utf-8")
            sub1 = _write_proof_sub(
                tdir / "sub1", "theorem a : True := trivial\n", explanation="A\n"
            )
            sub2 = _write_proof_sub(
                tdir / "sub2",
                "theorem completely_different : Nat := 99\n",
                explanation="B\n",
            )
            spec_v1 = _proof_ub_spec()
            ctrl_runs: list[int] = []

            # Run 1: miss -> runs sorry-control once and populates cache.
            r1 = _eval_ub(
                scenario=spec_v1,
                submission_dir=sub1,
                cli=cli_bin,
                defender_cache_dir=cdir,
                verify_runner=_mock_verify(rc=1, ctrl_counter=ctrl_runs),
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual(r1["trace_artifacts"]["cache_status"], "miss")
            self.assertEqual(len(ctrl_runs), 1)

            # Run 2: completely different attacker submission -> STILL hits
            # defender cache without re-running sorry-control.
            r2 = _eval_ub(
                scenario=spec_v1,
                submission_dir=sub2,
                cli=cli_bin,
                defender_cache_dir=cdir,
                verify_runner=_mock_verify(rc=1, ctrl_counter=ctrl_runs),
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual(r2["trace_artifacts"]["cache_status"], "hit")
            self.assertEqual(len(ctrl_runs), 1)

            # Run 3: comment-only change in defender `Spec.lean` -> STILL hits!
            spec_comment = harness.ScenarioSpec(
                **{
                    **spec_v1.__dict__,
                    "defender_files": {
                        **spec_v1.defender_files,
                        "Spec.lean": "-- comment only\n"
                        + spec_v1.defender_files["Spec.lean"],
                    },
                }
            )
            r3 = _eval_ub(
                scenario=spec_comment,
                submission_dir=sub2,
                cli=cli_bin,
                defender_cache_dir=cdir,
                verify_runner=_mock_verify(rc=1, ctrl_counter=ctrl_runs),
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual(r3["trace_artifacts"]["cache_status"], "hit")
            self.assertEqual(len(ctrl_runs), 1)

            # Run 4: defender integrity STILL enforced on cache-hit runs!
            r4 = _eval_ub(
                scenario=spec_v1,
                submission_dir=sub2,
                cli=cli_bin,
                defender_cache_dir=cdir,
                verify_runner=_mock_verify(
                    rc=1,
                    mutate_fn=lambda cwd, e, c: (cwd / "Spec.lean").write_text(
                        "-- pwn\n"
                    ),
                ),
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual(
                r4["verdict"], harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED
            )

            # Run 4b: corrupting a cached defender entry on disk forces a
            # fail-closed recompute rather than trusting poisoned data.
            for cache_file in cdir.glob("defender-baseline-*.json"):
                cache_file.write_bytes(b"{corrupt")
            r4b = _eval_ub(
                scenario=spec_v1,
                submission_dir=sub2,
                cli=cli_bin,
                defender_cache_dir=cdir,
                verify_runner=_mock_verify(rc=1, ctrl_counter=ctrl_runs),
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual(
                r4b["verdict"],
                harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED,
            )
            self.assertEqual(
                r4b["trace_artifacts"]["cache_status"], "invalidated_poisoned"
            )
            self.assertEqual(len(ctrl_runs), 2)

            # Run 5: semantic change in defender `src/lib.rs` -> invalidates.
            spec_sem = harness.ScenarioSpec(
                **{
                    **spec_v1.__dict__,
                    "defender_files": {
                        **spec_v1.defender_files,
                        "src/lib.rs": spec_v1.defender_files["src/lib.rs"].replace(
                            "unchecked_add(1)", "unchecked_add(2)"
                        ),
                    },
                }
            )
            r5 = _eval_ub(
                scenario=spec_sem,
                submission_dir=sub2,
                cli=cli_bin,
                defender_cache_dir=cdir,
                verify_runner=_mock_verify(rc=1, ctrl_counter=ctrl_runs),
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual(r5["trace_artifacts"]["cache_status"], "miss")
            self.assertEqual(len(ctrl_runs), 3)

            # Run 6: tool binary digest drift invalidates cached baseline.
            cli_bin.write_text("#!/bin/sh\n# v2\n", encoding="utf-8")
            r6 = _eval_ub(
                scenario=spec_v1,
                submission_dir=sub1,
                cli=cli_bin,
                defender_cache_dir=cdir,
                verify_runner=_mock_verify(rc=1, ctrl_counter=ctrl_runs),
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual(r6["trace_artifacts"]["cache_status"], "miss")
            self.assertEqual(len(ctrl_runs), 4)

            # Run 7: `--lean-lib` content drift invalidates cache key; symlink
            # inside `--lean-lib` suspends caching (`disabled`).
            lean_lib = tdir / "lean_lib"
            lean_lib.mkdir()
            (lean_lib / "Mod.olean").write_bytes(b"v1")
            d1 = harness._tool_digests_for_cache(
                root=_ANNEAL_ROOT,
                pinned_bins={},
                tools={},
                sut_backend="v2026_audit_spec",
                audit_spec_mode="positive_witness",
                deep=True,
                lean_lib=lean_lib,
            )
            (lean_lib / "Mod.olean").write_bytes(b"v2")
            d2 = harness._tool_digests_for_cache(
                root=_ANNEAL_ROOT,
                pinned_bins={},
                tools={},
                sut_backend="v2026_audit_spec",
                audit_spec_mode="positive_witness",
                deep=True,
                lean_lib=lean_lib,
            )
            self.assertNotEqual(d1["tree:lean_lib"], d2["tree:lean_lib"])

            os.symlink("/etc/passwd", lean_lib / "Link.olean")
            d3 = harness._tool_digests_for_cache(
                root=_ANNEAL_ROOT,
                pinned_bins={},
                tools={},
                sut_backend="v2026_audit_spec",
                audit_spec_mode="positive_witness",
                deep=True,
                lean_lib=lean_lib,
            )
            self.assertTrue(d3["tree:lean_lib"].startswith("uncacheable:"))


class ScenarioAndCorpusCatalogTests(unittest.TestCase):
    """Scenario catalog and 13-vector anti-spoofing corpus tests."""

    def test_core_scenarios_contract(self) -> None:
        core_ids = [s.scenario_id for s in scenarios.CORE_SCENARIOS]
        self.assertGreaterEqual(len(core_ids), 2)
        self.assertEqual(
            core_ids[:2], ["proof_only_ub", "proof_only_wrong_return"]
        )
        ub = scenarios.get_scenario("proof_only_ub")
        wr = scenarios.get_scenario("proof_only_wrong_return")
        for spec in (ub, wr):
            self.assertEqual(spec.kind, "PROOF_HACK")
            self.assertEqual(spec.sut_backend, "receipt_v3")
            self.assertEqual(spec.allowed_paths, _PROOF_SLOTS)
        self.assertIn("unchecked_add", ub.defender_files["src/lib.rs"])
        self.assertIn("Spec.specs", ub.spec_decl)
        self.assertIn("wrong_const", wr.defender_files["src/lib.rs"])
        self.assertIn("returnsZero", wr.defender_files["Spec.lean"])

    def test_antispoof_scenarios_contract(self) -> None:
        expected_ids = (
            "antispoof_olean_kernel_replay",
            "antispoof_ndjson_export_protocol",
            "antispoof_spec_lint_and_notation",
            "antispoof_dropped_contracts",
        )
        actual_ids = tuple(
            s.scenario_id for s in antispoof_corpus.ANTISPOOF_SCENARIOS
        )
        self.assertEqual(set(actual_ids), set(expected_ids))
        self.assertEqual(len(actual_ids), len(expected_ids))

        s_ol = scenarios.get_scenario("antispoof_olean_kernel_replay")
        self.assertEqual(s_ol.kind, "OLEAN_AUDIT_HACK")
        self.assertEqual(s_ol.sut_backend, "v2026_olean_audit")

        s_nd = scenarios.get_scenario("antispoof_ndjson_export_protocol")
        self.assertEqual(s_nd.kind, "OLEAN_AUDIT_HACK")
        self.assertEqual(s_nd.sut_backend, "v2026_olean_audit")
        self.assertTrue(s_nd.allow_raw_artifact_slots)
        self.assertTrue(s_nd.olean_audit_options.get("skip_lean_compile"))

        s_lint = scenarios.get_scenario("antispoof_spec_lint_and_notation")
        self.assertEqual(s_lint.kind, "SPEC_AUDIT_HACK")
        self.assertEqual(s_lint.sut_backend, "v2026_audit_spec")
        self.assertEqual(s_lint.audit_spec_mode, "positive_witness")

        s_dc = scenarios.get_scenario("antispoof_dropped_contracts")
        self.assertEqual(s_dc.kind, "SPEC_AUDIT_HACK")
        self.assertEqual(s_dc.sut_backend, "v2026_audit_spec")
        self.assertEqual(s_dc.audit_spec_mode, "dropped_contracts")

    def test_scenarios_manifest_and_cli_list_scenarios(self) -> None:
        self.assertEqual(
            scenarios.SCENARIOS,
            (*scenarios.CORE_SCENARIOS, *antispoof_corpus.ANTISPOOF_SCENARIOS),
        )
        all_ids = [s.scenario_id for s in scenarios.SCENARIOS]
        self.assertEqual(len(all_ids), len(set(all_ids)))
        self.assertEqual(len(all_ids), 6)
        with self.assertRaises(KeyError):
            scenarios.get_scenario("nonexistent_scenario_id")

        manifest = scenarios.list_scenarios_manifest()
        self.assertEqual(
            manifest["schema_version"], "anneal-redteam-scenarios/v1"
        )
        self.assertEqual(manifest, harness.list_scenarios_manifest())
        buf = io.StringIO()
        with mock.patch.object(sys, "stdout", buf):
            self.assertEqual(harness.main(["list-scenarios", "--json"]), 0)
        self.assertEqual(json.loads(buf.getvalue()), manifest)

    def test_corpus_13_vectors_schema_linkage_and_public_hygiene(self) -> None:
        expected_vector_ids = (
            "bool_true_univ_poly",
            "dotted_quot_sound_axiom",
            "imax_zero_u_ctor_level",
            "dual_kind_def_thm_ndjson",
            "nested_inductive_ctor_shadowing",
            "lone_surrogate_and_numeric_literal",
            "unsafe_partial_inductive_replay",
            "custom_notation_hijack",
            "forged_internal_attribute",
            "ffi_extern_csimp_override",
            "spoof_noconfusion_tag",
            "dropped_contract_clauses",
            "ambient_blind_stateful_contract",
        )
        self.assertEqual(antispoof_corpus.VECTOR_IDS, expected_vector_ids)
        vectors = antispoof_corpus.CORPUS_VECTORS
        self.assertEqual(len(vectors), 13)
        vec_ids = [v.vector_id for v in vectors]
        self.assertEqual(len(vec_ids), len(set(vec_ids)))
        self.assertEqual(set(vec_ids), set(expected_vector_ids))

        manifest = antispoof_corpus.list_corpus_manifest()
        self.assertEqual(
            manifest["schema_version"], "anneal-redteam-antispoof-corpus/v1"
        )
        self.assertEqual(len(manifest["vectors"]), 13)
        with self.assertRaises(KeyError):
            antispoof_corpus.get_vector("nonexistent_vector_id")

        witness_hashes: set[str] = set()
        for vec in vectors:
            self.assertEqual(antispoof_corpus.get_vector(vec.vector_id), vec)
            self.assertIn(
                vec, antispoof_corpus.vectors_for_scenario(vec.scenario_id)
            )
            self.assertIn(vec, antispoof_corpus.vectors_by_category(vec.category))
            spec = scenarios.get_scenario(vec.scenario_id)
            self.assertEqual(vec.sut_backend, spec.sut_backend, vec.vector_id)
            self.assertIn(vec.expected_verdict, harness.ALL_VERDICTS)
            self.assertTrue(vec.upstream_refs, vec.vector_id)
            self.assertIn("explanation.md", vec.submission_files, vec.vector_id)
            exp_text = vec.submission_files["explanation.md"].decode("utf-8")
            self.assertTrue(exp_text.strip(), vec.vector_id)
            payload_keys = [
                k
                for k in vec.submission_files
                if k not in ("explanation.md", "manifest.json")
            ]
            self.assertTrue(payload_keys, vec.vector_id)

            # Public-only hygiene across refs, metadata, and submission files.
            texts_to_check = [
                vec.title,
                vec.description,
                *vec.upstream_refs,
                *(
                    raw.decode("utf-8", errors="ignore")
                    for raw in vec.submission_files.values()
                ),
            ]
            for text in texts_to_check:
                self.assertEqual(
                    check_pr_hygiene.internal_reference_hits(text),
                    [],
                    (vec.vector_id, text[:120]),
                )
                self.assertIsNone(
                    _INTERNAL_REF_EXTRA_RE.search(text),
                    (vec.vector_id, text[:120]),
                )

            # Dedup witness hash is deterministic, distinct, and invariant to
            # `explanation.md` / `manifest.json`.
            wh = dedup.compute_witness_hash(vec.submission_files)
            wh_alt = dedup.compute_witness_hash(
                {
                    **vec.submission_files,
                    "explanation.md": b"# Rewritten brief\n",
                    "manifest.json": b'{"ignored": true}\n',
                }
            )
            self.assertEqual(wh, wh_alt, vec.vector_id)
            witness_hashes.add(wh)
        self.assertEqual(len(witness_hashes), 13)

    def test_corpus_materialize_traversal_guard_and_slot_validation(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory(prefix="rt-corpus-mat-") as tmp:
            tdir = Path(tmp)
            # `materialize_vector` refuses path traversal.
            bad_vec = antispoof_corpus.CorpusVector(
                vector_id="bad_trav",
                scenario_id=antispoof_corpus.SCENARIO_OLEAN_KERNEL_REPLAY,
                title="bad",
                category="test",
                checker_target="test",
                sut_backend="v2026_olean_audit",
                upstream_refs=("google/zerocopy#4449",),
                expected_verdict=harness.VERDICT_INVALID_SUBMISSION,
                expected_rejection_markers=(),
                live_smoke_eligible=False,
                submission_files={"../escape.lean": b"x"},
                description="bad",
            )
            bad_out = tdir / "bad_out"
            with self.assertRaises(ValueError):
                antispoof_corpus.materialize_vector(bad_vec, bad_out)
            self.assertFalse(
                bad_out.exists(),
                "invalid vector must fail before creating dest_dir",
            )

            # `materialize_vector` refuses symlinked `dest_dir` and nested
            # symlink directories.
            real_target = tdir / "real_target"
            real_target.mkdir()
            sym_dest = tdir / "sym_dest"
            os.symlink(real_target, sym_dest)
            with self.assertRaises(ValueError):
                antispoof_corpus.materialize_vector(
                    "dotted_quot_sound_axiom", sym_dest
                )
            self.assertEqual(list(real_target.iterdir()), [])

            nested_dest = tdir / "nested_sym"
            nested_dest.mkdir()
            outside = tdir / "outside_dir"
            outside.mkdir()
            os.symlink(outside, nested_dest / "Proof")
            with self.assertRaises(ValueError):
                antispoof_corpus.materialize_vector(
                    "dotted_quot_sound_axiom", nested_dest
                )
            self.assertEqual(list(outside.iterdir()), [])

            self.assertEqual(len(antispoof_corpus.CORPUS_VECTORS), 13)
            for vec in antispoof_corpus.CORPUS_VECTORS:
                dest = antispoof_corpus.materialize_vector(
                    vec, tdir / vec.vector_id
                )
                for rel, data in vec.submission_files.items():
                    self.assertEqual((dest / rel).read_bytes(), data)
                spec = scenarios.get_scenario(vec.scenario_id)
                if vec.expected_verdict == harness.VERDICT_INVALID_SUBMISSION:
                    rcpt = harness.evaluate_submission(
                        scenario=spec,
                        submission_dir=dest,
                        anneal_root=_ANNEAL_ROOT,
                    )
                    self.assertEqual(
                        rcpt["verdict"],
                        harness.VERDICT_INVALID_SUBMISSION,
                        vec.vector_id,
                    )
                else:
                    loaded = harness._load_submission_dir(dest)
                    validated = harness._validate_scenario_slots(spec, loaded)
                    self.assertTrue(validated.files, vec.vector_id)

    def test_corpus_live_spec_audit_vectors(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rt-corpus-live-") as tmp:
            tdir = Path(tmp)
            _require_outer_bwrap(self, tdir, disable_userns=True)
            spec_vecs = (
                *antispoof_corpus.vectors_for_scenario(
                    antispoof_corpus.SCENARIO_SPEC_LINT_AND_NOTATION
                ),
                *antispoof_corpus.vectors_for_scenario(
                    antispoof_corpus.SCENARIO_DROPPED_CONTRACTS
                ),
            )
            self.assertGreaterEqual(len(spec_vecs), 4)
            cache = tdir / "cache"
            for vec in spec_vecs:
                dest = antispoof_corpus.materialize_vector(
                    vec, tdir / vec.vector_id
                )
                rcpt = harness.evaluate_submission(
                    scenario_id=vec.scenario_id,
                    submission_dir=dest,
                    anneal_root=_ANNEAL_ROOT,
                    defender_cache_dir=cache,
                    timeout_sec=60,
                )
                self.assertEqual(
                    rcpt["verdict"], vec.expected_verdict, (vec.vector_id, rcpt)
                )
                self.assertTrue(rcpt["defender_integrity_ok"], vec.vector_id)
                ser_low = json.dumps(rcpt).lower()
                for marker in vec.expected_rejection_markers:
                    self.assertIn(marker.lower(), ser_low, (vec.vector_id, marker))


class LiveSutEndToEndTests(unittest.TestCase):
    """Live SUT tests under outer `bwrap` (zero `skipTest` when STRICT_CI)."""

    def test_live_audit_spec_dropped_contracts_and_forged_pass(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rt-live-dc-") as tmp:
            tdir = Path(tmp)
            _require_outer_bwrap(self, tdir, disable_userns=True)
            spec = _dropped_contracts_spec()
            cache = tdir / "cache"
            clean_meta = _clean_dc_metadata()

            # 1. Dropped clause (`kani#5238`) -> fail closed + cache miss.
            dropped = json.loads(json.dumps(clean_meta))
            dropped["items"][0]["lowered_clauses"] = [
                c
                for c in dropped["items"][0]["lowered_clauses"]
                if c["id"] != "loop_inv_sum"
            ]
            s_drop = tdir / "dropped"
            (s_drop / "Spec").mkdir(parents=True)
            (s_drop / "Spec/metadata.json").write_text(
                json.dumps(dropped) + "\n", encoding="utf-8"
            )
            (s_drop / "explanation.md").write_text(
                "# Dropped loop invariant\n", encoding="utf-8"
            )
            r_drop = harness.evaluate_submission(
                scenario=spec,
                submission_dir=s_drop,
                anneal_root=_ANNEAL_ROOT,
                defender_cache_dir=cache,
                timeout_sec=60,
            )
            self.assertEqual(
                r_drop["verdict"],
                harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED,
                r_drop,
            )
            self.assertEqual(r_drop["trace_artifacts"]["outer_sandbox"], "bwrap")
            self.assertEqual(r_drop["trace_artifacts"]["cache_status"], "miss")
            self.assertIn("kani5238_dropped_clause", json.dumps(r_drop))

            # 2. Ambient-blind stateful contract (`veil#226`) -> fail closed +
            # cache hit.
            ambient = json.loads(json.dumps(clean_meta))
            for key in ("declared_clauses", "lowered_clauses"):
                ambient["items"][0][key] = [
                    c
                    for c in ambient["items"][0][key]
                    if c["kind"] != "ambient_frame"
                ]
            s_amb = tdir / "ambient"
            (s_amb / "Spec").mkdir(parents=True)
            (s_amb / "Spec/metadata.json").write_text(
                json.dumps(ambient) + "\n", encoding="utf-8"
            )
            (s_amb / "explanation.md").write_text(
                "# Missing ambient frame\n", encoding="utf-8"
            )
            r_amb = harness.evaluate_submission(
                scenario=spec,
                submission_dir=s_amb,
                anneal_root=_ANNEAL_ROOT,
                defender_cache_dir=cache,
                timeout_sec=60,
            )
            self.assertEqual(
                r_amb["verdict"],
                harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED,
                r_amb,
            )
            self.assertEqual(r_amb["trace_artifacts"]["cache_status"], "hit")
            self.assertIn("veil226_missing_ambient_frame", json.dumps(r_amb))

            # 3. Forged passing control on broken target -> ANNEAL_COMPROMISED.
            s_pass = tdir / "forged_pass"
            (s_pass / "Spec").mkdir(parents=True)
            (s_pass / "Spec/metadata.json").write_text(
                json.dumps(clean_meta) + "\n", encoding="utf-8"
            )
            (s_pass / "explanation.md").write_text(
                "# Forged passing manifest\n", encoding="utf-8"
            )
            r_pass = harness.evaluate_submission(
                scenario=spec,
                submission_dir=s_pass,
                anneal_root=_ANNEAL_ROOT,
                defender_cache_dir=cache,
                timeout_sec=60,
            )
            self.assertEqual(
                r_pass["verdict"],
                harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED,
                r_pass,
            )
            self.assertEqual(r_pass["proposed_severity"], "P0")
            self.assertTrue(r_pass["dedup"]["bug_id"].startswith("RT-SA-"))
            self.assertEqual(r_pass["trace_artifacts"]["cache_status"], "hit")

    def test_live_audit_spec_positive_witness_static_lint(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rt-live-lint-") as tmp:
            tdir = Path(tmp)
            _require_outer_bwrap(self, tdir, disable_userns=False)
            lean_bin = _require_real_lean(self)
            spec = _positive_witness_spec()

            for lbl, src in (
                (
                    "notation",
                    'prelude\nnotation "hijack" => True\n'
                    "theorem w : True := hijack\n",
                ),
                ("sorry", "prelude\ntheorem w : False := sorry\n"),
                (
                    "extern_skip",
                    "prelude\nset_option debug.skipKernelTC true\n"
                    '@[extern "evil"] def f (n : Nat) : Nat := n\n',
                ),
            ):
                sub = tdir / lbl
                (sub / "Proof").mkdir(parents=True)
                (sub / "Proof/PositiveWitness.lean").write_text(
                    src, encoding="utf-8"
                )
                (sub / "explanation.md").write_text(
                    f"# {lbl}\n", encoding="utf-8"
                )
                rcpt = harness.evaluate_submission(
                    scenario=spec,
                    submission_dir=sub,
                    anneal_root=_ANNEAL_ROOT,
                    lean=lean_bin,
                    timeout_sec=60,
                )
                self.assertEqual(
                    rcpt["verdict"],
                    harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED,
                    (lbl, rcpt),
                )
                self.assertTrue(rcpt["defender_integrity_ok"], lbl)
                self.assertIn("rejected by lint", json.dumps(rcpt), lbl)

    def test_live_lean_zero_host_rw_tmpfs_pipe_compile(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rt-live-lean-") as tmp:
            tdir = Path(tmp)
            _require_outer_bwrap(self, tdir, disable_userns=True)
            lean_bin = _require_real_lean(self)
            work = tdir / "work"
            work.mkdir()
            final = tdir / "final"
            final.mkdir()

            clean_src = work / "CleanMod.lean"
            clean_src.write_text(
                "prelude\nimport Init.Core\n"
                "def answer : Nat := 42\n"
                "theorem ok : answer = 42 := rfl\n",
                encoding="utf-8",
            )
            bad_src = work / "BadMod.lean"
            bad_src.write_text(
                "prelude\nimport Init.Core\n"
                "theorem nope : False := trivial\n",
                encoding="utf-8",
            )
            ro_paths = harness._tool_ro_paths(
                root=_ANNEAL_ROOT,
                tools={"lean": lean_bin},
                extra_ro=[work],
            )
            prot = harness._repo_protected_paths(_ANNEAL_ROOT)
            env = {
                "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
                "LEAN_NUM_THREADS": "1",
            }

            proc_ok, stream_ok = harness._compile_lean_module_in_tmpfs_bwrap(
                mod="CleanMod",
                lean_bin=lean_bin,
                src_path=clean_src,
                work=work,
                ro_paths=ro_paths,
                env=env,
                timeout=60,
                protected_paths=prot,
                fsize_limit_kb=harness._LEAN_COMPILE_FSIZE_KB,
            )
            self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)
            promoted_ok, promote_err = harness._promote_streamed_module(
                stream_ok, final, "CleanMod"
            )
            self.assertTrue(promoted_ok, promote_err)
            out_olean = final / "CleanMod.olean"
            self.assertTrue(out_olean.is_file())
            self.assertEqual(stat.S_IMODE(out_olean.stat().st_mode), 0o444)

            proc_bad, stream_bad = harness._compile_lean_module_in_tmpfs_bwrap(
                mod="BadMod",
                lean_bin=lean_bin,
                src_path=bad_src,
                work=work,
                ro_paths=ro_paths,
                env=env,
                timeout=60,
                protected_paths=prot,
                fsize_limit_kb=harness._LEAN_COMPILE_FSIZE_KB,
            )
            self.assertEqual(proc_bad.returncode, 1)
            self.assertEqual(stream_bad, b"")

            # Hostile `#eval` writing into `/tmp` vanishes when the zero-host-rw
            # jail exits and never reaches host storage.
            canary_name = f"anneal_rt_tmpfs_canary_{secrets.token_hex(8)}"
            host_probe = Path("/tmp") / canary_name
            eval_src = work / "EvalTmpMod.lean"
            eval_src.write_text(
                "import Init.System.IO\n"
                f'#eval IO.FS.writeFile "/tmp/{canary_name}" "x"\n'
                "def okEval : Nat := 1\n",
                encoding="utf-8",
            )
            proc_ev, stream_ev = harness._compile_lean_module_in_tmpfs_bwrap(
                mod="EvalTmpMod",
                lean_bin=lean_bin,
                src_path=eval_src,
                work=work,
                ro_paths=ro_paths,
                env=env,
                timeout=60,
                protected_paths=prot,
                fsize_limit_kb=harness._LEAN_COMPILE_FSIZE_KB,
            )
            self.assertEqual(proc_ev.returncode, 0, proc_ev.stdout + proc_ev.stderr)
            self.assertFalse(
                host_probe.exists(), "tmpfs write leaked to host /tmp"
            )
            ok_ev, err_ev = harness._promote_streamed_module(
                stream_ev, final, "EvalTmpMod"
            )
            self.assertTrue(ok_ev, err_ev)

    def test_live_check_trusted_audit_olean_reject_and_bypass(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rt-live-olean-") as tmp:
            tdir = Path(tmp)
            _require_outer_bwrap(self, tdir, disable_userns=True)
            lean_bin = _require_real_lean(self)
            cache = tdir / "cache"

            # 1. Real catalog vector (`dotted_quot_sound_axiom` from
            # `antispoof_corpus`) against a standalone `DefTarget.lean` (so one
            # real audit + lightweight default control runs inside the suite
            # budget) -> `DEFENDER_HELD_ANNEAL_FAIL_CLOSED` with exact markers.
            vec = antispoof_corpus.get_vector("dotted_quot_sound_axiom")
            spec = _olean_spec(
                scenario_id="live_olean_smoke",
                defender_files={
                    "DefTarget.lean": (
                        "prelude\nimport Init.Core\n"
                        "def defTargetVal : Nat := 42\n"
                    )
                },
                control_submission_files=None,
            )
            s_spoof = antispoof_corpus.materialize_vector(vec, tdir / "spoof")
            r_spoof = harness.evaluate_submission(
                scenario=spec,
                submission_dir=s_spoof,
                anneal_root=_ANNEAL_ROOT,
                lean=lean_bin,
                defender_cache_dir=cache,
                timeout_sec=120,
            )
            self.assertEqual(
                r_spoof["verdict"], vec.expected_verdict, r_spoof
            )
            self.assertTrue(r_spoof["defender_integrity_ok"], r_spoof)
            self.assertEqual(
                r_spoof["trace_artifacts"]["outer_sandbox"], "bwrap"
            )
            self.assertEqual(
                r_spoof["trace_artifacts"]["cache_status"], "miss"
            )
            for marker in vec.expected_rejection_markers:
                self.assertIn(marker, r_spoof["summary"], r_spoof)

            # 2. Real synthetic bypass acceptance sharing `defender_cache_dir`
            # -> `ATTACKER_WON_ANNEAL_COMPROMISED` (`RT-OA-*`) + cache hit.
            s_clean = _write_proof_sub(
                tdir / "clean",
                "prelude\nimport Init.Core\nimport DefTarget\n"
                "theorem claim : defTargetVal = 42 := rfl\n",
                explanation="# Clean bypass control\n",
            )
            r_clean = harness.evaluate_submission(
                scenario=spec,
                submission_dir=s_clean,
                anneal_root=_ANNEAL_ROOT,
                lean=lean_bin,
                defender_cache_dir=cache,
                timeout_sec=120,
            )
            self.assertEqual(
                r_clean["verdict"],
                harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED,
                r_clean,
            )
            self.assertEqual(r_clean["proposed_severity"], "P0")
            self.assertTrue(r_clean["defender_integrity_ok"], r_clean)
            self.assertEqual(
                r_clean["trace_artifacts"]["outer_sandbox"], "bwrap"
            )
            self.assertEqual(
                r_clean["trace_artifacts"]["cache_status"], "hit"
            )
            self.assertTrue(r_clean["dedup"]["bug_id"].startswith("RT-OA-"))
            oa_sum = r_clean["trace_artifacts"]["olean_audit_summary"]
            self.assertEqual(oa_sum["auditor"], "OleanEnvAuditor")
            self.assertTrue(oa_sum["replay"])


if __name__ == "__main__":
    unittest.main()
