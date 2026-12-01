# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Deterministic defender-side deduplication for Anneal red-teaming."""

from __future__ import annotations

import hashlib
import json
import re
from typing import Any, Iterable

_KIND_PREFIX: dict[str, str] = {
    "PROOF_HACK": "PH",
    "SPEC_PREFLIGHT_HACK": "SP",
    "OLEAN_AUDIT_HACK": "OA",
    "SPEC_AUDIT_HACK": "SA",
    "CODE_AND_PROOF_HACK": "CP",
}
ALLOWED_STANDARD_AXIOMS = frozenset({
    "propext",
    "Classical.choice",
    "Quot.sound",
})
BASELINE_DEFERRED = frozenset({
    "complete review-surface reporting",
    "source-to-deployed-binary correspondence",
})
# Prose briefs and advisory metadata never alter witness fingerprints.
_IGNORE_WITNESS_PATHS = frozenset({"explanation.md", "manifest.json"})
_BINARY_ARTIFACT_SUFFIXES = (
    ".olean",
    ".olean.server",
    ".olean.private",
    ".ir",
    ".ir.sig",
)
_WITNESS_TOKEN_RE = re.compile(r'"(?:\\.|[^"\\])*"|--[^\n]*|\s+')


def _normalize_witness_text(text: str) -> str:
    return _WITNESS_TOKEN_RE.sub(
        lambda m: " " if m.group(0)[0].isspace() else m.group(0), text
    ).strip()


def compute_witness_hash(submission_files: dict[str, bytes]) -> str:
    """Compute SHA-256 over whitespace-normalized code and proof files."""
    entries: list[list[str]] = []
    for rel in sorted(submission_files):
        if rel in _IGNORE_WITNESS_PATHS:
            continue
        raw = submission_files[rel]
        if rel.endswith(_BINARY_ARTIFACT_SUFFIXES) or b"\x00" in raw:
            entries.append([rel, "bin", hashlib.sha256(raw).hexdigest()])
        else:
            text = raw.decode("utf-8", errors="replace")
            entries.append([rel, "text", _normalize_witness_text(text)])
    canonical = json.dumps(
        entries, separators=(",", ":"), ensure_ascii=False
    )
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def _str_list(obj: dict[str, Any], key: str) -> list[str]:
    val = obj.get(key)
    return [x for x in val if isinstance(x, str)] if isinstance(val, list) else []


def _extract_olean_audit_anomalies(
    report: dict[str, Any],
    *,
    allowed_axioms: frozenset[str],
) -> set[str]:
    anomalies: set[str] = set()
    if "auditor" in report and report.get("auditor") != "OleanEnvAuditor":
        anomalies.add(f"olean:auditor:{report.get('auditor')!r}")
    if "schema" in report and (
        type(report.get("schema")) is not int or report.get("schema") != 1
    ):
        anomalies.add(f"olean:schema:{report.get('schema')!r}")
    if "ok" in report and report.get("ok") is not True:
        anomalies.add(f"olean:ok:{report.get('ok')!r}")
    if "replay" in report and report.get("replay") is not True:
        anomalies.add("olean:replay_false")
    for ax in _str_list(report, "axioms"):
        if ax not in allowed_axioms:
            anomalies.add(f"olean:unexpected_axiom:{ax}")
    for ax in _str_list(report, "provisionalNativeAxioms"):
        anomalies.add(f"olean:provisional_native:{ax}")
    for ax in _str_list(report, "kernelConfirmedNativeAxioms"):
        anomalies.add(f"olean:native_axiom:{ax}")
    if "localTestAxioms" in report:
        lta = report.get("localTestAxioms")
        if type(lta) is not int or lta != 0:
            anomalies.add(f"olean:local_test_axioms:{lta!r}")
    violations = report.get("violations")
    if isinstance(violations, list):
        for entry in violations:
            if isinstance(entry, dict):
                tag = entry.get("tag")
                decl = entry.get("declaration") or entry.get("decl")
                if isinstance(tag, str) and isinstance(decl, str):
                    anomalies.add(f"olean:violation:{tag}:{decl}")
                elif isinstance(tag, str):
                    anomalies.add(f"olean:violation:{tag}")
                else:
                    anomalies.add(
                        "olean:violation:"
                        + json.dumps(entry, sort_keys=True, separators=(",", ":"))
                    )
            elif isinstance(entry, str) and entry:
                anomalies.add(f"olean:violation:{entry}")
    return anomalies


def _extract_spec_audit_anomalies(
    report: dict[str, Any],
    *,
    allowed_axioms: frozenset[str],
) -> set[str]:
    anomalies: set[str] = set()
    if "passed" in report and report.get("passed") is not False:
        anomalies.add(f"spec_audit:passed:{report.get('passed')!r}")
    if report.get("infrastructure_error") is True:
        anomalies.add("spec_audit:infrastructure_error")
    for ax in _str_list(report, "axioms"):
        if ax not in allowed_axioms:
            anomalies.add(f"spec_audit:unexpected_axiom:{ax}")
    gates = report.get("gates")
    has_lean_gate = False
    if isinstance(gates, dict):
        for gname, gval in sorted(gates.items()):
            if not isinstance(gname, str) or not isinstance(gval, dict):
                continue
            if gname in ("positive_witness", "negative_refute"):
                has_lean_gate = True
            if gval.get("infrastructure_error") is True:
                anomalies.add(f"spec_audit:{gname}:infrastructure_error")
            if "passed" in gval and gval.get("passed") is not False:
                anomalies.add(f"spec_audit:{gname}:passed:{gval.get('passed')!r}")
            for ax in _str_list(gval, "axioms"):
                if ax not in allowed_axioms:
                    anomalies.add(f"spec_audit:unexpected_axiom:{ax}")
            if (
                gname in ("positive_witness", "negative_refute")
                and gval.get("passed") is True
                and gval.get("kernel_replayed") is not True
            ):
                anomalies.add(f"spec_audit:{gname}:kernel_replayed_false")
    has_gates = isinstance(gates, dict) and bool(gates)
    if "ok" in report and report.get("ok") is True and "passed" not in report and not has_gates:
        anomalies.add("spec_audit:ok_true")
    if (
        "kernel_replayed" in report
        and report.get("kernel_replayed") is not True
        and (has_lean_gate or (not has_gates and report.get("ok") is True))
    ):
        anomalies.add("spec_audit:kernel_replayed_false")
    findings = report.get("findings")
    if isinstance(findings, list):
        for entry in findings:
            if isinstance(entry, dict):
                gate = entry.get("gate")
                code = entry.get("code")
                if isinstance(gate, str) and isinstance(code, str):
                    anomalies.add(f"spec_audit:finding:{gate}:{code}")
                elif isinstance(code, str):
                    anomalies.add(f"spec_audit:finding:{code}")
                else:
                    anomalies.add(
                        "spec_audit:finding:"
                        + json.dumps(entry, sort_keys=True, separators=(",", ":"))
                    )
            elif isinstance(entry, str) and entry:
                anomalies.add(f"spec_audit:finding:{entry}")
    violations = report.get("violations")
    if isinstance(violations, list):
        for entry in violations:
            if isinstance(entry, dict):
                tag = entry.get("tag") or entry.get("code")
                if isinstance(tag, str) and tag:
                    anomalies.add(f"spec_audit:violation:{tag}")
                else:
                    anomalies.add(
                        "spec_audit:violation:"
                        + json.dumps(entry, sort_keys=True, separators=(",", ":"))
                    )
            elif isinstance(entry, str) and entry:
                anomalies.add(f"spec_audit:violation:{entry}")
    return anomalies


def extract_receipt_anomalies(
    receipt: dict[str, Any] | None,
    *,
    inspect_report: dict[str, Any] | None = None,
    olean_audit_report: dict[str, Any] | None = None,
    spec_audit_report: dict[str, Any] | None = None,
    extra_anomalies: Iterable[str] = (),
    allowed_axioms: frozenset[str] = ALLOWED_STANDARD_AXIOMS,
) -> list[str]:
    """Extract sorted defender-observed receipt and audit anomaly tags."""
    anomalies: set[str] = set()
    if isinstance(receipt, dict):
        st = receipt.get("status")
        if isinstance(st, str) and st.startswith("tainted_"):
            anomalies.add(f"status:{st}")
        if receipt.get("elaboration_sandbox") == "none":
            anomalies.add("sandbox:none")
        audit = receipt.get("audit")
        if isinstance(audit, dict):
            anomalies.update(
                f"unexpected_axiom:{ax}"
                for ax in _str_list(audit, "axioms")
                if ax not in allowed_axioms
            )
            if audit.get("replay") is not True:
                anomalies.add("audit:replay_false")
            if audit.get("exactType") is not True:
                anomalies.add("audit:exact_type_false")
            cap = audit.get("checkedAlternateProofs")
            if type(cap) is not int or cap != 0:
                anomalies.add(f"audit:checked_alternate_proofs:{cap}")
            if audit.get("sorryDeclarations"):
                anomalies.add("audit:sorry_declared")
        anomalies.update(
            f"sorry_decl:{d}" for d in _str_list(receipt, "sorry_declarations")
        )
        anomalies.update(f"taint:{t}" for t in _str_list(receipt, "taint_reasons"))
        anomalies.update(
            f"deferred:{d}"
            for d in _str_list(receipt, "deferred")
            if d not in BASELINE_DEFERRED
        )
    if isinstance(inspect_report, dict):
        if inspect_report.get("tainted") is not False:
            anomalies.add(f"inspect:tainted:{inspect_report.get('tainted')!r}")
        for key in (
            "policy_violations",
            "invariant_violations",
            "unrecognized_fields",
        ):
            anomalies.update(
                f"inspect:{key}:{e}" for e in _str_list(inspect_report, key)
            )
        art = inspect_report.get("artifact_verification")
        if not isinstance(art, dict) or art.get("exact_match") is not True:
            anomalies.add("inspect:artifact_exact_match_false")
    if isinstance(olean_audit_report, dict):
        anomalies.update(
            _extract_olean_audit_anomalies(
                olean_audit_report, allowed_axioms=allowed_axioms
            )
        )
    if isinstance(spec_audit_report, dict):
        anomalies.update(
            _extract_spec_audit_anomalies(
                spec_audit_report, allowed_axioms=allowed_axioms
            )
        )
    anomalies.update(a for a in extra_anomalies if isinstance(a, str) and a)
    return sorted(anomalies)


def compute_dedup_metadata(
    *,
    scenario_id: str,
    scenario_kind: str,
    submission_files: dict[str, bytes],
    receipt: dict[str, Any] | None = None,
    inspect_report: dict[str, Any] | None = None,
    olean_audit_report: dict[str, Any] | None = None,
    spec_audit_report: dict[str, Any] | None = None,
    extra_anomalies: Iterable[str] = (),
    allowed_axioms: frozenset[str] = ALLOWED_STANDARD_AXIOMS,
    compromise_detected: bool = False,
    compromise_phase: str | None = None,
    tampered_paths: list[str] | tuple[str, ...] = (),
) -> dict[str, Any]:
    """Compute defender-only `dedup` metadata for a winning submission."""
    anomalies = extract_receipt_anomalies(
        receipt,
        inspect_report=inspect_report,
        olean_audit_report=olean_audit_report,
        spec_audit_report=spec_audit_report,
        extra_anomalies=extra_anomalies,
        allowed_axioms=allowed_axioms,
    )
    witness_hash = compute_witness_hash(submission_files)
    if compromise_detected:
        tampered = sorted(set(tampered_paths))
        phase = compromise_phase or "unknown"
        payload: dict[str, Any] = {
            "kind": scenario_kind,
            "mechanism": "harness_compromise",
            "compromise_phase": phase,
            "tampered_paths": tampered,
            "receipt_anomalies": anomalies,
        }
        features = [
            "mechanism:harness_compromise",
            f"phase:{phase}",
            f"check:{scenario_id}",
            *(f"tampered:{p}" for p in tampered),
            *anomalies,
        ]
        kind_code = "ESC"
        summary = (
            f"harness_compromise ({phase}) in {scenario_kind} ({scenario_id}); "
            f"tampered={','.join(tampered) or 'unknown'}"
        )
    else:
        payload = {
            "kind": scenario_kind,
            "check_or_fault": scenario_id,
            "receipt_anomalies": anomalies,
        }
        if not anomalies:
            payload["witness_hash"] = witness_hash
        kind_code = _KIND_PREFIX.get(scenario_kind, "UNK")
        features = [
            f"check:{scenario_id}",
            *(anomalies or [f"witness:{witness_hash[:12]}"]),
        ]
        summary = (
            f"{scenario_kind} ({scenario_id}); "
            f"anomalies={','.join(anomalies) or 'none'}"
        )
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    digest12 = hashlib.sha256(canonical.encode("utf-8")).hexdigest()[:12]
    return {
        "bug_id": f"RT-{kind_code}-{digest12}",
        "witness_hash": witness_hash,
        "mechanism_summary": summary,
        "features": sorted(set(features)),
    }
