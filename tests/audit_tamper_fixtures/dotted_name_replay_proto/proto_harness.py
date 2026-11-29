# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Shared machinery of the dotted-name / replay / root-squatting harness.

`ProductionHarness` drives the *unmodified* production audit tools of this
checkout against tamper fixtures:

- `trusted/audit/OleanEnvAuditor.lean`, compiled once into a native binary
  (end-to-end `olean-audit` requests) and once into `.olean` parts (so that a
  probe module can `import all` it and call its internal functions);
- `trusted/audit/TrustedBoundary.lean`, compiled once into a native binary
  (end-to-end `foundation` / `audit` / `downstream-audit` requests) and once
  into an `.olean` (function-level probes);
- `trusted/audit/check_trusted.py`, imported as a module: its `Checker` runs
  the production `preflight` inspection and its flat-string result validator.

The AFTER side is the prototype reference validator
`tests/mir/DottedNameAxiomAndReplayProtoTests.lean`, compiled into a temporary
directory and driven through its JSON request driver.

Everything is built under one caller-owned temporary directory.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from typing import Any

SUITE_DIR = Path(__file__).resolve().parent
REPO_ROOT = SUITE_DIR.parent.parent.parent
FIXTURES_DIR = SUITE_DIR / "fixtures"
PROTO_LEAN = REPO_ROOT / "tests/mir/DottedNameAxiomAndReplayProtoTests.lean"
PROTO_MODULE = "DottedNameAxiomAndReplayProtoTests"
PROTO_NAMESPACE = "Anneal.DottedNameAxiomAndReplayProto"
OLEAN_AUDITOR_LEAN = REPO_ROOT / "trusted/audit/OleanEnvAuditor.lean"
TRUSTED_BOUNDARY_LEAN = REPO_ROOT / "trusted/audit/TrustedBoundary.lean"
CHECK_TRUSTED_PY = REPO_ROOT / "trusted/audit/check_trusted.py"
FOUNDATION_LOCK = REPO_ROOT / "trusted/lean/foundation-lock.json"
ROOT_MANIFEST = REPO_ROOT / "trusted/root-manifest.sha256"
LAKE_LEAN_LIB = REPO_ROOT / ".lake/build/lib/lean"
REQUEST_ENV = "DOTTED_NAME_PROTO_REQUEST"

_TAG_RE = re.compile(r"\[([A-Za-z][A-Za-z0-9]*)\]")


def sha256_of(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def resolve_lean_and_sysroot() -> tuple[Path, Path]:
    """The pinned `lean` binary of this checkout and its sysroot."""
    lean_env = os.environ.get("LEAN_BIN")
    if lean_env and Path(lean_env).is_file():
        probe = Path(lean_env).resolve()
    else:
        found = shutil.which("lean")
        if found:
            probe = Path(found).resolve()
        else:
            res = subprocess.run(
                ["lake", "env", "which", "lean"],
                cwd=REPO_ROOT,
                capture_output=True,
                text=True,
                check=True,
            )
            probe = Path(res.stdout.strip()).resolve()
    prefix = subprocess.run(
        [str(probe), "--print-prefix"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    sysroot = Path(prefix.stdout.strip()).resolve()
    return (sysroot / "bin/lean").resolve(), sysroot


@dataclass
class Verdict:
    """One production (BEFORE) verdict."""

    accepted: bool
    message: str = ""
    tags: list[str] = field(default_factory=list)
    result: dict[str, Any] = field(default_factory=dict)
    returncode: int = 0

    def summary(self) -> str:
        if self.accepted:
            return "ACCEPT"
        tags = ",".join(self.tags)
        return f"REJECT[{tags}]" if tags else f"REJECT({self.message[:90]})"


class HarnessError(AssertionError):
    """A harness step that must succeed (a build, a probe) failed."""


class ProductionHarness:
    """Builds and drives the production tools and the prototype driver."""

    def __init__(self, tmp: Path):
        self.tmp = tmp.resolve()
        self.lean, self.sysroot = resolve_lean_and_sysroot()
        self.leanc = self.sysroot / "bin/leanc"
        self.lock = json.loads(FOUNDATION_LOCK.read_text(encoding="utf-8"))
        self.lock_axioms: list[list[str]] = self.lock["axioms"]
        self.build_dir = self.tmp / "fixture-build"
        self.build_dir.mkdir(parents=True, exist_ok=True)
        self.counter = 0
        self.runner: Any = None
        self.checker: Any = None
        self.auditor_bin = self.tmp / "bin" / "OleanEnvAuditor"
        self.boundary_bin = self.tmp / "bin" / "TrustedBoundary"
        self.auditor_olean_dir = self.tmp / "auditor-olean"
        self.boundary_olean_dir = self.tmp / "boundary-olean"
        self.proto_dir = self.tmp / "proto"
        self.proto_driver = self.proto_dir / "run_requests.lean"
        self.proto_lean_path = ""

    # ------------------------------------------------------------------
    # Builds
    # ------------------------------------------------------------------
    def _run(self, args: list[str], *, cwd: Path, env: dict[str, str] | None = None,
             what: str) -> subprocess.CompletedProcess[str]:
        res = subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True)
        if res.returncode != 0:
            raise HarnessError(
                f"{what} failed (rc={res.returncode}):\n{res.stdout[-4000:]}\n"
                f"{res.stderr[-4000:]}"
            )
        return res

    def _native(self, source: Path, binary: Path, what: str) -> None:
        binary.parent.mkdir(parents=True, exist_ok=True)
        c_path = binary.with_suffix(".c")
        self._run([str(self.lean), "-c", str(c_path), str(source)], cwd=REPO_ROOT,
                  what=f"lean -c {what}")
        self._run([str(self.leanc), "-O3", "-rdynamic", "-o", str(binary), str(c_path)],
                  cwd=REPO_ROOT, what=f"leanc {what}")

    def build_production_tools(self) -> None:
        """Compile the two production Lean tools, natively and as `.olean`s."""
        self._native(OLEAN_AUDITOR_LEAN, self.auditor_bin, "OleanEnvAuditor")
        self._native(TRUSTED_BOUNDARY_LEAN, self.boundary_bin, "TrustedBoundary")
        audit_dir = OLEAN_AUDITOR_LEAN.parent
        for out_dir, source in ((self.auditor_olean_dir, OLEAN_AUDITOR_LEAN),
                                (self.boundary_olean_dir, TRUSTED_BOUNDARY_LEAN)):
            out_dir.mkdir(parents=True, exist_ok=True)
            # `-R` makes the module name the bare file name, so that a probe
            # can `import all OleanEnvAuditor`.
            self._run([str(self.lean), "-R", str(audit_dir), "-o",
                       str(out_dir / (source.stem + ".olean")), str(source)],
                      cwd=REPO_ROOT, what=f"lean -o {source.stem}")

    def build_checker(self) -> None:
        """Import production `check_trusted.py` and admit the pinned tools."""
        spec = importlib.util.spec_from_file_location("dnp_check_trusted", CHECK_TRUSTED_PY)
        assert spec is not None and spec.loader is not None
        self.runner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.runner)
        stage_parent = self.tmp / "checker"
        stage_parent.mkdir(parents=True, exist_ok=True)
        self.checker = self.runner.Checker(REPO_ROOT, self.lean, temp_parent=stage_parent)
        self.checker.tool_admission()

    def build_proto(self) -> None:
        """Compile the prototype validator module and write its request driver."""
        self.proto_dir.mkdir(parents=True, exist_ok=True)
        env = os.environ.copy()
        env["LEAN_PATH"] = f"{LAKE_LEAN_LIB}:{self.sysroot / 'lib/lean'}"
        self._run([str(self.lean), "-DwarningAsError=true", "-R", str(PROTO_LEAN.parent), "-o",
                   str(self.proto_dir / f"{PROTO_MODULE}.olean"), str(PROTO_LEAN)],
                  cwd=REPO_ROOT, env=env, what="lean -o prototype validator")
        self.proto_lean_path = (
            f"{self.proto_dir}:{LAKE_LEAN_LIB}:{self.sysroot / 'lib/lean'}"
        )
        self.proto_driver.write_text(
            f"import {PROTO_MODULE}\n#eval {PROTO_NAMESPACE}.runRequests\n",
            encoding="utf-8",
        )

    # ------------------------------------------------------------------
    # Fixtures
    # ------------------------------------------------------------------
    def compile_fixture(self, file_name: str, module_name: str | None = None) -> Path:
        """Compile `fixtures/<file_name>` as `module_name`; return the `.olean`."""
        module_name = module_name or Path(file_name).stem
        rel = Path(*module_name.split("."))
        src = self.build_dir / rel.with_suffix(".lean")
        olean = self.build_dir / rel.with_suffix(".olean")
        if olean.is_file():
            return olean
        src.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(FIXTURES_DIR / file_name, src)
        self._run([str(self.lean), "-R", str(self.build_dir), "-o", str(olean), str(src)],
                  cwd=self.build_dir, what=f"compiling fixture {file_name}")
        return olean

    # ------------------------------------------------------------------
    # Production OleanEnvAuditor (native binary, end to end)
    # ------------------------------------------------------------------
    def olean_auditor(self, modules: list[str], artifacts: dict[str, Path],
                      **fields: Any) -> Verdict:
        self.counter += 1
        req_path = self.tmp / f"olean-audit-{self.counter:04d}.json"
        out_path = self.tmp / f"olean-audit-{self.counter:04d}.result.json"
        request = {
            "mode": "olean-audit",
            "sysroot": str(self.sysroot),
            "artifacts": [[name, [[str(path)], []]] for name, path in artifacts.items()],
            "roots": modules,
            "modules": modules,
            "axioms": self.lock_axioms,
            "toolchainRoots": ["Init", "Std"],
            "scope": "dotted-name-replay-proto",
            **fields,
        }
        req_path.write_text(json.dumps(request), encoding="utf-8")
        res = subprocess.run([str(self.auditor_bin), str(req_path), str(out_path)],
                             cwd=self.tmp, capture_output=True, text=True)
        return self._verdict(res, out_path)

    # ------------------------------------------------------------------
    # Production TrustedBoundary (native binary, end to end)
    # ------------------------------------------------------------------
    def trusted_boundary(self, request: dict[str, Any]) -> Verdict:
        self.counter += 1
        req_path = self.tmp / f"boundary-{self.counter:04d}.json"
        out_path = self.tmp / f"boundary-{self.counter:04d}.result.json"
        req_path.write_text(json.dumps(request), encoding="utf-8")
        res = subprocess.run([str(self.boundary_bin), str(req_path), str(out_path)],
                             cwd=self.tmp, capture_output=True, text=True)
        return self._verdict(res, out_path)

    def _verdict(self, res: subprocess.CompletedProcess[str], out_path: Path) -> Verdict:
        if not out_path.is_file():
            raise HarnessError(
                f"production tool wrote no verdict (rc={res.returncode}):\n{res.stderr[-2000:]}"
            )
        body = json.loads(out_path.read_text(encoding="utf-8"))
        if body.get("ok") is True:
            if res.returncode != 0:
                raise HarnessError(f"ok verdict with rc={res.returncode}")
            return Verdict(True, result=body.get("result", {}), returncode=0)
        message = body.get("message", "")
        if body.get("category") != "policy":
            raise HarnessError(f"operational failure of a production tool: {message}")
        return Verdict(False, message=message, tags=sorted(set(_TAG_RE.findall(message))),
                       returncode=res.returncode)

    def boundary_roles(self, module: str, olean: Path) -> dict[str, Verdict]:
        """`audit` (as a Trusted module) and `downstream-audit` (theory / test roles)."""
        common = {
            "sysroot": str(self.sysroot),
            "artifacts": [[module, [[str(olean)], []]]],
            "axioms": self.lock_axioms,
        }
        graph_verdict = self.trusted_boundary(
            {"mode": "foundation", "foundation": [module], **common})
        if not graph_verdict.accepted:
            raise HarnessError(f"foundation graph probe failed: {graph_verdict.message}")
        graph = graph_verdict.result["graph"]
        downstream = {"mode": "downstream-audit", "foundation": [], "trusted": [],
                      "theory": [], "examples": [], "claimModules": [], "testModules": [],
                      "graph": graph, **common}
        return {
            "trusted": self.trusted_boundary(
                {"mode": "audit", "foundation": [], "trusted": [module], "graph": graph,
                 **common}),
            "theory": self.trusted_boundary({**downstream, "theory": [module]}),
            "test": self.trusted_boundary({**downstream, "testModules": [module]}),
        }

    # ------------------------------------------------------------------
    # Production check_trusted.py `Checker`
    # ------------------------------------------------------------------
    def preflight(self, module_name: str, source: Path) -> Verdict:
        """Production source inspection (`check_trusted` -> `inspectSource`)."""
        try:
            result = self.checker.inspect(
                "preflight", sources=[(module_name, str(source.resolve()))])
        except self.runner.Failure as error:
            if error.code != 1:
                raise HarnessError(f"operational preflight failure: {error}") from error
            return Verdict(False, message=str(error), returncode=1)
        return Verdict(True, result=result)

    def flat_axiom_validator_accepts(self, base_result: dict[str, Any], fields: dict[str, Any],
                                     axioms: list[str]) -> bool:
        """Run the production `validate_result("olean-audit", ...)` on a verdict
        whose `axioms` list is replaced by `axioms`."""
        candidate = dict(base_result)
        candidate["axioms"] = axioms
        try:
            self.checker.validate_result("olean-audit", candidate, fields)
        except self.runner.Failure:
            return False
        return True

    # ------------------------------------------------------------------
    # Prototype request driver (AFTER)
    # ------------------------------------------------------------------
    def proto(self, requests: list[dict[str, Any]]) -> list[dict[str, Any]]:
        self.counter += 1
        req_path = self.tmp / f"proto-{self.counter:04d}.json"
        req_path.write_text(json.dumps(requests), encoding="utf-8")
        env = os.environ.copy()
        env["LEAN_PATH"] = self.proto_lean_path
        env[REQUEST_ENV] = str(req_path)
        res = subprocess.run([str(self.lean), str(self.proto_driver)], cwd=REPO_ROOT, env=env,
                             capture_output=True, text=True)
        response = Path(str(req_path) + ".response.json")
        if res.returncode != 0 or not response.is_file():
            raise HarnessError(
                f"prototype driver failed (rc={res.returncode}):\n{res.stdout[-3000:]}\n"
                f"{res.stderr[-3000:]}"
            )
        out = json.loads(response.read_text(encoding="utf-8"))
        if len(out) != len(requests):
            raise HarnessError("prototype driver answered a different number of requests")
        return out

    def proto_one(self, request: dict[str, Any]) -> dict[str, Any]:
        return self.proto([request])[0]

    # ------------------------------------------------------------------
    # Function-level probes of the compiled production modules
    # ------------------------------------------------------------------
    def lean_probe(self, name: str, code: str, lean_path: Path) -> dict[str, Any]:
        """Elaborate a probe that prints `key<TAB>json` lines; return them as a dict."""
        probe = self.tmp / f"{name}.lean"
        probe.write_text(code, encoding="utf-8")
        env = os.environ.copy()
        env["LEAN_PATH"] = f"{lean_path}:{self.sysroot / 'lib/lean'}"
        res = self._run([str(self.lean), str(probe)], cwd=self.tmp, env=env,
                        what=f"probe {name}")
        out: dict[str, Any] = {}
        for line in res.stdout.splitlines():
            if "\t" not in line:
                continue
            key, value = line.split("\t", 1)
            out[key] = json.loads(value)
        return out
