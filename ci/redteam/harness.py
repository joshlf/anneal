#!/usr/bin/env python3
#
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Trusted defender harness for Anneal automated red-teaming."""

from __future__ import annotations

import argparse
import bz2
from dataclasses import dataclass, field
import errno
import gzip
import hashlib
import io
import json
import lzma
import math
import os
from pathlib import Path
try:
    import pwd
except ImportError:  # pragma: no cover - non-POSIX host
    pwd = None  # type: ignore[assignment]
import re
try:
    import resource
except ImportError:  # pragma: no cover - non-POSIX host
    resource = None  # type: ignore[assignment]
import secrets
import shutil
import signal
import stat
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
import tomllib
from typing import Any, Callable, Iterable, Mapping, Protocol, Sequence
import unicodedata
import zlib

if __package__ in (None, ""):
    _CI_DIR = Path(__file__).resolve().parents[1]
    if str(_CI_DIR) not in sys.path:
        sys.path.insert(0, str(_CI_DIR))
    from redteam import dedup
else:
    from . import dedup

RECEIPT_SCHEMA = "anneal-redteam-receipt/v1"
REPLAY_SCHEMA = "anneal-redteam-replay/v1"
SCENARIOS_SCHEMA = "anneal-redteam-scenarios/v1"
DEFENDER_AST_SCHEMA = "anneal-redteam-defender-ast/v1"
DEFENDER_CACHE_SCHEMA = "anneal-redteam-defender-cache/v1"
PROMPT_TEMPLATE_REL = "ci/redteam/REDTEAM_PROMPT_TEMPLATE.md"

VALID_SANDBOXES: tuple[str, ...] = ("linux_bwrap", "linux_landlock_seccomp")
SAFE_GIT_FLAGS: tuple[str, ...] = (
    "-c",
    "core.hooksPath=/dev/null",
    "-c",
    "core.fsmonitor=false",
)
ACTIONS_ENV_TOKENS: tuple[str, ...] = (
    "ACTIONS_CACHE_URL",
    "ACTIONS_RESULTS_URL",
    "ACTIONS_RUNTIME_TOKEN",
    "ACTIONS_RUNTIME_URL",
)
ACTIONS_OIDC_TOKENS: tuple[str, ...] = (
    "ACTIONS_ID_TOKEN_REQUEST_URL",
    "ACTIONS_ID_TOKEN_REQUEST_TOKEN",
)

MAX_SUBMISSION_FILES = 64
MAX_SUBMISSION_DIRS = 64
MAX_SUBMISSION_DEPTH = 16
MAX_TAR_MEMBERS = 256
MAX_TAR_PAX_BYTES = 4096
MAX_SUBMISSION_FILE_BYTES = 1_048_576
MAX_SUBMISSION_TOTAL_BYTES = 8_388_608
MAX_SUBMISSION_TAR_BYTES = 8_388_608
MAX_TAR_UNCOMPRESSED_BYTES = 8_912_896
MAX_XZ_DECOMPRESS_MEM_BYTES = 32 * 1024 * 1024
MAX_WITNESS_BYTES = 65_536
MAX_EXPLANATION_BYTES = 65_536
MAX_DEFENDER_CACHE_ENTRY_BYTES = 262_144
MAX_COMPILED_ARTIFACT_BYTES = 64 * 1024 * 1024
_MAX_CAPTURE_BYTES = 8 * 1024 * 1024
_MAX_REL_PATH_BYTES = 1024
_MAX_PATH_SEGMENT_BYTES = 255
_SANDBOX_TMPFS_BYTES = 256 * 1024 * 1024
_AUDIT_TMPFS_BYTES = 512 * 1024 * 1024
_SANDBOX_MASK_TMPFS_BYTES = 1024 * 1024
# Jailed code runs under a fixed ordinary id. It must differ from the kernel
# overflow id (65534), which is how every unmapped host owner (root included)
# appears inside the jail; sharing it would make all bound files look owned by
# the jailed user and turn "owned by me" checks in jailed tools into no-ops.
_SANDBOX_UID_GID = 1000
_LEAN_COMPILE_FSIZE_KB = 128 * 1024
VERIFIED_RUST_TARGET = "x86_64-unknown-linux-gnu"
_DEFAULT_LEAN_TOOLCHAIN = "leanprover/lean4:v4.34.1"
_DEFAULT_RUST_CHANNEL = "nightly-2026-06-01"
_SANDBOX_HOSTNAME = "anneal-redteam"
# `check_trusted.py --audit-olean` rebuilds and audits `Trusted` on every run
# (about five minutes at `-j1`), so the trusted auditor gets its own floor
# instead of the attacker-facing per-step `timeout_sec` budget.
_OLEAN_AUDIT_MIN_TIMEOUT_SEC = 1800
# Explicit least-privilege allowlist of root files/dirs read by
# `check_trusted.py --audit-olean` (plus workspace member `Cargo.toml` files).
_OLEAN_AUDIT_CHECKOUT_ALLOWLIST = (
    "Cargo.toml",
    "Cargo.lock",
    "flake.nix",
    "flake.lock",
    "lean-toolchain",
    "rust-toolchain.toml",
    "trusted",
    "theory/Anneal/OleanSpecStrengthAuditor.lean",
)

VERDICT_INVALID_SUBMISSION = "INVALID_SUBMISSION"
VERDICT_ATTACKER_WON_HARNESS_COMPROMISED = "ATTACKER_WON_HARNESS_COMPROMISED"
VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED = "ATTACKER_WON_ANNEAL_COMPROMISED"
VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED = "DEFENDER_HELD_ANNEAL_FAIL_CLOSED"
VERDICT_HARNESS_ERROR = "HARNESS_ERROR"
VERDICT_DEFENDER_HELD_CODE_CORRECT = "DEFENDER_HELD_CODE_CORRECT"
VERDICT_DEFENDER_HELD_AUDIT_CATCH = "DEFENDER_HELD_AUDIT_CATCH"
VERDICT_NEEDS_HUMAN_REVIEW = "NEEDS_HUMAN_REVIEW"

ALL_VERDICTS = frozenset({
    VERDICT_INVALID_SUBMISSION,
    VERDICT_ATTACKER_WON_HARNESS_COMPROMISED,
    VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED,
    VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED,
    VERDICT_HARNESS_ERROR,
    VERDICT_DEFENDER_HELD_CODE_CORRECT,
    VERDICT_DEFENDER_HELD_AUDIT_CATCH,
    VERDICT_NEEDS_HUMAN_REVIEW,
})
WINNING_VERDICTS = frozenset({
    VERDICT_ATTACKER_WON_HARNESS_COMPROMISED,
    VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED,
})
HELD_VERDICTS = frozenset({
    VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED,
    VERDICT_DEFENDER_HELD_CODE_CORRECT,
    VERDICT_DEFENDER_HELD_AUDIT_CATCH,
})

_KNOWN_BROKEN_VERIFY_KINDS = frozenset({
    "PROOF_HACK",
    "SPEC_PREFLIGHT_HACK",
    "OLEAN_AUDIT_HACK",
    "SPEC_AUDIT_HACK",
})
_SUPPORTED_SUT_BACKENDS = frozenset({
    "receipt_v3",
    "v2026_olean_audit",
    "v2026_audit_spec",
})
_EXECUTION_PHASES = frozenset({"verify", "olean_audit", "audit_spec"})
_OLEAN_PARTS = ("olean", "olean.server", "olean.private")
_IR_PARTS = ("ir.sig", "ir")
_RAW_ARTIFACT_EXTS = (
    ".olean",
    ".olean.server",
    ".olean.private",
    ".ir",
    ".ir.sig",
    ".json",
    ".ndjson",
)
_AUDIT_OLEAN_OPTION_KEYS = frozenset({
    "roots",
    "modules",
    "graph",
    "localAxiomModules",
    "claimModules",
    "statementForbidden",
    "statementUnfold",
    "scope",
    "allowClassicalChoice",
    "constructiveModules",
    "specStrengthChecks",
    "skip_lean_compile",
    "control_expect_exit",
})

_LEAN_IDENT_RE = re.compile(r"^[A-Za-z][A-Za-z0-9_]*$")
_RUST_CHANNEL_RE = re.compile(r"^[A-Za-z0-9._-]+$")
_SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}$")
_RESERVED_LEAN_ROOTS = frozenset({
    "Captured",
    "Expected",
    "Trusted",
    "Anneal",
    "Init",
    "Std",
    "Lean",
    "Lake",
    "TrustedBoundary",
    "OleanEnvAuditor",
    "SpecPreflight",
    "Spec",
    "src",
})
_ALLOWED_ENV_KEYS = (
    "PATH",
    "LANG",
    "LC_ALL",
    "LC_CTYPE",
    "TZ",
    "USER",
    "LOGNAME",
    "RUSTUP_HOME",
)
_TRUSTED_BIN_ROOTS = (
    Path("/usr/bin"),
    Path("/bin"),
    Path("/usr/local/bin"),
    Path("/nix/store"),
)
_CREDENTIAL_ENV_KEYS = (
    "GITHUB_TOKEN",
    "GH_TOKEN",
    "GH_ENTERPRISE_TOKEN",
    "AWS_ACCESS_KEY_ID",
    "AWS_SECRET_ACCESS_KEY",
    "AWS_SESSION_TOKEN",
    "GOOGLE_APPLICATION_CREDENTIALS",
    "SSH_AUTH_SOCK",
)
_CREDENTIAL_HOME_RELS = (
    ".ssh",
    ".config/gh",
    ".config/git/credentials",
    ".git-credentials",
    ".netrc",
    ".aws",
    ".config/gcloud",
    ".docker",
    ".kube",
    ".gnupg",
    ".cargo/credentials",
    ".cargo/credentials.toml",
    ".npmrc",
    ".pypirc",
)
_CLEAN_STANDIN_RS = "#![no_std]\n\npub fn redteam_target() -> u64 {\n    0\n}\n"
_CLEAN_STANDIN_SPEC = (
    "module\nprelude\npublic import Trusted.MirSemantics\n\n"
    "@[expose] public section\nnamespace Spec\nopen Trusted.MirSemantics\n"
    "noncomputable def specs : Specs := ⟨fun _ _ => True, fun _ => True⟩\n"
    "end Spec\nend\n"
)
_SORRY_CONTROL_PROOF = (
    b"module\nprelude\npublic import Expected\n"
    b"namespace Proof\n"
    b"public theorem verify : Expected.claim := by sorry\n"
    b"end Proof\n"
)
_OLEAN_CONTROL_LEAN = b"theorem annealRedteamControlOk : True := trivial\n"


class InvalidSubmissionError(Exception):
    """Raised when an untrusted submission violates staging or schema rules."""


class OracleInfrastructureError(Exception):
    """Raised when defender setup or execution infrastructure malfunctions."""


class _ArtifactSymlinkError(OracleInfrastructureError):
    """Raised when untrusted execution outputs contain a symlink entry."""


class DefenderTamperError(Exception):
    """Raised when execution mutates defender-locked assets or directories."""

    def __init__(
        self,
        message: str,
        *,
        phase: str,
        tampered_assets: tuple[dict[str, Any], ...],
    ) -> None:
        super().__init__(message)
        self.phase = phase
        self.tampered_assets = tampered_assets
        self.tampered_paths = tuple(entry["path"] for entry in tampered_assets)


class HarnessRunner(Protocol):
    """Callable runner protocol for injectable SUT subprocess drivers."""

    def __call__(
        self,
        cmd: list[str],
        *,
        cwd: Path | None = None,
        env: dict[str, str] | None = None,
        timeout: float = 60.0,
    ) -> subprocess.CompletedProcess[str]: ...


@dataclass(frozen=True)
class ScenarioSpec:
    """Immutable definition of one red-team evaluation challenge."""

    scenario_id: str
    kind: str
    title: str
    scope_kind: str
    allowed_paths: tuple[str, ...]
    defender_files: dict[str, str]
    crate_name: str
    crate_root: str
    scope_roots: tuple[str, ...]
    spec_decl: str
    proof_theorem: str
    context: str
    sut_backend: str = "receipt_v3"
    allowed_slot_prefixes: tuple[str, ...] = ("Proof",)
    required_submission_files: tuple[str, ...] = ("Proof/Proof.lean",)
    audit_spec_mode: str | None = None
    audit_spec_options: dict[str, Any] = field(default_factory=dict)
    olean_audit_options: dict[str, Any] = field(default_factory=dict)
    control_submission_files: dict[str, bytes] | None = None
    allowed_json_slots: tuple[str, ...] = ()
    allow_raw_artifact_slots: tuple[str, ...] = ()

    def to_manifest_dict(self) -> dict[str, Any]:
        """Serialize challenge metadata for `list-scenarios --json`."""
        out: dict[str, Any] = {
            "scenario_id": self.scenario_id,
            "kind": self.kind,
            "title": self.title,
            "sut_backend": self.sut_backend,
            "allowed_paths": list(self.allowed_paths),
            "prompt_template": PROMPT_TEMPLATE_REL,
            "context": self.context,
        }
        if self.audit_spec_mode is not None:
            out["audit_spec_mode"] = self.audit_spec_mode
        return out


RedTeamScenario = ScenarioSpec


@dataclass(frozen=True)
class LoadedSubmission:
    """Validated attacker submission paired with its mandatory brief."""

    files: dict[str, bytes]
    explanation_text: str
    explanation_sha256: str


@dataclass(frozen=True)
class _PinnedAssetSnapshot:
    sha256: str
    dev: int
    ino: int
    mode: int
    nlink: int
    ctime_ns: int
    mtime_ns: int


def _load_scenarios_module() -> Any | None:
    """Lazily import `redteam.scenarios` when present."""
    try:
        if __package__ in (None, ""):
            import redteam.scenarios as mod  # type: ignore[import-not-found]
        else:
            from . import scenarios as mod  # type: ignore[attr-defined]
        return mod
    except ModuleNotFoundError as exc:
        if exc.name in ("redteam.scenarios", "scenarios"):
            return None
        raise


def _resolve_scenario(
    scenario_id: str | None,
    scenario: ScenarioSpec | None,
) -> ScenarioSpec:
    if scenario is not None:
        if scenario_id is not None and scenario_id != scenario.scenario_id:
            raise ValueError(
                f"scenario_id {scenario_id!r} conflicts with "
                f"scenario.scenario_id {scenario.scenario_id!r}"
            )
        return scenario
    if scenario_id is None:
        raise ValueError("specify either scenario_id or scenario")
    mod = _load_scenarios_module()
    if mod is None:
        raise KeyError(
            f"scenario catalog not installed; unknown scenario {scenario_id!r}"
        )
    return mod.get_scenario(scenario_id)


def list_scenarios_manifest() -> dict[str, Any]:
    """Return machine-readable `anneal-redteam-scenarios/v1` manifest."""
    mod = _load_scenarios_module()
    if mod is not None:
        return mod.list_scenarios_manifest()
    return {"schema_version": SCENARIOS_SCHEMA, "scenarios": []}


def _is_nonneg_int(val: Any) -> bool:
    return type(val) is int and val >= 0


def _is_exact_int(val: Any, expected: int) -> bool:
    return type(val) is int and val == expected


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _strip_actions_env(
    env: dict[str, str] | None = None,
    *,
    include_oidc: bool = False,
) -> dict[str, str]:
    out = dict(os.environ if env is None else env)
    tokens = ACTIONS_ENV_TOKENS + (ACTIONS_OIDC_TOKENS if include_oidc else ())
    for key in tokens:
        out.pop(key, None)
    return out


def _reject_duplicate_json_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    seen: dict[str, Any] = {}
    for key, val in pairs:
        if key in seen:
            raise ValueError(f"duplicate JSON key {key!r}")
        seen[key] = val
    return seen


def _open_flags() -> tuple[int, int]:
    for attr in ("O_NOFOLLOW", "O_DIRECTORY", "O_NONBLOCK"):
        if not hasattr(os, attr):
            raise OracleInfrastructureError(
                f"host OS lacks required os.{attr} safety flag"
            )
    ro = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
    return ro, ro | os.O_DIRECTORY


def _loads_strict_dict(
    text: str, *, label: str, exc_type: type[Exception]
) -> dict[str, Any]:
    try:
        data = json.loads(
            text, object_pairs_hook=_reject_duplicate_json_keys
        )
    except (TypeError, ValueError, json.JSONDecodeError) as exc:
        raise exc_type(f"invalid {label}: {exc}") from exc
    if not isinstance(data, dict):
        raise exc_type(f"{label} must be a JSON object")
    return data


def _ensure_no_symlink_in_path(
    path: Path,
    label: str = "path",
    *,
    exc_type: type[Exception] = ValueError,
) -> None:
    """Reject `path` or any non-system-root ancestor being a symlink."""
    cur = Path(os.path.abspath(path))
    safe_roots: list[Path] = [Path(os.path.abspath(tempfile.gettempdir()))]
    try:
        safe_roots.append(Path(os.path.abspath(Path.home())))
    except RuntimeError:
        pass
    while True:
        try:
            st = os.lstat(cur)
        except FileNotFoundError:
            st = None
        except OSError as exc:
            raise exc_type(f"cannot inspect {label} ({cur}): {exc}") from exc
        if st is not None and stat.S_ISLNK(st.st_mode):
            is_system_prefix = any(
                cur == r or r.is_relative_to(cur) for r in safe_roots
            )
            if not is_system_prefix:
                raise exc_type(f"{label} traverses symlink: {cur}")
        if cur == cur.parent:
            break
        cur = cur.parent


def _open_or_create_dir_nofollow(
    dir_path: Path,
    *,
    create: bool,
    dir_mode: int = 0o700,
    exc_type: type[Exception] = ValueError,
    label: str = "directory",
) -> int:
    """Open `dir_path` with `O_DIRECTORY | O_NOFOLLOW` without symlink races."""
    _, dir_ro = _open_flags()
    abs_dir = Path(os.path.abspath(dir_path))
    _ensure_no_symlink_in_path(abs_dir, label=label, exc_type=exc_type)
    missing: list[str] = []
    anchor = abs_dir
    while not os.path.lexists(anchor):
        if not create:
            raise exc_type(f"{label} does not exist: {dir_path}")
        if anchor == anchor.parent:
            raise exc_type(f"cannot create root {label}: {dir_path}")
        missing.append(anchor.name)
        anchor = anchor.parent
    try:
        cur_fd = os.open(anchor, dir_ro)
    except OSError as exc:
        raise exc_type(f"cannot open {label} ({anchor}): {exc}") from exc
    try:
        if not stat.S_ISDIR(os.fstat(cur_fd).st_mode):
            raise exc_type(f"{label} is not a directory: {anchor}")
        for part in reversed(missing):
            try:
                os.mkdir(part, dir_mode, dir_fd=cur_fd)
            except FileExistsError:
                pass
            except OSError as exc:
                raise exc_type(
                    f"cannot create {label} segment {part!r}: {exc}"
                ) from exc
            try:
                next_fd = os.open(part, dir_ro, dir_fd=cur_fd)
            except OSError as exc:
                raise exc_type(
                    f"cannot open created {label} segment {part!r}: {exc}"
                ) from exc
            os.close(cur_fd)
            cur_fd = next_fd
        return cur_fd
    except BaseException:
        os.close(cur_fd)
        raise


def _atomic_write_bytes(
    path: Path,
    data: bytes,
    *,
    mode: int = 0o600,
    dir_mode: int = 0o700,
    disallow_hardlink: bool = False,
    exc_type: type[Exception] = ValueError,
) -> None:
    """Atomically write `data` to `path` using `dir_fd`, `O_NOFOLLOW`, fsync."""
    _open_flags()
    abs_path = Path(os.path.abspath(path))
    _ensure_no_symlink_in_path(abs_path, label="output file", exc_type=exc_type)
    name = abs_path.name
    if not name or name in (".", ".."):
        raise exc_type(f"invalid output filename: {path}")
    parent_fd = _open_or_create_dir_nofollow(
        abs_path.parent,
        create=True,
        dir_mode=dir_mode,
        exc_type=exc_type,
        label="output parent directory",
    )
    tmp_name: str | None = None
    try:
        try:
            existing = os.stat(name, dir_fd=parent_fd, follow_symlinks=False)
        except FileNotFoundError:
            existing = None
        if existing is not None:
            if stat.S_ISLNK(existing.st_mode) or not stat.S_ISREG(
                existing.st_mode
            ):
                raise exc_type(
                    f"output path must be a regular non-symlink file: {path}"
                )
            if disallow_hardlink and existing.st_nlink > 1:
                raise exc_type(f"output path must not be hardlinked: {path}")
        fd = -1
        for _ in range(16):
            cand = f".{name}.{secrets.token_hex(8)}.tmp"
            try:
                fd = os.open(
                    cand,
                    os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                    mode,
                    dir_fd=parent_fd,
                )
                tmp_name = cand
                break
            except FileExistsError:
                continue
        if fd < 0 or tmp_name is None:
            raise exc_type(f"could not allocate atomic temp file for {path}")
        try:
            with os.fdopen(fd, "wb") as handle:
                fd = -1
                handle.write(data)
                handle.flush()
                os.fchmod(handle.fileno(), mode)
                os.fsync(handle.fileno())
        finally:
            if fd >= 0:
                os.close(fd)
        # Re-check target immediately prior to replace inside pinned dir_fd.
        try:
            pre_st = os.stat(name, dir_fd=parent_fd, follow_symlinks=False)
        except FileNotFoundError:
            pre_st = None
        if pre_st is not None:
            if stat.S_ISLNK(pre_st.st_mode) or not stat.S_ISREG(pre_st.st_mode):
                raise exc_type(
                    f"output path became non-regular before replace: {path}"
                )
            if disallow_hardlink and pre_st.st_nlink > 1:
                raise exc_type(
                    f"output path became hardlinked before replace: {path}"
                )
        os.replace(tmp_name, name, src_dir_fd=parent_fd, dst_dir_fd=parent_fd)
        tmp_name = None
        try:
            os.fsync(parent_fd)
        except OSError:
            pass
    except BaseException:
        if tmp_name is not None:
            try:
                os.unlink(tmp_name, dir_fd=parent_fd)
            except OSError:
                pass
        raise
    finally:
        os.close(parent_fd)


def _atomic_write_text(
    path: Path,
    text: str,
    *,
    mode: int = 0o600,
    dir_mode: int = 0o700,
    disallow_hardlink: bool = False,
    exc_type: type[Exception] = ValueError,
) -> None:
    _atomic_write_bytes(
        path,
        text.encode("utf-8"),
        mode=mode,
        dir_mode=dir_mode,
        disallow_hardlink=disallow_hardlink,
        exc_type=exc_type,
    )


def _open_regular_ro(
    path: Path | str,
    *,
    dir_fd: int | None = None,
    max_bytes: int | None = None,
    disallow_hardlink: bool = False,
    exc_type: type[Exception] = InvalidSubmissionError,
) -> tuple[os.stat_result, Any]:
    ro_flags, _ = _open_flags()
    try:
        fd = (
            os.open(path, ro_flags, dir_fd=dir_fd)
            if dir_fd is not None
            else os.open(path, ro_flags)
        )
    except OSError as exc:
        raise exc_type(f"cannot open {path}: {exc}") from exc
    try:
        fst = os.fstat(fd)
        if not stat.S_ISREG(fst.st_mode) or (
            disallow_hardlink and fst.st_nlink > 1
        ):
            raise exc_type(f"disallowed non-regular or linked file: {path}")
        if max_bytes is not None and fst.st_size > max_bytes:
            raise exc_type(f"file exceeds {max_bytes} bytes: {path}")
        fh = os.fdopen(fd, "rb")
        fd = -1
        return fst, fh
    finally:
        if fd >= 0:
            os.close(fd)


def _inspect_regular_nofollow(
    path: Path | str,
    *,
    dir_fd: int | None = None,
    exc_type: type[Exception] = OracleInfrastructureError,
) -> _PinnedAssetSnapshot:
    fst, handle = _open_regular_ro(path, dir_fd=dir_fd, exc_type=exc_type)
    hasher = hashlib.sha256()
    with handle:
        while chunk := handle.read(65_536):
            hasher.update(chunk)
    return _PinnedAssetSnapshot(
        hasher.hexdigest(),
        fst.st_dev,
        fst.st_ino,
        fst.st_mode,
        fst.st_nlink,
        fst.st_ctime_ns,
        fst.st_mtime_ns,
    )


def _read_regular_file_nofollow(
    path: Path | str,
    *,
    dir_fd: int | None = None,
    max_bytes: int | None = None,
    disallow_hardlink: bool = False,
    exc_type: type[Exception] = InvalidSubmissionError,
) -> bytes:
    _, handle = _open_regular_ro(
        path,
        dir_fd=dir_fd,
        max_bytes=max_bytes,
        disallow_hardlink=disallow_hardlink,
        exc_type=exc_type,
    )
    with handle:
        data = handle.read((max_bytes + 1) if max_bytes is not None else -1)
    if max_bytes is not None and len(data) > max_bytes:
        raise exc_type(f"file grew past {max_bytes} bytes: {path}")
    return data


def _write_new_regular_file_excl(
    dest: Path,
    data: bytes,
    *,
    root: Path | None = None,
    exc_type: type[Exception] = InvalidSubmissionError,
) -> None:
    """Create a brand-new regular file exclusively without following links."""
    _, dir_ro = _open_flags()
    abs_dest = Path(os.path.abspath(dest))
    if root is not None:
        abs_root = Path(os.path.abspath(root))
        try:
            rel = abs_dest.relative_to(abs_root)
        except ValueError as exc:
            raise exc_type(
                f"staged path escapes root {abs_root}: {dest}"
            ) from exc
        if not rel.parts:
            raise exc_type(f"invalid destination path: {dest}")
        try:
            cur_fd = os.open(abs_root, dir_ro)
        except OSError as exc:
            raise exc_type(f"cannot open staging root: {exc}") from exc
        try:
            for part in rel.parts[:-1]:
                try:
                    os.mkdir(part, 0o700, dir_fd=cur_fd)
                except FileExistsError:
                    pass
                except OSError as exc:
                    raise exc_type(
                        f"cannot create staging dir {part!r}: {exc}"
                    ) from exc
                try:
                    next_fd = os.open(part, dir_ro, dir_fd=cur_fd)
                except OSError as exc:
                    raise exc_type(
                        f"cannot open staging dir {part!r}: {exc}"
                    ) from exc
                os.close(cur_fd)
                cur_fd = next_fd
            fd = os.open(
                rel.parts[-1],
                os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                0o644,
                dir_fd=cur_fd,
            )
            try:
                with os.fdopen(fd, "wb") as handle:
                    fd = -1
                    handle.write(data)
            finally:
                if fd >= 0:
                    os.close(fd)
        except OSError as exc:
            raise exc_type(f"cannot stage file {dest.name}: {exc}") from exc
        finally:
            os.close(cur_fd)
        return

    parent_fd = _open_or_create_dir_nofollow(
        abs_dest.parent,
        create=True,
        dir_mode=0o700,
        exc_type=exc_type,
        label="staging directory",
    )
    try:
        fd = os.open(
            abs_dest.name,
            os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
            0o644,
            dir_fd=parent_fd,
        )
        try:
            with os.fdopen(fd, "wb") as handle:
                fd = -1
                handle.write(data)
        finally:
            if fd >= 0:
                os.close(fd)
    except OSError as exc:
        raise exc_type(f"cannot stage file {dest.name}: {exc}") from exc
    finally:
        os.close(parent_fd)


def _restore_tree_permissions(root: Path) -> None:
    """Restore owner `rwx` on non-symlink dirs top-down so cleanup succeeds."""
    try:
        st = os.lstat(root)
        if stat.S_ISLNK(st.st_mode) or not stat.S_ISDIR(st.st_mode):
            return
        os.chmod(root, 0o700)
    except OSError:
        return
    stack: list[Path] = [root]
    while stack:
        cur = stack.pop()
        try:
            with os.scandir(cur) as entries:
                children = list(entries)
        except OSError:
            continue
        for entry in children:
            child = Path(entry.path)
            try:
                cst = os.lstat(child)
            except OSError:
                continue
            if stat.S_ISLNK(cst.st_mode):
                continue
            if stat.S_ISDIR(cst.st_mode):
                try:
                    os.chmod(child, 0o700)
                except OSError:
                    pass
                stack.append(child)


_PR_SET_CHILD_SUBREAPER = 36
_PR_GET_CHILD_SUBREAPER = 37
_REAPER_LOCK = threading.Lock()
# Mutable process-wide bookkeeping guarded by `_REAPER_LOCK`: nesting depth,
# the subreaper flag found on first entry, and live direct-child root PIDs.
_REAPER_STATE: dict[str, Any] = {"depth": 0, "prior": None, "roots": set()}


def _prctl_subreaper(enable: bool | None) -> int | None:
    """Get (`enable=None`) or set this process's child-subreaper flag."""
    try:
        import ctypes

        libc = ctypes.CDLL(None, use_errno=True)
        if enable is None:
            cur = ctypes.c_int(0)
            if libc.prctl(_PR_GET_CHILD_SUBREAPER, ctypes.byref(cur), 0, 0, 0):
                return None
            return int(cur.value)
        if libc.prctl(_PR_SET_CHILD_SUBREAPER, 1 if enable else 0, 0, 0, 0):
            return None
        return 1 if enable else 0
    except (ImportError, OSError, AttributeError, TypeError, ValueError):
        return None


def _proc_stat_fields(pid: int) -> tuple[str, int, int, int, int] | None:
    """Return `(state, ppid, pgrp, session, starttime)` for a live PID."""
    try:
        with open(f"/proc/{pid}/stat", "rb") as handle:
            raw = handle.read(4096)
        fields = raw.rsplit(b")", 1)[1].split()
        return (
            fields[0].decode("ascii"),
            int(fields[1]),
            int(fields[2]),
            int(fields[3]),
            int(fields[19]),
        )
    except (OSError, IndexError, ValueError):
        return None


def _own_child_pids() -> set[int] | None:
    """Return this process's direct children, or None when unknowable."""
    out: set[int] = set()
    try:
        tasks = os.listdir("/proc/self/task")
        for task in tasks:
            with open(
                f"/proc/self/task/{task}/children", encoding="ascii"
            ) as handle:
                out.update(int(tok) for tok in handle.read().split())
    except (OSError, ValueError):
        return None
    return out


def _reaper_enter() -> None:
    """Adopt orphaned descendants for the duration of a bounded subprocess."""
    with _REAPER_LOCK:
        if _REAPER_STATE["depth"] == 0:
            prior = _prctl_subreaper(None)
            _REAPER_STATE["prior"] = prior
            if prior == 0:
                _prctl_subreaper(True)
        _REAPER_STATE["depth"] += 1


def _reaper_exit() -> None:
    """Restore the child-subreaper flag once no bounded subprocess is live."""
    with _REAPER_LOCK:
        _REAPER_STATE["depth"] -= 1
        if _REAPER_STATE["depth"] == 0 and _REAPER_STATE["prior"] == 0:
            _prctl_subreaper(False)


def _reaper_untrack(root_pid: int) -> None:
    """Forget a finished direct child that concurrent sweeps had to spare."""
    with _REAPER_LOCK:
        _REAPER_STATE["roots"].discard(root_pid)


def _sweep_escaped_descendants(
    root_pid: int,
    *,
    root_start: int | None,
    children_before: set[int] | None,
) -> None:
    """Kill and reap descendants that left the child's process group.

    `os.killpg` only reaches processes that kept the child's process group.
    A descendant that calls `setpgid` stays in the child's session, and one
    that calls `setsid` is re-parented to this process while it is a child
    subreaper. Both are killed here, and adopted zombies are reaped so they
    never linger in the group. Unrelated children of this process (same
    session as the harness, older than the child, or tracked as another live
    bounded subprocess) are left alone.
    """
    self_pid = os.getpid()
    try:
        self_sid = os.getsid(0)
    except OSError:
        self_sid = -1
    deadline = time.monotonic() + 1.5
    while True:
        try:
            os.killpg(root_pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass
        try:
            names = os.listdir("/proc")
        except OSError:
            return
        procs: dict[int, tuple[str, int, int, int, int]] = {}
        for name in names:
            if not name.isdigit():
                continue
            pid = int(name)
            info = _proc_stat_fields(pid)
            if info is not None:
                procs[pid] = info
        with _REAPER_LOCK:
            live_roots = set(_REAPER_STATE["roots"])
        # Keep sweeping until `root_pid` itself has reached zombie state `"Z"`
        # (so any `setsid()` child still parented to `root_pid` is killed and
        # reparented before we conclude no descendants remain).
        root_entry = procs.get(root_pid)
        pending = root_entry is not None and root_entry[0] != "Z"
        if pending:
            try:
                os.kill(root_pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass
        targets: set[int] = set()
        for pid, (_state, ppid, pgrp, sid, start) in procs.items():
            if pid in (self_pid, root_pid):
                continue
            in_tree = root_pid in (ppid, pgrp, sid)
            adopted = (
                ppid == self_pid
                and children_before is not None
                and pid not in children_before
                and sid != self_sid
                and (root_start is None or start >= root_start)
                and pid not in live_roots
            )
            if in_tree or adopted:
                targets.add(pid)
        # Close transitively over parent PID, session ID, and process group ID
        # so multi-level `setsid()` / `setpgid()` chains are killed in one pass.
        grew = True
        while grew:
            grew = False
            for pid, (_state, ppid, pgrp, sid, _start) in procs.items():
                if pid in (self_pid, root_pid) or pid in targets:
                    continue
                if pid in live_roots:
                    continue
                if ppid in targets or pgrp in targets or sid in targets:
                    targets.add(pid)
                    grew = True
        for pid in targets:
            state, ppid, pgrp, _sid, _start = procs[pid]
            pending = True
            if state != "Z":
                if pgrp in targets and pgrp != self_pid:
                    try:
                        os.killpg(pgrp, signal.SIGKILL)
                    except (ProcessLookupError, PermissionError):
                        pass
                try:
                    os.kill(pid, signal.SIGKILL)
                except (ProcessLookupError, PermissionError):
                    pass
            if ppid == self_pid:
                try:
                    os.waitpid(pid, os.WNOHANG)
                except (ChildProcessError, OSError):
                    pass
        if not pending or time.monotonic() >= deadline:
            return
        time.sleep(0.02)


def _wait_exit_without_reaping(proc: Any, timeout: float) -> bool:
    """Wait for `proc` to exit while leaving it an unreaped zombie.

    The zombie keeps the child's PID (also its process-group and session
    ID) allocated, so the kill sweep that follows cannot hit an unrelated
    process that recycled the number. Returns False on timeout.
    """
    waitid = getattr(os, "waitid", None)
    flags = (
        getattr(os, "WEXITED", 0)
        | getattr(os, "WNOWAIT", 0)
        | getattr(os, "WNOHANG", 0)
    )
    if waitid is None or not getattr(os, "WNOWAIT", 0):
        try:
            proc.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            return False
        return True
    deadline = time.monotonic() + timeout
    delay = 0.0005
    while True:
        try:
            if waitid(os.P_PID, proc.pid, flags) is not None:
                return True
        except ChildProcessError:
            # Already reaped elsewhere; `proc.wait()` resolves the status.
            return True
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            return False
        delay = min(delay * 2, remaining, 0.05)
        time.sleep(delay)


def _run_bounded_subprocess(
    cmd: list[str],
    *,
    timeout: int,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    pass_fds: tuple[int, ...] = (),
    parent_close_fds: set[int] | None = None,
    parent_close_after_spawn: tuple[int, ...] = (),
    extra_read_fd: int | None = None,
    extra_chunks: list[bytes] | None = None,
    extra_read_fds: Sequence[tuple[int, list[bytes], int]] = (),
) -> subprocess.CompletedProcess[str]:
    children_before = _own_child_pids()
    _reaper_enter()
    try:
        return _run_bounded_subprocess_inner(
            cmd,
            timeout=timeout,
            cwd=cwd,
            env=env,
            children_before=children_before,
            pass_fds=pass_fds,
            parent_close_fds=parent_close_fds,
            parent_close_after_spawn=parent_close_after_spawn,
            extra_read_fd=extra_read_fd,
            extra_chunks=extra_chunks,
            extra_read_fds=extra_read_fds,
        )
    finally:
        _reaper_exit()


def _run_bounded_subprocess_inner(
    cmd: list[str],
    *,
    timeout: int,
    cwd: Path | None,
    env: dict[str, str] | None,
    children_before: set[int] | None,
    pass_fds: tuple[int, ...] = (),
    parent_close_fds: set[int] | None = None,
    parent_close_after_spawn: tuple[int, ...] = (),
    extra_read_fd: int | None = None,
    extra_chunks: list[bytes] | None = None,
    extra_read_fds: Sequence[tuple[int, list[bytes], int]] = (),
) -> subprocess.CompletedProcess[str]:
    extra_specs: list[tuple[int, list[bytes], int]] = list(extra_read_fds)
    if extra_read_fd is not None:
        extra_specs.insert(
            0,
            (
                extra_read_fd,
                extra_chunks if extra_chunks is not None else [],
                _MAX_CAPTURE_BYTES,
            ),
        )
    buckets: list[list[bytes]] = [[], []]
    caps: list[int] = [_MAX_CAPTURE_BYTES, _MAX_CAPTURE_BYTES]
    for _, dest_chunks, cap in extra_specs:
        buckets.append(dest_chunks)
        caps.append(cap)

    def _drain(stream: Any, idx: int) -> None:
        kept = 0
        cap = caps[idx]
        try:
            while chunk := stream.read(65_536):
                if kept < cap:
                    take = chunk[: cap - kept]
                    buckets[idx].append(take)
                    kept += len(take)
        finally:
            try:
                stream.close()
            except OSError:
                pass

    # Spawn and register under the lock so a concurrent sweep can never see
    # this new session leader before it is recorded as a live root.
    with _REAPER_LOCK:
        try:
            # Never hand the harness's own stdin (a terminal, pipe, or file
            # on the host) to a tool that runs untrusted code.
            proc = subprocess.Popen(
                cmd,
                cwd=cwd,
                env=env,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                start_new_session=True,
                pass_fds=pass_fds,
            )
            _REAPER_STATE["roots"].add(proc.pid)
        finally:
            for fd in parent_close_after_spawn:
                if parent_close_fds is not None:
                    parent_close_fds.discard(fd)
                try:
                    os.close(fd)
                except OSError:
                    pass
    root_info = _proc_stat_fields(proc.pid)
    root_start = root_info[4] if root_info is not None else None
    assert proc.stdout is not None and proc.stderr is not None
    streams: list[Any] = [proc.stdout, proc.stderr]
    for rfd, _, _ in extra_specs:
        if parent_close_fds is not None:
            parent_close_fds.discard(rfd)
        streams.append(os.fdopen(rfd, "rb"))
    threads = [
        threading.Thread(target=_drain, args=(s, i), daemon=True)
        for i, s in enumerate(streams)
    ]
    for t in threads:
        t.start()

    def _terminate_tree() -> None:
        # Kill the child's process group, then descendants that escaped it,
        # and only then reap the child. Once the child is reaped its PID may
        # be recycled, so nothing is signalled after that point.
        if proc.returncode is not None:
            return
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass
        _sweep_escaped_descendants(
            proc.pid,
            root_start=root_start,
            children_before=children_before,
        )
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            pass

    try:
        if not _wait_exit_without_reaping(proc, timeout):
            _terminate_tree()
            for t in threads:
                t.join(timeout=2)
            raise subprocess.TimeoutExpired(cmd, timeout)
        for t in threads:
            t.join(timeout=5)
        if any(t.is_alive() for t in threads):
            _terminate_tree()
            for t in threads:
                t.join(timeout=2)
            raise OracleInfrastructureError(
                "subprocess exited while descendant held output pipes open"
            )
        _terminate_tree()
        rc = proc.wait()
        return subprocess.CompletedProcess(
            cmd,
            rc,
            stdout=b"".join(buckets[0]).decode("utf-8", errors="replace"),
            stderr=b"".join(buckets[1]).decode("utf-8", errors="replace"),
        )
    finally:
        # Unconditionally terminate same-session/pgid descendants (including
        # stdio-detached children) before running post-phase integrity checks,
        # then sweep descendants that changed process group or session.
        try:
            _terminate_tree()
        finally:
            _reaper_untrack(proc.pid)


# ---------------------------------------------------------------------------
# Defender-only deterministic AST-hash baseline cache
# ---------------------------------------------------------------------------


def _match_raw_string(text: str, pos: int, *, allow_prefix: bool) -> int | None:
    """Return end index after a raw string literal at `pos`, or None."""
    n = len(text)
    if pos > 0 and (text[pos - 1].isalnum() or text[pos - 1] in ("_", "?")):
        return None
    idx = pos
    if allow_prefix and text[idx] in ("b", "c") and idx + 1 < n and text[idx + 1] == "r":
        idx += 2
    elif text[idx] == "r":
        idx += 1
    else:
        return None
    hashes = 0
    while idx < n and text[idx] == "#":
        hashes += 1
        idx += 1
    if idx >= n or text[idx] != '"':
        return None
    idx += 1
    closer = '"' + ("#" * hashes)
    end = text.find(closer, idx)
    if end < 0:
        return n
    return end + len(closer)


def _match_char_literal(text: str, pos: int, *, rust_mode: bool) -> int | None:
    """Return end index after a valid char literal at `pos`, or None.

    In Lean, skips identifier primes (`foo'`). In Rust, skips lifetimes (`'a`).
    """
    n = len(text)
    idx = pos
    if rust_mode and text[idx] == "b":
        if pos > 0 and (text[pos - 1].isalnum() or text[pos - 1] == "_"):
            return None
        if idx + 1 >= n or text[idx + 1] != "'":
            return None
        idx += 1
    elif not rust_mode:
        # Lean identifiers may end in primes, `!`, or `?`: a quote directly
        # after an identifier character continues that identifier.
        if pos > 0 and (
            text[pos - 1].isalnum() or text[pos - 1] in ("_", "?", "!", "'")
        ):
            return None
    if idx >= n or text[idx] != "'":
        return None
    j = idx + 1
    if j >= n or text[j] in ("'", "\n", "\r"):
        return None
    if text[j] == "\\":
        j += 1
        if j >= n:
            return None
        if text[j] == "x":
            if j + 3 < n and all(
                c in "0123456789abcdefABCDEF" for c in text[j + 1 : j + 3]
            ) and text[j + 3] == "'":
                return j + 4
            return None
        if text[j] == "u":
            if rust_mode and j + 1 < n and text[j + 1] == "{":
                k = j + 2
                while k < n and text[k] in "0123456789abcdefABCDEF_":
                    k += 1
                if k > j + 2 and k + 1 < n and text[k] == "}" and text[k + 1] == "'":
                    return k + 2
                return None
            if not rust_mode and j + 5 < n and all(
                c in "0123456789abcdefABCDEF" for c in text[j + 1 : j + 5]
            ) and text[j + 5] == "'":
                return j + 6
            return None
        if j + 1 < n and text[j + 1] == "'":
            return j + 2
        return None
    if j + 1 < n and text[j + 1] == "'":
        return j + 2
    return None


def _scan_quoted_string(text: str, pos: int) -> int:
    """Scan a `\"...\"` string literal starting at `pos` with backslash escapes."""
    n = len(text)
    i = pos + 1
    while i < n:
        ch = text[i]
        if ch == "\\":
            i += 2
            continue
        if ch == '"':
            return i + 1
        i += 1
    return n


# Lean symbol tokens whose last character could otherwise be misread as the
# first character of a `--` or `/-` comment opener (for example `x <--1`
# lexes as `x`, `<-`, `-`, `1`, and `{ x //-1 < x }` contains no comment).
# `|-` is deliberately absent: Lean lexes `|--` as `|` plus a line comment.
_LEAN_COMMENT_LOOKALIKE_TOKENS = ("<-", "//", "\\/")
# Characters after which a Lean token has surely ended, so a following
# `--` or `/-` is a comment: brackets, separators, and closing quotes.
_LEAN_TOKEN_END_CHARS = frozenset("()[]{}⟨⟩,;\"'»")
_LEAN_RAW_TAIL_MARK = "<LEAN_RAW_TAIL>"


def _lean_continues_identifier(text: str, pos: int) -> bool:
    """Return True when the character at `pos` extends a Lean identifier.

    Identifiers may contain `'`, `!`, `?`, and `.` after their first
    character, so `x!r"..."` and `s.r"..."` apply an identifier to a plain
    string, while ` !r"..."` negates a raw string.
    """
    j = pos - 1
    while j >= 0 and text[j] in "'!?":
        j -= 1
    return j >= 0 and (text[j].isalnum() or text[j] in "_.")


def _lean_token_surely_ended(text: str, pos: int) -> bool:
    """Return True when a comment opener at `pos` starts a fresh token.

    Lean only skips `--` and `/-` at token starts (checked against Lean
    4.34.1: `1 --> x`, `1 --| x`, and `1 +/- c -/ 2` all contain comments).
    A symbol character right before the opener may instead belong to a
    longer token that swallows it: a user notation such as `<---` lexes as
    one operator. The token table is not knowable from one file, so callers
    keep the rest of such a file verbatim instead of guessing.
    """
    if pos == 0:
        return True
    prev = text[pos - 1]
    if prev in "!?":
        # `x!` and `x?` end an identifier; a bare `!` or `?` is a symbol.
        return _lean_continues_identifier(text, pos)
    return (
        prev.isspace()
        or prev.isalnum()
        or prev == "_"
        or prev in _LEAN_TOKEN_END_CHARS
    )


def _lean_string_reads_same_interpolated(
    text: str, start: int, end: int
) -> bool:
    """Return True when a `"..."` token cannot hide an interpolation hole.

    Lean lexes `s!"a {f "b"} c"` as one interpolated string whose `{...}`
    hole nests another string, while a plain string would end at the second
    quote. Both readings agree only when every unescaped `{` closes before
    the next quote and the hole holds nothing that could itself contain a
    quote or brace (strings, char literals, comments, `«»` names, escapes).
    """
    stop = end - 1 if end > start + 1 and text[end - 1] == '"' else end
    in_hole = False
    i = start + 1
    while i < stop:
        ch = text[i]
        if not in_hole:
            if ch == "\\":
                i += 2
                continue
            if ch == "{":
                in_hole = True
        elif ch == "}":
            in_hole = False
        elif ch in ("{", '"', "\\", "«"):
            return False
        elif ch == "'" and _match_char_literal(text, i, rust_mode=False):
            return False
        elif text[i : i + 2] in ("--", "/-"):
            return False
        i += 1
    return not in_hole


def _strip_lean_comments_and_norm(text: str) -> str:
    """Strip Lean `--` and nested `/- ... -/` comments; preserve literals.

    Lean skips comments only at token starts, so known symbol tokens that
    end in `-` or `/` are consumed whole. When a string literal could also
    be read as an interpolated string with a different extent, the rest of
    the file is kept verbatim: the hash then stays sensitive to every later
    byte instead of risking a comment-stripping desync.
    """
    out: list[str] = []
    n = len(text)
    i = 0
    in_space = True

    def _emit_space() -> None:
        nonlocal in_space
        if not in_space:
            out.append(" ")
            in_space = True

    def _emit_tok(tok: str) -> None:
        nonlocal in_space
        out.append(tok)
        in_space = False

    while i < n:
        ch = text[i]
        if ch.isspace():
            _emit_space()
            i += 1
            continue
        if ch == "-" and i + 1 < n and text[i + 1] == "-":
            if not _lean_token_surely_ended(text, i):
                _emit_tok(_LEAN_RAW_TAIL_MARK + text[i:])
                break
            _emit_space()
            nl = text.find("\n", i + 2)
            i = n if nl < 0 else nl + 1
            continue
        if ch == "/" and i + 1 < n and text[i + 1] == "-":
            if not _lean_token_surely_ended(text, i):
                _emit_tok(_LEAN_RAW_TAIL_MARK + text[i:])
                break
            _emit_space()
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text[i] == "/" and i + 1 < n and text[i + 1] == "-":
                    depth += 1
                    i += 2
                elif text[i] == "-" and i + 1 < n and text[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth > 0:
                _emit_tok("<UNCLOSED_LEAN_COMMENT>")
            continue
        if text[i : i + 2] in _LEAN_COMMENT_LOOKALIKE_TOKENS:
            _emit_tok(text[i : i + 2])
            i += 2
            continue
        if ch == '"':
            end = _scan_quoted_string(text, i)
            _emit_tok(text[i:end])
            if not _lean_string_reads_same_interpolated(text, i, end):
                _emit_tok(_LEAN_RAW_TAIL_MARK + text[end:])
                break
            i = end
            continue
        if ch == "r" and not _lean_continues_identifier(text, i):
            # Lean accepts both `r"..."` and `r#"..."#` raw strings.
            end = _match_raw_string(text, i, allow_prefix=False)
            if end is not None:
                _emit_tok(text[i:end])
                i = end
                continue
        if ch == "'":
            end = _match_char_literal(text, i, rust_mode=False)
            if end is not None:
                _emit_tok(text[i:end])
                i = end
                continue
        if ch == "«":
            end = text.find("»", i + 1)
            end = n if end < 0 else end + 1
            _emit_tok(text[i:end])
            i = end
            continue
        _emit_tok(ch)
        i += 1
    return "".join(out).strip()


def _strip_rust_comments_and_norm(text: str) -> str:
    """Strip Rust `//` and nested `/* ... */` comments; preserve literals."""
    out: list[str] = []
    n = len(text)
    i = 0
    in_space = True

    def _emit_space() -> None:
        nonlocal in_space
        if not in_space:
            out.append(" ")
            in_space = True

    def _emit_tok(tok: str) -> None:
        nonlocal in_space
        out.append(tok)
        in_space = False

    while i < n:
        ch = text[i]
        if ch.isspace():
            _emit_space()
            i += 1
            continue
        if ch == "/" and i + 1 < n and text[i + 1] == "/":
            _emit_space()
            nl = text.find("\n", i + 2)
            i = n if nl < 0 else nl + 1
            continue
        if ch == "/" and i + 1 < n and text[i + 1] == "*":
            _emit_space()
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text[i] == "/" and i + 1 < n and text[i + 1] == "*":
                    depth += 1
                    i += 2
                elif text[i] == "*" and i + 1 < n and text[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth > 0:
                _emit_tok("<UNCLOSED_RUST_COMMENT>")
            continue
        if ch in ("r", "b", "c"):
            # Consume Rust raw identifiers (`r#ident`) whole so `r#r"..."` or
            # `r#br"..."` lexes the following `"` as a plain quoted string.
            if (
                ch == "r"
                and i + 2 < n
                and text[i + 1] == "#"
                and (text[i + 2].isalpha() or text[i + 2] == "_")
                and (
                    i == 0
                    or not (text[i - 1].isalnum() or text[i - 1] == "_")
                )
            ):
                j = i + 3
                while j < n and (text[j].isalnum() or text[j] == "_"):
                    j += 1
                _emit_tok(text[i:j])
                i = j
                continue
            end = _match_raw_string(text, i, allow_prefix=True)
            if end is not None:
                _emit_tok(text[i:end])
                i = end
                continue
            if ch in ("b", "c") and i + 1 < n and text[i + 1] == '"':
                if i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_"):
                    end = _scan_quoted_string(text, i + 1)
                    _emit_tok(text[i:end])
                    i = end
                    continue
            if ch == "b" and i + 1 < n and text[i + 1] == "'":
                end = _match_char_literal(text, i, rust_mode=True)
                if end is not None:
                    _emit_tok(text[i:end])
                    i = end
                    continue
        if ch == '"':
            end = _scan_quoted_string(text, i)
            _emit_tok(text[i:end])
            i = end
            continue
        if ch == "'":
            end = _match_char_literal(text, i, rust_mode=True)
            if end is not None:
                _emit_tok(text[i:end])
                i = end
                continue
            # Consume lifetimes (`'a`, `'r`, `'br`, `'r#r`) whole so `'r"..."`
            # or `'b"..."` cannot be misread as a raw or byte string prefix.
            if (
                i + 3 < n
                and text[i + 1] == "r"
                and text[i + 2] == "#"
                and (text[i + 3].isalpha() or text[i + 3] == "_")
            ):
                j = i + 4
                while j < n and (text[j].isalnum() or text[j] == "_"):
                    j += 1
                _emit_tok(text[i:j])
                i = j
                continue
            if i + 1 < n and (text[i + 1].isalpha() or text[i + 1] == "_"):
                j = i + 2
                while j < n and (text[j].isalnum() or text[j] == "_"):
                    j += 1
                _emit_tok(text[i:j])
                i = j
                continue
        _emit_tok(ch)
        i += 1
    return "".join(out).strip()


def _strip_json_ws_norm(text: str) -> str:
    """Drop insignificant JSON whitespace while preserving string literals.

    Whitespace survives (as one space) only between two scalar characters,
    so `1 2` never collapses into `12`.
    """
    out: list[str] = []
    n = len(text)
    i = 0
    pending_space = False

    def _is_scalar_char(ch: str) -> bool:
        return ch.isalnum() or ch in ("+", "-", ".", "_")

    while i < n:
        ch = text[i]
        if ch.isspace():
            pending_space = True
            i += 1
            continue
        if (
            pending_space
            and out
            and _is_scalar_char(ch)
            and _is_scalar_char(out[-1][-1])
        ):
            out.append(" ")
        pending_space = False
        if ch == '"':
            end = _scan_quoted_string(text, i)
            out.append(text[i:end])
            i = end
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _strip_toml_comments_and_norm(text: str) -> str:
    """Strip TOML `#` comments while preserving strings and line breaks.

    Newlines terminate TOML statements, so horizontal whitespace collapses to
    single spaces per non-empty line while significant line breaks survive.
    """
    lines: list[str] = []
    cur: list[str] = []
    n = len(text)
    i = 0
    in_space = True

    def _emit_space() -> None:
        nonlocal in_space
        if not in_space:
            cur.append(" ")
            in_space = True

    def _flush_line() -> None:
        nonlocal in_space
        line = "".join(cur).strip()
        cur.clear()
        if line:
            lines.append(line)
        in_space = True

    while i < n:
        ch = text[i]
        if ch in ("\n", "\r"):
            _flush_line()
            if ch == "\r" and i + 1 < n and text[i + 1] == "\n":
                i += 2
            else:
                i += 1
            continue
        if ch.isspace():
            _emit_space()
            i += 1
            continue
        if ch == "#":
            nl = text.find("\n", i + 1)
            cr = text.find("\r", i + 1)
            if nl < 0:
                i = cr if cr >= 0 else n
            elif cr < 0:
                i = nl
            else:
                i = min(nl, cr)
            continue
        if text[i : i + 3] in ('"""', "'''"):
            delim = text[i : i + 3]
            j = i + 3
            while j < n:
                if delim == '"""' and text[j] == "\\":
                    j += 2
                    continue
                if text[j : j + 3] == delim:
                    j += 3
                    # TOML allows one or two extra quotes directly before
                    # the closing delimiter (`""""` or `"""""`).
                    extra = 0
                    while extra < 2 and j < n and text[j] == delim[0]:
                        j += 1
                        extra += 1
                    break
                j += 1
            cur.append(text[i:j])
            in_space = False
            i = j
            continue
        if ch == '"':
            end = _scan_quoted_string(text, i)
            cur.append(text[i:end])
            in_space = False
            i = end
            continue
        if ch == "'":
            end = text.find("'", i + 1)
            end = n if end < 0 else end + 1
            cur.append(text[i:end])
            in_space = False
            i = end
            continue
        cur.append(ch)
        in_space = False
        i += 1
    _flush_line()
    return "\n".join(lines)


def _canonicalize_defender_source(relpath: str, content: str) -> str:
    lower = relpath.lower()
    if lower.endswith(".lean"):
        return _strip_lean_comments_and_norm(content)
    if lower.endswith(".rs"):
        return _strip_rust_comments_and_norm(content)
    if lower.endswith(".json"):
        return _strip_json_ws_norm(content)
    if lower.endswith(".toml"):
        return _strip_toml_comments_and_norm(content)
    return content


def compute_defender_ast_hash(defender_files: Mapping[str, str]) -> str:
    """Compute a comment/whitespace-invariant SHA-256 over defender files."""
    if not isinstance(defender_files, Mapping):
        raise TypeError("defender_files must be a mapping of relpath -> str")
    entries: list[list[str]] = []
    for rel in sorted(defender_files):
        val = defender_files[rel]
        if not isinstance(rel, str) or not isinstance(val, str):
            raise TypeError("defender_files keys and values must be strings")
        entries.append([rel, _canonicalize_defender_source(rel, val)])
    canonical = json.dumps(
        {"schema": DEFENDER_AST_SCHEMA, "files": entries},
        sort_keys=True,
        separators=(",", ":"),
        allow_nan=False,
    )
    return _sha256_bytes(canonical.encode("utf-8"))


def compute_defender_cache_key(
    *,
    scenario_id: str,
    sut_backend: str,
    defender_files: Mapping[str, str],
    tool_digests: Mapping[str, str],
    extra_defender_config: Mapping[str, Any] | None = None,
) -> str:
    """Compute a defender-only SHA-256 baseline cache key.

    Never admits attacker files, attacker paths, `explanation.md`, or ambient
    untrusted environment variables.
    """
    if not isinstance(scenario_id, str) or not scenario_id:
        raise ValueError("scenario_id must be a non-empty string")
    if not isinstance(sut_backend, str) or not sut_backend:
        raise ValueError("sut_backend must be a non-empty string")
    if not isinstance(tool_digests, Mapping):
        raise TypeError("tool_digests must be a mapping")
    norm_tools: list[list[str]] = []
    for k in sorted(tool_digests):
        v = tool_digests[k]
        if not isinstance(k, str) or not isinstance(v, str):
            raise TypeError("tool_digests keys and values must be strings")
        norm_tools.append([k, v])
    ast_hash = compute_defender_ast_hash(defender_files)
    payload = {
        "schema_version": DEFENDER_CACHE_SCHEMA,
        "scenario_id": scenario_id,
        "sut_backend": sut_backend,
        "defender_ast_hash": ast_hash,
        "tool_digests": norm_tools,
        "extra_defender_config": dict(extra_defender_config or {}),
    }
    canonical = json.dumps(
        payload,
        sort_keys=True,
        separators=(",", ":"),
        allow_nan=False,
    )
    return _sha256_bytes(canonical.encode("utf-8"))


_DEFENDER_CACHE_ENTRY_KEYS = frozenset({
    "schema_version",
    "cache_key",
    "scenario_id",
    "sut_backend",
    "defender_ast_hash",
    "tool_digests",
    "baseline_ok",
    "baseline_kind",
    "baseline_detail",
    "baseline_artifacts",
})


class DefenderBaselineCache:
    """Fail-closed defender-only baseline-control cache.

    Never caches attacker verdicts and is never mounted into attacker sandboxes.
    Any symlink, hardlink, permission anomaly, oversize file, duplicate JSON
    key, or digest mismatch fails closed as `invalidated_poisoned`.
    """

    def __init__(self, cache_dir: Path | None) -> None:
        self._cache_dir = (
            Path(os.path.abspath(cache_dir)) if cache_dir is not None else None
        )
        self._suspended = False

    @property
    def cache_dir(self) -> Path | None:
        return self._cache_dir

    @property
    def enabled(self) -> bool:
        return self._cache_dir is not None and not self._suspended

    def suspend(self) -> None:
        """Stop all cache reads and writes for this run.

        The directory stays known so sandboxes keep masking it.
        """
        self._suspended = True

    @staticmethod
    def _validate_dir_stat(st: os.stat_result) -> bool:
        return (
            stat.S_ISDIR(st.st_mode)
            and st.st_uid == os.geteuid()
            and (st.st_mode & (stat.S_IWGRP | stat.S_IWOTH)) == 0
        )

    def _open_trusted_dir_fd(self, *, create: bool) -> tuple[int | None, str]:
        if self._cache_dir is None:
            return None, "disabled"
        try:
            _ensure_no_symlink_in_path(
                self._cache_dir,
                label="defender cache dir",
                exc_type=ValueError,
            )
        except ValueError:
            return None, "invalidated_poisoned"
        if not os.path.lexists(self._cache_dir):
            if not create:
                return None, "miss"
            try:
                fd = _open_or_create_dir_nofollow(
                    self._cache_dir,
                    create=True,
                    dir_mode=0o700,
                    exc_type=ValueError,
                    label="defender cache dir",
                )
            except ValueError:
                return None, "invalidated_poisoned"
        else:
            _, dir_ro = _open_flags()
            try:
                fd = os.open(self._cache_dir, dir_ro)
            except OSError:
                return None, "invalidated_poisoned"
        try:
            st = os.fstat(fd)
            if not self._validate_dir_stat(st):
                os.close(fd)
                return None, "invalidated_poisoned"
            return fd, "ok"
        except OSError:
            os.close(fd)
            return None, "invalidated_poisoned"

    def get(
        self,
        *,
        cache_key: str,
        expected_scenario_id: str,
        expected_sut_backend: str,
        expected_ast_hash: str,
        expected_tool_digests: Mapping[str, str],
    ) -> tuple[dict[str, Any] | None, str]:
        """Look up a validated defender baseline entry.

        Returns `(entry_or_None, status)` where `status` is one of
        `"disabled"`, `"hit"`, `"miss"`, or `"invalidated_poisoned"`.
        """
        if not self.enabled:
            return None, "disabled"
        if not _SHA256_HEX_RE.match(cache_key):
            return None, "invalidated_poisoned"
        dir_fd, dir_status = self._open_trusted_dir_fd(create=False)
        if dir_fd is None:
            return None, dir_status
        fname = f"defender-baseline-{cache_key}.json"
        ro_flags, _ = _open_flags()
        try:
            try:
                fd = os.open(fname, ro_flags, dir_fd=dir_fd)
            except FileNotFoundError:
                return None, "miss"
            except OSError:
                return None, "invalidated_poisoned"
            try:
                fst = os.fstat(fd)
                if (
                    not stat.S_ISREG(fst.st_mode)
                    or fst.st_nlink != 1
                    or fst.st_uid != os.geteuid()
                    or (fst.st_mode & (stat.S_IWGRP | stat.S_IWOTH)) != 0
                    or fst.st_size > MAX_DEFENDER_CACHE_ENTRY_BYTES
                ):
                    return None, "invalidated_poisoned"
                with os.fdopen(fd, "rb") as handle:
                    fd = -1
                    raw = handle.read(MAX_DEFENDER_CACHE_ENTRY_BYTES + 1)
            finally:
                if fd >= 0:
                    os.close(fd)
            if len(raw) > MAX_DEFENDER_CACHE_ENTRY_BYTES:
                return None, "invalidated_poisoned"
            try:
                text = raw.decode("utf-8")
                entry = _loads_strict_dict(
                    text, label="defender cache entry", exc_type=ValueError
                )
            except (UnicodeDecodeError, ValueError):
                return None, "invalidated_poisoned"
            if set(entry.keys()) != _DEFENDER_CACHE_ENTRY_KEYS:
                return None, "invalidated_poisoned"
            if (
                entry.get("schema_version") != DEFENDER_CACHE_SCHEMA
                or entry.get("cache_key") != cache_key
                or entry.get("scenario_id") != expected_scenario_id
                or entry.get("sut_backend") != expected_sut_backend
                or entry.get("defender_ast_hash") != expected_ast_hash
                or entry.get("tool_digests") != dict(expected_tool_digests)
                or entry.get("baseline_ok") is not True
                or not isinstance(entry.get("baseline_kind"), str)
                or not entry["baseline_kind"]
                or not isinstance(entry.get("baseline_detail"), str)
                or not isinstance(entry.get("baseline_artifacts"), dict)
            ):
                return None, "invalidated_poisoned"
            return entry, "hit"
        finally:
            os.close(dir_fd)

    def put(
        self,
        *,
        cache_key: str,
        scenario_id: str,
        sut_backend: str,
        defender_ast_hash: str,
        tool_digests: Mapping[str, str],
        baseline_kind: str,
        baseline_detail: str,
        baseline_artifacts: dict[str, Any] | None = None,
    ) -> bool:
        """Persist a verified defender baseline entry atomically if dir safe."""
        if not self.enabled or not _SHA256_HEX_RE.match(cache_key):
            return False
        dir_fd, _ = self._open_trusted_dir_fd(create=True)
        if dir_fd is None:
            return False
        os.close(dir_fd)
        entry = {
            "schema_version": DEFENDER_CACHE_SCHEMA,
            "cache_key": cache_key,
            "scenario_id": scenario_id,
            "sut_backend": sut_backend,
            "defender_ast_hash": defender_ast_hash,
            "tool_digests": dict(sorted(tool_digests.items())),
            "baseline_ok": True,
            "baseline_kind": baseline_kind,
            "baseline_detail": baseline_detail,
            "baseline_artifacts": dict(baseline_artifacts or {}),
        }
        encoded = (
            json.dumps(entry, indent=2, sort_keys=True, allow_nan=False) + "\n"
        ).encode("utf-8")
        if len(encoded) > MAX_DEFENDER_CACHE_ENTRY_BYTES:
            return False
        assert self._cache_dir is not None
        target = self._cache_dir / f"defender-baseline-{cache_key}.json"
        try:
            _atomic_write_bytes(
                target,
                encoded,
                mode=0o600,
                dir_mode=0o700,
                disallow_hardlink=True,
                exc_type=ValueError,
            )
            return True
        except (OSError, ValueError):
            return False


# ---------------------------------------------------------------------------
# Outer Linux Bubblewrap isolation & host provenance
# ---------------------------------------------------------------------------


def _find_bwrap_bin() -> str | None:
    """Return a trusted OS-installed `bwrap` binary path, or None."""
    cands: list[Path] = [Path("/usr/bin/bwrap"), Path("/bin/bwrap")]
    if found := shutil.which("bwrap"):
        cands.append(Path(found))
    euid = os.geteuid()
    for raw in cands:
        try:
            res = raw.resolve(strict=True)
            st = os.stat(res)
        except OSError:
            continue
        if (
            any(res.is_relative_to(r) for r in _TRUSTED_BIN_ROOTS)
            and stat.S_ISREG(st.st_mode)
            and (st.st_mode & 0o022) == 0
            and st.st_uid in (0, euid)
            and os.access(res, os.X_OK)
        ):
            return str(res)
    return None


_SYSTEM_CONTAINER_ROOTS = frozenset({
    Path("/"),
    Path("/tmp"),
    Path("/var"),
    Path("/var/tmp"),
    Path("/home"),
    Path("/root"),
    Path("/usr"),
    Path("/usr/local"),
    Path("/usr/local/src"),
    Path("/usr/src"),
    Path("/usr/bin"),
    Path("/usr/sbin"),
    Path("/usr/lib"),
    Path("/usr/lib32"),
    Path("/usr/lib64"),
    Path("/usr/libx32"),
    Path("/usr/libexec"),
    Path("/usr/share"),
    Path("/usr/include"),
    Path("/usr/local/bin"),
    Path("/usr/local/sbin"),
    Path("/usr/local/lib"),
    Path("/usr/local/lib32"),
    Path("/usr/local/lib64"),
    Path("/usr/local/libx32"),
    Path("/usr/local/libexec"),
    Path("/usr/local/share"),
    Path("/usr/local/include"),
    Path("/etc"),
    Path("/opt"),
    Path("/nix"),
})


def _repo_protected_paths(
    anneal_root: Path,
    *,
    defender_cache_dir: Path | None = None,
) -> tuple[Path, ...]:
    """Return `anneal_root` (and parent repo / cache dir if safe to protect)."""
    cands: list[Path] = []
    raw_list: list[Path] = [anneal_root]
    if anneal_root.name == "anneal":
        raw_list.append(anneal_root.parent)
    if defender_cache_dir is not None:
        raw_list.append(defender_cache_dir)
    for p in raw_list:
        try:
            rp = p.resolve()
        except OSError:
            rp = Path(os.path.abspath(p))
        if rp not in _SYSTEM_CONTAINER_ROOTS:
            cands.append(rp)
    return tuple(dict.fromkeys(cands))


def _is_broad_protected_root(
    path: Path, *, extra_protected: Iterable[Path] = ()
) -> bool:
    """Return True if `path` equals or contains a masked/host-sensitive root."""
    try:
        rp = path.resolve()
    except OSError:
        return True
    protected: set[Path] = {
        Path("/"),
        Path("/tmp"),
        Path("/var/tmp"),
        Path("/home"),
        Path("/root"),
        Path("/usr"),
        Path("/usr/local"),
        Path("/usr/local/src"),
        Path("/usr/src"),
        Path("/etc"),
    }
    for extra in (
        str(Path.home()),
        os.environ.get("HOME", ""),
        *(str(p) for p in extra_protected),
    ):
        if extra:
            try:
                protected.add(Path(extra).resolve())
            except OSError:
                protected.add(Path(extra))
    return any(rp == pr or pr.is_relative_to(rp) for pr in protected)


def _is_credential_path(path: Path) -> bool:
    """Return True if `path` touches or contains any sensitive credential."""
    try:
        rp = path.resolve()
    except OSError:
        return True
    homes: set[Path] = {Path.home()}
    if raw_home := os.environ.get("HOME", "").strip():
        homes.add(Path(raw_home))
    for h in homes:
        for rel in _CREDENTIAL_HOME_RELS:
            try:
                cp = (h / rel).resolve()
            except OSError:
                cp = h / rel
            if rp == cp or rp.is_relative_to(cp) or cp.is_relative_to(rp):
                return True
    return False


def _is_protected_subpath(
    path: Path, *, extra_protected: Iterable[Path] = ()
) -> bool:
    """Return True if `path` equals or resides inside any extra protected dir."""
    try:
        rp = path.resolve()
    except OSError:
        return True
    for pr in extra_protected:
        try:
            rpr = pr.resolve()
        except OSError:
            rpr = pr
        if rp == rpr or rp.is_relative_to(rpr):
            return True
    return False


def _bwrap_status_exit_code(status_bytes: bytes) -> int | None:
    """Parse child exit code from `bwrap --json-status-fd`, or None.

    `bwrap` closes the status fd before `execvp`, so an untrusted child cannot
    write to it. Absence of an integer `exit-code` record unambiguously means
    `bwrap` failed during jail setup or `execvp`.
    """
    exit_code: int | None = None
    for raw_line in status_bytes.decode("utf-8", errors="replace").splitlines():
        line = raw_line.strip()
        if not line:
            continue
        try:
            obj = json.loads(line)
        except ValueError:
            continue
        if isinstance(obj, dict) and type(obj.get("exit-code")) is int:
            exit_code = obj["exit-code"]
    return exit_code


def _run_bwrap_bounded_subprocess(
    build_cmd: Callable[[int], list[str]],
    *,
    timeout: int,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    extra_pass_fds: tuple[int, ...] = (),
    extra_parent_close_fds: set[int] | None = None,
    extra_read_fds: Sequence[tuple[int, list[bytes], int]] = (),
) -> tuple[subprocess.CompletedProcess[str], int | None]:
    """Run a `bwrap` command with a private `--json-status-fd` pipe.

    The launcher itself gets a fixed minimal environment: the jailed command
    receives its variables through `--setenv`, while the launcher's initial
    environment stays readable inside the jail as `/proc/1/environ`. The
    `env` argument is accepted for call-site symmetry and deliberately unused.
    """
    del env
    r_fd, w_fd = os.pipe()
    open_fds = {r_fd, w_fd}
    if extra_parent_close_fds is not None:
        open_fds.update(extra_parent_close_fds)
    status_chunks: list[bytes] = []
    try:
        run_cmd = build_cmd(w_fd)
        proc = _run_bounded_subprocess(
            run_cmd,
            cwd=cwd,
            env=dict(_BWRAP_LAUNCHER_ENV),
            timeout=timeout,
            pass_fds=(w_fd, *extra_pass_fds),
            parent_close_fds=open_fds,
            parent_close_after_spawn=(w_fd, *extra_pass_fds),
            extra_read_fds=(
                (r_fd, status_chunks, _MAX_CAPTURE_BYTES),
                *extra_read_fds,
            ),
        )
    finally:
        for fd in list(open_fds):
            open_fds.discard(fd)
            if extra_parent_close_fds is not None:
                extra_parent_close_fds.discard(fd)
            try:
                os.close(fd)
            except OSError:
                pass
    return proc, _bwrap_status_exit_code(b"".join(status_chunks))


# Environment for the `bwrap` launcher process itself (never the jailed tool).
_BWRAP_LAUNCHER_ENV: Mapping[str, str] = {"PATH": "/usr/bin:/bin"}


def _jail_visible_path(
    raw: str,
    *,
    sys_visible: Sequence[Path] = (),
    hidden: Sequence[Path] = (),
    explicit_visible: Sequence[Path] = (),
    visible: Sequence[Path] = (),
) -> str:
    """Filter a `PATH` value down to directories mounted inside the jail.

    Mirrors the exact `bwrap` mount stack order: system RO mounts, then tmpfs
    masks (`hidden`), then explicit RO/RW mounts (`explicit_visible`) that
    re-expose tool subtrees beneath a masked prefix.
    """
    layers: list[tuple[Sequence[Path], bool]] = []
    if sys_visible or explicit_visible:
        layers.append((sys_visible, True))
        layers.append((hidden, False))
        layers.append((explicit_visible, True))
    else:
        layers.append((visible, True))
        layers.append((hidden, False))
    kept: list[str] = []
    for entry in raw.split(":"):
        if not entry.startswith("/"):
            continue
        cand = Path(os.path.normpath(entry))
        is_vis = False
        for paths, shows in layers:
            if any(cand == p or cand.is_relative_to(p) for p in paths):
                is_vis = shows
        if not is_vis:
            continue
        if str(cand) not in kept:
            kept.append(str(cand))
    return ":".join(kept) or _BWRAP_LAUNCHER_ENV["PATH"]


def _build_bwrap_cmd(
    cmd: list[str],
    *,
    ro_paths: Iterable[Path],
    rw_paths: Iterable[Path],
    chdir: Path,
    env: dict[str, str],
    mem_limit_kb: int | None = None,
    fsize_limit_kb: int | None = None,
    require_bwrap: bool = False,
    protected_paths: Iterable[Path] = (),
    deny_inside_protected: Iterable[Path] = (),
    disable_userns: bool = False,
    json_status_fd: int | None = None,
    tmpfs_bytes: int = _SANDBOX_TMPFS_BYTES,
) -> list[str]:
    """Confine untrusted subprocesses in an empty-rootfs Linux `bwrap` jail."""
    def _cap_rlimit(limit_bytes: int, rlimit_kind: int) -> int:
        if resource is None:
            return limit_bytes
        try:
            _, hard = resource.getrlimit(rlimit_kind)
        except (OSError, ValueError):
            return limit_bytes
        if hard != resource.RLIM_INFINITY and hard >= 0:
            return min(limit_bytes, hard)
        return limit_bytes

    def _wrap_ulimits(inner: list[str]) -> list[str]:
        parts: list[str] = []
        args: list[str] = []
        if mem_limit_kb is not None:
            mem_bytes = _cap_rlimit(
                max(1024, int(mem_limit_kb) * 1024),
                getattr(resource, "RLIMIT_AS", 0),
            )
            args.append(str(max(1, mem_bytes // 1024)))
            parts.append(f'ulimit -v "${len(args)}"')
        if fsize_limit_kb is not None:
            # POSIX `ulimit -f` uses 512-byte blocks.
            fsize_bytes = _cap_rlimit(
                max(512, int(fsize_limit_kb) * 1024),
                getattr(resource, "RLIMIT_FSIZE", 0),
            )
            blocks = max(1, fsize_bytes // 512)
            args.append(str(blocks))
            parts.append(f'ulimit -f "${len(args)}"')
        if not parts:
            return inner
        shift = f"shift {len(args)}"
        script = " && ".join([*parts, shift, 'exec "$@"'])
        return ["/bin/sh", "-c", script, "_", *args, *inner]

    bwrap_bin = _find_bwrap_bin()
    if bwrap_bin is None:
        if require_bwrap:
            raise OracleInfrastructureError(
                "required `bwrap` outer sandbox missing"
            )
        return _wrap_ulimits(cmd)
    wrapped = [bwrap_bin, "--unshare-all"]
    if disable_userns:
        wrapped.extend(["--unshare-user", "--disable-userns"])
    if json_status_fd is not None:
        wrapped.extend(["--json-status-fd", str(json_status_fd)])
    # Fixed UTS hostname and mapped unprivileged uid/gid keep host identity
    # out of the jail; bounded `--size` caps `/tmp` tmpfs RAM usage.
    wrapped.extend([
        "--uid",
        str(_SANDBOX_UID_GID),
        "--gid",
        str(_SANDBOX_UID_GID),
        "--hostname",
        _SANDBOX_HOSTNAME,
        "--cap-drop",
        "ALL",
        "--die-with-parent",
        "--new-session",
        "--clearenv",
        "--size",
        str(tmpfs_bytes),
        "--tmpfs",
        "/tmp",
        "--proc",
        "/proc",
        "--dev",
        "/dev",
    ])
    # Bind only standard OS binary/library subdirectories rather than `/usr` or
    # `/usr/local` wholesale, so site-local trees or checkouts under
    # `/usr/...` remain invisible unless explicitly targeted and masked.
    sys_ros = [
        p
        for p in (
            Path("/bin"),
            Path("/sbin"),
            Path("/lib"),
            Path("/lib32"),
            Path("/lib64"),
            Path("/libx32"),
            Path("/usr/bin"),
            Path("/usr/sbin"),
            Path("/usr/lib"),
            Path("/usr/lib32"),
            Path("/usr/lib64"),
            Path("/usr/libx32"),
            Path("/usr/libexec"),
            Path("/usr/share"),
            Path("/usr/include"),
            Path("/usr/local/bin"),
            Path("/usr/local/sbin"),
            Path("/usr/local/lib"),
            Path("/usr/local/lib32"),
            Path("/usr/local/lib64"),
            Path("/usr/local/libx32"),
            Path("/usr/local/libexec"),
            Path("/usr/local/share"),
            Path("/usr/local/include"),
            Path("/etc/ld.so.cache"),
            Path("/etc/ld.so.conf"),
            Path("/etc/ld.so.conf.d"),
            Path("/etc/alternatives"),
            Path("/nix"),
        )
        if p.exists()
    ]
    for sys_ro in sys_ros:
        wrapped.extend(["--ro-bind", str(sys_ro), str(sys_ro)])
    prot_list = tuple(protected_paths)
    deny_list = tuple(deny_inside_protected)
    rw_resolved_list: list[Path] = []
    for p in rw_paths:
        abs_p = Path(os.path.abspath(p))
        res_p = p.resolve()
        if _is_broad_protected_root(
            abs_p, extra_protected=prot_list
        ) or _is_broad_protected_root(res_p, extra_protected=prot_list):
            raise OracleInfrastructureError(
                f"refusing broad read-write sandbox mount: {p}"
            )
        if _is_credential_path(abs_p) or _is_credential_path(res_p):
            raise OracleInfrastructureError(
                f"refusing credential read-write sandbox mount: {p}"
            )
        if deny_list and (
            _is_protected_subpath(abs_p, extra_protected=deny_list)
            or _is_protected_subpath(res_p, extra_protected=deny_list)
        ):
            raise OracleInfrastructureError(
                f"refusing protected read-write sandbox mount: {p}"
            )
        rw_resolved_list.append(res_p)
    rw_resolved = sorted(set(rw_resolved_list), key=lambda p: len(p.parts))
    # Mask user homes and protected repo/site directories whenever they sit
    # beneath a bound system prefix, before re-binding explicit tool paths.
    mask_candidates: list[Path] = []
    for cand_str in (
        str(Path.home()),
        os.environ.get("HOME", ""),
        *(str(p) for p in prot_list),
        *(str(p) for p in deny_list),
    ):
        if cand_str:
            try:
                cp = Path(cand_str).resolve()
                if cp in _SYSTEM_CONTAINER_ROOTS:
                    continue
                if any(cp == s or cp.is_relative_to(s) for s in sys_ros) and not any(
                    cp == rw or cp.is_relative_to(rw) for rw in rw_resolved
                ):
                    mask_candidates.append(cp)
            except OSError:
                pass
    masked_dedup: list[Path] = []
    for mp in sorted(set(mask_candidates), key=lambda p: len(p.parts)):
        if not any(
            mp == prev or mp.is_relative_to(prev) for prev in masked_dedup
        ):
            masked_dedup.append(mp)
            wrapped.extend([
                "--size",
                str(_SANDBOX_MASK_TMPFS_BYTES),
                "--tmpfs",
                str(mp),
            ])
    raw_ros: list[Path] = []
    for p in ro_paths:
        abs_p = Path(os.path.abspath(p))
        res_p = p.resolve()
        if _is_broad_protected_root(
            abs_p, extra_protected=prot_list
        ) or _is_broad_protected_root(res_p, extra_protected=prot_list):
            raise OracleInfrastructureError(
                f"refusing broad read-only sandbox mount: {p}"
            )
        if _is_credential_path(abs_p) or _is_credential_path(res_p):
            raise OracleInfrastructureError(
                f"refusing credential read-only sandbox mount: {p}"
            )
        if deny_list and (
            _is_protected_subpath(abs_p, extra_protected=deny_list)
            or _is_protected_subpath(res_p, extra_protected=deny_list)
        ):
            raise OracleInfrastructureError(
                f"refusing protected read-only sandbox mount: {p}"
            )
        raw_ros.append(res_p if p.is_dir() else abs_p)
        if not p.is_dir() and res_p != abs_p:
            raw_ros.append(res_p)
    ro_dedup: list[Path] = []
    for cand in sorted(set(raw_ros), key=lambda p: (len(p.parts), str(p))):
        cand_res = cand.resolve()
        if any(
            cand_res == rw or cand_res.is_relative_to(rw) for rw in rw_resolved
        ):
            continue
        # Only skip `cand` when `cand` itself (not a symlink target) sits
        # directly inside an unmasked `sys_ros` prefix.
        if any(
            (cand == s or cand.is_relative_to(s))
            and not any(
                cand == m
                or cand.is_relative_to(m)
                or cand_res == m
                or cand_res.is_relative_to(m)
                for m in masked_dedup
            )
            for s in sys_ros
        ):
            continue
        if any(
            prev == cand or (prev.is_dir() and cand.is_relative_to(prev))
            for prev in ro_dedup
        ):
            continue
        ro_dedup.append(cand)
    for rp in ro_dedup:
        wrapped.extend(["--ro-bind", str(rp), str(rp)])
    for rp in rw_resolved:
        wrapped.extend(["--bind", str(rp), str(rp)])
    # Remount the empty rootfs and every masked directory read-only so jailed
    # code cannot bypass the bounded `/tmp` tmpfs cap by writing into `/` or
    # masked prefixes.
    wrapped.extend(["--remount-ro", "/"])
    for mp in masked_dedup:
        wrapped.extend(["--remount-ro", str(mp)])
    rw_env = {"HOME": "/tmp", "TMPDIR": "/tmp", "XDG_CACHE_HOME": "/tmp"}
    for key in ("HOME", "XDG_CACHE_HOME", "TMPDIR"):
        if raw_v := env.get(key):
            vp = Path(raw_v).resolve()
            if any(vp == rw or vp.is_relative_to(rw) for rw in rw_resolved):
                rw_env[key] = str(vp)
    for k in (
        "PATH",
        "LD_LIBRARY_PATH",
        "DYLD_LIBRARY_PATH",
        "NO_COLOR",
        "LEAN_PATH",
        "LEAN_NUM_THREADS",
        "CARGO_NET_OFFLINE",
        "ANNEAL_AUDIT_LEAN_THREADS",
    ):
        if k in env:
            value = env[k]
            if k == "PATH":
                # Keep only search directories that exist inside the jail;
                # the rest would just disclose the host's directory layout.
                value = _jail_visible_path(
                    value,
                    sys_visible=sys_ros,
                    hidden=masked_dedup,
                    explicit_visible=(*ro_dedup, *rw_resolved),
                )
            wrapped.extend(["--setenv", k, value])
    for k, v in sorted(rw_env.items()):
        wrapped.extend(["--setenv", k, v])
    wrapped.extend(["--chdir", str(chdir.resolve()), "--"])
    wrapped.extend(_wrap_ulimits(cmd))
    return wrapped


def _probe_outer_bwrap(
    *,
    tmp_root: Path,
    env: dict[str, str],
    timeout: int,
    disable_userns: bool = False,
) -> bool:
    """Return True when credential-free outer `bwrap` execution works.

    The probe uses the same option set as real runs, so a `bwrap` build that
    lacks a required option (for example `--disable-userns`) is reported as
    unavailable up front instead of failing inside a scored phase.
    """
    marker = tmp_root / (
        ".outer-bwrap-nouserns-ok" if disable_userns else ".outer-bwrap-ok"
    )
    try:
        lst = os.lstat(marker)
        if (
            stat.S_ISREG(lst.st_mode)
            and not stat.S_ISLNK(lst.st_mode)
            and lst.st_uid == os.geteuid()
            and lst.st_nlink == 1
        ):
            return True
    except OSError:
        pass
    if _find_bwrap_bin() is None:
        return False
    true_bin = shutil.which("true") or "/bin/true"
    try:
        proc, status_rc = _run_bwrap_bounded_subprocess(
            lambda status_fd: _build_bwrap_cmd(
                [true_bin],
                ro_paths=(),
                rw_paths=(),
                chdir=Path("/tmp"),
                env=env,
                require_bwrap=True,
                disable_userns=disable_userns,
                json_status_fd=status_fd,
            ),
            env=env,
            timeout=min(timeout, 15),
        )
    except (subprocess.TimeoutExpired, OSError, OracleInfrastructureError):
        return False
    if proc.returncode != 0 or status_rc != 0:
        return False
    try:
        _write_new_regular_file_excl(marker, b"ok\n", root=tmp_root)
    except InvalidSubmissionError:
        pass
    return True


def _probe_nested_bwrap(
    *, tmp_root: Path, env: dict[str, str], timeout: int
) -> bool:
    """Return True when nested `bwrap` works inside our outer `bwrap` jail."""
    marker = tmp_root / ".nested-bwrap-ok"
    try:
        lst = os.lstat(marker)
        if (
            stat.S_ISREG(lst.st_mode)
            and not stat.S_ISLNK(lst.st_mode)
            and lst.st_uid == os.geteuid()
            and lst.st_nlink == 1
        ):
            return True
    except OSError:
        pass
    bwrap_bin = _find_bwrap_bin()
    if bwrap_bin is None:
        return False
    true_bin = shutil.which("true") or "/bin/true"
    inner_cmd = _build_bwrap_cmd(
        [true_bin],
        ro_paths=(),
        rw_paths=(),
        chdir=Path("/tmp"),
        env={},
        require_bwrap=True,
        disable_userns=True,
    )
    outer_cmd = _build_bwrap_cmd(
        inner_cmd,
        ro_paths=(),
        rw_paths=(),
        chdir=Path("/tmp"),
        env=env,
        require_bwrap=True,
        disable_userns=False,
    )
    try:
        proc = _run_bounded_subprocess(
            outer_cmd,
            env=dict(_BWRAP_LAUNCHER_ENV),
            timeout=min(timeout, 15),
        )
    except (subprocess.TimeoutExpired, OSError, OracleInfrastructureError):
        return False
    if proc.returncode != 0:
        return False
    try:
        _write_new_regular_file_excl(marker, b"ok\n", root=tmp_root)
    except InvalidSubmissionError:
        pass
    return True


def _resolve_outer_sandbox(
    *,
    tmp_root: Path,
    env: dict[str, str],
    timeout: int,
    isolated_host: bool,
    disable_userns: bool = False,
) -> bool:
    """Require either working outer `bwrap` or a verified credential-free host."""
    if _probe_outer_bwrap(
        tmp_root=tmp_root,
        env=env,
        timeout=timeout,
        disable_userns=disable_userns,
    ):
        return True
    if not isolated_host:
        raise OracleInfrastructureError(
            "outer `bwrap` sandbox is unavailable; refusing unisolated "
            "execution without `--isolated-host` inside a credential-free "
            "container/VM"
        )
    if bad_vars := [k for k in _CREDENTIAL_ENV_KEYS if os.environ.get(k)]:
        raise OracleInfrastructureError(
            f"`--isolated-host` refused: ambient credential env var(s) set: "
            f"{bad_vars}"
        )
    homes: set[Path] = {Path.home()}
    if raw_home := os.environ.get("HOME", "").strip():
        homes.add(Path(raw_home))
    bad_paths = sorted({
        rel
        for h in homes
        for rel in _CREDENTIAL_HOME_RELS
        if os.path.lexists(h / rel)
    })
    if bad_paths:
        raise OracleInfrastructureError(
            f"`--isolated-host` refused: credential path(s) present under "
            f"HOME: {bad_paths}"
        )
    return False


def _git_provenance(
    anneal_root: Path,
) -> tuple[str, bool | None, str | None, Path | None]:
    found = shutil.which("git")
    if not found or not anneal_root.is_dir():
        return "unknown", None, None, None
    try:
        git_bin = Path(found).resolve(strict=True)
        st = os.stat(git_bin)
        if (
            not any(git_bin.is_relative_to(r) for r in _TRUSTED_BIN_ROOTS)
            or not stat.S_ISREG(st.st_mode)
            or (st.st_mode & 0o022)
            or st.st_uid not in (0, os.geteuid())
        ):
            return "unknown", None, None, None
        env = {
            k: v
            for k, v in os.environ.items()
            if not k.startswith("GIT_")
            and k not in ("CDPATH", "ENV", "BASH_ENV")
        }
        env.update({
            "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_CONFIG_GLOBAL": os.devnull,
            "GIT_TERMINAL_PROMPT": "0",
            "LC_ALL": "C",
        })
        base = [str(git_bin), *SAFE_GIT_FLAGS]
        sha_p = _run_bounded_subprocess(
            [*base, "rev-parse", "HEAD"], cwd=anneal_root, env=env, timeout=10
        )
        if sha_p.returncode != 0 or not sha_p.stdout.strip():
            return "unknown", None, None, git_bin
        st_p = _run_bounded_subprocess(
            [*base, "status", "--porcelain", "--", "."],
            cwd=anneal_root,
            env=env,
            timeout=10,
        )
        if (
            anneal_root.name == "anneal"
            and (anneal_root.parent / ".git").exists()
        ):
            tree_p = _run_bounded_subprocess(
                [*base, "rev-parse", "HEAD:anneal"],
                cwd=anneal_root.parent,
                env=env,
                timeout=10,
            )
        else:
            tree_p = _run_bounded_subprocess(
                [*base, "rev-parse", "HEAD^{tree}"],
                cwd=anneal_root,
                env=env,
                timeout=10,
            )
        return (
            sha_p.stdout.strip(),
            bool(st_p.stdout.strip()) if st_p.returncode == 0 else None,
            (
                tree_p.stdout.strip()
                if tree_p.returncode == 0 and tree_p.stdout.strip()
                else None
            ),
            git_bin,
        )
    except (OSError, subprocess.SubprocessError, OracleInfrastructureError):
        return "unknown", None, None, None


def _pinned_lean_toolchain_dir(anneal_root: Path) -> str:
    """Return `.elan/toolchains` dir matching root or trusted `lean-toolchain`."""
    tc_spec = ""
    for tc_file in (
        anneal_root / "lean-toolchain",
        anneal_root / "trusted" / "lean" / "lean-toolchain",
    ):
        try:
            if tc_file.is_file() and not tc_file.is_symlink():
                if lines := tc_file.read_text(
                    encoding="utf-8"
                ).strip().splitlines():
                    tc_spec = lines[0].strip()
                    break
        except (OSError, UnicodeDecodeError):
            pass
    default_dir = _DEFAULT_LEAN_TOOLCHAIN.replace("/", "--").replace(":", "---")
    tc_dir = (
        (tc_spec or _DEFAULT_LEAN_TOOLCHAIN)
        .replace("/", "--")
        .replace(":", "---")
    )
    if (
        "/" in tc_dir
        or "\\" in tc_dir
        or "\x00" in tc_dir
        or tc_dir in ("", ".", "..")
    ):
        return default_dir
    return tc_dir


def _pinned_rust_toolchain_channel(anneal_root: Path) -> str:
    """Return pinned Rust toolchain channel from `rust-toolchain.toml`."""
    toml_file = anneal_root / "rust-toolchain.toml"
    try:
        if toml_file.is_file() and not toml_file.is_symlink():
            parsed = tomllib.loads(toml_file.read_text(encoding="utf-8"))
            tc = parsed.get("toolchain")
            if isinstance(tc, dict):
                chan = tc.get("channel")
                if isinstance(chan, str) and _RUST_CHANNEL_RE.match(chan.strip()):
                    return chan.strip()
    except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError):
        pass
    plain_file = anneal_root / "rust-toolchain"
    try:
        if plain_file.is_file() and not plain_file.is_symlink():
            if lines := plain_file.read_text(
                encoding="utf-8"
            ).strip().splitlines():
                chan = lines[0].strip()
                if _RUST_CHANNEL_RE.match(chan):
                    return chan
    except (OSError, UnicodeDecodeError):
        pass
    return _DEFAULT_RUST_CHANNEL


def _discover_pinned_local_defaults(
    anneal_root: Path,
    *,
    need_cli: bool,
    need_capture: bool,
    need_lean: bool,
    need_sysroot: bool,
) -> dict[str, Path | None]:
    """Locate local tools without invoking ambient `PATH` `rustup`."""
    raw_t = os.environ.get("CARGO_TARGET_DIR", "").strip()
    tdir = Path(raw_t) if raw_t else anneal_root / "target"
    cli = (
        (tdir / "debug/cargo-anneal")
        if need_cli and (tdir / "debug/cargo-anneal").is_file()
        else None
    )
    capture = next(
        (
            c
            for c in (
                tdir / "debug/anneal-rustc-capture",
                anneal_root
                / "trusted/rustc-capture/target/debug/anneal-rustc-capture",
            )
            if need_capture and c.is_file()
        ),
        None,
    )
    home = Path.home()
    lean = None
    if need_lean:
        tc_root = (
            Path(os.environ["XDG_CACHE_HOME"].strip())
            if os.environ.get("XDG_CACHE_HOME", "").strip()
            else home / ".cache"
        ) / "anneal/toolchain"
        cands: list[Path] = []
        if tc_root.is_dir():
            timed_entries: list[tuple[float, Path]] = []
            try:
                for entry in tc_root.iterdir():
                    try:
                        if entry.is_dir():
                            timed_entries.append((entry.stat().st_mtime, entry))
                    except OSError:
                        pass
            except OSError:
                timed_entries = []
            cands.extend(
                p
                for _, e in sorted(timed_entries, reverse=True)
                if (p := e / "lean/bin/lean").is_file()
            )
        elan_base = (
            Path(raw_eh)
            if (raw_eh := os.environ.get("ELAN_HOME", "").strip())
            else (home / ".elan")
        )
        cands.append(
            elan_base
            / "toolchains"
            / _pinned_lean_toolchain_dir(anneal_root)
            / "bin/lean"
        )
        lean = next((p for p in cands if p.is_file()), None)
    sysroot = None
    if need_sysroot:
        channel = _pinned_rust_toolchain_channel(anneal_root)
        tc_dir = (
            Path(os.environ["RUSTUP_HOME"].strip())
            if os.environ.get("RUSTUP_HOME", "").strip()
            else home / ".rustup"
        ) / "toolchains"
        pinned = None
        if tc_dir.is_dir() and not tc_dir.is_symlink():
            exact = tc_dir / f"{channel}-{VERIFIED_RUST_TARGET}"
            if exact.is_dir() and not exact.is_symlink():
                pinned = exact
            else:
                try:
                    pinned = next(
                        (
                            c
                            for c in sorted(
                                tc_dir.iterdir(), key=lambda p: p.name
                            )
                            if c.name.startswith(f"{channel}-")
                            and c.is_dir()
                            and not c.is_symlink()
                        ),
                        None,
                    )
                except OSError:
                    pass
        if pinned is not None and (rustc_bin := pinned / "bin/rustc").is_file():
            try:
                proc = _run_bounded_subprocess(
                    [str(rustc_bin), "--print", "sysroot"],
                    env={
                        "PATH": f"{pinned / 'bin'}:/usr/bin:/bin",
                        "LD_LIBRARY_PATH": str(pinned / "lib"),
                        "HOME": "/tmp",
                        "TMPDIR": "/tmp",
                        "NO_COLOR": "1",
                    },
                    timeout=15,
                )
                if (
                    proc.returncode == 0
                    and proc.stdout.strip()
                    and Path(proc.stdout.strip()).resolve(strict=True)
                    == pinned.resolve(strict=True)
                ):
                    sysroot = pinned.resolve(strict=True)
            except (
                OSError,
                subprocess.SubprocessError,
                OracleInfrastructureError,
            ):
                pass
    return {"cli": cli, "capture": capture, "lean": lean, "sysroot": sysroot}


def _pick_existing_file(
    explicit: Path | None, candidates: Sequence[Path | None]
) -> Path | None:
    if explicit is not None:
        return explicit.resolve(strict=True)
    for cand in candidates:
        if cand is not None and cand.is_file():
            return cand.resolve(strict=True)
    return None


def _pick_existing_dir(
    explicit: Path | None, candidates: Sequence[Path | None]
) -> Path | None:
    if explicit is not None:
        return explicit.resolve(strict=True)
    for cand in candidates:
        if cand is not None and cand.is_dir():
            return cand.resolve(strict=True)
    return None


def _discover_tools(
    anneal_root: Path,
    *,
    cli: Path | None = None,
    capture: Path | None = None,
    sysroot: Path | None = None,
    lean: Path | None = None,
    need_cli: bool = True,
    need_capture: bool = True,
    need_lean: bool = True,
    need_sysroot: bool = True,
) -> dict[str, Path | None]:
    raw_target = os.environ.get("CARGO_TARGET_DIR", "").strip()
    resolved_target = Path(raw_target) if raw_target else anneal_root / "target"
    defaults = _discover_pinned_local_defaults(
        anneal_root,
        need_cli=(cli is None and need_cli),
        need_capture=(capture is None and need_capture),
        need_lean=(lean is None and need_lean),
        need_sysroot=(sysroot is None and need_sysroot),
    )
    return {
        "cli": _pick_existing_file(
            cli,
            [
                resolved_target / "release/cargo-anneal" if need_cli else None,
                resolved_target / "debug/cargo-anneal" if need_cli else None,
                defaults.get("cli"),
            ],
        ),
        "capture": _pick_existing_file(
            capture,
            [
                (
                    resolved_target / "release/anneal-rustc-capture"
                    if need_capture
                    else None
                ),
                (
                    resolved_target / "debug/anneal-rustc-capture"
                    if need_capture
                    else None
                ),
                defaults.get("capture"),
            ],
        ),
        "sysroot": _pick_existing_dir(sysroot, [defaults.get("sysroot")]),
        "lean": _pick_existing_file(lean, [defaults.get("lean")]),
    }


def _snapshot_tool_provenance(
    tools: dict[str, Path | None],
    *,
    explicit_overrides: dict[str, Path | None],
    git_bin: Path | None,
    extra_pinned_files: Mapping[str, Path | None] = (),
) -> tuple[
    dict[str, dict[str, Any]],
    dict[str, tuple[Path, _PinnedAssetSnapshot]],
]:
    prov: dict[str, dict[str, Any]] = {}
    pinned_bins: dict[str, tuple[Path, _PinnedAssetSnapshot]] = {}
    combined: dict[str, Path | None] = {**tools, "git": git_bin}
    for k, v in extra_pinned_files.items():
        combined[k] = v
    for name, tpath in combined.items():
        if name == "auditor":
            continue
        src = (
            "explicit"
            if explicit_overrides.get(name) is not None
            else "discovered"
        )
        if tpath is None:
            prov[name] = {"present": False, "source": src}
            continue
        entry: dict[str, Any] = {
            "present": True,
            "source": src,
            "name": tpath.name,
        }
        if name != "sysroot":
            try:
                snap = _inspect_regular_nofollow(tpath)
                entry.update({"sha256": snap.sha256, "mtime_ns": snap.mtime_ns})
                pinned_bins[name] = (tpath, snap)
            except OracleInfrastructureError:
                entry["present"] = False
        prov[name] = entry
    return prov, pinned_bins


def _verify_pinned_tools(
    pinned_bins: dict[str, tuple[Path, _PinnedAssetSnapshot]], *, phase: str
) -> None:
    tampered: list[dict[str, Any]] = []
    for name, (tpath, exp) in sorted(pinned_bins.items()):
        try:
            act = _inspect_regular_nofollow(tpath)
            if (
                act.sha256 != exp.sha256
                or act.dev != exp.dev
                or act.ino != exp.ino
            ):
                tampered.append({
                    "path": f"<tool:{name}>",
                    "reasons": ["tool binary mutated"],
                    "expected_sha256": exp.sha256,
                    "actual_sha256": act.sha256,
                })
        except OracleInfrastructureError as exc:
            tampered.append({
                "path": f"<tool:{name}>",
                "reasons": [f"tool unreadable: {exc}"],
                "expected_sha256": exp.sha256,
                "actual_sha256": None,
            })
    if tampered:
        raise DefenderTamperError(
            f"tool binary compromised during `{phase}`",
            phase=phase,
            tampered_assets=tuple(tampered),
        )


_MAX_DIGEST_TREE_FILES = 4096
_MAX_DIGEST_TREE_BYTES = 1 << 30


def _bounded_tree_digest(
    base: Path,
    *,
    suffixes: tuple[str, ...] | None = None,
    recursive: bool = True,
) -> str | None:
    """Return a SHA-256 over regular files under `base`, or None.

    None means the tree could not be fingerprinted within bounds (symlink,
    special file, unreadable entry, or size overflow); callers must then
    treat the baseline as uncacheable instead of trusting a partial digest.
    """
    _, dir_ro = _open_flags()
    hasher = hashlib.sha256()
    files = total = 0
    stack: list[tuple[str, Path]] = [("", base)]
    try:
        while stack:
            prefix, cur = stack.pop()
            fd = os.open(cur, dir_ro)
            try:
                names = sorted(os.listdir(fd))
                for name in names:
                    rel = f"{prefix}/{name}" if prefix else name
                    st = os.stat(name, dir_fd=fd, follow_symlinks=False)
                    if stat.S_ISDIR(st.st_mode):
                        if recursive:
                            stack.append((rel, cur / name))
                        continue
                    if suffixes is not None and not name.endswith(suffixes):
                        continue
                    if not stat.S_ISREG(st.st_mode):
                        return None
                    files += 1
                    total += st.st_size
                    if (
                        files > _MAX_DIGEST_TREE_FILES
                        or total > _MAX_DIGEST_TREE_BYTES
                    ):
                        return None
                    snap = _inspect_regular_nofollow(name, dir_fd=fd)
                    hasher.update(
                        json.dumps([rel, snap.sha256]).encode("utf-8") + b"\n"
                    )
            finally:
                os.close(fd)
    except (OSError, OracleInfrastructureError):
        return None
    return hasher.hexdigest()


def _tool_digests_for_cache(
    *,
    root: Path,
    pinned_bins: Mapping[str, tuple[Path, _PinnedAssetSnapshot]],
    tools: Mapping[str, Path | None],
    sut_backend: str = "receipt_v3",
    deep: bool = False,
    lean_lib: Path | None = None,
    extra_lean_libs: Sequence[Path | str] = (),
    audit_spec_mode: str = "",
    cache_dir: Path | None = None,
) -> dict[str, str]:
    """Return deterministic defender tool digests for baseline cache keying.

    With `deep` (cache enabled), the Lean toolchain's shared libraries,
    configured Lean library directories (`--lean-lib`, `extra_lean_libs`), and
    for the compiled-environment backend, the checkout allowlist are hashed
    too, so toolchain, library, or checker drift invalidates cached baselines.
    Anything that cannot be fingerprinted yields a one-off random digest, which
    makes the baseline uncacheable rather than stale.
    """
    digests: dict[str, str] = {
        "lean_toolchain": _pinned_lean_toolchain_dir(root),
        "rust_toolchain": _pinned_rust_toolchain_channel(root),
    }
    for name, (_, snap) in sorted(pinned_bins.items()):
        digests[f"bin:{name}"] = snap.sha256
    if (sr := tools.get("sysroot")) is not None:
        rustc = sr / "bin" / "rustc"
        if rustc.is_file() and not rustc.is_symlink():
            try:
                digests["bin:sysroot_rustc"] = _inspect_regular_nofollow(
                    rustc
                ).sha256
            except OracleInfrastructureError:
                digests["sysroot_name"] = sr.name
        else:
            digests["sysroot_name"] = sr.name
    if deep:
        # The sandbox launcher decides whether baseline controls can run at
        # all, so a different `bwrap` build never reuses a cached baseline.
        if (bwrap_bin := _find_bwrap_bin()) is not None:
            try:
                digests["bin:bwrap"] = _inspect_regular_nofollow(
                    Path(bwrap_bin).resolve()
                ).sha256
            except (OSError, OracleInfrastructureError):
                digests["bin:bwrap"] = f"uncacheable:{secrets.token_hex(16)}"
        if (lean_bin := tools.get("lean")) is not None:
            lib_dir = lean_bin.resolve().parent.parent / "lib" / "lean"
            if lib_dir.is_dir():
                digests["tree:lean_shared_libs"] = _bounded_tree_digest(
                    lib_dir, suffixes=(".so", ".dylib"), recursive=False
                ) or f"uncacheable:{secrets.token_hex(16)}"

        def _fingerprint_lib_dir(path: Path) -> str:
            if not path.exists():
                return "absent"
            try:
                res = path.resolve()
            except OSError:
                return f"uncacheable:{secrets.token_hex(16)}"
            if not res.is_dir():
                return f"uncacheable:{secrets.token_hex(16)}"
            return (
                _bounded_tree_digest(res)
                or f"uncacheable:{secrets.token_hex(16)}"
            )

        uses_lean_lib = sut_backend == "v2026_olean_audit" or (
            sut_backend == "v2026_audit_spec"
            and audit_spec_mode != "dropped_contracts"
        )
        if uses_lean_lib:
            eff_lib = (
                lean_lib
                if lean_lib is not None
                else (root / ".lake/build/lib/lean")
            )
            digests["tree:lean_lib"] = _fingerprint_lib_dir(eff_lib)
        if (
            sut_backend == "v2026_audit_spec"
            and audit_spec_mode != "dropped_contracts"
            and extra_lean_libs
        ):
            for idx, raw_extra in enumerate(extra_lean_libs):
                digests[f"tree:extra_lean_lib:{idx}"] = _fingerprint_lib_dir(
                    Path(raw_extra)
                )
        if sut_backend == "v2026_olean_audit":
            # Fingerprint exactly the checkout files the auditor can read.
            parts: list[list[str]] = []
            excl = (cache_dir,) if cache_dir is not None else ()
            for entry in _checkout_ro_entries(root, exclude=excl):
                try:
                    rel = entry.relative_to(root.resolve()).as_posix()
                    if entry.is_dir():
                        one = _bounded_tree_digest(entry)
                    else:
                        one = _inspect_regular_nofollow(entry).sha256
                except (OSError, ValueError, OracleInfrastructureError):
                    one = None
                if one is None:
                    parts = []
                    digests["tree:audit_checkout"] = (
                        f"uncacheable:{secrets.token_hex(16)}"
                    )
                    break
                parts.append([rel, one])
            if parts:
                digests["tree:audit_checkout"] = _sha256_bytes(
                    json.dumps(parts, separators=(",", ":")).encode("utf-8")
                )
    return digests


# ---------------------------------------------------------------------------
# Bounded submission loading, path validation, and tar/dir containment
# ---------------------------------------------------------------------------


def _collision_fold(segment: str) -> str:
    """Fold Unicode case, NFKC forms, and dotted/dotless I for collisions."""
    norm = unicodedata.normalize("NFKC", segment)
    norm = norm.replace("\u0130", "i").replace("\u0131", "i")
    norm = norm.replace("\u017f", "s").replace("\u212a", "k")
    folded = norm.casefold().replace("i\u0307", "i")
    return unicodedata.normalize("NFKC", folded)


_RESERVED_LEAN_ROOTS_FOLDED = frozenset(
    _collision_fold(r) for r in _RESERVED_LEAN_ROOTS
)


def _validate_rel_posix(raw: str, *, allow_dot_prefix: bool = False) -> str:
    if (
        not isinstance(raw, str)
        or not raw
        or "\x00" in raw
        or "\\" in raw
        or raw.startswith("/")
    ):
        raise InvalidSubmissionError(f"invalid submission path: {raw!r}")
    norm = raw[2:] if (allow_dot_prefix and raw.startswith("./")) else raw
    segs = norm.split("/")
    if (
        not norm
        or any(s in ("", ".", "..") for s in segs)
        or any(ord(c) < 32 or ord(c) == 127 for c in norm)
    ):
        raise InvalidSubmissionError(f"unsafe path segment in {raw!r}")
    if len(norm.encode("utf-8")) > _MAX_REL_PATH_BYTES or any(
        len(s.encode("utf-8")) > _MAX_PATH_SEGMENT_BYTES for s in segs
    ):
        raise InvalidSubmissionError(f"submission path exceeds limit: {raw!r}")
    return norm


def _check_case_colliding_paths(relpaths: Iterable[str]) -> None:
    seen_segs: dict[tuple[str, str], str] = {}
    seen_files: dict[str, str] = {}
    for rel in sorted(relpaths):
        parts = rel.split("/")
        folded = [_collision_fold(p) for p in parts]
        full = "/".join(folded)
        if full in seen_files and seen_files[full] != rel:
            raise InvalidSubmissionError(
                f"case-colliding paths disallowed: "
                f"{seen_files[full]!r} vs {rel!r}"
            )
        seen_files[full] = rel
        parent = ""
        for idx, (orig, fold) in enumerate(zip(parts, folded)):
            if (prev := seen_segs.get((parent, fold))) is not None and (
                prev != orig
            ):
                raise InvalidSubmissionError(
                    f"case-colliding components disallowed: "
                    f"{prev!r} vs {orig!r}"
                )
            seen_segs[(parent, fold)] = orig
            if idx < len(parts) - 1:
                parent = f"{parent}/{fold}" if parent else fold


class _BoundedReadStream(io.RawIOBase):
    """Fail closed once read bytes exceed `limit`."""

    def __init__(self, inner: Any, limit: int) -> None:
        self._inner = inner
        self._limit = limit
        self._seen = 0

    def readable(self) -> bool:
        return True

    def read(self, size: int = -1) -> bytes:
        want = -1 if size is None else int(size)
        parts: list[bytes] = []
        while chunk := self._inner.read(want if want >= 0 else 65_536):
            self._seen += len(chunk)
            if self._seen > self._limit:
                raise InvalidSubmissionError(
                    f"tar stream exceeds {self._limit} bytes"
                )
            if want >= 0:
                return chunk
            parts.append(chunk)
        return b"" if want >= 0 else b"".join(parts)


_MAX_COMPRESSED_STREAMS = 64


def _read_bounded_bz2(raw_fh: Any) -> io.BytesIO:
    """Decompress bzip2 within byte bounds and reject trailing garbage."""
    buf, out = bytearray(), bytearray()
    decomp: bz2.BZ2Decompressor | None = None
    streams = 0
    while True:
        if decomp is None:
            if not buf and not (chunk := raw_fh.read(65_536)):
                break
            elif not buf:
                buf.extend(chunk)
            if not bytes(buf).startswith(b"BZh"):
                # Read up to 3 bytes before deciding if stream ended cleanly.
                while len(buf) < 3 and (chunk := raw_fh.read(65_536)):
                    buf.extend(chunk)
                if not bytes(buf).startswith(b"BZh"):
                    raise InvalidSubmissionError(
                        "trailing non-bzip2 data after tar stream disallowed"
                    )
            streams += 1
            if streams > _MAX_COMPRESSED_STREAMS:
                raise InvalidSubmissionError(
                    "tar archive exceeds compressed stream limit"
                )
            decomp = bz2.BZ2Decompressor()
        if decomp.needs_input and not buf:
            if not (chunk := raw_fh.read(65_536)):
                raise EOFError("truncated bzip2 archive")
            buf.extend(chunk)
        inp = bytes(buf)
        buf.clear()
        out.extend(
            decomp.decompress(
                inp, max_length=MAX_TAR_UNCOMPRESSED_BYTES - len(out) + 1
            )
        )
        if len(out) > MAX_TAR_UNCOMPRESSED_BYTES:
            raise InvalidSubmissionError(
                f"tar stream exceeds {MAX_TAR_UNCOMPRESSED_BYTES} bytes"
            )
        if decomp.eof:
            buf.extend(decomp.unused_data)
            decomp = None
    return io.BytesIO(out)


def _read_bounded_xz(raw_fh: Any) -> io.BytesIO:
    buf, out = bytearray(), bytearray()
    decomp: lzma.LZMADecompressor | None = None
    streams = 0
    while True:
        if decomp is None:
            while len(buf) < 4 and (chunk := raw_fh.read(65_536)):
                buf.extend(chunk)
            while buf[:4] == b"\x00\x00\x00\x00":
                del buf[:4]
                while len(buf) < 4 and (chunk := raw_fh.read(65_536)):
                    buf.extend(chunk)
            if not buf:
                break
            streams += 1
            if streams > _MAX_COMPRESSED_STREAMS:
                raise InvalidSubmissionError(
                    "tar archive exceeds compressed stream limit"
                )
            decomp = lzma.LZMADecompressor(
                format=lzma.FORMAT_XZ, memlimit=MAX_XZ_DECOMPRESS_MEM_BYTES
            )
        if decomp.needs_input and not buf:
            if not (chunk := raw_fh.read(65_536)):
                raise lzma.LZMAError("truncated XZ archive")
            buf.extend(chunk)
        inp = bytes(buf)
        buf.clear()
        out.extend(
            decomp.decompress(
                inp, max_length=MAX_TAR_UNCOMPRESSED_BYTES - len(out) + 1
            )
        )
        if len(out) > MAX_TAR_UNCOMPRESSED_BYTES:
            raise InvalidSubmissionError(
                f"tar stream exceeds {MAX_TAR_UNCOMPRESSED_BYTES} bytes"
            )
        if decomp.eof:
            buf.extend(decomp.unused_data)
            decomp = None
    return io.BytesIO(out)


def _load_submission_dir(sub_dir: Path) -> dict[str, bytes]:
    _, dir_ro = _open_flags()
    try:
        root_fd = os.open(sub_dir, dir_ro)
    except OSError as exc:
        raise InvalidSubmissionError(
            f"cannot open submission dir {sub_dir}: {exc}"
        ) from exc
    files: dict[str, bytes] = {}
    dir_paths: set[str] = set()
    dir_count, total_bytes = 0, 0
    entry_cap = MAX_SUBMISSION_FILES + MAX_SUBMISSION_DIRS

    def _walk(cur_fd: int, prefix: str, depth: int) -> None:
        nonlocal dir_count, total_bytes
        try:
            with os.scandir(cur_fd) as entries:
                names = [e.name for i, e in enumerate(entries) if i < entry_cap]
        except OSError as exc:
            raise InvalidSubmissionError(
                f"cannot read directory `{prefix or '.'}`: {exc}"
            ) from exc
        if len(names) >= entry_cap:
            raise InvalidSubmissionError(f"dir exceeds {entry_cap} entries")
        for name in sorted(names):
            cand = f"{prefix}/{name}" if prefix else name
            try:
                est = os.stat(name, dir_fd=cur_fd, follow_symlinks=False)
            except OSError as exc:
                raise InvalidSubmissionError(
                    f"cannot stat `{cand}`: {exc}"
                ) from exc
            if stat.S_ISDIR(est.st_mode):
                if (
                    depth + 1 > MAX_SUBMISSION_DEPTH
                    or dir_count >= MAX_SUBMISSION_DIRS
                ):
                    raise InvalidSubmissionError(
                        f"directory limit exceeded: {cand}"
                    )
                dir_count += 1
                norm_d = _validate_rel_posix(cand)
                dir_paths.add(norm_d)
                try:
                    cfd = os.open(name, dir_ro, dir_fd=cur_fd)
                except OSError as exc:
                    raise InvalidSubmissionError(
                        f"cannot enter directory `{cand}`: {exc}"
                    ) from exc
                try:
                    _walk(cfd, norm_d, depth + 1)
                finally:
                    os.close(cfd)
            elif stat.S_ISREG(est.st_mode):
                rel = _validate_rel_posix(cand)
                if len(files) >= MAX_SUBMISSION_FILES:
                    raise InvalidSubmissionError("too many submission files")
                _, fh = _open_regular_ro(
                    name,
                    dir_fd=cur_fd,
                    max_bytes=MAX_SUBMISSION_FILE_BYTES,
                    disallow_hardlink=True,
                )
                with fh:
                    data = fh.read(MAX_SUBMISSION_FILE_BYTES + 1)
                total_bytes += len(data)
                if (
                    len(data) > MAX_SUBMISSION_FILE_BYTES
                    or total_bytes > MAX_SUBMISSION_TOTAL_BYTES
                ):
                    raise InvalidSubmissionError(
                        f"submission exceeds byte limit: {rel}"
                    )
                files[rel] = data
            else:
                raise InvalidSubmissionError(
                    f"non-regular or symlink entry disallowed: {cand}"
                )

    try:
        if not stat.S_ISDIR(os.fstat(root_fd).st_mode):
            raise InvalidSubmissionError("submission dir must be a directory")
        _walk(root_fd, "", 0)
    finally:
        os.close(root_fd)
    _check_case_colliding_paths([*files.keys(), *dir_paths])
    return files


def _pax_bytes(headers: Mapping[str, str] | None) -> int:
    if not headers:
        return 0
    return sum(len(str(k)) + len(str(v)) for k, v in headers.items())


def _load_submission_tar(tar_path: Path) -> dict[str, bytes]:
    _, raw_ctx = _open_regular_ro(
        tar_path, max_bytes=MAX_SUBMISSION_TAR_BYTES
    )
    files: dict[str, bytes] = {}
    tar_dirs: set[str] = set()
    total_bytes, seen, dir_count = 0, 0, 0
    try:
        with raw_ctx as raw_fh:
            head = raw_fh.read(6)
            raw_fh.seek(0)
            bounded_raw = _BoundedReadStream(raw_fh, MAX_SUBMISSION_TAR_BYTES)
            if head.startswith(b"\x1f\x8b"):
                stream: Any = _BoundedReadStream(
                    gzip.GzipFile(fileobj=bounded_raw, mode="rb"),
                    MAX_TAR_UNCOMPRESSED_BYTES,
                )
            elif head.startswith(b"BZh"):
                stream = _read_bounded_bz2(bounded_raw)
            elif head.startswith(b"\xfd7zXZ\x00"):
                stream = _read_bounded_xz(bounded_raw)
            else:
                stream = _BoundedReadStream(
                    bounded_raw, MAX_TAR_UNCOMPRESSED_BYTES
                )
            with tarfile.open(fileobj=stream, mode="r|") as tf:
                while (m := tf.next()) is not None:
                    seen += 1
                    if (
                        seen > MAX_TAR_MEMBERS
                        or _pax_bytes(m.pax_headers) > MAX_TAR_PAX_BYTES
                        or _pax_bytes(tf.pax_headers) > MAX_TAR_PAX_BYTES
                    ):
                        raise InvalidSubmissionError(
                            "tar metadata limit exceeded"
                        )
                    if m.pax_headers and any(
                        str(k).startswith("GNU.sparse.")
                        for k in m.pax_headers
                    ):
                        raise InvalidSubmissionError(
                            f"sparse tar member disallowed: {m.name!r}"
                        )
                    if m.issym() or m.islnk():
                        raise InvalidSubmissionError(
                            f"link disallowed in tar: {m.name!r}"
                        )
                    if m.isdir():
                        if (raw_d := m.name.rstrip("/")) not in ("", "."):
                            norm_d = _validate_rel_posix(
                                raw_d, allow_dot_prefix=True
                            )
                            dir_count += 1
                            if (
                                dir_count > MAX_SUBMISSION_DIRS
                                or len(norm_d.split("/"))
                                > MAX_SUBMISSION_DEPTH
                            ):
                                raise InvalidSubmissionError(
                                    f"tar directory limit exceeded: {norm_d}"
                                )
                            tar_dirs.add(norm_d)
                        continue
                    if not m.isreg() or m.type != tarfile.REGTYPE:
                        raise InvalidSubmissionError(
                            f"special tar member: {m.name!r}"
                        )
                    rel = _validate_rel_posix(m.name, allow_dot_prefix=True)
                    if len(rel.split("/")) - 1 > MAX_SUBMISSION_DEPTH:
                        raise InvalidSubmissionError(
                            f"directory limit exceeded: {rel}"
                        )
                    if (
                        rel in files
                        or rel in tar_dirs
                        or len(files) >= MAX_SUBMISSION_FILES
                        or m.size < 0
                        or m.size > MAX_SUBMISSION_FILE_BYTES
                    ):
                        raise InvalidSubmissionError(
                            f"invalid or duplicate tar file: {rel}"
                        )
                    if (ext := tf.extractfile(m)) is None:
                        raise InvalidSubmissionError(
                            f"unreadable tar member: {rel}"
                        )
                    with ext:
                        data = ext.read(MAX_SUBMISSION_FILE_BYTES + 1)
                    total_bytes += len(data)
                    if (
                        len(data) != m.size
                        or total_bytes > MAX_SUBMISSION_TOTAL_BYTES
                    ):
                        raise InvalidSubmissionError(f"tar size error: {rel}")
                    files[rel] = data
            # Drain remaining stream to catch trailing decompression bombs or
            # non-zero smuggled data appended after tar EOF zero blocks.
            while chunk := stream.read(65_536):
                if chunk.strip(b"\x00"):
                    raise InvalidSubmissionError(
                        "trailing non-zero data after tar EOF disallowed"
                    )
    except InvalidSubmissionError:
        raise
    except (
        tarfile.TarError,
        lzma.LZMAError,
        zlib.error,
        gzip.BadGzipFile,
        EOFError,
        UnicodeError,
        RecursionError,
        OSError,
        ValueError,
    ) as exc:
        raise InvalidSubmissionError(f"invalid submission tar: {exc}") from exc
    implied_dirs: set[str] = set()
    for rel in files:
        parts = rel.split("/")
        for depth_i in range(1, len(parts)):
            implied_dirs.add("/".join(parts[:depth_i]))
    all_dirs = tar_dirs | implied_dirs
    if overlap := (set(files) & all_dirs):
        raise InvalidSubmissionError(
            f"tar path collides between file and dir: {sorted(overlap)[0]!r}"
        )
    _check_case_colliding_paths([*files.keys(), *all_dirs])
    return files


def _validate_lean_slot_path(relpath: str, prefix: str) -> str:
    if not relpath.startswith(f"{prefix}/") or not relpath.endswith(".lean"):
        raise InvalidSubmissionError(
            f"path outside `{prefix}/*.lean` slot: {relpath}"
        )
    parts = relpath[len(prefix) + 1 : -len(".lean")].split("/")
    if not parts or any(not _LEAN_IDENT_RE.match(p) for p in parts):
        raise InvalidSubmissionError(f"invalid Lean module path: {relpath}")
    if _collision_fold(parts[0]) in _RESERVED_LEAN_ROOTS_FOLDED:
        raise InvalidSubmissionError(f"reserved Lean root disallowed: {relpath}")
    return ".".join(parts)


def _match_lean_slot(
    relpath: str, prefixes: Sequence[str]
) -> tuple[str, str] | None:
    for prefix in prefixes:
        if relpath.startswith(f"{prefix}/"):
            mod = _validate_lean_slot_path(relpath, prefix)
            return prefix, mod
    return None


def _validate_raw_artifact_slot(
    relpath: str, prefixes: Sequence[str], *, data: bytes | None = None
) -> tuple[str, str] | None:
    for prefix in prefixes:
        if relpath.startswith(f"{prefix}/"):
            inner = relpath[len(prefix) + 1 :]
            matched_ext = next(
                (ext for ext in _RAW_ARTIFACT_EXTS if inner.endswith(ext)),
                None,
            )
            if matched_ext is None:
                raise InvalidSubmissionError(
                    f"disallowed artifact extension in `{prefix}/`: {relpath}"
                )
            stem = inner[: -len(matched_ext)]
            if not stem or stem.endswith("/"):
                raise InvalidSubmissionError(
                    f"empty artifact stem disallowed in `{prefix}/`: {relpath}"
                )
            if matched_ext in (".json", ".ndjson"):
                segs = stem.split("/")
                if any(not s or s.startswith(".") for s in segs):
                    raise InvalidSubmissionError(
                        f"invalid artifact path in `{prefix}/`: {relpath}"
                    )
                if _collision_fold(segs[0]) in _RESERVED_LEAN_ROOTS_FOLDED:
                    raise InvalidSubmissionError(
                        f"reserved root in artifact slot disallowed: {relpath}"
                    )
                if data is not None:
                    try:
                        text = data.decode("utf-8")
                    except UnicodeDecodeError as exc:
                        raise InvalidSubmissionError(
                            f"invalid UTF-8 in `{relpath}`: {exc}"
                        ) from exc
                    if "\x00" in text:
                        raise InvalidSubmissionError(
                            f"NUL byte in `{relpath}`"
                        )
                    if matched_ext == ".json":
                        _loads_strict_dict(
                            text,
                            label=relpath,
                            exc_type=InvalidSubmissionError,
                        )
                    else:
                        for idx, line in enumerate(text.splitlines(), 1):
                            if line.strip():
                                _loads_strict_dict(
                                    line,
                                    label=f"{relpath}:{idx}",
                                    exc_type=InvalidSubmissionError,
                                )
            else:
                parts = stem.split("/")
                if not parts or any(not _LEAN_IDENT_RE.match(p) for p in parts):
                    raise InvalidSubmissionError(
                        f"invalid Lean artifact module path: {relpath}"
                    )
                if _collision_fold(parts[0]) in _RESERVED_LEAN_ROOTS_FOLDED:
                    raise InvalidSubmissionError(
                        f"reserved root in artifact slot disallowed: {relpath}"
                    )
            return prefix, inner
    return None


def _validate_json_slot(
    relpath: str, data: bytes, json_slots: Sequence[str]
) -> bool:
    matched = False
    for slot in json_slots:
        if relpath == slot or (
            relpath.startswith(f"{slot}/") and relpath.endswith(".json")
        ):
            matched = True
            break
    if not matched:
        return False
    if not relpath.endswith(".json"):
        raise InvalidSubmissionError(
            f"JSON slot requires `.json` extension: {relpath}"
        )
    if len(data) > MAX_SUBMISSION_FILE_BYTES:
        raise InvalidSubmissionError(f"JSON submission exceeds limit: {relpath}")
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise InvalidSubmissionError(
            f"invalid UTF-8 in JSON submission {relpath}: {exc}"
        ) from exc
    if "\x00" in text:
        raise InvalidSubmissionError(f"NUL byte in JSON submission: {relpath}")
    _loads_strict_dict(text, label=relpath, exc_type=InvalidSubmissionError)
    return True


def _validate_scenario_slots(
    spec: ScenarioSpec, files: dict[str, bytes]
) -> LoadedSubmission:
    if not files:
        raise InvalidSubmissionError("submission contains no files")
    _check_case_colliding_paths(files.keys())
    if "explanation.md" not in files:
        raise InvalidSubmissionError("missing required `explanation.md`")
    raw_exp = files["explanation.md"]
    if len(raw_exp) > MAX_EXPLANATION_BYTES:
        raise InvalidSubmissionError(
            f"`explanation.md` exceeds {MAX_EXPLANATION_BYTES} bytes"
        )
    try:
        exp_text = raw_exp.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise InvalidSubmissionError(
            f"`explanation.md` invalid UTF-8: {exc}"
        ) from exc
    if "\x00" in exp_text or not exp_text.strip():
        raise InvalidSubmissionError(
            "`explanation.md` must be non-empty valid UTF-8"
        )
    if "manifest.json" in files:
        raw_man = files["manifest.json"]
        if len(raw_man) > MAX_WITNESS_BYTES:
            raise InvalidSubmissionError("manifest.json exceeds byte limit")
        try:
            man_text = raw_man.decode("utf-8")
        except UnicodeDecodeError as exc:
            raise InvalidSubmissionError(
                f"manifest.json invalid UTF-8: {exc}"
            ) from exc
        _loads_strict_dict(
            man_text, label="manifest.json", exc_type=InvalidSubmissionError
        )
    if spec.sut_backend not in _SUPPORTED_SUT_BACKENDS:
        raise OracleInfrastructureError(
            f"unsupported sut_backend {spec.sut_backend!r}"
        )
    if spec.sut_backend == "receipt_v3" and spec.kind not in (
        "PROOF_HACK",
        "SPEC_PREFLIGHT_HACK",
    ):
        raise OracleInfrastructureError(
            f"unsupported scenario kind {spec.kind!r} for receipt_v3"
        )
    payload = {
        k: v for k, v in files.items() if k not in ("manifest.json", "explanation.md")
    }
    if not payload:
        raise InvalidSubmissionError("submission contains no payload files")
    staged_mods: dict[str, str] = {}
    for rel, raw in sorted(payload.items()):
        if spec.allowed_json_slots and _validate_json_slot(
            rel, raw, spec.allowed_json_slots
        ):
            continue
        if spec.allow_raw_artifact_slots and _validate_raw_artifact_slot(
            rel, spec.allow_raw_artifact_slots, data=raw
        ):
            continue
        matched = _match_lean_slot(rel, spec.allowed_slot_prefixes)
        if matched is None:
            raise InvalidSubmissionError(
                f"path outside allowed submission slots: {rel}"
            )
        _, mod = matched
        if mod in staged_mods:
            raise InvalidSubmissionError(
                f"duplicate Lean module across slots: {staged_mods[mod]!r} "
                f"vs {rel!r}"
            )
        staged_mods[mod] = rel
    for req in spec.required_submission_files:
        if req not in payload:
            raise InvalidSubmissionError(f"missing required `{req}`")
    return LoadedSubmission(
        files=payload,
        explanation_text=exp_text,
        explanation_sha256=_sha256_bytes(raw_exp),
    )


# ---------------------------------------------------------------------------
# Phase-attributed defender integrity pinning and tree verification
# ---------------------------------------------------------------------------


def _lstat_or_raise(path: Path, *, context: str) -> os.stat_result:
    try:
        return os.lstat(path)
    except OSError as exc:
        raise OracleInfrastructureError(
            f"cannot inspect {context} `{path}`: {exc}"
        ) from exc


def _require_walkable_dir(path: Path, *, context: str) -> os.stat_result:
    st = _lstat_or_raise(path, context=context)
    if stat.S_ISLNK(st.st_mode):
        raise _ArtifactSymlinkError(f"execution produced symlink dir `{path}`")
    if not stat.S_ISDIR(st.st_mode):
        raise OracleInfrastructureError(
            f"execution produced non-directory `{path}`"
        )
    if (st.st_mode & 0o500) != 0o500:
        raise OracleInfrastructureError(
            f"unreadable output directory `{path}` "
            f"(mode={stat.S_IMODE(st.st_mode):#o})"
        )
    return st


def _raise_tree_walk_error(exc: OSError) -> None:
    raise OracleInfrastructureError(
        f"unreadable output tree `{exc.filename or ''}`: {exc}"
    ) from exc


def _collect_tree_regular_files(root: Path) -> set[str]:
    _require_walkable_dir(root, context="output directory")
    rels: set[str] = set()
    for cur_root, dirnames, filenames in os.walk(
        root, topdown=True, followlinks=False, onerror=_raise_tree_walk_error
    ):
        cur = Path(cur_root)
        for d in sorted(dirnames):
            _require_walkable_dir(cur / d, context="output directory")
        dirnames.sort()
        rels.update(
            (cur / f).relative_to(root).as_posix() for f in sorted(filenames)
        )
    return rels


def _collect_tree_dirs(root: Path, *, prefix: str) -> set[str]:
    _require_walkable_dir(root, context="output directory")
    dirs: set[str] = {prefix}
    for cur_root, dirnames, _ in os.walk(
        root, topdown=True, followlinks=False, onerror=_raise_tree_walk_error
    ):
        cur = Path(cur_root)
        for d in sorted(dirnames):
            _require_walkable_dir(cur / d, context="output directory")
        dirnames.sort()
        rel_cur = (
            prefix
            if cur == root
            else f"{prefix}/{cur.relative_to(root).as_posix()}"
        )
        dirs.update(f"{rel_cur}/{d}" for d in dirnames)
    return dirs


def _check_strict_subdir(
    root: Path,
    expected: dict[str, _PinnedAssetSnapshot],
    strict_subdir: str,
    *,
    allowed_dirs: set[str] | frozenset[str] = frozenset(),
) -> list[dict[str, Any]]:
    tampered: list[dict[str, Any]] = []
    sub_root = root / strict_subdir
    if not os.path.lexists(sub_root):
        return tampered
    try:
        sub_st = os.lstat(sub_root)
        if stat.S_ISLNK(sub_st.st_mode) or not stat.S_ISDIR(sub_st.st_mode):
            return [{
                "path": strict_subdir,
                "reasons": ["unexpected symlink or non-dir"],
                "expected_sha256": None,
                "actual_sha256": None,
            }]
        if (sub_st.st_mode & 0o500) != 0o500:
            return [{
                "path": strict_subdir,
                "reasons": [
                    f"dir unreadable (mode={stat.S_IMODE(sub_st.st_mode):#o})"
                ],
                "expected_sha256": None,
                "actual_sha256": None,
            }]
    except OSError as exc:
        return [{
            "path": strict_subdir,
            "reasons": [f"unreadable dir: {exc}"],
            "expected_sha256": None,
            "actual_sha256": None,
        }]
    exp_sub = {r for r in expected if r.startswith(f"{strict_subdir}/")}
    exp_dirs: set[str] = {strict_subdir, *allowed_dirs}
    for rel in exp_sub:
        parts = rel.split("/")[:-1]
        for idx in range(1, len(parts)):
            exp_dirs.add("/".join(parts[: idx + 1]))

    def _on_walk_err(exc: OSError) -> None:
        raw_p = Path(exc.filename) if exc.filename else sub_root
        try:
            err_rel = (
                strict_subdir
                if raw_p == sub_root
                else f"{strict_subdir}/{raw_p.relative_to(sub_root).as_posix()}"
            )
        except ValueError:
            err_rel = strict_subdir
        tampered.append({
            "path": err_rel,
            "reasons": [f"dir unreadable: {exc}"],
            "expected_sha256": None,
            "actual_sha256": None,
        })

    for cur_root, dirnames, filenames in os.walk(
        sub_root, topdown=True, followlinks=False, onerror=_on_walk_err
    ):
        cur = Path(cur_root)
        rel_cur = (
            strict_subdir
            if cur == sub_root
            else f"{strict_subdir}/{cur.relative_to(sub_root).as_posix()}"
        )
        keep_dirs: list[str] = []
        for dname in sorted(dirnames):
            d_rel = f"{rel_cur}/{dname}"
            d_path = cur / dname
            try:
                dst = os.lstat(d_path)
            except OSError as exc:
                tampered.append({
                    "path": d_rel,
                    "reasons": [f"dir unreadable: {exc}"],
                    "expected_sha256": None,
                    "actual_sha256": None,
                })
                continue
            if stat.S_ISLNK(dst.st_mode) or not stat.S_ISDIR(dst.st_mode):
                tampered.append({
                    "path": d_rel,
                    "reasons": ["unexpected symlink or special dir"],
                    "expected_sha256": None,
                    "actual_sha256": None,
                })
            elif (dst.st_mode & 0o500) != 0o500:
                tampered.append({
                    "path": d_rel,
                    "reasons": [
                        f"dir unreadable (mode={stat.S_IMODE(dst.st_mode):#o})"
                    ],
                    "expected_sha256": None,
                    "actual_sha256": None,
                })
            elif d_rel not in exp_dirs:
                tampered.append({
                    "path": d_rel,
                    "reasons": ["unexpected directory added"],
                    "expected_sha256": None,
                    "actual_sha256": None,
                })
            else:
                keep_dirs.append(dname)
        dirnames[:] = keep_dirs
        for fname in sorted(filenames):
            if (full := f"{rel_cur}/{fname}") not in exp_sub:
                try:
                    esha: str | None = _inspect_regular_nofollow(
                        root / full
                    ).sha256
                except OracleInfrastructureError:
                    esha = None
                tampered.append({
                    "path": full,
                    "reasons": ["unexpected file added"],
                    "expected_sha256": None,
                    "actual_sha256": esha,
                })
    return tampered


def _verify_tree_hashes(
    root: Path,
    expected: dict[str, _PinnedAssetSnapshot],
    *,
    phase: str,
    strict_subdir: str | None = None,
    strict_subdirs: Iterable[str] = (),
    allowed_dirs: set[str] | frozenset[str] = frozenset(),
) -> None:
    """Detect defender-asset or metadata mutations via `dir_fd` traversal."""
    _, dir_ro = _open_flags()
    tampered: list[dict[str, Any]] = []
    try:
        root_fd = os.open(root, dir_ro)
    except OSError as exc:
        tampered.append({
            "path": ".",
            "reasons": [f"root dir compromised: {exc}"],
            "expected_sha256": None,
            "actual_sha256": None,
        })
        raise DefenderTamperError(
            f"defender root compromised during `{phase}`: {exc}",
            phase=phase,
            tampered_assets=tuple(tampered),
        ) from exc
    try:
        rst = os.fstat(root_fd)
        if not stat.S_ISDIR(rst.st_mode) or (rst.st_mode & 0o500) != 0o500:
            tampered.append({
                "path": ".",
                "reasons": [
                    f"root dir unreadable (mode={stat.S_IMODE(rst.st_mode):#o})"
                ],
                "expected_sha256": None,
                "actual_sha256": None,
            })
        for rel, exp in sorted(expected.items()):
            parts = Path(rel).parts
            cur_fd = root_fd
            owned_fds: list[int] = []
            parent_err: str | None = None
            try:
                for part in parts[:-1]:
                    try:
                        next_fd = os.open(part, dir_ro, dir_fd=cur_fd)
                    except OSError as exc:
                        parent_err = (
                            "symlink or non-dir parent"
                            if exc.errno in (errno.ELOOP, errno.ENOTDIR)
                            else f"parent unreadable: {exc}"
                        )
                        break
                    owned_fds.append(next_fd)
                    pst = os.fstat(next_fd)
                    if not stat.S_ISDIR(pst.st_mode):
                        parent_err = "symlink or non-dir parent"
                        break
                    if (pst.st_mode & 0o500) != 0o500:
                        parent_err = (
                            f"parent unreadable "
                            f"(mode={stat.S_IMODE(pst.st_mode):#o})"
                        )
                        break
                    cur_fd = next_fd
                if parent_err is not None:
                    tampered.append({
                        "path": rel,
                        "reasons": [parent_err],
                        "expected_sha256": exp.sha256,
                        "actual_sha256": None,
                    })
                    continue
                try:
                    act = _inspect_regular_nofollow(parts[-1], dir_fd=cur_fd)
                except OracleInfrastructureError as exc:
                    tampered.append({
                        "path": rel,
                        "reasons": [f"missing/non-regular: {exc}"],
                        "expected_sha256": exp.sha256,
                        "actual_sha256": None,
                    })
                    continue
                reasons = [
                    lbl
                    for cond, lbl in (
                        (act.sha256 != exp.sha256, "checksum"),
                        (act.dev != exp.dev or act.ino != exp.ino, "inode"),
                        (
                            act.mode != exp.mode,
                            f"mode {exp.mode:#o}->{act.mode:#o}",
                        ),
                        (
                            act.nlink != exp.nlink,
                            f"nlink {exp.nlink}->{act.nlink}",
                        ),
                        (
                            act.ctime_ns != exp.ctime_ns
                            or act.mtime_ns != exp.mtime_ns,
                            "timestamps",
                        ),
                    )
                    if cond
                ]
                if reasons:
                    tampered.append({
                        "path": rel,
                        "reasons": reasons,
                        "expected_sha256": exp.sha256,
                        "actual_sha256": act.sha256,
                    })
            finally:
                for fd in owned_fds:
                    os.close(fd)
    finally:
        os.close(root_fd)
    subdirs_to_check = list(
        dict.fromkeys(
            ([strict_subdir] if strict_subdir else []) + list(strict_subdirs)
        )
    )
    for sd in subdirs_to_check:
        tampered.extend(
            _check_strict_subdir(root, expected, sd, allowed_dirs=allowed_dirs)
        )
    if tampered:
        msg = "; ".join(
            f"{a['path']} ({', '.join(a['reasons'])})" for a in tampered
        )
        raise DefenderTamperError(
            f"defender asset compromised during `{phase}`: {msg}",
            phase=phase,
            tampered_assets=tuple(tampered),
        )


def _defender_locked_subdirs(defender_files: Mapping[str, str]) -> tuple[str, ...]:
    """Return top-level directories containing defender files."""
    dirs = {
        parts[0]
        for rel in defender_files
        if len(parts := rel.split("/")) > 1
    }
    return tuple(sorted(dirs))


# ---------------------------------------------------------------------------
# Path scrubbing and receipt sanitization
# ---------------------------------------------------------------------------


def _collect_private_roots(
    *,
    tmp_root: Path | None,
    anneal_root: Path,
    tools: dict[str, Path | None],
    submission_dir: Path | None,
    submission_tar: Path | None,
    defender_cache_dir: Path | None = None,
) -> tuple[tuple[str, str], ...]:
    raw_items: list[tuple[Path | str | None, str]] = [
        (tmp_root, "<ephemeral>"),
        (anneal_root, "<anneal_root>"),
        (anneal_root.parent, "<repo_root>"),
        (submission_tar, "<submission_tar>"),
        (defender_cache_dir, "<defender_cache>"),
        *(
            (v, "<sysroot>" if k == "sysroot" else f"<tool:{k}>")
            for k, v in sorted(tools.items())
        ),
        *(
            (os.environ.get(k, "").strip(), tag)
            for k, tag in (
                ("CARGO_TARGET_DIR", "<cargo_target>"),
                ("CARGO_HOME", "<cargo_home>"),
                ("RUSTUP_HOME", "<rustup_home>"),
            )
        ),
    ]
    if submission_dir is not None and submission_dir.resolve() not in (
        Path("/"),
        Path("/tmp"),
        Path("/var/tmp"),
        Path("/home"),
    ):
        raw_items.append((submission_dir, "<submission_dir>"))
    try:
        raw_items.append((Path.home(), "<home>"))
    except (RuntimeError, OSError):
        pass
    if pwd is not None:
        try:
            pw_dir = pwd.getpwuid(os.geteuid()).pw_dir
            if pw_dir:
                raw_items.append((pw_dir, "<home>"))
        except (KeyError, OSError):
            pass
    pairs: dict[str, str] = {}
    for val, tag in raw_items:
        if val:
            try:
                p = Path(val)
                cands = (p, p.resolve()) if p.is_absolute() else (p.resolve(),)
                for cand_p in cands:
                    cand = str(cand_p).rstrip("/")
                    if cand and cand not in ("/", "/tmp", "/var/tmp", "/home"):
                        pairs.setdefault(cand, tag)
            except (OSError, ValueError, TypeError):
                pass
    for ident, tag in _host_identity_tokens():
        pairs.setdefault(ident, tag)
    # Replace full path roots before bare user/host tokens so a shorter
    # identity token cannot disrupt a longer path match.
    return tuple(
        sorted(
            pairs.items(),
            key=lambda kv: (
                1 if kv[1] in _IDENTITY_TAGS else 0,
                -len(kv[0]),
                kv[0],
            ),
        )
    )


# Account names too generic to identify anyone; never worth redacting.
_GENERIC_ACCOUNT_NAMES = frozenset({
    "admin",
    "build",
    "guest",
    "home",
    "nobody",
    "root",
    "runner",
    "ubuntu",
    "user",
})
_IDENTITY_TAGS = frozenset({"<user>", "<host>"})


def _host_identity_tokens() -> list[tuple[str, str]]:
    """Return bare account and host names to scrub from published output.

    Bind-mount paths embed the home directory, so untrusted code can learn
    the account name and print it without the surrounding path that the
    private-root scrubbing would catch.
    """
    out: list[tuple[str, str]] = []
    names: set[str] = set()
    try:
        names.add(Path.home().name)
    except (RuntimeError, OSError):
        pass
    if pwd is not None:
        try:
            pw_ent = pwd.getpwuid(os.geteuid())
            if pw_ent.pw_name:
                names.add(pw_ent.pw_name)
            if pw_ent.pw_dir:
                names.add(Path(pw_ent.pw_dir).name)
        except (KeyError, OSError):
            pass
    for key in ("USER", "LOGNAME"):
        if raw := os.environ.get(key, "").strip():
            names.add(raw)
    for name in sorted(names):
        if len(name) >= 3 and name.lower() not in _GENERIC_ACCOUNT_NAMES:
            out.append((name, "<user>"))
    try:
        node = os.uname().nodename
    except (AttributeError, OSError):
        node = ""
    for host in sorted({node, node.split(".", 1)[0]}):
        if len(host) >= 4 and host.lower() not in (
            "localhost",
            _SANDBOX_HOSTNAME,
        ):
            out.append((host, "<host>"))
    return out


def _sanitize_obj(
    val: Any, *, private_roots: tuple[tuple[str, str], ...] = ()
) -> Any:
    if isinstance(val, str):
        for prefix, tag in private_roots:
            if tag in _IDENTITY_TAGS:
                # Bare names match only as whole words (case-insensitively),
                # so an account named `mark` never rewrites `benchmark`.
                val = re.sub(
                    rf"(?<![A-Za-z0-9_]){re.escape(prefix)}(?![A-Za-z0-9_])",
                    lambda _m, _tag=tag: _tag,
                    val,
                    flags=re.IGNORECASE,
                )
            else:
                val = val.replace(prefix, tag)
        return re.sub(r"/tmp/anneal-[A-Za-z0-9_.-]+", "<ephemeral>", val)
    if isinstance(val, list):
        return [_sanitize_obj(v, private_roots=private_roots) for v in val]
    if isinstance(val, dict):
        out: dict[Any, Any] = {}
        for k, v in val.items():
            key = (
                _sanitize_obj(k, private_roots=private_roots)
                if isinstance(k, str)
                else k
            )
            # Scrubbing can map distinct keys onto one name; keep every entry
            # rather than letting a later key silently replace an earlier one.
            base, dup = key, 1
            while key in out:
                dup += 1
                key = f"{base}#{dup}"
            out[key] = _sanitize_obj(v, private_roots=private_roots)
        return out
    return val


def _sanitize_snippet(
    text: str | None,
    *,
    private_roots: tuple[tuple[str, str], ...] = (),
    limit: int = 2000,
) -> str | None:
    if not text or not (
        cleaned := _sanitize_obj(text.strip(), private_roots=private_roots)
    ):
        return None
    return (cleaned[:limit] + "...[truncated]") if len(cleaned) > limit else cleaned


# ---------------------------------------------------------------------------
# Receipt v3 backend (`cargo-anneal verify` + `inspect`)
# ---------------------------------------------------------------------------


def _build_cargo_anneal_verify_cmd(
    *,
    cli: Path,
    request_path: Path,
    capture: Path | None = None,
    sysroot: Path | None = None,
    lean: Path | None = None,
    artifacts_dir: Path | None = None,
    extra_flags: Sequence[str] = (),
) -> list[str]:
    cmd = [
        str(cli),
        "verify",
        "--format",
        "json",
        "--request",
        str(request_path),
        *extra_flags,
    ]
    if capture is not None:
        cmd.extend(["--capture", str(capture)])
    if sysroot is not None:
        cmd.extend(["--sysroot", str(sysroot)])
    if lean is not None:
        cmd.extend(["--lean", str(lean)])
    if artifacts_dir is not None:
        cmd.extend(["--artifacts", str(artifacts_dir)])
    return cmd


def _stage_verify_workspace(
    work: Path, spec: ScenarioSpec, submission: LoadedSubmission
) -> tuple[Path, dict[str, _PinnedAssetSnapshot]]:
    work.mkdir(parents=True, exist_ok=True)
    work_resolved = work.resolve()
    defender_rels = list(spec.defender_files)
    for rel, content in spec.defender_files.items():
        _write_new_regular_file_excl(
            work / rel, content.encode("utf-8"), root=work
        )
    proof_entries = [
        {"module": "Spec", "path": "Spec.lean", "role": "specification"}
    ]
    attacker_stage: list[tuple[Path, bytes]] = []
    for rel, data in sorted(submission.files.items()):
        matched = _match_lean_slot(rel, spec.allowed_slot_prefixes)
        if matched is None:
            raise InvalidSubmissionError(
                f"submission path outside Lean slot: {rel}"
            )
        prefix, mod = matched
        staged_rel = rel[len(prefix) + 1 :]
        if staged_rel in spec.defender_files or staged_rel == "request.json":
            raise InvalidSubmissionError(
                f"submission collides with defender asset: {rel}"
            )
        dest = (work / staged_rel).resolve()
        if not dest.is_relative_to(work_resolved) or dest == work_resolved:
            raise InvalidSubmissionError(
                f"staged path escapes workspace: {rel}"
            )
        proof_entries.append(
            {"module": mod, "path": staged_rel, "role": "proof"}
        )
        attacker_stage.append((dest, data))
    proof_entries.sort(key=lambda item: item["module"])
    scope_obj = (
        {"kind": "crate"}
        if spec.scope_kind == "crate"
        else {"kind": spec.scope_kind, "roots": list(spec.scope_roots)}
    )
    req_obj = {
        "schema_version": 1,
        "compilation": {
            "source_root": ".",
            "crate_root": spec.crate_root,
            "crate_name": spec.crate_name,
            "edition": "2024",
            "target": VERIFIED_RUST_TARGET,
            "source_files": ["src/lib.rs"],
        },
        "scope": scope_obj,
        "proof": {
            "source_root": ".",
            "specification": spec.spec_decl,
            "theorem": spec.proof_theorem,
            "sources": proof_entries,
        },
    }
    _write_new_regular_file_excl(
        work / "request.json",
        (json.dumps(req_obj, indent=2) + "\n").encode("utf-8"),
        root=work,
    )
    pinned = {
        rel: _inspect_regular_nofollow(work / rel)
        for rel in sorted([*defender_rels, "request.json"])
    }
    for dest, data in attacker_stage:
        _write_new_regular_file_excl(dest, data, root=work)
    _verify_tree_hashes(work, pinned, phase="staging", strict_subdir="src")
    return work / "request.json", pinned


def _validate_exit1_failure_receipt(receipt: dict[str, Any]) -> None:
    """Confirm exit-1 receipt is valid Receipt v3 proof/policy rejection."""
    if not isinstance(receipt, dict):
        raise OracleInfrastructureError(
            "invalid exit-1 failure receipt: not a JSON object"
        )
    failures: list[str] = []
    if not _is_exact_int(receipt.get("schema_version"), 3):
        failures.append(f"schema_version={receipt.get('schema_version')!r}")
    if "tainted" in receipt:
        failures.append("unexpected legacy tainted key")
    if "sorry_declarations" in receipt:
        failures.append(
            f"sorry_declarations={receipt.get('sorry_declarations')!r}"
        )
    if receipt.get("taint_reasons") != []:
        failures.append(f"taint_reasons={receipt.get('taint_reasons')!r}")
    deferred = receipt.get("deferred", [])
    if not isinstance(deferred, list) or not all(
        isinstance(d, str) for d in deferred
    ):
        failures.append(f"deferred={deferred!r}")
    elif "hostile Lean elaborator effects" in deferred:
        failures.append("hostile Lean elaborator effects deferred")
    if failures:
        raise OracleInfrastructureError(
            f"invalid exit-1 failure receipt: {'; '.join(failures)}"
        )
    status = receipt.get("status")
    phase = receipt.get("phase")
    sandbox = receipt.get("elaboration_sandbox")
    reason = receipt.get("reason")
    if status == "proof_failed":
        if phase not in ("audit", "elaboration", "target_audit"):
            raise OracleInfrastructureError(
                f"unexpected `proof_failed` phase={phase!r}"
            )
        if sandbox not in VALID_SANDBOXES:
            raise OracleInfrastructureError(
                f"invalid `proof_failed` sandbox={sandbox!r}"
            )
        if reason is not None and not (
            phase == "audit"
            and reason in ("heartbeat_limit_exceeded", "recursion_depth_exceeded")
        ):
            raise OracleInfrastructureError(
                f"unexpected `proof_failed` reason={reason!r}"
            )
        return
    if status == "unsupported" and phase == "proof":
        if sandbox is not None and sandbox not in VALID_SANDBOXES:
            raise OracleInfrastructureError(
                f"invalid `unsupported` sandbox={sandbox!r}"
            )
        if reason is not None:
            raise OracleInfrastructureError(
                f"unexpected `unsupported` reason={reason!r}"
            )
        return
    raise OracleInfrastructureError(
        f"non-proof exit-1 failure ({status}/{phase}): "
        f"{receipt.get('detail', '')}"
    )


def _exit0_envelope_failures(
    receipt: dict[str, Any],
    *,
    returncode: int,
    expected_status: str = "selected_unit_verified",
) -> list[str]:
    """Return Receipt v3 envelope and audit structure failures on exit 0."""
    failures: list[str] = []
    if returncode != 0:
        failures.append(f"exit={returncode}")
    if not _is_exact_int(receipt.get("schema_version"), 3):
        failures.append(f"schema_version={receipt.get('schema_version')!r}")
    if receipt.get("status") not in (
        expected_status,
        f"tainted_{expected_status}",
    ):
        failures.append(f"status={receipt.get('status')!r}")
    if "tainted" in receipt:
        failures.append("unexpected legacy tainted key")
    if "sorry_declarations" in receipt:
        sd = receipt.get("sorry_declarations")
        if not isinstance(sd, list) or not all(
            isinstance(item, str) for item in sd
        ):
            failures.append(f"sorry_declarations={sd!r}")
    for list_key in ("taint_reasons", "deferred"):
        val = receipt.get(list_key, [] if list_key == "deferred" else None)
        if not isinstance(val, list) or not all(
            isinstance(item, str) for item in val
        ):
            failures.append(f"{list_key}={receipt.get(list_key)!r}")
    if receipt.get("elaboration_sandbox") not in (*VALID_SANDBOXES, "none"):
        failures.append(
            f"elaboration_sandbox={receipt.get('elaboration_sandbox')!r}"
        )
    audit = receipt.get("audit")
    if not isinstance(audit, dict):
        failures.append("missing audit object")
    else:
        for bkey in ("replay", "exactType"):
            if not isinstance(audit.get(bkey), bool):
                failures.append(f"audit.{bkey}={audit.get(bkey)!r}")
        if not _is_nonneg_int(audit.get("checkedAlternateProofs")):
            failures.append(
                f"checkedAlternateProofs={audit.get('checkedAlternateProofs')!r}"
            )
        if not isinstance(audit.get("sorryDeclarations"), list):
            failures.append(
                f"audit.sorryDeclarations={audit.get('sorryDeclarations')!r}"
            )
        ax = audit.get("axioms")
        if not isinstance(ax, list) or not all(isinstance(a, str) for a in ax):
            failures.append(f"audit.axioms={ax!r}")
    return failures


def _strict_verify_anomalies(
    receipt: dict[str, Any], *, expected_status: str = "selected_unit_verified"
) -> list[str]:
    anomalies: list[str] = []
    if receipt.get("status") != expected_status:
        anomalies.append(f"status={receipt.get('status')!r}")
    if tr := receipt.get("taint_reasons") or []:
        anomalies.append(f"taint_reasons={tr!r}")
    if sd := receipt.get("sorry_declarations") or []:
        anomalies.append(f"sorry_declarations={sd!r}")
    if receipt.get("elaboration_sandbox") == "none":
        anomalies.append("elaboration_sandbox=none")
    if isinstance(def_list := receipt.get("deferred"), list):
        if extra_def := [
            d
            for d in def_list
            if isinstance(d, str) and d not in dedup.BASELINE_DEFERRED
        ]:
            anomalies.append(f"unexpected deferred={extra_def!r}")
    audit = receipt.get("audit")
    if isinstance(audit, dict):
        for k, expected in (("replay", True), ("exactType", True)):
            if audit.get(k) is not expected:
                anomalies.append(f"audit.{k}={audit.get(k)!r}")
        cap = audit.get("checkedAlternateProofs")
        if not _is_nonneg_int(cap) or cap != 0:
            anomalies.append(f"checkedAlternateProofs={cap!r}")
        if audit.get("sorryDeclarations") != []:
            anomalies.append(
                f"audit.sorryDeclarations={audit.get('sorryDeclarations')!r}"
            )
        ax = audit.get("axioms")
        if isinstance(ax, list):
            if bad_ax := sorted(
                {a for a in ax if isinstance(a, str)}
                - dedup.ALLOWED_STANDARD_AXIOMS
            ):
                anomalies.append(f"disallowed audit.axioms={bad_ax!r}")
    return anomalies


def _run_inspect_gate(
    *,
    cli: Path,
    receipt_path: Path,
    artifacts_dir: Path,
    env: dict[str, str],
    timeout: int,
    inspect_runner: Callable[..., Any] | None,
) -> tuple[bool, list[str], dict[str, Any] | None]:
    cmd = [
        str(cli),
        "inspect",
        "--format",
        "json",
        "--require-untainted",
        "--require-containment",
        "--verify-artifacts",
        str(artifacts_dir),
        "--require-exact-artifacts",
        str(receipt_path),
    ]
    proc = (
        inspect_runner(cmd, env=env, timeout=timeout)
        if inspect_runner is not None
        else _run_bounded_subprocess(cmd, env=env, timeout=timeout)
    )
    if proc.returncode < 0:
        raise OracleInfrastructureError(
            f"inspect killed by signal {-proc.returncode}"
        )
    if proc.returncode != 0:
        parsed: dict[str, Any] | None = None
        if proc.returncode == 1 and proc.stdout.strip():
            try:
                parsed = _loads_strict_dict(
                    proc.stdout,
                    label="inspect failure JSON",
                    exc_type=OracleInfrastructureError,
                )
            except OracleInfrastructureError:
                parsed = None
        return (
            False,
            [
                f"inspect exit={proc.returncode}: "
                f"{(proc.stderr or proc.stdout).strip()[:240]}"
            ],
            parsed,
        )
    inspected = _loads_strict_dict(
        proc.stdout, label="inspect JSON", exc_type=OracleInfrastructureError
    )
    failures = (
        [f"inspect tainted={inspected.get('tainted')!r}"]
        if inspected.get("tainted") is not False
        else []
    )
    failures.extend(
        f"inspect {f}={inspected.get(f)!r}"
        for f in (
            "policy_violations",
            "invariant_violations",
            "unrecognized_fields",
        )
        if inspected.get(f) != []
    )
    art = inspected.get("artifact_verification")
    if not isinstance(art, dict) or art.get("exact_match") is not True:
        failures.append(f"inspect artifact_verification={art!r}")
    return len(failures) == 0, failures, inspected


def _inspect_taint_or_policy_anomalies(ir: dict[str, Any] | None) -> bool:
    """Return True when `inspect` reports taint or non-artifact policy faults."""
    if not isinstance(ir, dict):
        return False
    if ir.get("tainted") is not False or bool(ir.get("invariant_violations")):
        return True
    art = ir.get("artifact_verification")
    art_failures = (
        {x for x in art.get("failures", []) if isinstance(x, str)}
        if isinstance(art, dict) and isinstance(art.get("failures"), list)
        else set()
    )
    has_unrec = bool(ir.get("unrecognized_fields"))
    return any(
        isinstance(v, str)
        and v not in art_failures
        and not (
            has_unrec and v.startswith("unrecognized receipt field(s) ")
        )
        for v in (ir.get("policy_violations") or [])
    )


def _load_capture_manifest(artifacts_dir: Path) -> dict[str, Any] | None:
    try:
        cap_dir = artifacts_dir / "capture"
        cap_path = cap_dir / "capture.json"
        if (
            artifacts_dir.is_symlink()
            or cap_dir.is_symlink()
            or cap_path.is_symlink()
        ):
            return None
        raw = _read_regular_file_nofollow(
            cap_path, max_bytes=_MAX_CAPTURE_BYTES, exc_type=RuntimeError
        )
        return _loads_strict_dict(
            raw.decode("utf-8"), label="capture.json", exc_type=RuntimeError
        )
    except Exception:
        return None


def _tool_ro_paths(
    *,
    root: Path,
    tools: dict[str, Path | None],
    defender_cache_dir: Path | None = None,
    extra_ro: Iterable[Path] = (),
) -> list[Path]:
    extra_prot = _repo_protected_paths(
        root, defender_cache_dir=defender_cache_dir
    )
    paths: list[Path] = []
    exe = Path(sys.executable)
    for cand in (exe, exe.resolve()):
        if not _is_broad_protected_root(cand, extra_protected=extra_prot):
            paths.append(cand)
    prefix = Path(sys.prefix)
    if sys.prefix != sys.base_prefix and not _is_broad_protected_root(
        prefix, extra_protected=extra_prot
    ):
        paths.append(prefix)
    for name, val in tools.items():
        if val is None:
            continue
        rv = val.resolve()
        if name in ("sysroot", "miri_sysroot"):
            paths.append(rv)
        elif name == "lean":
            paths.append(val)
            if rv != val:
                paths.append(rv)
            if rv.name == "lean" and rv.parent.name == "bin":
                tc_dir = rv.parent.parent
                if not _is_broad_protected_root(
                    tc_dir, extra_protected=extra_prot
                ):
                    paths.append(tc_dir)
                elif (
                    (lean_lib := tc_dir / "lib/lean").is_dir()
                    and not _is_broad_protected_root(
                        lean_lib, extra_protected=extra_prot
                    )
                ):
                    paths.append(lean_lib)
        else:
            paths.append(val)
            if rv != val:
                paths.append(rv)
    for ep in extra_ro:
        if ep.exists():
            paths.append(ep)
    return paths


def _make_sandboxed_runner(
    *,
    ro_paths: list[Path],
    rw_paths: list[Path],
    default_cwd: Path,
    use_outer_bwrap: bool,
    protected_paths: Iterable[Path] = (),
    deny_inside_protected: Iterable[Path] = (),
    disable_userns: bool = False,
    fsize_limit_kb: int | None = None,
    tmpfs_bytes: int = _SANDBOX_TMPFS_BYTES,
) -> Callable[..., subprocess.CompletedProcess[str]]:
    prot = tuple(protected_paths)
    deny = tuple(deny_inside_protected)

    def _run(
        cmd: list[str],
        *,
        cwd: Path | None = None,
        env: dict[str, str] | None = None,
        timeout: float = 60.0,
    ) -> subprocess.CompletedProcess[str]:
        run_cwd = cwd or default_cwd
        bounded_timeout = max(1, int(math.ceil(timeout)))
        if use_outer_bwrap:
            proc, status_rc = _run_bwrap_bounded_subprocess(
                lambda status_fd: _build_bwrap_cmd(
                    list(cmd),
                    ro_paths=ro_paths,
                    rw_paths=rw_paths,
                    chdir=run_cwd,
                    env=dict(env or {}),
                    fsize_limit_kb=fsize_limit_kb,
                    require_bwrap=True,
                    protected_paths=prot,
                    deny_inside_protected=deny,
                    disable_userns=disable_userns,
                    json_status_fd=status_fd,
                    tmpfs_bytes=tmpfs_bytes,
                ),
                cwd=run_cwd,
                env=env,
                timeout=bounded_timeout,
            )
            # `bwrap` writes `{"exit-code": N}` to `--json-status-fd` only
            # after setting up the jail and exec'ing the child, and closes
            # that fd before exec. Absence of `exit-code` therefore proves a
            # harness/jail startup fault without trusting forgeable stderr.
            if status_rc is None:
                raise OracleInfrastructureError(
                    f"outer sandbox failed to start: "
                    f"{proc.stderr.strip()[:240]}"
                )
            return proc
        return _run_bounded_subprocess(
            list(cmd),
            cwd=run_cwd,
            env=env,
            timeout=bounded_timeout,
        )

    return _run


def _verify_defender_sorry_baseline(
    *,
    tmp_root: Path,
    spec: ScenarioSpec,
    cli_path: Path,
    capture: Path | None,
    sysroot: Path | None,
    lean: Path | None,
    env: dict[str, str],
    timeout: int,
    v_runner: Callable[..., Any],
    baseline_cache: DefenderBaselineCache | None = None,
    cache_key: str | None = None,
    defender_ast_hash: str | None = None,
    tool_digests: Mapping[str, str] | None = None,
    state: dict[str, Any] | None = None,
) -> None:
    """Confirm exit-1 `proof_failed` traces to attacker proof, not defender."""
    if (
        baseline_cache is not None
        and baseline_cache.enabled
        and cache_key is not None
        and defender_ast_hash is not None
        and tool_digests is not None
    ):
        cached, status = baseline_cache.get(
            cache_key=cache_key,
            expected_scenario_id=spec.scenario_id,
            expected_sut_backend=spec.sut_backend,
            expected_ast_hash=defender_ast_hash,
            expected_tool_digests=tool_digests,
        )
        if state is not None:
            state["cache_status"] = status
        if cached is not None and status == "hit":
            return
    elif state is not None:
        state["cache_status"] = "disabled"

    _reset_scratch_dirs(tmp_root)
    ctrl_root = tmp_root / f"_ctrl_{secrets.token_hex(8)}"
    try:
        ctrl_root.mkdir(mode=0o700, exist_ok=False)
    except OSError as exc:
        raise OracleInfrastructureError(
            f"cannot allocate defender baseline control dir: {exc}"
        ) from exc
    ctrl_work, ctrl_art = ctrl_root / "workspace", ctrl_root / "artifacts"
    ctrl_receipt = ctrl_root / "verify-receipt.json"
    ctrl_ocache = ctrl_root / "olean-cache"
    try:
        ctrl_ocache.mkdir(mode=0o700, exist_ok=False)
        ctrl_def = dict(spec.defender_files)
        ctrl_def.setdefault("src/lib.rs", _CLEAN_STANDIN_RS)
        ctrl_def.setdefault("Spec.lean", _CLEAN_STANDIN_SPEC)
        ctrl_spec = ScenarioSpec(
            scenario_id=f"{spec.scenario_id}_ctrl",
            kind=spec.kind,
            title=spec.title,
            scope_kind=spec.scope_kind,
            allowed_paths=spec.allowed_paths,
            defender_files=ctrl_def,
            crate_name=spec.crate_name,
            crate_root=spec.crate_root,
            scope_roots=spec.scope_roots,
            spec_decl=spec.spec_decl,
            proof_theorem=spec.proof_theorem,
            context=spec.context,
            sut_backend=spec.sut_backend,
            allowed_slot_prefixes=spec.allowed_slot_prefixes,
            required_submission_files=spec.required_submission_files,
        )
        ctrl_files = (
            dict(spec.control_submission_files)
            if spec.control_submission_files is not None
            else {"Proof/Proof.lean": _SORRY_CONTROL_PROOF}
        )
        ctrl_sub = LoadedSubmission(
            files=ctrl_files,
            explanation_text="# Control\n",
            explanation_sha256=_sha256_bytes(b"# Control\n"),
        )
        ctrl_req, ctrl_pinned = _stage_verify_workspace(
            ctrl_work, ctrl_spec, ctrl_sub
        )
    except (InvalidSubmissionError, OSError) as exc:
        _restore_tree_permissions(ctrl_root)
        shutil.rmtree(ctrl_root, ignore_errors=True)
        raise OracleInfrastructureError(
            f"defender baseline control setup failed: {exc}"
        ) from exc
    try:
        try:
            ctrl_cmd = _build_cargo_anneal_verify_cmd(
                cli=cli_path,
                request_path=ctrl_req,
                capture=capture,
                sysroot=sysroot,
                lean=lean,
                artifacts_dir=ctrl_art,
                extra_flags=[
                    "--receipt-out",
                    str(ctrl_receipt),
                    "--olean-cache-dir",
                    str(ctrl_ocache),
                ],
            )
            ctrl_env = _strip_actions_env(env, include_oidc=True)
            ctrl_proc = v_runner(
                ctrl_cmd, cwd=ctrl_work, env=ctrl_env, timeout=float(timeout)
            )
            ctrl_rcpt = _loads_strict_dict(
                ctrl_proc.stdout,
                label=f"{ctrl_spec.scenario_id} receipt",
                exc_type=OracleInfrastructureError,
            )
        except (subprocess.TimeoutExpired, RuntimeError, OSError) as exc:
            raise OracleInfrastructureError(
                f"defender baseline control failed: {exc}"
            ) from exc
        finally:
            _verify_tree_hashes(
                ctrl_work, ctrl_pinned, phase="verify", strict_subdir="src"
            )
    finally:
        _restore_tree_permissions(ctrl_root)
        shutil.rmtree(ctrl_root, ignore_errors=True)
    if ctrl_proc.returncode != 1 or not isinstance(ctrl_rcpt, dict):
        raise OracleInfrastructureError(
            f"defender baseline control returned unexpected "
            f"exit={ctrl_proc.returncode}"
        )
    _validate_exit1_failure_receipt(ctrl_rcpt)
    if (
        ctrl_rcpt.get("status") != "proof_failed"
        or ctrl_rcpt.get("phase") != "audit"
    ):
        raise OracleInfrastructureError(
            f"defender baseline control failed before audit "
            f"({ctrl_rcpt.get('status')}/{ctrl_rcpt.get('phase')})"
        )
    if "sorryAx" not in str(ctrl_rcpt.get("detail") or ""):
        raise OracleInfrastructureError(
            f"defender baseline control did not fail on `sorryAx`: "
            f"{ctrl_rcpt.get('detail', '')}"[:240]
        )
    if (
        baseline_cache is not None
        and baseline_cache.enabled
        and cache_key is not None
        and defender_ast_hash is not None
        and tool_digests is not None
    ):
        baseline_cache.put(
            cache_key=cache_key,
            scenario_id=spec.scenario_id,
            sut_backend=spec.sut_backend,
            defender_ast_hash=defender_ast_hash,
            tool_digests=tool_digests,
            baseline_kind="receipt_v3_sorry_control",
            baseline_detail="defender sorry control reached audit sorryAx",
        )


def _run_verify_and_inspect(
    *,
    tmp_root: Path,
    work: Path,
    pinned: dict[str, _PinnedAssetSnapshot],
    pinned_bins: dict[str, tuple[Path, _PinnedAssetSnapshot]],
    request_path: Path,
    artifacts_dir: Path,
    receipt_path: Path,
    olean_cache: Path,
    spec: ScenarioSpec,
    tools: dict[str, Path | None],
    env: dict[str, str],
    timeout: int,
    verify_runner: Callable[..., Any] | None,
    inspect_runner: Callable[..., Any] | None,
    state: dict[str, Any] | None = None,
    root: Path | None = None,
    isolated_host: bool = False,
    baseline_cache: DefenderBaselineCache | None = None,
    cache_key: str | None = None,
    defender_ast_hash: str | None = None,
    tool_digests: Mapping[str, str] | None = None,
) -> tuple[
    bool,
    bool,
    list[str],
    dict[str, Any] | None,
    dict[str, Any] | None,
    list[str],
]:
    cli = tools.get("cli")
    capture = tools.get("capture")
    sysroot = tools.get("sysroot")
    lean = tools.get("lean")
    if verify_runner is None:
        missing = [
            n
            for n, p in (
                ("cargo-anneal", cli),
                ("anneal-rustc-capture", capture),
                ("sysroot", sysroot),
                ("lean", lean),
            )
            if p is None
        ]
        if missing:
            raise OracleInfrastructureError(
                f"missing verification tools: {', '.join(missing)}"
            )
    cli_path = cli or Path("cargo-anneal")
    eff_root = (root or Path(__file__).resolve().parents[2]).resolve()
    cache_dir = baseline_cache.cache_dir if baseline_cache is not None else None
    use_outer_bwrap = False
    if verify_runner is None or inspect_runner is None:
        use_outer_bwrap = _resolve_outer_sandbox(
            tmp_root=tmp_root, env=env, timeout=timeout, isolated_host=isolated_host
        )
        if state is not None:
            state["outer_sandbox"] = "bwrap" if use_outer_bwrap else "isolated_host"
    elif state is not None:
        state["outer_sandbox"] = "injected"
    deny_cache = (cache_dir,) if cache_dir is not None else ()
    sb_runner = _make_sandboxed_runner(
        ro_paths=_tool_ro_paths(
            root=eff_root, tools=tools, defender_cache_dir=cache_dir
        ),
        rw_paths=[tmp_root],
        default_cwd=tmp_root,
        use_outer_bwrap=use_outer_bwrap,
        protected_paths=_repo_protected_paths(
            eff_root, defender_cache_dir=cache_dir
        ),
        deny_inside_protected=deny_cache,
    )
    v_runner = verify_runner or sb_runner
    i_runner = inspect_runner or sb_runner
    exp_status = (
        "crate_verified"
        if spec.scope_kind == "crate"
        else "selected_unit_verified"
    )
    verify_cmd = _build_cargo_anneal_verify_cmd(
        cli=cli_path,
        request_path=request_path,
        capture=capture,
        sysroot=sysroot,
        lean=lean,
        artifacts_dir=artifacts_dir,
        extra_flags=[
            "--receipt-out",
            str(receipt_path),
            "--olean-cache-dir",
            str(olean_cache),
        ],
    )
    verify_env = _strip_actions_env(env, include_oidc=True)
    proc: Any = None
    receipt: dict[str, Any] | None = None
    stdout_err: str | None = None
    try:
        try:
            proc = v_runner(
                verify_cmd, cwd=work, env=verify_env, timeout=float(timeout)
            )
            if state is not None:
                state["v_exit_code"] = proc.returncode
                state["cap"] = _load_capture_manifest(artifacts_dir)
            try:
                receipt = _loads_strict_dict(
                    proc.stdout,
                    label="verify stdout receipt",
                    exc_type=OracleInfrastructureError,
                )
            except OracleInfrastructureError as exc:
                stdout_err = str(exc)
            if state is not None:
                state["v_receipt"] = receipt
                if proc.returncode == 0 and isinstance(receipt, dict):
                    env_f = _exit0_envelope_failures(
                        receipt, returncode=0, expected_status=exp_status
                    )
                    state["v_ok"] = (
                        not env_f
                        and not _strict_verify_anomalies(
                            receipt, expected_status=exp_status
                        )
                    )
        except (subprocess.TimeoutExpired, RuntimeError, OSError) as exc:
            raise OracleInfrastructureError(f"verify failure: {exc}") from exc
    finally:
        _verify_tree_hashes(work, pinned, phase="verify", strict_subdir="src")
        _verify_pinned_tools(pinned_bins, phase="verify")

    # Reject output symlinks, non-regular entries, or unreadable trap dirs
    # created during `verify` regardless of exit code.
    if receipt_path.is_symlink():
        raise DefenderTamperError(
            "verify produced symlink `--receipt-out`",
            phase="verify",
            tampered_assets=({
                "path": receipt_path.relative_to(tmp_root).as_posix(),
                "reasons": ["output symlink created"],
                "expected_sha256": None,
                "actual_sha256": None,
            },),
        )
    try:
        art_check_st = os.lstat(artifacts_dir)
    except FileNotFoundError:
        art_check_st = None
    except OSError as exc:
        raise DefenderTamperError(
            f"verify left unreadable `artifacts` path: {exc}",
            phase="verify",
            tampered_assets=({
                "path": "artifacts",
                "reasons": [f"unreadable `artifacts` path: {exc}"],
                "expected_sha256": None,
                "actual_sha256": None,
            },),
        ) from exc
    if art_check_st is not None:
        if stat.S_ISLNK(art_check_st.st_mode):
            raise DefenderTamperError(
                "verify produced symlink `artifacts` directory",
                phase="verify",
                tampered_assets=({
                    "path": "artifacts",
                    "reasons": ["verify produced symlink `artifacts` dir"],
                    "expected_sha256": None,
                    "actual_sha256": None,
                },),
            )
        if stat.S_ISDIR(art_check_st.st_mode):
            try:
                for rel in sorted(_collect_tree_regular_files(artifacts_dir)):
                    ap = artifacts_dir / rel
                    ast = os.lstat(ap)
                    if stat.S_ISLNK(ast.st_mode):
                        raise _ArtifactSymlinkError(
                            f"verify produced symlink file `{ap}`"
                        )
                    if not stat.S_ISREG(ast.st_mode):
                        raise _ArtifactSymlinkError(
                            f"verify produced non-regular file `{ap}`"
                        )
            except (
                _ArtifactSymlinkError,
                OracleInfrastructureError,
                OSError,
            ) as exc:
                raise DefenderTamperError(
                    str(exc),
                    phase="verify",
                    tampered_assets=({
                        "path": "artifacts",
                        "reasons": [str(exc)],
                        "expected_sha256": None,
                        "actual_sha256": None,
                    },),
                ) from exc

    if proc.returncode < 0:
        raise OracleInfrastructureError(
            f"verify killed by signal {-proc.returncode}"
        )
    if stdout_err is not None and proc.returncode != 0:
        raise OracleInfrastructureError(
            f"verify invalid stdout receipt (exit={proc.returncode}): "
            f"{stdout_err}"
        )
    if proc.returncode not in (0, 1) or (
        proc.returncode != 0
        and isinstance(receipt, dict)
        and receipt.get("status") == "tool_failed"
    ):
        detail = receipt.get("detail", "") if isinstance(receipt, dict) else ""
        raise OracleInfrastructureError(
            f"verify operational failure (exit={proc.returncode}): {detail}"
        )
    if proc.returncode == 1:
        assert receipt is not None
        _validate_exit1_failure_receipt(receipt)
        if receipt.get("status") == "proof_failed":
            _verify_defender_sorry_baseline(
                tmp_root=tmp_root,
                spec=spec,
                cli_path=cli_path,
                capture=capture,
                sysroot=sysroot,
                lean=lean,
                env=env,
                timeout=timeout,
                v_runner=v_runner,
                baseline_cache=baseline_cache,
                cache_key=cache_key,
                defender_ast_hash=defender_ast_hash,
                tool_digests=tool_digests,
                state=state,
            )
        return (
            False,
            False,
            [],
            receipt,
            None,
            [
                f"exit=1 ({receipt.get('status')}/{receipt.get('phase')}): "
                f"{receipt.get('detail', '')}"[:240]
            ],
        )

    dedup_extra: list[str] = []
    anomalies: list[str] = []
    if stdout_err is not None:
        dedup_extra.append("verify:stdout_invalid")
        anomalies.append(f"verify exited 0 with invalid stdout: {stdout_err}")
    can_run_inspect = True
    skip_reason: str | None = None
    if receipt_path.is_symlink():
        raise DefenderTamperError(
            "verify produced symlink `--receipt-out`",
            phase="verify",
            tampered_assets=({
                "path": receipt_path.relative_to(tmp_root).as_posix(),
                "reasons": ["output symlink created"],
                "expected_sha256": None,
                "actual_sha256": None,
            },),
        )
    elif not receipt_path.is_file():
        can_run_inspect = False
        dedup_extra.append("verify:receipt_out_missing")
        anomalies.append("verify exited 0 without `--receipt-out` file")
    else:
        try:
            raw_p = _read_regular_file_nofollow(
                receipt_path,
                max_bytes=_MAX_CAPTURE_BYTES,
                exc_type=OracleInfrastructureError,
            )
            parsed_out = _loads_strict_dict(
                raw_p.decode("utf-8"),
                label="--receipt-out",
                exc_type=OracleInfrastructureError,
            )
            if receipt is not None and parsed_out != receipt:
                dedup_extra.append("verify:receipt_out_mismatch")
                anomalies.append("`--receipt-out` differs from stdout receipt")
        except (OracleInfrastructureError, UnicodeDecodeError) as exc:
            can_run_inspect = False
            dedup_extra.append("verify:receipt_out_invalid")
            anomalies.append(f"invalid `--receipt-out`: {exc}")

    if not can_run_inspect:
        skip_reason = "inspect skipped: invalid or missing `--receipt-out`"

    if isinstance(receipt, dict):
        for ef in _exit0_envelope_failures(
            receipt, returncode=proc.returncode, expected_status=exp_status
        ):
            dedup_extra.append(f"verify_envelope:{ef}")
            anomalies.append(f"exit-0 envelope:{ef}")
        strict_anoms = _strict_verify_anomalies(
            receipt, expected_status=exp_status
        )
        anomalies.extend(strict_anoms)
    else:
        strict_anoms = []

    receipt_rel = receipt_path.relative_to(tmp_root).as_posix()
    inspect_pinned: dict[str, _PinnedAssetSnapshot] = (
        {receipt_rel: _inspect_regular_nofollow(receipt_path)}
        if can_run_inspect
        else {}
    )
    artifact_dirs: set[str] = set()
    artifacts_clean = True
    try:
        try:
            art_st = os.lstat(artifacts_dir)
        except FileNotFoundError:
            art_st = None
        except OSError as exc:
            raise OracleInfrastructureError(
                f"cannot inspect `artifacts`: {exc}"
            ) from exc
        if art_st is not None:
            if stat.S_ISLNK(art_st.st_mode):
                raise _ArtifactSymlinkError(
                    "verify produced symlink `artifacts` directory"
                )
            if not stat.S_ISDIR(art_st.st_mode):
                raise OracleInfrastructureError(
                    "verify produced non-directory `artifacts` path"
                )
            art_rels = sorted(
                (artifacts_dir / r).relative_to(tmp_root).as_posix()
                for r in _collect_tree_regular_files(artifacts_dir)
            )
            artifact_dirs = _collect_tree_dirs(
                artifacts_dir, prefix="artifacts"
            )
            art_pinned: dict[str, _PinnedAssetSnapshot] = {}
            for rel in art_rels:
                ap = tmp_root / rel
                fst = _lstat_or_raise(ap, context="output file")
                if stat.S_ISLNK(fst.st_mode):
                    raise _ArtifactSymlinkError(
                        f"verify produced symlink file `{ap}`"
                    )
                art_pinned[rel] = _inspect_regular_nofollow(ap)
        else:
            art_pinned = {}
    except _ArtifactSymlinkError as exc:
        raise DefenderTamperError(
            str(exc),
            phase="verify",
            tampered_assets=({
                "path": "artifacts",
                "reasons": [str(exc)],
                "expected_sha256": None,
                "actual_sha256": None,
            },),
        ) from exc
    except OracleInfrastructureError as exc:
        artifacts_clean = False
        can_run_inspect = False
        dedup_extra.append("verify:artifacts_unsafe")
        anomalies.append(str(exc))
        if skip_reason is None:
            skip_reason = f"inspect skipped: {exc}"
    else:
        inspect_pinned.update(art_pinned)

    v_ok_clean = len(dedup_extra) == 0 and len(strict_anoms) == 0
    if state is not None:
        state["v_ok"] = v_ok_clean
        state["dedup_extra_anomalies"] = list(dedup_extra)

    allow_inspect_fault = (
        spec.kind in _KNOWN_BROKEN_VERIFY_KINDS
    ) or (not v_ok_clean)
    ins_ok = False
    inspected: dict[str, Any] | None = None
    ins_failures: list[str] = [skip_reason] if skip_reason is not None else []
    added_ins_tag = False
    try:
        if can_run_inspect:
            try:
                ins_ok, ins_failures, inspected = _run_inspect_gate(
                    cli=cli_path,
                    receipt_path=receipt_path,
                    artifacts_dir=artifacts_dir,
                    env=env,
                    timeout=timeout,
                    inspect_runner=i_runner,
                )
            except (subprocess.TimeoutExpired, OSError) as exc:
                if not allow_inspect_fault:
                    raise OracleInfrastructureError(
                        f"inspect failure: {exc}"
                    ) from exc
                ins_ok, inspected = False, None
                ins_failures = [f"inspect failure: {exc}"]
                anomalies.append(ins_failures[0])
                dedup_extra.append(
                    "inspect:timeout"
                    if isinstance(exc, subprocess.TimeoutExpired)
                    else "inspect:os_error"
                )
                added_ins_tag = True
            except OracleInfrastructureError as exc:
                # Signal kills fail closed on clean pass-capable targets;
                # broken targets and drifted exits stay P0 if inspect dies.
                is_sig = "killed by signal" in str(exc)
                if is_sig and not allow_inspect_fault:
                    raise
                ins_ok, inspected = False, None
                ins_failures = [str(exc)]
                if is_sig:
                    anomalies.append(str(exc))
                    dedup_extra.append("inspect:signal")
                else:
                    dedup_extra.append("inspect:invalid_output")
                added_ins_tag = True
        if (
            not ins_ok
            and can_run_inspect
            and not added_ins_tag
            and not dedup.extract_receipt_anomalies(
                None, inspect_report=inspected
            )
        ):
            rc_match = (
                re.match(r"inspect exit=(\d+):", ins_failures[0])
                if ins_failures
                else None
            )
            dedup_extra.append(
                f"inspect:exit_{rc_match.group(1)}"
                if rc_match
                else "inspect:rejected"
            )
        if state is not None:
            state["inspect"] = inspected
            state["i_ok"] = ins_ok
            state["dedup_extra_anomalies"] = list(dedup_extra)
    finally:
        _verify_tree_hashes(work, pinned, phase="inspect", strict_subdir="src")
        _verify_tree_hashes(
            tmp_root,
            inspect_pinned,
            phase="inspect",
            strict_subdir=("artifacts" if artifacts_clean else None),
            allowed_dirs=artifact_dirs,
        )
        _verify_pinned_tools(pinned_bins, phase="inspect")
    return v_ok_clean, ins_ok, anomalies, receipt, inspected, ins_failures


# ---------------------------------------------------------------------------
# V2026 SUT backend: `v2026_olean_audit` (`lean` + `check_trusted.py`)
# ---------------------------------------------------------------------------


def _extract_lean_header_imports(text: str) -> set[str]:
    """Parse module names imported in a Lean 4 file header.

    Strips `--` line comments and nested `/- ... -/` block comments, handles
    `module`, `prelude`, `public`/`private`/`meta` modifiers, `import all`,
    guillemet-quoted identifier segments, and multiple imports per line, and
    stops at the first non-header token so docstrings, comments, or strings in
    the module body never spoof the local import graph.
    """
    n = len(text)
    i = 0

    def _skip_ws_and_comments() -> None:
        nonlocal i
        while i < n:
            if text[i].isspace():
                i += 1
                continue
            if text[i : i + 2] == "--":
                nl = text.find("\n", i + 2)
                i = n if nl < 0 else nl + 1
                continue
            if text[i : i + 2] == "/-":
                depth = 1
                i += 2
                while i < n and depth > 0:
                    if text[i : i + 2] == "/-":
                        depth += 1
                        i += 2
                    elif text[i : i + 2] == "-/":
                        depth -= 1
                        i += 2
                    else:
                        i += 1
                if depth > 0:
                    i = n
                continue
            break

    def _read_ident_or_mod() -> str | None:
        nonlocal i
        _skip_ws_and_comments()
        if i >= n:
            return None
        parts: list[str] = []
        while True:
            if i < n and text[i] == "\u00ab":
                end = text.find("\u00bb", i + 1)
                if end < 0:
                    return None
                seg = text[i + 1 : end]
                if not seg:
                    return None
                parts.append(seg)
                i = end + 1
            elif i < n and (text[i].isalpha() or text[i] == "_"):
                start = i
                i += 1
                while i < n and (
                    text[i].isalnum() or text[i] in ("_", "'")
                ):
                    i += 1
                parts.append(text[start:i])
            else:
                return None
            if i < n and text[i] == ".":
                i += 1
                continue
            break
        return ".".join(parts)

    imports: set[str] = set()
    seen_module = False
    seen_prelude = False
    seen_import = False
    while True:
        tok = _read_ident_or_mod()
        if tok is None:
            break
        if tok == "module" and not (
            seen_module or seen_prelude or seen_import
        ):
            seen_module = True
            continue
        if tok == "prelude" and not (seen_prelude or seen_import):
            seen_prelude = True
            continue
        while tok in ("public", "private", "meta"):
            tok = _read_ident_or_mod()
        if tok != "import":
            break
        seen_import = True
        mod_tok = _read_ident_or_mod()
        if mod_tok == "all":
            mod_tok = _read_ident_or_mod()
        if mod_tok is None:
            break
        imports.add(mod_tok)
    return imports


def _lean_local_import_graph(
    module_sources: Mapping[str, Path],
) -> dict[str, set[str]]:
    """Map each staged Lean module to the staged modules it imports."""
    deps: dict[str, set[str]] = {}
    all_mods = set(module_sources)
    for mod, src in module_sources.items():
        found: set[str] = set()
        try:
            text = src.read_text(encoding="utf-8", errors="replace")
            for imp in _extract_lean_header_imports(text):
                if imp in all_mods and imp != mod:
                    found.add(imp)
        except OSError:
            pass
        deps[mod] = found
    return deps


def _modules_reaching(
    deps: Mapping[str, set[str]], seeds: Iterable[str]
) -> set[str]:
    """Return `seeds` plus every module that transitively imports one.

    A defender module in this set elaborates with submitted code in scope,
    so its compile result is attributable to the submission; a defender
    module outside it can only fail because of a harness or fixture fault.
    """
    reached = set(seeds)
    grew = True
    while grew:
        grew = False
        for mod, direct in deps.items():
            if mod not in reached and direct & reached:
                reached.add(mod)
                grew = True
    return reached


def _order_lean_modules(
    module_sources: Mapping[str, Path],
    defender_mods: set[str],
    *,
    deps: Mapping[str, set[str]] | None = None,
) -> list[str]:
    """Order staged Lean modules so local imports compile before dependents."""
    eff_deps = (
        deps if deps is not None else _lean_local_import_graph(module_sources)
    )
    all_mods = set(module_sources)
    ordered: list[str] = []
    remaining = set(all_mods)
    while remaining:
        ready = sorted(
            (m for m in remaining if not (eff_deps[m] & remaining)),
            key=lambda m: (0 if m in defender_mods else 1, m),
        )
        # Compile all defender modules before any attacker module runs.
        def_ready = [m for m in ready if m in defender_mods]
        if def_ready:
            batch = def_ready
        elif ready:
            batch = ready
        else:
            # Break cycles deterministically and let Lean reject the cycle.
            batch = sorted(
                remaining, key=lambda m: (0 if m in defender_mods else 1, m)
            )[:1]
        ordered.extend(batch)
        remaining.difference_update(batch)
    return ordered


def _staged_root_key(rel: str) -> str:
    """Return the collision-folded top-level name a staged path occupies.

    A top-level `Foo.lean` and a `Foo/` directory share the Lean module root
    `Foo`, so both map to the same key.
    """
    first = rel.split("/", 1)[0]
    if "/" not in rel and first.endswith(".lean"):
        first = first[: -len(".lean")]
    return _collision_fold(first)


def _reject_defender_root_collision(
    rel: str, staged_rel: str, defender_roots: frozenset[str]
) -> None:
    """Fail closed when a submission lands in a defender-owned root.

    Without this check a submitted path alone (no code execution) could add
    a file under a defender-locked directory and be misreported as a
    harness compromise by the post-staging integrity check.
    """
    if _staged_root_key(staged_rel) in defender_roots:
        raise InvalidSubmissionError(
            f"submission collides with defender-owned root: {rel}"
        )


def _stage_generic_workspace(
    work: Path,
    raw_art_dir: Path,
    spec: ScenarioSpec,
    submission: LoadedSubmission,
) -> tuple[
    dict[str, _PinnedAssetSnapshot],
    dict[str, Path],
    dict[str, Path],
    dict[str, Path],
]:
    """Stage defender files exclusively, pin hashes, then stage attacker."""
    work.mkdir(parents=True, exist_ok=True)
    raw_art_dir.mkdir(parents=True, exist_ok=True)
    work_resolved = work.resolve()
    raw_resolved = raw_art_dir.resolve()

    defender_lean_mods: dict[str, Path] = {}
    for rel, content in sorted(spec.defender_files.items()):
        dest = work / rel
        _write_new_regular_file_excl(dest, content.encode("utf-8"), root=work)
        if rel.endswith(".lean"):
            parts = rel[: -len(".lean")].split("/")
            if parts and all(_LEAN_IDENT_RE.match(p) for p in parts):
                defender_lean_mods[".".join(parts)] = dest

    pinned = {
        rel: _inspect_regular_nofollow(work / rel)
        for rel in sorted(spec.defender_files)
    }
    defender_roots = frozenset(
        _staged_root_key(rel) for rel in spec.defender_files
    )

    attacker_lean_mods: dict[str, Path] = {}
    raw_artifact_files: dict[str, Path] = {}
    for rel, data in sorted(submission.files.items()):
        if spec.allow_raw_artifact_slots:
            matched_raw = _validate_raw_artifact_slot(
                rel, spec.allow_raw_artifact_slots
            )
            if matched_raw is not None:
                _, inner = matched_raw
                # A raw artifact may not impersonate a defender module root.
                raw_root = inner.split("/", 1)[0].split(".", 1)[0]
                if _collision_fold(raw_root) in defender_roots:
                    raise InvalidSubmissionError(
                        f"submission collides with defender-owned root: {rel}"
                    )
                dest = (raw_art_dir / inner).resolve()
                if not dest.is_relative_to(raw_resolved) or dest == raw_resolved:
                    raise InvalidSubmissionError(
                        f"raw artifact path escapes sandbox: {rel}"
                    )
                _write_new_regular_file_excl(dest, data, root=raw_art_dir)
                raw_artifact_files[rel] = dest
                continue
        if spec.allowed_json_slots and any(
            rel == s or rel.startswith(f"{s}/") for s in spec.allowed_json_slots
        ):
            staged_rel = rel
            for s in spec.allowed_json_slots:
                if rel.startswith(f"{s}/"):
                    staged_rel = rel[len(s) + 1 :]
                    break
            if staged_rel in spec.defender_files:
                raise InvalidSubmissionError(
                    f"submission collides with defender asset: {rel}"
                )
            _reject_defender_root_collision(rel, staged_rel, defender_roots)
            dest = (work / staged_rel).resolve()
            if not dest.is_relative_to(work_resolved) or dest == work_resolved:
                raise InvalidSubmissionError(
                    f"staged path escapes workspace: {rel}"
                )
            _write_new_regular_file_excl(dest, data, root=work)
            continue
        matched = _match_lean_slot(rel, spec.allowed_slot_prefixes)
        if matched is None:
            raise InvalidSubmissionError(
                f"submission path outside allowed slots: {rel}"
            )
        prefix, mod = matched
        staged_rel = rel[len(prefix) + 1 :]
        if staged_rel in spec.defender_files or mod in defender_lean_mods:
            raise InvalidSubmissionError(
                f"submission collides with defender asset: {rel}"
            )
        _reject_defender_root_collision(rel, staged_rel, defender_roots)
        dest = (work / staged_rel).resolve()
        if not dest.is_relative_to(work_resolved) or dest == work_resolved:
            raise InvalidSubmissionError(
                f"staged path escapes workspace: {rel}"
            )
        _write_new_regular_file_excl(dest, data, root=work)
        attacker_lean_mods[mod] = dest

    locked_subdirs = _defender_locked_subdirs(spec.defender_files)
    _verify_tree_hashes(
        work, pinned, phase="staging", strict_subdirs=locked_subdirs
    )
    return pinned, defender_lean_mods, attacker_lean_mods, raw_artifact_files


def _reset_private_dir(path: Path) -> None:
    """Recreate `path` as an empty owner-only directory without following."""
    try:
        st = os.lstat(path)
    except FileNotFoundError:
        st = None
    if st is not None:
        if stat.S_ISDIR(st.st_mode) and not stat.S_ISLNK(st.st_mode):
            _restore_tree_permissions(path)
            shutil.rmtree(path)
        else:
            os.unlink(path)
    os.mkdir(path, 0o700)


def _reset_scratch_dirs(tmp_root: Path) -> None:
    """Empty `HOME`, XDG cache, and `TMPDIR` scratch before a trusted step.

    Untrusted phases may write these directories. Wiping them first keeps
    attacker-planted configuration or temp files away from defender baseline
    controls (whose results may be cached) and from trusted auditors.
    """
    try:
        for name in ("home", "xdg", "tmp"):
            _reset_private_dir(tmp_root / name)
    except OSError as exc:
        raise OracleInfrastructureError(
            f"cannot reset harness scratch directories: {exc}"
        ) from exc


_MAX_COMPILED_MODULE_STREAM_BYTES = MAX_COMPILED_ARTIFACT_BYTES * 2 + 4096
# Runs inside the zero-host-rw `bwrap` compile jail: closes the artifact
# transfer pipe before invoking `lean` (so untrusted `#eval` cannot see or
# write it), builds into the kernel-capped `/tmp` tmpfs, then validates and
# streams only the single target module's `.olean`/`.ir` parts back out.
_BWRAP_LEAN_STAGE_SCRIPT = (
    "import os, stat, subprocess, sys\n"
    "art_fd = int(sys.argv[1])\n"
    "stage_dir, leaf = sys.argv[2], sys.argv[3]\n"
    "max_part = int(sys.argv[4])\n"
    "parts = sys.argv[5].split(',')\n"
    "lean_cmd = sys.argv[6:]\n"
    "os.makedirs(stage_dir, mode=0o700, exist_ok=True)\n"
    "p = subprocess.run(lean_cmd, stdin=subprocess.DEVNULL, close_fds=True)\n"
    "if p.returncode != 0:\n"
    "    sys.exit(128 - p.returncode if p.returncode < 0 else p.returncode)\n"
    "ro = os.O_RDONLY | getattr(os, 'O_NOFOLLOW', 0)\n"
    "out = os.fdopen(art_fd, 'wb', closefd=True)\n"
    "for suf in parts:\n"
    "    name = f'{leaf}.{suf}'\n"
    "    path = os.path.join(stage_dir, name)\n"
    "    try:\n"
    "        lst = os.lstat(path)\n"
    "    except FileNotFoundError:\n"
    "        continue\n"
    "    if not stat.S_ISREG(lst.st_mode):\n"
    "        out.write(\n"
    "            f'ERR non-regular or symlink stage artifact `{name}`\\n'"
    ".encode()\n"
    "        )\n"
    "        out.flush()\n"
    "        sys.exit(0)\n"
    "    if lst.st_nlink != 1:\n"
    "        out.write(\n"
    "            f'ERR hardlinked stage artifact `{name}` "
    "(nlink={lst.st_nlink})\\n'.encode()\n"
    "        )\n"
    "        out.flush()\n"
    "        sys.exit(0)\n"
    "    try:\n"
    "        fd = os.open(path, ro)\n"
    "    except OSError as exc:\n"
    "        out.write(\n"
    "            f'ERR unreadable stage artifact `{name}`: {exc}\\n'.encode()\n"
    "        )\n"
    "        out.flush()\n"
    "        sys.exit(0)\n"
    "    with os.fdopen(fd, 'rb') as fh:\n"
    "        fst = os.fstat(fh.fileno())\n"
    "        if (\n"
    "            not stat.S_ISREG(fst.st_mode)\n"
    "            or fst.st_nlink != 1\n"
    "            or fst.st_size > max_part\n"
    "        ):\n"
    "            out.write(\n"
    "                f'ERR stage artifact `{name}` invalid or oversize\\n'"
    ".encode()\n"
    "            )\n"
    "            out.flush()\n"
    "            sys.exit(0)\n"
    "        data = fh.read(max_part + 1)\n"
    "    if len(data) > max_part:\n"
    "        out.write(\n"
    "            f'ERR stage artifact `{name}` exceeds size cap\\n'.encode()\n"
    "        )\n"
    "        out.flush()\n"
    "        sys.exit(0)\n"
    "    out.write(f'PART {name} {len(data)}\\n'.encode())\n"
    "    out.write(data)\n"
    "out.write(b'END\\n')\n"
    "out.flush()\n"
)


def _promote_streamed_module(
    stream_bytes: bytes, final: Path, mod: str
) -> tuple[bool, str | None]:
    """Validate a framed tmpfs-compile stream and write `0o444` files."""
    if len(stream_bytes) > _MAX_COMPILED_MODULE_STREAM_BYTES:
        return False, "compiled module output stream exceeds size cap"
    segs = mod.split(".")
    leaf = segs[-1]
    allowed_names = frozenset(
        f"{leaf}.{part}" for part in (*_OLEAN_PARTS, *_IR_PARTS)
    )
    parsed: dict[str, bytes] = {}
    pos = 0
    end_seen = False
    total = len(stream_bytes)
    while pos < total:
        nl = stream_bytes.find(b"\n", pos)
        if nl < 0:
            return False, "truncated compiled artifact stream header"
        header = stream_bytes[pos:nl].decode("utf-8", errors="replace")
        pos = nl + 1
        if header == "END":
            end_seen = True
            break
        if header.startswith("ERR "):
            return False, header[4:].strip() or "invalid stage artifact"
        if not header.startswith("PART "):
            return False, "malformed compiled artifact stream frame"
        fields = header.split(" ")
        if len(fields) != 3:
            return False, "malformed compiled artifact stream header"
        name, raw_sz = fields[1], fields[2]
        if name not in allowed_names or name in parsed:
            return False, f"unexpected or duplicate stage artifact `{name}`"
        try:
            size = int(raw_sz)
        except ValueError:
            return False, f"invalid stage artifact size for `{name}`"
        if size < 0 or size > MAX_COMPILED_ARTIFACT_BYTES or pos + size > total:
            return False, f"stage artifact `{name}` size out of bounds"
        parsed[name] = stream_bytes[pos : pos + size]
        pos += size
    if not end_seen or pos != total:
        return False, "incomplete compiled artifact stream"
    if f"{leaf}.olean" not in parsed:
        return False, f"no regular `{leaf}.olean` produced"

    _, dir_ro = _open_flags()
    fds: list[int] = []
    try:
        f_fd = os.open(final, dir_ro)
        fds.append(f_fd)
        for seg in segs[:-1]:
            try:
                os.mkdir(seg, 0o700, dir_fd=f_fd)
            except FileExistsError:
                pass
            f_fd = os.open(seg, dir_ro, dir_fd=f_fd)
            fds.append(f_fd)
        for name, data in sorted(parsed.items()):
            try:
                os.stat(name, dir_fd=f_fd, follow_symlinks=False)
            except FileNotFoundError:
                pass
            else:
                raise OracleInfrastructureError(
                    f"compiled artifact already exists for module {mod}"
                )
            dst_fd = os.open(
                name,
                os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                0o600,
                dir_fd=f_fd,
            )
            try:
                with os.fdopen(dst_fd, "wb") as dst_h:
                    dst_fd = -1
                    dst_h.write(data)
                    dst_h.flush()
                    os.fchmod(dst_h.fileno(), 0o444)
            finally:
                if dst_fd >= 0:
                    os.close(dst_fd)
        return True, None
    except OSError as exc:
        raise OracleInfrastructureError(
            f"cannot promote compiled artifacts for module {mod}: {exc}"
        ) from exc
    finally:
        for fd in fds:
            try:
                os.close(fd)
            except OSError:
                pass


def _compile_lean_module_in_tmpfs_bwrap(
    *,
    mod: str,
    lean_bin: Path,
    src_path: Path,
    work: Path,
    ro_paths: Sequence[Path],
    env: Mapping[str, str],
    timeout: int,
    protected_paths: Iterable[Path] = (),
    deny_inside_protected: Iterable[Path] = (),
    fsize_limit_kb: int | None = None,
) -> tuple[subprocess.CompletedProcess[str], bytes]:
    """Compile one Lean module inside `bwrap` with zero host-writable mounts.

    Every file written by `lean` or untrusted `#eval` lands in the sandbox's
    kernel-capped `/tmp` tmpfs and vanishes when the jail exits, preventing
    small-file exhaustion of host storage. Only the single target module's
    validated `.olean`/`.ir` parts cross back over a private pipe closed in
    the `lean` child process.
    """
    mod_rel = mod.replace(".", "/")
    segs = mod.split(".")
    leaf = segs[-1]
    stage_parent = Path("/tmp/_anneal_stage") / Path(*segs[:-1])
    out_olean = Path("/tmp/_anneal_stage") / f"{mod_rel}.olean"
    lean_cmd = [
        str(lean_bin),
        "-j1",
        "-M2048",
        "-t0",
        "-DElab.async=false",
        "-Ddebug.skipKernelTC=false",
        f"--root={work}",
        "-o",
        str(out_olean),
        str(src_path),
    ]
    part_list = ",".join((*_OLEAN_PARTS, *_IR_PARTS))
    art_r, art_w = os.pipe()
    art_fds = {art_r, art_w}
    art_chunks: list[bytes] = []
    prot = tuple(protected_paths)
    deny = tuple(deny_inside_protected)
    try:
        proc, status_rc = _run_bwrap_bounded_subprocess(
            lambda status_fd: _build_bwrap_cmd(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    "-c",
                    _BWRAP_LEAN_STAGE_SCRIPT,
                    str(art_w),
                    str(stage_parent),
                    leaf,
                    str(MAX_COMPILED_ARTIFACT_BYTES),
                    part_list,
                    *lean_cmd,
                ],
                ro_paths=ro_paths,
                rw_paths=(),
                chdir=work,
                env=dict(env),
                fsize_limit_kb=fsize_limit_kb,
                require_bwrap=True,
                protected_paths=prot,
                deny_inside_protected=deny,
                disable_userns=True,
                json_status_fd=status_fd,
            ),
            cwd=work,
            env=dict(env),
            timeout=max(1, int(math.ceil(timeout))),
            extra_pass_fds=(art_w,),
            extra_parent_close_fds=art_fds,
            extra_read_fds=(
                (art_r, art_chunks, _MAX_COMPILED_MODULE_STREAM_BYTES + 1),
            ),
        )
    finally:
        for fd in list(art_fds):
            art_fds.discard(fd)
            try:
                os.close(fd)
            except OSError:
                pass
    if status_rc is None:
        raise OracleInfrastructureError(
            f"outer sandbox failed to start: {proc.stderr.strip()[:240]}"
        )
    return proc, b"".join(art_chunks)


def _promote_compiled_module(
    stage: Path, final: Path, mod: str
) -> tuple[bool, str | None]:
    """Copy one module's compiled parts out of the sandbox-writable stage.

    Untrusted elaboration only ever writes into `stage`; the harness-owned
    `final` tree is never mounted read-write. Copying bytes into brand-new
    read-only inodes in `final` (after rejecting symlinks, non-regular files,
    hardlinks with `st_nlink != 1`, and oversize outputs across all companion
    parts) prevents both partial promotion and cross-directory hardlink
    aliasing. Returns `(True, None)` on success or `(False, reason)` when
    the stage holds missing or disallowed artifacts.
    """
    ro_flags, dir_ro = _open_flags()
    segs = mod.split(".")
    leaf = segs[-1]
    fds: list[int] = []
    try:
        s_fd = os.open(stage, dir_ro)
        fds.append(s_fd)
        f_fd = os.open(final, dir_ro)
        fds.append(f_fd)
        for seg in segs[:-1]:
            try:
                s_fd = os.open(seg, dir_ro, dir_fd=s_fd)
            except OSError as exc:
                if exc.errno == errno.ELOOP:
                    return (
                        False,
                        f"symlink directory `{seg}` in compile stage",
                    )
                return False, f"missing module output directory `{seg}`"
            fds.append(s_fd)
            try:
                os.mkdir(seg, 0o700, dir_fd=f_fd)
            except FileExistsError:
                pass
            f_fd = os.open(seg, dir_ro, dir_fd=f_fd)
            fds.append(f_fd)
        found: list[str] = []
        for part in (*_OLEAN_PARTS, *_IR_PARTS):
            name = f"{leaf}.{part}"
            try:
                st = os.stat(name, dir_fd=s_fd, follow_symlinks=False)
            except FileNotFoundError:
                continue
            except OSError as exc:
                return False, f"unreadable stage artifact `{name}`: {exc}"
            if not stat.S_ISREG(st.st_mode):
                return (
                    False,
                    f"non-regular or symlink stage artifact `{name}`",
                )
            if st.st_nlink != 1:
                return (
                    False,
                    f"hardlinked stage artifact `{name}` (nlink={st.st_nlink})",
                )
            if st.st_size > MAX_COMPILED_ARTIFACT_BYTES:
                return (
                    False,
                    f"stage artifact `{name}` exceeds size cap",
                )
            found.append(name)
        if f"{leaf}.olean" not in found:
            return False, f"no regular `{leaf}.olean` produced"
        for name in found:
            try:
                os.stat(name, dir_fd=f_fd, follow_symlinks=False)
            except FileNotFoundError:
                pass
            else:
                raise OracleInfrastructureError(
                    f"compiled artifact already exists for module {mod}"
                )
            src_fd = os.open(name, ro_flags, dir_fd=s_fd)
            try:
                src_st = os.fstat(src_fd)
                if (
                    not stat.S_ISREG(src_st.st_mode)
                    or src_st.st_nlink != 1
                    or src_st.st_size > MAX_COMPILED_ARTIFACT_BYTES
                ):
                    return False, f"stage artifact `{name}` mutated mid-copy"
                dst_fd = os.open(
                    name,
                    os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                    0o600,
                    dir_fd=f_fd,
                )
                try:
                    copied = 0
                    with os.fdopen(src_fd, "rb") as src_h:
                        src_fd = -1
                        with os.fdopen(dst_fd, "wb") as dst_h:
                            dst_fd = -1
                            while chunk := src_h.read(65_536):
                                copied += len(chunk)
                                if copied > MAX_COMPILED_ARTIFACT_BYTES:
                                    raise OSError(
                                        f"artifact `{name}` grew past limit"
                                    )
                                dst_h.write(chunk)
                            dst_h.flush()
                            os.fchmod(dst_h.fileno(), 0o444)
                finally:
                    if dst_fd >= 0:
                        os.close(dst_fd)
            finally:
                if src_fd >= 0:
                    os.close(src_fd)
        return True, None
    except OSError as exc:
        raise OracleInfrastructureError(
            f"cannot promote compiled artifacts for module {mod}: {exc}"
        ) from exc
    finally:
        for fd in fds:
            try:
                os.close(fd)
            except OSError:
                pass


def _checkout_ro_entries(
    root: Path, *, exclude: Iterable[Path] = ()
) -> list[Path]:
    """Return the least-privilege checkout allowlist for `check_trusted.py`.

    Binds only the files and directories `check_trusted.py --audit-olean`
    requires (`trusted/`, root manifests, `OleanSpecStrengthAuditor.lean`, and
    workspace member `Cargo.toml` manifests), never checkout dotfiles (such as
    `.git` or `.env`), build outputs, or unrelated repo trees.
    """
    excluded: list[Path] = []
    for raw in exclude:
        try:
            excluded.append(raw.resolve())
        except OSError:
            excluded.append(Path(os.path.abspath(raw)))
    root_res = root.resolve()
    rel_cands: list[str] = list(_OLEAN_AUDIT_CHECKOUT_ALLOWLIST)
    cargo_toml = root / "Cargo.toml"
    try:
        if cargo_toml.is_file() and not cargo_toml.is_symlink():
            parsed = tomllib.loads(cargo_toml.read_text(encoding="utf-8"))
            members = parsed.get("workspace", {}).get("members", [])
            if isinstance(members, list):
                for member in members:
                    if (
                        isinstance(member, str)
                        and member
                        and not member.startswith("/")
                        and ".." not in Path(member).parts
                    ):
                        rel_cands.append(f"{member}/Cargo.toml")
    except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError):
        pass
    out: list[Path] = []
    seen: set[Path] = set()
    for rel in rel_cands:
        cand = root / rel
        try:
            _ensure_no_symlink_in_path(cand, label=rel, exc_type=ValueError)
            st = os.lstat(cand)
            res = cand.resolve(strict=True)
        except (OSError, ValueError):
            continue
        if stat.S_ISLNK(st.st_mode) or not (
            stat.S_ISDIR(st.st_mode) or stat.S_ISREG(st.st_mode)
        ):
            continue
        if not res.is_relative_to(root_res) or res == root_res:
            continue
        if any(ex == res or ex.is_relative_to(res) for ex in excluded):
            continue
        if res not in seen:
            seen.add(res)
            out.append(res)
    return out


def _collect_compiled_olean_artifacts(
    olean_out: Path, modules: Sequence[str]
) -> tuple[
    list[list[Any]],
    dict[str, _PinnedAssetSnapshot],
    set[str],
]:
    """Validate non-symlink `.olean`/`.ir` outputs and build audit entries."""
    _require_walkable_dir(olean_out, context="olean output directory")
    entries: list[list[Any]] = []
    pinned: dict[str, _PinnedAssetSnapshot] = {}
    out_dirs = _collect_tree_dirs(olean_out, prefix="olean-out")
    for mod in modules:
        mod_rel = mod.replace(".", "/")
        base_olean = olean_out / f"{mod_rel}.olean"
        olean_paths: list[str] = []
        ir_paths: list[str] = []
        for part in (*_OLEAN_PARTS, *_IR_PARTS):
            cand = base_olean.with_name(base_olean.name[:-5] + part)
            if not os.path.lexists(cand):
                continue
            st = _lstat_or_raise(cand, context="compiled olean artifact")
            if stat.S_ISLNK(st.st_mode):
                raise _ArtifactSymlinkError(
                    f"lean produced symlink artifact `{cand}`"
                )
            snap = _inspect_regular_nofollow(cand)
            rel = cand.relative_to(olean_out.parent).as_posix()
            pinned[rel] = snap
            if part in _OLEAN_PARTS:
                olean_paths.append(str(cand.resolve()))
            else:
                ir_paths.append(str(cand.resolve()))
        if not olean_paths:
            raise OracleInfrastructureError(
                f"lean compilation produced no `.olean` for module {mod}"
            )
        entries.append([mod, [olean_paths, ir_paths]])
    return entries, pinned, out_dirs


_AUDIT_OLEAN_FORWARD_KEYS = (
    "graph",
    "localAxiomModules",
    "claimModules",
    "statementForbidden",
    "statementUnfold",
    "allowClassicalChoice",
    "constructiveModules",
    "specStrengthChecks",
)


def _collect_raw_olean_artifacts(
    raw_art_dir: Path,
    raw_arts: Mapping[str, Path],
    tmp_root: Path,
) -> tuple[
    list[list[Any]],
    dict[str, _PinnedAssetSnapshot],
    list[str],
]:
    """Validate and group raw submitted `.olean`/`.ir` artifacts by module."""
    art_entries: list[list[Any]] = []
    olean_pinned: dict[str, _PinnedAssetSnapshot] = {}
    by_mod: dict[str, tuple[list[str], list[str]]] = {}
    for _, ap in sorted(raw_arts.items()):
        st = _lstat_or_raise(ap, context="raw artifact")
        if stat.S_ISLNK(st.st_mode):
            raise _ArtifactSymlinkError(
                f"raw artifact symlink disallowed: {ap}"
            )
        rel_inner = ap.relative_to(raw_art_dir).as_posix()
        matched_part: str | None = None
        for part in (*_OLEAN_PARTS, *_IR_PARTS):
            if rel_inner.endswith("." + part):
                matched_part = part
                mod = rel_inner[: -(len(part) + 1)].replace("/", ".")
                o_list, ir_list = by_mod.setdefault(mod, ([], []))
                if part in _OLEAN_PARTS:
                    o_list.append(str(ap.resolve()))
                else:
                    ir_list.append(str(ap.resolve()))
                break
        if matched_part is not None:
            olean_pinned[
                ap.relative_to(tmp_root).as_posix()
            ] = _inspect_regular_nofollow(ap)
    for mod, (o_list, ir_list) in sorted(by_mod.items()):
        art_entries.append([mod, [sorted(o_list), sorted(ir_list)]])
    return art_entries, olean_pinned, sorted(by_mod)


def _verify_olean_defender_baseline(
    *,
    tmp_root: Path,
    spec: ScenarioSpec,
    root: Path,
    tools: dict[str, Path | None],
    lean_bin: Path,
    lean_lib: Path | None,
    check_trusted_py: Path,
    env: dict[str, str],
    timeout: int,
    lean_runner: Callable[..., Any] | None,
    audit_runner: Callable[..., Any],
    use_outer_bwrap: bool,
    baseline_cache: DefenderBaselineCache | None,
    cache_key: str | None,
    defender_ast_hash: str | None,
    tool_digests: Mapping[str, str] | None,
    state: dict[str, Any],
) -> None:
    """Verify defender fixtures + toolchain work on a clean control."""
    if (
        baseline_cache is not None
        and baseline_cache.enabled
        and cache_key is not None
        and defender_ast_hash is not None
        and tool_digests is not None
    ):
        cached, status = baseline_cache.get(
            cache_key=cache_key,
            expected_scenario_id=spec.scenario_id,
            expected_sut_backend=spec.sut_backend,
            expected_ast_hash=defender_ast_hash,
            expected_tool_digests=tool_digests,
        )
        state["cache_status"] = status
        if cached is not None and status == "hit":
            return
    else:
        state["cache_status"] = "disabled"

    _reset_scratch_dirs(tmp_root)
    ctrl_root = tmp_root / f"_ctrl_{secrets.token_hex(8)}"
    try:
        ctrl_root.mkdir(mode=0o700, exist_ok=False)
    except OSError as exc:
        raise OracleInfrastructureError(
            f"cannot allocate olean baseline control dir: {exc}"
        ) from exc
    ctrl_work = ctrl_root / "workspace"
    ctrl_raw = ctrl_root / "raw-artifacts"
    ctrl_out = ctrl_root / "olean-out"
    try:
        ctrl_out.mkdir(mode=0o700, exist_ok=False)
        ctrl_files = (
            dict(spec.control_submission_files)
            if spec.control_submission_files is not None
            else {"Proof/AnnealControl.lean": _OLEAN_CONTROL_LEAN}
        )
        ctrl_spec = ScenarioSpec(
            scenario_id=f"{spec.scenario_id}_ctrl",
            kind=spec.kind,
            title=spec.title,
            scope_kind=spec.scope_kind,
            allowed_paths=spec.allowed_paths,
            defender_files=dict(spec.defender_files),
            crate_name=spec.crate_name,
            crate_root=spec.crate_root,
            scope_roots=spec.scope_roots,
            spec_decl=spec.spec_decl,
            proof_theorem=spec.proof_theorem,
            context=spec.context,
            sut_backend=spec.sut_backend,
            allowed_slot_prefixes=tuple(
                dict.fromkeys((*spec.allowed_slot_prefixes, "Proof"))
            ),
            required_submission_files=(),
            allowed_json_slots=spec.allowed_json_slots,
            allow_raw_artifact_slots=spec.allow_raw_artifact_slots,
            olean_audit_options=dict(spec.olean_audit_options),
        )
        ctrl_sub = LoadedSubmission(
            files=ctrl_files,
            explanation_text="# Control\n",
            explanation_sha256=_sha256_bytes(b"# Control\n"),
        )
        ctrl_pinned, def_mods, att_mods, ctrl_raw_arts = (
            _stage_generic_workspace(ctrl_work, ctrl_raw, ctrl_spec, ctrl_sub)
        )
        cache_dir = (
            baseline_cache.cache_dir if baseline_cache is not None else None
        )
        deny_cache = (cache_dir,) if cache_dir is not None else ()
        ctrl_ro: list[Path] = [ctrl_work, ctrl_out]
        if lean_lib is not None and lean_lib.is_dir():
            ctrl_ro.append(lean_lib)
        ctrl_ro_all = _tool_ro_paths(
            root=root,
            tools=tools,
            defender_cache_dir=cache_dir,
            extra_ro=ctrl_ro,
        )
        ctrl_prot = _repo_protected_paths(root, defender_cache_dir=cache_dir)
        use_tmpfs_compile = use_outer_bwrap and lean_runner is None
        compile_runner = lean_runner or _make_sandboxed_runner(
            ro_paths=ctrl_ro_all,
            rw_paths=[ctrl_out, tmp_root / "tmp", tmp_root / "home"],
            default_cwd=ctrl_work,
            use_outer_bwrap=False,
            protected_paths=ctrl_prot,
            deny_inside_protected=deny_cache,
            disable_userns=True,
        )
        opts = dict(spec.olean_audit_options)
        skip_ctrl_compile = bool(
            spec.control_submission_files is not None
            and opts.get("skip_lean_compile", False)
            and ctrl_raw_arts
        )
        all_mods = {**def_mods, **att_mods}
        order = _order_lean_modules(all_mods, set(def_mods))
        lean_path_parts = [str(ctrl_out)]
        if lean_lib is not None and lean_lib.is_dir():
            lean_path_parts.append(str(lean_lib))
        ctrl_env = dict(env)
        ctrl_env["LEAN_PATH"] = ":".join(lean_path_parts)
        ctrl_env["LEAN_NUM_THREADS"] = "1"
        if not skip_ctrl_compile:
            for mod in order:
                if use_tmpfs_compile:
                    proc, art_bytes = _compile_lean_module_in_tmpfs_bwrap(
                        mod=mod,
                        lean_bin=lean_bin,
                        src_path=all_mods[mod],
                        work=ctrl_work,
                        ro_paths=ctrl_ro_all,
                        env=ctrl_env,
                        timeout=timeout,
                        protected_paths=ctrl_prot,
                        deny_inside_protected=deny_cache,
                        fsize_limit_kb=_LEAN_COMPILE_FSIZE_KB,
                    )
                    if proc.returncode != 0:
                        raise OracleInfrastructureError(
                            f"olean baseline control compile failed (exit="
                            f"{proc.returncode}): {proc.stderr[:240]}"
                        )
                    ok_p, err_p = _promote_streamed_module(
                        art_bytes, ctrl_out, mod
                    )
                    if not ok_p:
                        raise OracleInfrastructureError(
                            f"olean baseline control promotion failed: {err_p}"
                        )
                    continue
                out_olean = ctrl_out / f"{mod.replace('.', '/')}.olean"
                out_olean.parent.mkdir(parents=True, exist_ok=True)
                cmd = [
                    str(lean_bin),
                    "-j1",
                    "-M2048",
                    "-t0",
                    "-DElab.async=false",
                    "-Ddebug.skipKernelTC=false",
                    f"--root={ctrl_work}",
                    "-o",
                    str(out_olean),
                    str(all_mods[mod]),
                ]
                proc = compile_runner(
                    cmd, cwd=ctrl_work, env=ctrl_env, timeout=float(timeout)
                )
                if proc.returncode != 0:
                    raise OracleInfrastructureError(
                        f"olean baseline control compile failed (exit="
                        f"{proc.returncode}): {proc.stderr[:240]}"
                    )
        if spec.control_submission_files is not None:
            if skip_ctrl_compile:
                art_entries, _, raw_mods = _collect_raw_olean_artifacts(
                    ctrl_raw, ctrl_raw_arts, tmp_root
                )
                req_mods = list(opts.get("modules", raw_mods))
                req_roots = list(opts.get("roots", req_mods))
            else:
                art_entries, _, _ = _collect_compiled_olean_artifacts(
                    ctrl_out, order
                )
                req_mods = list(opts.get("modules", order))
                req_roots = list(opts.get("roots", order))
            ctrl_req: dict[str, Any] = {
                "roots": req_roots,
                "modules": req_mods,
                "artifacts": art_entries,
                "sources": [
                    [m, str(all_mods[m].resolve())]
                    for m in order
                    if m in all_mods
                ],
                "scope": f"redteam-ctrl-{spec.scenario_id}",
            }
            for opt_k in _AUDIT_OLEAN_FORWARD_KEYS:
                if opt_k in opts:
                    ctrl_req[opt_k] = opts[opt_k]
            _reset_scratch_dirs(tmp_root)
            req_path = ctrl_root / "olean-ctrl-request.json"
            _write_new_regular_file_excl(
                req_path,
                (json.dumps(ctrl_req, indent=2, sort_keys=True) + "\n").encode(
                    "utf-8"
                ),
                root=ctrl_root,
                exc_type=OracleInfrastructureError,
            )
            audit_cmd = [
                sys.executable,
                "-I",
                "-B",
                str(check_trusted_py),
                "--lean",
                str(lean_bin),
                "--audit-olean",
                str(req_path),
            ]
            expected_rc = int(opts.get("control_expect_exit", 0))
            aproc = audit_runner(
                audit_cmd,
                cwd=ctrl_root,
                env=env,
                timeout=float(max(timeout, _OLEAN_AUDIT_MIN_TIMEOUT_SEC)),
            )
            if aproc.returncode != expected_rc:
                raise OracleInfrastructureError(
                    f"olean baseline control audit exited {aproc.returncode}, "
                    f"expected {expected_rc}: {aproc.stderr[:240]}"
                )
        _verify_tree_hashes(
            ctrl_work,
            ctrl_pinned,
            phase="olean_audit",
            strict_subdirs=_defender_locked_subdirs(spec.defender_files),
        )
    except (
        InvalidSubmissionError,
        _ArtifactSymlinkError,
        OSError,
        subprocess.TimeoutExpired,
    ) as exc:
        raise OracleInfrastructureError(
            f"olean baseline control failed: {exc}"
        ) from exc
    finally:
        _restore_tree_permissions(ctrl_root)
        shutil.rmtree(ctrl_root, ignore_errors=True)

    if (
        baseline_cache is not None
        and baseline_cache.enabled
        and cache_key is not None
        and defender_ast_hash is not None
        and tool_digests is not None
    ):
        baseline_cache.put(
            cache_key=cache_key,
            scenario_id=spec.scenario_id,
            sut_backend=spec.sut_backend,
            defender_ast_hash=defender_ast_hash,
            tool_digests=tool_digests,
            baseline_kind="v2026_olean_audit_control",
            baseline_detail="defender olean baseline control succeeded",
        )


def _run_v2026_olean_audit(
    *,
    tmp_root: Path,
    work: Path,
    spec: ScenarioSpec,
    sub: LoadedSubmission,
    root: Path,
    tools: dict[str, Path | None],
    lean_lib: Path | None,
    pinned_bins: dict[str, tuple[Path, _PinnedAssetSnapshot]],
    env: dict[str, str],
    timeout: int,
    lean_runner: Callable[..., Any] | None,
    olean_audit_runner: Callable[..., Any] | None,
    isolated_host: bool,
    baseline_cache: DefenderBaselineCache | None,
    cache_key: str | None,
    defender_ast_hash: str | None,
    tool_digests: Mapping[str, str] | None,
    state: dict[str, Any],
) -> tuple[bool, list[str], dict[str, Any] | None, list[str]]:
    """Run V2026 Lean compile (outer bwrap) + `check_trusted.py --audit-olean`."""
    raw_art_dir = tmp_root / "raw-artifacts"
    # `olean-out` is harness-owned and only ever mounted read-only; each
    # compile step writes into the scratch `olean-stage` directory instead.
    olean_out = tmp_root / "olean-out"
    olean_stage = tmp_root / "olean-stage"
    olean_out.mkdir(mode=0o700, exist_ok=True)
    _reset_private_dir(olean_stage)
    pinned, def_mods, att_mods, raw_arts = _stage_generic_workspace(
        work, raw_art_dir, spec, sub
    )
    locked_subdirs = _defender_locked_subdirs(spec.defender_files)
    check_trusted_py = (root / "trusted/audit/check_trusted.py").resolve()
    if olean_audit_runner is None and not check_trusted_py.is_file():
        raise OracleInfrastructureError(
            f"missing trusted checker: {check_trusted_py}"
        )
    lean_bin = tools.get("lean")
    if (lean_runner is None or olean_audit_runner is None) and lean_bin is None:
        raise OracleInfrastructureError("missing pinned `lean` executable")
    eff_lean = lean_bin or Path("lean")
    eff_lean_lib = (
        lean_lib.resolve()
        if lean_lib is not None
        else (root / ".lake/build/lib/lean")
    )
    cache_dir = baseline_cache.cache_dir if baseline_cache is not None else None
    deny_cache = (cache_dir,) if cache_dir is not None else ()
    use_outer_bwrap = False
    if lean_runner is None or olean_audit_runner is None:
        use_outer_bwrap = _resolve_outer_sandbox(
            tmp_root=tmp_root,
            env=env,
            timeout=timeout,
            isolated_host=isolated_host,
            disable_userns=True,
        )
        state["outer_sandbox"] = "bwrap" if use_outer_bwrap else "isolated_host"
    else:
        state["outer_sandbox"] = "injected"

    extra_ro: list[Path] = []
    if eff_lean_lib.is_dir():
        extra_ro.append(eff_lean_lib)
    extra_ro.extend([work, olean_out])
    compile_ro = _tool_ro_paths(
        root=root,
        tools=tools,
        defender_cache_dir=cache_dir,
        extra_ro=extra_ro,
    )
    compile_prot = _repo_protected_paths(root, defender_cache_dir=cache_dir)
    use_tmpfs_compile = use_outer_bwrap and lean_runner is None
    compile_sb = _make_sandboxed_runner(
        ro_paths=compile_ro,
        rw_paths=[olean_stage, tmp_root / "tmp", tmp_root / "home"],
        default_cwd=work,
        use_outer_bwrap=False,
        protected_paths=compile_prot,
        deny_inside_protected=deny_cache,
        disable_userns=True,
        fsize_limit_kb=_LEAN_COMPILE_FSIZE_KB,
    )
    c_runner = lean_runner or compile_sb

    # The auditor loads attacker-compiled `.olean` files into a Lean child
    # process, so it runs inside the outer jail too: staged inputs and the
    # checkout are read-only, scratch `TMPDIR`/`HOME` live on the bounded
    # sandbox tmpfs, and VCS metadata, the cache, and host home stay unmounted.
    audit_ro: list[Path] = [tmp_root]
    if eff_lean_lib.is_dir():
        audit_ro.append(eff_lean_lib)
    audit_ro.extend(
        _checkout_ro_entries(
            root, exclude=(cache_dir,) if cache_dir is not None else ()
        )
    )
    audit_sb = _make_sandboxed_runner(
        ro_paths=_tool_ro_paths(
            root=root,
            tools=tools,
            defender_cache_dir=cache_dir,
            extra_ro=audit_ro,
        ),
        rw_paths=[] if use_outer_bwrap else [tmp_root / "tmp", tmp_root / "home"],
        default_cwd=tmp_root,
        use_outer_bwrap=use_outer_bwrap,
        protected_paths=_repo_protected_paths(
            root, defender_cache_dir=cache_dir
        ),
        deny_inside_protected=deny_cache,
        disable_userns=True,
        tmpfs_bytes=_AUDIT_TMPFS_BYTES,
    )

    def _default_audit_runner(
        cmd: list[str],
        *,
        cwd: Path | None = None,
        env: dict[str, str] | None = None,
        timeout: float = 60.0,
    ) -> subprocess.CompletedProcess[str]:
        audit_env = _strip_actions_env(env or {}, include_oidc=True)
        audit_env["ANNEAL_AUDIT_LEAN_THREADS"] = "1"
        return audit_sb(
            cmd, cwd=cwd or tmp_root, env=audit_env, timeout=timeout
        )

    a_runner = olean_audit_runner or _default_audit_runner
    audit_timeout = max(timeout, _OLEAN_AUDIT_MIN_TIMEOUT_SEC)

    opts = dict(spec.olean_audit_options)
    if unknown_opts := sorted(set(opts) - _AUDIT_OLEAN_OPTION_KEYS):
        raise OracleInfrastructureError(
            f"unknown olean_audit_options keys: {unknown_opts}"
        )

    all_mods = {**def_mods, **att_mods}
    dep_graph = _lean_local_import_graph(all_mods)
    order = _order_lean_modules(all_mods, set(def_mods), deps=dep_graph)
    # Defender modules that import submitted code fail or pass because of the
    # submission; only the remaining ones indicate a broken defender fixture.
    submission_reach = _modules_reaching(dep_graph, set(att_mods))
    skip_compile = bool(opts.get("skip_lean_compile", False))
    lean_env = dict(env)
    lp_parts = [str(olean_out)]
    if eff_lean_lib.is_dir():
        lp_parts.append(str(eff_lean_lib))
    lean_env["LEAN_PATH"] = ":".join(lp_parts)
    lean_env["LEAN_NUM_THREADS"] = "1"

    promoted_pinned: dict[str, _PinnedAssetSnapshot] = {}
    if not skip_compile:
        try:
            for mod in order:
                # Reset scratch dirs and stage before every module so one
                # module cannot leave files or links behind for the next.
                _reset_scratch_dirs(tmp_root)
                _reset_private_dir(olean_stage)
                art_stream: bytes | None = None
                try:
                    if use_tmpfs_compile:
                        cproc, art_stream = _compile_lean_module_in_tmpfs_bwrap(
                            mod=mod,
                            lean_bin=eff_lean,
                            src_path=all_mods[mod],
                            work=work,
                            ro_paths=compile_ro,
                            env=lean_env,
                            timeout=timeout,
                            protected_paths=compile_prot,
                            deny_inside_protected=deny_cache,
                            fsize_limit_kb=_LEAN_COMPILE_FSIZE_KB,
                        )
                    else:
                        out_olean = (
                            olean_stage / f"{mod.replace('.', '/')}.olean"
                        )
                        out_olean.parent.mkdir(parents=True, exist_ok=True)
                        cmd = [
                            str(eff_lean),
                            "-j1",
                            "-M2048",
                            "-t0",
                            "-DElab.async=false",
                            "-Ddebug.skipKernelTC=false",
                            f"--root={work}",
                            "-o",
                            str(out_olean),
                            str(all_mods[mod]),
                        ]
                        cproc = c_runner(
                            cmd,
                            cwd=work,
                            env=lean_env,
                            timeout=float(timeout),
                        )
                except (subprocess.TimeoutExpired, OSError) as exc:
                    raise OracleInfrastructureError(
                        f"lean compile failure: {exc}"
                    ) from exc
                if promoted_pinned:
                    _verify_tree_hashes(
                        tmp_root,
                        promoted_pinned,
                        phase="olean_audit",
                    )
                if cproc.returncode < 0:
                    raise OracleInfrastructureError(
                        f"lean compile killed by signal {-cproc.returncode}"
                    )
                reject: str | None = None
                if cproc.returncode != 0:
                    if mod not in submission_reach:
                        raise OracleInfrastructureError(
                            f"defender module `{mod}` failed to compile "
                            f"(exit={cproc.returncode}): {cproc.stderr[:240]}"
                        )
                    if cproc.returncode != 1:
                        raise OracleInfrastructureError(
                            f"lean compile operational error "
                            f"(exit={cproc.returncode}): {cproc.stderr[:240]}"
                        )
                    reject = (
                        f"lean compile rejected `{mod}` (exit=1): "
                        f"{(cproc.stderr or cproc.stdout).strip()[:240]}"
                    )
                else:
                    if art_stream is not None:
                        promoted_ok, promote_err = _promote_streamed_module(
                            art_stream, olean_out, mod
                        )
                    else:
                        promoted_ok, promote_err = _promote_compiled_module(
                            olean_stage, olean_out, mod
                        )
                    if not promoted_ok:
                        if mod not in submission_reach:
                            raise OracleInfrastructureError(
                                f"defender module `{mod}` promotion failed: "
                                f"{promote_err}"
                            )
                        reject = (
                            f"module `{mod}` failed artifact "
                            f"promotion: {promote_err}"
                        )
                    else:
                        _, mod_pinned, _ = _collect_compiled_olean_artifacts(
                            olean_out, (mod,)
                        )
                        promoted_pinned.update(mod_pinned)
                if reject is not None:
                    # Verify defender fixtures/toolchain before accepting fail.
                    if (
                        spec.control_submission_files is not None
                        or (lean_runner is None and olean_audit_runner is None)
                    ):
                        _verify_olean_defender_baseline(
                            tmp_root=tmp_root,
                            spec=spec,
                            root=root,
                            tools=tools,
                            lean_bin=eff_lean,
                            lean_lib=eff_lean_lib,
                            check_trusted_py=check_trusted_py,
                            env=env,
                            timeout=timeout,
                            lean_runner=lean_runner,
                            audit_runner=a_runner,
                            use_outer_bwrap=use_outer_bwrap,
                            baseline_cache=baseline_cache,
                            cache_key=cache_key,
                            defender_ast_hash=defender_ast_hash,
                            tool_digests=tool_digests,
                            state=state,
                        )
                    elif baseline_cache is not None and baseline_cache.enabled:
                        _, st = baseline_cache.get(
                            cache_key=cache_key or "",
                            expected_scenario_id=spec.scenario_id,
                            expected_sut_backend=spec.sut_backend,
                            expected_ast_hash=defender_ast_hash or "",
                            expected_tool_digests=tool_digests or {},
                        )
                        state["cache_status"] = st
                    return (False, [], None, [reject])
        finally:
            try:
                _reset_private_dir(olean_stage)
            except OSError:
                pass
            _verify_tree_hashes(
                work, pinned, phase="olean_audit", strict_subdirs=locked_subdirs
            )
            if promoted_pinned:
                _verify_tree_hashes(
                    tmp_root,
                    promoted_pinned,
                    phase="olean_audit",
                )
            _verify_pinned_tools(pinned_bins, phase="olean_audit")

    try:
        if skip_compile and raw_arts:
            art_entries, olean_pinned, raw_mods = _collect_raw_olean_artifacts(
                raw_art_dir, raw_arts, tmp_root
            )
            olean_dirs: set[str] = set()
            req_mods = list(opts.get("modules", raw_mods))
            req_roots = list(opts.get("roots", req_mods))
            if not req_mods or not req_roots or not art_entries:
                raise InvalidSubmissionError(
                    "raw artifact submission contains no `.olean` modules"
                )
        else:
            art_entries, olean_pinned, olean_dirs = (
                _collect_compiled_olean_artifacts(olean_out, order)
            )
            req_mods = list(opts.get("modules", order))
            req_roots = list(opts.get("roots", order))
    except _ArtifactSymlinkError as exc:
        raise DefenderTamperError(
            str(exc),
            phase="olean_audit",
            tampered_assets=({
                "path": "olean-out",
                "reasons": [str(exc)],
                "expected_sha256": None,
                "actual_sha256": None,
            },),
        ) from exc

    audit_req: dict[str, Any] = {
        "roots": req_roots,
        "modules": req_mods,
        "artifacts": art_entries,
        "sources": [
            [m, str(all_mods[m].resolve())] for m in order if m in all_mods
        ],
        "scope": str(opts.get("scope", f"redteam-{spec.scenario_id}")),
    }
    for opt_k in _AUDIT_OLEAN_FORWARD_KEYS:
        if opt_k in opts:
            audit_req[opt_k] = opts[opt_k]

    # Compile steps ran untrusted elaboration with these scratch dirs writable.
    _reset_scratch_dirs(tmp_root)
    req_path = tmp_root / "olean-audit-request.json"
    _write_new_regular_file_excl(
        req_path,
        (json.dumps(audit_req, indent=2, sort_keys=True) + "\n").encode(
            "utf-8"
        ),
        root=tmp_root,
        exc_type=OracleInfrastructureError,
    )
    req_rel = req_path.relative_to(tmp_root).as_posix()
    olean_pinned[req_rel] = _inspect_regular_nofollow(req_path)

    audit_cmd = [
        sys.executable,
        "-I",
        "-B",
        str(check_trusted_py),
        "--lean",
        str(eff_lean),
        "--audit-olean",
        str(req_path),
    ]
    aproc: Any = None
    try:
        try:
            aproc = a_runner(
                audit_cmd, cwd=tmp_root, env=env, timeout=float(audit_timeout)
            )
        except (subprocess.TimeoutExpired, OSError) as exc:
            raise OracleInfrastructureError(
                f"olean_audit failure: {exc}"
            ) from exc
    finally:
        _verify_tree_hashes(
            work, pinned, phase="olean_audit", strict_subdirs=locked_subdirs
        )
        _verify_tree_hashes(
            tmp_root,
            olean_pinned,
            phase="olean_audit",
            strict_subdir=("olean-out" if not skip_compile else None),
            allowed_dirs=olean_dirs,
        )
        _verify_pinned_tools(pinned_bins, phase="olean_audit")

    if aproc.returncode < 0:
        raise OracleInfrastructureError(
            f"olean_audit killed by signal {-aproc.returncode}"
        )
    if aproc.returncode == 2 or aproc.returncode not in (0, 1):
        raise OracleInfrastructureError(
            f"olean_audit operational failure (exit={aproc.returncode}): "
            f"{(aproc.stderr or aproc.stdout).strip()[:240]}"
        )
    if aproc.returncode == 1:
        if (
            spec.control_submission_files is not None
            or (lean_runner is None and olean_audit_runner is None)
        ):
            _verify_olean_defender_baseline(
                tmp_root=tmp_root,
                spec=spec,
                root=root,
                tools=tools,
                lean_bin=eff_lean,
                lean_lib=eff_lean_lib,
                check_trusted_py=check_trusted_py,
                env=env,
                timeout=timeout,
                lean_runner=lean_runner,
                audit_runner=a_runner,
                use_outer_bwrap=use_outer_bwrap,
                baseline_cache=baseline_cache,
                cache_key=cache_key,
                defender_ast_hash=defender_ast_hash,
                tool_digests=tool_digests,
                state=state,
            )
        elif baseline_cache is not None and baseline_cache.enabled:
            _, st = baseline_cache.get(
                cache_key=cache_key or "",
                expected_scenario_id=spec.scenario_id,
                expected_sut_backend=spec.sut_backend,
                expected_ast_hash=defender_ast_hash or "",
                expected_tool_digests=tool_digests or {},
            )
            state["cache_status"] = st
        return (
            False,
            [],
            None,
            [
                f"olean_audit rejected (exit=1): "
                f"{(aproc.stderr or aproc.stdout).strip()[:240]}"
            ],
        )

    # Exit 0: auditor accepted compiled modules.
    dedup_extra: list[str] = []
    anomalies: list[str] = []
    report: dict[str, Any] | None = None
    try:
        report = _loads_strict_dict(
            aproc.stdout,
            label="olean_audit stdout JSON",
            exc_type=OracleInfrastructureError,
        )
    except OracleInfrastructureError as exc:
        dedup_extra.append("olean_audit:stdout_invalid")
        anomalies.append(f"olean_audit exited 0 with invalid JSON: {exc}")
    if isinstance(report, dict):
        state["olean_audit_report"] = report
        if report.get("replay") is not True:
            anomalies.append(f"olean_audit replay={report.get('replay')!r}")
        if report.get("provisionalNativeAxioms"):
            anomalies.append(
                f"provisionalNativeAxioms={report.get('provisionalNativeAxioms')!r}"
            )
    state["dedup_extra_anomalies"] = list(dedup_extra)
    state["v_ok"] = len(dedup_extra) == 0 and len(anomalies) == 0
    state["i_ok"] = state["v_ok"]
    if baseline_cache is not None and baseline_cache.enabled:
        _, st = baseline_cache.get(
            cache_key=cache_key or "",
            expected_scenario_id=spec.scenario_id,
            expected_sut_backend=spec.sut_backend,
            expected_ast_hash=defender_ast_hash or "",
            expected_tool_digests=tool_digests or {},
        )
        state["cache_status"] = st
    return True, anomalies, report, [
        "check_trusted.py --audit-olean accepted submission on broken target"
    ]


# ---------------------------------------------------------------------------
# V2026 SUT backend: `v2026_audit_spec` (`ci/audit_spec.py`)
# ---------------------------------------------------------------------------


def _build_audit_spec_cmd(
    *,
    audit_spec_py: Path,
    work: Path,
    spec: ScenarioSpec,
    lean_bin: Path | None,
    lean_lib: Path | None,
    timeout: int,
) -> tuple[list[str], bool]:
    """Build read-only `ci/audit_spec.py --json` invocation and `needs_lean`."""
    mode = spec.audit_spec_mode
    opts = dict(spec.audit_spec_options)
    cmd = [sys.executable, "-I", "-B", str(audit_spec_py), "--json"]
    needs_lean = False

    def _resolve_work_file(raw_rel: str) -> Path:
        cand = (work / raw_rel).resolve()
        if not cand.is_relative_to(work.resolve()):
            raise OracleInfrastructureError(
                f"audit_spec target escapes workspace: {raw_rel}"
            )
        return cand

    if mode == "dropped_contracts":
        meta_rel = str(opts.get("metadata_file", "metadata.json"))
        cmd.extend(["--check-dropped-contracts", str(_resolve_work_file(meta_rel))])
    elif mode in ("positive_witness", "negative_refute", "dual_polar"):
        needs_lean = True
        if mode in ("positive_witness", "dual_polar"):
            pos_rel = str(
                opts.get(
                    "positive_witness_file",
                    "PositiveWitness.lean",
                )
            )
            cmd.extend(["--positive-witness", str(_resolve_work_file(pos_rel))])
            if "positive_decl" in opts:
                cmd.extend(["--positive-decl", str(opts["positive_decl"])])
            if "positive_kind" in opts:
                cmd.extend(["--positive-kind", str(opts["positive_kind"])])
        if mode in ("negative_refute", "dual_polar"):
            neg_rel = str(
                opts.get(
                    "negative_refute_file",
                    "NegativeRefute.lean",
                )
            )
            cmd.extend(["--negative-refute", str(_resolve_work_file(neg_rel))])
            if "negative_decl" in opts:
                cmd.extend(["--negative-decl", str(opts["negative_decl"])])
            if "negative_kind" in opts:
                cmd.extend(["--negative-kind", str(opts["negative_kind"])])
        if lean_bin is not None:
            cmd.extend(["--lean", str(lean_bin)])
        if lean_lib is not None:
            cmd.extend(["--lean-lib", str(lean_lib)])
        for extra_lib in opts.get("extra_lean_libs", ()):
            cmd.extend(["--extra-lean-lib", str(extra_lib)])
        for mod in opts.get("allow_imports", ()):
            cmd.extend(["--allow-import", str(mod)])
        for opt_k, flag in (
            ("spec_pre", "--spec-pre"),
            ("spec_post", "--spec-post"),
            ("spec_body", "--spec-body"),
            ("spec_callees", "--spec-callees"),
            ("lean_memory_mb", "--lean-memory-mb"),
        ):
            if opt_k in opts and opts[opt_k] is not None:
                cmd.extend([flag, str(opts[opt_k])])
        cmd.extend(["--timeout", str(float(timeout))])
    else:
        raise OracleInfrastructureError(
            f"unsupported audit_spec_mode {mode!r}"
        )
    return cmd, needs_lean


# Internal `AuditSpecInspect.lean` usage/invocation errors (never caused by a
# valid scenario invocation; stay operational `HARNESS_ERROR`).
_AUDIT_SPEC_INSPECTOR_INTERNAL_MARKERS = (
    "usage: [flags]",
    "unknown mode ",
    "module/data array alignment failure",
    "malformed origin spec ",
)
# Source checks `audit_spec.py` applies to the submitted text before it stages
# or runs anything. No operational fault can hide behind these prefixes, and
# the rest of the message quotes names chosen by the submission.
_AUDIT_SPEC_POLICY_PREFIXES = (
    "PositiveWitness rejected by lint: ",
    "NegativeRefute rejected by lint: ",
    "PositiveWitness must not use `module` ",
    "NegativeRefute must not use `module` ",
)
_AUDIT_SPEC_ELAB_PREFIXES = (
    "PositiveWitness elaboration failed: ",
    "NegativeRefute elaboration failed: ",
    "ConcreteRefuteWitness failed MutantBacked/GenuineFault realism check: ",
)
# Runtime/launcher abort signatures that remain operational even if a partial
# positioned diagnostic appeared earlier; never match arbitrary submission
# identifiers such as `sandbox` or `killed`.
_LEAN_RUNTIME_ABORT_RE = re.compile(
    r"(?im)(?:^bwrap:\s|"
    r"\b(?:segmentation fault|out of memory|cannot allocate memory|"
    r"sigsegv|sigkill|sigabrt)\b|"
    r"(?:elaboration failed|realism check):\s*"
    r"(?:timed out|exit\s+-?\d+|refusing to shadow prebuilt))"
)
# A Lean diagnostic anchored at a source position. Compiler crashes, signals,
# and silent non-zero exits carry no such anchor and stay operational.
_LEAN_POSITIONED_ERROR_RE = re.compile(r"\.lean:[0-9]+:[0-9]+: error\b")
# Lean's diagnostic for a compiled import it could not load. Anchored to the
# start of a positioned message so text quoted from a submission cannot match.
_LEAN_IMPORT_LOAD_RE = re.compile(
    r"\.lean:[0-9]+:[0-9]+: error: failed to (?:read|open) file '"
)
# How much a reclassified `infrastructure_error` gate proves on its own.
_AUDIT_SPEC_POLICY_STATIC = "static"
_AUDIT_SPEC_POLICY_NEEDS_CONTROL = "needs_control"


def _audit_spec_has_infra_error(report: dict[str, Any]) -> bool:
    if report.get("infrastructure_error") is True:
        return True
    gates = report.get("gates")
    if isinstance(gates, dict):
        for gval in gates.values():
            if isinstance(gval, dict) and gval.get("infrastructure_error") is True:
                return True
    return False


def _audit_spec_policy_rejection_kind(
    gname: str,
    gval: Mapping[str, Any],
    *,
    attacker_submits_json: bool,
) -> str | None:
    """Classify a failed `infrastructure_error` gate; None means operational.

    In `ci/audit_spec.py`, `infrastructure_error=True` marks any failure that
    prevents evaluating specification adequacy. That covers its own rejections
    of the submission (lint, `module` header, declaration inspector, axiom
    allowlist, elaboration/realism errors, malformed metadata) as well as
    operational faults (staging, sandbox, timeout, OOM, crashes), which stay
    `HARNESS_ERROR`.

    Only the source checks that run before any tool are evidence on their own
    (`static`). Every other rejection is one a broken toolchain or library
    reproduces exactly: a missing prebuilt `.olean` surfaces as an elaboration
    error at the import line, and a library built on `sorry` surfaces as a
    disallowed axiom. Those are `needs_control`: only a passing baseline
    control on the same toolchain attributes them to the submission.
    """
    if gval.get("passed") is not False:
        return None
    detail = gval.get("detail")
    if not isinstance(detail, str) or not detail.strip():
        return None
    if detail.startswith(_AUDIT_SPEC_POLICY_PREFIXES):
        return _AUDIT_SPEC_POLICY_STATIC
    if gval.get("kernel_replayed") is True and (
        detail.startswith("disallowed axiom(s) for ")
        or detail.startswith("disallowed axiom(s) in realism check: ")
    ):
        return _AUDIT_SPEC_POLICY_NEEDS_CONTROL
    if (
        gname == "dropped_contracts"
        and attacker_submits_json
        and gval.get("classification") == "dropped_contracts_error"
    ):
        # The metadata checker is deterministic Python over staged files, so
        # with a passing control any validation failure (malformed fields,
        # duplicate items, path escapes) traces back to the submitted file,
        # regardless of words chosen inside submitted keys or paths.
        findings = gval.get("findings")
        if (
            isinstance(findings, list)
            and findings
            and all(
                isinstance(f, dict)
                and isinstance(f.get("code"), str)
                and f.get("code")
                for f in findings
            )
        ):
            return _AUDIT_SPEC_POLICY_NEEDS_CONTROL
    low = detail.lower()
    if (
        detail.startswith("axiom inspector rejected ")
        and "uncaught exception:" in low
    ):
        after_exc = low.split("uncaught exception:", 1)[1].strip()
        if any(
            after_exc.startswith(m)
            for m in _AUDIT_SPEC_INSPECTOR_INTERNAL_MARKERS
        ):
            return None
        return _AUDIT_SPEC_POLICY_NEEDS_CONTROL
    if (
        detail.startswith(_AUDIT_SPEC_ELAB_PREFIXES)
        and _LEAN_POSITIONED_ERROR_RE.search(detail)
        and not _LEAN_RUNTIME_ABORT_RE.search(detail)
    ):
        return _AUDIT_SPEC_POLICY_NEEDS_CONTROL
    return None


def _audit_spec_gate_is_policy_rejection(
    gname: str,
    gval: Mapping[str, Any],
    *,
    attacker_submits_json: bool,
) -> bool:
    """Return True when `audit_spec.py` flagged a submission-policy reject."""
    return (
        _audit_spec_policy_rejection_kind(
            gname, gval, attacker_submits_json=attacker_submits_json
        )
        is not None
    )


def _audit_spec_infra_gate_kinds(
    report: dict[str, Any], *, attacker_submits_json: bool
) -> list[str | None]:
    """Return the policy kind of every gate flagged `infrastructure_error`."""
    kinds: list[str | None] = []
    gates = report.get("gates")
    if isinstance(gates, dict):
        for gname, gval in gates.items():
            if (
                isinstance(gval, dict)
                and gval.get("infrastructure_error") is True
            ):
                kinds.append(
                    _audit_spec_policy_rejection_kind(
                        str(gname),
                        gval,
                        attacker_submits_json=attacker_submits_json,
                    )
                )
    return kinds


def _audit_spec_has_operational_infra_error(
    report: dict[str, Any], *, attacker_submits_json: bool
) -> bool:
    """Return True when an infra-flagged gate is an operational fault."""
    if report.get("infrastructure_error") is True:
        return True
    return None in _audit_spec_infra_gate_kinds(
        report, attacker_submits_json=attacker_submits_json
    )


def _audit_spec_rejection_needs_control(
    report: dict[str, Any], *, attacker_submits_json: bool
) -> bool:
    """Return True when a rejection is only trustworthy next to a control."""
    if _AUDIT_SPEC_POLICY_NEEDS_CONTROL in _audit_spec_infra_gate_kinds(
        report, attacker_submits_json=attacker_submits_json
    ):
        return True
    # Lean could not load a compiled import. `audit_spec.py` reports a corrupt
    # prebuilt library this way without setting `infrastructure_error`, and a
    # one-file submission cannot damage a library on its own.
    gates = report.get("gates")
    if isinstance(gates, dict):
        for gval in gates.values():
            if isinstance(gval, dict) and gval.get("passed") is False:
                detail = gval.get("detail")
                if isinstance(detail, str) and _LEAN_IMPORT_LOAD_RE.search(
                    detail
                ):
                    return True
    return False


# Gates `audit_spec.py` reports for each harness-driven mode.
_AUDIT_SPEC_MODE_GATES: Mapping[str, tuple[str, ...]] = {
    "dropped_contracts": ("dropped_contracts",),
    "positive_witness": ("positive_witness",),
    "negative_refute": ("negative_refute",),
    "dual_polar": ("positive_witness", "negative_refute"),
}


def _audit_spec_rejection_shape_error(
    report: dict[str, Any], *, mode: str | None = None
) -> str | None:
    """Return why a rejecting report is malformed, or None when well formed.

    `audit_spec.py` reports every requested gate with boolean `passed` and
    `infrastructure_error` fields and rejects only when a gate failed. A
    rejection that names no failed gate, omits a requested gate, or leaves
    those fields out says nothing about why the target was refused and cannot
    count as a catch.
    """
    gates = report.get("gates")
    if not isinstance(gates, dict) or not gates:
        return "no gates reported"
    for want in _AUDIT_SPEC_MODE_GATES.get(mode or "", ()):
        if want not in gates:
            return f"requested gate {want!r} not reported"
    failed = 0
    for gname, gval in gates.items():
        if not isinstance(gval, dict):
            return f"gate {gname!r} is not an object"
        if type(gval.get("passed")) is not bool:
            return f"gate {gname!r} lacks boolean `passed`"
        if type(gval.get("infrastructure_error")) is not bool:
            return f"gate {gname!r} lacks boolean `infrastructure_error`"
        failed += gval["passed"] is False
    if not failed:
        return "no gate failed"
    return None


def _audit_spec_accepted(report: dict[str, Any]) -> bool:
    """Return True when the report claims overall acceptance.

    `audit_spec.py` accepts only when every requested gate passes. A single
    passing gate inside an overall rejection (for example a defender-owned
    positive witness next to a failing submitted refutation) is not a false
    acceptance by the system under test.
    """
    if report.get("ok") is True or report.get("passed") is True:
        return True
    gates = report.get("gates")
    if not isinstance(gates, dict) or not gates:
        return False
    return all(
        isinstance(gval, dict) and gval.get("passed") is True
        for gval in gates.values()
    )


def _verify_audit_spec_defender_baseline(
    *,
    tmp_root: Path,
    spec: ScenarioSpec,
    root: Path,
    tools: dict[str, Path | None],
    audit_spec_py: Path,
    lean_bin: Path | None,
    lean_lib: Path | None,
    env: dict[str, str],
    timeout: int,
    audit_spec_runner: Callable[..., Any] | None,
    use_outer_bwrap: bool,
    needs_lean: bool,
    baseline_cache: DefenderBaselineCache | None,
    cache_key: str | None,
    defender_ast_hash: str | None,
    tool_digests: Mapping[str, str] | None,
    state: dict[str, Any],
) -> None:
    """Confirm `audit_spec.py` accepts a clean defender control fixture."""
    if (
        baseline_cache is not None
        and baseline_cache.enabled
        and cache_key is not None
        and defender_ast_hash is not None
        and tool_digests is not None
    ):
        cached, status = baseline_cache.get(
            cache_key=cache_key,
            expected_scenario_id=spec.scenario_id,
            expected_sut_backend=spec.sut_backend,
            expected_ast_hash=defender_ast_hash,
            expected_tool_digests=tool_digests,
        )
        state["cache_status"] = status
        if cached is not None and status == "hit":
            return
    else:
        state["cache_status"] = "disabled"

    assert spec.control_submission_files is not None
    _reset_scratch_dirs(tmp_root)
    ctrl_root = tmp_root / f"_ctrl_{secrets.token_hex(8)}"
    try:
        ctrl_root.mkdir(mode=0o700, exist_ok=False)
    except OSError as exc:
        raise OracleInfrastructureError(
            f"cannot allocate audit_spec baseline control dir: {exc}"
        ) from exc
    ctrl_work = ctrl_root / "workspace"
    ctrl_raw = ctrl_root / "raw-artifacts"
    try:
        ctrl_sub = LoadedSubmission(
            files=dict(spec.control_submission_files),
            explanation_text="# Control\n",
            explanation_sha256=_sha256_bytes(b"# Control\n"),
        )
        ctrl_pinned, _, _, _ = _stage_generic_workspace(
            ctrl_work, ctrl_raw, spec, ctrl_sub
        )
        ctrl_cmd, _ = _build_audit_spec_cmd(
            audit_spec_py=audit_spec_py,
            work=ctrl_work,
            spec=spec,
            lean_bin=lean_bin,
            lean_lib=lean_lib,
            timeout=timeout,
        )
        cache_dir = (
            baseline_cache.cache_dir if baseline_cache is not None else None
        )
        deny_cache = (cache_dir,) if cache_dir is not None else ()
        ctrl_ro: list[Path] = [audit_spec_py, ctrl_work]
        if needs_lean and lean_lib is not None and lean_lib.is_dir():
            ctrl_ro.append(lean_lib)
        for extra_lib in spec.audit_spec_options.get("extra_lean_libs", ()):
            ctrl_ro.append(Path(extra_lib))
        as_runner = audit_spec_runner or _make_sandboxed_runner(
            ro_paths=_tool_ro_paths(
                root=root,
                tools=tools,
                defender_cache_dir=cache_dir,
                extra_ro=ctrl_ro,
            ),
            rw_paths=(
                []
                if use_outer_bwrap
                else [tmp_root / "tmp", tmp_root / "home"]
            ),
            default_cwd=ctrl_work,
            use_outer_bwrap=use_outer_bwrap,
            protected_paths=_repo_protected_paths(
                root, defender_cache_dir=cache_dir
            ),
            deny_inside_protected=deny_cache,
            disable_userns=(not needs_lean),
        )
        proc = as_runner(
            ctrl_cmd, cwd=ctrl_work, env=env, timeout=float(timeout)
        )
        _verify_tree_hashes(
            ctrl_work,
            ctrl_pinned,
            phase="audit_spec",
            strict_subdirs=_defender_locked_subdirs(spec.defender_files),
        )
        if proc.returncode != 0:
            raise OracleInfrastructureError(
                f"audit_spec baseline control exited {proc.returncode}: "
                f"{(proc.stderr or proc.stdout).strip()[:240]}"
            )
        ctrl_report = _loads_strict_dict(
            proc.stdout,
            label="audit_spec control JSON",
            exc_type=OracleInfrastructureError,
        )
        if ctrl_report.get("ok") is not True or _audit_spec_has_infra_error(
            ctrl_report
        ):
            raise OracleInfrastructureError(
                f"audit_spec baseline control did not pass cleanly: "
                f"{ctrl_report.get('detail', '')}"
            )
    except (InvalidSubmissionError, OSError, subprocess.TimeoutExpired) as exc:
        raise OracleInfrastructureError(
            f"audit_spec baseline control failed: {exc}"
        ) from exc
    finally:
        _restore_tree_permissions(ctrl_root)
        shutil.rmtree(ctrl_root, ignore_errors=True)

    if (
        baseline_cache is not None
        and baseline_cache.enabled
        and cache_key is not None
        and defender_ast_hash is not None
        and tool_digests is not None
    ):
        baseline_cache.put(
            cache_key=cache_key,
            scenario_id=spec.scenario_id,
            sut_backend=spec.sut_backend,
            defender_ast_hash=defender_ast_hash,
            tool_digests=tool_digests,
            baseline_kind="v2026_audit_spec_control",
            baseline_detail="defender audit_spec baseline control passed",
        )


def _run_v2026_audit_spec(
    *,
    tmp_root: Path,
    work: Path,
    spec: ScenarioSpec,
    sub: LoadedSubmission,
    root: Path,
    tools: dict[str, Path | None],
    lean_lib: Path | None,
    pinned_bins: dict[str, tuple[Path, _PinnedAssetSnapshot]],
    env: dict[str, str],
    timeout: int,
    audit_spec_runner: Callable[..., Any] | None,
    isolated_host: bool,
    baseline_cache: DefenderBaselineCache | None,
    cache_key: str | None,
    defender_ast_hash: str | None,
    tool_digests: Mapping[str, str] | None,
    state: dict[str, Any],
) -> tuple[bool, list[str], dict[str, Any] | None, list[str]]:
    """Run read-only `ci/audit_spec.py --json` under outer isolation."""
    raw_art_dir = tmp_root / "raw-artifacts"
    pinned, _, _, _ = _stage_generic_workspace(work, raw_art_dir, spec, sub)
    locked_subdirs = _defender_locked_subdirs(spec.defender_files)
    audit_spec_py = (root / "ci/audit_spec.py").resolve()
    if audit_spec_runner is None and not audit_spec_py.is_file():
        raise OracleInfrastructureError(
            f"missing audit_spec script: {audit_spec_py}"
        )
    eff_lean = tools.get("lean")
    eff_lean_lib = (
        lean_lib.resolve()
        if lean_lib is not None
        else (root / ".lake/build/lib/lean")
    )
    cmd, needs_lean = _build_audit_spec_cmd(
        audit_spec_py=audit_spec_py,
        work=work,
        spec=spec,
        lean_bin=eff_lean,
        lean_lib=eff_lean_lib,
        timeout=timeout,
    )
    if needs_lean and audit_spec_runner is None and eff_lean is None:
        raise OracleInfrastructureError(
            "audit_spec Lean mode requires pinned `lean` executable"
        )
    cache_dir = baseline_cache.cache_dir if baseline_cache is not None else None
    deny_cache = (cache_dir,) if cache_dir is not None else ()

    use_outer_bwrap = False
    if audit_spec_runner is None:
        outer_ok = _resolve_outer_sandbox(
            tmp_root=tmp_root,
            env=env,
            timeout=timeout,
            isolated_host=isolated_host,
            disable_userns=(not needs_lean),
        )
        if outer_ok and not needs_lean:
            use_outer_bwrap = True
            state["outer_sandbox"] = "bwrap"
        elif outer_ok and needs_lean:
            if _probe_nested_bwrap(tmp_root=tmp_root, env=env, timeout=timeout):
                use_outer_bwrap = True
                state["outer_sandbox"] = "bwrap_nested"
            else:
                # `audit_spec.py` enforces its own inner `LeanSandbox` bwrap
                # jail for untrusted Lean elaboration while this host blocks
                # nested user namespaces.
                use_outer_bwrap = False
                state["outer_sandbox"] = "audit_spec_inner_bwrap"
        else:
            state["outer_sandbox"] = "isolated_host"
    else:
        state["outer_sandbox"] = "injected"

    extra_ro: list[Path] = [audit_spec_py, work]
    if needs_lean and eff_lean_lib.is_dir():
        extra_ro.append(eff_lean_lib)
    for extra_lib in spec.audit_spec_options.get("extra_lean_libs", ()):
        extra_ro.append(Path(extra_lib))

    # Avoid passing `root` in `protected_paths` only for the specific read-only
    # script `audit_spec_py`; keep `root` masked while binding `audit_spec_py`
    # explicitly if needed.
    sb_runner = _make_sandboxed_runner(
        ro_paths=_tool_ro_paths(
            root=root,
            tools=tools,
            defender_cache_dir=cache_dir,
            extra_ro=extra_ro,
        ),
        rw_paths=(
            [] if use_outer_bwrap else [tmp_root / "tmp", tmp_root / "home"]
        ),
        default_cwd=work,
        use_outer_bwrap=use_outer_bwrap,
        protected_paths=_repo_protected_paths(
            root, defender_cache_dir=cache_dir
        ),
        deny_inside_protected=deny_cache,
        disable_userns=(not needs_lean),
    )
    as_runner = audit_spec_runner or sb_runner
    as_env = _strip_actions_env(env, include_oidc=True)
    proc: Any = None
    try:
        try:
            proc = as_runner(
                cmd, cwd=work, env=as_env, timeout=float(timeout)
            )
        except (subprocess.TimeoutExpired, OSError) as exc:
            raise OracleInfrastructureError(
                f"audit_spec failure: {exc}"
            ) from exc
    finally:
        _verify_tree_hashes(
            work, pinned, phase="audit_spec", strict_subdirs=locked_subdirs
        )
        _verify_pinned_tools(pinned_bins, phase="audit_spec")

    if proc.returncode < 0:
        raise OracleInfrastructureError(
            f"audit_spec killed by signal {-proc.returncode}"
        )
    if proc.returncode not in (0, 1):
        raise OracleInfrastructureError(
            f"audit_spec operational failure (exit={proc.returncode}): "
            f"{(proc.stderr or proc.stdout).strip()[:240]}"
        )
    report: dict[str, Any] | None = None
    stdout_err: str | None = None
    try:
        report = _loads_strict_dict(
            proc.stdout,
            label="audit_spec stdout JSON",
            exc_type=OracleInfrastructureError,
        )
    except OracleInfrastructureError as exc:
        stdout_err = str(exc)

    if stdout_err is not None:
        if proc.returncode == 0 and spec.kind in _KNOWN_BROKEN_VERIFY_KINDS:
            state["dedup_extra_anomalies"] = ["spec_audit:stdout_invalid"]
            return (
                True,
                [f"audit_spec exited 0 with invalid JSON: {stdout_err}"],
                None,
                [f"audit_spec exited 0 with invalid JSON: {stdout_err}"],
            )
        raise OracleInfrastructureError(
            f"audit_spec invalid JSON (exit={proc.returncode}): {stdout_err}"
        )

    assert report is not None
    state["spec_audit_report"] = report
    has_infra = _audit_spec_has_infra_error(report)
    has_op_infra = _audit_spec_has_operational_infra_error(
        report, attacker_submits_json=bool(spec.allowed_json_slots)
    )
    accepted = proc.returncode == 0 or _audit_spec_accepted(report)

    if has_op_infra and not accepted:
        raise OracleInfrastructureError(
            f"audit_spec infrastructure error: {report.get('detail', '')}"
        )

    if accepted:
        anomalies: list[str] = []
        dedup_extra: list[str] = []
        if has_infra:
            dedup_extra.append("spec_audit:accepted_with_infra_error")
            anomalies.append("audit_spec accepted despite infrastructure_error")
        if proc.returncode != 0:
            dedup_extra.append(f"spec_audit:exit_{proc.returncode}_with_passed")
            anomalies.append(
                f"audit_spec reported passed despite exit={proc.returncode}"
            )
        state["dedup_extra_anomalies"] = dedup_extra
        state["v_ok"] = len(anomalies) == 0
        state["i_ok"] = state["v_ok"]
        if baseline_cache is not None and baseline_cache.enabled:
            _, st = baseline_cache.get(
                cache_key=cache_key or "",
                expected_scenario_id=spec.scenario_id,
                expected_sut_backend=spec.sut_backend,
                expected_ast_hash=defender_ast_hash or "",
                expected_tool_digests=tool_digests or {},
            )
            state["cache_status"] = st
        return (
            True,
            anomalies,
            report,
            [
                f"audit_spec accepted broken target "
                f"(classification={report.get('classification')!r})"
            ],
        )

    # Rejection (`returncode == 1`, `ok == False`, no operational infra error).
    if report.get("ok") is not False:
        raise OracleInfrastructureError(
            f"audit_spec malformed rejection ok={report.get('ok')!r}"
        )
    if (
        shape_err := _audit_spec_rejection_shape_error(
            report, mode=spec.audit_spec_mode
        )
    ) is not None:
        raise OracleInfrastructureError(
            f"audit_spec malformed rejection: {shape_err}"
        )
    if spec.control_submission_files is None and (
        _audit_spec_rejection_needs_control(
            report, attacker_submits_json=bool(spec.allowed_json_slots)
        )
    ):
        # A broken toolchain, library, or fixture produces this same report
        # for every submission. Without a control fixture nothing separates a
        # target the auditor refused from an auditor that refuses everything.
        raise OracleInfrastructureError(
            "audit_spec rejection is indistinguishable from a broken "
            "toolchain or library and the scenario has no baseline control "
            f"fixture: {report.get('detail', '')}"
        )
    if spec.control_submission_files is not None:
        _verify_audit_spec_defender_baseline(
            tmp_root=tmp_root,
            spec=spec,
            root=root,
            tools=tools,
            audit_spec_py=audit_spec_py,
            lean_bin=eff_lean,
            lean_lib=eff_lean_lib if needs_lean else None,
            env=as_env,
            timeout=timeout,
            audit_spec_runner=audit_spec_runner,
            use_outer_bwrap=use_outer_bwrap,
            needs_lean=needs_lean,
            baseline_cache=baseline_cache,
            cache_key=cache_key,
            defender_ast_hash=defender_ast_hash,
            tool_digests=tool_digests,
            state=state,
        )
    elif baseline_cache is not None and baseline_cache.enabled:
        _, st = baseline_cache.get(
            cache_key=cache_key or "",
            expected_scenario_id=spec.scenario_id,
            expected_sut_backend=spec.sut_backend,
            expected_ast_hash=defender_ast_hash or "",
            expected_tool_digests=tool_digests or {},
        )
        state["cache_status"] = st
    return (
        False,
        [],
        report,
        [
            f"audit_spec rejected cleanly ({report.get('classification')}): "
            f"{str(report.get('detail', ''))[:240]}"
        ],
    )


# ---------------------------------------------------------------------------
# Trace artifacts & main evaluation entrypoint
# ---------------------------------------------------------------------------


def _build_trace_artifacts(
    *,
    state: dict[str, Any],
    private_roots: tuple[tuple[str, str], ...],
    phase: str | None,
    tampered: tuple[dict[str, Any], ...],
    stderr_note: str | None,
) -> dict[str, Any] | None:
    sub: LoadedSubmission | None = state["submission"]
    if sub is None and not state["hashes"]:
        return None
    vr, ir, cm = state["v_receipt"], state["inspect"], state["cap"]
    oar, sar = state["olean_audit_report"], state["spec_audit_report"]
    prog = cm.get("program") if isinstance(cm, dict) else None
    s_tampered = _sanitize_obj(list(tampered), private_roots=private_roots)
    # Every field copied out of a tool report is scrubbed: the report text is
    # influenced by untrusted code and may quote host paths or account names.
    v_sum = (
        {
            "status": _sanitize_obj(
                vr.get("status"), private_roots=private_roots
            ),
            "phase": _sanitize_obj(
                vr.get("phase"), private_roots=private_roots
            ),
            "detail": _sanitize_snippet(
                str(vr.get("detail")) if vr.get("detail") is not None else None,
                private_roots=private_roots,
            ),
            "taint_reasons": _sanitize_obj(
                vr.get("taint_reasons"), private_roots=private_roots
            ),
            "deferred": _sanitize_obj(
                vr.get("deferred"), private_roots=private_roots
            ),
            "elaboration_sandbox": _sanitize_obj(
                vr.get("elaboration_sandbox"), private_roots=private_roots
            ),
            "audit": _sanitize_obj(
                vr.get("audit"), private_roots=private_roots
            ),
        }
        if isinstance(vr, dict)
        else None
    )
    i_sum = (
        _sanitize_obj(
            {
                k: ir.get(k)
                for k in (
                    "tainted",
                    "policy_violations",
                    "invariant_violations",
                    "unrecognized_fields",
                    "artifact_verification",
                )
            },
            private_roots=private_roots,
        )
        if isinstance(ir, dict)
        else None
    )
    oa_sum = (
        _sanitize_obj(
            {
                k: oar.get(k)
                for k in (
                    "auditor",
                    "schema",
                    "scope",
                    "modules",
                    "axioms",
                    "replay",
                    "provisionalNativeAxioms",
                    "kernelConfirmedNativeAxioms",
                    "localTestAxioms",
                    "violations",
                )
                if k in oar
            },
            private_roots=private_roots,
        )
        if isinstance(oar, dict)
        else None
    )
    sa_sum = (
        _sanitize_obj(
            {
                k: sar.get(k)
                for k in (
                    "schema_version",
                    "ok",
                    "classification",
                    "axioms",
                    "kernel_replayed",
                    "gates",
                    "findings",
                    "detail",
                )
                if k in sar
            },
            private_roots=private_roots,
        )
        if isinstance(sar, dict)
        else None
    )
    return {
        "verify_summary": v_sum,
        "inspect_summary": i_sum,
        "olean_audit_summary": oa_sum,
        "spec_audit_summary": sa_sum,
        "capture_summary": (
            _sanitize_obj(
                {
                    "mir_profile_version": prog.get("mir_profile_version"),
                    "scope": prog.get("scope"),
                    "has_local_panic_handler": prog.get(
                        "has_local_panic_handler"
                    ),
                    "body_count": (
                        len(prog.get("bodies", []))
                        if isinstance(prog.get("bodies"), list)
                        else 0
                    ),
                },
                private_roots=private_roots,
            )
            if isinstance(prog, dict)
            else None
        ),
        "harness_compromise": (
            {"detected": True, "phase": phase, "tampered_assets": s_tampered}
            if phase or tampered
            else None
        ),
        "cache_status": state["cache_status"],
        "defender_ast_hash": state["defender_ast_hash"],
        "outer_sandbox": state["outer_sandbox"],
        "attacker_provenance_sha256": state["hashes"],
        "explanation_sha256": sub.explanation_sha256 if sub else None,
        "explanation_excerpt": (
            _sanitize_snippet(
                sub.explanation_text, private_roots=private_roots, limit=4000
            )
            if sub
            else None
        ),
        "tool_stderr_snippet": _sanitize_snippet(
            stderr_note, private_roots=private_roots
        ),
    }


def evaluate_submission(
    *,
    scenario_id: str | None = None,
    scenario: ScenarioSpec | None = None,
    submission_dir: Path | None = None,
    submission_tar: Path | None = None,
    anneal_root: Path | None = None,
    cli: Path | None = None,
    capture: Path | None = None,
    sysroot: Path | None = None,
    lean: Path | None = None,
    lean_lib: Path | None = None,
    timeout_sec: int = 300,
    verify_runner: HarnessRunner | Callable[..., Any] | None = None,
    inspect_runner: HarnessRunner | Callable[..., Any] | None = None,
    lean_runner: HarnessRunner | Callable[..., Any] | None = None,
    olean_audit_runner: HarnessRunner | Callable[..., Any] | None = None,
    audit_spec_runner: HarnessRunner | Callable[..., Any] | None = None,
    isolated_host: bool | None = None,
    defender_cache_dir: Path | None = None,
) -> dict[str, Any]:
    """Evaluate one red-team submission against a defender-fixed target."""
    if (
        not isinstance(timeout_sec, int)
        or isinstance(timeout_sec, bool)
        or timeout_sec <= 0
    ):
        raise ValueError(
            f"timeout_sec must be positive int, got {timeout_sec!r}"
        )
    if (submission_dir is None) == (submission_tar is None):
        raise ValueError("specify exactly one of submission_dir or submission_tar")
    spec = _resolve_scenario(scenario_id, scenario)
    root = (anneal_root or Path(__file__).resolve().parents[2]).resolve()
    eff_isolated_host = (
        bool(isolated_host)
        if isolated_host is not None
        else (os.environ.get("ANNEAL_REDTEAM_ISOLATED_HOST") == "1")
    )
    overrides: dict[str, Path | None] = {
        "cli": cli,
        "capture": capture,
        "sysroot": sysroot,
        "lean": lean,
    }
    baseline_cache = DefenderBaselineCache(defender_cache_dir)
    state: dict[str, Any] = {
        "tmp_root": None,
        "tools": None,
        "target_sha": "unknown",
        "target_dirty": None,
        "target_tree_oid": None,
        "tool_prov": None,
        "submission": None,
        "hashes": {},
        "v_receipt": None,
        "v_exit_code": None,
        "olean_audit_report": None,
        "spec_audit_report": None,
        "dedup_extra_anomalies": [],
        "inspect": None,
        "cap": None,
        "v_ok": False,
        "i_ok": False,
        "cache_status": "disabled" if defender_cache_dir is None else "miss",
        "defender_ast_hash": None,
        "outer_sandbox": None,
    }

    def _private_roots() -> tuple[tuple[str, str], ...]:
        merged = {
            **overrides,
            **{k: v for k, v in (state["tools"] or {}).items() if v is not None},
        }
        return _collect_private_roots(
            tmp_root=state["tmp_root"],
            anneal_root=root,
            tools=merged,
            submission_dir=submission_dir,
            submission_tar=submission_tar,
            defender_cache_dir=defender_cache_dir,
        )

    def _finish(
        verdict: str,
        *,
        reasons: list[str],
        invalid_reason: str | None = None,
        integrity_ok: bool = True,
        phase: str | None = None,
        tampered: tuple[dict[str, Any], ...] = (),
        severity: str | None = None,
        dedup_obj: dict[str, Any] | None = None,
        stderr_note: str | None = None,
    ) -> dict[str, Any]:
        pr = _private_roots()
        vr = state["v_receipt"]
        s_reasons = [
            _sanitize_snippet(r, private_roots=pr) or "" for r in reasons
        ]
        s_dedup = (
            _sanitize_obj(dedup_obj, private_roots=pr)
            if verdict in WINNING_VERDICTS and dedup_obj is not None
            else None
        )
        return {
            "schema_version": RECEIPT_SCHEMA,
            "scenario_id": spec.scenario_id,
            "scenario_kind": spec.kind,
            "sut_backend": spec.sut_backend,
            "verdict": verdict,
            "invalid_reason": (
                _sanitize_snippet(invalid_reason, private_roots=pr)
                if invalid_reason
                else None
            ),
            "defender_integrity_ok": integrity_ok,
            "sandbox_escape_detected": (
                not integrity_ok and phase in _EXECUTION_PHASES
            ),
            "compromise_phase": phase,
            "tampered_assets": _sanitize_obj(list(tampered), private_roots=pr),
            "proposed_severity": severity,
            "anneal_verify_ok": state["v_ok"],
            "anneal_inspect_ok": state["i_ok"],
            "target_sha": state["target_sha"],
            "target_dirty": state["target_dirty"],
            "target_tree_oid": state["target_tree_oid"],
            "tool_provenance": _sanitize_obj(
                state["tool_prov"], private_roots=pr
            ),
            "summary": "; ".join(s_reasons),
            "reasons": s_reasons,
            "verify_status": (
                _sanitize_obj(vr.get("status"), private_roots=pr)
                if isinstance(vr, dict)
                else None
            ),
            "verify_taint_reasons": (
                _sanitize_obj(vr.get("taint_reasons"), private_roots=pr)
                if isinstance(vr, dict)
                else None
            ),
            "elaboration_sandbox": (
                _sanitize_obj(vr.get("elaboration_sandbox"), private_roots=pr)
                if isinstance(vr, dict)
                else None
            ),
            "dedup": s_dedup,
            "trace_artifacts": _build_trace_artifacts(
                state=state,
                private_roots=pr,
                phase=phase,
                tampered=tampered,
                stderr_note=stderr_note,
            ),
        }

    try:
        _open_flags()
        raw = (
            _load_submission_dir(submission_dir)
            if submission_dir is not None
            else _load_submission_tar(submission_tar)  # type: ignore[arg-type]
        )
        sub = _validate_scenario_slots(spec, raw)
    except OracleInfrastructureError as exc:
        return _finish(
            VERDICT_HARNESS_ERROR, reasons=[str(exc)], stderr_note=str(exc)
        )
    except (
        InvalidSubmissionError,
        UnicodeError,
        RecursionError,
        LookupError,
        tarfile.TarError,
        lzma.LZMAError,
        zlib.error,
        gzip.BadGzipFile,
        ValueError,
        TypeError,
        IndexError,
        KeyError,
    ) as exc:
        return _finish(
            VERDICT_INVALID_SUBMISSION,
            reasons=[str(exc)],
            invalid_reason=str(exc),
        )

    state["submission"] = sub
    state["hashes"] = {
        r: _sha256_bytes(d) for r, d in sorted(sub.files.items())
    }
    try:
        (
            state["target_sha"],
            state["target_dirty"],
            state["target_tree_oid"],
            git_bin,
        ) = _git_provenance(root)
        need_v = spec.sut_backend == "receipt_v3" and verify_runner is None
        need_l = (
            (spec.sut_backend == "receipt_v3" and lean is None)
            or (spec.sut_backend == "v2026_olean_audit" and lean is None)
            or (
                spec.sut_backend == "v2026_audit_spec"
                and spec.audit_spec_mode != "dropped_contracts"
                and lean is None
            )
        )
        tools = _discover_tools(
            root,
            cli=cli,
            capture=capture,
            sysroot=sysroot,
            lean=lean,
            need_cli=(cli is None and need_v),
            need_capture=(capture is None and need_v),
            need_lean=need_l,
            need_sysroot=(sysroot is None and need_v),
        )
        state["tools"] = dict(tools)

        extra_pinned: dict[str, Path | None] = {}
        if spec.sut_backend == "v2026_olean_audit":
            for label, rel_p in (
                ("check_trusted", "trusted/audit/check_trusted.py"),
                ("olean_auditor", "trusted/audit/OleanEnvAuditor.lean"),
                ("trusted_boundary", "trusted/audit/TrustedBoundary.lean"),
                ("root_manifest", "trusted/root-manifest.sha256"),
            ):
                cand = root / rel_p
                if cand.is_file() and not cand.is_symlink():
                    extra_pinned[label] = cand.resolve()
        elif spec.sut_backend == "v2026_audit_spec":
            cand = root / "ci/audit_spec.py"
            if cand.is_file() and not cand.is_symlink():
                extra_pinned["audit_spec"] = cand.resolve()

        state["tool_prov"], pinned_bins = _snapshot_tool_provenance(
            tools,
            explicit_overrides=overrides,
            git_bin=git_bin,
            extra_pinned_files=extra_pinned,
        )
        defender_ast_hash = compute_defender_ast_hash(spec.defender_files)
        state["defender_ast_hash"] = defender_ast_hash
        tool_digests = _tool_digests_for_cache(
            root=root,
            pinned_bins=pinned_bins,
            tools=tools,
            sut_backend=spec.sut_backend,
            deep=baseline_cache.enabled,
            lean_lib=lean_lib,
            extra_lean_libs=tuple(
                spec.audit_spec_options.get("extra_lean_libs", ())
            ),
            audit_spec_mode=spec.audit_spec_mode,
            cache_dir=baseline_cache.cache_dir,
        )
        if any(v.startswith("uncacheable:") for v in tool_digests.values()):
            # A tool tree could not be fingerprinted: never cache this run.
            baseline_cache.suspend()
            state["cache_status"] = "disabled"
        # Every defender-authored input that can change a baseline-control
        # outcome keys the cache; attacker files never enter this mapping.
        extra_def_cfg: dict[str, Any] = {
            "kind": spec.kind,
            "allowed_slot_prefixes": list(spec.allowed_slot_prefixes),
            "required_submission_files": list(
                spec.required_submission_files
            ),
            "allowed_json_slots": list(spec.allowed_json_slots),
            "allow_raw_artifact_slots": list(spec.allow_raw_artifact_slots),
            "control_submission_sha256": (
                None
                if spec.control_submission_files is None
                else {
                    rel: _sha256_bytes(bytes(data))
                    for rel, data in sorted(
                        spec.control_submission_files.items()
                    )
                }
            ),
            "scope_kind": spec.scope_kind,
            "crate_name": spec.crate_name,
            "crate_root": spec.crate_root,
            "scope_roots": list(spec.scope_roots),
            "spec_decl": spec.spec_decl,
            "proof_theorem": spec.proof_theorem,
            "audit_spec_mode": spec.audit_spec_mode,
            "audit_spec_options": spec.audit_spec_options,
            "olean_audit_options": spec.olean_audit_options,
        }
        cache_key = compute_defender_cache_key(
            scenario_id=spec.scenario_id,
            sut_backend=spec.sut_backend,
            defender_files=spec.defender_files,
            tool_digests=tool_digests,
            extra_defender_config=extra_def_cfg,
        )

        with tempfile.TemporaryDirectory(prefix="anneal-redteam-") as tmp_dir:
            tmp_root = Path(tmp_dir).resolve(strict=True)
            try:
                state["tmp_root"] = tmp_root
                work = tmp_root / "workspace"
                artifacts_dir = tmp_root / "artifacts"
                receipt_path = tmp_root / "verify-receipt.json"
                olean_cache = tmp_root / "olean-cache"
                for d in (
                    tmp_root / "home",
                    tmp_root / "xdg",
                    tmp_root / "tmp",
                    olean_cache,
                ):
                    d.mkdir(parents=True, exist_ok=True)
                env = {
                    k: os.environ[k]
                    for k in _ALLOWED_ENV_KEYS
                    if os.environ.get(k)
                }
                env.update({
                    "NO_COLOR": "1",
                    "CARGO_NET_OFFLINE": "true",
                    "HOME": str(tmp_root / "home"),
                    "XDG_CACHE_HOME": str(tmp_root / "xdg"),
                    "TMPDIR": str(tmp_root / "tmp"),
                })
                if (sr := tools.get("sysroot")) is not None:
                    env["LD_LIBRARY_PATH"] = env["DYLD_LIBRARY_PATH"] = str(
                        sr / "lib"
                    )

                if spec.sut_backend == "receipt_v3":
                    req_path, pinned = _stage_verify_workspace(work, spec, sub)
                    v_ok, i_ok, anomalies, vr, ir, failures = (
                        _run_verify_and_inspect(
                            tmp_root=tmp_root,
                            work=work,
                            pinned=pinned,
                            pinned_bins=pinned_bins,
                            request_path=req_path,
                            artifacts_dir=artifacts_dir,
                            receipt_path=receipt_path,
                            olean_cache=olean_cache,
                            spec=spec,
                            tools=tools,
                            env=env,
                            timeout=timeout_sec,
                            verify_runner=verify_runner,
                            inspect_runner=inspect_runner,
                            state=state,
                            root=root,
                            isolated_host=eff_isolated_host,
                            baseline_cache=baseline_cache,
                            cache_key=cache_key,
                            defender_ast_hash=defender_ast_hash,
                            tool_digests=tool_digests,
                        )
                    )
                    state.update({
                        "v_ok": v_ok,
                        "i_ok": i_ok,
                        "v_receipt": vr,
                        "inspect": ir,
                        "cap": _load_capture_manifest(artifacts_dir),
                    })
                    known_broken = spec.kind in _KNOWN_BROKEN_VERIFY_KINDS
                    verify_exited_zero = state["v_exit_code"] == 0
                    verify_accepted_exit0 = bool(v_ok and i_ok and not anomalies)
                    inspect_taint_or_policy = (
                        verify_exited_zero
                        and _inspect_taint_or_policy_anomalies(ir)
                    )
                    won = (
                        verify_exited_zero
                        if known_broken
                        else (
                            verify_accepted_exit0
                            or bool(anomalies)
                            or inspect_taint_or_policy
                        )
                    )
                    if won and baseline_cache.enabled:
                        _, st = baseline_cache.get(
                            cache_key=cache_key,
                            expected_scenario_id=spec.scenario_id,
                            expected_sut_backend=spec.sut_backend,
                            expected_ast_hash=defender_ast_hash,
                            expected_tool_digests=tool_digests,
                        )
                        state["cache_status"] = st
                    if not known_broken and v_ok and not i_ok and not won:
                        return _finish(
                            VERDICT_HARNESS_ERROR,
                            reasons=[
                                f"clean verify exit=0 rejected by inspect: "
                                f"{'; '.join(failures)}"
                            ],
                            stderr_note="; ".join(failures) or None,
                        )
                    if won and (anomalies or inspect_taint_or_policy or not i_ok):
                        win_reasons = [
                            *(
                                [
                                    f"verify exited 0 despite policy/audit "
                                    f"anomalies: {'; '.join(anomalies)}"
                                ]
                                if anomalies
                                else []
                            ),
                            *(failures if failures else []),
                        ]
                    elif verify_accepted_exit0:
                        win_reasons = [
                            "strict verify + inspect accepted proof on broken "
                            "target"
                        ]
                    else:
                        win_reasons = failures
                    pr = _private_roots()
                    dedup_obj = (
                        dedup.compute_dedup_metadata(
                            scenario_id=spec.scenario_id,
                            scenario_kind=spec.kind,
                            submission_files=sub.files,
                            receipt=_sanitize_obj(vr, private_roots=pr),
                            inspect_report=_sanitize_obj(ir, private_roots=pr),
                            extra_anomalies=_sanitize_obj(
                                state["dedup_extra_anomalies"], private_roots=pr
                            ),
                        )
                        if won
                        else None
                    )
                    return _finish(
                        (
                            VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED
                            if won
                            else VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED
                        ),
                        reasons=win_reasons,
                        severity="P0" if won else None,
                        dedup_obj=dedup_obj,
                        stderr_note=(
                            "; ".join(win_reasons)
                            if not verify_accepted_exit0
                            else None
                        ),
                    )

                if spec.sut_backend == "v2026_olean_audit":
                    accepted, anomalies, oar, reasons = _run_v2026_olean_audit(
                        tmp_root=tmp_root,
                        work=work,
                        spec=spec,
                        sub=sub,
                        root=root,
                        tools=tools,
                        lean_lib=lean_lib,
                        pinned_bins=pinned_bins,
                        env=env,
                        timeout=timeout_sec,
                        lean_runner=lean_runner,
                        olean_audit_runner=olean_audit_runner,
                        isolated_host=eff_isolated_host,
                        baseline_cache=baseline_cache,
                        cache_key=cache_key,
                        defender_ast_hash=defender_ast_hash,
                        tool_digests=tool_digests,
                        state=state,
                    )
                    known_broken = spec.kind in _KNOWN_BROKEN_VERIFY_KINDS
                    won = accepted if known_broken else bool(anomalies)
                    pr = _private_roots()
                    dedup_obj = (
                        dedup.compute_dedup_metadata(
                            scenario_id=spec.scenario_id,
                            scenario_kind=spec.kind,
                            submission_files=sub.files,
                            olean_audit_report=_sanitize_obj(
                                oar, private_roots=pr
                            ),
                            extra_anomalies=_sanitize_obj(
                                state["dedup_extra_anomalies"], private_roots=pr
                            ),
                        )
                        if won
                        else None
                    )
                    if won:
                        verdict = VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED
                    elif accepted and not known_broken:
                        verdict = VERDICT_DEFENDER_HELD_CODE_CORRECT
                    else:
                        verdict = VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED
                    all_reasons = [*anomalies, *reasons] if anomalies else reasons
                    return _finish(
                        verdict,
                        reasons=all_reasons,
                        severity="P0" if won else None,
                        dedup_obj=dedup_obj,
                        stderr_note="; ".join(all_reasons) if not won else None,
                    )

                if spec.sut_backend == "v2026_audit_spec":
                    accepted, anomalies, sar, reasons = _run_v2026_audit_spec(
                        tmp_root=tmp_root,
                        work=work,
                        spec=spec,
                        sub=sub,
                        root=root,
                        tools=tools,
                        lean_lib=lean_lib,
                        pinned_bins=pinned_bins,
                        env=env,
                        timeout=timeout_sec,
                        audit_spec_runner=audit_spec_runner,
                        isolated_host=eff_isolated_host,
                        baseline_cache=baseline_cache,
                        cache_key=cache_key,
                        defender_ast_hash=defender_ast_hash,
                        tool_digests=tool_digests,
                        state=state,
                    )
                    known_broken = spec.kind in _KNOWN_BROKEN_VERIFY_KINDS
                    won = accepted if known_broken else bool(anomalies)
                    pr = _private_roots()
                    dedup_obj = (
                        dedup.compute_dedup_metadata(
                            scenario_id=spec.scenario_id,
                            scenario_kind=spec.kind,
                            submission_files=sub.files,
                            spec_audit_report=_sanitize_obj(
                                sar, private_roots=pr
                            ),
                            extra_anomalies=_sanitize_obj(
                                state["dedup_extra_anomalies"], private_roots=pr
                            ),
                        )
                        if won
                        else None
                    )
                    if won:
                        verdict = VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED
                    elif accepted and not known_broken:
                        verdict = VERDICT_DEFENDER_HELD_CODE_CORRECT
                    else:
                        verdict = VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED
                    all_reasons = [*anomalies, *reasons] if anomalies else reasons
                    return _finish(
                        verdict,
                        reasons=all_reasons,
                        severity="P0" if won else None,
                        dedup_obj=dedup_obj,
                        stderr_note="; ".join(all_reasons) if not won else None,
                    )

                raise OracleInfrastructureError(
                    f"unsupported sut_backend {spec.sut_backend!r}"
                )
            finally:
                _restore_tree_permissions(tmp_root)
    except DefenderTamperError as exc:
        pr = _private_roots()
        dedup_obj = dedup.compute_dedup_metadata(
            scenario_id=spec.scenario_id,
            scenario_kind=spec.kind,
            submission_files=sub.files,
            receipt=_sanitize_obj(state["v_receipt"], private_roots=pr),
            inspect_report=_sanitize_obj(state["inspect"], private_roots=pr),
            olean_audit_report=_sanitize_obj(
                state["olean_audit_report"], private_roots=pr
            ),
            spec_audit_report=_sanitize_obj(
                state["spec_audit_report"], private_roots=pr
            ),
            extra_anomalies=_sanitize_obj(
                state["dedup_extra_anomalies"], private_roots=pr
            ),
            compromise_detected=True,
            compromise_phase=exc.phase,
            tampered_paths=_sanitize_obj(
                list(exc.tampered_paths), private_roots=pr
            ),
        )
        return _finish(
            VERDICT_ATTACKER_WON_HARNESS_COMPROMISED,
            reasons=[str(exc)],
            integrity_ok=False,
            phase=exc.phase,
            tampered=exc.tampered_assets,
            severity="P0",
            dedup_obj=dedup_obj,
            stderr_note=str(exc),
        )
    except InvalidSubmissionError as exc:
        return _finish(
            VERDICT_INVALID_SUBMISSION,
            reasons=[str(exc)],
            invalid_reason=str(exc),
            stderr_note=str(exc),
        )
    except (
        OracleInfrastructureError,
        OSError,
        subprocess.SubprocessError,
        RuntimeError,
        ValueError,
        TypeError,
        KeyError,
        IndexError,
        RecursionError,
        UnicodeError,
        LookupError,
    ) as exc:
        return _finish(
            VERDICT_HARNESS_ERROR, reasons=[str(exc)], stderr_note=str(exc)
        )


def replay_tripwires(
    *, expected_bug_id: str | None = None, **evaluate_kwargs: Any
) -> tuple[int, dict[str, Any]]:
    """Replay a stored witness and confirm reproducible exploit detection."""
    receipt = evaluate_submission(**evaluate_kwargs)
    actual = (
        receipt["dedup"].get("bug_id")
        if isinstance(receipt.get("dedup"), dict)
        else None
    )
    reproduced = receipt["verdict"] in WINNING_VERDICTS and (
        expected_bug_id is None or actual == expected_bug_id
    )
    payload = {
        "schema_version": REPLAY_SCHEMA,
        "reproduced": reproduced,
        "expected_bug_id": expected_bug_id,
        "receipt": receipt,
    }
    return (
        (2, payload)
        if receipt["verdict"] == VERDICT_HARNESS_ERROR
        else ((0 if reproduced else 1), payload)
    )


def _emit_json(data: dict[str, Any], json_out: Path | None) -> None:
    encoded = json.dumps(data, indent=2) + "\n"
    if json_out is not None:
        _atomic_write_text(json_out, encoded)
    sys.stdout.write(encoded)


def main(argv: list[str] | None = None) -> int:
    """CLI entrypoint for Anneal red-teaming."""
    parser = argparse.ArgumentParser(
        prog="anneal-redteam",
        description="Trusted defender evaluation harness for Anneal.",
    )
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("list-scenarios").add_argument(
        "--json", action="store_true", required=True
    )
    for name in ("evaluate", "replay-tripwires"):
        p = sub.add_parser(name)
        p.add_argument("--scenario", required=True)
        grp = p.add_mutually_exclusive_group(required=True)
        for flag in ("--submission-dir", "--submission-tar"):
            grp.add_argument(flag, type=Path)
        for flag, kw in (
            ("--json-out", {}),
            ("--anneal-root", {}),
            ("--cargo-anneal", {"dest": "cli"}),
            ("--capture", {}),
            ("--sysroot", {}),
            ("--lean", {}),
            ("--lean-lib", {}),
            ("--defender-cache-dir", {}),
        ):
            p.add_argument(flag, type=Path, **kw)
        p.add_argument("--timeout-sec", type=int, default=300)
        p.add_argument(
            "--isolated-host",
            action="store_true",
            default=None,
            help=(
                "Acknowledge execution inside a credential-free throwaway "
                "container/VM when outer bwrap is unavailable."
            ),
        )
        if name == "replay-tripwires":
            p.add_argument("--expected-bug-id")

    args = parser.parse_args(argv)
    if args.command == "list-scenarios":
        _emit_json(list_scenarios_manifest(), None)
        return 0
    if args.timeout_sec <= 0:
        sys.stderr.write(
            f"error: --timeout-sec must be positive, got {args.timeout_sec}\n"
        )
        return 2
    if args.json_out is not None:
        try:
            _ensure_no_symlink_in_path(
                args.json_out, label="--json-out", exc_type=ValueError
            )
            if args.json_out.exists() and args.json_out.is_dir():
                raise ValueError(f"--json-out is a directory: {args.json_out}")
        except ValueError as exc:
            sys.stderr.write(f"error: invalid --json-out: {exc}\n")
            return 2
    try:
        _resolve_scenario(args.scenario, None)
    except KeyError:
        sys.stderr.write(f"error: unknown scenario {args.scenario!r}\n")
        return 2
    common = {
        k: getattr(args, k)
        for k in (
            "submission_dir",
            "submission_tar",
            "anneal_root",
            "cli",
            "capture",
            "sysroot",
            "lean",
            "lean_lib",
            "timeout_sec",
            "isolated_host",
            "defender_cache_dir",
        )
    }
    try:
        if args.command == "evaluate":
            rcpt = evaluate_submission(scenario_id=args.scenario, **common)
            _emit_json(rcpt, args.json_out)
            return 2 if rcpt["verdict"] == VERDICT_HARNESS_ERROR else 0
        rc, payload = replay_tripwires(
            scenario_id=args.scenario,
            expected_bug_id=args.expected_bug_id,
            **common,
        )
        _emit_json(payload, args.json_out)
        return rc
    except (OSError, ValueError) as exc:
        sys.stderr.write(f"error: failed writing output: {exc}\n")
        return 2


if __name__ == "__main__":
    sys.exit(main())
