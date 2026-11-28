#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.
"""Zero-copy read-only `.olean` snapshot builder, verifier, and overlay consumer CLI."""

from __future__ import annotations

import argparse
from contextlib import contextmanager
import hashlib
import json
import os
import pathlib
import shutil
import stat
import subprocess
import sys
import tempfile
import time
from typing import Any, Iterator

try:
    import fcntl
except ImportError:  # pragma: no cover
    fcntl = None  # type: ignore[assignment]

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import build_lean_dag  # noqa: E402
import verify_quorum  # noqa: E402

SNAPSHOT_SCHEMA = "anneal-olean-snapshot/1"
REPORT_SCHEMA = "anneal-build-with-snapshot/1"
DEFAULT_GIT_SUBDIRS: tuple[str, ...] = (
    "anneal/trusted/lean",
    "anneal/theory",
    "anneal/trusted/correspondence",
    "anneal/correspondence",
)
ARTIFACT_SUFFIXES: tuple[str, ...] = (
    ".olean",
    ".olean.server",
    ".olean.private",
)


@contextmanager
def file_lock(lock_path: pathlib.Path) -> Iterator[None]:
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    with lock_path.open("a+", encoding="utf-8") as handle:
        if fcntl is not None:
            fcntl.flock(handle.fileno(), fcntl.LOCK_EX)
        try:
            yield
        finally:
            if fcntl is not None:
                fcntl.flock(handle.fileno(), fcntl.LOCK_UN)


def default_snapshot_store() -> pathlib.Path:
    env_store = os.environ.get("ANNEAL_SNAPSHOT_STORE")
    if env_store:
        return pathlib.Path(env_store).expanduser().resolve()
    return (pathlib.Path.home() / ".cache" / "anneal" / "snapshots").resolve()


def make_tree_writable(root: pathlib.Path) -> None:
    """Restores owner write bits across `root` prior to deletion or test teardown."""
    if not root.exists():
        return
    if root.is_dir() and not root.is_symlink():
        root.chmod(stat.S_IMODE(root.stat().st_mode) | stat.S_IWUSR | stat.S_IXUSR)
        for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
            dp = pathlib.Path(dirpath)
            dp.chmod(stat.S_IMODE(dp.stat().st_mode) | stat.S_IWUSR | stat.S_IXUSR)
            for fn in filenames:
                fp = dp / fn
                if not fp.is_symlink():
                    fp.chmod(stat.S_IMODE(fp.stat().st_mode) | stat.S_IWUSR)
            for dn in dirnames:
                cp = dp / dn
                if not cp.is_symlink():
                    cp.chmod(stat.S_IMODE(cp.stat().st_mode) | stat.S_IWUSR | stat.S_IXUSR)
    elif not root.is_symlink():
        root.chmod(stat.S_IMODE(root.stat().st_mode) | stat.S_IWUSR)


def seal_tree_readonly(root: pathlib.Path) -> None:
    """Seals files (`0444`) and directories (`0555`) bottom-up to prevent mutation."""
    for dirpath, _, filenames in os.walk(root, topdown=False, followlinks=False):
        dp = pathlib.Path(dirpath)
        for fn in filenames:
            fp = dp / fn
            if not fp.is_symlink():
                fp.chmod(0o444)
        dp.chmod(0o555)


def is_artifact_file(path: pathlib.Path) -> bool:
    name = path.name
    return any(name.endswith(sfx) for sfx in ARTIFACT_SUFFIXES)


def collect_snapshot_artifacts(snap_dir: pathlib.Path) -> dict[str, dict[str, Any]]:
    artifacts: dict[str, dict[str, Any]] = {}
    for dirpath, dirnames, filenames in os.walk(snap_dir, followlinks=False):
        dirnames.sort()
        dp = pathlib.Path(dirpath)
        for fn in sorted(filenames):
            fp = dp / fn
            if is_artifact_file(fp):
                rel = fp.relative_to(snap_dir).as_posix()
                artifacts[rel] = {
                    "size": fp.stat().st_size,
                    "sha256": build_lean_dag.sha256_file(fp),
                }
    return artifacts


def verify_snapshot_dir(
    snap_dir: pathlib.Path,
    *,
    expected_toolchain_fingerprint: str | None = None,
    require_readonly: bool = True,
) -> dict[str, Any]:
    """Verifies manifest integrity, `.dag_cache.json` parity, SHA-256s, and read-only modes."""
    resolved = snap_dir.resolve()
    errors: list[str] = []
    if not resolved.is_dir():
        return {
            "valid": False,
            "snapshot_dir": str(resolved),
            "errors": [f"Snapshot directory does not exist: {resolved}"],
        }

    manifest_path = resolved / "snapshot_manifest.json"
    cache_path = resolved / ".dag_cache.json"
    if not manifest_path.is_file():
        errors.append(f"Missing `snapshot_manifest.json` in {resolved}")
    if not cache_path.is_file():
        errors.append(f"Missing `.dag_cache.json` in {resolved}")
    if errors:
        return {"valid": False, "snapshot_dir": str(resolved), "errors": errors}

    try:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        dag_cache = json.loads(cache_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        return {
            "valid": False,
            "snapshot_dir": str(resolved),
            "errors": [f"Failed to parse snapshot metadata: {exc}"],
        }

    if manifest.get("schema") != SNAPSHOT_SCHEMA:
        errors.append(f"Unexpected snapshot schema: {manifest.get('schema')!r}")

    if expected_toolchain_fingerprint and manifest.get("toolchain_fingerprint") != expected_toolchain_fingerprint:
        errors.append(
            "Toolchain fingerprint mismatch: "
            f"snapshot={manifest.get('toolchain_fingerprint')} vs expected={expected_toolchain_fingerprint}"
        )

    if manifest.get("merkle_keys") != dag_cache:
        errors.append("`snapshot_manifest.json` `merkle_keys` disagrees with `.dag_cache.json`")

    if require_readonly:
        root_mode = stat.S_IMODE(resolved.stat().st_mode)
        if root_mode & 0o222:
            errors.append(f"Snapshot root directory is writable (mode {oct(root_mode)}): {resolved}")

    recorded_artifacts: dict[str, Any] = manifest.get("artifacts", {})
    if not isinstance(recorded_artifacts, dict):
        errors.append("Invalid `artifacts` map in `snapshot_manifest.json`")
        recorded_artifacts = {}

    actual_files: set[str] = set()
    total_bytes = 0
    for dirpath, dirnames, filenames in os.walk(resolved, followlinks=False):
        dp = pathlib.Path(dirpath)
        for dn in dirnames:
            cp = dp / dn
            if cp.is_symlink():
                errors.append(f"Forbidden symlink directory in snapshot: {cp.relative_to(resolved)}")
        for fn in filenames:
            fp = dp / fn
            rel = fp.relative_to(resolved).as_posix()
            if fp.is_symlink():
                errors.append(f"Forbidden symlink file in snapshot: {rel}")
                continue
            if require_readonly:
                fmode = stat.S_IMODE(fp.stat().st_mode)
                if fmode & 0o222:
                    errors.append(f"Writable file inside sealed snapshot ({oct(fmode)}): {rel}")
            if is_artifact_file(fp):
                actual_files.add(rel)

    for rel, meta in sorted(recorded_artifacts.items()):
        fp = resolved / rel
        if not fp.is_file():
            errors.append(f"Missing snapshot artifact: {rel}")
            continue
        sz = fp.stat().st_size
        total_bytes += sz
        if sz != meta.get("size"):
            errors.append(f"Artifact byte-size mismatch on {rel}: expected {meta.get('size')}, got {sz}")
            continue
        actual_sha = build_lean_dag.sha256_file(fp)
        if actual_sha != meta.get("sha256"):
            errors.append(
                f"Artifact SHA-256 mismatch on {rel}: expected {meta.get('sha256')}, got {actual_sha}"
            )

    extra_artifacts = sorted(actual_files - set(recorded_artifacts.keys()))
    for extra in extra_artifacts:
        errors.append(f"Unindexed `.olean` artifact in snapshot: {extra}")

    return {
        "valid": len(errors) == 0,
        "snapshot_dir": str(resolved),
        "tree_sha16": manifest.get("tree_sha16"),
        "toolchain_tag": manifest.get("toolchain_tag"),
        "module_count": len(manifest.get("merkle_keys", {})),
        "artifact_count": len(recorded_artifacts),
        "total_bytes": total_bytes,
        "errors": errors,
    }


def discover_modules_under_roots(roots: list[tuple[str, pathlib.Path]]) -> list[str]:
    """Discovers all `.lean` module names across `roots` without copying sources."""
    discovered: set[str] = set()
    seen_dirs: set[pathlib.Path] = set()
    for prefix, root_dir in roots:
        r_res = root_dir.resolve()
        if not r_res.is_dir() or (prefix, r_res) in seen_dirs:  # type: ignore[comparison-overlap]
            continue
        for dirpath, dirnames, filenames in os.walk(r_res, followlinks=False):
            dirnames[:] = sorted(
                d for d in dirnames if d not in {".git", ".lake", "__pycache__"}
            )
            dp = pathlib.Path(dirpath)
            for fn in sorted(filenames):
                if not fn.endswith(".lean"):
                    continue
                fp = dp / fn
                if fp.is_symlink():
                    continue
                mod = ".".join(fp.relative_to(r_res).with_suffix("").parts)
                if prefix:
                    matches = (
                        mod == prefix
                        or mod.startswith(prefix + ".")
                        or (prefix == "Anneal.MirCorrespondence" and mod.startswith(prefix))
                    )
                    if not matches:
                        continue
                resolved = build_lean_dag.find_module_source(mod, roots)
                if resolved is not None and resolved[0] == fp.resolve():
                    discovered.add(mod)
    return sorted(discovered)


def compute_roots_tree_sha16(
    roots: list[tuple[str, pathlib.Path]],
    base_targets: list[str],
    *,
    strict_warnings: bool,
) -> str:
    h = hashlib.sha256()
    h.update(b"anneal-olean-snapshot-tree-v1\0")
    h.update((b"strict=1\0" if strict_warnings else b"strict=0\0"))
    for t in sorted(base_targets):
        h.update(f"target:{t}\0".encode("utf-8"))
    seen_files: set[tuple[str, str]] = set()
    for prefix, root_dir in roots:
        r_res = root_dir.resolve()
        if not r_res.is_dir():
            continue
        for dirpath, dirnames, filenames in os.walk(r_res, followlinks=False):
            dirnames[:] = sorted(
                d for d in dirnames if d not in {".git", ".lake", "__pycache__"}
            )
            dp = pathlib.Path(dirpath)
            for fn in sorted(filenames):
                if not fn.endswith(".lean"):
                    continue
                fp = dp / fn
                if fp.is_symlink():
                    continue
                rel = fp.relative_to(r_res).as_posix()
                entry_id = (prefix, rel)
                if entry_id in seen_files:
                    continue
                seen_files.add(entry_id)
                h.update(f"{prefix}:{rel}:{build_lean_dag.sha256_file(fp)}\0".encode("utf-8"))
    return h.hexdigest()[:16]


def compute_git_tree_sha16(
    repo: pathlib.Path,
    rev: str,
    subdirs: list[str],
    base_targets: list[str],
    *,
    strict_warnings: bool,
) -> tuple[str, list[str]]:
    proc = subprocess.run(
        ["git", "-C", str(repo.resolve()), "ls-tree", "-r", rev, "--", *subdirs],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"`git ls-tree` failed in {repo} ({rev}): {proc.stderr.strip()}")
    lean_lines = sorted(
        ln.strip() for ln in proc.stdout.splitlines() if ln.strip().endswith(".lean")
    )
    if not lean_lines:
        raise RuntimeError(
            f"No `.lean` files found in `{repo}` at `{rev}` under subdirs {subdirs}"
        )
    present_subdirs = sorted(
        {
            sd
            for sd in subdirs
            if any(
                ln.split("\t", 1)[-1] == sd or ln.split("\t", 1)[-1].startswith(sd.rstrip("/") + "/")
                for ln in lean_lines
            )
        }
    )
    h = hashlib.sha256()
    h.update(b"anneal-olean-snapshot-git-v1\0")
    h.update((b"strict=1\0" if strict_warnings else b"strict=0\0"))
    for t in sorted(base_targets):
        h.update(f"target:{t}\0".encode("utf-8"))
    for ln in lean_lines:
        h.update(ln.encode("utf-8") + b"\0")
    return h.hexdigest()[:16], present_subdirs


def toolchain_tag_for(lean_bin: pathlib.Path, tc_fingerprint: str) -> str:
    proc = subprocess.run(
        [str(lean_bin), "--version"],
        capture_output=True,
        text=True,
        check=False,
    )
    ver_slug = "lean4"
    if proc.returncode == 0 and proc.stdout:
        first = proc.stdout.splitlines()[0]
        for tok in first.replace("(", " ").replace(")", " ").replace(",", " ").split():
            if tok and tok[0].isdigit() and "." in tok:
                ver_slug = "v" + tok.replace(".", "_")
                break
    return f"{ver_slug}-{tc_fingerprint[:8]}"


def prune_lru_snapshots(store_dir: pathlib.Path, keep_trees: int, active_tree: str) -> list[str]:
    if keep_trees <= 0 or not store_dir.is_dir():
        return []
    tree_dirs: list[tuple[float, pathlib.Path]] = []
    for child in store_dir.iterdir():
        if not child.is_dir() or child.is_symlink() or child.name.startswith("."):
            continue
        stamp_file = child / ".last_used"
        mtime = stamp_file.stat().st_mtime if stamp_file.is_file() else child.stat().st_mtime
        tree_dirs.append((mtime, child))
    tree_dirs.sort(key=lambda item: item[0], reverse=True)
    evicted: list[str] = []
    kept = 0
    for _, td in tree_dirs:
        if td.name == active_tree:
            kept += 1
            continue
        if kept < keep_trees:
            kept += 1
            continue
        make_tree_writable(td)
        shutil.rmtree(td)
        evicted.append(td.name)
    return evicted


def touch_tree_lru(tree_dir: pathlib.Path) -> None:
    tree_dir.mkdir(parents=True, exist_ok=True)
    stamp = tree_dir / ".last_used"
    if stamp.exists():
        make_tree_writable(stamp)
    stamp.write_text(f"{time.time():.3f}\n", encoding="utf-8")


def materialize_snapshot_for_toolchain(
    *,
    store_dir: pathlib.Path,
    tree_sha16: str,
    lean_bin: pathlib.Path,
    sysroot: pathlib.Path,
    local_roots: list[tuple[str, pathlib.Path]] | None,
    git_source: tuple[pathlib.Path, str, list[str]] | None,
    explicit_base_targets: list[str],
    jobs: int,
    memory_mb: int,
    strict_warnings: bool,
    disable_wrapper: bool,
    verify_after: bool,
    keep_snapshots: int,
) -> dict[str, Any]:
    tc_fp = build_lean_dag.compute_toolchain_fingerprint(lean_bin, sysroot)
    tc_tag = toolchain_tag_for(lean_bin, tc_fp)
    tree_parent = store_dir / tree_sha16
    snap_dir = tree_parent / tc_tag
    lock_path = store_dir / f".lock-{tree_sha16}-{tc_tag}.lock"

    t0 = time.monotonic()
    snapshot_hit = False
    with file_lock(lock_path):
        if (snap_dir / "snapshot_manifest.json").is_file():
            chk = verify_snapshot_dir(
                snap_dir,
                expected_toolchain_fingerprint=tc_fp,
                require_readonly=True,
            )
            if chk["valid"]:
                snapshot_hit = True
            else:
                make_tree_writable(snap_dir)
                shutil.rmtree(snap_dir)

        if not snapshot_hit:
            tree_parent.mkdir(parents=True, exist_ok=True)
            staging_dir = pathlib.Path(
                tempfile.mkdtemp(prefix=f".stage-{tc_tag}-", dir=str(tree_parent))
            )
            try:
                with tempfile.TemporaryDirectory(prefix="workbench-snap-src-") as tmp_src:
                    if git_source is not None:
                        repo, rev, subdirs = git_source
                        extract_root = pathlib.Path(tmp_src) / "archive"
                        extract_root.mkdir(parents=True, exist_ok=True)
                        arc = subprocess.Popen(
                            ["git", "-C", str(repo.resolve()), "archive", rev, "--", *subdirs],
                            stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE,
                        )
                        untar = subprocess.run(
                            ["tar", "-x", "-C", str(extract_root)],
                            stdin=arc.stdout,
                            capture_output=True,
                            check=False,
                        )
                        if arc.stdout is not None:
                            arc.stdout.close()
                        arc_err = (arc.stderr.read().decode("utf-8", errors="replace") if arc.stderr else "")
                        arc_rc = arc.wait()
                        if arc_rc != 0 or untar.returncode != 0:
                            raise RuntimeError(
                                f"`git archive` extraction failed ({arc_rc}/{untar.returncode}): "
                                f"{arc_err} {untar.stderr.decode('utf-8', errors='replace')}"
                            )
                        anneal_sub = extract_root / "anneal"
                        roots = build_lean_dag.parse_root_specs(
                            anneal_sub if anneal_sub.is_dir() else None,
                            ([] if anneal_sub.is_dir() else [str(extract_root)]),
                        )
                    else:
                        assert local_roots is not None
                        roots = local_roots

                    targets = (
                        list(explicit_base_targets)
                        if explicit_base_targets
                        else discover_modules_under_roots(roots)
                    )
                    if not targets:
                        raise RuntimeError("No base `.lean` modules discovered for snapshot.")

                    dag_res = build_lean_dag.build_dag(
                        targets=targets,
                        roots=roots,
                        out_dir=staging_dir,
                        extra_lean_paths=[],
                        lean_bin=lean_bin,
                        sysroot=sysroot,
                        jobs=jobs,
                        memory_mb=memory_mb,
                        strict_warnings=strict_warnings,
                        disable_wrapper=disable_wrapper,
                        quiet=True,
                    )
                    if not dag_res["clean"]:
                        raise RuntimeError(
                            f"Snapshot base build failed: {json.dumps(dag_res['failed'], indent=2)}"
                        )

                artifacts = collect_snapshot_artifacts(staging_dir)
                manifest = {
                    "schema": SNAPSHOT_SCHEMA,
                    "tree_sha16": tree_sha16,
                    "toolchain_tag": tc_tag,
                    "toolchain_fingerprint": tc_fp,
                    "strict_warnings": strict_warnings,
                    "merkle_keys": build_lean_dag.load_dag_cache(staging_dir),
                    "artifacts": artifacts,
                }
                (staging_dir / "snapshot_manifest.json").write_text(
                    json.dumps(manifest, indent=2) + "\n", encoding="utf-8"
                )
                seal_tree_readonly(staging_dir)
                if snap_dir.exists():
                    make_tree_writable(snap_dir)
                    shutil.rmtree(snap_dir)
                os.replace(staging_dir, snap_dir)
            except BaseException:
                if staging_dir.exists():
                    make_tree_writable(staging_dir)
                    shutil.rmtree(staging_dir, ignore_errors=True)
                raise

        touch_tree_lru(tree_parent)
        evicted = prune_lru_snapshots(store_dir, keep_snapshots, tree_sha16)

    verification = (
        verify_snapshot_dir(
            snap_dir,
            expected_toolchain_fingerprint=tc_fp,
            require_readonly=True,
        )
        if verify_after
        else None
    )
    manifest_data = json.loads((snap_dir / "snapshot_manifest.json").read_text(encoding="utf-8"))
    snap_bytes = sum(a.get("size", 0) for a in manifest_data.get("artifacts", {}).values())
    return {
        "toolchain_tag": tc_tag,
        "toolchain_fingerprint": tc_fp,
        "lean_bin": str(lean_bin),
        "sysroot": str(sysroot),
        "snapshot_dir": str(snap_dir),
        "snapshot_hit": snapshot_hit,
        "snapshot_module_count": len(manifest_data.get("merkle_keys", {})),
        "snapshot_artifact_count": len(manifest_data.get("artifacts", {})),
        "snapshot_bytes": snap_bytes,
        "evicted_trees": evicted,
        "verification": verification,
        "snapshot_elapsed_sec": round(time.monotonic() - t0, 3),
    }


def materialize_link_farm(
    link_farm_dir: pathlib.Path,
    layer_dirs: list[pathlib.Path],
) -> int:
    """Creates a zero-copy symlink view layering `layer_dirs` (first wins) without copying `.olean`s."""
    resolved_farm = link_farm_dir.resolve()
    if resolved_farm.exists():
        make_tree_writable(resolved_farm)
        shutil.rmtree(resolved_farm)
    resolved_farm.mkdir(parents=True, exist_ok=True)
    linked = 0
    for layer in layer_dirs:
        layer_res = layer.resolve()
        if not layer_res.is_dir():
            continue
        for dirpath, dirnames, filenames in os.walk(layer_res, followlinks=False):
            dirnames.sort()
            dp = pathlib.Path(dirpath)
            for fn in sorted(filenames):
                src_fp = dp / fn
                if not is_artifact_file(src_fp):
                    continue
                rel = src_fp.relative_to(layer_res)
                dst_fp = resolved_farm / rel
                if dst_fp.exists() or dst_fp.is_symlink():
                    continue
                dst_fp.parent.mkdir(parents=True, exist_ok=True)
                dst_fp.symlink_to(src_fp)
                linked += 1
    return linked


def run_snapshot_workflow(
    *,
    snapshot_dir_explicit: pathlib.Path | None,
    snapshot_store: pathlib.Path,
    anneal_dir: pathlib.Path | None,
    base_roots_raw: list[str],
    base_targets: list[str],
    git_repo: pathlib.Path | None,
    git_rev: str,
    git_subdirs: list[str],
    overlay_roots_raw: list[str],
    overlay_targets: list[str],
    out_dir: pathlib.Path | None,
    link_farm_dir: pathlib.Path | None,
    lean_bin_explicit: str | None,
    dual_toolchain: bool,
    tc_434_arg: str | None,
    tc_435_arg: str | None,
    jobs: int,
    memory_mb: int,
    strict_warnings: bool,
    verify_snapshot: bool,
    keep_snapshots: int,
    disable_wrapper: bool,
    quiet: bool,
) -> tuple[int, dict[str, Any]]:
    t0 = time.monotonic()
    toolchains: list[tuple[str, pathlib.Path, pathlib.Path]] = []
    if dual_toolchain:
        tc434 = verify_quorum.resolve_tc_434(tc_434_arg)
        if tc434 is None:
            raise FileNotFoundError("Could not locate Lean v4.34.1 toolchain for `--dual-toolchain`.")
        lb434, sys434 = build_lean_dag.resolve_lean_toolchain(str(tc434 / "bin" / "lean"))
        tc435 = verify_quorum.resolve_tc_435(tc_435_arg)
        lb435, sys435 = build_lean_dag.resolve_lean_toolchain(str(tc435 / "bin" / "lean"))
        toolchains.append(("v434", lb434, sys434))
        toolchains.append(("v435", lb435, sys435))
    else:
        lb, sysr = build_lean_dag.resolve_lean_toolchain(lean_bin_explicit)
        toolchains.append(("default", lb, sysr))

    local_base_roots = (
        build_lean_dag.parse_root_specs(anneal_dir, base_roots_raw)
        if (anneal_dir is not None or base_roots_raw)
        else None
    )

    if snapshot_dir_explicit is not None:
        if dual_toolchain:
            raise ValueError("`--snapshot-dir` is single-toolchain; omit `--dual-toolchain`.")
        _, lb, sysr = toolchains[0]
        tc_fp = build_lean_dag.compute_toolchain_fingerprint(lb, sysr)
        snap_res = snapshot_dir_explicit.resolve()
        ver = (
            verify_snapshot_dir(snap_res, expected_toolchain_fingerprint=tc_fp, require_readonly=True)
            if verify_snapshot
            else None
        )
        if ver is not None and not ver["valid"]:
            return 1, {
                "schema": REPORT_SCHEMA,
                "clean": False,
                "stage": "verify_snapshot",
                "verification": ver,
                "elapsed_sec": round(time.monotonic() - t0, 3),
            }
        manifest_fp = snap_res / "snapshot_manifest.json"
        m_data = json.loads(manifest_fp.read_text(encoding="utf-8")) if manifest_fp.is_file() else {}
        snap_entries = [
            {
                "slot": "default",
                "toolchain_tag": m_data.get("toolchain_tag", "explicit"),
                "toolchain_fingerprint": tc_fp,
                "lean_bin": str(lb),
                "sysroot": str(sysr),
                "snapshot_dir": str(snap_res),
                "snapshot_hit": True,
                "snapshot_module_count": len(build_lean_dag.load_dag_cache(snap_res)),
                "snapshot_artifact_count": len(m_data.get("artifacts", {})),
                "snapshot_bytes": sum(
                    a.get("size", 0) for a in m_data.get("artifacts", {}).values()
                ),
                "evicted_trees": [],
                "verification": ver,
                "snapshot_elapsed_sec": 0.0,
            }
        ]
    else:
        git_src: tuple[pathlib.Path, str, list[str]] | None = None
        if git_repo is not None:
            subdirs = list(git_subdirs) if git_subdirs else list(DEFAULT_GIT_SUBDIRS)
            tree_sha16, present_subdirs = compute_git_tree_sha16(
                git_repo, git_rev, subdirs, base_targets, strict_warnings=strict_warnings
            )
            git_src = (git_repo, git_rev, present_subdirs)
        elif local_base_roots:
            resolved_targets = (
                list(base_targets)
                if base_targets
                else discover_modules_under_roots(local_base_roots)
            )
            if not resolved_targets:
                raise RuntimeError("No `.lean` files found under configured base roots.")
            tree_sha16 = compute_roots_tree_sha16(
                local_base_roots, resolved_targets, strict_warnings=strict_warnings
            )
        else:
            raise ValueError(
                "Provide `--snapshot-dir`, `--git-repo`/`--zerocopy-repo`, `--anneal-dir`, or `--base-root`."
            )

        snap_entries = []
        for slot, lb, sysr in toolchains:
            entry = materialize_snapshot_for_toolchain(
                store_dir=snapshot_store.resolve(),
                tree_sha16=tree_sha16,
                lean_bin=lb,
                sysroot=sysr,
                local_roots=local_base_roots,
                git_source=git_src,
                explicit_base_targets=base_targets,
                jobs=jobs,
                memory_mb=memory_mb,
                strict_warnings=strict_warnings,
                disable_wrapper=disable_wrapper,
                verify_after=verify_snapshot,
                keep_snapshots=keep_snapshots,
            )
            entry["slot"] = slot
            snap_entries.append(entry)
            if entry["verification"] is not None and not entry["verification"]["valid"]:
                return 1, {
                    "schema": REPORT_SCHEMA,
                    "clean": False,
                    "stage": "verify_snapshot",
                    "toolchains": snap_entries,
                    "elapsed_sec": round(time.monotonic() - t0, 3),
                }

    overlay_runs: list[dict[str, Any]] = []
    overall_clean = True
    if overlay_targets:
        if out_dir is None:
            raise ValueError("`--out-dir` is required when compiling overlay `targets`.")
        overlay_roots = build_lean_dag.parse_root_specs(
            anneal_dir if (git_repo is None and snapshot_dir_explicit is None) else None,
            [*overlay_roots_raw, *base_roots_raw]
            if (git_repo is None and snapshot_dir_explicit is None)
            else overlay_roots_raw,
        )
        if not overlay_roots:
            # Allow direct `.lean` file path targets even without `--overlay-root`.
            overlay_roots = []

        for entry in snap_entries:
            slot = entry["slot"]
            slot_out = (out_dir.resolve() / slot) if dual_toolchain else out_dir.resolve()
            snap_p = pathlib.Path(entry["snapshot_dir"])
            dag_rep = build_lean_dag.build_dag(
                targets=overlay_targets,
                roots=overlay_roots,
                out_dir=slot_out,
                extra_lean_paths=[],
                prebuilt_caches=[snap_p],
                lean_bin=pathlib.Path(entry["lean_bin"]),
                sysroot=pathlib.Path(entry["sysroot"]),
                jobs=jobs,
                memory_mb=memory_mb,
                strict_warnings=strict_warnings,
                disable_wrapper=disable_wrapper,
                quiet=quiet,
            )
            linked_count = 0
            if link_farm_dir is not None and dag_rep["clean"]:
                slot_farm = (
                    (link_farm_dir.resolve() / slot) if dual_toolchain else link_farm_dir.resolve()
                )
                linked_count = materialize_link_farm(slot_farm, [slot_out, snap_p])
            if not dag_rep["clean"]:
                overall_clean = False
            overlay_runs.append(
                {
                    "slot": slot,
                    "toolchain_tag": entry["toolchain_tag"],
                    "snapshot_dir": entry["snapshot_dir"],
                    "out_dir": dag_rep["out_dir"],
                    "lean_path": dag_rep["lean_path"],
                    "clean": dag_rep["clean"],
                    "built": dag_rep["built"],
                    "prebuilt_hits": dag_rep["prebuilt_hits"],
                    "local_cached": dag_rep["local_cached"],
                    "failed": dag_rep["failed"],
                    "link_farm_symlinks": linked_count,
                    "elapsed_sec": dag_rep["elapsed_sec"],
                }
            )
    elif link_farm_dir is not None and len(snap_entries) == 1:
        materialize_link_farm(
            link_farm_dir.resolve(), [pathlib.Path(snap_entries[0]["snapshot_dir"])]
        )

    report = {
        "schema": REPORT_SCHEMA,
        "clean": overall_clean,
        "copied_source_files": 0,
        "copied_base_olean_files": 0,
        "toolchains": [
            {k: v for k, v in e.items() if k not in {"lean_bin", "sysroot"}}
            for e in snap_entries
        ],
        "overlay_builds": overlay_runs,
        "elapsed_sec": round(time.monotonic() - t0, 3),
    }
    return (0 if overall_clean else 1), report


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "targets",
        nargs="*",
        help="Optional downstream module names or `.lean` files to build atop the snapshot.",
    )
    ap.add_argument(
        "--snapshot-dir",
        help="Consume or verify an explicit existing read-only snapshot directory.",
    )
    ap.add_argument(
        "--snapshot-store",
        default=None,
        help="Content-addressed snapshot cache root (default: `$ANNEAL_SNAPSHOT_STORE` or `~/.cache/anneal/snapshots`).",
    )
    ap.add_argument(
        "--anneal-dir",
        default=None,
        help="Local Anneal directory (`trusted/lean`, `theory`, `correspondence`) for base snapshot.",
    )
    ap.add_argument(
        "--base-root",
        action="append",
        default=[],
        dest="base_roots",
        help="Base source root (`PATH` or `Prefix=PATH`, repeatable) for snapshot creation.",
    )
    ap.add_argument(
        "--base-target",
        action="append",
        default=[],
        dest="base_targets",
        help="Optional explicit base module target to snapshot (repeatable; defaults to all modules under base roots).",
    )
    ap.add_argument(
        "--git-repo",
        "--zerocopy-repo",
        dest="git_repo",
        default=None,
        help="Git repository to snapshot cleanly via `git archive` without touching the working tree.",
    )
    ap.add_argument(
        "--git-rev",
        "--zerocopy-rev",
        dest="git_rev",
        default="HEAD",
        help="Git revision to snapshot when `--git-repo`/`--zerocopy-repo` is used (default: `HEAD`).",
    )
    ap.add_argument(
        "--git-subdir",
        action="append",
        default=[],
        dest="git_subdirs",
        help="Repository subdirectory to include from `--git-repo` (repeatable).",
    )
    ap.add_argument(
        "--overlay-root",
        action="append",
        default=[],
        dest="overlay_roots",
        help="Downstream overlay source root (`PATH` or `Prefix=PATH`, repeatable).",
    )
    ap.add_argument(
        "--out-dir",
        default=None,
        help="Output directory for compiled downstream overlay `.olean`s.",
    )
    ap.add_argument(
        "--link-farm",
        default=None,
        help="Optional directory to populate with zero-copy `.olean` symlinks layering `out-dir` over the snapshot.",
    )
    ap.add_argument(
        "--verify-snapshot",
        action="store_true",
        help="Verify snapshot manifest, `.olean` SHA-256 digests, and read-only permissions.",
    )
    ap.add_argument(
        "--dual-toolchain",
        action="store_true",
        help="Build/consume snapshots across both Lean v4.34.1 and Lean v4.35.0.",
    )
    ap.add_argument("--lean-bin", default=None, help="Explicit `lean` binary for single-toolchain mode.")
    ap.add_argument("--tc-434", default=None, help="Explicit Lean v4.34.1 toolchain root.")
    ap.add_argument("--tc-435", default=None, help="Explicit Lean v4.35.0 toolchain root.")
    ap.add_argument(
        "--jobs",
        type=int,
        default=max(1, min(os.cpu_count() or 1, 4)),
        help="Max concurrent `lean` compile jobs.",
    )
    ap.add_argument(
        "--memory-mb",
        "--memory",
        type=int,
        default=4096,
        dest="memory_mb",
        help="Per-process `-M` memory cap in MiB passed to `lean` (excluded from Merkle keys).",
    )
    ap.add_argument(
        "--strict-warnings",
        action="store_true",
        help="Pass `-DautoImplicit=false -DwarningAsError=true` to `lean`.",
    )
    ap.add_argument(
        "--keep-snapshots",
        type=int,
        default=4,
        help="Maximum distinct base trees retained in `--snapshot-store` (LRU, default: 4).",
    )
    ap.add_argument(
        "--no-wrapper",
        action="store_true",
        help="Invoke `lean` without `anneal-lean-run`.",
    )
    ap.add_argument("--receipt-out", default=None, help="Optional file path to write JSON telemetry.")
    ap.add_argument("--json", action="store_true", help="Print structured JSON telemetry to stdout.")
    return ap


def main(argv: list[str] | None = None) -> int:
    ap = build_parser()
    args = ap.parse_args(argv)
    try:
        rc, report = run_snapshot_workflow(
            snapshot_dir_explicit=pathlib.Path(args.snapshot_dir) if args.snapshot_dir else None,
            snapshot_store=(
                pathlib.Path(args.snapshot_store) if args.snapshot_store else default_snapshot_store()
            ),
            anneal_dir=pathlib.Path(args.anneal_dir) if args.anneal_dir else None,
            base_roots_raw=list(args.base_roots),
            base_targets=list(args.base_targets),
            git_repo=pathlib.Path(args.git_repo) if args.git_repo else None,
            git_rev=args.git_rev,
            git_subdirs=list(args.git_subdirs),
            overlay_roots_raw=list(args.overlay_roots),
            overlay_targets=list(args.targets),
            out_dir=pathlib.Path(args.out_dir) if args.out_dir else None,
            link_farm_dir=pathlib.Path(args.link_farm) if args.link_farm else None,
            lean_bin_explicit=args.lean_bin,
            dual_toolchain=args.dual_toolchain,
            tc_434_arg=args.tc_434,
            tc_435_arg=args.tc_435,
            jobs=args.jobs,
            memory_mb=args.memory_mb,
            strict_warnings=args.strict_warnings,
            verify_snapshot=args.verify_snapshot,
            keep_snapshots=args.keep_snapshots,
            disable_wrapper=args.no_wrapper,
            quiet=args.json,
        )
    except (FileNotFoundError, ValueError, RuntimeError) as exc:
        err_report = {
            "schema": REPORT_SCHEMA,
            "clean": False,
            "error": str(exc),
        }
        if args.json:
            print(json.dumps(err_report, indent=2))
        else:
            print(f"[FAIL] {exc}", file=sys.stderr)
        return 2

    if args.receipt_out:
        rp = pathlib.Path(args.receipt_out)
        rp.parent.mkdir(parents=True, exist_ok=True)
        rp.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    if args.json:
        print(json.dumps(report, indent=2))
    else:
        for tc in report.get("toolchains", []):
            state = "HIT" if tc["snapshot_hit"] else "BUILT"
            ver_tag = (
                f", verified={tc['verification']['valid']}"
                if tc.get("verification") is not None
                else ""
            )
            print(
                f"[SNAPSHOT:{state}] {tc['toolchain_tag']}: "
                f"mods={tc['snapshot_module_count']} bytes={tc['snapshot_bytes']}{ver_tag} "
                f"dir={tc['snapshot_dir']}"
            )
        for ov in report.get("overlay_builds", []):
            status = "OK" if ov["clean"] else "FAIL"
            print(
                f"[OVERLAY:{status}] {ov['toolchain_tag']}: "
                f"built={len(ov['built'])} prebuilt_hits={len(ov['prebuilt_hits'])} "
                f"local_cached={len(ov['local_cached'])} out={ov['out_dir']}"
            )
    return rc


if __name__ == "__main__":
    sys.exit(main())
