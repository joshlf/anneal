#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.
"""Unified multi-kernel NDJSON v3.1.0 export + quorum replay CLI with `--strict-prelude-cone`."""

from __future__ import annotations

import argparse
from collections import deque
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import time
from typing import Any

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import replay_audit_lean  # noqa: E402
import verify_quorum  # noqa: E402

RECEIPT_SCHEMA = "anneal-multi-kernel-replay/1"
PURE_PRELUDE_BASELINE_BYTES = 26376

BITWISE_CONE_ROOTS: frozenset[str] = frozenset(
    {
        "Nat.land",
        "Nat.lor",
        "Nat.xor",
        "Nat.bitwise",
        "Nat.bitwise._unary",
        "Nat.bitwise_rec_lemma",
        "Nat.shiftLeft",
        "Nat.shiftRight",
        "Nat.testBit",
    }
)

# Exact non-`Init.Prelude` roots introduced by `Init.Core`, `Init.WF`, and `Std`
# whose presence in an export root's statement cone breaks `Init.Prelude`-closed
# multi-kernel specification prefixes.
NON_PRELUDE_STATEMENT_ROOTS: frozenset[str] = frozenset(
    {
        "Acc",
        "Coe",
        "CoeDep",
        "CoeFun",
        "CoeHTC",
        "CoeHTCT",
        "CoeHead",
        "CoeOTC",
        "CoeOut",
        "CoeSort",
        "CoeT",
        "CoeTC",
        "CoeTail",
        "DoResultBC",
        "DoResultPR",
        "DoResultPRBC",
        "DoResultSBC",
        "EmptyCollection",
        "Equivalence",
        "Exists",
        "ForIn",
        "ForIn'",
        "ForInStep",
        "HasEquiv",
        "HasSSubset",
        "HasSubset",
        "Iff",
        "Insert",
        "Inter",
        "InvImage",
        "LawfulBEq",
        "LawfulSingleton",
        "Ne",
        "NonScalar",
        "PNonScalar",
        "PSigma",
        "PSum",
        "Quotient",
        "ReflBEq",
        "SDiff",
        "SSuperset",
        "Sep",
        "Setoid",
        "Sigma",
        "Singleton",
        "SizeOf",
        "Squash",
        "Std",
        "Subrelation",
        "Subsingleton",
        "Sum",
        "Superset",
        "Task",
        "Thunk",
        "Union",
        "WellFounded",
    }
)


def is_bitwise_blowup_name(name: str) -> bool:
    return any(
        name == root or name.startswith(root + ".")
        for root in BITWISE_CONE_ROOTS
    )


def is_non_prelude_statement_name(name: str) -> bool:
    if is_bitwise_blowup_name(name):
        return True
    if name.startswith("_private.Init.") and not name.startswith("_private.Init.Prelude."):
        return True
    if name.startswith("_private.Std."):
        return True
    if name.startswith("_aux_Init_") and not name.startswith("_aux_Init_Prelude_"):
        return True
    if name.startswith("_aux_Std_"):
        return True
    if name in {"Nat.add_zero", "Nat.succ.inj", "Nat.succ.injEq"}:
        return True
    top = name.split(".", 1)[0]
    return top in NON_PRELUDE_STATEMENT_ROOTS


def analyze_ndjson_cones(
    ndjson_text: str,
    export_roots: list[str],
) -> dict[str, Any]:
    """Iteratively parses NDJSON v3.1.0 to build statement vs. proof dependency cones."""
    t0 = time.monotonic()
    lines = [ln for ln in ndjson_text.splitlines() if ln.strip()]
    names: dict[int, str] = {0: ""}
    expr_children: dict[int, list[int]] = {}
    expr_consts: dict[int, list[str]] = {}

    decl_kind: dict[str, str] = {}
    decl_type_exprs: dict[str, list[int]] = {}
    decl_val_exprs: dict[str, list[int]] = {}
    inductive_family_links: dict[str, set[str]] = {}
    axioms: list[str] = []
    decl_order: list[str] = []
    sparse_cases_on: list[str] = []

    for line in lines:
        obj = json.loads(line)
        if "in" in obj and isinstance(obj["in"], int):
            nid = obj["in"]
            if "str" in obj and isinstance(obj["str"], dict):
                pre = names.get(obj["str"].get("pre", 0), "")
                seg = str(obj["str"].get("str", ""))
                names[nid] = f"{pre}.{seg}" if pre else seg
            elif "num" in obj and isinstance(obj["num"], dict):
                pre = names.get(obj["num"].get("pre", 0), "")
                seg = str(obj["num"].get("i", 0))
                names[nid] = f"{pre}.{seg}" if pre else seg
            continue

        if "ie" in obj and isinstance(obj["ie"], int):
            eid = obj["ie"]
            ch: list[int] = []
            cs: list[str] = []
            if "const" in obj and isinstance(obj["const"], dict):
                cid = obj["const"].get("name")
                if isinstance(cid, int) and cid in names:
                    cs.append(names[cid])
            elif "app" in obj and isinstance(obj["app"], dict):
                for k in ("fn", "arg"):
                    v = obj["app"].get(k)
                    if isinstance(v, int):
                        ch.append(v)
            elif "lam" in obj and isinstance(obj["lam"], dict):
                for k in ("type", "body"):
                    v = obj["lam"].get(k)
                    if isinstance(v, int):
                        ch.append(v)
            elif "forallE" in obj and isinstance(obj["forallE"], dict):
                for k in ("type", "body"):
                    v = obj["forallE"].get(k)
                    if isinstance(v, int):
                        ch.append(v)
            elif "letE" in obj and isinstance(obj["letE"], dict):
                for k in ("type", "value", "body"):
                    v = obj["letE"].get(k)
                    if isinstance(v, int):
                        ch.append(v)
            elif "proj" in obj and isinstance(obj["proj"], dict):
                tn = obj["proj"].get("typeName")
                if isinstance(tn, int) and tn in names:
                    cs.append(names[tn])
                st = obj["proj"].get("struct")
                if isinstance(st, int):
                    ch.append(st)
            elif "mdata" in obj and isinstance(obj["mdata"], dict):
                ex = obj["mdata"].get("expr")
                if isinstance(ex, int):
                    ch.append(ex)
            expr_children[eid] = ch
            expr_consts[eid] = cs
            continue

        for key in verify_quorum.DECL_KEYS:
            if key not in obj:
                continue
            payload = obj[key]
            if key == "inductive" and isinstance(payload, dict):
                type_names: list[str] = []
                ctor_type_eids: list[int] = []
                for ct in payload.get("ctors", []):
                    if isinstance(ct, dict) and isinstance(ct.get("name"), int):
                        cname = names.get(ct["name"], str(ct["name"]))
                        decl_kind[cname] = "ctor"
                        decl_order.append(cname)
                        te = ct.get("type")
                        decl_type_exprs[cname] = [te] if isinstance(te, int) else []
                        decl_val_exprs[cname] = []
                        if isinstance(te, int):
                            ctor_type_eids.append(te)
                for tp in payload.get("types", []):
                    if isinstance(tp, dict) and isinstance(tp.get("name"), int):
                        tname = names.get(tp["name"], str(tp["name"]))
                        type_names.append(tname)
                        decl_kind[tname] = "inductive"
                        decl_order.append(tname)
                        te = tp.get("type")
                        decl_type_exprs[tname] = [
                            *([te] if isinstance(te, int) else []),
                            *ctor_type_eids,
                        ]
                        decl_val_exprs[tname] = []
                for rc_item in payload.get("recs", []):
                    if isinstance(rc_item, dict) and isinstance(rc_item.get("name"), int):
                        rname = names.get(rc_item["name"], str(rc_item["name"]))
                        decl_kind[rname] = "rec"
                        decl_order.append(rname)
                        te = rc_item.get("type")
                        decl_type_exprs[rname] = [te] if isinstance(te, int) else []
                        rhs_eids = [
                            rl["rhs"]
                            for rl in rc_item.get("rules", [])
                            if isinstance(rl, dict) and isinstance(rl.get("rhs"), int)
                        ]
                        decl_val_exprs[rname] = rhs_eids
                        for tname in type_names:
                            inductive_family_links.setdefault(rname, set()).add(tname)
            elif isinstance(payload, dict) and isinstance(payload.get("name"), int):
                dname = names.get(payload["name"], str(payload["name"]))
                decl_kind[dname] = key
                decl_order.append(dname)
                te = payload.get("type")
                ve = payload.get("value")
                decl_type_exprs[dname] = [te] if isinstance(te, int) else []
                decl_val_exprs[dname] = [ve] if isinstance(ve, int) else []
                if key == "axiom":
                    axioms.append(dname)
                if "_sparseCasesOn" in dname:
                    sparse_cases_on.append(dname)

    expr_const_closure: dict[int, frozenset[str]] = {}

    def consts_in_exprs(seed_eids: list[int]) -> set[str]:
        result: set[str] = set()
        for root_eid in seed_eids:
            if root_eid in expr_const_closure:
                result.update(expr_const_closure[root_eid])
                continue
            stack: list[tuple[int, bool]] = [(root_eid, False)]
            visiting: set[int] = set()
            while stack:
                cur, post = stack.pop()
                if cur in expr_const_closure:
                    continue
                if post:
                    visiting.discard(cur)
                    acc: set[str] = set(expr_consts.get(cur, ()))
                    for child in expr_children.get(cur, ()):
                        acc.update(expr_const_closure.get(child, ()))
                    expr_const_closure[cur] = frozenset(acc)
                    continue
                if cur in visiting:
                    continue
                visiting.add(cur)
                stack.append((cur, True))
                for child in expr_children.get(cur, ()):
                    if child not in expr_const_closure:
                        stack.append((child, False))
            result.update(expr_const_closure.get(root_eid, ()))
        return result

    stmt_edges: dict[str, list[str]] = {}
    full_edges: dict[str, list[str]] = {}
    for dname, kind in decl_kind.items():
        t_refs = consts_in_exprs(decl_type_exprs.get(dname, []))
        v_refs = consts_in_exprs(decl_val_exprs.get(dname, []))
        fam = inductive_family_links.get(dname, set())
        full_set = (t_refs | v_refs | fam) - {dname}
        # Theorem proofs (`thm.value`) are proof-irrelevant and excluded from the
        # statement cone; definitions (`def.value`) referenced in types remain part
        # of the specification statement cone.
        if kind == "thm":
            stmt_set = (t_refs | fam) - {dname}
        elif kind == "def":
            stmt_set = (t_refs | v_refs | fam) - {dname}
        else:
            stmt_set = (t_refs | fam) - {dname}
        stmt_edges[dname] = sorted(stmt_set)
        full_edges[dname] = sorted(full_set)

    def bfs_cone(edges: dict[str, list[str]], roots: list[str]) -> dict[str, list[str]]:
        paths: dict[str, list[str]] = {}
        queue: deque[str] = deque()
        for r in roots:
            if r in decl_kind and r not in paths:
                paths[r] = [r]
                queue.append(r)
        while queue:
            cur = queue.popleft()
            cur_path = paths[cur]
            for nxt in edges.get(cur, ()):
                if nxt not in paths:
                    paths[nxt] = [*cur_path, nxt]
                    queue.append(nxt)
        return paths

    stmt_paths = bfs_cone(stmt_edges, export_roots)
    full_paths = bfs_cone(full_edges, export_roots)

    all_seen_names = set(decl_order) | set(names.values())
    bitwise_in_export = sorted(
        nm for nm in decl_order if is_bitwise_blowup_name(nm)
    )
    if not bitwise_in_export:
        bitwise_in_export = sorted(
            nm for nm in all_seen_names if is_bitwise_blowup_name(nm)
        )

    stmt_non_prelude = sorted(
        nm for nm in stmt_paths if is_non_prelude_statement_name(nm)
    )
    proof_bitwise = sorted(
        nm for nm in bitwise_in_export if nm not in stmt_paths
    )
    strict_offenders = sorted(set(stmt_non_prelude) | set(bitwise_in_export))

    offender_chains: dict[str, list[str]] = {}
    for off in strict_offenders:
        if off in stmt_paths:
            offender_chains[off] = stmt_paths[off]
        elif off in full_paths:
            offender_chains[off] = full_paths[off]
        else:
            offender_chains[off] = [off]

    axiom_chains: dict[str, list[str]] = {
        ax: full_paths.get(ax, [ax]) for ax in sorted(set(axioms))
    }

    ndjson_bytes = len(ndjson_text.encode("utf-8"))
    analysis_ms = round((time.monotonic() - t0) * 1000.0, 2)
    return {
        "lines": len(lines),
        "bytes": ndjson_bytes,
        "baseline_overhead_ratio": round(ndjson_bytes / float(PURE_PRELUDE_BASELINE_BYTES), 2),
        "declarations": len(decl_order),
        "decl_names_set": set(decl_order),
        "axioms": sorted(set(axioms)),
        "axiom_dependency_chains": axiom_chains,
        "sparse_cases_on": sorted(set(sparse_cases_on)),
        "statement_cone_size": len(stmt_paths),
        "full_cone_size": len(full_paths),
        "bitwise_offenders": bitwise_in_export,
        "statement_cone_offenders": stmt_non_prelude,
        "proof_cone_bitwise_offenders": proof_bitwise,
        "strict_prelude_offenders": strict_offenders,
        "offender_dependency_chains": offender_chains,
        "strict_prelude_cone_clean": len(strict_offenders) == 0,
        "analysis_ms": analysis_ms,
    }


def resolve_checker_bin(
    *,
    name: str,
    explicit: str | None,
    kernel_dir: str | None,
    env_keys: tuple[str, ...],
    fallback_names: tuple[str, ...],
) -> pathlib.Path | None:
    if explicit:
        p = pathlib.Path(explicit).expanduser().resolve()
        if not (p.is_file() and os.access(p, os.X_OK)):
            raise FileNotFoundError(f"Configured `{name}` binary is missing or not executable: {p}")
        return p
    for kd in (kernel_dir, os.environ.get("ANNEAL_KERNEL_BIN_DIR")):
        if kd:
            base = pathlib.Path(kd).expanduser().resolve()
            for cand_name in fallback_names:
                cand = base / cand_name
                if cand.is_file() and os.access(cand, os.X_OK):
                    return cand.resolve()
    return verify_quorum.resolve_optional_bin(None, env_keys, fallback_names)


def run_multi_kernel_replay(
    *,
    lean_file: pathlib.Path | None,
    dep_files: list[pathlib.Path],
    root_dir: pathlib.Path | None,
    module_name: str | None,
    ndjson_file: pathlib.Path | None,
    export_roots: list[str],
    lean_paths: list[str],
    lean_paths_435: list[str],
    prebuilt_caches: list[str],
    neg_files: list[pathlib.Path],
    mutant_ndjsons: list[pathlib.Path],
    permitted_axioms: list[str],
    strict_prelude_cone: bool = False,
    allow_nat_land: bool = False,
    max_sparse_cases_on: int | None = None,
    tc_435_arg: str | None = None,
    tc_434_arg: str | None = None,
    kernel_dir: str | None = None,
    anneal_kc_arg: str | None = None,
    palladium_arg: str | None = None,
    jobs: int = 2,
    skip_v434: bool = False,
    skip_tamper_check: bool = False,
    disable_wrapper: bool = False,
) -> tuple[int, dict[str, Any]]:
    t_start = time.monotonic()
    if not export_roots or any(not r.strip() for r in export_roots):
        return 2, {
            "schema": RECEIPT_SCHEMA,
            "passed": False,
            "stage": "missing_root_scope",
            "error": (
                "Refusing whole-module export/replay without explicit `--export-root <DeclName>`: "
                "omitting root scopes pulls transitive `Init` `sorryAx` and bloats NDJSON exports "
                "to 3.8-6.5 MB."
            ),
        }

    if ndjson_file is None and lean_file is None and not module_name:
        return 2, {
            "schema": RECEIPT_SCHEMA,
            "passed": False,
            "stage": "arguments",
            "error": "Provide `--file <Main.lean>`, `--module <ModName>`, or `--ndjson <Export.ndjson>`.",
        }

    tc_435 = verify_quorum.resolve_tc_435(tc_435_arg)
    lean_435 = tc_435 / "bin" / "lean"
    leanexport_bin = tc_435 / "bin" / "leanexport"
    nanoda_bin = tc_435 / "bin" / "nanoda_bin"
    con_ron_bin = resolve_checker_bin(
        name="con-ron",
        explicit=None,
        kernel_dir=kernel_dir,
        env_keys=("CON_RON", "CON_RON_BIN"),
        fallback_names=("anneal-con-ron-0dep", "con-ron-0dep"),
    ) or (tc_435 / "bin" / "con-ron")
    con_leche_bin = tc_435 / "bin" / "con-leche"
    lean4lean_bin = tc_435 / "bin" / "lean4lean"
    anneal_kc_bin = resolve_checker_bin(
        name="anneal-kc",
        explicit=anneal_kc_arg,
        kernel_dir=kernel_dir,
        env_keys=("ANNEAL_KC", "ANNEAL_KC_BIN"),
        fallback_names=("anneal-kc",),
    )
    palladium_bin = resolve_checker_bin(
        name="palladium",
        explicit=palladium_arg,
        kernel_dir=kernel_dir,
        env_keys=("PALLADIUM", "PALLADIUM_BIN"),
        fallback_names=("anneal-palladium-v1", "palladium-v1", "palladium"),
    )

    wrapper = verify_quorum.find_lean_wrapper(disable_wrapper)
    src = lean_file.resolve() if lean_file else None
    resolved_root = (
        root_dir.resolve()
        if root_dir
        else (src.parent if src is not None else pathlib.Path.cwd())
    )
    if module_name:
        mod = module_name
    elif src is not None:
        mod = ".".join(src.relative_to(resolved_root).with_suffix("").parts)
    else:
        mod = ndjson_file.stem if ndjson_file is not None else "ndjson"

    shared_434_paths = [*prebuilt_caches, *lean_paths]
    shared_435_paths = [*(lean_paths_435 if lean_paths_435 else [*prebuilt_caches, *lean_paths])]

    with tempfile.TemporaryDirectory(prefix="workbench-multi-kernel-") as tmp:
        tmp_path = pathlib.Path(tmp)
        v434_audit: dict[str, Any] | None = None
        v434_steps: list[dict[str, Any]] = []
        v435_steps: list[dict[str, Any]] = []

        if ndjson_file is not None:
            nd_src = ndjson_file.resolve()
            if not nd_src.is_file():
                return 2, {
                    "schema": RECEIPT_SCHEMA,
                    "passed": False,
                    "stage": "ndjson_missing",
                    "error": f"NDJSON file not found: {nd_src}",
                }
            ndjson_text = nd_src.read_text(encoding="utf-8")
            nd_path = nd_src
            export_ms = 0.0
            sys_lib_435 = str(tc_435 / "lib" / "lean")
            exp_env = os.environ.copy()
            exp_env["LD_LIBRARY_PATH"] = os.pathsep.join(
                [sys_lib_435, *([exp_env["LD_LIBRARY_PATH"]] if exp_env.get("LD_LIBRARY_PATH") else [])]
            )
        else:
            tc_434 = None if skip_v434 else verify_quorum.resolve_tc_434(tc_434_arg)
            if src is not None and tc_434 is not None and not lean_paths_435:
                olean_434 = tmp_path / "olean434"
                olean_434.mkdir()
                for f in [*dep_files, src]:
                    step = verify_quorum.compile_lean_file(
                        tc_434 / "bin" / "lean",
                        f,
                        resolved_root,
                        olean_434,
                        shared_434_paths,
                        wrapper,
                    )
                    v434_steps.append(step)
                    if step["rc"] != 0:
                        return 1, {
                            "schema": RECEIPT_SCHEMA,
                            "passed": False,
                            "stage": "compile_v434",
                            "module": mod,
                            "failed_step": step,
                        }
                if not dep_files and not shared_434_paths:
                    _, v434_audit = replay_audit_lean.run_replay_audit(
                        lean_file=src,
                        root_dir=resolved_root,
                        module_name=mod,
                        lean_bin=str(tc_434 / "bin" / "lean"),
                        disable_wrapper=disable_wrapper,
                    )

            olean_435 = tmp_path / "olean435"
            olean_435.mkdir()
            if src is not None:
                for f in [*dep_files, src]:
                    step = verify_quorum.compile_lean_file(
                        lean_435,
                        f,
                        resolved_root,
                        olean_435,
                        shared_435_paths,
                        wrapper,
                    )
                    v435_steps.append(step)
                    if step["rc"] != 0:
                        return 1, {
                            "schema": RECEIPT_SCHEMA,
                            "passed": False,
                            "stage": "compile_v435",
                            "module": mod,
                            "failed_step": step,
                        }

            sys_lib_435 = str(tc_435 / "lib" / "lean")
            lean_search = [
                *([] if src is None else [str(olean_435)]),
                *shared_435_paths,
                sys_lib_435,
            ]
            exp_env = os.environ.copy()
            exp_env["LEAN_PATH"] = os.pathsep.join(lean_search)
            exp_env["LD_LIBRARY_PATH"] = os.pathsep.join(
                [sys_lib_435, *([exp_env["LD_LIBRARY_PATH"]] if exp_env.get("LD_LIBRARY_PATH") else [])]
            )

            t_exp = time.monotonic()
            ex_proc = subprocess.run(
                [str(leanexport_bin), mod, "--", *export_roots],
                env=exp_env,
                capture_output=True,
                text=True,
                check=False,
            )
            export_ms = round((time.monotonic() - t_exp) * 1000.0, 2)
            if ex_proc.returncode != 0:
                return 1, {
                    "schema": RECEIPT_SCHEMA,
                    "passed": False,
                    "stage": "leanexport",
                    "module": mod,
                    "rc": ex_proc.returncode,
                    "export_ms": export_ms,
                    "stderr": ex_proc.stderr.strip()[:500],
                }
            ndjson_text = ex_proc.stdout
            nd_path = tmp_path / f"{mod.replace('.', '_')}.ndjson"
            nd_path.write_text(ndjson_text, encoding="utf-8")

        cone = analyze_ndjson_cones(ndjson_text, export_roots)
        nd_summary = {
            "sha256": verify_quorum.sha256_file(nd_path),
            "bytes": cone["bytes"],
            "lines": cone["lines"],
            "baseline_overhead_ratio": cone["baseline_overhead_ratio"],
            "declarations": cone["declarations"],
            "statement_cone_size": cone["statement_cone_size"],
            "full_cone_size": cone["full_cone_size"],
            "axioms": cone["axioms"],
            "sparse_cases_on": cone["sparse_cases_on"],
            "strict_prelude_cone_clean": cone["strict_prelude_cone_clean"],
            "export_ms": export_ms,
            "cone_analysis_ms": cone["analysis_ms"],
        }

        missing_roots = [r for r in export_roots if r not in cone["decl_names_set"]]
        if missing_roots:
            return 2, {
                "schema": RECEIPT_SCHEMA,
                "passed": False,
                "stage": "missing_export_roots",
                "module": mod,
                "missing_roots": missing_roots,
                "ndjson": nd_summary,
                "error": (
                    f"Requested `--export-root` declaration(s) missing from `{mod}` NDJSON: "
                    f"{missing_roots}"
                ),
            }

        disallowed_ax = [a for a in cone["axioms"] if a not in permitted_axioms]
        if disallowed_ax:
            leaked_sorry = "sorryAx" in disallowed_ax
            chains = {a: cone["axiom_dependency_chains"].get(a, [a]) for a in disallowed_ax}
            return 2, {
                "schema": RECEIPT_SCHEMA,
                "passed": False,
                "stage": "disallowed_axioms",
                "module": mod,
                "leaked_sorry_ax": leaked_sorry,
                "disallowed_axioms": disallowed_ax,
                "axiom_dependency_chains": chains,
                "ndjson": nd_summary,
                "error": (
                    f"Disallowed axiom(s) in `{mod}` export cone: {disallowed_ax} "
                    f"(leaked_sorry_ax={leaked_sorry}; chains={chains})"
                ),
            }

        if strict_prelude_cone and not cone["strict_prelude_cone_clean"]:
            offenders = cone["strict_prelude_offenders"]
            chains = cone["offender_dependency_chains"]
            return 2, {
                "schema": RECEIPT_SCHEMA,
                "passed": False,
                "stage": "strict_prelude_cone",
                "module": mod,
                "offending_declarations": offenders,
                "statement_cone_offenders": cone["statement_cone_offenders"],
                "proof_cone_bitwise_offenders": cone["proof_cone_bitwise_offenders"],
                "dependency_chains": chains,
                "ndjson": nd_summary,
                "error": (
                    f"`--strict-prelude-cone` rejected `{mod}` ({cone['bytes']} B, "
                    f"{cone['baseline_overhead_ratio']}x pure-Prelude baseline, "
                    f"export={export_ms}ms, analysis={cone['analysis_ms']}ms): "
                    f"offending declarations {offenders}; chains={chains}. "
                    "Keep multi-kernel specification statement prefixes inside `Init.Prelude` "
                    "and replace `Nat.land`/`Nat.bitwise` with `Anneal.NatBitwise` or "
                    "`Nat.div`/`Nat.mod`."
                ),
            }

        if cone["bitwise_offenders"] and not allow_nat_land:
            chains = {
                b: cone["offender_dependency_chains"].get(b, [b])
                for b in cone["bitwise_offenders"]
            }
            return 2, {
                "schema": RECEIPT_SCHEMA,
                "passed": False,
                "stage": "nat_land_guard",
                "module": mod,
                "offending_declarations": cone["bitwise_offenders"],
                "dependency_chains": chains,
                "ndjson": nd_summary,
                "error": (
                    f"{verify_quorum.format_nat_land_error(mod)} "
                    f"(offending_declarations={cone['bitwise_offenders']}, "
                    f"bytes={cone['bytes']}, overhead={cone['baseline_overhead_ratio']}x, "
                    f"chains={chains})"
                ),
            }

        if max_sparse_cases_on is not None and len(cone["sparse_cases_on"]) > max_sparse_cases_on:
            return 2, {
                "schema": RECEIPT_SCHEMA,
                "passed": False,
                "stage": "sparse_cases_on_budget",
                "module": mod,
                "sparse_cases_on": cone["sparse_cases_on"],
                "max_sparse_cases_on": max_sparse_cases_on,
                "ndjson": nd_summary,
            }

        def make_nanoda_cfg(target_nd: pathlib.Path, cfg_name: str) -> pathlib.Path:
            cfg_p = tmp_path / cfg_name
            cfg_p.write_text(
                json.dumps(
                    {
                        "use_stdin": False,
                        "export_file_path": str(target_nd),
                        "permitted_axioms": permitted_axioms,
                        "unpermitted_axiom_hard_error": True,
                        "num_threads": jobs,
                        "nat_extension": True,
                        "string_extension": True,
                    }
                ),
                encoding="utf-8",
            )
            return cfg_p

        def invoke_active_kernels(
            target_nd: pathlib.Path,
            cfg_tag: str,
            *,
            strict_axiom_flags: bool,
        ) -> dict[str, dict[str, Any]]:
            ncfg = make_nanoda_cfg(target_nd, f"nanoda_{cfg_tag}.json")
            out_k: dict[str, dict[str, Any]] = {
                "nanoda_bin": {
                    **verify_quorum.run_timed([str(nanoda_bin), str(ncfg)], env=exp_env),
                    "bin_sha256": verify_quorum.sha256_file(nanoda_bin),
                }
            }
            if con_ron_bin.is_file():
                out_k["con-ron"] = {
                    **verify_quorum.run_timed(
                        [str(con_ron_bin), "--verified", f"--jobs={jobs}", str(target_nd)],
                        env=exp_env,
                    ),
                    "bin_sha256": verify_quorum.sha256_file(con_ron_bin),
                }
            if con_leche_bin.is_file():
                out_k["con-leche"] = {
                    **verify_quorum.run_timed(
                        [str(con_leche_bin), "--verified", f"--jobs={jobs}", str(target_nd)],
                        env=exp_env,
                    ),
                    "bin_sha256": verify_quorum.sha256_file(con_leche_bin),
                }
            if lean4lean_bin.is_file():
                out_k["lean4lean"] = {
                    **verify_quorum.run_timed(
                        [str(lean4lean_bin), "--import", str(target_nd)], env=exp_env
                    ),
                    "bin_sha256": verify_quorum.sha256_file(lean4lean_bin),
                }
            if anneal_kc_bin is not None:
                kc_flags = (
                    ["--anneal-policy"]
                    if (strict_axiom_flags or "Quot.sound" not in cone["axioms"])
                    else []
                )
                out_k["anneal-kc"] = {
                    **verify_quorum.run_timed(
                        [str(anneal_kc_bin), *kc_flags, str(target_nd)], env=exp_env
                    ),
                    "bin_sha256": verify_quorum.sha256_file(anneal_kc_bin),
                }
            if palladium_bin is not None:
                pal_flags = (
                    ["--strict-axioms"]
                    if (strict_axiom_flags or "Quot.sound" not in cone["axioms"])
                    else []
                )
                out_k["palladium"] = {
                    **verify_quorum.run_timed(
                        [str(palladium_bin), *pal_flags, "-j", str(jobs), str(target_nd)],
                        env=exp_env,
                    ),
                    "bin_sha256": verify_quorum.sha256_file(palladium_bin),
                }
            return out_k

        kernels = invoke_active_kernels(nd_path, "valid", strict_axiom_flags=False)
        failed_kernels = [k for k, r in kernels.items() if r["rc"] != 0]
        if failed_kernels:
            return 1, {
                "schema": RECEIPT_SCHEMA,
                "passed": False,
                "stage": "external_kernels",
                "module": mod,
                "failed_kernels": failed_kernels,
                "kernels": kernels,
                "ndjson": nd_summary,
            }

        tamper_results: dict[str, dict[str, Any]] = {}
        if not skip_tamper_check:
            tamper_nd = tmp_path / "tampered_forged_axiom.ndjson"
            tamper_nd.write_text(verify_quorum.inject_forged_axiom(ndjson_text), encoding="utf-8")
            t_cfg = make_nanoda_cfg(tamper_nd, "nanoda_tamper.json")
            tamper_results["nanoda_bin"] = verify_quorum.run_timed(
                [str(nanoda_bin), str(t_cfg)], env=exp_env
            )
            if anneal_kc_bin is not None:
                tamper_results["anneal-kc"] = verify_quorum.run_timed(
                    [str(anneal_kc_bin), "--anneal-policy", str(tamper_nd)], env=exp_env
                )
            if palladium_bin is not None:
                tamper_results["palladium"] = verify_quorum.run_timed(
                    [str(palladium_bin), "--strict-axioms", "-j", str(jobs), str(tamper_nd)],
                    env=exp_env,
                )
            accepted_tamper = [k for k, r in tamper_results.items() if r["rc"] == 0]
            if accepted_tamper:
                return 1, {
                    "schema": RECEIPT_SCHEMA,
                    "passed": False,
                    "stage": "tamper_canary",
                    "module": mod,
                    "accepted_unexpectedly": accepted_tamper,
                    "tamper_results": tamper_results,
                }

        neg_results: list[dict[str, Any]] = []
        for nf in neg_files:
            nf_res = nf.resolve()
            neg_out = tmp_path / f"neg_{nf_res.stem}"
            neg_out.mkdir(exist_ok=True)
            step = verify_quorum.compile_lean_file(
                lean_435,
                nf_res,
                nf_res.parent,
                neg_out,
                [*([] if src is None else [str(tmp_path / "olean435")]), *shared_435_paths],
                wrapper,
            )
            rejected = step["rc"] != 0
            neg_results.append(
                {
                    "file": nf_res.name,
                    "rc": step["rc"],
                    "ms": step["ms"],
                    "rejected_as_expected": rejected,
                    "stderr": step["stderr"],
                }
            )
            if not rejected:
                return 1, {
                    "schema": RECEIPT_SCHEMA,
                    "passed": False,
                    "stage": "negative_mutation",
                    "module": mod,
                    "accepted_unexpectedly": str(nf_res),
                    "negative_mutations": neg_results,
                }

        mutant_ndjson_results: list[dict[str, Any]] = []
        for idx, mf in enumerate(mutant_ndjsons):
            mf_res = mf.resolve()
            if not mf_res.is_file():
                return 2, {
                    "schema": RECEIPT_SCHEMA,
                    "passed": False,
                    "stage": "mutant_ndjson_missing",
                    "error": f"Mutant NDJSON file not found: {mf_res}",
                }
            mut_kernels = invoke_active_kernels(
                mf_res, f"mut_{idx}_{mf_res.stem}", strict_axiom_flags=True
            )
            accepted_mut = [k for k, r in mut_kernels.items() if r["rc"] == 0]
            mutant_ndjson_results.append(
                {
                    "file": mf_res.name,
                    "kernels": mut_kernels,
                    "rejected_by_all": len(accepted_mut) == 0,
                }
            )
            if accepted_mut:
                return 1, {
                    "schema": RECEIPT_SCHEMA,
                    "passed": False,
                    "stage": "mutant_ndjson_rejection",
                    "module": mod,
                    "mutant_file": str(mf_res),
                    "accepted_unexpectedly": accepted_mut,
                    "mutant_ndjsons": mutant_ndjson_results,
                }

        return 0, {
            "schema": RECEIPT_SCHEMA,
            "passed": True,
            "module": mod,
            "export_roots": export_roots,
            "strict_prelude_cone": strict_prelude_cone,
            "v434_compile_steps": v434_steps,
            "v434_replay_audit": v434_audit,
            "v435_compile_steps": v435_steps,
            "ndjson": nd_summary,
            "kernels": kernels,
            "tamper_forged_axiom": tamper_results,
            "negative_mutations": neg_results,
            "mutant_ndjsons": mutant_ndjson_results,
            "elapsed_ms": round((time.monotonic() - t_start) * 1000.0, 2),
        }


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--file", help="Main `.lean` source file to compile, export, and replay.")
    ap.add_argument(
        "--dep-file",
        action="append",
        default=[],
        help="Ordered dependency `.lean` file to compile before `--file` (repeatable).",
    )
    ap.add_argument("--root-dir", help="Module root directory (default: parent of `--file`).")
    ap.add_argument("--module", help="Explicit Lean module name (or prebuilt `.olean` module).")
    ap.add_argument(
        "--ndjson",
        help="Existing NDJSON v3.1.0 export file to inspect and replay directly.",
    )
    ap.add_argument(
        "--export-root",
        action="append",
        default=[],
        help="Required declaration root for `leanexport -- <root>` and cone verification (repeatable).",
    )
    ap.add_argument(
        "--strict-prelude-cone",
        action="store_true",
        help="Fail closed (<1s) on `Nat.land`/`Nat.bitwise` or `Init.Core` non-Prelude statement-cone blowups.",
    )
    ap.add_argument(
        "--prebuilt-cache",
        action="append",
        default=[],
        dest="prebuilt_caches",
        help="Prebuilt `.olean` snapshot/cache directory to search on `LEAN_PATH` (repeatable).",
    )
    ap.add_argument(
        "--lean-path",
        action="append",
        default=[],
        help="Additional `LEAN_PATH` directory for prebuilt `.olean` dependencies (repeatable).",
    )
    ap.add_argument(
        "--lean-path-435",
        action="append",
        default=[],
        help="Explicit Lean v4.35.0 `LEAN_PATH` directory when distinct from v4.34.1 (repeatable).",
    )
    ap.add_argument(
        "--neg-file",
        action="append",
        default=[],
        help="Negative mutation `.lean` canary that must fail compilation (`rc != 0`).",
    )
    ap.add_argument(
        "--require-mutant-reject",
        action="append",
        default=[],
        dest="mutant_ndjsons",
        help="Mutated or corrupted NDJSON export that every active kernel must reject (`rc != 0`).",
    )
    ap.add_argument(
        "--permitted-axiom",
        action="append",
        default=[],
        help="Permitted axiom name (repeatable; defaults to propext, Classical.choice, Quot.sound).",
    )
    ap.add_argument(
        "--max-sparse-cases-on",
        type=int,
        default=None,
        help="Optional maximum count of `_sparseCasesOn` declarations allowed in the export.",
    )
    ap.add_argument("--tc-435", help="Explicit Lean v4.35.0 toolchain root (default: `$TC_435`).")
    ap.add_argument("--tc-434", help="Explicit Lean v4.34.1 toolchain root (default: `$TC_434`).")
    ap.add_argument(
        "--kernel-dir",
        help="Directory containing standalone quorum kernels (`anneal-kc`, `palladium-v1`, `con-ron-0dep`).",
    )
    ap.add_argument("--anneal-kc", help="Optional path to `anneal-kc` binary (or `$ANNEAL_KC`).")
    ap.add_argument("--palladium", help="Optional path to `palladium` binary (or `$PALLADIUM`).")
    ap.add_argument("--jobs", type=int, default=2, help="Worker threads per external kernel.")
    ap.add_argument("--skip-v434", action="store_true", help="Skip Lean v4.34.1 dual compile.")
    ap.add_argument(
        "--allow-nat-land",
        action="store_true",
        help="Bypass the default `Nat.land` / `Nat.bitwise` export-cone guard (ignored under `--strict-prelude-cone`).",
    )
    ap.add_argument(
        "--skip-tamper-check",
        action="store_true",
        help="Skip automatic `forgedBackdoorAx` tampered-NDJSON rejection check.",
    )
    ap.add_argument(
        "--no-wrapper",
        action="store_true",
        help="Invoke `lean` directly without `anneal-lean-run`.",
    )
    ap.add_argument(
        "--receipt-out",
        "--out-json",
        dest="out_json",
        help="Write full JSON receipt to this file path.",
    )
    ap.add_argument("--json", action="store_true", help="Print full JSON receipt to stdout.")
    return ap


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    axioms = (
        list(args.permitted_axiom)
        if args.permitted_axiom
        else list(verify_quorum.DEFAULT_PERMITTED_AXIOMS)
    )
    try:
        rc, report = run_multi_kernel_replay(
            lean_file=pathlib.Path(args.file) if args.file else None,
            dep_files=[pathlib.Path(p) for p in args.dep_file],
            root_dir=pathlib.Path(args.root_dir) if args.root_dir else None,
            module_name=args.module,
            ndjson_file=pathlib.Path(args.ndjson) if args.ndjson else None,
            export_roots=list(args.export_root),
            lean_paths=list(args.lean_path),
            lean_paths_435=list(args.lean_path_435),
            prebuilt_caches=list(args.prebuilt_caches),
            neg_files=[pathlib.Path(p) for p in args.neg_file],
            mutant_ndjsons=[pathlib.Path(p) for p in args.mutant_ndjsons],
            permitted_axioms=axioms,
            strict_prelude_cone=args.strict_prelude_cone,
            allow_nat_land=args.allow_nat_land,
            max_sparse_cases_on=args.max_sparse_cases_on,
            tc_435_arg=args.tc_435,
            tc_434_arg=args.tc_434,
            kernel_dir=args.kernel_dir,
            anneal_kc_arg=args.anneal_kc,
            palladium_arg=args.palladium,
            jobs=args.jobs,
            skip_v434=args.skip_v434,
            skip_tamper_check=args.skip_tamper_check,
            disable_wrapper=args.no_wrapper,
        )
    except FileNotFoundError as exc:
        rc = 2
        report = {
            "schema": RECEIPT_SCHEMA,
            "passed": False,
            "stage": "environment",
            "error": str(exc),
        }

    if args.out_json:
        out_p = pathlib.Path(args.out_json)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    if args.json:
        print(json.dumps(report, indent=2))
    elif report.get("passed"):
        k_summary = ", ".join(f"{k}={v['ms']}ms" for k, v in report["kernels"].items())
        nd = report["ndjson"]
        print(
            f"[PASS] {report['module']}: decls={nd['declarations']} "
            f"stmt_cone={nd['statement_cone_size']} bytes={nd['bytes']} "
            f"axioms={nd['axioms']} kernels=({k_summary}) "
            f"tamper_rejected={list(report['tamper_forged_axiom'].keys())}"
        )
    else:
        err = report.get("error") or json.dumps(report, indent=2)
        print(f"[FAIL:{report.get('stage', 'replay')}] {err}", file=sys.stderr)
    return rc


if __name__ == "__main__":
    sys.exit(main())
