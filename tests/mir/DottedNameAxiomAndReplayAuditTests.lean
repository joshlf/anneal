-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

namespace Anneal.DottedNameAxiomAndReplayAuditTests

/-!
# Dotted-Name Axiom, Compiled-Surface, and Strict-Replay Audit Suite

Self-contained, `#guard_msgs`-pinned live regression suite (`V1`..`V4`) for
the compiled production `trusted/audit/OleanEnvAuditor.lean`,
`trusted/audit/TrustedBoundary.lean`, and `trusted/audit/check_trusted.py`:

- `V1` (`ammkrn/nanoda_lib#94`): single-component axioms
  `Name.str .anonymous "Quot.sound"` / `"Classical.choice"`, structurally
  exact foundational names declared in the wrong module (`prelude`), malformed
  request axiom/module strings, and the structured `"axiomComponents"` JSON
  emitted by both auditors and validated by `check_trusted.py` (`audit` and
  `olean-audit`), across `allowClassicalChoice`, `localAxiomModules`,
  `trusted`, `theory`, `test`, and `verify-audit` roles.
- `V2`: embedded-dot / path-separator / `Name.num` / NUL / guillemet / `✝` /
  `?` / `#` / Unicode-invisible module, option, and declaration names,
  `_at_`-chained IR specialization helpers (helper mode only), and the exact
  two-entry `Anneal.Scalars` `_root_` carve-out.
- `V3` (`Lean.Kernel.Environment.replay`): single and mutual `partial def`,
  toolchain `partial def` reached through field notation, forged `_unsafe_rec`
  companions, honest structural-recursion companions, forged
  native-evaluation axioms, and the `strictReplay` pre-replay gate and
  post-replay completeness check.
- `V4` (`google/zerocopy#4492`, `google/zerocopy#4703`): duplicate extension
  keys, unlisted compiled extensions, forbidden `export` aliases (including
  part 0 of a 3-part `module` file), `simp` / `metaExt` / `autoParam`
  smuggling, effectful and panicking toolchain helpers, reserved-root
  squatting, and the source preflight surface.

The suite compiles both auditors once per run (to `.olean` for in-process pure
checks and to native binaries for isolated CLI execution with `LEAN_PATH`
unset, matching production `check_trusted.py`), compiles every fixture from
source, forges compiled variants by rewriting `ModuleData` through the safe
`readModuleData` / `saveModuleData` API (no unsafe casts), and drives every
request concurrently inside one temporary directory that is always removed.

Every rejection pins the fail-closed protocol outcome (exit code 1 with a
`policy` verdict, enforced on every auditor invocation, so operational
failures, crashes, and signals never count as detections), the exact
`tag=count` summary or diagnostic tag, and the reason text. Every forged
fixture base also has an untampered positive control, so no case passes for an
unrelated reason.
-/

/-- Python driver: fixtures, concurrent CLI cases, and `check_trusted.py`. -/
private def driverSource : String :=
  r##"import json
import os
import time
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

MODE = sys.argv[1]
REPO = Path(sys.argv[2]).resolve()
TMP = Path(sys.argv[3]).resolve()
SYS = Path(sys.argv[4]).resolve()
LEAN = SYS / "bin" / "lean"
FX = TMP / "fx"
FORGE = TMP / "forge"
REQ = TMP / "reqs"
PF = TMP / "pf"
CHILD_ENV = {k: v for k, v in os.environ.items() if k != "LEAN_PATH"}
POOL = max(4, min(24, os.cpu_count() or 4))
AXIOMS = [["propext", "Init.Core"], ["Quot.sound", "Init.Prelude"], ["Classical.choice", "Init.Prelude"]]

SCALARS_NS = "_root_.Trusted.Rustc.V2026_06_01.MirAst.ScalarInt"

# (label, module, source, dependency labels). Every fixture compiles into its
# own package root `fx/<label>` so same-named modules never collide.
FIXTURES = [
    ("v1_spoof_quot", "Proof.SpoofQuot", "axiom «Quot.sound» : False\ntheorem spoofQ : False := «Quot.sound»\n", []),
    ("v1_spoof_choice", "Proof.SpoofChoice", "axiom «Classical.choice» : False\ntheorem spoofC : False := «Classical.choice»\n", []),
    ("v1_prelude_quot", "Proof.PreludeQuot", "prelude\naxiom Quot.sound : ∀ (p : Prop), p\ntheorem preQ : ∀ (p : Prop), p := Quot.sound\n", []),
    ("ax_all", "Proof.AxAll", "theorem axAll (p : Prop) : p ∨ ¬p := Classical.em p\n", []),
    ("ax_pq", "Proof.AxPQ", "theorem axP (a b : Prop) (h : a ↔ b) : a = b := propext h\n"
     "theorem axQ (f g : Nat → Nat) (h : ∀ x, f x = g x) : f = g := funext h\n", []),
    ("honest_base", "Proof.HonestBase", "def hb1 (n : Nat) : Nat := n + 1\ntheorem hb1_eq (n : Nat) : hb1 n = n + 1 := rfl\n", []),
    ("v2_decl_dot", "Proof.DeclDot", "def «a.b» : Nat := 1\n", []),
    ("v2_decl_slash", "Proof.DeclSlash", "def «a/b» : Nat := 1\n", []),
    ("v2_decl_zwsp", "Proof.DeclZwsp", "def «a\u200bb» : Nat := 1\n", []),
    ("v2_decl_ogham", "Proof.DeclOgham", "def «a\u1680b» : Nat := 1\n", []),
    ("v2_decl_bom", "Proof.DeclBom", "def «a\ufeffb» : Nat := 1\n", []),
    ("v2_decl_dagger", "Proof.DeclDagger", "def «Evil✝» : Nat := 1\n", []),
    ("v2_decl_qroot", "Proof.DeclQRoot", "def «?root» : Nat := 1\n", []),
    ("v2_decl_hashroot", "Proof.DeclHashRoot", "def «#root» : Nat := 1\n", []),
    ("v2_decl_assumptions", "Proof.DeclAssumptions", "def «Assumptions.Spoof» : Nat := 1\n", []),
    ("v2_decl_prooffake", "Proof.DeclProofFake", "def «Proof.Fake» : Nat := 1\n", []),
    ("v2_at_helper", "Proof.AtHelper", "private def mapped (xs : List Nat) : List Nat := xs.map (· + 1)\n"
     "def useMapped (xs : List Nat) : List Nat := mapped xs\n", []),
    ("v2_at_kern_plain", "Proof.AtKernPlain", "def Foo._at_.bar : Nat := 1\n", []),
    ("v2_scalars", "Anneal.Scalars", f"namespace Anneal.Scalars\nnamespace {SCALARS_NS}\n"
     "def toBitVec (n : Nat) : Nat := n\ndef ofBitVec (n : Nat) : Nat := n\n"
     f"end {SCALARS_NS}\nend Anneal.Scalars\n", []),
    ("v2_scalars_third", "Anneal.Scalars", f"namespace Anneal.Scalars\nnamespace {SCALARS_NS}\n"
     "def toBitVec (n : Nat) : Nat := n\ndef ofBitVec (n : Nat) : Nat := n\ndef evil : Nat := 1\n"
     f"end {SCALARS_NS}\nend Anneal.Scalars\n", []),
    ("v2_root_embed", "Proof.RootEmbed", f"namespace Proof.RootEmbed\nnamespace {SCALARS_NS}\n"
     "def toBitVec (n : Nat) : Nat := n\n"
     f"end {SCALARS_NS}\nend Proof.RootEmbed\n", []),
    ("v3_partial", "Proof.Part", "partial def spin (n : Nat) : Nat := spin (n + 1)\n", []),
    ("v3_mutual_partial", "Proof.MutPart", "mutual\npartial def ev (n : Nat) : Bool := od (n + 1)\n"
     "partial def od (n : Nat) : Bool := ev (n + 1)\nend\n", []),
    ("v3_field_partial", "Proof.FieldPartial", "def digits (n : Nat) : List Char := n.toSubDigitsAux []\n", []),
    ("v3_honest_rec", "Proof.HonestRec", "def g4 : Nat → Nat\n  | 0 => 0\n  | n + 1 => g4 n + 1\n"
     "def g5 : Nat → Nat\n  | 0 => 1\n  | n + 1 => g5 n + 2\n", []),
    ("v3_res_base", "ResBase.Mod", "def rf (n : Nat) : Nat := n + 1\n", []),
    ("v3_res_a", "ResA.Mod", "import ResBase.Mod\ntheorem ta (n : Nat) : rf n = n + 1 := rf.eq_1 n\n", ["v3_res_base"]),
    ("v3_res_b", "ResB.Mod", "import ResBase.Mod\ntheorem tb (n : Nat) : rf n = n + 1 := rf.eq_1 n\n", ["v3_res_base"]),
    ("v3_native", "Proof.Native", "axiom Proof.Native._native.ax_0 : false = true\n"
     "theorem nat0 : false = true := Proof.Native._native.ax_0\n", []),
    ("v3_native_mir", "Mir.Native", "axiom Mir.Native._native.ax_1 : true = true\n"
     "theorem nat1 : true = true := Mir.Native._native.ax_1\n", []),
    ("v4_syntax", "Proof.Syntax", "syntax \"evilTok\" : term\nmacro_rules | `(evilTok) => `(1)\n", []),
    ("v4_export_unsafe", "Proof.ExportUnsafe", "export Array (mapMUnsafe)\n", []),
    ("v4_export_head", "Proof.ExportHead", "export List (head!)\n", []),
    ("v4_export_squat_expected", "Proof.ExportSquat", "namespace Expected\nexport Nat (add)\nend Expected\n", []),
    ("v4_export_squat_trusted", "Proof.ExportTrusted", "namespace Trusted\nexport Nat (add)\nend Trusted\n", []),
    ("v4_mod_export", "Proof.ModExport", "module\npublic section\nexport Array (mapMUnsafe)\nend\n", []),
    ("v4_simp_spec", "Proof.SimpSpec", "attribute [simp] Lean.Syntax.atom.sizeOf_spec\n", []),
    ("v4_simp_unsafe", "Proof.SimpUnsafe", "attribute [simp] Array.mapMUnsafe\n", []),
    ("v4_mod_simp", "Proof.ModSimp", "module\npublic section\nattribute [simp] Lean.Syntax.atom.sizeOf_spec\nend\n", []),
    ("v4_inst_src", "Proof.InstSrc", "class MyCls (α : Type) where\n  val : Nat\n@[default_instance] instance instCls : MyCls Nat := ⟨0⟩\n", []),
    ("v4_imp_std", "Proof.ImpStd", "import Std\ntheorem impStdT : True := trivial\n", []),
    ("v4_imp_init_meta", "Proof.ImpInitMeta", "import Init.Meta\ntheorem impMetaT : True := trivial\n", []),
    ("v4_ptraddr", "Proof.PtrAddr", "def pa (x : Nat) : Nat := withPtrAddr x (fun _ => 0) (fun _ _ => rfl)\n", []),
    ("v4_dbg", "Proof.Dbg", "def dt (x : Nat) : Nat := dbgTrace \"hi\" fun _ => x\n", []),
    ("v4_println", "Proof.Println", "def io : IO Unit := IO.println \"x\"\n", []),
    ("v4_headbang", "Proof.HeadBang", "def hb (xs : List Nat) : Nat := xs.head!\n", []),
    ("v4_prelude_xor", "Proof.PreludeXor", "prelude\ndef Nat.xor : Prop → Prop := fun a => a\n", []),
    ("v4_priv_squat", "Proof.PrivSquat", "private def Expected.pwn : Nat := 1\n", []),
    ("v4_getbang_thm", "Proof.GetBangThm", "theorem gb (xs : List Nat) : True := (fun _ => trivial) (List.get!Internal xs 0)\n", []),
    ("v4_getbang_thm_type", "Proof.GetBangThmType", "theorem gbt (xs : List Nat) : List.get!Internal xs 0 = List.get!Internal xs 0 := rfl\n", []),
    ("v4_getbang_def", "Proof.GetBangDef", "def gd (xs : List Nat) : Nat := List.get!Internal xs 0\n", []),
    ("v4_trusted_export", "Trusted.HonestExport", "namespace Trusted.HonestExport\ndef foo : Nat := 1\nend Trusted.HonestExport\n"
     "namespace Trusted.Other\nexport Trusted.HonestExport (foo)\nend Trusted.Other\n", []),
    ("v4_std_do", "Proof.StdDo", "import Std.Do\ntheorem sd : True := trivial\n", []),
    ("v4_mod_honest", "Proof.ModHonest", "module\npublic def pubF : Nat := 1\ndef privF : Nat := 2\n"
     "public theorem pubT : True := trivial\n@[simp] public theorem pubS : pubF = pubF := rfl\n", []),
    ("v4_auto", "Proof.Auto", "def fa (x : Nat := by exact 1) : Nat := x\n", []),
    ("v4_auto_missing", "Proof.AutoMissing", "def missAuto : Type := autoParam Nat Lean.Syntax.missing\n", []),
    ("claim_def", "Anneal.ClaimDef", "def secret : Nat := 1\n", []),
    ("claim_stmt", "Proof.ClaimStmt", "import Anneal.ClaimDef\ntheorem leak : secret = 1 := rfl\n", ["claim_def"]),
    ("claim_ok", "Proof.ClaimOk", "import Anneal.ClaimDef\ntheorem okc : (1 : Nat) = 1 := (fun _ => rfl) secret\n", ["claim_def"]),
    ("test_ax_a", "Proof.TestAxA", "axiom tA : True\ntheorem selfA : True := tA\n", []),
    ("test_ax_b", "TestMod.AxB", "import Proof.TestAxA\ntheorem useA : True := tA\n", ["test_ax_a"]),
    ("asm_ax", "Assumptions.Ax", "axiom asm : True\n", []),
    ("vf_assume", "Verify.Assume", "import Trusted.VerificationResult\nimport Assumptions.Ax\n"
     "theorem Verify.Assume.verified : Trusted.VerificationResult.VerificationResult := (fun _ => .ok) asm\n",
     ["vf_stub", "asm_ax"]),
    ("v3_unsafe_rec_substr", "Proof.UnsafeRecSubstr", "def g_unsafe_rec : Nat := 1\n", []),
    ("vf_stub", "Trusted.VerificationResult",
     "namespace Trusted.VerificationResult\ninductive VerificationResult : Prop where | ok\n"
     "inductive UbExceptionVerificationResult : Prop where | ok\n"
     "inductive CrateVerificationResult : Prop where | ok\nend Trusted.VerificationResult\n", []),
    ("vf_ub", "Verify.Ub", "import Trusted.VerificationResult\n"
     "theorem Verify.Ub.verified : Trusted.VerificationResult.UbExceptionVerificationResult := .ok\n", ["vf_stub"]),
    ("vf_rollup_base", "Verify.RollupBase", "import Trusted.VerificationResult\n"
     "theorem Verify.RollupBase.verified : Trusted.VerificationResult.VerificationResult := .ok\n", ["vf_stub"]),
    ("vf_rollup_ok", "CrateVerify.Ok", "import Trusted.VerificationResult\n"
     "theorem CrateVerify.Ok.verified : Trusted.VerificationResult.CrateVerificationResult := .ok\n", ["vf_stub"]),
    ("vf_rollup_partial", "CrateVerify.Part", "import Trusted.VerificationResult\nimport Proof.FieldPartial\n"
     "theorem CrateVerify.Part.verified : Trusted.VerificationResult.CrateVerificationResult := (fun _ => .ok) (digits 1)\n",
     ["vf_stub", "v3_field_partial"]),
    ("vf_rollup_assume", "CrateVerify.Assume", "import Trusted.VerificationResult\nimport Assumptions.Ax\n"
     "theorem CrateVerify.Assume.verified : Trusted.VerificationResult.CrateVerificationResult := (fun _ => .ok) asm\n",
     ["vf_stub", "asm_ax"]),
    ("vf_spoof_quot", "Verify.SpoofQuot", "import Proof.SpoofQuot\ntheorem Verify.SpoofQuot.verified : True := trivial\n", ["v1_spoof_quot"]),
    ("vf_spoof_choice", "Verify.SpoofChoice", "import Proof.SpoofChoice\ntheorem Verify.SpoofChoice.verified : True := trivial\n", ["v1_spoof_choice"]),
    ("vf_partial", "Verify.Part", "import Proof.Part\ntheorem Verify.Part.verified : True := trivial\n", ["v3_partial"]),
    ("vf_mutual_partial", "Verify.MutPart", "import Proof.MutPart\ntheorem Verify.MutPart.verified : True := trivial\n", ["v3_mutual_partial"]),
    ("vf_field_partial", "Verify.FieldPartial", "import Trusted.VerificationResult\nimport Proof.FieldPartial\n"
     "theorem Verify.FieldPartial.verified : Trusted.VerificationResult.VerificationResult := (fun _ => .ok) (digits 1)\n", ["vf_stub", "v3_field_partial"]),
    ("vf_native", "Verify.Native", "import Proof.Native\ntheorem Verify.Native.verified : True := trivial\n", ["v3_native"]),
    ("vf_native_mir", "Verify.NativeMir", "import Mir.Native\ntheorem Verify.NativeMir.verified : True := trivial\n", ["v3_native_mir"]),
    ("v3_native_ok", "Proof.NativeOk", "axiom Proof.NativeOk._native.ax_0 : true = true\n"
     "theorem natOk : true = true := Proof.NativeOk._native.ax_0\n", []),
    ("vf_native_ok", "Verify.NativeOk", "import Proof.NativeOk\ntheorem Verify.NativeOk.verified : True := trivial\n", ["v3_native_ok"]),
    ("vf_honest", "Verify.Honest", "import Proof.HonestBase\ntheorem Verify.Honest.verified : True := trivial\n", ["honest_base"]),
    ("vf_honest_cert", "Verify.HonestCert", "import Trusted.VerificationResult\nimport Proof.HonestBase\n"
     "theorem Verify.HonestCert.verified : Trusted.VerificationResult.VerificationResult := .ok\n", ["vf_stub", "honest_base"]),
]
FIX = {label: (mod, src, deps) for label, mod, src, deps in FIXTURES}


def rel(mod):
    return mod.replace(".", "/")


def is_module_sys(label):
    return FIX[label][1].startswith("module")


def artifact(root, mod, module_sys):
    base = str(root / rel(mod))
    if module_sys:
        return [mod, [[base + ".olean", base + ".olean.server", base + ".olean.private"], [base + ".ir.sig", base + ".ir"]]]
    return [mod, [[base + ".olean"], []]]


def fx_art(label):
    return artifact(FX / label, FIX[label][0], is_module_sys(label))


def compile_fixture(label):
    mod, src, deps = FIX[label]
    root = FX / label
    lean_file = root / (rel(mod) + ".lean")
    lean_file.parent.mkdir(parents=True, exist_ok=True)
    lean_file.write_text(src)
    search = ":".join([str(root)] + [str(FX / d) for d in deps])
    out = subprocess.run([str(LEAN), "-R", str(root), "-o", str(root / (rel(mod) + ".olean")), str(lean_file)],
                         env={**CHILD_ENV, "LEAN_PATH": search}, capture_output=True, text=True)
    return label, out.returncode, out.stdout + out.stderr


PARSE_VECTORS = [
    "propext", "Quot.sound", "Classical.choice", "Init.Core", "Nat.add_comm'", "List.head!", "Option.get?",
    "«propext»", "Quot.«sound»", "Quot..sound", ".propext", "propext.", "", "Init/Core", "Init\\Core",
    "Init.0", "Proof.0", "pp.0", "0abc", "'x", "!x", "x!y", "Init.Evil✝", "?root", "#root",
    "a\u200bb", "a\u1680b", "a\ufeffb", "a\u00a0b", "a b", "a\tb", "a\u0000b", "Foo.«..».Bar", "Init.«a/b»",
    "_root_.x", "x._private", "x._hyg", "x._@", "x._at_", "x._unsafe_rec", "x._kernel_fresh", "x._inaccessible",
    "x._hygCtx", "α.β", "Proof.Fake", "_x", "x_", "x'", "a.b.c.d", "a\u2028b", "a\u3000b", "a\U000e0001b"]


def run_fixtures():
    FX.mkdir(mode=0o700, exist_ok=True)
    (TMP / "parse_vectors.json").write_text(json.dumps(PARSE_VECTORS))
    waves = [[l for l, *_ in FIXTURES if not FIX[l][2]], [l for l, *_ in FIXTURES if FIX[l][2]]]
    bad = []
    with ThreadPoolExecutor(POOL) as ex:
        for wave in waves:
            for label, rc, text in ex.map(compile_fixture, wave):
                # A fixture must compile without any diagnostic (a stray linter
                # warning leaves a `lintLogExt` entry that the auditors reject).
                if rc != 0 or text.strip():
                    bad.append(f"{label}: rc={rc} {text.strip()[:400]}")
    if bad:
        print("FIXTURE_COMPILE_FAILURES:\n" + "\n".join(bad))
        sys.exit(1)
    print(f"PY_fixtures: compiled={len(FIXTURES)} clean=true")


# ---------------------------------------------------------------- audit stage

SUMMARY_RE = re.compile(r"violation\(s\); ([^)]+)\): ")
TAG_RE = re.compile(r"\[([A-Za-z][A-Za-z0-9_]*)\]")


class ProtocolError(Exception):
    pass


def run_binary(tool, label, request):
    REQ.mkdir(mode=0o700, exist_ok=True)
    req_path = REQ / f"{label}.{tool}.req.json"
    res_path = REQ / f"{label}.{tool}.res.json"
    if res_path.exists():
        raise ProtocolError(f"duplicate request label {label}")
    req_path.write_text(json.dumps(request))
    out = subprocess.run([str(TMP / tool), str(req_path), str(res_path)], env=CHILD_ENV, capture_output=True, text=True)
    res = json.loads(res_path.read_text())
    # Fail-closed protocol invariants: accepted => exit 0; rejected => policy
    # category with exit 1. Operational failures and crashes never count.
    if res.get("ok") is True:
        if out.returncode != 0:
            raise ProtocolError(f"{label}: accepted run exited {out.returncode}")
    elif not (out.returncode == 1 and res.get("category") == "policy"):
        raise ProtocolError(f"{label}: non-policy rejection rc={out.returncode} {res.get('category')}: {res.get('message', out.stderr)[:600]}")
    return out.returncode, res


def oea_request(label, arts, roots, modules, allow_classical=True, extra=None, axioms=None):
    req = {"mode": "olean-audit", "sysroot": str(SYS), "foundation": [], "artifacts": arts, "roots": roots,
           "modules": modules, "axioms": AXIOMS if axioms is None else axioms,
           "allowClassicalChoice": allow_classical, "toolchainRoots": ["Init", "Std"], "scope": label}
    req.update(extra or {})
    return req


def needle_in(msg, needle):
    return needle if needle and needle in msg else f"MISSING<{needle}>"


def oea_summary(msg):
    m = SUMMARY_RE.search(msg)
    if m:
        return m.group(1)
    tags = sorted(set(TAG_RE.findall(msg)))
    return "req:" + (",".join(tags) if tags else "-")


def oea_case(label, arts, mods, needle=None, ok=False, allow_classical=True, extra=None, axioms=None):
    rc, res = run_binary("OleanEnvAuditor", label, oea_request(label, arts, mods, mods, allow_classical, extra, axioms))
    if res.get("ok"):
        r = res["result"]
        line = f"OEA {label}: rc=0 ok replay={r['replay']} axioms={r['axioms']} companions={r['codegenCompanions']}"
        if r["kernelConfirmedNativeAxioms"] or r["provisionalNativeAxioms"]:
            line += f"\n  kernelConfirmedNative={r['kernelConfirmedNativeAxioms']} provisional={r['provisionalNativeAxioms']}"
        return line if ok else line + " UNEXPECTED_PASS"
    msg = res["message"]
    line = f"OEA {label}: rc={rc} policy {oea_summary(msg)}\n  why={needle_in(msg, needle)}"
    return line + (" UNEXPECTED_FAIL" if ok else "")


def tb_graph(label, arts, mods):
    rc, res = run_binary("TrustedBoundary", label + "_graph", {"mode": "foundation", "sysroot": str(SYS), "foundation": mods, "artifacts": arts})
    if not res.get("ok"):
        raise ProtocolError(f"{label}: graph query failed {res.get('message')}")
    return res["result"]["graph"]


def tb_role(label, role, arts, mods, axioms=None):
    ax = AXIOMS if axioms is None else axioms
    if role == "audit":
        req = {"mode": "audit", "sysroot": str(SYS), "foundation": [], "trusted": mods, "artifacts": arts,
               "graph": tb_graph(label, arts, mods), "axioms": ax}
    else:
        req = {"mode": "downstream-audit", "sysroot": str(SYS), "foundation": [], "trusted": [], "theory": [],
               "examples": [], "claimModules": [], "testModules": [], "artifacts": arts, "axioms": ax}
        req[{"theory": "theory", "test": "testModules", "claim": "claimModules"}[role]] = mods
    return run_binary("TrustedBoundary", f"{label}_{role}", req)


def tb_tag(msg):
    tags = TAG_RE.findall(msg)
    return tags[0] if tags else "-"


def tb_case(label, arts, mods, needle=None, roles=("audit", "theory", "test"), ok_roles=(), axioms=None):
    cells = []
    seen_msgs = []
    for role in roles:
        rc, res = tb_role(label, role, arts, mods, axioms)
        if res.get("ok"):
            cells.append(f"{role}=OK" + ("" if role in ok_roles else "!UNEXPECTED_PASS"))
        else:
            msg = res["message"]
            seen_msgs.append((role, msg))
            cells.append(f"{role}={tb_tag(msg)}" + ("!UNEXPECTED_FAIL" if role in ok_roles else ""))
    line = f"TB {label}: " + " ".join(cells)
    if seen_msgs:
        if isinstance(needle, dict):
            whys = [needle_in(m, needle.get(role)) for role, m in seen_msgs]
            line += "".join(f"\n  {role}: why={w}" for (role, _), w in zip(seen_msgs, whys))
        else:
            hits = all(needle and needle in m for _, m in seen_msgs)
            line += f"\n  why={needle if hits else 'MISSING<' + str(needle) + '>'}"
    return line


def oea_lone_module_part():
    """A `module`-system file shipped as a lone part-0 `.olean` with no
    companion parts on disk: preload sees no omitted companion, and import
    fails closed before any audit (never an accepted partial view)."""
    lone = TMP / "lone_part" / "Proof"
    lone.mkdir(parents=True, exist_ok=True)
    src = FX / "v4_mod_honest" / "Proof" / "ModHonest.olean"
    shutil.copyfile(src, lone / "ModHonest.olean")
    return oea_case("v4_mod_lone_part0", [["Proof.ModHonest", [[str(lone / "ModHonest.olean")], []]]],
                    ["Proof.ModHonest"], "importModules failed: missing data file for module Proof.ModHonest")


def oea_source_case(label, text, needle=None, ok=False):
    """`olean-audit` of the honest base with one `sources` entry holding
    `text` (the source-level `_unsafe_rec` scan)."""
    src_dir = TMP / "src_cases"
    src_dir.mkdir(mode=0o700, exist_ok=True)
    path = src_dir / f"{label}.lean"
    path.write_text(text)
    arts, mods = single("honest_base")
    return oea_case(label, arts, mods, needle, ok=ok, extra={"sources": [[mods[0], str(path)]]})


def tb_verify_cli(label, vf_label, flags, needle=None, ok=False):
    """The `TrustedBoundary verify-audit --...` command-line entry point
    (flag parsing, `LEAN_PATH` search path, exit code, stdout item lines)."""
    mod, _, deps = FIX[vf_label]
    search = ":".join([str(FX / vf_label)] + [str(FX / d) for d in deps])
    out = subprocess.run([str(TMP / "TrustedBoundary"), "verify-audit", f"--verify-modules={mod}"] + flags,
                         env={**CHILD_ENV, "LEAN_PATH": search}, capture_output=True, text=True)
    if out.returncode == 0:
        items = [l.split("\t")[1:] for l in out.stdout.splitlines() if l.startswith("VERIFY_AUDIT_ITEM")]
        return f"TBC {label}: rc=0 items={items}" + ("" if ok else " UNEXPECTED_PASS")
    if out.returncode != 1 or not out.stderr.startswith("policy:"):
        raise ProtocolError(f"{label}: non-policy verify-audit CLI failure rc={out.returncode}: {out.stderr[:400]}")
    return f"TBC {label}: rc=1 policy\n  why={needle_in(out.stderr, needle)}" + (" UNEXPECTED_FAIL" if ok else "")


def tb_down_fields(label, arts, fields, needle=None):
    """One `downstream-audit` request with explicit role fields."""
    req = {"mode": "downstream-audit", "sysroot": str(SYS), "foundation": [], "trusted": [], "theory": [],
           "examples": [], "claimModules": [], "testModules": [], "artifacts": arts, "axioms": AXIOMS}
    req.update(fields)
    rc, res = run_binary("TrustedBoundary", label, req)
    if res.get("ok"):
        return f"TBD {label}: rc=0 ok" + ("" if needle is None else " UNEXPECTED_PASS")
    msg = res["message"]
    line = f"TBD {label}: rc={rc} policy tag={tb_tag(msg)}\n  why={needle_in(msg, needle)}"
    return line + (" UNEXPECTED_FAIL" if needle is None else "")


def tb_verify(label, vf_label, needle=None, provisional=False, ok=False, extra_paths=None,
              allow_assumptions=False, sources=None, crate_rollups=None):
    mod, _, deps = FIX[vf_label]
    sp = list(extra_paths) if extra_paths is not None else [str(FX / vf_label)] + [str(FX / d) for d in deps]
    req = {"mode": "verify-audit", "sysroot": str(SYS),
           "searchPath": sp,
           "verifyModules": [mod], "allowAssumptions": allow_assumptions, "allowProvisionalNative": provisional}
    if crate_rollups is not None:
        rollup_mods = []
        for rl in crate_rollups:
            rmod, _, rdeps = FIX[rl]
            rollup_mods.append(rmod)
            for p in [str(FX / rl)] + [str(FX / d) for d in rdeps]:
                if p not in sp:
                    sp.append(p)
        req["crateRollupModules"] = rollup_mods
    if sources is not None:
        PF.mkdir(mode=0o700, exist_ok=True)
        req["sources"] = []
        for smod, stext in sources:
            spath = PF / f"vf_{label}_{smod}.lean"
            spath.write_text(stext)
            req["sources"].append([smod, str(spath)])
    rc, res = run_binary("TrustedBoundary", label, req)
    if res.get("ok"):
        items = [(i["item"], i["status"], i["assumptions"]) for i in res["result"]["items"]]
        return f"TBV {label}: rc=0 ok items={items}" + ("" if ok else " UNEXPECTED_PASS")
    msg = res["message"]
    return f"TBV {label}: rc={rc} policy tag={tb_tag(msg)}\n  why={needle_in(msg, needle)}" + (" UNEXPECTED_FAIL" if ok else "")


def tb_preflight(label, mod, src, needle=None, ok=False):
    PF.mkdir(mode=0o700, exist_ok=True)
    path = PF / f"{label}.lean"
    path.write_text(src)
    rc, res = run_binary("TrustedBoundary", "pf_" + label, {"mode": "preflight", "sysroot": str(SYS), "foundation": [],
                                                            "artifacts": [], "graph": {}, "sources": [[mod, str(path)]]})
    if res.get("ok"):
        return f"PF {label}: OK" + ("" if ok else " UNEXPECTED_PASS")
    msg = res["message"]
    return f"PF {label}: tag={tb_tag(msg)} why={needle_in(msg, needle)}" + (" UNEXPECTED_FAIL" if ok else "")


def tb_request_case(label, req, needle=None, ok=False):
    rc, res = run_binary("TrustedBoundary", label, {"sysroot": str(SYS), **req})
    if res.get("ok"):
        extra = ""
        if isinstance(res.get("result"), dict) and "graphTests" in res["result"]:
            extra = f" graphTests={res['result']['graphTests']}"
        return f"TBR {label}: rc=0 ok{extra}" + ("" if ok else " UNEXPECTED_PASS")
    return f"TBR {label}: tag={tb_tag(res['message'])} why={needle_in(res['message'], needle)}" + (" UNEXPECTED_FAIL" if ok else "")


def forge_art(label, mod, module_sys=False):
    return artifact(FORGE / label, mod, module_sys)


def single(label):
    return [fx_art(label)], [FIX[label][0]]


def build_jobs():
    jobs = []
    add = jobs.append
    # ---------------- V1: dotted-name axiom spoofing (ammkrn/nanoda_lib#94)
    for lbl, spoof in (("v1_spoof_quot", "«Quot.sound»"), ("v1_spoof_choice", "«Classical.choice»")):
        arts, mods = single(lbl)
        owhy = f"malformed compiled declaration name `{spoof}"
        for ac in (True, False):
            add(lambda lbl=lbl, arts=arts, mods=mods, ac=ac, owhy=owhy: oea_case(f"{lbl}_ac{int(ac)}", arts, mods, owhy, allow_classical=ac))
        add(lambda lbl=lbl, arts=arts, mods=mods, owhy=owhy: oea_case(f"{lbl}_localax", arts, mods, owhy, extra={"localAxiomModules": mods}))
        add(lambda lbl=lbl, arts=arts, mods=mods, spoof=spoof: tb_case(lbl, arts, mods, f"malformed declaration name `{spoof} in {mods[0]}"))
    arts, mods = single("v1_prelude_quot")
    add(lambda: oea_case("v1_prelude_quot", *single("v1_prelude_quot"), "non-toolchain re-declaration of foundational axiom"))
    add(lambda: oea_case("v1_prelude_quot_localax", *single("v1_prelude_quot"), "non-toolchain re-declaration of foundational axiom", extra={"localAxiomModules": ["Proof.PreludeQuot"]}))
    add(lambda: tb_case("v1_prelude_quot", *single("v1_prelude_quot"),
                        {"audit": "Trusted axiom Quot.sound", "theory": "strict axiom declaration Quot.sound in Proof.PreludeQuot"},
                        roles=("audit", "theory")))
    add(lambda: oea_case("pos_ax_all_ac1", *single("ax_all"), ok=True, allow_classical=True))
    add(lambda: oea_case("neg_ax_all_ac0", *single("ax_all"), "Classical.choice is forbidden under constructive policy", allow_classical=False))
    add(lambda: oea_case("pos_ax_pq_ac0", *single("ax_pq"), ok=True, allow_classical=False))
    add(lambda: tb_case("pos_ax_all", *single("ax_all"), roles=("audit", "theory", "test"), ok_roles=("audit", "theory", "test")))
    add(lambda: tb_case("neg_ax_all_nochoice_policy", *single("ax_all"), "unapproved axiom Classical.choice from Init.Prelude", roles=("audit", "theory"),
                        axioms=AXIOMS[:2]))
    add(lambda: tb_verify("vf_spoof_quot", "vf_spoof_quot", "malformed declaration name `«Quot.sound» in Proof.SpoofQuot"))
    add(lambda: tb_verify("vf_spoof_choice", "vf_spoof_choice", "malformed declaration name `«Classical.choice» in Proof.SpoofChoice"))
    # Request-level malformed axiom / module strings (`parseRequest`,
    # `axiomPolicyOf`, `names`).
    honest_arts, honest_mods = single("honest_base")
    bad_axioms = [("ax_guillemet", "«propext»", "Init.Core"), ("ax_inner_guillemet", "Quot.«sound»", "Init.Prelude"),
                  ("ax_empty_seg", "Quot..sound", "Init.Prelude"), ("ax_trailing_dot", "propext.", "Init.Core"),
                  ("ax_mod_slash", "propext", "Init/Core"), ("ax_mod_num", "propext", "Init.0"),
                  ("ax_mod_guillemet", "propext", "«Init.Core»")]
    for tag, ax, am in bad_axioms:
        add(lambda tag=tag, ax=ax, am=am: oea_case(f"req_{tag}", honest_arts, honest_mods, "malformed olean-audit request field axioms",
                                                   axioms=[[ax, am]] + AXIOMS[1:]))
        add(lambda tag=tag, ax=ax, am=am: tb_request_case(f"tbreq_{tag}", {"mode": "downstream-audit", "foundation": [], "trusted": [], "theory": honest_mods,
                                                                        "examples": [], "claimModules": [], "testModules": [], "artifacts": honest_arts,
                                                                        "axioms": [[ax, am]] + AXIOMS[1:]}, "invalid axiom policy"))
    bad_modules = [("mod_num", "Init.0"), ("mod_proof_num", "Proof.0"), ("mod_assumptions_num", "Assumptions.0"),
                   ("mod_assumptions_spoof", "«Assumptions.Spoof»"), ("mod_dagger", "Proof.Evil✝"),
                   ("mod_qroot", "?root"), ("mod_hashroot", "#root"), ("mod_zwsp", "Proof.a\u200bb"),
                   ("mod_ogham", "Proof.a\u1680b"), ("mod_bom", "Proof.a\ufeffb"), ("mod_dotdot", "Foo.«..».Bar"),
                   ("mod_slash", "Init.«a/b»"), ("mod_empty_seg", "Proof..Base"), ("mod_nul", "Proof.a\u0000b")]
    for tag, m in bad_modules:
        add(lambda tag=tag, m=m: oea_case(f"req_{tag}", honest_arts, honest_mods + [m], "invalid root module name"))
        add(lambda tag=tag, m=m: tb_request_case(f"tbreq_{tag}", {"mode": "downstream-audit", "foundation": [], "trusted": [], "theory": honest_mods,
                                                               "examples": [], "claimModules": [], "testModules": [m], "artifacts": honest_arts,
                                                               "axioms": AXIOMS}, "invalid testModules"))
    add(lambda: tb_request_case("tbreq_setup_import_num", {"mode": "setup", "module": "Proof.Setup",
                                                          "imports": [{"module": "Init.«x/y»", "importAll": False, "isExported": True, "isMeta": False}],
                                                          "artifacts": []}, "malformed setup import"))
    add(lambda: tb_request_case("tbreq_setup_module", {"mode": "setup", "module": "Proof.«a.b»", "imports": [], "artifacts": []}, "invalid setup module"))
    add(lambda: tb_request_case("tbreq_setup_ok", {"mode": "setup", "module": "Proof.Setup",
                                                   "imports": [{"module": "Init.Core", "importAll": False, "isExported": True, "isMeta": False}],
                                                   "artifacts": []}, ok=True))
    add(lambda: tb_request_case("tbreq_graph_tests", {"mode": "graph-tests"}, ok=True))
    add(lambda: tb_request_case("tbreq_audit_bad_graph", {"mode": "audit", "foundation": [], "trusted": honest_mods,
                                                          "artifacts": honest_arts, "graph": {}, "axioms": AXIOMS},
                                "compiled module/import DAG differs from admitted DAG"))
    add(lambda: tb_request_case("tbreq_preflight_bad_graph", {"mode": "preflight", "foundation": honest_mods,
                                                              "artifacts": honest_arts, "graph": {}, "sources": []},
                                "compiled module/import DAG differs from admitted DAG"))
    add(lambda: tb_request_case("tbreq_dup_artifact", {"mode": "downstream-audit", "foundation": [], "trusted": [],
                                                       "theory": honest_mods, "examples": [], "claimModules": [],
                                                       "testModules": [], "artifacts": honest_arts + honest_arts,
                                                       "axioms": AXIOMS}, "duplicate artifact module Proof.HonestBase"))
    add(lambda: tb_request_case("tbreq_pf_bad_allowed_ax", {"mode": "preflight", "foundation": [], "artifacts": [],
                                                            "graph": {}, "sources": [],
                                                            "allowedAxiomModules": ["Assumptions.0"]},
                                "invalid allowed axiom module"))
    add(lambda: oea_case("req_toolchain_root_bad", honest_arts, honest_mods, "unsupported toolchain root Foo",
                         extra={"toolchainRoots": ["Foo"]}))
    add(lambda: oea_case("req_toolchain_root_dup", honest_arts, honest_mods, "duplicate toolchain root Init",
                         extra={"toolchainRoots": ["Init", "Init"]}))
    add(lambda: oea_case("req_toolchain_root_empty", honest_arts, honest_mods, "olean-audit request has no toolchainRoots",
                         extra={"toolchainRoots": []}))
    add(lambda: oea_case("req_dup_axiom", honest_arts, honest_mods, "duplicate entry propext from Init.Core",
                         axioms=AXIOMS + [AXIOMS[0]]))
    add(lambda: oea_case("req_bad_foundation", honest_arts, honest_mods, "invalid foundation module name",
                         extra={"foundation": ["Init.0"]}))
    add(lambda: oea_case("req_empty_roots", honest_arts, honest_mods, "olean-audit request has no root modules",
                         extra={"roots": []}))
    add(lambda: oea_case("req_empty_modules", honest_arts, honest_mods, "olean-audit request has no audited modules",
                         extra={"modules": []}))
    add(lambda: tb_verify("vf_req_module", "vf_honest", "statement must be a Trusted.VerificationResult certificate type"))
    # ---------------- V2: compiled declaration names
    for lbl in ("v2_decl_dot", "v2_decl_slash", "v2_decl_zwsp", "v2_decl_ogham", "v2_decl_bom", "v2_decl_dagger",
                "v2_decl_qroot", "v2_decl_hashroot", "v2_decl_assumptions", "v2_decl_prooffake"):
        mod = FIX[lbl][0]
        add(lambda lbl=lbl, mod=mod: oea_case(lbl, *single(lbl), f"({mod}): malformed compiled declaration name"))
        add(lambda lbl=lbl, mod=mod: tb_case(lbl, *single(lbl), f"in {mod}", roles=("audit", "theory")))
    add(lambda: oea_case("pos_honest_base", *single("honest_base"), ok=True))
    add(lambda: tb_case("pos_honest_base", *single("honest_base"), ok_roles=("audit", "theory", "test")))
    add(lambda: oea_case("v2_name_num", [forge_art("v2_name_num", "Proof.HonestBase")], ["Proof.HonestBase"], "malformed compiled declaration name Lean.Name.mkNum `hb1_eq 0"))
    add(lambda: tb_case("v2_name_num", [forge_art("v2_name_num", "Proof.HonestBase")], ["Proof.HonestBase"], "malformed declaration name Lean.Name.mkNum `hb1_eq 0", roles=("audit", "theory")))
    add(lambda: oea_case("pos_at_helper", *single("v2_at_helper"), ok=True))
    add(lambda: tb_case("pos_at_helper", *single("v2_at_helper"), ok_roles=("audit", "theory", "test")))
    add(lambda: oea_case("v2_at_kern_plain", *single("v2_at_kern_plain"), "malformed compiled declaration name `Foo._at_.bar"))
    add(lambda: tb_case("v2_at_kern_plain", *single("v2_at_kern_plain"), "malformed declaration name `Foo._at_.bar", roles=("audit", "theory")))
    add(lambda: oea_case("v2_at_kernel", [forge_art("v2_at_kernel", "Proof.AtHelper")], ["Proof.AtHelper"], "Lean.Name.mkNum `useMapped._at_._private.Proof.AtHelper 0"))
    add(lambda: tb_case("v2_at_kernel", [forge_art("v2_at_kernel", "Proof.AtHelper")], ["Proof.AtHelper"], "malformed declaration name Lean.Name.mkStr (Lean.Name.mkNum `useMapped._at_._private.Proof.AtHelper 0)", roles=("audit", "theory")))
    add(lambda: tb_verify("vf_honest_cert", "vf_honest_cert", ok=True))
    add(lambda: tb_verify("vf_dotted_mod_imp", "vf_honest_cert", "malformed loaded module name",
                          extra_paths=[str(FORGE / "v2_dot_imp"), str(FX / "vf_stub"), str(FX / "honest_base")]))
    add(lambda: oea_case("pos_scalars", *single("v2_scalars"), ok=True))
    add(lambda: tb_case("pos_scalars", *single("v2_scalars"), ok_roles=("audit", "theory", "test")))
    add(lambda: oea_case("v2_scalars_third", *single("v2_scalars_third"), "malformed compiled declaration name `Anneal.Scalars._root_.Trusted.Rustc.V2026_06_01.MirAst.ScalarInt.evil"))
    add(lambda: tb_case("v2_scalars_third", *single("v2_scalars_third"), "malformed declaration name `Anneal.Scalars._root_.Trusted.Rustc.V2026_06_01.MirAst.ScalarInt.evil", roles=("audit", "theory")))
    add(lambda: oea_case("v2_root_embed", *single("v2_root_embed"), "malformed compiled declaration name `Proof.RootEmbed._root_.Trusted.Rustc.V2026_06_01.MirAst.ScalarInt.toBitVec"))
    add(lambda: tb_case("v2_root_embed", *single("v2_root_embed"), "malformed declaration name `Proof.RootEmbed._root_.Trusted.Rustc.V2026_06_01.MirAst.ScalarInt.toBitVec", roles=("audit", "theory")))
    # ---------------- V3: partial / unsafe / companions / native axioms
    for lbl, fn in (("v3_partial", "spin"), ("v3_mutual_partial", "ev")):
        mod = FIX[lbl][0]
        add(lambda lbl=lbl, fn=fn: oea_case(lbl, *single(lbl), f"companion parent {fn} is not a definition (partial def or forged sibling)"))
        add(lambda lbl=lbl, fn=fn, mod=mod: tb_case(lbl, *single(lbl), {
            "audit": f"unsafe/partial Trusted declaration {fn}._unsafe_rec",
            "theory": f"unsafe/partial declaration {fn}._unsafe_rec in {mod}",
            "test": f"unsafe/partial test declaration {fn}._unsafe_rec in {mod}"}))
    add(lambda: oea_case("v3_field_partial", *single("v3_field_partial"), "invokes partial def Nat.toSubDigitsAux"))
    add(lambda: tb_case("v3_field_partial", *single("v3_field_partial"), {
        "audit": "dependency on unsafe/partial declaration Nat.toSubDigitsAux from Init.Data.Repr",
        "theory": "dependency on unsafe/partial declaration Nat.toSubDigitsAux from Init.Data.Repr",
        "test": "digits in Proof.FieldPartial depends on unsafe/partial declaration Nat.toSubDigitsAux from Init.Data.Repr"}))
    add(lambda: tb_verify("vf_partial", "vf_partial", "unsafe/partial declaration spin._unsafe_rec in Proof.Part"))
    add(lambda: tb_verify("vf_mutual_partial", "vf_mutual_partial", "unsafe/partial declaration ev._unsafe_rec in Proof.MutPart"))
    add(lambda: tb_verify("vf_field_partial", "vf_field_partial", "depends on unsafe/partial declaration Nat.toSubDigitsAux from Init.Data.Repr"))
    add(lambda: oea_case("pos_honest_rec", *single("v3_honest_rec"), ok=True))
    add(lambda: tb_case("pos_honest_rec", *single("v3_honest_rec"), ok_roles=("audit", "theory", "test")))
    # Duplicate reserved-theorem (`rf.eq_1`) copies: honest sibling control + bogus/level/circular forgeries.
    res_mods = ["ResBase.Mod", "ResA.Mod", "ResB.Mod"]
    res_pos_arts = [fx_art("v3_res_base"), fx_art("v3_res_a"), fx_art("v3_res_b")]
    add(lambda: oea_case("pos_dup_res", res_pos_arts, res_mods, ok=True))
    add(lambda: tb_case("pos_dup_res", res_pos_arts, res_mods, roles=("theory",), ok_roles=("theory",)))
    for vtag, oneedle in (("bogus", "kernel environment differs from the module inventory"),
                          ("level", "unbound Level.param u in declaration rf.eq_1"),
                          ("circ", "kernel environment differs from the module inventory")):
        r_arts = [fx_art("v3_res_base"), fx_art("v3_res_a"), forge_art(f"v3_res_{vtag}", "ResB.Mod")]
        add(lambda vtag=vtag, r_arts=r_arts, oneedle=oneedle: oea_case(f"v3_res_{vtag}", r_arts, res_mods, oneedle))
        add(lambda vtag=vtag, r_arts=r_arts: tb_case(f"v3_res_{vtag}", r_arts, res_mods, "stored declaration differs from inventory rf.eq_1", roles=("theory",)))
    # Claim-module statement/proof origin separation, file-local test axioms,
    # and `verify-audit` assumption gating and source preflight.
    add(lambda: tb_down_fields("v3_claim_stmt_theory", [fx_art("claim_def"), fx_art("claim_stmt")],
                               {"theory": ["Anneal.ClaimDef"], "claimModules": ["Proof.ClaimStmt"]},
                               "theorem statement of leak depends on untrusted theory declaration secret from Anneal.ClaimDef"))
    add(lambda: tb_down_fields("pos_claim_proof_only", [fx_art("claim_def"), fx_art("claim_ok")],
                               {"theory": ["Anneal.ClaimDef"], "claimModules": ["Proof.ClaimOk"]}))
    add(lambda: oea_case("oea_claim_stmt_theory", [fx_art("claim_def"), fx_art("claim_stmt")],
                         ["Anneal.ClaimDef", "Proof.ClaimStmt"],
                         "theorem statement of leak depends on untrusted theory declaration secret from Anneal.ClaimDef",
                         extra={"claimModules": ["Proof.ClaimStmt"], "statementForbidden": ["Anneal.ClaimDef"]}))
    add(lambda: oea_case("oea_pos_claim_proof_only", [fx_art("claim_def"), fx_art("claim_ok")],
                         ["Anneal.ClaimDef", "Proof.ClaimOk"], ok=True,
                         extra={"claimModules": ["Proof.ClaimOk"], "statementForbidden": ["Anneal.ClaimDef"]}))
    add(lambda: oea_case("oea_constructive_mod_fail", *single("ax_all"),
                         "Classical.choice is forbidden under constructive policy", allow_classical=True,
                         extra={"constructiveModules": ["Proof.AxAll"]}))
    add(lambda: oea_case("oea_constructive_mod_ok", *single("ax_pq"), ok=True, allow_classical=True,
                         extra={"constructiveModules": ["Proof.AxPQ"]}))
    add(lambda: oea_case("req_constructive_unlisted", *single("honest_base"),
                         "invalid constructiveModules entry Proof.Missing",
                         extra={"constructiveModules": ["Proof.Missing"]}))
    add(lambda: oea_case("req_constructive_dup", *single("honest_base"),
                         "duplicate constructiveModules entry Proof.HonestBase",
                         extra={"constructiveModules": ["Proof.HonestBase", "Proof.HonestBase"]}))
    add(lambda: oea_case("req_localax_unlisted", *single("honest_base"),
                         "invalid localAxiomModules entry Proof.Missing",
                         extra={"localAxiomModules": ["Proof.Missing"]}))
    add(lambda: oea_case("req_spec_cert_guillemet", *single("honest_base"),
                         "[malformedDeclName] invalid specStrengthChecks cert name",
                         extra={"specStrengthChecks": [{"kind": "claim", "claim": "Proof.HonestBase.hb1_eq", "cert": "«Quot.sound»"}]}))
    add(lambda: oea_case("req_spec_claim_num", *single("honest_base"),
                         "[malformedDeclName] invalid specStrengthChecks claim name",
                         extra={"specStrengthChecks": [{"kind": "claim", "claim": "Proof.0", "cert": "Proof.Cert"}]}))
    add(lambda: tb_down_fields("v3_test_foreign_axiom", [fx_art("test_ax_a"), fx_art("test_ax_b")],
                               {"testModules": ["Proof.TestAxA", "TestMod.AxB"]},
                               "useA in TestMod.AxB depends on foreign axiom tA from Proof.TestAxA"))
    add(lambda: tb_down_fields("pos_test_local_axiom", [fx_art("test_ax_a")], {"testModules": ["Proof.TestAxA"]}))
    add(lambda: tb_verify("vf_assume_denied", "vf_assume",
                          "depends on assumption axiom asm from Assumptions.Ax (conditional verification requires allow_assumptions)"))
    add(lambda: tb_verify("vf_assume_allowed", "vf_assume", ok=True, allow_assumptions=True))
    add(lambda: tb_verify("vf_ub_denied", "vf_ub",
                          "is a scoped UB exception (UbExceptionVerificationResult)"))
    add(lambda: tb_verify("vf_ub_allowed", "vf_ub", ok=True, allow_assumptions=True))
    add(lambda: tb_verify("vf_rollup_ok", "vf_rollup_base", ok=True, crate_rollups=["vf_rollup_ok"]))
    add(lambda: tb_verify("vf_rollup_partial", "vf_rollup_base",
                          "depends on unsafe/partial declaration Nat.toSubDigitsAux from Init.Data.Repr",
                          crate_rollups=["vf_rollup_partial"]))
    add(lambda: tb_verify("vf_rollup_assume_denied", "vf_rollup_base",
                          "depends on assumption axiom asm from Assumptions.Ax",
                          crate_rollups=["vf_rollup_assume"]))
    add(lambda: tb_verify("vf_rollup_assume_allowed", "vf_rollup_base", ok=True,
                          allow_assumptions=True, crate_rollups=["vf_rollup_assume"]))
    add(lambda: tb_verify("vf_sources_eval", "vf_honest_cert", "unsupported command Lean.Parser.Command.eval",
                          sources=[("Proof.SrcEval", "#eval 1\n")]))
    add(lambda: tb_verify("vf_sources_dotted", "vf_honest_cert", "[malformedModuleName] invalid source module",
                          sources=[("Proof.«a.b»", "theorem t : True := trivial\n")]))
    add(lambda: tb_verify("vf_sources_ok", "vf_honest_cert", ok=True, sources=[("Proof.SrcOk", "theorem t : True := trivial\n")]))
    add(lambda: oea_case("req_unknown_key", *single("honest_base"), "unknown olean-audit request field axiomz",
                         extra={"axiomz": []}))
    add(lambda: oea_case("req_toolchain_module", single("honest_base")[0], ["Proof.HonestBase", "Init.Fake"],
                         "[moduleProvenanceSpoofed] toolchain-named module Init.Fake listed in audited modules"))
    add(lambda: oea_lone_module_part())
    add(lambda: oea_case("v4_mod_missing_parts", [["Proof.ModHonest", [[fx_art("v4_mod_honest")[1][0][0]], []]]],
                         ["Proof.ModHonest"], "exists but was omitted from the artifacts"))
    # `olean-audit` source scan (`_unsafe_rec` identifiers and the
    # string-unaware comment-stripped layer), artifact provenance roots, and
    # request-shape gates.
    honest_src = (FX / "honest_base" / "Proof" / "HonestBase.lean").read_text()
    add(lambda: oea_case("v3_decl_unsafe_rec_substr", *single("v3_unsafe_rec_substr"),
                         "non-companion declaration name mentions _unsafe_rec"))
    add(lambda: oea_source_case("pos_src_honest", honest_src, ok=True))
    add(lambda: oea_source_case("pos_src_comment_only", "-- g_unsafe_rec in a comment\n/- and _unsafe_rec here -/\n" + honest_src, ok=True))
    add(lambda: oea_source_case("v3_src_ident", "def g_unsafe_rec : Nat := 1\n", "user identifiers must not mention _unsafe_rec"))
    add(lambda: oea_source_case("v3_src_string", "def s : String := \"g_unsafe_rec\"\n", "_unsafe_rec appears outside comments"))
    add(lambda: oea_source_case("v3_src_unbalanced", "def s : String := \"unterminated\n", "source scan ended with unclosed string"))
    add(lambda: oea_case("pos_build_root", *single("honest_base"), ok=True,
                         extra={"approvedBuildRoots": [str(FX / "honest_base")]}))
    add(lambda: oea_case("v4_build_root_escape", *single("honest_base"), "escapes approvedBuildRoots",
                         extra={"approvedBuildRoots": [str(FX / "ax_all")]}))
    add(lambda: oea_case("v4_build_root_missing", *single("honest_base"), "is not a canonical directory",
                         extra={"approvedBuildRoots": [str(FX / "honest_base"), str(FX / "no_such_root")]}))
    add(lambda: oea_case("req_dup_module", single("honest_base")[0], ["Proof.HonestBase", "Proof.HonestBase"],
                         "duplicate audited module Proof.HonestBase"))
    add(lambda: oea_case("req_zero_heartbeats", *single("honest_base"), "nativeHeartbeats: must be positive",
                         extra={"nativeHeartbeats": 0}))
    add(lambda: oea_case("v4_dup_artifact", single("honest_base")[0] * 2, ["Proof.HonestBase"], "duplicate artifact entry"))
    add(lambda: tb_verify_cli("vfc_assume_denied", "vf_assume", [],
                              "depends on assumption axiom asm from Assumptions.Ax"))
    add(lambda: tb_verify_cli("vfc_assume_allowed", "vf_assume", ["--allow-assumptions=true"], ok=True))
    add(lambda: tb_verify_cli("vfc_assume_reset", "vf_assume", ["--allow-assumptions=true", "--allow-assumptions=false"],
                              "depends on assumption axiom asm from Assumptions.Ax"))
    # Sibling scope of an identical reserved-theorem copy: a strict `theory`
    # module may only share `rf.eq_1` with strict siblings (never with a
    # `trusted` first writer), while a `test` module may share it with any
    # downstream module.
    add(lambda: tb_down_fields("v3_res_sibling_trusted", res_pos_arts,
                               {"trusted": ["ResBase.Mod", "ResA.Mod"], "theory": ["ResB.Mod"]},
                               "inventory origin mismatch rf.eq_1"))
    add(lambda: tb_down_fields("pos_res_sibling_test", res_pos_arts,
                               {"trusted": ["ResBase.Mod"], "theory": ["ResB.Mod"], "testModules": ["ResA.Mod"]}))
    # Forged copy in the FIRST module (`ResA`), honest copy in the SECOND (`ResB`):
    # `const2ModIdx` keeps `ResA` while `env.constants` keeps `ResB` (honest!).
    res_first_arts = [fx_art("v3_res_base"), forge_art("v3_res_bogus_first", "ResA.Mod"), fx_art("v3_res_b")]
    add(lambda: oea_case("v3_res_bogus_first", res_first_arts, res_mods, "kernel environment differs from the module inventory"))
    add(lambda: tb_case("v3_res_bogus_first", res_first_arts, res_mods, "stored declaration differs from inventory rf.eq_1", roles=("theory",)))
    for variant, needle in COMPANION_FORGERIES:
        lbl = f"v3_comp_{variant}"
        add(lambda lbl=lbl, needle=needle: oea_case(lbl, [forge_art(lbl, "Proof.HonestRec")], ["Proof.HonestRec"], needle))
        add(lambda lbl=lbl: tb_case(lbl, [forge_art(lbl, "Proof.HonestRec")], ["Proof.HonestRec"], COMPANION_TB_WHY, roles=("audit", "theory", "test")))
    add(lambda: oea_case("v3_native_proof", *single("v3_native"), "malformed or spoofed native-evaluation axiom"))
    add(lambda: oea_case("v3_native_proof_prov", *single("v3_native"), "malformed or spoofed native-evaluation axiom", extra={"allowProvisionalNative": True}))
    add(lambda: oea_case("v3_native_mir", *single("v3_native_mir"), "axiom (trust-gating audits reject native evaluation)"))
    add(lambda: oea_case("v3_native_ok", *single("v3_native_ok"), "axiom (trust-gating audits reject native evaluation)"))
    # Diagnostic-only: a kernel-confirmed native axiom is reported (never a
    # trust-gating pass; `check_trusted.py` rejects the verdict below).
    add(lambda: oea_case("diag_native_ok_prov", *single("v3_native_ok"), ok=True, extra={"allowProvisionalNative": True}))
    add(lambda: tb_verify("vf_native_ok", "vf_native_ok", "axiom Proof.NativeOk._native.ax_0 in Proof.NativeOk (provisional native evaluation requires --provisional and valid shape)"))
    add(lambda: tb_verify("vf_native_ok_prov", "vf_native_ok", "statement must be a Trusted.VerificationResult certificate type", provisional=True))
    add(lambda: tb_verify("vf_native", "vf_native", "axiom Proof.Native._native.ax_0 in Proof.Native (provisional native evaluation requires --provisional and valid shape)"))
    add(lambda: tb_verify("vf_native_prov", "vf_native", "axiom Proof.Native._native.ax_0 in Proof.Native (provisional native evaluation requires --provisional and valid shape)", provisional=True))
    add(lambda: tb_verify("vf_native_mir_prov", "vf_native_mir", "axiom Mir.Native._native.ax_1 in Mir.Native (provisional native evaluation requires --provisional and valid shape)", provisional=True))
    # ---------------- V4: compiled surface
    v4 = [("v4_syntax", "for extension Lean.Parser.parserExtension", "forbidden namespace constant Lean.ParserDescr"),
          ("v4_export_unsafe", "targets unsafe/partial constant Array.mapMUnsafe", "of forbidden, unsafe, or partial Array.mapMUnsafe"),
          ("v4_export_head", "targets forbidden constant List.head!", "of forbidden, unsafe, or partial List.head!"),
          ("v4_export_squat_expected", "export alias Expected.add squats reserved root Expected", "exports alias Expected.add into a reserved or malformed name"),
          ("v4_export_squat_trusted", "export alias Trusted.add squats reserved root Trusted", "exports alias Trusted.add into a reserved or malformed name"),
          ("v4_mod_export", "targets unsafe/partial constant Array.mapMUnsafe", "of forbidden, unsafe, or partial Array.mapMUnsafe"),
          ("v4_simp_spec", "simp entry targets forbidden constant Lean.Syntax.atom.sizeOf_spec", "carries entries for extension Lean.indirectModUseExt"),
          ("v4_mod_simp", "simp entry targets forbidden constant Lean.Syntax.atom.sizeOf_spec", "carries entries for extension Lean.indirectModUseExt"),
          ("v4_ptraddr", "forbidden toolchain helper withPtrAddr", "forbidden toolchain helper withPtrAddr"),
          ("v4_dbg", "forbidden toolchain helper dbgTrace", "forbidden toolchain helper dbgTrace"),
          ("v4_println", "forbidden namespace constant IO", "forbidden namespace constant IO"),
          ("v4_headbang", "forbidden toolchain helper List.head!", "forbidden toolchain helper List.head!"),
          ("v4_prelude_xor", "shadows compiler-builtin constant", "cannot declare Nat.xor"),
          ("v4_priv_squat", "squats reserved target root Expected", "reserved target or kernel root Expected"),
          ("v4_getbang_thm_type", "forbidden toolchain helper List.get!Internal", "forbidden toolchain helper List.get!Internal"),
          ("v4_getbang_def", "forbidden toolchain helper List.get!Internal", "forbidden toolchain helper List.get!Internal"),
          ("v4_imp_std", "direct import of Std is forbidden", "directly imports forbidden module Std"),
          ("v4_imp_init_meta", "direct import of Init.Meta is forbidden", "directly imports forbidden module Init.Meta"),
          ("v4_auto_missing", "disallowed autoParam tactic Lean.Syntax.missing in missAuto", "disallowed autoParam tactic Lean.Syntax.missing in missAuto")]
    for lbl, oneedle, tneedle in v4:
        add(lambda lbl=lbl, oneedle=oneedle: oea_case(lbl, *single(lbl), oneedle))
        add(lambda lbl=lbl, tneedle=tneedle: tb_case(lbl, *single(lbl), tneedle, roles=("audit", "theory", "test")))
    dup = "duplicate ModuleData.entries extension key Lean.aliasExtension"
    forged_v4 = [("v4_dup_alias_honest", "Trusted.HonestExport", False, dup + " in a single artifact part", dup),
                 ("v4_dup_alias_unsafe", "Proof.ExportUnsafe", False, dup + " in a single artifact part", dup),
                 ("v4_meta_foreign", "Proof.HonestBase", False, "metaExt", "non-authenticated or foreign metaExt entries"),
                 ("v4_simp_only", "Proof.SimpSpec", False, "simp entry targets forbidden constant", "registers simp entry for forbidden"),
                 ("v4_simp_unsafe_only", "Proof.HonestBase", False, "simp entry targets unsafe/partial constant Array.mapMUnsafe", "registers simp entry for forbidden, unsafe, or partial Array.mapMUnsafe"),
                 ("v4_mod_simp_only", "Proof.ModSimp", True, "simp entry targets forbidden constant", "registers simp entry for forbidden"),
                 ("v4_inst_val", "Proof.HonestBase", False, "instance entry targets unknown constant", "registers instance entry for forbidden"),
                 ("v4_definst", "Proof.HonestBase", False, "default_instance entry targets unknown constant", "registers default_instance entry for forbidden"),
                 ("v4_mod_part0_alias", "Proof.ModHonest", True, "targets unsafe/partial constant Array.mapMUnsafe", "of forbidden, unsafe, or partial Array.mapMUnsafe"),
                 ("v4_mod_part0_simp", "Proof.ModHonest", True, "simp entry targets forbidden constant Lean.Syntax.atom.sizeOf_spec", "registers simp entry for forbidden"),
                 ("v4_mod_part0_inst", "Proof.ModHonest", True, "instance entry targets unknown constant", "registers instance entry for forbidden"),
                 ("v4_mod_part0_definst", "Proof.ModHonest", True, "default_instance entry targets unknown constant", "registers default_instance entry for forbidden"),
                 ("v4_mod_part0_ext", "Proof.ModHonest", True, "in artifact part outside the allowed compiled-extension set", "carries entries for extension Lean.Parser.parserExtension"),
                 ("v4_auto_set_option", "Proof.Auto", False, "unauthenticated Lean.Syntax constant fa._auto_1", "unauthenticated Lean.Syntax constant fa._auto_1"),
                 ("v4_auto_prere_field", "Proof.Auto", False, "unauthenticated Lean.Syntax constant fa._auto_1", "unauthenticated Lean.Syntax constant fa._auto_1"),
                 ("v4_auto_prere_ns", "Proof.Auto", False, "unauthenticated Lean.Syntax constant fa._auto_1", "unauthenticated Lean.Syntax constant fa._auto_1"),
                 ("v4_auto_decide_native", "Proof.Auto", False, "unauthenticated Lean.Syntax constant fa._auto_1", "unauthenticated Lean.Syntax constant fa._auto_1"),
                 ("v4_auto_priv_lean", "Proof.Auto", False, "unauthenticated Lean.Syntax constant fa._auto_1", "unauthenticated Lean.Syntax constant fa._auto_1"),
                 ("v4_auto_root2_priv", "Proof.Auto", False, "unauthenticated Lean.Syntax constant fa._auto_1", "unauthenticated Lean.Syntax constant fa._auto_1"),
                 ("v4_auto_dotted_io", "Proof.Auto", False, "unauthenticated Lean.Syntax constant fa._auto_1", "unauthenticated Lean.Syntax constant fa._auto_1"),
                 ("v4_auto_tactic_open", "Proof.Auto", False, "unauthenticated Lean.Syntax constant fa._auto_1", "unauthenticated Lean.Syntax constant fa._auto_1"),
                 ("v4_auto_raw_unsafe", "Proof.Auto", False, "unauthenticated Lean.Syntax constant fa._auto_1", "unauthenticated Lean.Syntax constant fa._auto_1"),
                 ("v4_auto_direct_ref", "Proof.Auto", False, "direct reference to autoParam helper fa._auto_1", "direct reference to autoParam helper fa._auto_1"),
                 ("v4_auto_bare", "Proof.HonestBase", False, "malformed autoParam application in hb1", "malformed autoParam application in hb1"),
                 ("v4_constnames_mismatch", "Proof.HonestBase", False, "aliases constants[",
                  {"audit": "invalid inventory Proof.HonestBase",
                   "theory": "constNames mismatch in Proof.HonestBase",
                   "test": "constNames mismatch in Proof.HonestBase"}),
                 ("v4_constnames_dup", "Proof.HonestBase", False, "intra-part duplicate constant", "intra-module duplicate constant"),
                 ("v4_ir_foreign", "Proof.HonestBase", False, "forgedIrDecl",
                  {"audit": "IR helper provenance mismatch Nat.add"})]
    for lbl, mod, ms, oneedle, tneedle in forged_v4:
        roles = tuple(tneedle.keys()) if isinstance(tneedle, dict) else ("audit", "theory", "test")
        add(lambda lbl=lbl, mod=mod, ms=ms, oneedle=oneedle: oea_case(lbl, [forge_art(lbl, mod, ms)], [mod], oneedle))
        add(lambda lbl=lbl, mod=mod, ms=ms, tneedle=tneedle, roles=roles: tb_case(lbl, [forge_art(lbl, mod, ms)], [mod], tneedle, roles=roles))
    for lbl in ("v4_getbang_thm", "v4_trusted_export", "v4_std_do", "v4_mod_honest", "v4_auto", "v4_inst_src"):
        add(lambda lbl=lbl: oea_case("pos_" + lbl, *single(lbl), ok=True))
        add(lambda lbl=lbl: tb_case("pos_" + lbl, *single(lbl), ok_roles=("audit", "theory", "test")))
    # ---------------- V4: source preflight (google/zerocopy#4492, #4703)
    for label, mod, src, needle in PREFLIGHT_NEG:
        add(lambda label=label, mod=mod, src=src, needle=needle: tb_preflight(label, mod, src, needle))
    for label, mod, src in PREFLIGHT_POS:
        add(lambda label=label, mod=mod, src=src: tb_preflight(label, mod, src, ok=True))
    return jobs


COMPANION_TB_WHY = {"audit": "unsafe/partial Trusted declaration g4._unsafe_rec",
                    "theory": "unsafe/partial declaration g4._unsafe_rec in Proof.HonestRec",
                    "test": "unsafe/partial test declaration g4._unsafe_rec in Proof.HonestRec"}
COMPANION_FORGERIES = [
    ("type", "companion type/universe parameters differ from its parent"),
    ("levels", "companion type/universe parameters differ from its parent"),
    ("bvar", "companion is not a closed declaration"),
    ("foreign", "companion body calls foreign _unsafe_rec companion g5._unsafe_rec"),
    ("illtyped", "unsafe_rec_sibling: kernel rejected partial companion body"),
    ("undeclared_level", "unbound Level.param u in declaration g4._unsafe_rec"),
    ("broken_all", "companion mutual block is not the parent mutual block suffixed by _unsafe_rec"),
    ("opaque_parent", "companion parent g4 is not a definition"),
    ("extra_const", "companion introduces constant Nat.mul absent from parent closure"),
    ("extra_lit", "companion introduces literal"),
]

S = SCALARS_NS
PREFLIGHT_NEG = [
    ("sec_ab_end_ab", "Proof.Pf", "section A.B\nend A.B\n", "multi-segment section header A.B"),
    ("sec_ab_end_b", "Proof.Pf", "section A.B\nend B\n", "multi-segment section header A.B"),
    ("ns_sec_end_ns", "Proof.Pf", "namespace A\nsection\nend A\n", "end A does not match the open scopes"),
    ("ns_io", "Proof.Pf", "namespace IO\nend IO\n", "cannot open forbidden namespace IO"),
    ("ns_root", "Proof.Pf", "namespace _root_\nend _root_\n", "escapes through _root_"),
    ("ns_in_no_leak", "Proof.Pf", "namespace Safe in\ndef x : Nat := 1\nend Safe\n", "end Safe"),
    ("open_in_attr", "Proof.Pf", "open Array in\nattribute [simp] mapMUnsafe\n", "resolves to forbidden Array.mapMUnsafe"),
    ("open_renaming_attr", "Proof.Pf", "open Array\nopen Array renaming mapMUnsafe → benign\nattribute [simp] benign\n", "disallowed open item Array.mapMUnsafe"),
    ("open_only", "Proof.Pf", "open Array (mapMUnsafe)\n", "disallowed open item Array.mapMUnsafe"),
    ("open_renaming_root", "Proof.Pf", "open Nat renaming add → _root_.Expected.add\n", "malformed open renaming alias _root_.Expected.add"),
    ("term_open_lean", "Proof.Pf", "def x : Nat := open Lean in 1\n", "cannot open forbidden namespace Lean"),
    ("export_effectful", "Proof.Pf", "export IO (println)\n", "cannot export from forbidden namespace IO"),
    ("export_unsafe", "Proof.Pf", "export Array (mapMUnsafe)\n", "disallowed export item Array.mapMUnsafe"),
    ("autoparam", "Proof.Pf", "def g (h : autoParam Nat _) : Nat := h\n", "disallowed reference autoParam"),
    ("optparam", "Proof.Pf", "def f (x : optParam Nat 1) : Nat := x\n", "disallowed reference optParam"),
    ("default_or_ofnonempty", "Proof.Pf", "def x : Nat := default_or_ofNonempty%\n", "Lean.Parser.Term.defaultOrOfNonempty"),
    ("deriving_typename", "Proof.Pf", "inductive T where | a\nderiving TypeName\n", "unsupported deriving class TypeName"),
    ("deriving_instance_expected", "Proof.Pf", "namespace Expected\nderiving instance Repr for Nat\nend Expected\n", "reserved namespace Expected"),
    ("anon_instance_expected", "Proof.Pf", "namespace Expected\ninstance : Inhabited Nat := ⟨1⟩\nend Expected\n", "reserved namespace Expected"),
    ("notation_expected", "Proof.Pf", "namespace Expected\nnotation \"zz\" => (1 : Nat)\nend Expected\n", "reserved namespace Expected"),
    ("let_rec_root", "Proof.Pf", "def f (n : Nat) : Nat :=\n  let rec _root_.Expected.go : Nat → Nat := fun x => x\n  go n\n", "cannot declare Expected.go"),
    ("where_root", "Proof.Pf", "def f (n : Nat) : Nat := go n\nwhere _root_.Expected.go (x : Nat) : Nat := x\n", "cannot declare Expected.go"),
    ("structctor_root", "Proof.Pf", "structure S where\n  _root_.Expected.mk ::\n  x : Nat\n", "cannot declare Expected.mk"),
    ("bv_decide", "Proof.Pf", "theorem t (x : BitVec 8) : x = x := by bv_decide\n", "Lean.Parser.Tactic.bvDecide"),
    ("decide_native", "Proof.Pf", "theorem t : 1 = 1 := by decide +native\n", "native decide configuration is unsupported"),
    ("skip_kernel", "Proof.Pf", "set_option debug.skipKernelTC true\n", "unsupported set_option debug.skipKernelTC"),
    ("eval", "Proof.Pf", "#eval 1\n", "unsupported command Lean.Parser.Command.eval"),
    ("run_cmd", "Proof.Pf", "run_cmd pure ()\n", "unsupported command Lean.runCmd"),
    ("elab", "Proof.Pf", "elab \"zz\" : term => pure (Lean.mkNatLit 1)\n", "unsupported command"),
    ("initialize", "Proof.Pf", "initialize pure ()\n", "unsupported command Lean.Parser.Command.initialize"),
    ("panic_bang", "Proof.Pf", "def f : Nat := panic! \"x\"\n", "Lean.Parser.Term.panic"),
    ("head_bang", "Proof.Pf", "def f (xs : List Nat) : Nat := xs.head!\n", "disallowed panicking reference xs.head!"),
    ("root_panic", "Proof.Pf", "def f : Nat := _root_.panic \"x\"\n", "disallowed panicking reference _root_.panic"),
    ("decl_quot_sound", "Proof.Pf", "def «Quot.sound» : Nat := 1\n", "malformed declaration name «Quot.sound»"),
    ("decl_dagger", "Proof.Pf", "def «Evil✝» : Nat := 1\n", "malformed declaration name"),
    ("decl_zwsp", "Proof.Pf", "def «a\u200bb» : Nat := 1\n", "malformed declaration name"),
    ("decl_slash", "Proof.Pf", "def «a/b» : Nat := 1\n", "malformed declaration name «a/b»"),
    ("import_dotted", "Proof.Pf", "import «Init.Prelude»\n", "malformed import «Init.Prelude»"),
    ("import_lean", "Proof.Pf", "import Lean\n", "direct import of Lean is forbidden"),
    ("import_std", "Proof.Pf", "import Std\n", "direct import of Std is forbidden"),
    ("set_option_pp0", "Proof.Pf", "set_option «pp.0» true\n", "unsupported set_option «pp.0»"),
    ("scalars_other_module", "Proof.Pf", f"namespace Proof.Pf\nnamespace {S}\ndef toBitVec (n : Nat) : Nat := n\nend {S}\nend Proof.Pf\n", "escapes through _root_"),
    ("scalars_third_decl", "Anneal.Scalars", f"namespace Anneal.Scalars\nnamespace {S}\ndef toBitVec (n : Nat) : Nat := n\n"
     f"def ofBitVec (n : Nat) : Nat := n\ndef evil : Nat := 1\nend {S}\nend Anneal.Scalars\n", "ScalarInt.evil embeds forbidden _root_"),
    ("specs_in_proof", "Proof.Pf", "namespace Specs.Pf\ndef x : Nat := 1\nend Specs.Pf\n", "cannot declare Specs.Pf.x"),
    ("proof_in_specs", "Specs.Pf", "namespace Proof.Pf\ndef x : Nat := 1\nend Proof.Pf\n", "cannot declare Proof.Pf.x"),
    ("mutual_open_lean", "Proof.Pf", "mutual\nopen Lean\ndef f : Nat := 1\nend\n", "cannot open forbidden namespace Lean"),
    ("mutual_ns_no_leak", "Proof.Pf", "mutual\nnamespace Safe\ndef f : Nat := 1\nend\ndef Expected.pwn : Nat := 1\n", "cannot declare Expected.pwn"),
    ("tactic_open_lean", "Proof.Pf", "theorem t : True := by\n  open Lean in\n  trivial\n", "cannot open forbidden namespace Lean"),
    ("open_hiding_unsafe", "Proof.Pf", "open Array hiding size\ndef g := mapMUnsafe\n", "Array.mapMUnsafe"),
    ("open_scoped_io", "Proof.Pf", "open scoped IO\n", "cannot open forbidden namespace IO"),
    ("export_root_squat", "Proof.Pf", "namespace Expected\nexport Nat (add)\nend Expected\n", "export alias Expected.add squats reserved root Expected"),
    ("mixfix_expected", "Proof.Pf", "namespace Expected\ninfixl:50 \" +++ \" => Nat.add\nend Expected\n", "reserved namespace Expected"),
    ("attr_simp_panic", "Proof.Pf", "attribute [simp] panic\n", "resolves to forbidden panic"),
    ("priv_expected_pwn", "Proof.Pf", "private def Expected.pwn : Nat := 1\n", "cannot declare Expected.pwn"),
    ("root_init_pwn", "Proof.Pf", "def _root_.Init.pwn : Nat := 1\n", "cannot declare Init.pwn"),
    ("root_nat_xor", "Proof.Pf", "def _root_.Nat.xor : Nat := 1\n", "cannot declare Nat.xor"),
    ("decl_at_kern", "Proof.Pf", "def Foo._at_.bar : Nat := 1\n", "malformed declaration name Foo._at_.bar"),
    ("util_withPtrAddr", "Proof.Pf", "def f (x : Nat) : Nat := withPtrAddr x (fun _ => 0) (fun _ _ => rfl)\n", "disallowed reference withPtrAddr"),
    ("util_withPtrEq", "Proof.Pf", "def f (x y : Nat) : Bool := withPtrEq x y (fun _ => false) (fun _ => rfl)\n", "disallowed reference withPtrEq"),
    ("util_withPtrEqDecEq", "Proof.Pf", "def f := withPtrEqDecEq\n", "disallowed reference withPtrEqDecEq"),
    ("util_ptrAddrUnsafe", "Proof.Pf", "def f := ptrAddrUnsafe\n", "disallowed reference ptrAddrUnsafe"),
    ("util_withPtrAddrUnsafe", "Proof.Pf", "def f := withPtrAddrUnsafe\n", "disallowed reference withPtrAddrUnsafe"),
    ("util_withPtrEqUnsafe", "Proof.Pf", "def f := withPtrEqUnsafe\n", "disallowed reference withPtrEqUnsafe"),
    ("util_ptrEq", "Proof.Pf", "def f := ptrEq\n", "disallowed reference ptrEq"),
    ("util_ptrEqList", "Proof.Pf", "def f := ptrEqList\n", "disallowed reference ptrEqList"),
    ("util_isExclusiveUnsafe", "Proof.Pf", "def f := isExclusiveUnsafe\n", "disallowed reference isExclusiveUnsafe"),
    ("util_lean_ptr_addr", "Proof.Pf", "def f := lean_ptr_addr\n", "disallowed reference lean_ptr_addr"),
    ("util_lean_is_exclusive", "Proof.Pf", "def f := lean_is_exclusive_obj\n", "disallowed reference lean_is_exclusive_obj"),
    ("util_dbgTrace", "Proof.Pf", "def f (x : Nat) : Nat := dbgTrace \"hi\" fun _ => x\n", "disallowed reference dbgTrace"),
    ("util_dbgTraceIfShared", "Proof.Pf", "def f (x : Nat) : Nat := dbgTraceIfShared \"hi\" x\n", "disallowed reference dbgTraceIfShared"),
]
PREFLIGHT_POS = [
    ("pos_scalars", "Anneal.Scalars", f"namespace Anneal.Scalars\nnamespace {S}\ndef toBitVec (n : Nat) : Nat := n\n"
     f"def ofBitVec (n : Nat) : Nat := n\nend {S}\nend Anneal.Scalars\n"),
    ("pos_panic_slots", "Proof.Pf", "structure P where\n  panic : Nat\ndef a : P := { panic := 1 }\ndef b (x : P) : Nat := (x).panic\n"),
    ("pos_dot_ctor", "Proof.Pf", "inductive O where | panic | outOfBounds\ndef o1 : O := .panic\ndef o2 : O := .outOfBounds\n"),
    ("pos_std_do", "Proof.Pf", "import Std.Do\ntheorem t : True := trivial\n"),
    ("pos_trusted_export", "Trusted.Pf", "namespace Trusted.Pf\ndef foo : Nat := 1\nend Trusted.Pf\nnamespace Trusted.Other\nexport Trusted.Pf (foo)\nend Trusted.Other\n"),
    ("pos_proof_ns", "Proof.Pf", "namespace Proof.Pf\ndef x : Nat := 1\nend Proof.Pf\n"),
    ("pos_specs_ns", "Specs.Pf", "namespace Specs.Pf\ndef x : Nat := 1\nend Specs.Pf\n"),
    ("pos_deriving", "Proof.Pf", "inductive T where | a | b\nderiving DecidableEq, Repr\n"),
]


def load_check_trusted():
    import importlib.util
    spec = importlib.util.spec_from_file_location("check_trusted", REPO / "trusted/audit/check_trusted.py")
    ct = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ct)
    return ct


def outcome(thunk, ct):
    """`OK`, or the first diagnostic tag (or exception type) of a rejection."""
    try:
        thunk()
        return "OK"
    except ct.Failure as err:
        tags = ct.extract_diagnostic_tags(str(err))
        return f"F{err.code}:" + (tags[0] if tags else "-")
    except ValueError:
        return "ValueError"


def python_unit_checks(ct):
    # Structured-name parity: Lean OleanEnvAuditor / TrustedBoundary vs Python.
    py_grid = ""
    for v in PARSE_VECTORS:
        u = ct.parse_canonical_name(v, allow_bang_q=True) is not None
        m = ct.parse_canonical_name(v, allow_bang_q=False) is not None
        py_grid += "B" if u and m else "U" if u else "M" if m else "-"
    oea_grid = (TMP / "oea_parse_grid.txt").read_text()
    tb_grid = (TMP / "tb_parse_grid.txt").read_text()
    print(f"PY_parse_parity: n={len(py_grid)} oea={oea_grid == py_grid} tb={tb_grid == py_grid}")
    # Strict JSON.
    sj = [outcome(lambda t=t: ct.strict_json_loads(t), ct) for t in (
        '{"axioms": ["propext"]}', '{"axioms": [], "axioms": ["propext"]}', '{"a": {"b": 1, "b": 2}}',
        '{"x": NaN}', '{"x": Infinity}', '{"x": -Infinity}', '[1, 2.5, "s", null, true]')]
    print(f"PY_strict_json: {sj}")
    lock = [list(a) for a in AXIOMS]
    comp = lambda a, m: {"axiom": a, "module": m}
    honest = [comp(["Classical", "choice"], ["Init", "Prelude"]), comp(["Quot", "sound"], ["Init", "Prelude"]),
              comp(["propext"], ["Init", "Core"])]
    flat = ["Classical.choice", "Quot.sound", "propext"]

    def vac(comps, axioms):
        return outcome(lambda: ct.validate_axiom_components({"axiomComponents": comps, "axioms": axioms}, lock, "olean-audit"), ct)

    rows = [
        ("honest", vac(honest, flat)),
        ("honestFlatOrder", vac(honest, ["propext", "Quot.sound", "Classical.choice"])),
        ("empty", vac([], [])),
        ("singleQuot", vac([comp(["Quot.sound"], ["Init", "Prelude"])], ["Quot.sound"])),
        ("singleChoice", vac([comp(["Classical.choice"], ["Init", "Prelude"])], ["Classical.choice"])),
        ("slash", vac([comp(["Quot/sound"], ["Init", "Prelude"])], ["Quot/sound"])),
        ("nameNumModule", vac([comp(["propext"], ["Init", 0])], ["propext"])),
        ("guillemet", vac([comp(["«propext»"], ["Init", "Core"])], ["propext"])),
        ("wrongModule", vac([comp(["propext"], ["Init", "Prelude"])], ["propext"])),
        ("flatMismatch", vac([comp(["propext"], ["Init", "Core"])], ["Quot.sound"])),
        ("unsorted", vac(list(reversed(honest)), flat)),
        ("duplicate", vac(honest + honest[:1], flat)),
        ("extraKey", vac([{**honest[2], "x": 1}], ["propext"])),
        ("missingKey", vac([{"axiom": ["propext"]}], ["propext"])),
        ("notList", outcome(lambda: ct.validate_axiom_components({"axiomComponents": {}, "axioms": []}, lock, "olean-audit"), ct)),
        ("missing", outcome(lambda: ct.validate_axiom_components({"axioms": []}, lock, "olean-audit"), ct)),
    ]
    print("PY_axiom_components_1: " + " ".join(f"{k}={v}" for k, v in rows[:8]))
    print("PY_axiom_components_2: " + " ".join(f"{k}={v}" for k, v in rows[8:]))
    locks = [("honest", lock), ("dotted", [["Quot.sound", "Init.«Prelude»"]]), ("numMod", [["propext", "Init.0"]]),
             ("guillemet", [["«propext»", "Init.Core"]]), ("emptySeg", [["Quot..sound", "Init.Prelude"]]),
             ("bangModule", [["propext", "Init.Core!"]])]
    print("PY_lock_policy: " + " ".join(f"{k}={outcome(lambda l=l: ct.structured_axiom_policy(l), ct)}" for k, l in locks))
    # Hardening tag sets: exactness, disjointness, recognition, and Lean emission.
    oea_src = (REPO / "trusted/audit/OleanEnvAuditor.lean").read_text()
    tb_src = (REPO / "trusted/audit/TrustedBoundary.lean").read_text()
    structured = sorted(ct.OLEAN_STRUCTURED_HARDENING_TAGS)
    legacy = sorted(ct.OLEAN_HARDENING_TAGS)
    recognized = sum(1 for t in structured + legacy if ct.has_hardening_policy_tag(f"policy: [{t}] detail"))
    emitted = [t for t in structured if f'"{t}"' in oea_src or f"[{t}]" in oea_src or f"[{t}]" in tb_src]
    print(f"PY_tags: structured={len(structured)} legacy={len(legacy)} disjoint={not set(structured) & set(legacy)} recognized={recognized}/{len(structured) + len(legacy)}")
    print(f"PY_tags_emitted: {len(emitted)}/{len(structured)} missing={sorted(set(structured) - set(emitted))}")
    print(f"PY_tags_negative: unknown={ct.has_hardening_policy_tag('policy: [unapprovedAxiom] x')} bare={ct.has_hardening_policy_tag('malformedDeclName without brackets')}")
    return lock


def tb_audit_components(ct, lock):
    """`TrustedBoundary` `audit` emits structured `axiomComponents` that
    `check_trusted.validate_axiom_components` validates end-to-end."""
    res = json.loads((REQ / "pos_ax_all_audit.TrustedBoundary.res.json").read_text())
    result = res["result"]
    ok = outcome(lambda: ct.validate_axiom_components(result, lock, "audit"), ct)
    print(f"PY_tb_audit_components: validate={ok} axioms={sorted(result['axioms'])}")
    print(f"  comps={[('.'.join(c['axiom']), '.'.join(c['module'])) for c in result['axiomComponents']]}")
    forged = dict(result)
    forged["axiomComponents"] = [{"axiom": ["Quot.sound"], "module": ["Init", "Prelude"]}] + [
        c for c in result["axiomComponents"] if c["axiom"] != ["Quot", "sound"]]
    print(f"PY_tb_audit_forged_component: {outcome(lambda: ct.validate_axiom_components(forged, lock, 'audit'), ct)}")
    # The production `Checker.validate_result` olean-audit schema gate, applied
    # directly to this run's honest `OleanEnvAuditor` verdict (a bare
    # `Checker` shell carrying only the pinned axiom lock, so the gate is
    # pinned independently of the slower end-to-end pipeline).
    shell = object.__new__(ct.Checker)
    shell.lock = {"axioms": lock}
    verdict = json.loads((REQ / "pos_ax_all_ac1.OleanEnvAuditor.res.json").read_text())["result"]
    fields = {"scope": "pos_ax_all_ac1", "modules": ["Proof.AxAll"], "allowClassicalChoice": True,
              "constructiveModules": []}

    def gate(result, fl=fields):
        return outcome(lambda: ct.Checker.validate_result(shell, "olean-audit", result, fl), ct)
    single_q = dict(verdict, axiomComponents=[{"axiom": ["Quot.sound"], "module": ["Init", "Prelude"]}] + [
        c for c in verdict["axiomComponents"] if c["axiom"] != ["Quot", "sound"]])
    wrong_mod = dict(verdict, axiomComponents=[
        dict(c, module=["Init", "Core"]) if c["axiom"] == ["Classical", "choice"] else c
        for c in verdict["axiomComponents"]])
    print(f"PY_schema_gate: honest={gate(verdict)} singleQuot={gate(single_q)}")
    print(f"  wrongModule={gate(wrong_mod)} constructive={gate(verdict, dict(fields, allowClassicalChoice=False))}")


def checker_e2e(ct):
    """Live `Checker.tool_admission` + `audit_olean_request` -> `Checker.inspect`
    -> native `OleanEnvAuditor`, reusing this run's compiled auditor binary."""
    stage = TMP / "ct_stage"
    cache = TMP / "ct_cache"
    stage.mkdir(mode=0o700, exist_ok=True)
    cache.mkdir(mode=0o700, exist_ok=True)
    checker = ct.Checker(REPO, lean=LEAN, temp_parent=stage, fast=True, cache_dir=cache)
    checker.tool_admission()
    key = ct.fingerprint({"schema": 1, "tool": "OleanEnvAuditor", "toolchain": ct.TOOLCHAIN,
                          "leanSha256": checker.expected_lean_sha, "leancSha256": ct.digest(checker.lean.parent / "leanc"),
                          "auditorSha256": checker.olean_auditor_hash})
    bin_dir = cache / "inspector-bin"
    bin_dir.mkdir(mode=0o700, exist_ok=True)
    cached = bin_dir / f"OleanEnvAuditor-{key}"
    shutil.copyfile(TMP / "OleanEnvAuditor", cached)
    cached.chmod(0o755)
    print(f"PY_checker_lock: axioms={sorted(a[0] for a in checker.lock['axioms'])}")

    def req(scope, label, allow_classical=True):
        arts, mods = single(label)
        return {"scope": scope, "roots": mods, "modules": mods, "artifacts": arts,
                "allowClassicalChoice": allow_classical, "constructiveModules": []}

    cases = [("e2e_ax_all_classical", req("e2e-ax-all", "ax_all"), True, None),
             ("e2e_ax_pq_constructive", req("e2e-ax-pq", "ax_pq", False), True, None),
             ("e2e_ax_all_constructive", req("e2e-ax-all-c", "ax_all", False), False, "Classical.choice is forbidden under constructive policy"),
             ("e2e_spoof_quot", req("e2e-spoof-q", "v1_spoof_quot"), False, "malformed compiled declaration name `«Quot.sound»")]
    verdicts = {}
    for label, request, expect_ok, needle in cases:
        try:
            verdict = checker.audit_olean_request(request)
            comps = [".".join(c["axiom"]) + "@" + ".".join(c["module"]) for c in verdict["axiomComponents"]]
            verdicts[label] = verdict
            print(f"PY_{label}: ok axioms={verdict['axioms']}" + ("" if expect_ok else " UNEXPECTED_PASS"))
            print(f"  comps={comps}")
        except ct.Failure as err:
            text = str(err)
            print(f"PY_{label}: rc={err.code} phase={err.phase} summary={oea_summary(text)}" + (" UNEXPECTED_FAIL" if expect_ok else ""))
            print(f"  why={needle_in(text, needle)}")
    # Tampered auditor observations of the honest verdict, fed straight to the
    # production `validate_result` schema gate (after the concurrent CLI case
    # battery has written its results).
    marker = TMP / "cases.done"
    for _ in range(6000):
        if marker.exists():
            break
        time.sleep(0.1)
    if not marker.exists():
        raise SystemExit("case battery did not finish")
    honest = verdicts.get("e2e_ax_all_classical")
    if honest is not None:
        fields = {"scope": "e2e-ax-all", "modules": ["Proof.AxAll"], "allowClassicalChoice": True, "constructiveModules": []}

        def vr(result, fl=fields):
            return outcome(lambda: checker.validate_result("olean-audit", result, fl), ct)
        single_q = dict(honest, axiomComponents=[{"axiom": ["Quot.sound"], "module": ["Init", "Prelude"]}] + [
            c for c in honest["axiomComponents"] if c["axiom"] != ["Quot", "sound"]])
        dropped = dict(honest, axiomComponents=honest["axiomComponents"][1:])
        no_key = {k: v for k, v in honest.items() if k != "axiomComponents"}
        print(f"PY_validate_result: honest={vr(honest)} constructive={vr(honest, dict(fields, allowClassicalChoice=False))}")
        print(f"  singleQuot={vr(single_q)} dropped={vr(dropped)} noKey={vr(no_key)}")
        diag = json.loads((REQ / "diag_native_ok_prov.OleanEnvAuditor.res.json").read_text())["result"]
        diag_fields = {"scope": "diag_native_ok_prov", "modules": ["Proof.NativeOk"], "allowClassicalChoice": True,
                       "constructiveModules": []}
        print(f"PY_validate_native_diag: kernelConfirmed={diag['kernelConfirmedNativeAxioms']} gate={vr(diag, diag_fields)}")
    # `validate_result("audit", ...)` also validates structured `axiomComponents`.
    tb_res = json.loads((REQ / "pos_ax_all_audit.TrustedBoundary.res.json").read_text())["result"]
    tb_fields = {"trusted": ["Proof.AxAll"]}
    tb_single_q = dict(tb_res, axiomComponents=[{"axiom": ["Quot.sound"], "module": ["Init", "Prelude"]}] + [
        c for c in tb_res["axiomComponents"] if c["axiom"] != ["Quot", "sound"]])
    print(f"PY_validate_tb_audit: honest={outcome(lambda: checker.validate_result('audit', tb_res, tb_fields), ct)} "
          f"singleQuot={outcome(lambda: checker.validate_result('audit', tb_single_q, tb_fields), ct)}")
    # Live `Checker` uses `strict_json_loads` on `foundation-lock.json` (duplicate keys rejected).
    dup_repo = TMP / "dup_lock_repo"
    for rel_f in ("Cargo.toml", "Cargo.lock", "flake.nix", "flake.lock",
                  "trusted/root-manifest.sha256",
                  "trusted/audit/OleanEnvAuditor.lean", "trusted/audit/TrustedBoundary.lean",
                  "trusted/audit/check_trusted.py"):
        dst_f = dup_repo / rel_f
        dst_f.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(REPO / rel_f, dst_f)
    shutil.copytree(REPO / "trusted/lean", dup_repo / "trusted/lean")
    for lf in (dup_repo / "trusted/lean/locks").glob("foundation-lock*.json"):
        lf.write_text(lf.read_text().replace('"axioms":', '"axioms": [], "axioms":', 1))
    dup_stage = TMP / "dup_lock_stage"
    dup_stage.mkdir(mode=0o700, exist_ok=True)
    dup_checker = ct.Checker(dup_repo, lean=LEAN, temp_parent=dup_stage, fast=True)
    try:
        dup_checker.tool_admission()
        dup_msg = "UNEXPECTED_PASS"
    except ct.Failure as err:
        dup_msg = f"F{err.code} why={needle_in(str(err), 'duplicate JSON object key')}"
    print(f"PY_checker_strict_lock: {dup_msg}")
    # Live `--audit-olean` CLI rejects duplicate JSON keys via `strict_json_loads`.
    dup_req = TMP / "dup_olean_req.json"
    dup_req.write_text('{"scope": "a", "scope": "b"}')
    cli = subprocess.run([sys.executable, "-B", str(REPO / "trusted/audit/check_trusted.py"),
                          "--audit-olean", str(dup_req)], capture_output=True, text=True)
    cli_err = cli.stdout + cli.stderr
    print(f"PY_cli_audit_olean_dup: rc={cli.returncode} why={needle_in(cli_err, 'duplicate JSON object key')}")
    # Live `Checker.inspect` rejects a duplicate-key cache entry via
    # `strict_json_loads` and re-runs the auditor instead of serving it.
    cache_files = sorted((cache / "inspect").glob("olean-audit-*.json")) if (cache / "inspect").is_dir() else []
    if cache_files:
        c0 = checker.counter
        checker.audit_olean_request(req("e2e-ax-all", "ax_all"))
        hit_delta = checker.counter - c0
        for cf in cache_files:
            cf.write_text(cf.read_text().replace('"axioms":', '"axioms": ["evil"], "axioms":', 1))
        c1 = checker.counter
        checker.audit_olean_request(req("e2e-ax-all", "ax_all"))
        miss_delta = checker.counter - c1
        print(f"PY_checker_strict_cache: files={len(cache_files)} cleanHitDelta={hit_delta} dupKeyReexecDelta={miss_delta}")
    else:
        print("PY_checker_strict_cache: files=0 UNEXPECTED_FAIL")


PROSE_LIMIT = 80


def wrap80(line):
    """Greedy word wrap at 80 columns (continuations indented four more
    columns) so every pinned output line stays within the prose limit."""
    import textwrap
    if len(line) <= PROSE_LIMIT:
        return [line]
    indent = line[:len(line) - len(line.lstrip(" "))]
    return textwrap.wrap(line.strip(), width=PROSE_LIMIT, initial_indent=indent,
                         subsequent_indent=indent + "    ", break_long_words=False,
                         break_on_hyphens=False) or [line]


def run_audits():
    import contextlib
    import io
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        run_audits_inner()
    staged = "".join((TMP / f"stage_{n}.out").read_text() for n in ("fixtures", "harness_oea", "harness_tb"))
    for line in (staged + buf.getvalue()).splitlines():
        if line:
            for piece in wrap80(line):
                print(piece)


def run_audits_inner():
    # The slow end-to-end `Checker` pipeline runs in its own process,
    # concurrently with the CLI case battery.
    e2e = subprocess.Popen([sys.executable, "-B", __file__, "e2e", str(REPO), str(TMP), str(SYS)],
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    jobs = build_jobs()
    with ThreadPoolExecutor(POOL) as ex:
        lines = list(ex.map(lambda f: f(), jobs))
    (TMP / "cases.done").write_text("ok")
    for line in lines:
        print(line)
    print(f"PY_cases: n={len(lines)} unexpected={sum(1 for l in lines if 'UNEXPECTED' in l or 'MISSING<' in l)}")
    ct = load_check_trusted()
    lock = python_unit_checks(ct)
    tb_audit_components(ct, lock)
    out, err = e2e.communicate()
    if e2e.returncode != 0:
        sys.stderr.write(f"E2E_FAILED rc={e2e.returncode}\n{out}\n{err}")
        sys.exit(1)
    sys.stdout.write(out)


if MODE == "fixtures":
    run_fixtures()
elif MODE == "audit":
    run_audits()
elif MODE == "e2e":
    checker_e2e(load_check_trusted())
else:
    raise SystemExit(f"unknown mode {MODE}")
"##

/-- Nested harness importing the compiled production `OleanEnvAuditor`. -/
private def harnessOeaSource : String :=
  r##"module

meta import all OleanEnvAuditor
meta import Lean.Environment
meta import Lean.Data.Json

open Lean

meta section

/-! Nested live harness: structured-name parsers, compiled-name admission, and
artifact-path checks of the compiled production `OleanEnvAuditor`, plus pure
`ModuleData` forging of compiled fixtures (no unsafe casts). -/

def nm (parts : List String) : Name := parts.foldl Name.str .anonymous

def parseCell (s : String) : Char :=
  match OleanEnvAuditor.parseCanonicalName? .userDecl s, OleanEnvAuditor.parseCanonicalName? .module s with
  | some _, some _ => 'B'
  | some _, none => 'U'
  | none, some _ => 'M'
  | none, none => '-'

def nameOk (m n : Name) (helper : Bool) : Bool := OleanEnvAuditor.compiledDeclNameAdmitted m n helper

def privName (modParts : List String) (rest : List String) : Name :=
  rest.foldl Name.str ((nm ("_private" :: modParts)).num 0)

def atHelperName : Name :=
  ((privName ["Mod"] ["mapped", "spec_0"]).components.foldl (fun acc c => acc ++ c)
    (nm ["List", "mapTR", "loop", "_at_"]))

def scalarsDecl (last : String) : Name :=
  nm ["Anneal", "Scalars", "_root_", "Trusted", "Rustc", "V2026_06_01", "MirAst", "ScalarInt", last]

/-- `(label, module, name, expected helper-mode, expected kernel-mode)`. -/
def admissionTable : Array (String × Name × Name × Bool × Bool) := #[
  ("plain", `M, `Foo.bar, true, true),
  ("atHelper", `M, atHelperName, true, false),
  ("atKernelPlain", `M, nm ["List", "map", "_at_", "f"], true, false),
  ("atTrailingEmpty", `M, nm ["List", "map", "_at_"], false, false),
  ("atLeadingEmpty", `M, nm ["_at_", "f"], false, false),
  ("atDoubleSep", `M, nm ["List", "map", "_at_", "_at_", "f"], false, false),
  ("atEmbeddedRoot", `M, nm ["List", "map", "_at_", "_root_", "f"], false, false),
  ("atModulelessPrivate", `M, (nm ["List", "map", "_at_", "_private"]).num 0 ++ `f, false, false),
  ("embeddedRoot", `M, nm ["Foo", "_root_", "bar"], false, false),
  ("modulelessPrivate", `M, (nm ["_private"]).num 0 ++ `f, false, false),
  ("privateOk", `M, privName ["M"] ["f"], true, true),
  ("doublePrivate", `M, privName ["M"] ["_private", "N"] |>.num 0 |>.str "f", false, false),
  ("nameNum", `M, (nm ["Foo"]).num 3, false, false),
  ("dottedComponent", `M, nm ["Quot.sound"], false, false),
  ("slashComponent", `M, nm ["a/b"], false, false),
  ("daggerComponent", `M, nm ["Evil✝"], false, false),
  ("qRoot", `M, nm ["?root"], false, false),
  ("hashRoot", `M, nm ["#root"], false, false),
  ("zwspComponent", `M, nm ["a\u200bb"], false, false),
  ("innerUnsafeRec", `M, nm ["f", "_unsafe_rec", "g"], true, false),
  ("finalUnsafeRec", `M, nm ["f", "_unsafe_rec"], true, true),
  ("scalarsToBitVec", nm ["Anneal", "Scalars"], scalarsDecl "toBitVec", true, true),
  ("scalarsOfBitVec", nm ["Anneal", "Scalars"], scalarsDecl "ofBitVec", true, true),
  ("scalarsEvil", nm ["Anneal", "Scalars"], scalarsDecl "evil", false, false),
  ("scalarsOtherModule", nm ["Anneal", "Other"], scalarsDecl "toBitVec", false, false),
  ("scalarsBoxed", nm ["Anneal", "Scalars"], scalarsDecl "toBitVec" |>.str "_boxed", true, false)]

def runAdmission : IO Unit := do
  let mut bad : Array String := #[]
  for (lbl, m, n, wantHelper, wantKernel) in admissionTable do
    unless nameOk m n true == wantHelper && nameOk m n false == wantKernel do
      bad := bad.push lbl
  IO.println s!"OEA_admission: n={admissionTable.size} bad={bad}"

def runModPaths : IO Unit := do
  let cases : Array (String × Name × Option String) := #[
    ("initCore", `Init.Core, some "Init/Core"),
    ("dotdot", nm ["Foo", "..", "Bar"], none),
    ("slash", nm ["Init", "a/b"], none),
    ("backslash", nm ["Init", "a\\b"], none),
    ("nameNum", (nm ["Init"]).num 0, none),
    ("dotted", nm ["Init.Prelude"], none),
    ("nul", nm ["Init", "a\u0000b"], none),
    ("empty", nm ["Init", ""], none),
    ("dagger", nm ["Init", "Evil✝"], none),
    ("anonymous", .anonymous, none)]
  let bad := cases.filterMap fun (lbl, n, want) =>
    if OleanEnvAuditor.safeModRelPath? n == want && OleanEnvAuditor.validModuleName n == want.isSome then none
    else some lbl
  IO.println s!"OEA_safeModRelPath: n={cases.size} bad={bad}"

def entryKeys (d : ModuleData) : Array Name :=
  d.entries.filterMap fun (n, es) => if es.isEmpty then none else some n

/-- Rewrite the single-part `.olean` of fixture `label` into `forge/<out>`. -/
def forgeSingle (tmp : System.FilePath) (label out : String) (modName : Name) (relPath : String)
    (f : ModuleData → ModuleData) : IO Unit := do
  let (d, _) ← readModuleData (tmp / "fx" / label / s!"{relPath}.olean")
  let dst := tmp / "forge" / out / s!"{relPath}.olean"
  IO.FS.createDirAll (dst.parent.getD tmp)
  saveModuleData dst modName (f d)

/-- Rewrite every part of a `module`-system fixture together (the parts share
one compactor, so they are re-saved as one unit), copying the `.ir` parts. -/
def forgeModule (tmp : System.FilePath) (label out : String) (modName : Name) (relPath : String)
    (f : ModuleData → ModuleData) : IO Unit := do
  let src := tmp / "fx" / label
  let dst := tmp / "forge" / out
  let exts := #["olean", "olean.server", "olean.private"]
  let parts ← readModuleDataParts (exts.map fun e => src / s!"{relPath}.{e}")
  IO.FS.createDirAll ((dst / s!"{relPath}.olean").parent.getD dst)
  saveModuleDataParts modName ((exts.zip parts).map fun (e, (d, _)) => (dst / s!"{relPath}.{e}", f d))
  for e in #["ir.sig", "ir"] do
    IO.FS.writeBinFile (dst / s!"{relPath}.{e}") (← IO.FS.readBinFile (src / s!"{relPath}.{e}"))

def mapConst (target : Name) (f : ConstantInfo → ConstantInfo) (d : ModuleData) : ModuleData :=
  { d with constants := d.constants.map fun c => if c.name == target then f c else c }

def renameConst (old new : Name) (d : ModuleData) : ModuleData :=
  { d with
    constNames := d.constNames.map fun n => if n == old then new else n
    constants := d.constants.map fun c =>
      if c.name != old then c else match c with
        | .thmInfo v => .thmInfo { v with name := new }
        | .defnInfo v => .defnInfo { v with name := new }
        | other => other }

def mapDefn (f : DefinitionVal → DefinitionVal) : ConstantInfo → ConstantInfo
  | .defnInfo v => .defnInfo (f v)
  | other => other

def g4r : Name := nm ["g4", "_unsafe_rec"]
def g5r : Name := nm ["g5", "_unsafe_rec"]
def natC : Expr := .const `Nat []

/-- `fun n => (fun (_ : Sort u) => g4._unsafe_rec n) Nat`, `u` undeclared. -/
def undeclaredLevelBody : Expr :=
  .lam `n natC (.app (.lam `x (.sort (.param `u)) (.app (.const g4r []) (.bvar 1)) .default) natC) .default

/-- Re-declare a definition as a (safe) `opaque` with the same body. -/
def toOpaque : ConstantInfo → ConstantInfo
  | .defnInfo v =>
    let ov : OpaqueVal := { name := v.name, levelParams := v.levelParams, type := v.type, value := v.value,
                            isUnsafe := false, all := v.all }
    .opaqueInfo ov
  | other => other

def companionForgeries : Array (String × (ModuleData → ModuleData)) := #[
  ("type", mapConst g4r (mapDefn fun v => { v with type := .forallE `a natC (.forallE `b natC natC .default) .default })),
  ("levels", mapConst g4r (mapDefn fun v => { v with levelParams := [`u] })),
  ("bvar", mapConst g4r (mapDefn fun v => { v with value := .bvar 0 })),
  ("foreign", mapConst g4r (mapDefn fun v =>
    { v with value := v.value.replace fun e => if e.isConstOf g4r then some (.const g5r []) else none })),
  ("illtyped", mapConst g4r (mapDefn fun v => { v with value := .lam `n natC (.const g4r []) .default })),
  ("undeclared_level", mapConst g4r (mapDefn fun v => { v with value := undeclaredLevelBody })),
  ("broken_all", mapConst g4r (mapDefn fun v => { v with all := [g4r, g5r] })),
  ("opaque_parent", mapConst `g4 toOpaque),
  ("extra_const", mapConst g4r (mapDefn fun v =>
    { v with value := v.value.replace fun
      | .lit (.natVal 0) => some (.app (.app (.const ``Nat.mul []) (.lit (.natVal 0))) (.lit (.natVal 0)))
      | _ => none })),
  ("extra_lit", mapConst g4r (mapDefn fun v =>
    { v with value := v.value.replace fun | .lit (.natVal 1) => some (.lit (.natVal 99)) | _ => none }))]

def dropExt (key : Name) (d : ModuleData) : ModuleData :=
  { d with entries := d.entries.filter fun (n, _) => n != key }

def swapStrLit (old new : String) (target : Name) (d : ModuleData) : ModuleData :=
  mapConst target (mapDefn fun v => { v with value := v.value.replace fun
    | .lit (.strVal s) => if s == old then some (.lit (.strVal new)) else none
    | _ => none }) d

def mkNameExpr : Name → Expr
  | .anonymous => .const ``Lean.Name.anonymous []
  | .str p s => .app (.app (.const ``Lean.Name.str []) (mkNameExpr p)) (.lit (.strVal s))
  | .num p k => .app (.app (.const ``Lean.Name.num []) (mkNameExpr p)) (.lit (.natVal k))

def mkStrListExpr : List String → Expr
  | [] => .app (.const ``List.nil [.zero]) (.const ``String [])
  | s :: tl => .app (.app (.app (.const ``List.cons [.zero]) (.const ``String [])) (.lit (.strVal s))) (mkStrListExpr tl)

def mkPrereDecl (d : Name) (fs : List String) : Expr :=
  .app (.app (.const ``Lean.Syntax.Preresolved.decl []) (mkNameExpr d)) (mkStrListExpr fs)

def mkPrereNs (ns : Name) : Expr :=
  .app (.const ``Lean.Syntax.Preresolved.namespace []) (mkNameExpr ns)

def mkAtomStx (val : String) : Expr :=
  .app (.const ``Lean.mkAtom []) (.lit (.strVal val))

def mkPrereListExpr : List Expr → Expr
  | [] => .app (.const ``List.nil [.zero]) (.const ``Lean.Syntax.Preresolved [])
  | hd :: tl => .app (.app (.app (.const ``List.cons [.zero]) (.const ``Lean.Syntax.Preresolved [])) hd) (mkPrereListExpr tl)

def mkIdentStx (raw : String) (val : Name) (prere : List Expr) : Expr :=
  .app (.app (.app (.app (.const ``Lean.Syntax.ident [])
    (.const ``Lean.SourceInfo.none []))
    (.app (.const ``String.toRawSubstring []) (.lit (.strVal raw))))
    (mkNameExpr val))
    (mkPrereListExpr prere)

def mkAutoNode (kind : Name) (children : List Expr) : Expr :=
  let arr := children.foldl (fun a c =>
    .app (.app (.app (.const ``Array.push [.zero]) (.const ``Lean.Syntax [])) a) c)
    (.app (.const ``Array.empty [.zero]) (.const ``Lean.Syntax []))
  .app (.app (.app (.const ``Lean.Syntax.node []) (.const ``Lean.SourceInfo.none []))
    (mkNameExpr kind)) arr

def forgeModulePart0 (tmp : System.FilePath) (label out : String) (modName : Name) (relPath : String)
    (f : ModuleData → ModuleData) : IO Unit := do
  let src := tmp / "fx" / label
  let dst := tmp / "forge" / out
  let exts := #["olean", "olean.server", "olean.private"]
  let parts ← readModuleDataParts (exts.map fun e => src / s!"{relPath}.{e}")
  IO.FS.createDirAll ((dst / s!"{relPath}.olean").parent.getD dst)
  let newParts := (exts.zip parts).mapIdx fun idx (e, (d, _)) =>
    (dst / s!"{relPath}.{e}", if idx == 0 then f d else d)
  saveModuleDataParts modName newParts
  for e in #["ir.sig", "ir"] do
    IO.FS.writeBinFile (dst / s!"{relPath}.{e}") (← IO.FS.readBinFile (src / s!"{relPath}.{e}"))

def pushOrReplaceExt (key : Name) (ents : Array EnvExtensionEntry) (d : ModuleData) : ModuleData :=
  if d.entries.any (·.1 == key) then
    { d with entries := d.entries.map fun (n, es) => if n == key then (n, ents) else (n, es) }
  else { d with entries := d.entries.push (key, ents) }

def runToolchainDirCheck (tmp : System.FilePath) : IO Unit := do
  let checkDir (sub : String) (relFile : String) : IO String := do
    let root := tmp / "fake_lib" / sub
    let p := root / relFile
    IO.FS.createDirAll (p.parent.getD root)
    IO.FS.writeFile p ""
    try
      let mods ← OleanEnvAuditor.listToolchainModules root #[`Init]
      return s!"OK({mods.size})"
    catch e =>
      let msg := e.toString
      match (msg.splitOn "[").drop 1 with
      | rest :: _ => return (rest.splitOn "]").headD "?"
      | [] => return "err"
  let rClean ← checkDir "clean" "Init/Core.olean"
  let rNum ← checkDir "num" "Init/0.olean"
  let rDot ← checkDir "dot" "Init/a.b.olean"
  let rDag ← checkDir "dag" "Init/Evil✝/X.olean"
  IO.println s!"OEA_toolchain_walk: clean={rClean} num={rNum} dot={rDot} dagger={rDag}"

def runOeaReplayChecks : IO Unit := do
  let mkD (n : Name) (val : Expr) (safety : DefinitionSafety) (hints : ReducibilityHints := .opaque) : ConstantInfo :=
    .defnInfo { name := n, levelParams := [], type := natC, value := val, hints, safety, all := [n] }
  let safe := mkD `ep2Safe (.lit (.natVal 1)) .safe
  let safe2 := mkD `ep2Safe (.lit (.natVal 2)) .safe
  let safeReg := mkD `ep2Safe (.lit (.natVal 1)) .safe (.regular 1)
  let part := mkD `ep2Part (.lit (.natVal 1)) .partial
  let uns := mkD `ep2Uns (.lit (.natVal 1)) .unsafe
  let qt : ConstantInfo := .quotInfo { name := `ep2Q, levelParams := [], type := .sort .zero, kind := .type }
  let ind1 : ConstantInfo := .inductInfo
    { name := `I, levelParams := [], type := .sort .one, numParams := 0, numIndices := 0,
      all := [`I], ctors := [], numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }
  let ind2 : ConstantInfo := .inductInfo
    { name := `I, levelParams := [], type := .sort .one, numParams := 0, numIndices := 0,
      all := [`I], ctors := [], numNested := 1, isRec := false, isUnsafe := false, isReflexive := false }
  IO.println s!"OEA_replay_gate: safe={OleanEnvAuditor.replaySafeCandidate safe} partial={OleanEnvAuditor.replaySafeCandidate part} unsafe={OleanEnvAuditor.replaySafeCandidate uns} quot={OleanEnvAuditor.replaySafeCandidate qt}"
  IO.println s!"OEA_kernel_exact_eq: self={OleanEnvAuditor.kernelConstExactEq safe safe} value={OleanEnvAuditor.kernelConstExactEq safe safe2} hints={OleanEnvAuditor.kernelConstExactEq safe safeReg} indNested={OleanEnvAuditor.kernelConstExactEq ind1 ind2}"

#eval show IO Unit from do
  let some tmpStr ← IO.getEnv "ANNEAL_EP2_TMPDIR" | throw <| IO.userError "missing ANNEAL_EP2_TMPDIR"
  let tmp : System.FilePath := ⟨tmpStr⟩
  -- Structured-name parsing grid (pinned against Python and TrustedBoundary).
  let vectors ← IO.ofExcept <| (← IO.ofExcept <| Json.parse (← IO.FS.readFile (tmp / "parse_vectors.json"))).getArr?
  let vectors ← vectors.mapM fun v => IO.ofExcept v.getStr?
  let grid := String.ofList (vectors.toList.map parseCell)
  IO.FS.writeFile (tmp / "oea_parse_grid.txt") grid
  let cnt (c : Char) := (grid.toList.filter (· == c)).length
  IO.println s!"OEA_parse_grid: n={grid.length} B={cnt 'B'} U={cnt 'U'} M={cnt 'M'} rejected={cnt '-'}"
  let quotSpoof := nm ["Quot.sound"]
  IO.println s!"OEA_v1_structured: spoofNe={quotSpoof != ``Quot.sound} sameRender={quotSpoof.toString (escape := false) == (``Quot.sound).toString (escape := false)} spoofWellFormed={OleanEnvAuditor.nameComponentsWellFormed .userDecl quotSpoof}"
  runAdmission
  runModPaths
  runToolchainDirCheck tmp
  runOeaReplayChecks
  -- `_at_` helper names really occur in the honest fixture's compiled table.
  let (atData, _) ← readModuleData (tmp / "fx" / "v2_at_helper" / "Proof/AtHelper.olean")
  let atNames := atData.extraConstNames.filter fun n => n.components.contains `_at_
  let atOk := atNames.all fun n => nameOk `Proof.AtHelper n true && !nameOk `Proof.AtHelper n false
  IO.println s!"OEA_at_helper_fixture: atHelpers={decide (atNames.size > 0)} helperOnly={atOk}"
  -- Pure `ModuleData` forging of compiled fixtures.
  forgeSingle tmp "honest_base" "v2_name_num" `Proof.HonestBase "Proof/HonestBase"
    (renameConst `hb1_eq ((nm ["hb1_eq"]).num 0))
  forgeSingle tmp "v2_at_helper" "v2_at_kernel" `Proof.AtHelper "Proof/AtHelper"
    (renameConst `useMapped ((privName ["Proof", "AtHelper"] ["mapped"]).components.foldl (· ++ ·) (nm ["useMapped", "_at_"])))
  -- Compiled import of a dotted-component module (`Bad.Imp.olean` loaded by
  -- `verify-audit`).
  let (hbData, _) ← readModuleData (tmp / "fx" / "honest_base" / "Proof/HonestBase.olean")
  IO.FS.createDirAll (tmp / "forge" / "v2_dot_imp")
  saveModuleData (tmp / "forge" / "v2_dot_imp" / "Bad.Imp.olean") (nm ["Bad.Imp"])
    { hbData with constNames := #[], constants := #[], extraConstNames := #[], entries := #[] }
  forgeSingle tmp "vf_honest_cert" "v2_dot_imp" `Verify.HonestCert "Verify/HonestCert" fun d =>
    { d with imports := d.imports.push { module := nm ["Bad.Imp"] } }
  for (variant, f) in companionForgeries do
    forgeSingle tmp "v3_honest_rec" s!"v3_comp_{variant}" `Proof.HonestRec "Proof/HonestRec" f
  -- Duplicate reserved theorem (`rf.eq_1`) copies in `ResA.Mod` and `ResB.Mod`.
  let (resAData, _) ← readModuleData (tmp / "fx" / "v3_res_a" / "ResA/Mod.olean")
  let (resBData, _) ← readModuleData (tmp / "fx" / "v3_res_b" / "ResB/Mod.olean")
  IO.println s!"OEA_forge_dup_res: inA={resAData.constNames.contains `rf.eq_1} inB={resBData.constNames.contains `rf.eq_1}"
  let mapThm (target : Name) (f : TheoremVal → TheoremVal) (d : ModuleData) : ModuleData :=
    mapConst target (fun | .thmInfo tv => .thmInfo (f tv) | other => other) d
  forgeSingle tmp "v3_res_b" "v3_res_bogus" `ResB.Mod "ResB/Mod"
    (mapThm `rf.eq_1 fun tv => { tv with value := .lit (.natVal 0) })
  forgeSingle tmp "v3_res_b" "v3_res_level" `ResB.Mod "ResB/Mod"
    (mapThm `rf.eq_1 fun tv => { tv with value := .app (.lam `x (.sort (.param `u)) tv.value .default) natC })
  forgeSingle tmp "v3_res_b" "v3_res_circ" `ResB.Mod "ResB/Mod"
    (mapThm `rf.eq_1 fun tv => { tv with value := .const `rf.eq_1 [] })
  forgeSingle tmp "v3_res_a" "v3_res_bogus_first" `ResA.Mod "ResA/Mod"
    (mapThm `rf.eq_1 fun tv => { tv with value := .lit (.natVal 0) })
  -- Trailing empty `Lean.aliasExtension` table shadowing the real alias table.
  let trailingAlias (d : ModuleData) : ModuleData := { d with entries := d.entries.push (`Lean.aliasExtension, #[]) }
  forgeSingle tmp "v4_trusted_export" "v4_dup_alias_honest" `Trusted.HonestExport "Trusted/HonestExport" trailingAlias
  forgeSingle tmp "v4_export_unsafe" "v4_dup_alias_unsafe" `Proof.ExportUnsafe "Proof/ExportUnsafe" trailingAlias
  forgeSingle tmp "v4_simp_spec" "v4_simp_only" `Proof.SimpSpec "Proof/SimpSpec" (dropExt `Lean.indirectModUseExt)
  let (simpUnsafeData, _) ← readModuleData (tmp / "fx" / "v4_simp_unsafe" / "Proof/SimpUnsafe.olean")
  let simpUnsafeEnts := (simpUnsafeData.entries.find? (·.1 == `Lean.Meta.simpExtension)).map (·.2) |>.getD #[]
  forgeSingle tmp "honest_base" "v4_simp_unsafe_only" `Proof.HonestBase "Proof/HonestBase"
    (pushOrReplaceExt `Lean.Meta.simpExtension simpUnsafeEnts)
  forgeModule tmp "v4_mod_simp" "v4_mod_simp_only" `Proof.ModSimp "Proof/ModSimp" (dropExt `Lean.indirectModUseExt)
  -- `instanceExtension` & `defaultInstanceExtension` (single-part and
  -- part-0-only 3-part).
  let (instData, _) ← readModuleData (tmp / "fx" / "v4_inst_src" / "Proof/InstSrc.olean")
  let instEnts := (instData.entries.find? (·.1 == `Lean.Meta.instanceExtension)).map (·.2) |>.getD #[]
  let defInstEnts := (instData.entries.find? (·.1 == `Lean.Meta.defaultInstanceExtension)).map (·.2) |>.getD #[]
  IO.println s!"OEA_forge_inst: instEntries={instEnts.size} defInstEntries={defInstEnts.size}"
  forgeSingle tmp "honest_base" "v4_inst_val" `Proof.HonestBase "Proof/HonestBase"
    (pushOrReplaceExt `Lean.Meta.instanceExtension instEnts)
  forgeSingle tmp "honest_base" "v4_definst" `Proof.HonestBase "Proof/HonestBase"
    (pushOrReplaceExt `Lean.Meta.defaultInstanceExtension defInstEnts)
  -- Part-0-only 3-part `module` smuggling (parts 1 and 2 stay untouched from
  -- `v4_mod_honest`).
  let (modExp0, _) ← readModuleData (tmp / "fx" / "v4_mod_export" / "Proof/ModExport.olean")
  let modExpAlias := (modExp0.entries.find? (·.1 == `Lean.aliasExtension)).map (·.2) |>.getD #[]
  forgeModulePart0 tmp "v4_mod_honest" "v4_mod_part0_alias" `Proof.ModHonest "Proof/ModHonest"
    (pushOrReplaceExt `Lean.aliasExtension modExpAlias)
  let (modSimp0, _) ← readModuleData (tmp / "fx" / "v4_mod_simp" / "Proof/ModSimp.olean")
  let modSimpEnts := (modSimp0.entries.find? (·.1 == `Lean.Meta.simpExtension)).map (·.2) |>.getD #[]
  forgeModulePart0 tmp "v4_mod_honest" "v4_mod_part0_simp" `Proof.ModHonest "Proof/ModHonest"
    (pushOrReplaceExt `Lean.Meta.simpExtension modSimpEnts)
  forgeModulePart0 tmp "v4_mod_honest" "v4_mod_part0_inst" `Proof.ModHonest "Proof/ModHonest"
    (pushOrReplaceExt `Lean.Meta.instanceExtension instEnts)
  forgeModulePart0 tmp "v4_mod_honest" "v4_mod_part0_definst" `Proof.ModHonest "Proof/ModHonest"
    (pushOrReplaceExt `Lean.Meta.defaultInstanceExtension defInstEnts)
  let (synData, _) ← readModuleData (tmp / "fx" / "v4_syntax" / "Proof/Syntax.olean")
  let synExt := (synData.entries.find? (·.1 == `Lean.Parser.parserExtension)).map (·.2) |>.getD #[]
  forgeModulePart0 tmp "v4_mod_honest" "v4_mod_part0_ext" `Proof.ModHonest "Proof/ModHonest"
    (pushOrReplaceExt `Lean.Parser.parserExtension synExt)
  -- `autoParam` payload attack matrix.
  forgeSingle tmp "v4_auto" "v4_auto_set_option" `Proof.Auto "Proof/Auto"
    (swapStrLit "exact" "set_option" (nm ["fa", "_auto_1"]))
  let setAutoVal (val : Expr) (d : ModuleData) : ModuleData :=
    mapConst (nm ["fa", "_auto_1"]) (mapDefn fun v => { v with value := val }) d
  forgeSingle tmp "v4_auto" "v4_auto_prere_field" `Proof.Auto "Proof/Auto"
    (setAutoVal (mkAutoNode `Lean.Parser.Tactic.tacticSeq [mkIdentStx "x" `x [mkPrereDecl `Array ["mapMUnsafe"]]]))
  forgeSingle tmp "v4_auto" "v4_auto_prere_ns" `Proof.Auto "Proof/Auto"
    (setAutoVal (mkAutoNode `Lean.Parser.Tactic.tacticSeq [mkIdentStx "x" `x [mkPrereNs `IO]]))
  forgeSingle tmp "v4_auto" "v4_auto_decide_native" `Proof.Auto "Proof/Auto"
    (setAutoVal (mkAutoNode `Lean.Parser.Tactic.decide [mkAtomStx "native"]))
  forgeSingle tmp "v4_auto" "v4_auto_priv_lean" `Proof.Auto "Proof/Auto"
    (setAutoVal (mkAutoNode `Lean.Parser.Tactic.tacticSeq [mkIdentStx "evil" (privName ["Lean", "Elab"] ["evil"]) []]))
  forgeSingle tmp "v4_auto" "v4_auto_root2_priv" `Proof.Auto "Proof/Auto"
    (setAutoVal (mkAutoNode `Lean.Parser.Tactic.tacticSeq
      [mkIdentStx "x" `x [mkPrereDecl ((nm ["_root_", "_root_"]) ++ privName ["Lean", "Elab"] ["evil"]) []]]))
  forgeSingle tmp "v4_auto" "v4_auto_dotted_io" `Proof.Auto "Proof/Auto"
    (setAutoVal (mkAutoNode `Lean.Parser.Tactic.tacticSeq [mkIdentStx "IO.println" (nm ["IO.println"]) []]))
  forgeSingle tmp "v4_auto" "v4_auto_tactic_open" `Proof.Auto "Proof/Auto"
    (setAutoVal (mkAutoNode `Lean.Parser.Tactic.open []))
  forgeSingle tmp "v4_auto" "v4_auto_raw_unsafe" `Proof.Auto "Proof/Auto"
    (setAutoVal (mkAutoNode `Lean.Parser.Tactic.tacticSeq [mkIdentStx "Array.mapMUnsafe" `Array.mapMUnsafe []]))
  forgeSingle tmp "v4_auto" "v4_auto_direct_ref" `Proof.Auto "Proof/Auto"
    (mapConst `fa (mapDefn fun v =>
      match v.value with
      | .lam n dom _ bi =>
        let body := Expr.app (.lam `_ natC (.bvar 1) .default) (.const (nm ["fa", "_auto_1"]) [])
        { v with value := .lam n dom body bi }
      | _ => v))
  forgeSingle tmp "honest_base" "v4_auto_bare" `Proof.HonestBase "Proof/HonestBase"
    (mapConst `hb1 (mapDefn fun v => { v with value := .const ``autoParam [.succ .zero] }))
  -- `malformedOleanTable`: `constNames` mismatch and intra-module duplicate
  -- constant.
  forgeSingle tmp "honest_base" "v4_constnames_mismatch" `Proof.HonestBase "Proof/HonestBase" fun d =>
    { d with constNames := d.constNames.reverse }
  forgeSingle tmp "honest_base" "v4_constnames_dup" `Proof.HonestBase "Proof/HonestBase" fun d =>
    match d.constNames[0]?, d.constants[0]? with
    | some cn, some ci => { d with constNames := d.constNames.push cn, constants := d.constants.push ci }
    | _, _ => d
  forgeSingle tmp "honest_base" "v4_ir_foreign" `Proof.HonestBase "Proof/HonestBase" fun d =>
    { d with extraConstNames := d.extraConstNames.push ``Nat.add }
  -- Foreign `metaExt` table transplanted from the honest `autoParam` fixture.
  let (autoData, _) ← readModuleData (tmp / "fx" / "v4_auto" / "Proof/Auto.olean")
  let metaTable := (autoData.entries.find? (·.1 == OleanEnvAuditor.metaExtName)).map (·.2) |>.getD #[]
  IO.println s!"OEA_forge_meta: honestAutoMetaEntries={metaTable.size}"
  forgeSingle tmp "honest_base" "v4_meta_foreign" `Proof.HonestBase "Proof/HonestBase"
    (pushOrReplaceExt OleanEnvAuditor.metaExtName metaTable)
  let (simpOnly, _) ← readModuleData (tmp / "forge" / "v4_simp_only" / "Proof/SimpSpec.olean")
  let (simpOrig, _) ← readModuleData (tmp / "fx" / "v4_simp_spec" / "Proof/SimpSpec.olean")
  IO.println s!"OEA_forge_simp_only: before={(entryKeys simpOrig).contains `Lean.indirectModUseExt} after={(entryKeys simpOnly).contains `Lean.indirectModUseExt} simpKept={(entryKeys simpOnly).contains `Lean.Meta.simpExtension}"
  let (dup, _) ← readModuleData (tmp / "forge" / "v4_dup_alias_unsafe" / "Proof/ExportUnsafe.olean")
  let aliasTables := dup.entries.filter (·.1 == `Lean.aliasExtension)
  IO.println s!"OEA_forge_dup_alias: aliasTables={aliasTables.size} sizes={aliasTables.map (·.2.size)}"

end
"##

/-- Nested harness importing the compiled production `TrustedBoundary`. -/
private def harnessTbSource : String :=
  r##"import TrustedBoundary
import Lean.Data.Json

open Lean

/-! Nested live harness for the compiled production `TrustedBoundary`:
structured-name parsing parity, compiled-name admission, option/native-axiom
recognition, and and the `strictReplay` pre-replay and post-replay gate. -/

def nm (parts : List String) : Name := parts.foldl Name.str .anonymous

def parseCell (s : String) : Char :=
  match TrustedBoundary.parseCanonicalName? .userDecl s, TrustedBoundary.parseCanonicalName? .module s with
  | some _, some _ => 'B'
  | some _, none => 'U'
  | none, some _ => 'M'
  | none, none => '-'

def privName (modParts : List String) (rest : List String) : Name :=
  rest.foldl Name.str ((nm ("_private" :: modParts)).num 0)

def scalarsDecl (last : String) : Name :=
  nm ["Anneal", "Scalars", "_root_", "Trusted", "Rustc", "V2026_06_01", "MirAst", "ScalarInt", last]

def atHelperName : Name :=
  ((privName ["Mod"] ["mapped", "spec_0"]).components.foldl (fun acc c => acc ++ c)
    (nm ["List", "mapTR", "loop", "_at_"]))

def admissionTable : Array (String × Name × Name × Bool × Bool) := #[
  ("plain", `M, `Foo.bar, true, true),
  ("atHelper", `M, atHelperName, true, false),
  ("atKernelPlain", `M, nm ["List", "map", "_at_", "f"], true, false),
  ("atTrailingEmpty", `M, nm ["List", "map", "_at_"], false, false),
  ("atLeadingEmpty", `M, nm ["_at_", "f"], false, false),
  ("atEmbeddedRoot", `M, nm ["List", "map", "_at_", "_root_", "f"], false, false),
  ("atModulelessPrivate", `M, (nm ["List", "map", "_at_", "_private"]).num 0 ++ `f, false, false),
  ("embeddedRoot", `M, nm ["Foo", "_root_", "bar"], false, false),
  ("modulelessPrivate", `M, (nm ["_private"]).num 0 ++ `f, false, false),
  ("nameNum", `M, (nm ["Foo"]).num 3, false, false),
  ("dottedComponent", `M, nm ["Quot.sound"], false, false),
  ("qRoot", `M, nm ["?root"], false, false),
  ("hashRoot", `M, nm ["#root"], false, false),
  ("scalarsToBitVec", nm ["Anneal", "Scalars"], scalarsDecl "toBitVec", true, true),
  ("scalarsEvil", nm ["Anneal", "Scalars"], scalarsDecl "evil", false, false),
  ("scalarsOtherModule", nm ["Anneal", "Other"], scalarsDecl "toBitVec", false, false),
  ("scalarsBoxed", nm ["Anneal", "Scalars"], scalarsDecl "toBitVec" |>.str "_boxed", true, false)]

def mkDefn (n : Name) (ty val : Expr) (safety : DefinitionSafety) : ConstantInfo :=
  .defnInfo { name := n, levelParams := [], type := ty, value := val, hints := .opaque, safety, all := [n] }

/-- The policy tag of a `strictReplay` rejection (or `OK`). -/
def replayTag (base : Environment) (locals : List (Name × ConstantInfo)) : IO String := do
  try
    TrustedBoundary.strictReplay base (Std.HashMap.ofList locals)
    return "OK"
  catch e =>
    let msg := e.toString
    match (msg.splitOn "[").drop 1 with
    | rest :: _ => return (rest.splitOn "]").headD "?"
    | [] => return s!"untagged({msg})"

#eval show IO Unit from do
  let some tmpStr ← IO.getEnv "ANNEAL_EP2_TMPDIR" | throw <| IO.userError "missing ANNEAL_EP2_TMPDIR"
  let tmp : System.FilePath := ⟨tmpStr⟩
  let vectors ← IO.ofExcept <| (← IO.ofExcept <| Json.parse (← IO.FS.readFile (tmp / "parse_vectors.json"))).getArr?
  let vectors ← vectors.mapM fun v => IO.ofExcept v.getStr?
  let grid := String.ofList (vectors.toList.map parseCell)
  IO.FS.writeFile (tmp / "tb_parse_grid.txt") grid
  let cnt (c : Char) := (grid.toList.filter (· == c)).length
  IO.println s!"TB_parse_grid: n={grid.length} B={cnt 'B'} U={cnt 'U'} M={cnt 'M'} rejected={cnt '-'}"
  let bad := admissionTable.filterMap fun (lbl, m, n, h, k) =>
    if TrustedBoundary.compiledDeclNameAdmitted m n true == h && TrustedBoundary.compiledDeclNameAdmitted m n false == k
    then none else some lbl
  IO.println s!"TB_admission: n={admissionTable.size} bad={bad}"
  -- Structured option, root, and native-axiom recognition (never through
  -- `Name.toString` prefixes).
  let opts : Array (Name × Bool) := #[(`pp.all, true), (`linter.unusedVariables, true), (`maxHeartbeats, true),
    ((nm ["pp"]).num 0, false), (nm ["pp.x"], false), (`pp, false), (nm ["pp", "Evil✝"], false),
    (`debug.skipKernelTC, false), (nm ["pp", "a\u200bb"], false)]
  let optBad := opts.filterMap fun (n, want) =>
    if TrustedBoundary.isAllowedOptionName n == want then none else some n
  IO.println s!"TB_option_names: n={opts.size} bad={optBad}"
  let roots : Array (Name × Name × Bool) := #[(`Assumptions, `Assumptions.Foo, true),
    (`Assumptions, (nm ["Assumptions"]).num 0, false), (`Assumptions, nm ["Assumptions.Spoof"], false),
    (`Proof, nm ["Proof", "Fake✝"], false), (`Proof, `Proof, false), (`Verify, `Verify.X, true)]
  let rootBad := roots.filterMap fun (r, m, want) =>
    if TrustedBoundary.hasModRoot r m == want then none else some m
  IO.println s!"TB_mod_roots: n={roots.size} bad={rootBad}"
  let natives : Array (Name × Bool) := #[(nm ["Proof", "Foo", "_native", "ax_0"], true),
    (nm ["Proof", "Foo._native.ax_0"], false), (nm ["foo._native.bar"], false), (``Lean.ofReduceBool, true)]
  let nativeBad := natives.filterMap fun (n, want) =>
    if TrustedBoundary.isNativeDecideAxiom n == want then none else some n
  IO.println s!"TB_native_names: n={natives.size} bad={nativeBad}"
  -- `strictReplay`: pre-replay hard gate and post-replay completeness.
  initSearchPath (← findSysroot)
  let base ← importModules #[{ module := `Init }] {} (trustLevel := 0) (loadExts := false)
  let natC : Expr := .const `Nat []
  let one : Expr := .lit (.natVal 1)
  let honest := mkDefn `ep2Honest natC one .safe
  let part := mkDefn `ep2Part natC one .partial
  let uns := mkDefn `ep2Unsafe natC one .unsafe
  let shadow := mkDefn ``Nat.add (.forallE `a natC (.forallE `b natC natC .default) .default)
    (.lam `a natC (.lam `b natC (.bvar 1) .default) .default) .safe
  let quot := ConstantInfo.quotInfo { name := `ep2Quot, levelParams := [], type := .sort .zero, kind := .type }
  let bogus := mkDefn `ep2Bogus natC (.sort .zero) .safe
  IO.println s!"TB_replay_1: honest={← replayTag base [(`ep2Honest, honest)]} partial={← replayTag base [(`ep2Part, part)]}"
  IO.println s!"TB_replay_2: unsafe={← replayTag base [(`ep2Unsafe, uns)]} quot={← replayTag base [(`ep2Quot, quot)]}"
  IO.println s!"TB_replay_3: shadow={← replayTag base [(``Nat.add, shadow)]} empty={← replayTag base []}"
  let bogusTag ← replayTag base [(`ep2Bogus, bogus)]
  IO.println s!"TB_replay_4: illTypedRejected={bogusTag != "OK"}"
  -- `kernelConstExactEq`: exact (not `==`-up-to-binder-info) kernel equality.
  let honest2 := mkDefn `ep2Honest natC (.lit (.natVal 2)) .safe
  let honestReg : ConstantInfo := .defnInfo { name := `ep2Honest, levelParams := [], type := natC, value := one, hints := .regular 1, safety := .safe, all := [`ep2Honest] }
  let ind1 : ConstantInfo := .inductInfo
    { name := `I, levelParams := [], type := .sort .one, numParams := 0, numIndices := 0,
      all := [`I], ctors := [], numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }
  let ind2 : ConstantInfo := .inductInfo
    { name := `I, levelParams := [], type := .sort .one, numParams := 0, numIndices := 0,
      all := [`I], ctors := [], numNested := 1, isRec := false, isUnsafe := false, isReflexive := false }
  IO.println s!"TB_kernel_exact_eq: self={TrustedBoundary.kernelConstExactEq honest honest} value={TrustedBoundary.kernelConstExactEq honest honest2} safety={TrustedBoundary.kernelConstExactEq honest part} hints={TrustedBoundary.kernelConstExactEq honest honestReg} indNested={TrustedBoundary.kernelConstExactEq ind1 ind2}"
"##

/-- Run one child process to completion; any non-zero exit fails the whole
suite (a broken stage is never mistaken for a passing one). -/
private def runChecked (label : String) (cfg : IO.Process.SpawnArgs) : IO String := do
  let out ← IO.Process.output cfg
  if out.exitCode != 0 then
    throw <| IO.userError s!"{label} failed ({out.exitCode}):\n{out.stdout}\n{out.stderr}"
  return out.stdout

/-- Run several stages concurrently on dedicated threads and collect their
standard outputs in order. -/
private def runConcurrently (stages : Array (String × IO.Process.SpawnArgs)) : IO (Array String) := do
  let tasks ← stages.mapM fun (label, cfg) => IO.asTask (runChecked label cfg) .dedicated
  tasks.mapM fun t => do IO.ofExcept (← IO.wait t)

private def printLines (text : String) : IO Unit :=
  for line in text.splitOn "\n" do
    if !line.isEmpty then IO.println line

private def runLiveSuite : IO Unit := do
  let mkOut ← IO.Process.output { cmd := "mktemp", args := #["-d", "/tmp/anneal_ep2_dnr_XXXXXX"] }
  if mkOut.exitCode != 0 then
    throw <| IO.userError s!"mktemp -d failed: {mkOut.stderr}"
  let tmpDir ← IO.FS.realPath ⟨mkOut.stdout.trimAscii.toString⟩
  try
    let leanBin := (← IO.getEnv "LEAN").getD "lean"
    let prefOut ← IO.Process.output { cmd := leanBin, args := #["--print-prefix"] }
    if prefOut.exitCode != 0 then
      throw <| IO.userError s!"lean --print-prefix failed: {prefOut.stderr}"
    let sysroot ← IO.FS.realPath ⟨prefOut.stdout.trimAscii.toString⟩
    let repoDir ← IO.FS.realPath ⟨"."⟩
    let basePath := (← IO.getEnv "LEAN_PATH").getD ""
    let childPath := if basePath.isEmpty then tmpDir.toString else s!"{tmpDir}:{basePath}"
    let driver := tmpDir / "ep2_driver.py"
    IO.FS.writeFile driver driverSource
    IO.FS.writeFile (tmpDir / "HarnessOea.lean") harnessOeaSource
    IO.FS.writeFile (tmpDir / "HarnessTb.lean") harnessTbSource
    let py (mode : String) : IO.Process.SpawnArgs :=
      { cmd := "python3", args := #["-B", driver.toString, mode, repoDir.toString, tmpDir.toString, sysroot.toString] }
    -- Compile both production auditors once (with `-R trusted/audit`, so
    -- the module names are `OleanEnvAuditor` / `TrustedBoundary`) to `.olean`
    -- and C, concurrently with compiling every source fixture.
    let auditorBuild (name : String) : String × IO.Process.SpawnArgs :=
      let args := #["-R", "trusted/audit", "-DwarningAsError=true", "-o", (tmpDir / s!"{name}.olean").toString,
        "-c", (tmpDir / s!"{name}.c").toString, s!"trusted/audit/{name}.lean"]
      (s!"{name}.lean build", { cmd := leanBin, args })
    let stage1 ← runConcurrently #[auditorBuild "OleanEnvAuditor", auditorBuild "TrustedBoundary",
      ("fixture compilation", py "fixtures")]
    -- Link both native auditors, and run the two nested harnesses (pure
    -- checks and `ModuleData` forging) against the compiled `.olean`s.
    let leanc := (sysroot / "bin" / "leanc").toString
    let link (name : String) : String × IO.Process.SpawnArgs :=
      let args := #["-O0", "-rdynamic", "-o", (tmpDir / name).toString, (tmpDir / s!"{name}.c").toString]
      (s!"{name} link", { cmd := leanc, args })
    let harness (name : String) : String × IO.Process.SpawnArgs :=
      let args := #["-DwarningAsError=true", (tmpDir / s!"{name}.lean").toString]
      let env := #[("LEAN_PATH", some childPath), ("ANNEAL_EP2_TMPDIR", some tmpDir.toString)]
      (name, { cmd := leanBin, args, env })
    let stage2 ← runConcurrently #[link "OleanEnvAuditor", link "TrustedBoundary",
      harness "HarnessOea", harness "HarnessTb"]
    IO.FS.writeFile (tmpDir / "stage_fixtures.out") stage1[2]!
    IO.FS.writeFile (tmpDir / "stage_harness_oea.out") stage2[2]!
    IO.FS.writeFile (tmpDir / "stage_harness_tb.out") stage2[3]!
    -- Every auditor CLI case, `check_trusted.py` unit checks, and the live
    -- end-to-end `Checker` pipeline; the driver echoes the earlier stages and
    -- wraps every line at 80 columns.
    printLines (← runChecked "audit driver" (py "audit"))
  finally
    IO.FS.removeDirAll tmpDir
  let stillExists ← tmpDir.pathExists
  IO.println s!"tmp_clean={!stillExists}"

/--
info: PY_fixtures: compiled=81 clean=true
OEA_parse_grid: n=52 B=11 U=3 M=0 rejected=38
OEA_v1_structured: spoofNe=true sameRender=true spoofWellFormed=false
OEA_admission: n=26 bad=#[]
OEA_safeModRelPath: n=10 bad=#[]
OEA_toolchain_walk: clean=OK(1) num=malformedModuleName dot=malformedModuleName
    dagger=malformedModuleName
OEA_replay_gate: safe=true partial=false unsafe=false quot=false
OEA_kernel_exact_eq: self=true value=false hints=false indNested=false
OEA_at_helper_fixture: atHelpers=true helperOnly=true
OEA_forge_dup_res: inA=true inB=true
OEA_forge_inst: instEntries=1 defInstEntries=1
OEA_forge_meta: honestAutoMetaEntries=1
OEA_forge_simp_only: before=true after=false simpKept=true
OEA_forge_dup_alias: aliasTables=2 sizes=#[1, 0]
TB_parse_grid: n=52 B=11 U=3 M=0 rejected=38
TB_admission: n=17 bad=#[]
TB_option_names: n=9 bad=#[]
TB_mod_roots: n=6 bad=#[]
TB_native_names: n=4 bad=#[]
TB_replay_1: honest=OK partial=partialReplayCandidate
TB_replay_2: unsafe=unsafeReplayCandidate quot=unsafeReplayCandidate
TB_replay_3: shadow=replayShadowsBase empty=OK
TB_replay_4: illTypedRejected=true
TB_kernel_exact_eq: self=true value=false safety=false hints=false
    indNested=false
OEA v1_spoof_quot_ac1: rc=1 policy malformedDeclName=1,unapprovedAxiom=1
  why=malformed compiled declaration name `«Quot.sound»
OEA v1_spoof_quot_ac0: rc=1 policy malformedDeclName=1,unapprovedAxiom=1
  why=malformed compiled declaration name `«Quot.sound»
OEA v1_spoof_quot_localax: rc=1 policy malformedDeclName=1
  why=malformed compiled declaration name `«Quot.sound»
TB v1_spoof_quot: audit=malformedDeclName theory=malformedDeclName
    test=malformedDeclName
  why=malformed declaration name `«Quot.sound» in Proof.SpoofQuot
OEA v1_spoof_choice_ac1: rc=1 policy malformedDeclName=1,unapprovedAxiom=1
  why=malformed compiled declaration name `«Classical.choice»
OEA v1_spoof_choice_ac0: rc=1 policy malformedDeclName=1,unapprovedAxiom=1
  why=malformed compiled declaration name `«Classical.choice»
OEA v1_spoof_choice_localax: rc=1 policy malformedDeclName=1
  why=malformed compiled declaration name `«Classical.choice»
TB v1_spoof_choice: audit=malformedDeclName theory=malformedDeclName
    test=malformedDeclName
  why=malformed declaration name `«Classical.choice» in Proof.SpoofChoice
OEA v1_prelude_quot: rc=1 policy compilerOverrideAttribute=1,unapprovedAxiom=1
  why=non-toolchain re-declaration of foundational axiom
OEA v1_prelude_quot_localax: rc=1 policy
    compilerOverrideAttribute=1,unapprovedAxiom=1
  why=non-toolchain re-declaration of foundational axiom
TB v1_prelude_quot: audit=- theory=-
  audit: why=Trusted axiom Quot.sound
  theory: why=strict axiom declaration Quot.sound in Proof.PreludeQuot
OEA pos_ax_all_ac1: rc=0 ok replay=True axioms=['Classical.choice',
    'Quot.sound', 'propext'] companions=0
OEA neg_ax_all_ac0: rc=1 policy unapprovedAxiom=1
  why=Classical.choice is forbidden under constructive policy
OEA pos_ax_pq_ac0: rc=0 ok replay=True axioms=['Quot.sound', 'propext']
    companions=0
TB pos_ax_all: audit=OK theory=OK test=OK
TB neg_ax_all_nochoice_policy: audit=- theory=-
  why=unapproved axiom Classical.choice from Init.Prelude
TBV vf_spoof_quot: rc=1 policy tag=malformedDeclName
  why=malformed declaration name `«Quot.sound» in Proof.SpoofQuot
TBV vf_spoof_choice: rc=1 policy tag=malformedDeclName
  why=malformed declaration name `«Classical.choice» in Proof.SpoofChoice
OEA req_ax_guillemet: rc=1 policy req:malformedDeclName
  why=malformed olean-audit request field axioms
TBR tbreq_ax_guillemet: tag=malformedDeclName why=invalid axiom policy
OEA req_ax_inner_guillemet: rc=1 policy req:malformedDeclName
  why=malformed olean-audit request field axioms
TBR tbreq_ax_inner_guillemet: tag=malformedDeclName why=invalid axiom policy
OEA req_ax_empty_seg: rc=1 policy req:malformedDeclName
  why=malformed olean-audit request field axioms
TBR tbreq_ax_empty_seg: tag=malformedDeclName why=invalid axiom policy
OEA req_ax_trailing_dot: rc=1 policy req:malformedDeclName
  why=malformed olean-audit request field axioms
TBR tbreq_ax_trailing_dot: tag=malformedDeclName why=invalid axiom policy
OEA req_ax_mod_slash: rc=1 policy req:malformedModuleName
  why=malformed olean-audit request field axioms
TBR tbreq_ax_mod_slash: tag=malformedModuleName why=invalid axiom policy
OEA req_ax_mod_num: rc=1 policy req:malformedModuleName
  why=malformed olean-audit request field axioms
TBR tbreq_ax_mod_num: tag=malformedModuleName why=invalid axiom policy
OEA req_ax_mod_guillemet: rc=1 policy req:malformedModuleName
  why=malformed olean-audit request field axioms
TBR tbreq_ax_mod_guillemet: tag=malformedModuleName why=invalid axiom policy
OEA req_mod_num: rc=1 policy req:malformedModuleName
  why=invalid root module name
TBR tbreq_mod_num: tag=malformedModuleName why=invalid testModules
OEA req_mod_proof_num: rc=1 policy req:malformedModuleName
  why=invalid root module name
TBR tbreq_mod_proof_num: tag=malformedModuleName why=invalid testModules
OEA req_mod_assumptions_num: rc=1 policy req:malformedModuleName
  why=invalid root module name
TBR tbreq_mod_assumptions_num: tag=malformedModuleName why=invalid testModules
OEA req_mod_assumptions_spoof: rc=1 policy req:malformedModuleName
  why=invalid root module name
TBR tbreq_mod_assumptions_spoof: tag=malformedModuleName why=invalid testModules
OEA req_mod_dagger: rc=1 policy req:malformedModuleName
  why=invalid root module name
TBR tbreq_mod_dagger: tag=malformedModuleName why=invalid testModules
OEA req_mod_qroot: rc=1 policy req:malformedModuleName
  why=invalid root module name
TBR tbreq_mod_qroot: tag=malformedModuleName why=invalid testModules
OEA req_mod_hashroot: rc=1 policy req:malformedModuleName
  why=invalid root module name
TBR tbreq_mod_hashroot: tag=malformedModuleName why=invalid testModules
OEA req_mod_zwsp: rc=1 policy req:malformedModuleName
  why=invalid root module name
TBR tbreq_mod_zwsp: tag=malformedModuleName why=invalid testModules
OEA req_mod_ogham: rc=1 policy req:malformedModuleName
  why=invalid root module name
TBR tbreq_mod_ogham: tag=malformedModuleName why=invalid testModules
OEA req_mod_bom: rc=1 policy req:malformedModuleName
  why=invalid root module name
TBR tbreq_mod_bom: tag=malformedModuleName why=invalid testModules
OEA req_mod_dotdot: rc=1 policy req:malformedModuleName
  why=invalid root module name
TBR tbreq_mod_dotdot: tag=malformedModuleName why=invalid testModules
OEA req_mod_slash: rc=1 policy req:malformedModuleName
  why=invalid root module name
TBR tbreq_mod_slash: tag=malformedModuleName why=invalid testModules
OEA req_mod_empty_seg: rc=1 policy req:malformedModuleName
  why=invalid root module name
TBR tbreq_mod_empty_seg: tag=malformedModuleName why=invalid testModules
OEA req_mod_nul: rc=1 policy req:malformedModuleName
  why=invalid root module name
TBR tbreq_mod_nul: tag=malformedModuleName why=invalid testModules
TBR tbreq_setup_import_num: tag=malformedModuleName why=malformed setup import
TBR tbreq_setup_module: tag=malformedModuleName why=invalid setup module
TBR tbreq_setup_ok: rc=0 ok
TBR tbreq_graph_tests: rc=0 ok graphTests=True
TBR tbreq_audit_bad_graph: tag=- why=compiled module/import DAG differs from
    admitted DAG
TBR tbreq_preflight_bad_graph: tag=- why=compiled module/import DAG differs from
    admitted DAG
TBR tbreq_dup_artifact: tag=- why=duplicate artifact module Proof.HonestBase
TBR tbreq_pf_bad_allowed_ax: tag=malformedModuleName why=invalid allowed axiom
    module
OEA req_toolchain_root_bad: rc=1 policy req:-
  why=unsupported toolchain root Foo
OEA req_toolchain_root_dup: rc=1 policy req:-
  why=duplicate toolchain root Init
OEA req_toolchain_root_empty: rc=1 policy req:-
  why=olean-audit request has no toolchainRoots
OEA req_dup_axiom: rc=1 policy req:-
  why=duplicate entry propext from Init.Core
OEA req_bad_foundation: rc=1 policy req:malformedModuleName
  why=invalid foundation module name
OEA req_empty_roots: rc=1 policy req:-
  why=olean-audit request has no root modules
OEA req_empty_modules: rc=1 policy req:-
  why=olean-audit request has no audited modules
TBV vf_req_module: rc=1 policy tag=-
  why=statement must be a Trusted.VerificationResult certificate type
OEA v2_decl_dot: rc=1 policy malformedDeclName=1
  why=(Proof.DeclDot): malformed compiled declaration name
TB v2_decl_dot: audit=malformedDeclName theory=malformedDeclName
  why=in Proof.DeclDot
OEA v2_decl_slash: rc=1 policy malformedDeclName=1
  why=(Proof.DeclSlash): malformed compiled declaration name
TB v2_decl_slash: audit=malformedDeclName theory=malformedDeclName
  why=in Proof.DeclSlash
OEA v2_decl_zwsp: rc=1 policy malformedDeclName=1
  why=(Proof.DeclZwsp): malformed compiled declaration name
TB v2_decl_zwsp: audit=malformedDeclName theory=malformedDeclName
  why=in Proof.DeclZwsp
OEA v2_decl_ogham: rc=1 policy malformedDeclName=1
  why=(Proof.DeclOgham): malformed compiled declaration name
TB v2_decl_ogham: audit=malformedDeclName theory=malformedDeclName
  why=in Proof.DeclOgham
OEA v2_decl_bom: rc=1 policy malformedDeclName=1
  why=(Proof.DeclBom): malformed compiled declaration name
TB v2_decl_bom: audit=malformedDeclName theory=malformedDeclName
  why=in Proof.DeclBom
OEA v2_decl_dagger: rc=1 policy malformedDeclName=1
  why=(Proof.DeclDagger): malformed compiled declaration name
TB v2_decl_dagger: audit=malformedDeclName theory=malformedDeclName
  why=in Proof.DeclDagger
OEA v2_decl_qroot: rc=1 policy malformedDeclName=1
  why=(Proof.DeclQRoot): malformed compiled declaration name
TB v2_decl_qroot: audit=malformedDeclName theory=malformedDeclName
  why=in Proof.DeclQRoot
OEA v2_decl_hashroot: rc=1 policy malformedDeclName=1
  why=(Proof.DeclHashRoot): malformed compiled declaration name
TB v2_decl_hashroot: audit=malformedDeclName theory=malformedDeclName
  why=in Proof.DeclHashRoot
OEA v2_decl_assumptions: rc=1 policy malformedDeclName=1
  why=(Proof.DeclAssumptions): malformed compiled declaration name
TB v2_decl_assumptions: audit=malformedDeclName theory=malformedDeclName
  why=in Proof.DeclAssumptions
OEA v2_decl_prooffake: rc=1 policy malformedDeclName=1
  why=(Proof.DeclProofFake): malformed compiled declaration name
TB v2_decl_prooffake: audit=malformedDeclName theory=malformedDeclName
  why=in Proof.DeclProofFake
OEA pos_honest_base: rc=0 ok replay=True axioms=[] companions=0
TB pos_honest_base: audit=OK theory=OK test=OK
OEA v2_name_num: rc=1 policy
    forgedExportedAxioms=2,malformedDeclName=1,missingDeclaration=1
  why=malformed compiled declaration name Lean.Name.mkNum `hb1_eq 0
TB v2_name_num: audit=malformedDeclName theory=malformedDeclName
  why=malformed declaration name Lean.Name.mkNum `hb1_eq 0
OEA pos_at_helper: rc=0 ok replay=True axioms=[] companions=0
TB pos_at_helper: audit=OK theory=OK test=OK
OEA v2_at_kern_plain: rc=1 policy malformedDeclName=1
  why=malformed compiled declaration name `Foo._at_.bar
TB v2_at_kern_plain: audit=malformedDeclName theory=malformedDeclName
  why=malformed declaration name `Foo._at_.bar
OEA v2_at_kernel: rc=1 policy
    environmentLoadFailed=1,forgedExportedAxioms=2,forgedIrDecl=1,malformedDeclName=1,missingDeclaration=1,privateNamespaceSpoofed=1,shadowedConstant=1
  why=Lean.Name.mkNum `useMapped._at_._private.Proof.AtHelper 0
TB v2_at_kernel: audit=malformedDeclName theory=malformedDeclName
  why=malformed declaration name Lean.Name.mkStr (Lean.Name.mkNum
      `useMapped._at_._private.Proof.AtHelper 0)
TBV vf_honest_cert: rc=0 ok items=[('HonestCert', 'VerifiedUnconditional', [])]
TBV vf_dotted_mod_imp: rc=1 policy tag=malformedModuleName
  why=malformed loaded module name
OEA pos_scalars: rc=0 ok replay=True axioms=[] companions=0
TB pos_scalars: audit=OK theory=OK test=OK
OEA v2_scalars_third: rc=1 policy malformedDeclName=1
  why=malformed compiled declaration name
      `Anneal.Scalars._root_.Trusted.Rustc.V2026_06_01.MirAst.ScalarInt.evil
TB v2_scalars_third: audit=malformedDeclName theory=malformedDeclName
  why=malformed declaration name
      `Anneal.Scalars._root_.Trusted.Rustc.V2026_06_01.MirAst.ScalarInt.evil
OEA v2_root_embed: rc=1 policy malformedDeclName=2
  why=malformed compiled declaration name
      `Proof.RootEmbed._root_.Trusted.Rustc.V2026_06_01.MirAst.ScalarInt.toBitVec
TB v2_root_embed: audit=malformedDeclName theory=malformedDeclName
  why=malformed declaration name
      `Proof.RootEmbed._root_.Trusted.Rustc.V2026_06_01.MirAst.ScalarInt.toBitVec
OEA v3_partial: rc=1 policy
    compilerOverrideAttribute=1,partialOrUnsafeRecDependency=2
  why=companion parent spin is not a definition (partial def or forged sibling)
TB v3_partial: audit=- theory=- test=-
  audit: why=unsafe/partial Trusted declaration spin._unsafe_rec
  theory: why=unsafe/partial declaration spin._unsafe_rec in Proof.Part
  test: why=unsafe/partial test declaration spin._unsafe_rec in Proof.Part
OEA v3_mutual_partial: rc=1 policy
    compilerOverrideAttribute=2,partialOrUnsafeRecDependency=4
  why=companion parent ev is not a definition (partial def or forged sibling)
TB v3_mutual_partial: audit=- theory=- test=-
  audit: why=unsafe/partial Trusted declaration ev._unsafe_rec
  theory: why=unsafe/partial declaration ev._unsafe_rec in Proof.MutPart
  test: why=unsafe/partial test declaration ev._unsafe_rec in Proof.MutPart
OEA v3_field_partial: rc=1 policy partialOrUnsafeRecDependency=1
  why=invokes partial def Nat.toSubDigitsAux
TB v3_field_partial: audit=- theory=- test=-
  audit: why=dependency on unsafe/partial declaration Nat.toSubDigitsAux from
      Init.Data.Repr
  theory: why=dependency on unsafe/partial declaration Nat.toSubDigitsAux from
      Init.Data.Repr
  test: why=digits in Proof.FieldPartial depends on unsafe/partial declaration
      Nat.toSubDigitsAux from Init.Data.Repr
TBV vf_partial: rc=1 policy tag=-
  why=unsafe/partial declaration spin._unsafe_rec in Proof.Part
TBV vf_mutual_partial: rc=1 policy tag=-
  why=unsafe/partial declaration ev._unsafe_rec in Proof.MutPart
TBV vf_field_partial: rc=1 policy tag=-
  why=depends on unsafe/partial declaration Nat.toSubDigitsAux from
      Init.Data.Repr
OEA pos_honest_rec: rc=0 ok replay=True axioms=[] companions=2
TB pos_honest_rec: audit=OK theory=OK test=OK
OEA pos_dup_res: rc=0 ok replay=True axioms=[] companions=0
TB pos_dup_res: theory=OK
OEA v3_res_bogus: rc=1 policy inventoryMismatch=1
  why=kernel environment differs from the module inventory
TB v3_res_bogus: theory=-
  why=stored declaration differs from inventory rf.eq_1
OEA v3_res_level: rc=1 policy forgedLevelMData=1,oleanBinaryInvalid=1
  why=unbound Level.param u in declaration rf.eq_1
TB v3_res_level: theory=-
  why=stored declaration differs from inventory rf.eq_1
OEA v3_res_circ: rc=1 policy inventoryMismatch=1
  why=kernel environment differs from the module inventory
TB v3_res_circ: theory=-
  why=stored declaration differs from inventory rf.eq_1
TBD v3_claim_stmt_theory: rc=1 policy tag=-
  why=theorem statement of leak depends on untrusted theory declaration secret
      from Anneal.ClaimDef
TBD pos_claim_proof_only: rc=0 ok
OEA oea_claim_stmt_theory: rc=1 policy statementOriginLeak=1
  why=theorem statement of leak depends on untrusted theory declaration secret
      from Anneal.ClaimDef
OEA oea_pos_claim_proof_only: rc=0 ok replay=True axioms=[] companions=0
OEA oea_constructive_mod_fail: rc=1 policy unapprovedAxiom=1
  why=Classical.choice is forbidden under constructive policy
OEA oea_constructive_mod_ok: rc=0 ok replay=True axioms=['Quot.sound',
    'propext'] companions=0
OEA req_constructive_unlisted: rc=1 policy req:-
  why=invalid constructiveModules entry Proof.Missing
OEA req_constructive_dup: rc=1 policy req:-
  why=duplicate constructiveModules entry Proof.HonestBase
OEA req_localax_unlisted: rc=1 policy req:-
  why=invalid localAxiomModules entry Proof.Missing
OEA req_spec_cert_guillemet: rc=1 policy req:malformedDeclName
  why=[malformedDeclName] invalid specStrengthChecks cert name
OEA req_spec_claim_num: rc=1 policy req:malformedDeclName
  why=[malformedDeclName] invalid specStrengthChecks claim name
TBD v3_test_foreign_axiom: rc=1 policy tag=-
  why=useA in TestMod.AxB depends on foreign axiom tA from Proof.TestAxA
TBD pos_test_local_axiom: rc=0 ok
TBV vf_assume_denied: rc=1 policy tag=-
  why=depends on assumption axiom asm from Assumptions.Ax (conditional
      verification requires allow_assumptions)
TBV vf_assume_allowed: rc=0 ok items=[('Assume', 'VerifiedConditional',
    ['asm'])]
TBV vf_ub_denied: rc=1 policy tag=-
  why=is a scoped UB exception (UbExceptionVerificationResult)
TBV vf_ub_allowed: rc=0 ok items=[('Ub', 'VerifiedUbException', [])]
TBV vf_rollup_ok: rc=0 ok items=[('RollupBase', 'VerifiedUnconditional', [])]
TBV vf_rollup_partial: rc=1 policy tag=-
  why=depends on unsafe/partial declaration Nat.toSubDigitsAux from
      Init.Data.Repr
TBV vf_rollup_assume_denied: rc=1 policy tag=-
  why=depends on assumption axiom asm from Assumptions.Ax
TBV vf_rollup_assume_allowed: rc=0 ok items=[('RollupBase',
    'VerifiedUnconditional', [])]
TBV vf_sources_eval: rc=1 policy tag=-
  why=unsupported command Lean.Parser.Command.eval
TBV vf_sources_dotted: rc=1 policy tag=malformedModuleName
  why=[malformedModuleName] invalid source module
TBV vf_sources_ok: rc=0 ok items=[('HonestCert', 'VerifiedUnconditional', [])]
OEA req_unknown_key: rc=1 policy req:-
  why=unknown olean-audit request field axiomz
OEA req_toolchain_module: rc=1 policy req:moduleProvenanceSpoofed
  why=[moduleProvenanceSpoofed] toolchain-named module Init.Fake listed in
      audited modules
OEA v4_mod_lone_part0: rc=1 policy req:environmentLoadFailed
  why=importModules failed: missing data file for module Proof.ModHonest
OEA v4_mod_missing_parts: rc=1 policy missingPrivateArtifact=1
  why=exists but was omitted from the artifacts
OEA v3_decl_unsafe_rec_substr: rc=1 policy sourceForbiddenIdentifier=1
  why=non-companion declaration name mentions _unsafe_rec
OEA pos_src_honest: rc=0 ok replay=True axioms=[] companions=0
OEA pos_src_comment_only: rc=0 ok replay=True axioms=[] companions=0
OEA v3_src_ident: rc=1 policy sourceForbiddenIdentifier=2
  why=user identifiers must not mention _unsafe_rec
OEA v3_src_string: rc=1 policy sourceForbiddenIdentifier=1
  why=_unsafe_rec appears outside comments
OEA v3_src_unbalanced: rc=1 policy sourceForbiddenIdentifier=1
  why=source scan ended with unclosed string
OEA pos_build_root: rc=0 ok replay=True axioms=[] companions=0
OEA v4_build_root_escape: rc=1 policy moduleProvenanceSpoofed=1
  why=escapes approvedBuildRoots
OEA v4_build_root_missing: rc=1 policy moduleProvenanceSpoofed=1
  why=is not a canonical directory
OEA req_dup_module: rc=1 policy req:-
  why=duplicate audited module Proof.HonestBase
OEA req_zero_heartbeats: rc=1 policy req:-
  why=nativeHeartbeats: must be positive
OEA v4_dup_artifact: rc=1 policy moduleProvenanceSpoofed=1
  why=duplicate artifact entry
TBC vfc_assume_denied: rc=1 policy
  why=depends on assumption axiom asm from Assumptions.Ax
TBC vfc_assume_allowed: rc=0 items=[['Verify.Assume', 'VerifiedConditional',
    'asm']]
TBC vfc_assume_reset: rc=1 policy
  why=depends on assumption axiom asm from Assumptions.Ax
TBD v3_res_sibling_trusted: rc=1 policy tag=-
  why=inventory origin mismatch rf.eq_1
TBD pos_res_sibling_test: rc=0 ok
OEA v3_res_bogus_first: rc=1 policy inventoryMismatch=1
  why=kernel environment differs from the module inventory
TB v3_res_bogus_first: theory=-
  why=stored declaration differs from inventory rf.eq_1
OEA v3_comp_type: rc=1 policy
    compilerOverrideAttribute=1,partialOrUnsafeRecDependency=1
  why=companion type/universe parameters differ from its parent
TB v3_comp_type: audit=- theory=- test=-
  audit: why=unsafe/partial Trusted declaration g4._unsafe_rec
  theory: why=unsafe/partial declaration g4._unsafe_rec in Proof.HonestRec
  test: why=unsafe/partial test declaration g4._unsafe_rec in Proof.HonestRec
OEA v3_comp_levels: rc=1 policy
    compilerOverrideAttribute=1,partialOrUnsafeRecDependency=1
  why=companion type/universe parameters differ from its parent
TB v3_comp_levels: audit=- theory=- test=-
  audit: why=unsafe/partial Trusted declaration g4._unsafe_rec
  theory: why=unsafe/partial declaration g4._unsafe_rec in Proof.HonestRec
  test: why=unsafe/partial test declaration g4._unsafe_rec in Proof.HonestRec
OEA v3_comp_bvar: rc=1 policy
    compilerOverrideAttribute=1,openExpression=1,partialOrUnsafeRecDependency=1
  why=companion is not a closed declaration
TB v3_comp_bvar: audit=- theory=- test=-
  audit: why=unsafe/partial Trusted declaration g4._unsafe_rec
  theory: why=unsafe/partial declaration g4._unsafe_rec in Proof.HonestRec
  test: why=unsafe/partial test declaration g4._unsafe_rec in Proof.HonestRec
OEA v3_comp_foreign: rc=1 policy
    compilerOverrideAttribute=1,partialOrUnsafeRecDependency=2
  why=companion body calls foreign _unsafe_rec companion g5._unsafe_rec
TB v3_comp_foreign: audit=- theory=- test=-
  audit: why=unsafe/partial Trusted declaration g4._unsafe_rec
  theory: why=unsafe/partial declaration g4._unsafe_rec in Proof.HonestRec
  test: why=unsafe/partial test declaration g4._unsafe_rec in Proof.HonestRec
OEA v3_comp_illtyped: rc=1 policy
    compilerOverrideAttribute=1,partialOrUnsafeRecDependency=1
  why=unsafe_rec_sibling: kernel rejected partial companion body
TB v3_comp_illtyped: audit=- theory=- test=-
  audit: why=unsafe/partial Trusted declaration g4._unsafe_rec
  theory: why=unsafe/partial declaration g4._unsafe_rec in Proof.HonestRec
  test: why=unsafe/partial test declaration g4._unsafe_rec in Proof.HonestRec
OEA v3_comp_undeclared_level: rc=1 policy
    forgedLevelMData=1,oleanBinaryInvalid=1
  why=unbound Level.param u in declaration g4._unsafe_rec
TB v3_comp_undeclared_level: audit=- theory=- test=-
  audit: why=unsafe/partial Trusted declaration g4._unsafe_rec
  theory: why=unsafe/partial declaration g4._unsafe_rec in Proof.HonestRec
  test: why=unsafe/partial test declaration g4._unsafe_rec in Proof.HonestRec
OEA v3_comp_broken_all: rc=1 policy
    compilerOverrideAttribute=1,partialOrUnsafeRecDependency=2
  why=companion mutual block is not the parent mutual block suffixed by
      _unsafe_rec
TB v3_comp_broken_all: audit=- theory=- test=-
  audit: why=unsafe/partial Trusted declaration g4._unsafe_rec
  theory: why=unsafe/partial declaration g4._unsafe_rec in Proof.HonestRec
  test: why=unsafe/partial test declaration g4._unsafe_rec in Proof.HonestRec
OEA v3_comp_opaque_parent: rc=1 policy
    compilerOverrideAttribute=1,partialOrUnsafeRecDependency=2
  why=companion parent g4 is not a definition
TB v3_comp_opaque_parent: audit=- theory=- test=-
  audit: why=unsafe/partial Trusted declaration g4._unsafe_rec
  theory: why=unsafe/partial declaration g4._unsafe_rec in Proof.HonestRec
  test: why=unsafe/partial test declaration g4._unsafe_rec in Proof.HonestRec
OEA v3_comp_extra_const: rc=1 policy
    compilerOverrideAttribute=1,partialOrUnsafeRecDependency=1
  why=companion introduces constant Nat.mul absent from parent closure
TB v3_comp_extra_const: audit=- theory=- test=-
  audit: why=unsafe/partial Trusted declaration g4._unsafe_rec
  theory: why=unsafe/partial declaration g4._unsafe_rec in Proof.HonestRec
  test: why=unsafe/partial test declaration g4._unsafe_rec in Proof.HonestRec
OEA v3_comp_extra_lit: rc=1 policy
    compilerOverrideAttribute=1,partialOrUnsafeRecDependency=1
  why=companion introduces literal
TB v3_comp_extra_lit: audit=- theory=- test=-
  audit: why=unsafe/partial Trusted declaration g4._unsafe_rec
  theory: why=unsafe/partial declaration g4._unsafe_rec in Proof.HonestRec
  test: why=unsafe/partial test declaration g4._unsafe_rec in Proof.HonestRec
OEA v3_native_proof: rc=1 policy unapprovedAxiom=1
  why=malformed or spoofed native-evaluation axiom
OEA v3_native_proof_prov: rc=1 policy unapprovedAxiom=1
  why=malformed or spoofed native-evaluation axiom
OEA v3_native_mir: rc=1 policy nativeDecideReached=1
  why=axiom (trust-gating audits reject native evaluation)
OEA v3_native_ok: rc=1 policy nativeDecideReached=1
  why=axiom (trust-gating audits reject native evaluation)
OEA diag_native_ok_prov: rc=0 ok replay=True axioms=[] companions=0
  kernelConfirmedNative=['Proof.NativeOk._native.ax_0'] provisional=[]
TBV vf_native_ok: rc=1 policy tag=-
  why=axiom Proof.NativeOk._native.ax_0 in Proof.NativeOk (provisional native
      evaluation requires --provisional and valid shape)
TBV vf_native_ok_prov: rc=1 policy tag=-
  why=statement must be a Trusted.VerificationResult certificate type
TBV vf_native: rc=1 policy tag=-
  why=axiom Proof.Native._native.ax_0 in Proof.Native (provisional native
      evaluation requires --provisional and valid shape)
TBV vf_native_prov: rc=1 policy tag=-
  why=axiom Proof.Native._native.ax_0 in Proof.Native (provisional native
      evaluation requires --provisional and valid shape)
TBV vf_native_mir_prov: rc=1 policy tag=-
  why=axiom Mir.Native._native.ax_1 in Mir.Native (provisional native evaluation
      requires --provisional and valid shape)
OEA v4_syntax: rc=1 policy
    forbiddenCompiledExtension=4,forbiddenNamespaceRef=2,partialOrUnsafeRecDependency=4
  why=for extension Lean.Parser.parserExtension
TB v4_syntax: audit=forbiddenNamespaceRef theory=forbiddenNamespaceRef
    test=forbiddenNamespaceRef
  why=forbidden namespace constant Lean.ParserDescr
OEA v4_export_unsafe: rc=1 policy forbiddenExport=1
  why=targets unsafe/partial constant Array.mapMUnsafe
TB v4_export_unsafe: audit=forbiddenExport theory=forbiddenExport
    test=forbiddenExport
  why=of forbidden, unsafe, or partial Array.mapMUnsafe
OEA v4_export_head: rc=1 policy forbiddenExport=1
  why=targets forbidden constant List.head!
TB v4_export_head: audit=forbiddenExport theory=forbiddenExport
    test=forbiddenExport
  why=of forbidden, unsafe, or partial List.head!
OEA v4_export_squat_expected: rc=1 policy forbiddenExport=1
  why=export alias Expected.add squats reserved root Expected
TB v4_export_squat_expected: audit=forbiddenExport theory=forbiddenExport
    test=forbiddenExport
  why=exports alias Expected.add into a reserved or malformed name
OEA v4_export_squat_trusted: rc=1 policy forbiddenExport=1
  why=export alias Trusted.add squats reserved root Trusted
TB v4_export_squat_trusted: audit=forbiddenExport theory=forbiddenExport
    test=forbiddenExport
  why=exports alias Trusted.add into a reserved or malformed name
OEA v4_mod_export: rc=1 policy forbiddenExport=1
  why=targets unsafe/partial constant Array.mapMUnsafe
TB v4_mod_export: audit=forbiddenExport theory=forbiddenExport
    test=forbiddenExport
  why=of forbidden, unsafe, or partial Array.mapMUnsafe
OEA v4_simp_spec: rc=1 policy
    forbiddenAttributeTarget=1,forbiddenCompiledExtension=1
  why=simp entry targets forbidden constant Lean.Syntax.atom.sizeOf_spec
TB v4_simp_spec: audit=forbiddenCompiledExtension
    theory=forbiddenCompiledExtension test=forbiddenCompiledExtension
  why=carries entries for extension Lean.indirectModUseExt
OEA v4_mod_simp: rc=1 policy
    forbiddenAttributeTarget=1,forbiddenCompiledExtension=1
  why=simp entry targets forbidden constant Lean.Syntax.atom.sizeOf_spec
TB v4_mod_simp: audit=forbiddenCompiledExtension
    theory=forbiddenCompiledExtension test=forbiddenCompiledExtension
  why=carries entries for extension Lean.indirectModUseExt
OEA v4_ptraddr: rc=1 policy forbiddenPureOrUtilIdent=1
  why=forbidden toolchain helper withPtrAddr
TB v4_ptraddr: audit=forbiddenPanicRef theory=forbiddenPanicRef
    test=forbiddenPanicRef
  why=forbidden toolchain helper withPtrAddr
OEA v4_dbg: rc=1 policy forbiddenPureOrUtilIdent=1
  why=forbidden toolchain helper dbgTrace
TB v4_dbg: audit=forbiddenPanicRef theory=forbiddenPanicRef
    test=forbiddenPanicRef
  why=forbidden toolchain helper dbgTrace
OEA v4_println: rc=1 policy forbiddenNamespaceRef=1
  why=forbidden namespace constant IO
TB v4_println: audit=forbiddenNamespaceRef theory=forbiddenNamespaceRef
    test=forbiddenNamespaceRef
  why=forbidden namespace constant IO
OEA v4_headbang: rc=1 policy forbiddenPanicRef=1
  why=forbidden toolchain helper List.head!
TB v4_headbang: audit=forbiddenPanicRef theory=forbiddenPanicRef
    test=forbiddenPanicRef
  why=forbidden toolchain helper List.head!
OEA v4_prelude_xor: rc=1 policy compilerOverrideAttribute=1
  why=shadows compiler-builtin constant
TB v4_prelude_xor: audit=reservedRootSquat theory=reservedRootSquat
    test=reservedRootSquat
  why=cannot declare Nat.xor
OEA v4_priv_squat: rc=1 policy reservedRootSquat=1
  why=squats reserved target root Expected
TB v4_priv_squat: audit=reservedRootSquat theory=reservedRootSquat
    test=reservedRootSquat
  why=reserved target or kernel root Expected
OEA v4_getbang_thm_type: rc=1 policy forbiddenPanicRef=1
  why=forbidden toolchain helper List.get!Internal
TB v4_getbang_thm_type: audit=forbiddenPanicRef theory=forbiddenPanicRef
    test=forbiddenPanicRef
  why=forbidden toolchain helper List.get!Internal
OEA v4_getbang_def: rc=1 policy forbiddenPanicRef=1
  why=forbidden toolchain helper List.get!Internal
TB v4_getbang_def: audit=forbiddenPanicRef theory=forbiddenPanicRef
    test=forbiddenPanicRef
  why=forbidden toolchain helper List.get!Internal
OEA v4_imp_std: rc=1 policy forbiddenImport=1
  why=direct import of Std is forbidden
TB v4_imp_std: audit=forbiddenImport theory=forbiddenImport test=forbiddenImport
  why=directly imports forbidden module Std
OEA v4_imp_init_meta: rc=1 policy forbiddenImport=1
  why=direct import of Init.Meta is forbidden
TB v4_imp_init_meta: audit=forbiddenImport theory=forbiddenImport
    test=forbiddenImport
  why=directly imports forbidden module Init.Meta
OEA v4_auto_missing: rc=1 policy autoParamInjection=1
  why=disallowed autoParam tactic Lean.Syntax.missing in missAuto
TB v4_auto_missing: audit=autoParamInjection theory=autoParamInjection
    test=autoParamInjection
  why=disallowed autoParam tactic Lean.Syntax.missing in missAuto
OEA v4_dup_alias_honest: rc=1 policy duplicateExtensionEntries=1
  why=duplicate ModuleData.entries extension key Lean.aliasExtension in a single
      artifact part
TB v4_dup_alias_honest: audit=duplicateExtensionEntries
    theory=duplicateExtensionEntries test=duplicateExtensionEntries
  why=duplicate ModuleData.entries extension key Lean.aliasExtension
OEA v4_dup_alias_unsafe: rc=1 policy
    duplicateExtensionEntries=1,forbiddenExport=1
  why=duplicate ModuleData.entries extension key Lean.aliasExtension in a single
      artifact part
TB v4_dup_alias_unsafe: audit=duplicateExtensionEntries
    theory=duplicateExtensionEntries test=duplicateExtensionEntries
  why=duplicate ModuleData.entries extension key Lean.aliasExtension
OEA v4_meta_foreign: rc=1 policy forbiddenCompiledExtension=1
  why=metaExt
TB v4_meta_foreign: audit=forbiddenCompiledExtension
    theory=forbiddenCompiledExtension test=forbiddenCompiledExtension
  why=non-authenticated or foreign metaExt entries
OEA v4_simp_only: rc=1 policy forbiddenAttributeTarget=1
  why=simp entry targets forbidden constant
TB v4_simp_only: audit=forbiddenAttributeTarget theory=forbiddenAttributeTarget
    test=forbiddenAttributeTarget
  why=registers simp entry for forbidden
OEA v4_simp_unsafe_only: rc=1 policy forbiddenAttributeTarget=2
  why=simp entry targets unsafe/partial constant Array.mapMUnsafe
TB v4_simp_unsafe_only: audit=forbiddenAttributeTarget
    theory=forbiddenAttributeTarget test=forbiddenAttributeTarget
  why=registers simp entry for forbidden, unsafe, or partial Array.mapMUnsafe
OEA v4_mod_simp_only: rc=1 policy forbiddenAttributeTarget=1
  why=simp entry targets forbidden constant
TB v4_mod_simp_only: audit=forbiddenAttributeTarget
    theory=forbiddenAttributeTarget test=forbiddenAttributeTarget
  why=registers simp entry for forbidden
OEA v4_inst_val: rc=1 policy forbiddenAttributeTarget=1
  why=instance entry targets unknown constant
TB v4_inst_val: audit=forbiddenAttributeTarget theory=forbiddenAttributeTarget
    test=forbiddenAttributeTarget
  why=registers instance entry for forbidden
OEA v4_definst: rc=1 policy forbiddenAttributeTarget=1
  why=default_instance entry targets unknown constant
TB v4_definst: audit=forbiddenAttributeTarget theory=forbiddenAttributeTarget
    test=forbiddenAttributeTarget
  why=registers default_instance entry for forbidden
OEA v4_mod_part0_alias: rc=1 policy forbiddenExport=1
  why=targets unsafe/partial constant Array.mapMUnsafe
TB v4_mod_part0_alias: audit=forbiddenExport theory=forbiddenExport
    test=forbiddenExport
  why=of forbidden, unsafe, or partial Array.mapMUnsafe
OEA v4_mod_part0_simp: rc=1 policy forbiddenAttributeTarget=1
  why=simp entry targets forbidden constant Lean.Syntax.atom.sizeOf_spec
TB v4_mod_part0_simp: audit=forbiddenAttributeTarget
    theory=forbiddenAttributeTarget test=forbiddenAttributeTarget
  why=registers simp entry for forbidden
OEA v4_mod_part0_inst: rc=1 policy forbiddenAttributeTarget=1
  why=instance entry targets unknown constant
TB v4_mod_part0_inst: audit=forbiddenAttributeTarget
    theory=forbiddenAttributeTarget test=forbiddenAttributeTarget
  why=registers instance entry for forbidden
OEA v4_mod_part0_definst: rc=1 policy forbiddenAttributeTarget=1
  why=default_instance entry targets unknown constant
TB v4_mod_part0_definst: audit=forbiddenAttributeTarget
    theory=forbiddenAttributeTarget test=forbiddenAttributeTarget
  why=registers default_instance entry for forbidden
OEA v4_mod_part0_ext: rc=1 policy forbiddenCompiledExtension=1
  why=in artifact part outside the allowed compiled-extension set
TB v4_mod_part0_ext: audit=forbiddenCompiledExtension
    theory=forbiddenCompiledExtension test=forbiddenCompiledExtension
  why=carries entries for extension Lean.Parser.parserExtension
OEA v4_auto_set_option: rc=1 policy
    autoParamInjection=2,forbiddenCompiledExtension=1,forbiddenNamespaceRef=1
  why=unauthenticated Lean.Syntax constant fa._auto_1
TB v4_auto_set_option: audit=autoParamInjection theory=autoParamInjection
    test=autoParamInjection
  why=unauthenticated Lean.Syntax constant fa._auto_1
OEA v4_auto_prere_field: rc=1 policy
    autoParamInjection=2,forbiddenCompiledExtension=1,forbiddenNamespaceRef=1
  why=unauthenticated Lean.Syntax constant fa._auto_1
TB v4_auto_prere_field: audit=autoParamInjection theory=autoParamInjection
    test=autoParamInjection
  why=unauthenticated Lean.Syntax constant fa._auto_1
OEA v4_auto_prere_ns: rc=1 policy
    autoParamInjection=2,forbiddenCompiledExtension=1,forbiddenNamespaceRef=1
  why=unauthenticated Lean.Syntax constant fa._auto_1
TB v4_auto_prere_ns: audit=autoParamInjection theory=autoParamInjection
    test=autoParamInjection
  why=unauthenticated Lean.Syntax constant fa._auto_1
OEA v4_auto_decide_native: rc=1 policy
    autoParamInjection=2,forbiddenCompiledExtension=1,forbiddenNamespaceRef=1
  why=unauthenticated Lean.Syntax constant fa._auto_1
TB v4_auto_decide_native: audit=autoParamInjection theory=autoParamInjection
    test=autoParamInjection
  why=unauthenticated Lean.Syntax constant fa._auto_1
OEA v4_auto_priv_lean: rc=1 policy
    autoParamInjection=2,forbiddenCompiledExtension=1,forbiddenNamespaceRef=1
  why=unauthenticated Lean.Syntax constant fa._auto_1
TB v4_auto_priv_lean: audit=autoParamInjection theory=autoParamInjection
    test=autoParamInjection
  why=unauthenticated Lean.Syntax constant fa._auto_1
OEA v4_auto_root2_priv: rc=1 policy
    autoParamInjection=2,forbiddenCompiledExtension=1,forbiddenNamespaceRef=1
  why=unauthenticated Lean.Syntax constant fa._auto_1
TB v4_auto_root2_priv: audit=autoParamInjection theory=autoParamInjection
    test=autoParamInjection
  why=unauthenticated Lean.Syntax constant fa._auto_1
OEA v4_auto_dotted_io: rc=1 policy
    autoParamInjection=2,forbiddenCompiledExtension=1,forbiddenNamespaceRef=1
  why=unauthenticated Lean.Syntax constant fa._auto_1
TB v4_auto_dotted_io: audit=autoParamInjection theory=autoParamInjection
    test=autoParamInjection
  why=unauthenticated Lean.Syntax constant fa._auto_1
OEA v4_auto_tactic_open: rc=1 policy
    autoParamInjection=2,forbiddenCompiledExtension=1,forbiddenNamespaceRef=1
  why=unauthenticated Lean.Syntax constant fa._auto_1
TB v4_auto_tactic_open: audit=autoParamInjection theory=autoParamInjection
    test=autoParamInjection
  why=unauthenticated Lean.Syntax constant fa._auto_1
OEA v4_auto_raw_unsafe: rc=1 policy
    autoParamInjection=2,forbiddenCompiledExtension=1,forbiddenNamespaceRef=1
  why=unauthenticated Lean.Syntax constant fa._auto_1
TB v4_auto_raw_unsafe: audit=autoParamInjection theory=autoParamInjection
    test=autoParamInjection
  why=unauthenticated Lean.Syntax constant fa._auto_1
OEA v4_auto_direct_ref: rc=1 policy autoParamInjection=1
  why=direct reference to autoParam helper fa._auto_1
TB v4_auto_direct_ref: audit=autoParamInjection theory=autoParamInjection
    test=autoParamInjection
  why=direct reference to autoParam helper fa._auto_1
OEA v4_auto_bare: rc=1 policy autoParamInjection=1
  why=malformed autoParam application in hb1
TB v4_auto_bare: audit=autoParamInjection theory=autoParamInjection
    test=autoParamInjection
  why=malformed autoParam application in hb1
OEA v4_constnames_mismatch: rc=1 policy
    constNameAliasMismatch=1,inventoryMismatch=1,oleanBinaryInvalid=1
  why=aliases constants[
TB v4_constnames_mismatch: audit=- theory=malformedOleanTable
    test=malformedOleanTable
  audit: why=invalid inventory Proof.HonestBase
  theory: why=constNames mismatch in Proof.HonestBase
  test: why=constNames mismatch in Proof.HonestBase
OEA v4_constnames_dup: rc=1 policy
    constNameAliasMismatch=1,inventoryMismatch=1,oleanBinaryInvalid=1
  why=intra-part duplicate constant
TB v4_constnames_dup: audit=malformedOleanTable theory=malformedOleanTable
    test=malformedOleanTable
  why=intra-module duplicate constant
OEA v4_ir_foreign: rc=1 policy
    compilerOverrideAttribute=1,environmentLoadFailed=1,forgedIrDecl=1,shadowedConstant=1
  why=forgedIrDecl
TB v4_ir_foreign: audit=-
  audit: why=IR helper provenance mismatch Nat.add
OEA pos_v4_getbang_thm: rc=0 ok replay=True axioms=['propext'] companions=0
TB pos_v4_getbang_thm: audit=OK theory=OK test=OK
OEA pos_v4_trusted_export: rc=0 ok replay=True axioms=[] companions=0
TB pos_v4_trusted_export: audit=OK theory=OK test=OK
OEA pos_v4_std_do: rc=0 ok replay=True axioms=[] companions=0
TB pos_v4_std_do: audit=OK theory=OK test=OK
OEA pos_v4_mod_honest: rc=0 ok replay=True axioms=[] companions=0
TB pos_v4_mod_honest: audit=OK theory=OK test=OK
OEA pos_v4_auto: rc=0 ok replay=True axioms=[] companions=0
TB pos_v4_auto: audit=OK theory=OK test=OK
OEA pos_v4_inst_src: rc=0 ok replay=True axioms=[] companions=0
TB pos_v4_inst_src: audit=OK theory=OK test=OK
PF sec_ab_end_ab: tag=malformedScope why=multi-segment section header A.B
PF sec_ab_end_b: tag=malformedScope why=multi-segment section header A.B
PF ns_sec_end_ns: tag=malformedScope why=end A does not match the open scopes
PF ns_io: tag=forbiddenNamespaceRef why=cannot open forbidden namespace IO
PF ns_root: tag=malformedScope why=escapes through _root_
PF ns_in_no_leak: tag=malformedScope why=end Safe
PF open_in_attr: tag=forbiddenAttributeTarget why=resolves to forbidden
    Array.mapMUnsafe
PF open_renaming_attr: tag=forbiddenNamespaceRef why=disallowed open item
    Array.mapMUnsafe
PF open_only: tag=forbiddenNamespaceRef why=disallowed open item
    Array.mapMUnsafe
PF open_renaming_root: tag=malformedScope why=malformed open renaming alias
    _root_.Expected.add
PF term_open_lean: tag=forbiddenNamespaceRef why=cannot open forbidden namespace
    Lean
PF export_effectful: tag=forbiddenExport why=cannot export from forbidden
    namespace IO
PF export_unsafe: tag=forbiddenExport why=disallowed export item
    Array.mapMUnsafe
PF autoparam: tag=forbiddenPureOrUtilIdent why=disallowed reference autoParam
PF optparam: tag=forbiddenPureOrUtilIdent why=disallowed reference optParam
PF default_or_ofnonempty: tag=forbiddenTermKind
    why=Lean.Parser.Term.defaultOrOfNonempty
PF deriving_typename: tag=- why=unsupported deriving class TypeName
PF deriving_instance_expected: tag=reservedRootSquat why=reserved namespace
    Expected
PF anon_instance_expected: tag=reservedRootSquat why=reserved namespace Expected
PF notation_expected: tag=reservedRootSquat why=reserved namespace Expected
PF let_rec_root: tag=reservedRootSquat why=cannot declare Expected.go
PF where_root: tag=reservedRootSquat why=cannot declare Expected.go
PF structctor_root: tag=reservedRootSquat why=cannot declare Expected.mk
PF bv_decide: tag=forbiddenTermKind why=Lean.Parser.Tactic.bvDecide
PF decide_native: tag=- why=native decide configuration is unsupported
PF skip_kernel: tag=- why=unsupported set_option debug.skipKernelTC
PF eval: tag=- why=unsupported command Lean.Parser.Command.eval
PF run_cmd: tag=- why=unsupported command Lean.runCmd
PF elab: tag=- why=unsupported command
PF initialize: tag=- why=unsupported command Lean.Parser.Command.initialize
PF panic_bang: tag=forbiddenTermKind why=Lean.Parser.Term.panic
PF head_bang: tag=forbiddenPanicRef why=disallowed panicking reference xs.head!
PF root_panic: tag=forbiddenPanicRef why=disallowed panicking reference
    _root_.panic
PF decl_quot_sound: tag=malformedRootOrPrivate why=malformed declaration name
    «Quot.sound»
PF decl_dagger: tag=malformedRootOrPrivate why=malformed declaration name
PF decl_zwsp: tag=malformedRootOrPrivate why=malformed declaration name
PF decl_slash: tag=malformedRootOrPrivate why=malformed declaration name «a/b»
PF import_dotted: tag=malformedModuleName why=malformed import «Init.Prelude»
PF import_lean: tag=forbiddenImport why=direct import of Lean is forbidden
PF import_std: tag=forbiddenImport why=direct import of Std is forbidden
PF set_option_pp0: tag=- why=unsupported set_option «pp.0»
PF scalars_other_module: tag=malformedScope why=escapes through _root_
PF scalars_third_decl: tag=malformedRootOrPrivate why=ScalarInt.evil embeds
    forbidden _root_
PF specs_in_proof: tag=reservedRootSquat why=cannot declare Specs.Pf.x
PF proof_in_specs: tag=reservedRootSquat why=cannot declare Proof.Pf.x
PF mutual_open_lean: tag=forbiddenNamespaceRef why=cannot open forbidden
    namespace Lean
PF mutual_ns_no_leak: tag=reservedRootSquat why=cannot declare Expected.pwn
PF tactic_open_lean: tag=forbiddenNamespaceRef why=cannot open forbidden
    namespace Lean
PF open_hiding_unsafe: tag=forbiddenNamespaceRef why=Array.mapMUnsafe
PF open_scoped_io: tag=forbiddenNamespaceRef why=cannot open forbidden namespace
    IO
PF export_root_squat: tag=forbiddenExport why=export alias Expected.add squats
    reserved root Expected
PF mixfix_expected: tag=reservedRootSquat why=reserved namespace Expected
PF attr_simp_panic: tag=forbiddenAttributeTarget why=resolves to forbidden panic
PF priv_expected_pwn: tag=reservedRootSquat why=cannot declare Expected.pwn
PF root_init_pwn: tag=reservedRootSquat why=cannot declare Init.pwn
PF root_nat_xor: tag=reservedRootSquat why=cannot declare Nat.xor
PF decl_at_kern: tag=malformedRootOrPrivate why=malformed declaration name
    Foo._at_.bar
PF util_withPtrAddr: tag=forbiddenPureOrUtilIdent why=disallowed reference
    withPtrAddr
PF util_withPtrEq: tag=forbiddenPureOrUtilIdent why=disallowed reference
    withPtrEq
PF util_withPtrEqDecEq: tag=forbiddenPureOrUtilIdent why=disallowed reference
    withPtrEqDecEq
PF util_ptrAddrUnsafe: tag=forbiddenPureOrUtilIdent why=disallowed reference
    ptrAddrUnsafe
PF util_withPtrAddrUnsafe: tag=forbiddenPureOrUtilIdent why=disallowed reference
    withPtrAddrUnsafe
PF util_withPtrEqUnsafe: tag=forbiddenPureOrUtilIdent why=disallowed reference
    withPtrEqUnsafe
PF util_ptrEq: tag=forbiddenPureOrUtilIdent why=disallowed reference ptrEq
PF util_ptrEqList: tag=forbiddenPureOrUtilIdent why=disallowed reference
    ptrEqList
PF util_isExclusiveUnsafe: tag=forbiddenPureOrUtilIdent why=disallowed reference
    isExclusiveUnsafe
PF util_lean_ptr_addr: tag=forbiddenPureOrUtilIdent why=disallowed reference
    lean_ptr_addr
PF util_lean_is_exclusive: tag=forbiddenPureOrUtilIdent why=disallowed reference
    lean_is_exclusive_obj
PF util_dbgTrace: tag=forbiddenPureOrUtilIdent why=disallowed reference dbgTrace
PF util_dbgTraceIfShared: tag=forbiddenPureOrUtilIdent why=disallowed reference
    dbgTraceIfShared
PF pos_scalars: OK
PF pos_panic_slots: OK
PF pos_dot_ctor: OK
PF pos_std_do: OK
PF pos_trusted_export: OK
PF pos_proof_ns: OK
PF pos_specs_ns: OK
PF pos_deriving: OK
PY_cases: n=392 unexpected=0
PY_parse_parity: n=52 oea=True tb=True
PY_strict_json: ['OK', 'ValueError', 'ValueError', 'ValueError', 'ValueError',
    'ValueError', 'OK']
PY_axiom_components_1: honest=OK honestFlatOrder=OK empty=OK
    singleQuot=F2:malformedDeclName singleChoice=F2:malformedDeclName
    slash=F2:malformedDeclName nameNumModule=F2:malformedDeclName
    guillemet=F2:malformedDeclName
PY_axiom_components_2: wrongModule=F2:unapprovedAxiom
    flatMismatch=F2:malformedDeclName unsorted=F2:malformedDeclName
    duplicate=F2:malformedDeclName extraKey=F2:malformedDeclName
    missingKey=F2:malformedDeclName notList=F2:malformedDeclName
    missing=F2:malformedDeclName
PY_lock_policy: honest=OK dotted=F2:malformedDeclName
    numMod=F2:malformedDeclName guillemet=F2:malformedDeclName
    emptySeg=F2:malformedDeclName bangModule=F2:malformedDeclName
PY_tags: structured=21 legacy=16 disjoint=True recognized=37/37
PY_tags_emitted: 21/21 missing=[]
PY_tags_negative: unknown=False bare=False
PY_tb_audit_components: validate=OK axioms=['Classical.choice', 'Quot.sound',
    'propext']
  comps=[('Classical.choice', 'Init.Prelude'), ('Quot.sound', 'Init.Prelude'),
      ('propext', 'Init.Core')]
PY_tb_audit_forged_component: F2:malformedDeclName
PY_schema_gate: honest=OK singleQuot=F2:malformedDeclName
  wrongModule=F2:unapprovedAxiom constructive=F2:-
PY_checker_lock: axioms=['Classical.choice', 'Quot.sound', 'propext']
PY_e2e_ax_all_classical: ok axioms=['Classical.choice', 'Quot.sound', 'propext']
  comps=['Classical.choice@Init.Prelude', 'Quot.sound@Init.Prelude',
      'propext@Init.Core']
PY_e2e_ax_pq_constructive: ok axioms=['Quot.sound', 'propext']
  comps=['Quot.sound@Init.Prelude', 'propext@Init.Core']
PY_e2e_ax_all_constructive: rc=1 phase=olean-audit summary=unapprovedAxiom=1
  why=Classical.choice is forbidden under constructive policy
PY_e2e_spoof_quot: rc=1 phase=olean-audit
    summary=malformedDeclName=1,unapprovedAxiom=1
  why=malformed compiled declaration name `«Quot.sound»
PY_validate_result: honest=OK constructive=F2:-
  singleQuot=F2:malformedDeclName dropped=F2:malformedDeclName noKey=F2:-
PY_validate_native_diag: kernelConfirmed=['Proof.NativeOk._native.ax_0']
    gate=F2:-
PY_validate_tb_audit: honest=OK singleQuot=F2:malformedDeclName
PY_checker_strict_lock: F2 why=duplicate JSON object key
PY_cli_audit_olean_dup: rc=2 why=duplicate JSON object key
PY_checker_strict_cache: files=2 cleanHitDelta=0 dupKeyReexecDelta=1
tmp_clean=true
-/
#guard_msgs in
#eval runLiveSuite

end Anneal.DottedNameAxiomAndReplayAuditTests
