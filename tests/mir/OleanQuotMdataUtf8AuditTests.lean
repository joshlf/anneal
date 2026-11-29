-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Lean.Data.Json

namespace Anneal.OleanQuotMdataUtf8AuditTests

/-!
# Episode 2 Negative Tamper & Parity Regression Suite (`V-Q1`..`V-N6`)

Self-contained, `#guard_msgs`-pinned regression suite exercising live
production `trusted/audit/OleanEnvAuditor.lean` and live production
`trusted/audit/check_trusted.py` across all six hardened security vectors:

- `V-Q1`: `.quotInfo` payload tamper, `QuotKind` bounds, `constNames` aliasing,
  and canonical `Init.Prelude` 4-primitive positive controls.
- `V-M2`: `Expr.Data`, `Level.Data`, and `Name.hash` binary bit-flips,
  `DefinitionVal.safety` bounds, non-canonical and self-overlapping `LeanMPZ`,
  forward layer pointers, twin forged child `Expr.Data` loaded from a real
  patched `.olean` (zero unsafe casts), duplicate/unbound `levelParams`, and
  DoS/cap/fuel-0 fail-closed guards.
- `V-U3`: strict RFC 3629 UTF-8 (`Literal.strVal`, `Name.str`,
  `MData.ofSyntax`), `m_length` integrity, and runtime-only tag `245`
  (`LeanClosure`) in `ModuleData.entries` verified pre-import in both Lean and
  Python with crash isolation.
- `V-F4`: `_kernel_fresh` prefix guard (`lean4#16767`) across live `.olean`
  declarations, binders, and `levelParams`, plus empty-`LocalContext` and
  malformed/aliased/non-telescopic `LocalContext` kernel query checks.
- `V-S5`: `@[export]`, forged `.ir` `Lean.exportAttr`, unannotated `main`,
  forged `.ir` `extraConstNames` foreign-ownership hijacking, duplicate/foreign
  `IR.Decl`, non-empty `.ir` `constNames`, and an honest 5-part `module`
  positive control.
- `V-N6`: `exportedAxiomsExt` zeroing, part-0 deletion on a `module` file,
  `binSearch`-poisoning order swap, live honest audit of `Anneal.NatBitwise`
  and its axiom regimes, and `lean4#16831` `Nat.xor` `[propext]` demand-driven
  second-kernel parity in both Lean and Python.
-/

private def pythonAuditScript : String :=
r##"import importlib.util
import json
import sys
from pathlib import Path

repo_root = Path(sys.argv[1]).resolve()
manifest_path = Path(sys.argv[2]).resolve()
spec = importlib.util.spec_from_file_location(
    "check_trusted", repo_root / "trusted/audit/check_trusted.py"
)
ct = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ct)

manifest = json.loads(manifest_path.read_text())

expected_tags = {
    "forgedQuotInfo",
    "constNameAliasMismatch",
    "forgedExprMData",
    "forgedLevelMData",
    "forgedNameHash",
    "malformedOleanRegion",
    "invalidUtf8Literal",
    "kernelFreshCollision",
    "undeclaredFVar",
    "malformedLocalContext",
    "malformedKernelQuery",
    "forbiddenExportAttr",
    "forgedIrDecl",
    "shadowedConstant",
    "forgedExportedAxioms",
    "nanodaNatXorPropextMismatch",
}
tags_ok = expected_tags.issubset(ct.OLEAN_HARDENING_TAGS) and len(ct.OLEAN_HARDENING_TAGS) == len(expected_tags)
extracted = ct.extract_diagnostic_tags("policy: [forgedQuotInfo] bad [invalidUtf8Literal] [forgedQuotInfo]")
has_pos = ct.has_hardening_policy_tag("fail [nanodaNatXorPropextMismatch] details")
has_neg = ct.has_hardening_policy_tag("fail [unrelatedTag] details")
print(f"PY_tags: exact={tags_ok} pos={has_pos} neg={has_neg}")
print(f"PY_tags_extracted: {list(extracted)}")

# Demand-driven Nat.xor primitiveTargets filtering (lean4#16831).
f_drop = ct.filter_primitive_targets(["Nat.xor", "Nat.add", "Nat.xor"], {"Nat.add"})
f_keep = ct.filter_primitive_targets(["Nat.xor", "Nat.add", "Nat.xor"], {"Nat.add", "Nat.xor"})
print(f"PY_filter_targets: drop={f_drop} keep={f_keep}")

# Axiom regime classification.
r0 = ct.classify_nat_bitwise_axioms([])
r1 = ct.classify_nat_bitwise_axioms(["propext"])
r2 = ct.classify_nat_bitwise_axioms(["propext", "Quot.sound"])
r3 = ct.classify_nat_bitwise_axioms(["Classical.choice"])
print(f"PY_classify_1: free={r0} prop={r1}")
print(f"PY_classify_2: both={r2} unexp={r3}")

# Second-kernel Nat.xor [propext] parity (3 honest regimes + 2 negative mismatches).
p_free = ct.check_nat_xor_propext_parity("t_free", [], [], {"Nat.add"}, primitive_targets=["Nat.xor"])
p_prop = ct.check_nat_xor_propext_parity("t_prop", ["propext"], ["propext"], {"Nat.xor"}, primitive_targets=["Nat.xor"])
p_both = ct.check_nat_xor_propext_parity("t_both", ["propext", "Quot.sound"], ["Quot.sound", "propext"], {"Nat.xor"})
print(f"PY_parity_honest_1: free={p_free['regime']}/{p_free['filteredPrimitiveTargets']}")
print(f"PY_parity_honest_2: prop={p_prop['regime']}/{p_prop['filteredPrimitiveTargets']}")
print(f"PY_parity_honest_3: both={p_both['regime']}/{p_both['parityOk']}")

try:
    ct.check_nat_xor_propext_parity(
        "t_spurious", [], ["propext"], {"Nat.add"}, primitive_targets=["Nat.xor"]
    )
    print("PY_parity_spurious_propext: UNEXPECTED_PASS")
except ct.Failure as err:
    print(f"PY_parity_spurious: rc={err.code} {list(ct.extract_diagnostic_tags(str(err)))}")

try:
    ct.check_nat_xor_propext_parity("t_other", [], ["Quot.sound"], {"Nat.add"})
    print("PY_parity_non_propext_diff: UNEXPECTED_PASS")
except ct.Failure as err:
    print(f"PY_parity_other: rc={err.code} {list(ct.extract_diagnostic_tags(str(err)))}")

# Live production _validate_olean_parts / _walk_region checks on real disk fixtures.
for case in manifest["olean_cases"]:
    label = case["label"]
    mod = case["module"]
    oleans = case["oleans"]
    irs = case["irs"]
    expect_ok = case["expect_ok"]
    try:
        ct._validate_olean_parts(mod, oleans, "ep2-test", ir_parts=irs)
        if expect_ok:
            print(f"PY_bin_{label}: ok=true")
        else:
            print(f"PY_bin_{label}: UNEXPECTED_PASS")
    except ct.Failure as err:
        tags = sorted(set(ct.extract_diagnostic_tags(str(err))))
        print(f"PY_bin_{label}: ok=false rc={err.code}")
        print(f"  tags={tags}")
"##

private def harnessSource : String :=
r##"import OleanEnvAuditor
import Anneal.NatBitwise
import Lean.Util.Path
import Lean.Util.CollectAxioms
import Lean.CoreM

open Lean
open OleanEnvAuditor

set_option linter.unusedVariables false

/-! ### ByteArray & Compacted-Region Patch Helpers (Zero Unsafe Casts) -/

def rU16 (b : ByteArray) (o : Nat) : Nat :=
  (b.get! o).toNat ||| ((b.get! (o + 1)).toNat <<< 8)

def rU32 (b : ByteArray) (o : Nat) : Nat :=
  rU16 b o ||| (rU16 b (o + 2) <<< 16)

def rU64 (b : ByteArray) (o : Nat) : Nat :=
  rU32 b o ||| (rU32 b (o + 4) <<< 32)

def wU16 (b : ByteArray) (o v : Nat) : ByteArray :=
  (b.set! o (v &&& 0xFF).toUInt8).set! (o + 1) ((v >>> 8) &&& 0xFF).toUInt8

def wU32 (b : ByteArray) (o v : Nat) : ByteArray :=
  wU16 (wU16 b o (v &&& 0xFFFF)) (o + 2) ((v >>> 16) &&& 0xFFFF)

def wU64 (b : ByteArray) (o v : Nat) : ByteArray :=
  wU32 (wU32 b o (v &&& 0xFFFFFFFF)) (o + 4) ((v >>> 32) &&& 0xFFFFFFFF)

def pushU16 (b : ByteArray) (v : Nat) : ByteArray :=
  (b.push (v &&& 0xFF).toUInt8).push ((v >>> 8) &&& 0xFF).toUInt8

def pushU32 (b : ByteArray) (v : Nat) : ByteArray :=
  pushU16 (pushU16 b (v &&& 0xFFFF)) ((v >>> 16) &&& 0xFFFF)

def pushU64 (b : ByteArray) (v : Nat) : ByteArray :=
  pushU32 (pushU32 b (v &&& 0xFFFFFFFF)) ((v >>> 32) &&& 0xFFFFFFFF)

def align8 (b : ByteArray) : ByteArray := Id.run do
  let rem := b.size % 8
  if rem == 0 then return b
  let mut out := b
  for _ in [0 : 8 - rem] do
    out := out.push 0
  return out

def baseAddrOf (b : ByteArray) : Nat := rU64 b 80
def rootPtrOf (b : ByteArray) : Nat := rU64 b 88
def rootOffOf (b : ByteArray) : Nat := rootPtrOf b - baseAddrOf b

def isOwnPtr (b : ByteArray) (p : Nat) : Bool :=
  let base := baseAddrOf b
  p % 2 == 0 && p % 8 == 0 && base + 96 <= p && p <= base + b.size - 8

def arrElemsOf (b : ByteArray) (arrPtr : Nat) : Array Nat := Id.run do
  if !isOwnPtr b arrPtr then return #[]
  let o := arrPtr - baseAddrOf b
  let sz := rU64 b (o + 8)
  let mut out : Array Nat := #[]
  for j in [0 : sz] do
    out := out.push (rU64 b (o + 24 + 8 * j))
  return out

def decodeStrAt? (b : ByteArray) (ptr : Nat) : Option String := do
  if !isOwnPtr b ptr then none
  let o := ptr - baseAddrOf b
  if (b.get! (o + 7)).toNat != 249 then none
  let msz := rU64 b (o + 8)
  if msz == 0 || o + 32 + msz > b.size then none
  String.fromUTF8? (b.extract (o + 32) (o + 32 + msz - 1))

def decodeNameAt (b : ByteArray) (ptr : Nat) (fuel : Nat := 128) : Option Name :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if ptr % 2 == 1 then
      if (ptr >>> 1) == 0 then some .anonymous else none
    else if !isOwnPtr b ptr then none
    else
      let o := ptr - baseAddrOf b
      let tag := (b.get! (o + 7)).toNat
      if tag == 1 then do
        let pre ← decodeNameAt b (rU64 b (o + 8)) fuel'
        let s ← decodeStrAt? b (rU64 b (o + 16))
        pure (pre.str s)
      else if tag == 2 then do
        let pre ← decodeNameAt b (rU64 b (o + 8)) fuel'
        let np := rU64 b (o + 16)
        if np % 2 == 1 then pure (pre.num (np >>> 1)) else none
      else none

/-- Walk all reachable own-region object offsets starting from `rootPtr`. -/
def reachableOwnOffsets (b : ByteArray) : Array Nat := Id.run do
  let base := baseAddrOf b
  let sz := b.size
  let root := rootPtrOf b
  if !isOwnPtr b root then return #[]
  let mut seen : Std.HashSet Nat := ({} : Std.HashSet Nat).insert root
  let mut stack : Array Nat := #[root]
  let mut out : Array Nat := #[]
  for _ in [0 : (sz >>> 3) + 1] do
    if stack.isEmpty then return out
    let p := stack.back!
    stack := stack.pop
    let o := p - base
    out := out.push o
    let oth := (b.get! (o + 6)).toNat
    let tag := (b.get! (o + 7)).toNat
    let (n, atO) :=
      if tag <= 243 then (oth, o + 8)
      else if tag == 246 then (rU64 b (o + 8), o + 24)
      else (0, o)
    for j in [0 : n] do
      let c := rU64 b (atO + 8 * j)
      if isOwnPtr b c && c < p && !seen.contains c then
        seen := seen.insert c
        stack := stack.push c
  return out

def findStringOff? (b : ByteArray) (target : String) : Option Nat := Id.run do
  let want := target.toUTF8
  for o in reachableOwnOffsets b do
    if (b.get! (o + 7)).toNat == 249 then
      let msz := rU64 b (o + 8)
      if msz == want.size + 1 && o + 32 + msz <= b.size then
        if b.extract (o + 32) (o + 32 + want.size) == want then
          return some o
  return none

def findNamePtr? (b : ByteArray) (target : Name) : Option Nat := Id.run do
  let base := baseAddrOf b
  for o in reachableOwnOffsets b do
    let tag := (b.get! (o + 7)).toNat
    if tag == 1 || tag == 2 then
      if decodeNameAt b (base + o) == some target then
        return some (base + o)
  return none

def findMpzOff? (b : ByteArray) : Option Nat := Id.run do
  for o in reachableOwnOffsets b do
    if (b.get! (o + 7)).toNat == 250 then
      return some o
  return none

def patchStringBytes (b : ByteArray) (strOff : Nat) (payload : Array UInt8)
    (mLength : Nat) : ByteArray := Id.run do
  let mut out := wU64 (wU64 b (strOff + 8) (payload.size + 1)) (strOff + 24) mLength
  for h : i in [0 : payload.size] do
    out := out.set! (strOff + 32 + i) payload[i]
  out := out.set! (strOff + 32 + payload.size) 0
  return out

/-- Relocate a single-layer compacted region by adding `delta` to `baseAddr`,
`rootPtr`, and every own-region pointer (including `LeanMPZ.dp`). -/
def relocateSingleLayer (b : ByteArray) (delta : Nat) : ByteArray := Id.run do
  let oldBase := baseAddrOf b
  let sz := b.size
  let offs := reachableOwnOffsets b
  let mut out := wU64 (wU64 b 80 (oldBase + delta)) 88 (rootPtrOf b + delta)
  for o in offs do
    let oth := (b.get! (o + 6)).toNat
    let tag := (b.get! (o + 7)).toNat
    if tag <= 243 then
      for j in [0 : oth] do
        let c := rU64 b (o + 8 + 8 * j)
        if isOwnPtr b c then
          out := wU64 out (o + 8 + 8 * j) (c + delta)
    else if tag == 246 then
      let msz := rU64 b (o + 8)
      for j in [0 : msz] do
        let c := rU64 b (o + 24 + 8 * j)
        if isOwnPtr b c then
          out := wU64 out (o + 24 + 8 * j) (c + delta)
    else if tag == 250 then
      let dp := rU64 b (o + 16)
      if isOwnPtr b dp then
        out := wU64 out (o + 16) (dp + delta)
  return out

/-- Append a tag-249 `LeanString` to `b`, returning `(b', ptr)`. -/
def appendString (b : ByteArray) (s : String) : ByteArray × Nat := Id.run do
  let base := baseAddrOf b
  let utf8 := s.toUTF8
  let msz := utf8.size + 1
  let cap := ((msz + 7) / 8) * 8
  let mut out := align8 b
  let ptr := base + out.size
  -- Header: m_rc=0, m_cs_sz=0, m_other=0, m_tag=249
  out := pushU32 out 0
  out := pushU16 out 0
  out := out.push 0
  out := out.push 249
  out := pushU64 out msz
  out := pushU64 out cap
  out := pushU64 out s.length
  out := out ++ utf8
  for _ in [0 : cap - utf8.size] do
    out := out.push 0
  return (out, ptr)

/-- Append a `Name.str` (tag 1) with exact hash, returning `(b', ptr, hash)`. -/
def appendNameStr (b : ByteArray) (prePtr : Nat) (preHash : UInt64) (s : String) :
    ByteArray × Nat × UInt64 := Id.run do
  let (b1, sPtr) := appendString b s
  let base := baseAddrOf b1
  let mut out := align8 b1
  let ptr := base + out.size
  let h := mixHash preHash s.hash
  -- Header: m_rc=0, m_cs_sz=32, m_other=2, m_tag=1
  out := pushU32 out 0
  out := pushU16 out 32
  out := out.push 2
  out := out.push 1
  out := pushU64 out prePtr
  out := pushU64 out sPtr
  out := pushU64 out h.toNat
  return (out, ptr, h)

/-- Append a 2-field ctor (`Prod`, tag 0, oth 2, cs 24). -/
def appendProd (b : ByteArray) (fstPtr sndPtr : Nat) : ByteArray × Nat := Id.run do
  let base := baseAddrOf b
  let mut out := align8 b
  let ptr := base + out.size
  out := pushU32 out 0
  out := pushU16 out 24
  out := out.push 2
  out := out.push 0
  out := pushU64 out fstPtr
  out := pushU64 out sndPtr
  return (out, ptr)

/-- Append a `LeanArray` (tag 246) holding `elems`. -/
def appendArray (b : ByteArray) (elems : Array Nat) : ByteArray × Nat := Id.run do
  let base := baseAddrOf b
  let mut out := align8 b
  let ptr := base + out.size
  out := pushU32 out 0
  out := pushU16 out 0
  out := out.push 0
  out := out.push 246
  out := pushU64 out elems.size
  out := pushU64 out elems.size
  for e in elems do
    out := pushU64 out e
  return (out, ptr)

/-- Append a new `ModuleData` root cloning slots 0..4 and `isModule` from the
old root, overriding any `some` slot, and update `rootPtr` at offset 88. -/
def appendModuleDataRoot (b : ByteArray)
    (slot1? slot2? slot3? slot4? : Option Nat := none) : ByteArray := Id.run do
  let base := baseAddrOf b
  let ro := rootOffOf b
  let s0 := rU64 b (ro + 8)
  let s1 := slot1?.getD (rU64 b (ro + 16))
  let s2 := slot2?.getD (rU64 b (ro + 24))
  let s3 := slot3?.getD (rU64 b (ro + 32))
  let s4 := slot4?.getD (rU64 b (ro + 40))
  let isMod := b.get! (ro + 48)
  let mut out := align8 b
  let newRoot := base + out.size
  out := pushU32 out 0
  out := pushU16 out 56
  out := out.push 5
  out := out.push 0
  out := pushU64 out s0
  out := pushU64 out s1
  out := pushU64 out s2
  out := pushU64 out s3
  out := pushU64 out s4
  out := out.push isMod
  for _ in [0 : 7] do out := out.push 0
  return wU64 out 88 newRoot

/-! ### Subprocess & Auditor Runners -/

def extractTags (msg : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let parts := msg.splitOn "["
  for h : idx in [1 : parts.length] do
    let prev := parts[idx - 1]!
    if prev.endsWith "#" then continue
    let p := parts[idx]
    match p.splitOn "]" with
    | t :: _ =>
      if !t.isEmpty && t.front.isAlpha && t.all (fun c => c.isAlphanum || c == '_') && !out.contains t then
        out := out.push t
    | [] => pure ()
  return out.qsort (· < ·)

def compileFixture (leanBin : String) (dir : System.FilePath) (modName : String)
    (src : String) (extraPath : String) : IO Unit := do
  IO.FS.createDirAll dir
  let leanFile := dir / s!"{modName}.lean"
  let oleanFile := dir / s!"{modName}.olean"
  IO.FS.writeFile leanFile src
  let out ← IO.Process.output {
    cmd := leanBin
    args := #["-R", dir.toString, "-o", oleanFile.toString, leanFile.toString]
    env := #[("LEAN_PATH", some extraPath)]
  }
  if out.exitCode != 0 then
    throw <| IO.userError s!"compile {modName} failed ({out.exitCode}): {out.stdout}\n{out.stderr}"

def copyModParts (srcDir dstDir : System.FilePath) (modName : String)
    (isModule : Bool) : IO (Array System.FilePath × Array System.FilePath) := do
  IO.FS.createDirAll dstDir
  let olExts := if isModule then #["olean", "olean.server", "olean.private"] else #["olean"]
  let irExts := if isModule then #["ir.sig", "ir"] else #[]
  let mut olPaths : Array System.FilePath := #[]
  for ext in olExts do
    let sp := srcDir / s!"{modName}.{ext}"
    let dp := dstDir / s!"{modName}.{ext}"
    IO.FS.writeBinFile dp (← IO.FS.readBinFile sp)
    olPaths := olPaths.push dp
  let mut irPaths : Array System.FilePath := #[]
  for ext in irExts do
    let sp := srcDir / s!"{modName}.{ext}"
    let dp := dstDir / s!"{modName}.{ext}"
    IO.FS.writeBinFile dp (← IO.FS.readBinFile sp)
    irPaths := irPaths.push dp
  return (olPaths, irPaths)

def runAuditorCLI (leanBin : String) (runnerPath : System.FilePath) (childPath : String)
    (sysroot : String) (workDir : System.FilePath) (label : String)
    (artifacts : Array (String × Array System.FilePath × Array System.FilePath))
    (roots modules : Array String)
    (axioms : Array (String × String) := #[("propext", "Init.Core"), ("Quot.sound", "Init.Prelude")])
    (allowClassicalChoice : Bool := false)
    (constructiveModules : Array String := #[]) :
    IO (UInt32 × Bool × String × Array String × Bool) := do
  let reqPath := workDir / s!"{label}.req.json"
  let resPath := workDir / s!"{label}.res.json"
  let artsJson := Json.arr <| artifacts.map fun (m, ols, irs) =>
    Json.arr #[toJson m, Json.arr #[Json.arr (ols.map (toJson ·.toString)),
                                    Json.arr (irs.map (toJson ·.toString))]]
  let axsJson := Json.arr <| axioms.map fun (a, om) => Json.arr #[toJson a, toJson om]
  let req := Json.mkObj [
    ("mode", toJson "olean-audit"),
    ("sysroot", toJson sysroot),
    ("foundation", toJson (#[] : Array String)),
    ("artifacts", artsJson),
    ("roots", toJson roots),
    ("modules", toJson modules),
    ("axioms", axsJson),
    ("allowClassicalChoice", toJson allowClassicalChoice),
    ("constructiveModules", toJson constructiveModules),
    ("scope", toJson label)
  ]
  IO.FS.writeFile reqPath req.compress
  let out ← IO.Process.output {
    cmd := leanBin
    args := #["--run", runnerPath.toString, reqPath.toString, resPath.toString]
    env := #[("LEAN_PATH", some childPath)]
  }
  let resText ← IO.FS.readFile resPath
  let resJson ← IO.ofExcept (Json.parse resText)
  let ok := (resJson.getObjValAs? Bool "ok").toOption.getD false
  if ok then
    let replay := match resJson.getObjVal? "result" with
      | .ok r => (r.getObjValAs? Bool "replay").toOption.getD false
      | .error _ => false
    return (out.exitCode, true, "ok", #[], replay)
  else
    let cat := (resJson.getObjValAs? String "category").toOption.getD ""
    let msg := (resJson.getObjValAs? String "message").toOption.getD ""
    return (out.exitCode, false, cat, extractTags msg, false)

def binErrTag : Except Violation α → String
  | .ok _ => "OK"
  | .error v => v.tag

def exceptOkEq [BEq α] (r : Except ε α) (want : α) : Bool :=
  match r with
  | .ok v => v == want
  | .error _ => false

def mkPyCase (label modName : String) (ols irs : Array System.FilePath) (expectOk : Bool) : Json :=
  Json.mkObj [
    ("label", toJson label),
    ("module", toJson modName),
    ("oleans", toJson (ols.map (·.toString))),
    ("irs", toJson (irs.map (·.toString))),
    ("expect_ok", toJson expectOk)
  ]

structure HarnessCtx where
  tmpDir : System.FilePath
  repoDir : System.FilePath
  sysroot : String
  childPath : String
  leanBin : String
  runnerPath : System.FilePath
  reqDir : System.FilePath
  env : Environment

/-! ### Full Live 6-Vector Test Execution -/

def runVQ1 (ctx : HarnessCtx) : CoreM (Array Json) := do
  let { tmpDir, sysroot, childPath, leanBin, runnerPath, reqDir, env, .. } := ctx
  let savedSP ← searchPathRef.get
  let pyCases : Array Json := #[]

  -- V-Q1: .quotInfo Payload Tamper, Aliasing, & Canonical 4-Primitive Control
  let vq1Src := tmpDir / "vq1_src"
  compileFixture leanBin vq1Src "VQ1Fake"
    "prelude\nimport Init.Prelude\naxiom fakeQuot : False\n" childPath
  compileFixture leanBin vq1Src "VQ1Alias"
    "prelude\nimport Init.Prelude\ndef alpha : Nat := 1\ndef beta : Nat := 2\n" childPath

  -- V-Q1a: Flip ConstantInfo tag 0 -> 4 (QuotVal) on `fakeQuot : False`.
  let fakeOrig ← IO.FS.readBinFile (vq1Src / "VQ1Fake.olean")
  let fakeCiPtrs := arrElemsOf fakeOrig (rU64 fakeOrig (rootOffOf fakeOrig + 24))
  let fakeCiOff := fakeCiPtrs[0]! - baseAddrOf fakeOrig
  let fakeValOff := rU64 fakeOrig (fakeCiOff + 8) - baseAddrOf fakeOrig
  let fakeQuotBytes := fakeOrig.set! (fakeCiOff + 7) 4
  let fakeQuotBadKind := fakeQuotBytes.set! (fakeValOff + 16) 9

  let vq1QuotDir := tmpDir / "vq1_forged_quot"
  IO.FS.createDirAll vq1QuotDir
  let vq1QuotPath := vq1QuotDir / "VQ1Fake.olean"
  IO.FS.writeBinFile vq1QuotPath fakeQuotBytes
  let binQ1 := binErrTag (validateOleanBinaryChain `VQ1Fake #[fakeQuotBytes] #[] false)
  let (rcQ1, okQ1, catQ1, tagsQ1, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vq1_forged_quot" #[("VQ1Fake", #[vq1QuotPath], #[])] #["VQ1Fake"] #["VQ1Fake"]
  IO.println s!"VQ1_forged_quot: bin={binQ1} rc={rcQ1} ok={okQ1} cat={catQ1}"
  IO.println s!"  tags={tagsQ1}"

  -- V-Q1a2: Out-of-range QuotKind = 9.
  let binQ1Kind := binErrTag (validateOleanBinaryChain `VQ1Fake #[fakeQuotBadKind] #[] true)
  IO.println s!"VQ1_forged_quot_bad_kind: bin={binQ1Kind}"

  -- V-Q1a3: Load real mutated VQ1Fake.olean via importModules and check
  -- live loaded QuotVal with OleanEnvAuditor.validateQuotInfo.
  let loadedQuotVal : QuotVal ← try
      searchPathRef.set [System.FilePath.mk sysroot / "lib" / "lean"]
      let arts : NameMap ImportArtifacts :=
        ({} : NameMap ImportArtifacts).insert `VQ1Fake (.ofArrays #[#[vq1QuotPath], #[]])
      let qEnv ← importModules #[{ module := `VQ1Fake }] {} (trustLevel := 0)
        (plugins := #[]) (loadExts := false) (level := .private) (arts := arts)
      match qEnv.find? `fakeQuot with
      | some (.quotInfo qv) => pure qv
      | _ => throwError "expected loaded .quotInfo for fakeQuot"
    finally
      searchPathRef.set savedSP
  let vq1InMemNonTool := binErrTag (validateQuotInfo `VQ1Fake false loadedQuotVal)
  let vq1InMemFakePrelude := binErrTag (validateQuotInfo `Init.Prelude true loadedQuotVal)
  let badCanonQuot : QuotVal :=
    { name := ``Quot, levelParams := [`u], type := .sort .zero, kind := .type }
  let vq1BadCanon := binErrTag (validateQuotInfo `Init.Prelude true badCanonQuot)
  IO.println s!"VQ1_inmem_quot: nonTool={vq1InMemNonTool} fakePre={vq1InMemFakePrelude}"
  IO.println s!"  badCanon={vq1BadCanon} isCanonLoaded={isCanonicalQuotVal loadedQuotVal}"

  -- V-Q1b: constNames/constants alias mismatch, duplicate, length mismatch.
  let aliasOrig ← IO.FS.readBinFile (vq1Src / "VQ1Alias.olean")
  let aliasCnArrOff := rU64 aliasOrig (rootOffOf aliasOrig + 16) - baseAddrOf aliasOrig
  let aliasCiArrOff := rU64 aliasOrig (rootOffOf aliasOrig + 24) - baseAddrOf aliasOrig
  let cn0 := rU64 aliasOrig (aliasCnArrOff + 24)
  let cn1 := rU64 aliasOrig (aliasCnArrOff + 32)
  let ci0 := rU64 aliasOrig (aliasCiArrOff + 24)
  let aliasSwapped := wU64 (wU64 aliasOrig (aliasCnArrOff + 24) cn1) (aliasCnArrOff + 32) cn0
  let aliasDup := wU64 (wU64 aliasOrig (aliasCnArrOff + 32) cn0) (aliasCiArrOff + 32) ci0
  let aliasShort := wU64 aliasOrig (aliasCnArrOff + 8) 1

  let vq1SwapDir := tmpDir / "vq1_alias_swap"
  IO.FS.createDirAll vq1SwapDir
  let vq1SwapPath := vq1SwapDir / "VQ1Alias.olean"
  IO.FS.writeBinFile vq1SwapPath aliasSwapped
  let (_, okSwap, _, tagsSwap, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vq1_alias_swap" #[("VQ1Alias", #[vq1SwapPath], #[])] #["VQ1Alias"] #["VQ1Alias"]

  let vq1DupDir := tmpDir / "vq1_alias_dup"
  IO.FS.createDirAll vq1DupDir
  let vq1DupPath := vq1DupDir / "VQ1Alias.olean"
  IO.FS.writeBinFile vq1DupPath aliasDup
  let (_, okDup, _, tagsDup, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vq1_alias_dup" #[("VQ1Alias", #[vq1DupPath], #[])] #["VQ1Alias"] #["VQ1Alias"]

  let binShort := binErrTag (validateOleanBinaryChain `VQ1Alias #[aliasShort] #[] false)
  IO.println s!"VQ1_alias_swap: bin={binErrTag (validateOleanBinaryChain `VQ1Alias #[aliasSwapped] #[] false)} ok={okSwap}"
  IO.println s!"  tags={tagsSwap}"
  IO.println s!"VQ1_dup_const: bin={binErrTag (validateOleanBinaryChain `VQ1Alias #[aliasDup] #[] false)} ok={okDup} short={binShort}"
  IO.println s!"  tags={tagsDup}"

  -- V-Q1c: Honest canonical 4-primitive Init.Prelude Quot positive control.
  let mut canonAllOk := true
  let mut nonPreludeRejected := true
  for qn in #[``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind] do
    match env.find? qn with
    | some (.quotInfo qv) =>
      if !isCanonicalQuotVal qv then canonAllOk := false
      if !(validateQuotInfo `Init.Prelude true qv).isOk then canonAllOk := false
      if binErrTag (validateQuotInfo `NotPrelude false qv) != "forgedQuotInfo" then
        nonPreludeRejected := false
      if binErrTag (validateQuotInfo `Init.Prelude false qv) != "forgedQuotInfo" then
        nonPreludeRejected := false
    | _ => canonAllOk := false
  IO.println s!"VQ1_canonical_4_control: allOk={canonAllOk} nonPreludeRejected={nonPreludeRejected}"
  return pyCases

def runVM2 (ctx : HarnessCtx) : CoreM (Array Json) := do
  let { tmpDir, sysroot, childPath, leanBin, runnerPath, reqDir, .. } := ctx
  let savedSP ← searchPathRef.get
  let mut pyCases : Array Json := #[]
  -- V-M2: Expr.Data / Level.Data / Name.hash / Safety / MPZ / Twin / Caps
  let vm2Src := tmpDir / "vm2_src"
  compileFixture leanBin vm2Src "VM2Base"
    ("prelude\nimport Init.Prelude\n" ++
     "def vm2Id.{u, v} (α : Sort u) (_ : Sort v) (x : α) : α := x\n" ++
     "def vm2Big : Nat := 1000000000000000000000000000000\n") childPath
  let vm2Orig ← IO.FS.readBinFile (vm2Src / "VM2Base.olean")
  let vm2Base := baseAddrOf vm2Orig
  let vm2CnPtrs := arrElemsOf vm2Orig (rU64 vm2Orig (rootOffOf vm2Orig + 16))
  let vm2CiPtrs := arrElemsOf vm2Orig (rU64 vm2Orig (rootOffOf vm2Orig + 24))
  let mut vm2IdCiOff : Option Nat := none
  for h : idx in [0 : vm2CnPtrs.size] do
    if decodeNameAt vm2Orig vm2CnPtrs[idx] == some `vm2Id then
      vm2IdCiOff := some (vm2CiPtrs[idx]! - vm2Base)
  let some idCiOff := vm2IdCiOff | throwError "vm2Id not found in VM2Base.olean"
  let idDefValOff := rU64 vm2Orig (idCiOff + 8) - vm2Base
  let idCvOff := rU64 vm2Orig (idDefValOff + 8) - vm2Base
  let idNameOff := rU64 vm2Orig (idCvOff + 8) - vm2Base
  let idLpPtr := rU64 vm2Orig (idCvOff + 16)
  let idLpOff := idLpPtr - vm2Base
  let idLpTailOff := rU64 vm2Orig (idLpOff + 16) - vm2Base
  let idTypeOff := rU64 vm2Orig (idCvOff + 24) - vm2Base -- forallE (tag 7, data at +32)
  let idDomOff := rU64 vm2Orig (idTypeOff + 16) - vm2Base -- sort (tag 3, data at +16)
  let idLvlOff := rU64 vm2Orig (idDomOff + 8) - vm2Base -- Level.param `u (tag 4, data at +16)

  -- V-M2a: Flipped Expr.Data (hash bit, hasFVar bit, approxDepth bit).
  let exprHashFlip := wU64 vm2Orig (idTypeOff + 32) (rU64 vm2Orig (idTypeOff + 32) ^^^ 1)
  let exprHasFVarFlip := wU64 vm2Orig (idTypeOff + 32) (rU64 vm2Orig (idTypeOff + 32) ^^^ (1 <<< 40))
  let exprDepthFlip := wU64 vm2Orig (idTypeOff + 32) (rU64 vm2Orig (idTypeOff + 32) ^^^ (1 <<< 32))
  let vm2ExprDir := tmpDir / "vm2_expr_mdata"
  IO.FS.createDirAll vm2ExprDir
  let vm2ExprPath := vm2ExprDir / "VM2Base.olean"
  IO.FS.writeBinFile vm2ExprPath exprHasFVarFlip
  let (_, okEM, _, tagsEM, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vm2_expr_mdata" #[("VM2Base", #[vm2ExprPath], #[])] #["VM2Base"] #["VM2Base"]
  IO.println s!"VM2_expr_mdata: hash={binErrTag (validateOleanBinaryChain `VM2Base #[exprHashFlip] #[])} depth={binErrTag (validateOleanBinaryChain `VM2Base #[exprDepthFlip] #[])}"
  IO.println s!"  ok={okEM} tags={tagsEM}"

  -- V-M2b: Flipped Level.Data, duplicate levelParams, unbound Level.param.
  let lvlFlip := wU64 vm2Orig (idLvlOff + 16) (rU64 vm2Orig (idLvlOff + 16) ^^^ 1)
  let lpDupBytes := wU64 vm2Orig (idLpTailOff + 8) (rU64 vm2Orig (idLpOff + 8))
  let lpUnboundBytes := wU64 vm2Orig (idCvOff + 16) 1 -- List.nil while type uses `u
  let vm2LvlDir := tmpDir / "vm2_level_mdata"
  IO.FS.createDirAll vm2LvlDir
  let vm2LvlPath := vm2LvlDir / "VM2Base.olean"
  IO.FS.writeBinFile vm2LvlPath lvlFlip
  let (_, okLM, _, tagsLM, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vm2_level_mdata" #[("VM2Base", #[vm2LvlPath], #[])] #["VM2Base"] #["VM2Base"]
  IO.println s!"VM2_level_mdata: ok={okLM} tags={tagsLM}"
  IO.println s!"  dupLp={binErrTag (validateOleanBinaryChain `VM2Base #[lpDupBytes] #[])} unbLp={binErrTag (validateOleanBinaryChain `VM2Base #[lpUnboundBytes] #[])}"

  -- V-M2c: Flipped Name.hash.
  let nameHashFlip := wU64 vm2Orig (idNameOff + 24) (rU64 vm2Orig (idNameOff + 24) ^^^ 1)
  let vm2NameDir := tmpDir / "vm2_name_hash"
  IO.FS.createDirAll vm2NameDir
  let vm2NamePath := vm2NameDir / "VM2Base.olean"
  IO.FS.writeBinFile vm2NamePath nameHashFlip
  let (_, okNH, _, tagsNH, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vm2_name_hash" #[("VM2Base", #[vm2NamePath], #[])] #["VM2Base"] #["VM2Base"]
  IO.println s!"VM2_name_hash: bin={binErrTag (validateOleanBinaryChain `VM2Base #[nameHashFlip] #[])} ok={okNH}"
  IO.println s!"  tags={tagsNH}"

  -- V-M2d: Out-of-range DefinitionVal.safety = 7.
  let badSafety := vm2Orig.set! (idDefValOff + 40) 7
  let vm2SafeDir := tmpDir / "vm2_bad_safety"
  IO.FS.createDirAll vm2SafeDir
  let vm2SafePath := vm2SafeDir / "VM2Base.olean"
  IO.FS.writeBinFile vm2SafePath badSafety
  let (_, okSF, _, tagsSF, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vm2_bad_safety" #[("VM2Base", #[vm2SafePath], #[])] #["VM2Base"] #["VM2Base"]
  IO.println s!"VM2_bad_safety: bin={binErrTag (validateOleanBinaryChain `VM2Base #[badSafety] #[])} ok={okSF}"
  IO.println s!"  tags={tagsSF}"

  -- V-M2e: Non-canonical LeanMPZ (zero top limb) & self-overlapping LeanMPZ.
  let some mpzOff := findMpzOff? vm2Orig | throwError "LeanMPZ not found in VM2Base.olean"
  let mpzSize := rU32 vm2Orig (mpzOff + 12)
  let mpzAbs := if mpzSize >= 2147483648 then 4294967296 - mpzSize else mpzSize
  let mpzDp := rU64 vm2Orig (mpzOff + 16)
  let mpzTopOff := mpzDp - vm2Base + 8 * (mpzAbs - 1)
  let mpzZeroTop := wU64 vm2Orig mpzTopOff 0
  let mpzSelfOverlap :=
    wU64 (wU32 (wU32 vm2Orig (mpzOff + 8) 1) (mpzOff + 12) 1) (mpzOff + 16) (vm2Base + mpzOff)
  let vm2Mpz1Dir := tmpDir / "vm2_mpz_zerotop"
  IO.FS.createDirAll vm2Mpz1Dir
  let vm2Mpz1Path := vm2Mpz1Dir / "VM2Base.olean"
  IO.FS.writeBinFile vm2Mpz1Path mpzZeroTop
  let (_, okM1, _, tagsM1, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vm2_mpz_zerotop" #[("VM2Base", #[vm2Mpz1Path], #[])] #["VM2Base"] #["VM2Base"]
  pyCases := pyCases.push (mkPyCase "vm2_mpz_zerotop" "VM2Base" #[vm2Mpz1Path] #[] false)

  let vm2Mpz2Dir := tmpDir / "vm2_mpz_overlap"
  IO.FS.createDirAll vm2Mpz2Dir
  let vm2Mpz2Path := vm2Mpz2Dir / "VM2Base.olean"
  IO.FS.writeBinFile vm2Mpz2Path mpzSelfOverlap
  let (_, okM2, _, tagsM2, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vm2_mpz_overlap" #[("VM2Base", #[vm2Mpz2Path], #[])] #["VM2Base"] #["VM2Base"]
  pyCases := pyCases.push (mkPyCase "vm2_mpz_overlap" "VM2Base" #[vm2Mpz2Path] #[] false)
  IO.println s!"VM2_mpz_zeroTop: ok={okM1} tags={tagsM1}"
  IO.println s!"VM2_mpz_overlap: ok={okM2} tags={tagsM2}"

  -- V-M2f: Twin forged child Expr.Data behind an Expr.equal twin,
  -- loaded from a real patched .olean (zero unsafe casts).
  compileFixture leanBin vm2Src "VM2Twin"
    "prelude\nimport Init.Prelude\ndef twinFn : Nat → Nat := fun x => Nat.succ x\n" childPath
  let twinOrig ← IO.FS.readBinFile (vm2Src / "VM2Twin.olean")
  let twinBase := baseAddrOf twinOrig
  let twinCiPtrs := arrElemsOf twinOrig (rU64 twinOrig (rootOffOf twinOrig + 24))
  let twinDefValOff := rU64 twinOrig (twinCiPtrs[0]! - twinBase + 8) - twinBase
  let twinLamOff := rU64 twinOrig (twinDefValOff + 16) - twinBase -- Expr.lam (tag 6)
  let twinDomOff := rU64 twinOrig (twinLamOff + 16) - twinBase -- Expr.const `Nat [] (tag 4, data at +24)
  -- Flip hasFVar (bit 40) ONLY on child `Nat`, keeping parent Expr.Data intact.
  let twinPatched := wU64 twinOrig (twinDomOff + 24) (rU64 twinOrig (twinDomOff + 24) ^^^ (1 <<< 40))
  let twinDir := tmpDir / "vm2_twin_child"
  IO.FS.createDirAll twinDir
  let twinPath := twinDir / "VM2Twin.olean"
  IO.FS.writeBinFile twinPath twinPatched
  let badLam : Expr ← try
      searchPathRef.set [System.FilePath.mk sysroot / "lib" / "lean"]
      let arts : NameMap ImportArtifacts :=
        ({} : NameMap ImportArtifacts).insert `VM2Twin (.ofArrays #[#[twinPath], #[]])
      let tEnv ← importModules #[{ module := `VM2Twin }] {} (trustLevel := 0)
        (plugins := #[]) (loadExts := false) (level := .private) (arts := arts)
      match tEnv.find? `twinFn with
      | some (.defnInfo dv) => pure dv.value
      | _ => throwError "expected twinFn defnInfo"
    finally
      searchPathRef.set savedSP
  let honestLam : Expr :=
    .lam `x (.const ``Nat []) (.app (.const ``Nat.succ []) (.bvar 0)) .default
  let topDataEq : Bool := (honestLam.data : UInt64) == (badLam.data : UInt64)
  let exprEq : Bool := Expr.equal honestLam badLam
  let keyEq : Bool := (StrictExprKey.mk honestLam) == (StrictExprKey.mk badLam)
  let pairRes := binErrTag (validateExprInMemory (.app honestLam badLam))
  IO.println s!"VM2_twin_child: topEq={topDataEq} eq={exprEq} keyEq={keyEq} res={pairRes}"

  -- V-M2g: In-memory duplicate levelParams & unbound Level.param.
  let ciDupLp : ConstantInfo := .axiomInfo {
    name := `dupLpDecl, levelParams := [`u, `u], type := .sort (.param `u), isUnsafe := false
  }
  let ciUnboundLp : ConstantInfo := .axiomInfo {
    name := `unboundLpDecl, levelParams := [`u], type := .sort (.param `v), isUnsafe := false
  }
  let inMemDupLp := binErrTag (validateDeclLevelParams ciDupLp `TestMod)
  let inMemUnbLp := binErrTag (validateDeclLevelParams ciUnboundLp `TestMod)
  let inMemLvlUnb := binErrTag (validateLevelInMemory (.param `v) (some (NameSet.empty.insert `u)))
  IO.println s!"VM2_inmem_lp: dup={inMemDupLp} unbDecl={inMemUnbLp}"
  IO.println s!"  unbLvl={inMemLvlUnb}"

  -- V-M2h: Cap & DoS boundaries (depth-40 Expr DAG, oversized Level/Syntax,
  -- MData entries, Name components, const levels, and fuel=0 guards).
  let dag40 : Expr := Id.run do
    let mut e : Expr := .const ``Nat []
    for _ in [0 : 40] do
      e := .app e e
    return e
  let t0Dag ← IO.monoMsNow
  let dagExprOk := (validateExprInMemory dag40).isOk
  let dagFreshOk := match scanExprKernelFresh dag40 with | .ok none => true | _ => false
  let dagCi : ConstantInfo := .axiomInfo {
    name := `dag40Decl, levelParams := [], type := dag40, isUnsafe := false
  }
  let dagLpOk := (validateDeclLevelParams dagCi `TestMod).isOk
  let dagFast : Bool := decide ((← IO.monoMsNow) - t0Dag < 2000)

  let bigLvl : Level := Id.run do
    let mut l : Level := .zero
    for _ in [0 : 11] do l := .max l l
    return l
  let bigStx : Syntax := Id.run do
    let mut s : Syntax := .atom .none "x"
    for _ in [0 : 13] do s := .node .none `k #[s, s]
    return s
  let bigMData : MData := Id.run do
    let mut m : MData := {}
    for i in [0 : mdataEntriesCap + 1] do
      m := m.insert ((Name.anonymous.str "k").num i) (.ofBool true)
    return m
  let bigName : Name := Id.run do
    let mut n : Name := .anonymous
    for i in [0 : nameComponentsCap + 1] do
      n := n.str s!"c{i}"
    return n
  let bigConstLvls : Expr := .const `f (List.replicate (constLevelsCap + 1) .zero)

  let bigLvlRes := binErrTag (validateLevelInMemory bigLvl)
  let bigStxRes := binErrTag (validateSyntaxInMemory bigStx)
  let bigMdStxRes := binErrTag (validateMDataInMemory (({} : MData).insert `s (.ofSyntax bigStx)))
  let bigMdEntRes := binErrTag (validateMDataInMemory bigMData)
  let bigNameRes := binErrTag (validateNameInMemory bigName)
  let bigNameFreshRes := binErrTag (scanExprKernelFresh (.const bigName []))
  let bigConstRes := binErrTag (validateExprInMemory bigConstLvls)

  let f0Name := binErrTag (validateNameInMemoryCore `a false 0)
  let f0Lvl := binErrTag (validateLevelInMemoryCore .zero none false 0)
  let f0Stx := binErrTag (validateSyntaxInMemoryCore .missing 0)
  let f0Md := binErrTag (validateMDataInMemoryCore (({} : MData).insert `k (.ofBool true)) 0)
  let f0Expr := binErrTag (validateExprInMemoryCore (.sort .zero) none none true false 0)
  let cleanCi : ConstantInfo := .axiomInfo {
    name := `cleanDecl, levelParams := [], type := .sort .zero, isUnsafe := false
  }
  let f0Lp := binErrTag (validateDeclLevelParams cleanCi `TestMod 0)
  let f0Fresh := binErrTag (scanExprKernelFresh (.sort .zero) 0)
  let f0Lctx := binErrTag (validateLocalContextCore (LocalContext.empty.mkLocalDecl ⟨`x⟩ `x (.const ``Nat [])) 0)
  IO.println s!"VM2_dag40_linear: expr={dagExprOk} fresh={dagFreshOk} lp={dagLpOk} fast={dagFast}"
  IO.println s!"VM2_caps_1: lvl={bigLvlRes} stx={bigStxRes}"
  IO.println s!"VM2_caps_2: mdStx={bigMdStxRes} mdEnt={bigMdEntRes}"
  IO.println s!"VM2_caps_3: name={bigNameRes} nameFresh={bigNameFreshRes}"
  IO.println s!"VM2_caps_4: constLvls={bigConstRes}"
  IO.println s!"VM2_fuel0_1: name={f0Name} lvl={f0Lvl}"
  IO.println s!"VM2_fuel0_2: stx={f0Stx} md={f0Md}"
  IO.println s!"VM2_fuel0_3: expr={f0Expr} lp={f0Lp}"
  IO.println s!"VM2_fuel0_4: fresh={f0Fresh} lctx={f0Lctx}"
  return pyCases

def runVU3 (ctx : HarnessCtx) : CoreM (Array Json) := do
  let { tmpDir, sysroot, childPath, leanBin, runnerPath, reqDir, .. } := ctx
  let mut pyCases : Array Json := #[]
  -- V-U3: Strict RFC 3629 UTF-8, MData.ofSyntax, & Tag-245 ModuleData.entries
  let vu3Src := tmpDir / "vu3_src"
  compileFixture leanBin vu3Src "VU3Base"
    ("prelude\nimport Init.Prelude\n" ++
     "def vu3StrLit : String := \"ABCDEFGH\"\n" ++
     "def vu3NameTarget : Nat := 1\n") childPath
  let vu3Orig ← IO.FS.readBinFile (vu3Src / "VU3Base.olean")
  pyCases := pyCases.push (mkPyCase "vu3_honest_control" "VU3Base" #[vu3Src / "VU3Base.olean"] #[] true)

  let some strLitOff := findStringOff? vu3Orig "ABCDEFGH"
    | throwError "ABCDEFGH string literal not found in VU3Base.olean"
  let some nameStrOff := findStringOff? vu3Orig "vu3NameTarget"
    | throwError "vu3NameTarget string not found in VU3Base.olean"

  let utf8Vectors : Array (String × ByteArray) := #[
    ("lone_surrogate", patchStringBytes vu3Orig strLitOff #[0xED, 0xA0, 0x80] 1),
    ("trunc_3byte_e282", patchStringBytes vu3Orig strLitOff #[0xE2, 0x82] 1),
    ("overlong_c0af", patchStringBytes vu3Orig strLitOff #[0xC0, 0xAF] 1),
    ("invalid_lead_ff", patchStringBytes vu3Orig strLitOff #[0xFF] 1),
    ("stray_cont_80", patchStringBytes vu3Orig strLitOff #[0x80] 1),
    ("embedded_nul", patchStringBytes vu3Orig strLitOff #[0x41, 0x00, 0x42] 3),
    ("mlength_mismatch", wU64 vu3Orig (strLitOff + 24) 99),
    ("name_str_surrogate", patchStringBytes vu3Orig nameStrOff #[0xED, 0xA0, 0x80] 1)
  ]
  for (vLabel, vBytes) in utf8Vectors do
    let cDir := tmpDir / s!"vu3_{vLabel}"
    IO.FS.createDirAll cDir
    let cPath := cDir / "VU3Base.olean"
    IO.FS.writeBinFile cPath vBytes
    let binTag := binErrTag (validateOleanBinaryChain `VU3Base #[vBytes] #[])
    let (rc, ok, cat, tags, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
      reqDir s!"vu3_{vLabel}" #[("VU3Base", #[cPath], #[])] #["VU3Base"] #["VU3Base"]
    pyCases := pyCases.push (mkPyCase s!"vu3_{vLabel}" "VU3Base" #[cPath] #[] false)
    IO.println s!"VU3_{vLabel}: bin={binTag} rc={rc} ok={ok} cat={cat}"
    IO.println s!"  tags={tags}"

  -- V-U3 MData.ofSyntax UTF-8 tamper on a real compiled .olean.
  compileFixture leanBin vu3Src "VU3MData"
    ("import Lean.Elab.Command\nopen Lean\n" ++
     "run_cmd Elab.Command.liftCoreM do\n" ++
     "  let md : MData := ({} : MData).insert `k (.ofSyntax (.atom .none \"MDATATOK\"))\n" ++
     "  addDecl (.defnDecl {\n" ++
     "    name := `vu3MDataDef, levelParams := [], type := mkConst ``Nat,\n" ++
     "    value := Expr.mdata md (.lit (.natVal 0)), hints := .abbrev, safety := .safe })\n") childPath
  let vu3MdOrig ← IO.FS.readBinFile (vu3Src / "VU3MData.olean")
  let binMdHon := binErrTag (validateOleanBinaryChain `VU3MData #[vu3MdOrig] #[])
  pyCases := pyCases.push (mkPyCase "vu3_mdata_honest" "VU3MData" #[vu3Src / "VU3MData.olean"] #[] true)
  let some mdTokOff := findStringOff? vu3MdOrig "MDATATOK"
    | throwError "MDATATOK not found in VU3MData.olean"
  let vu3MdSurr := patchStringBytes vu3MdOrig mdTokOff #[0xED, 0xA0, 0x80] 1
  let vu3MdDir := tmpDir / "vu3_mdata_ofsyntax"
  IO.FS.createDirAll vu3MdDir
  let vu3MdPath := vu3MdDir / "VU3MData.olean"
  IO.FS.writeBinFile vu3MdPath vu3MdSurr
  let binMdSurr := binErrTag (validateOleanBinaryChain `VU3MData #[vu3MdSurr] #[])
  let (rcMd, okMd, catMd, tagsMd, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vu3_mdata_ofsyntax" #[("VU3MData", #[vu3MdPath], #[])] #["VU3MData"] #["VU3MData"]
  pyCases := pyCases.push (mkPyCase "vu3_mdata_ofsyntax" "VU3MData" #[vu3MdPath] #[] false)
  IO.println s!"VU3_mdata_surr: hon={binMdHon} bin={binMdSurr} rc={rcMd} ok={okMd} cat={catMd}"
  IO.println s!"  tags={tagsMd}"

  -- V-U3 Runtime-only tag 245 (LeanClosure) inside ModuleData.entries (slot 4).
  let entPtrs := arrElemsOf vu3Orig (rU64 vu3Orig (rootOffOf vu3Orig + 40))
  let entPairOff := entPtrs[0]! - baseAddrOf vu3Orig
  let tag245Bytes := vu3Orig.set! (entPairOff + 7) 245
  let tag245Dir := tmpDir / "vu3_tag245_entries"
  IO.FS.createDirAll tag245Dir
  let tag245Path := tag245Dir / "VU3Base.olean"
  IO.FS.writeBinFile tag245Path tag245Bytes
  let bin245 := binErrTag (validateOleanBinaryChain `VU3Base #[tag245Bytes] #[])
  let (rc245, ok245, cat245, tags245, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vu3_tag245_entries" #[("VU3Base", #[tag245Path], #[])] #["VU3Base"] #["VU3Base"]
  pyCases := pyCases.push (mkPyCase "vu3_tag245_entries" "VU3Base" #[tag245Path] #[] false)
  IO.println s!"VU3_tag245_entries: bin={bin245} rc={rc245} ok={ok245} cat={cat245}"
  IO.println s!"  tags={tags245}"

  -- V-U3 direct validateUtf8Slice / validateStringUtf8 / validateMDataInMemory.
  let okU0 := exceptOkEq (validateUtf8Slice "".toUTF8 0 0) 0
  let okU1 := exceptOkEq (validateUtf8Slice "hello".toUTF8 0 5) 5
  let okU2 := exceptOkEq (validateUtf8Slice (ByteArray.mk #[0xC3, 0xA9]) 0 2) 1
  let okU3 := exceptOkEq (validateUtf8Slice (ByteArray.mk #[0xE2, 0x82, 0xAC]) 0 3) 1
  let okU4 := exceptOkEq (validateUtf8Slice (ByteArray.mk #[0xF0, 0x9F, 0x98, 0x80]) 0 4) 1
  let okStr := (validateStringUtf8 "hello € 😀").isOk
  let negSlices : Array ByteArray := #[
    ByteArray.mk #[0xED, 0xA0, 0x80],
    ByteArray.mk #[0xED, 0xBF, 0xBF],
    ByteArray.mk #[0xC2],
    ByteArray.mk #[0xE2, 0x82],
    ByteArray.mk #[0xF0, 0x9F, 0x98],
    ByteArray.mk #[0xC0, 0xAF],
    ByteArray.mk #[0xE0, 0x80, 0xAF],
    ByteArray.mk #[0xF0, 0x80, 0x80, 0xAF],
    ByteArray.mk #[0xF4, 0x90, 0x80, 0x80],
    ByteArray.mk #[0xFF],
    ByteArray.mk #[0x80],
    ByteArray.mk #[0x41, 0x00, 0x42]
  ]
  let allNegRejected := negSlices.all fun bs => !(validateUtf8Slice bs 0 bs.size).isOk
  let richMData : MData :=
    ((((({} : MData).insert `s (.ofString "hello € 😀")).insert `b (.ofBool true)).insert
      `n (.ofName `foo.bar)).insert `k (.ofNat 42)).insert `stx
        (.ofSyntax (.node .none `myKind #[.atom .none "tok", .ident .none "id".toRawSubstring `id []]))
  let richMdOk := (validateMDataInMemory richMData).isOk
  IO.println s!"VU3_direct_utf8_mdata: pos={okU0 && okU1 && okU2 && okU3 && okU4 && okStr} allNeg={allNegRejected} richMdOk={richMdOk}"
  return pyCases

def runVF4 (ctx : HarnessCtx) : CoreM (Array Json) := do
  let { tmpDir, sysroot, childPath, leanBin, runnerPath, reqDir, env, .. } := ctx
  -- V-F4: _kernel_fresh Prefix Guard & LocalContext / Kernel Query Validation
  let vf4Src := tmpDir / "vf4_src"
  compileFixture leanBin vf4Src "VF4Decl"
    "prelude\nimport Init.Prelude\ndef _kernel_fresh : Nat := 0\n" childPath
  compileFixture leanBin vf4Src "VF4Binder"
    "prelude\nimport Init.Prelude\ndef vf4Binder (_kernel_fresh_x : Nat) : Nat := _kernel_fresh_x\n" childPath
  compileFixture leanBin vf4Src "VF4Level"
    "prelude\nimport Init.Prelude\ndef vf4Level.{_kernel_fresh_u} (α : Sort _kernel_fresh_u) (x : α) : α := x\n" childPath

  for m in #["VF4Decl", "VF4Binder", "VF4Level"] do
    let (rc, ok, cat, tags, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
      reqDir s!"vf4_{m}" #[(m, #[vf4Src / s!"{m}.olean"], #[])] #[m] #[m]
    IO.println s!"VF4_live_{m}: rc={rc} ok={ok} cat={cat} tags={tags}"

  -- V-F4 direct empty-LocalContext lean4#16767 exploit & syntactic positions.
  let kfLhs : Expr :=
    .lam `x (.const ``Bool []) (.fvar ⟨(Name.anonymous.str "_kernel_fresh").num 0⟩) .default
  let kfRhs : Expr := .lam `x (.const ``Bool []) (.bvar 0) .default
  let kfQueryTag := binErrTag (validateKernelQuery LocalContext.empty #[kfLhs, kfRhs])
  let kfDefEqTag := binErrTag (safeKernelIsDefEq env LocalContext.empty kfLhs kfRhs)
  let kfCheckTag := binErrTag (safeKernelCheck env LocalContext.empty kfLhs)
  let kfWhnfTag := binErrTag (safeKernelWhnf env LocalContext.empty kfLhs)
  IO.println s!"VF4_empty_lctx_1: query={kfQueryTag} isDefEq={kfDefEqTag}"
  IO.println s!"VF4_empty_lctx_2: check={kfCheckTag} whnf={kfWhnfTag}"

  let kfLvlParam := binErrTag (validateExprInMemory (.sort (.param `_kernel_fresh_u)))
  let kfLvlMVar := binErrTag (validateExprInMemory (.sort (.mvar ⟨`_kernel_fresh_lm⟩)))
  let kfBinder := binErrTag (validateExprInMemory (.lam `_kernel_fresh_b (.const ``Nat []) (.bvar 0) .default))
  let kfFVar := binErrTag (validateExprInMemory (.fvar ⟨(Name.anonymous.str "_kernel_fresh").num 0⟩))
  let kfConst := binErrTag (validateExprInMemory (.const `Foo._kernel_fresh_c []))
  let kfProj := binErrTag (validateExprInMemory (.proj `Foo._kernel_fresh_s 0 (.const `x [])))
  let scanLvlParam := match scanExprKernelFresh (.sort (.param `_kernel_fresh_u)) with
    | .ok (some n) => hasKernelFreshComponent n | _ => false
  let scanLvlMVar := match scanExprKernelFresh (.sort (.mvar ⟨`_kernel_fresh_lm⟩)) with
    | .ok (some n) => hasKernelFreshComponent n | _ => false
  IO.println s!"VF4_pos_1: lp={kfLvlParam} lm={kfLvlMVar}"
  IO.println s!"VF4_pos_2: bind={kfBinder} fvar={kfFVar}"
  IO.println s!"VF4_pos_3: const={kfConst} proj={kfProj}"
  IO.println s!"VF4_pos_4: scanLP={scanLvlParam} scanLM={scanLvlMVar}"

  -- V-F4 undeclared fvar and malformed/aliased/non-telescopic LocalContext.
  let undFVarTag := binErrTag (validateKernelQuery LocalContext.empty #[.fvar ⟨`ordinary_fv⟩])
  let undCheckTag := binErrTag (safeKernelCheck env LocalContext.empty (.fvar ⟨`ordinary_fv⟩))
  let badBVarTag := binErrTag (validateKernelQuery LocalContext.empty #[.bvar 0])
  let badMVarTag := binErrTag (validateKernelQuery LocalContext.empty #[.mvar ⟨`m0⟩])

  let dA : LocalDecl := .cdecl 0 ⟨`a⟩ `a (.const ``Nat []) .default .default
  let lctxAliased : LocalContext := {
    fvarIdToDecl := ({} : PersistentHashMap FVarId LocalDecl).insert ⟨`b⟩ dA
    decls := (#[some dA] : Array (Option LocalDecl)).toPArray'
  }
  let dBadIdx : LocalDecl := .cdecl 1 ⟨`a⟩ `a (.const ``Nat []) .default .default
  let lctxBadIdx : LocalContext := {
    fvarIdToDecl := ({} : PersistentHashMap FVarId LocalDecl).insert ⟨`a⟩ dBadIdx
    decls := (#[some dBadIdx] : Array (Option LocalDecl)).toPArray'
  }
  let fv0 : FVarId := ⟨`fv0⟩
  let fv1 : FVarId := ⟨`fv1⟩
  let eqFv1 := mkApp3 (.const ``Eq [Level.one]) (.const ``Nat []) (.fvar fv1) (.fvar fv1)
  let dFwd0 : LocalDecl := .cdecl 0 fv0 `h0 eqFv1 .default .default
  let dFwd1 : LocalDecl := .cdecl 1 fv1 `x1 (.const ``Nat []) .default .default
  let lctxNonTele : LocalContext := {
    fvarIdToDecl := (({} : PersistentHashMap FVarId LocalDecl).insert fv0 dFwd0).insert fv1 dFwd1
    decls := (#[some dFwd0, some dFwd1] : Array (Option LocalDecl)).toPArray'
  }
  let lctxSelfLet : LocalContext := {
    fvarIdToDecl := ({} : PersistentHashMap FVarId LocalDecl).insert fv0
      (.ldecl 0 fv0 `v0 (.const ``Nat []) (.fvar fv0) false .default)
    decls := (#[some (.ldecl 0 fv0 `v0 (.const ``Nat []) (.fvar fv0) false .default)] : Array (Option LocalDecl)).toPArray'
  }
  let lctxBadAux : LocalContext := {
    auxDeclToFullName := ({} : FVarIdMap Name).insert ⟨`ghost_aux⟩ `Ghost
  }
  IO.println s!"VF4_bad_1: undFVar={undFVarTag}/{undCheckTag}"
  IO.println s!"VF4_bad_2: bvar={badBVarTag} mvar={badMVarTag}"
  IO.println s!"VF4_bad_3: alias={binErrTag (validateLocalContext lctxAliased)} idx={binErrTag (validateLocalContext lctxBadIdx)}"
  IO.println s!"VF4_bad_4: nonTele={binErrTag (validateLocalContext lctxNonTele)} selfLet={binErrTag (validateLocalContext lctxSelfLet)}"
  IO.println s!"VF4_bad_5: badAux={binErrTag (validateLocalContext lctxBadAux)}"

  -- V-F4 positive control: honest LocalContext (x : Nat, h : x = x).
  let fx : FVarId := ⟨`x_ok⟩
  let fh : FVarId := ⟨`h_ok⟩
  let eqXX := mkApp3 (.const ``Eq [Level.one]) (.const ``Nat []) (.fvar fx) (.fvar fx)
  let honestLctx :=
    (LocalContext.empty.mkLocalDecl fx `x (.const ``Nat [])).mkLocalDecl fh `h eqXX
  let hcValid := (validateLocalContext honestLctx).isOk
  let hcCheck := match safeKernelCheck env honestLctx (.fvar fh) with
    | .ok ty => ty == eqXX | .error _ => false
  let hcDefEq := match safeKernelIsDefEq env honestLctx
      (.app (.const ``Nat.succ []) (.fvar fx)) (.app (.const ``Nat.succ []) (.fvar fx)) with
    | .ok true => true | _ => false
  let hcWhnf := match safeKernelWhnf env honestLctx
      (.app (.lam `y (.const ``Nat []) (.bvar 0) .default) (.fvar fx)) with
    | .ok r => r == Expr.fvar fx | .error _ => false
  IO.println s!"VF4_honest_control: lctx={hcValid} check={hcCheck} isDefEq={hcDefEq} whnf={hcWhnf}"
  return #[]

def runVS5 (ctx : HarnessCtx) : CoreM (Array Json) := do
  let { tmpDir, sysroot, childPath, leanBin, runnerPath, reqDir, .. } := ctx
  let mut pyCases : Array Json := #[]
  let vq1Src := tmpDir / "vq1_src"
  -- V-S5: @[export], forged .ir exportAttr, main, .ir hijacking, honest module.
  let vs5Src := tmpDir / "vs5_src"
  let vs5Path := s!"{vs5Src}:{childPath}"

  -- V-S5a: Live compiled module with @[export].
  compileFixture leanBin vs5Src "VS5Export"
    "prelude\nimport Init.Prelude\n@[export vs5_exp_sym] def vs5Exported (n : Nat) : Nat := n\n" vs5Path
  let (_, okExp, _, tagsExp, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_export" #[("VS5Export", #[vs5Src / "VS5Export.olean"], #[])] #["VS5Export"] #["VS5Export"]
  IO.println s!"VS5_export_attr: ok={okExp} tags={tagsExp}"

  -- V-S5b: Live compiled module declaring unannotated `main`.
  compileFixture leanBin vs5Src "VS5Main"
    "prelude\nimport Init.System.IO\ndef main : IO Unit := pure ()\n" vs5Path
  let (_, okMain, _, tagsMain, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_main" #[("VS5Main", #[vs5Src / "VS5Main.olean"], #[])] #["VS5Main"] #["VS5Main"]
  IO.println s!"VS5_unannotated_main: ok={okMain} tags={tagsMain}"

  -- V-S5c: Honest 5-part `module` positive control (recursive apply + lambda).
  compileFixture leanBin vs5Src "VS5ModClean"
    ("module\nprelude\npublic import Init.Prelude\n" ++
     "public def vs5Apply (f : Nat → Nat) : Nat → Nat\n" ++
     "  | Nat.zero => f Nat.zero\n" ++
     "  | Nat.succ k => vs5Apply f k\n" ++
     "public def vs5ModFn (n : Nat) : Nat :=\n" ++
     "  vs5Apply (fun k => Nat.succ k) n\n") vs5Path
  let (cleanOls, cleanIrs) ← copyModParts vs5Src (tmpDir / "vs5_mod_clean") "VS5ModClean" true
  let (rcMC, okMC, _, tagsMC, repMC) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_mod_clean" #[("VS5ModClean", cleanOls, cleanIrs)] #["VS5ModClean"] #["VS5ModClean"]
  pyCases := pyCases.push (mkPyCase "vs5_mod_clean" "VS5ModClean" cleanOls cleanIrs true)
  IO.println s!"VS5_honest_module: rc={rcMC} ok={okMC} replay={repMC} tags={tagsMC}"

  -- V-M2 forward layer pointer (layer 0 .olean points into layer 1 .server).
  let (fwdOls, fwdIrs) ← copyModParts vs5Src (tmpDir / "vm2_fwd_ptr") "VS5ModClean" true
  let fwdL0 ← IO.FS.readBinFile fwdOls[0]!
  let fwdL1 ← IO.FS.readBinFile fwdOls[1]!
  let fwdCnArrOff := rU64 fwdL0 (rootOffOf fwdL0 + 16) - baseAddrOf fwdL0
  let fwdPatched := wU64 fwdL0 (fwdCnArrOff + 24) (rootPtrOf fwdL1)
  IO.FS.writeBinFile fwdOls[0]! fwdPatched
  let (_, okFwd, _, tagsFwd, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vm2_fwd_ptr" #[("VS5ModClean", fwdOls, fwdIrs)] #["VS5ModClean"] #["VS5ModClean"]
  pyCases := pyCases.push (mkPyCase "vm2_fwd_ptr" "VS5ModClean" fwdOls fwdIrs false)
  IO.println s!"VM2_forward_layer_ptr: ok={okFwd} tags={tagsFwd}"

  -- V-S5d: Forged `.ir` `Lean.exportAttr` on clean 5-part `module`.
  let (irExpOls, irExpIrs) ← copyModParts vs5Src (tmpDir / "vs5_ir_export") "VS5ModClean" true
  let irCleanBytes ← IO.FS.readBinFile irExpIrs[1]!
  let some fnNamePtr := findNamePtr? irCleanBytes `vs5ModFn
    | throwError "vs5ModFn name not found in VS5ModClean.ir"
  let (b1, leanPtr, leanH) := appendNameStr irCleanBytes 1 1723 "Lean"
  let (b2, expAttrPtr, _) := appendNameStr b1 leanPtr leanH "exportAttr"
  let (b3, symPtr, _) := appendNameStr b2 1 1723 "vs5_forged_ir_sym"
  let (b4, expPairPtr) := appendProd b3 fnNamePtr symPtr
  let (b5, expArrPtr) := appendArray b4 #[expPairPtr]
  let (b6, extEntryPtr) := appendProd b5 expAttrPtr expArrPtr
  let oldEnts := arrElemsOf irCleanBytes (rU64 irCleanBytes (rootOffOf irCleanBytes + 40))
  let (b7, newEntsPtr) := appendArray b6 (oldEnts.push extEntryPtr)
  let irWithExport := appendModuleDataRoot b7 (slot4? := some newEntsPtr)
  IO.FS.writeBinFile irExpIrs[1]! irWithExport
  let (_, okIrExp, _, tagsIrExp, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_ir_export" #[("VS5ModClean", irExpOls, irExpIrs)] #["VS5ModClean"] #["VS5ModClean"]
  IO.println s!"VS5_ir_exportAttr: ok={okIrExp}"
  IO.println s!"  tags={tagsIrExp}"

  -- V-S5e: Non-empty `.ir` `constNames` (relocated .olean placed as .ir).
  let (nonEmpOls, nonEmpIrs) ← copyModParts vs5Src (tmpDir / "vs5_ir_nonempty_consts") "VS5ModClean" true
  let donorOlean ← IO.FS.readBinFile (vq1Src / "VQ1Alias.olean")
  let mut maxBase := 0
  for p in #[nonEmpOls[0]!, nonEmpOls[1]!, nonEmpOls[2]!, nonEmpIrs[0]!] do
    let bs ← IO.FS.readBinFile p
    maxBase := max maxBase (baseAddrOf bs + bs.size)
  let relocTarget := ((maxBase + 0x10000000) / 8) * 8
  let donorBase := baseAddrOf donorOlean
  let relocDonor :=
    if relocTarget >= donorBase then relocateSingleLayer donorOlean (relocTarget - donorBase)
    else donorOlean
  IO.FS.writeBinFile nonEmpIrs[1]! relocDonor
  let (_, okNonEmp, _, tagsNonEmp, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_ir_nonempty_consts" #[("VS5ModClean", nonEmpOls, nonEmpIrs)] #["VS5ModClean"] #["VS5ModClean"]
  IO.println s!"VS5_ir_nonempty_consts: ok={okNonEmp} tags={tagsNonEmp}"

  -- V-S5f: Cross-module `.ir` `extraConstNames` foreign hijack, duplicate
  -- `extraConstNames`, duplicate `IR.Decl`, and foreign `IR.Decl`.
  compileFixture leanBin vs5Src "VS5Victim"
    ("module\nprelude\npublic import Init.Prelude\n" ++
     "public def vs5VictimFn (n : Nat) : Nat := Nat.succ n\n") vs5Path
  compileFixture leanBin vs5Src "VS5Hijack"
    ("module\nprelude\npublic import Init.Prelude\npublic import VS5Victim\n" ++
     "public def vs5Run (f : Nat → Nat) : Nat → Nat\n" ++
     "  | Nat.zero => f Nat.zero\n" ++
     "  | Nat.succ k => vs5Run f k\n" ++
     "public def vs5HijackA (n : Nat) : Nat :=\n" ++
     "  vs5Run (fun k => vs5VictimFn (Nat.succ k)) n\n" ++
     "public def vs5HijackB (n : Nat) : Nat :=\n" ++
     "  vs5Run (fun k => vs5VictimFn (Nat.succ (Nat.succ k))) n\n") vs5Path

  let (vicOls, vicIrs) ← copyModParts vs5Src (tmpDir / "vs5_vic_base") "VS5Victim" true
  let hijackIrOrig ← IO.FS.readBinFile (vs5Src / "VS5Hijack.ir")
  let some victimNamePtr := findNamePtr? hijackIrOrig `vs5VictimFn
    | throwError "vs5VictimFn name not found in VS5Hijack.ir"
  let oldExtras := arrElemsOf hijackIrOrig (rU64 hijackIrOrig (rootOffOf hijackIrOrig + 32))
  if oldExtras.size < 2 then
    throwError s!"expected >=2 extraConstNames in VS5Hijack.ir, got {oldExtras.size}"

  -- 1. Foreign extraConstNames hijack (append `vs5VictimFn` into .ir).
  let (hj1Ols, hj1Irs) ← copyModParts vs5Src (tmpDir / "vs5_hj_foreign_extra") "VS5Hijack" true
  let (eh1, newEx1Ptr) := appendArray hijackIrOrig (oldExtras.push victimNamePtr)
  IO.FS.writeBinFile hj1Irs[1]! (appendModuleDataRoot eh1 (slot3? := some newEx1Ptr))
  let (_, okHj1, _, tagsHj1, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_hj_foreign_extra"
    #[("VS5Victim", vicOls, vicIrs), ("VS5Hijack", hj1Ols, hj1Irs)]
    #["VS5Victim", "VS5Hijack"] #["VS5Victim", "VS5Hijack"]

  -- 2. Duplicate extraConstNames in VS5Hijack.ir.
  let (hj2Ols, hj2Irs) ← copyModParts vs5Src (tmpDir / "vs5_hj_dup_extra") "VS5Hijack" true
  let (eh2, newEx2Ptr) := appendArray hijackIrOrig (oldExtras.push oldExtras[0]!)
  IO.FS.writeBinFile hj2Irs[1]! (appendModuleDataRoot eh2 (slot3? := some newEx2Ptr))
  let (_, okHj2, _, tagsHj2, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_hj_dup_extra"
    #[("VS5Victim", vicOls, vicIrs), ("VS5Hijack", hj2Ols, hj2Irs)]
    #["VS5Victim", "VS5Hijack"] #["VS5Victim", "VS5Hijack"]

  -- Locate IR.declMapExt array inside VS5Hijack.ir ModuleData.entries.
  let hjEnts := arrElemsOf hijackIrOrig (rU64 hijackIrOrig (rootOffOf hijackIrOrig + 40))
  let mut declMapIdx? : Option (Nat × Nat × Nat) := none
  for h : idx in [0 : hjEnts.size] do
    let po := hjEnts[idx] - baseAddrOf hijackIrOrig
    let extNamePtr := rU64 hijackIrOrig (po + 8)
    if let some extNm := decodeNameAt hijackIrOrig extNamePtr then
      if (extNm.toString.splitOn "declMapExt").length > 1 then
        declMapIdx? := some (idx, extNamePtr, rU64 hijackIrOrig (po + 16))
  let some (declMapEntIdx, declMapExtNamePtr, declMapArrPtr) := declMapIdx?
    | throwError "IR.declMapExt not found in VS5Hijack.ir"
  let declMapArrOff := declMapArrPtr - baseAddrOf hijackIrOrig
  let declMapElems := arrElemsOf hijackIrOrig declMapArrPtr

  -- 3. Duplicate IR.Decl in VS5Hijack.ir.
  let (hj3Ols, hj3Irs) ← copyModParts vs5Src (tmpDir / "vs5_hj_dup_irdecl") "VS5Hijack" true
  let dupIrBytes := wU64 hijackIrOrig (declMapArrOff + 32) declMapElems[0]!
  IO.FS.writeBinFile hj3Irs[1]! dupIrBytes
  let (_, okHj3, _, tagsHj3, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_hj_dup_irdecl"
    #[("VS5Victim", vicOls, vicIrs), ("VS5Hijack", hj3Ols, hj3Irs)]
    #["VS5Victim", "VS5Hijack"] #["VS5Victim", "VS5Hijack"]

  -- 4. Foreign IR.Decl in VS5Hijack.ir (clone first IR.Decl at end of region
  -- with downward pointer to `vs5VictimFn` so IR ownership audit fires).
  let (hj4Ols, hj4Irs) ← copyModParts vs5Src (tmpDir / "vs5_hj_foreign_irdecl") "VS5Hijack" true
  let firstIrDeclOff := declMapElems[0]! - baseAddrOf hijackIrOrig
  let fCs := rU16 hijackIrOrig (firstIrDeclOff + 4)
  let fOth := (hijackIrOrig.get! (firstIrDeclOff + 6)).toNat
  let fSz := max fCs (8 + 8 * fOth)
  let fBase := align8 hijackIrOrig
  let newDeclPtr := baseAddrOf hijackIrOrig + fBase.size
  let clonedRaw := hijackIrOrig.extract firstIrDeclOff (firstIrDeclOff + fSz)
  let f1 := wU64 (fBase ++ clonedRaw) (fBase.size + 8) victimNamePtr
  let (f2, newDmArrPtr) := appendArray f1 (declMapElems.set! 0 newDeclPtr)
  let (f3, newDmPairPtr) := appendProd f2 declMapExtNamePtr newDmArrPtr
  let (f4, newEntsPtr4) := appendArray f3 (hjEnts.set! declMapEntIdx newDmPairPtr)
  IO.FS.writeBinFile hj4Irs[1]! (appendModuleDataRoot f4 (slot4? := some newEntsPtr4))
  let (_, okHj4, _, tagsHj4, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vs5_hj_foreign_irdecl"
    #[("VS5Victim", vicOls, vicIrs), ("VS5Hijack", hj4Ols, hj4Irs)]
    #["VS5Victim", "VS5Hijack"] #["VS5Victim", "VS5Hijack"]

  IO.println s!"VS5_ir_foreign_extra: ok={okHj1}"
  IO.println s!"  tags={tagsHj1}"
  IO.println s!"VS5_ir_dup_extra: ok={okHj2} tags={tagsHj2}"
  IO.println s!"VS5_ir_dup_decl: ok={okHj3} tags={tagsHj3}"
  IO.println s!"VS5_ir_foreign_decl: ok={okHj4}"
  IO.println s!"  tags={tagsHj4}"
  return pyCases

def runVN6 (ctx : HarnessCtx) : CoreM (Array Json) := do
  let { tmpDir, repoDir, sysroot, childPath, leanBin, runnerPath, reqDir, env } := ctx
  let mut pyCases : Array Json := #[]
  -- V-N6: exportedAxiomsExt Tamper, Honest Anneal.NatBitwise, & Nat.xor Parity
  let vn6Src := tmpDir / "vn6_src"
  compileFixture leanBin vn6Src "VN6Propext"
    ("prelude\nimport Init.Core\n" ++
     "theorem vn6A : True := True.intro\n" ++
     "theorem vn6UsesPropext : Eq (Iff True True) True := propext (Iff.intro (fun _ => True.intro) (fun _ => Iff.intro (fun h => h) (fun h => h)))\n") childPath
  let (_, okN6Hon, _, tagsN6Hon, repN6Hon) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_honest" #[("VN6Propext", #[vn6Src / "VN6Propext.olean"], #[])] #["VN6Propext"] #["VN6Propext"]

  -- Locate exportedAxiomsExt inside VN6Propext.olean.
  let n6Orig ← IO.FS.readBinFile (vn6Src / "VN6Propext.olean")
  let n6Base := baseAddrOf n6Orig
  let n6Ents := arrElemsOf n6Orig (rU64 n6Orig (rootOffOf n6Orig + 40))
  let mut axArrPtr? : Option Nat := none
  for ep in n6Ents do
    let po := ep - n6Base
    if let some extNm := decodeNameAt n6Orig (rU64 n6Orig (po + 8)) then
      if (extNm.toString.splitOn "exportedAxiomsExt").length > 1 then
        axArrPtr? := some (rU64 n6Orig (po + 16))
  let some axArrPtr := axArrPtr? | throwError "exportedAxiomsExt not found in VN6Propext.olean"
  let axItems := arrElemsOf n6Orig axArrPtr
  let mut propextAxArrOff? : Option Nat := none
  for itemPtr in axItems do
    let io := itemPtr - n6Base
    if decodeNameAt n6Orig (rU64 n6Orig (io + 8)) == some `vn6UsesPropext then
      propextAxArrOff? := some (rU64 n6Orig (io + 16) - n6Base)
  let some propextAxArrOff := propextAxArrOff? | throwError "vn6UsesPropext entry not found"

  -- V-N6a: Zero exportedAxiomsExt entry hiding `propext`.
  let n6Zeroed := wU64 n6Orig (propextAxArrOff + 8) 0
  let n6ZeroDir := tmpDir / "vn6_zeroed_ext"
  IO.FS.createDirAll n6ZeroDir
  let n6ZeroPath := n6ZeroDir / "VN6Propext.olean"
  IO.FS.writeBinFile n6ZeroPath n6Zeroed
  let (_, okN6Zero, _, tagsN6Zero, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_zeroed_ext" #[("VN6Propext", #[n6ZeroPath], #[])] #["VN6Propext"] #["VN6Propext"]

  -- V-N6b: Unsorted / binSearch-poisoned exportedAxiomsExt (swap 0 and 1).
  let axArrOff := axArrPtr - n6Base
  let n6Swapped := wU64 (wU64 n6Orig (axArrOff + 24) axItems[1]!) (axArrOff + 32) axItems[0]!
  let n6SwapDir := tmpDir / "vn6_unsorted_ext"
  IO.FS.createDirAll n6SwapDir
  let n6SwapPath := n6SwapDir / "VN6Propext.olean"
  IO.FS.writeBinFile n6SwapPath n6Swapped
  let (_, okN6Swap, _, tagsN6Swap, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_unsorted_ext" #[("VN6Propext", #[n6SwapPath], #[])] #["VN6Propext"] #["VN6Propext"]

  -- V-N6c: Deleted part-0 exportedAxiomsExt on a 5-part `module` file.
  compileFixture leanBin vn6Src "VN6Mod"
    ("module\nprelude\npublic import Init.Core\n" ++
     "public theorem vn6ModKeep : Eq (@propext) (@propext) := Eq.refl (@propext)\n" ++
     "public theorem vn6ModPropext : Eq (Iff True True) True := propext (Iff.intro (fun _ => True.intro) (fun _ => Iff.intro (fun h => h) (fun h => h)))\n") childPath
  let (n6mHonOls, n6mHonIrs) ← copyModParts vn6Src (tmpDir / "vn6_mod_honest") "VN6Mod" true
  let (_, okN6mHon, _, _, repN6mHon) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_mod_honest" #[("VN6Mod", n6mHonOls, n6mHonIrs)] #["VN6Mod"] #["VN6Mod"]

  let (n6mDelOls, n6mDelIrs) ← copyModParts vn6Src (tmpDir / "vn6_mod_del_ext") "VN6Mod" true
  let n6mP0 ← IO.FS.readBinFile n6mDelOls[0]!
  let n6mBase := baseAddrOf n6mP0
  let n6mEntArrOff := rU64 n6mP0 (rootOffOf n6mP0 + 40) - n6mBase
  let n6mEnts := arrElemsOf n6mP0 (rU64 n6mP0 (rootOffOf n6mP0 + 40))
  let mut axExtPairPtr? : Option Nat := none
  let mut keptEnts : Array Nat := #[]
  for ep in n6mEnts do
    let po := ep - n6mBase
    let isAxExt : Bool := match decodeNameAt n6mP0 (rU64 n6mP0 (po + 8)) with
      | some extNm => decide ((extNm.toString.splitOn "exportedAxiomsExt").length > 1)
      | none => false
    if isAxExt == true then axExtPairPtr? := some ep else keptEnts := keptEnts.push ep
  let some axExtPairPtr := axExtPairPtr? | throwError "exportedAxiomsExt not found in VN6Mod.olean"
  -- Delete exportedAxiomsExt in place from part 0 and part 1.
  let mut n6mPatched0 := wU64 n6mP0 (n6mEntArrOff + 8) keptEnts.size
  for h : idx in [0 : keptEnts.size] do
    n6mPatched0 := wU64 n6mPatched0 (n6mEntArrOff + 24 + 8 * idx) keptEnts[idx]
  IO.FS.writeBinFile n6mDelOls[0]! n6mPatched0
  let n6mP1 ← IO.FS.readBinFile n6mDelOls[1]!
  let n6mP1Base := baseAddrOf n6mP1
  let n6mP1EntPtr := rU64 n6mP1 (rootOffOf n6mP1 + 40)
  if isOwnPtr n6mP1 n6mP1EntPtr then
    let p1EntOff := n6mP1EntPtr - n6mP1Base
    let p1Kept := (arrElemsOf n6mP1 n6mP1EntPtr).filter (· != axExtPairPtr)
    let mut n6mPatched1 := wU64 n6mP1 (p1EntOff + 8) p1Kept.size
    for h : idx in [0 : p1Kept.size] do
      n6mPatched1 := wU64 n6mPatched1 (p1EntOff + 24 + 8 * idx) p1Kept[idx]
    IO.FS.writeBinFile n6mDelOls[1]! n6mPatched1
  let (_, okN6mDel, _, tagsN6mDel, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_mod_del_ext" #[("VN6Mod", n6mDelOls, n6mDelIrs)] #["VN6Mod"] #["VN6Mod"]

  -- Also omit `vn6ModPropext` inside part-0 exportedAxiomsExt (table kept).
  let (n6mOmOls, n6mOmIrs) ← copyModParts vn6Src (tmpDir / "vn6_mod_omit_decl") "VN6Mod" true
  let omAxArrOff := rU64 n6mP0 (axExtPairPtr - n6mBase + 16) - n6mBase
  IO.FS.writeBinFile n6mOmOls[0]! (wU64 n6mP0 (omAxArrOff + 8) 0)
  let (_, okN6mOm, _, tagsN6mOm, _) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_mod_omit_decl" #[("VN6Mod", n6mOmOls, n6mOmIrs)] #["VN6Mod"] #["VN6Mod"]

  IO.println s!"VN6_ext_1: hon={okN6Hon}/{repN6Hon} zero={okN6Zero} {tagsN6Zero}"
  IO.println s!"VN6_ext_2: swap={okN6Swap} {tagsN6Swap} modHon={okN6mHon}/{repN6mHon}"
  IO.println s!"VN6_ext_3: modDel={okN6mDel} {tagsN6mDel}"
  IO.println s!"VN6_ext_4: modOm={okN6mOm} {tagsN6mOm}"

  -- V-N6d: Live honest audit of `Anneal.NatBitwise` through OleanEnvAuditor
  -- and live classification of public theorem axiom regimes.
  let nbOlean ← IO.FS.realPath (repoDir / ".lake/build/lib/lean/Anneal/NatBitwise.olean")
  let (_, okNB, _, tagsNB, repNB) ← runAuditorCLI leanBin runnerPath childPath sysroot
    reqDir "vn6_natbitwise_live"
    #[("Anneal.NatBitwise", #[nbOlean], #[])]
    #["Anneal.NatBitwise"] #["Anneal.NatBitwise"]
    (allowClassicalChoice := false)
    (constructiveModules := #["Anneal.NatBitwise"])
  pyCases := pyCases.push (mkPyCase "vn6_natbitwise_live" "Anneal.NatBitwise" #[nbOlean] #[] true)

  let some nbModIdx := env.getModuleIdx? `Anneal.NatBitwise
    | throwError "Anneal.NatBitwise module not loaded"
  let nbConsts := (env.header.moduleData[nbModIdx.toNat]!.constants.map (·.name)).filter (!isPrivateName ·)
  let (nbAxMap, _) ← match independentAxiomClosures env nbConsts with
    | .ok r => pure r
    | .error v => throwError s!"independentAxiomClosures failed: {v.tag}"
  let mut cFree := 0
  let mut cProp := 0
  let mut cBoth := 0
  let mut cUnexp := 0
  for n in nbConsts do
    let axs := (nbAxMap.getD n {}).toArray
    match classifyNatBitwiseAxioms axs with
    | .axiomFree => cFree := cFree + 1
    | .propextOnly => cProp := cProp + 1
    | .propextAndQuotSound => cBoth := cBoth + 1
    | .unexpected => cUnexp := cUnexp + 1
  let rMatchFree := classifyNatBitwiseAxioms (nbAxMap.getD ``Anneal.NatBitwise.lt_two_pow.match_1_1 {}).toArray == .axiomFree
  let rXorProp := classifyNatBitwiseAxioms (nbAxMap.getD ``Anneal.NatBitwise.xor_eq_bitwise {}).toArray == .propextOnly
  let rXorCommBoth := classifyNatBitwiseAxioms (nbAxMap.getD ``Anneal.NatBitwise.xor_comm {}).toArray == .propextAndQuotSound
  let hasFree : Bool := decide (cFree > 0)
  let hasProp : Bool := decide (cProp > 0)
  let hasBoth : Bool := decide (cBoth > 0)
  IO.println s!"VN6_natbitwise_1: ok={okNB} replay={repNB} tags={tagsNB}"
  IO.println s!"VN6_natbitwise_2: free={hasFree} prop={hasProp} both={hasBoth} unexp={cUnexp}"
  IO.println s!"VN6_natbitwise_3: samples=({rMatchFree},{rXorProp},{rXorCommBoth})"

  -- V-N6e: Live Lean `lean4#16831` Nat.xor [propext] parity checks.
  let lDrop := filterPrimitiveTargets #[``Nat.xor, ``Nat.add, ``Nat.xor] (NameSet.empty.insert ``Nat.add)
  let lKeep := filterPrimitiveTargets #[``Nat.xor, ``Nat.add, ``Nat.xor]
    ((NameSet.empty.insert ``Nat.add).insert ``Nat.xor)
  let lpFree := exceptOkEq (checkNatXorPropextParity `t_free #[] #[] (NameSet.empty.insert ``Nat.add) #[``Nat.xor]) .axiomFree
  let lpProp := exceptOkEq (checkNatXorPropextParity `t_prop #[``propext] #[``propext] (NameSet.empty.insert ``Nat.xor) #[``Nat.xor]) .propextOnly
  let lpBoth := exceptOkEq (checkNatXorPropextParity `t_both #[``propext, ``Quot.sound] #[``Quot.sound, ``propext] (NameSet.empty.insert ``Nat.xor)) .propextAndQuotSound
  let lpSpurious := binErrTag (checkNatXorPropextParity `t_spurious #[] #[``propext]
    (NameSet.empty.insert ``Nat.add) #[``Nat.xor])
  let lpOther := binErrTag (checkNatXorPropextParity `t_other #[] #[``Quot.sound] (NameSet.empty.insert ``Nat.add))
  IO.println s!"VN6_lean_parity_1: drop={lDrop} keep={lKeep}"
  IO.println s!"VN6_lean_parity_2: honest=({lpFree},{lpProp},{lpBoth})"
  IO.println s!"VN6_lean_parity_3: spurious={lpSpurious}"
  IO.println s!"VN6_lean_parity_4: other={lpOther}"
  return pyCases

#eval show CoreM Unit from do
  let some tmpStr ← IO.getEnv "ANNEAL_EP2_TMPDIR"
    | throwError "missing ANNEAL_EP2_TMPDIR"
  let some repoStr ← IO.getEnv "ANNEAL_EP2_REPO"
    | throwError "missing ANNEAL_EP2_REPO"
  let some sysroot ← IO.getEnv "ANNEAL_EP2_SYSROOT"
    | throwError "missing ANNEAL_EP2_SYSROOT"
  let some childPath ← IO.getEnv "ANNEAL_EP2_LEAN_PATH"
    | throwError "missing ANNEAL_EP2_LEAN_PATH"
  let leanBin := (← IO.getEnv "LEAN").getD "lean"
  let tmpDir : System.FilePath := ⟨tmpStr⟩
  let repoDir : System.FilePath := ⟨repoStr⟩
  let runnerPath := tmpDir / "RunAuditor.lean"
  let reqDir := tmpDir / "reqs"
  IO.FS.createDirAll reqDir
  let env ← getEnv
  let ctx : HarnessCtx := { tmpDir, repoDir, sysroot, childPath, leanBin, runnerPath, reqDir, env }
  let mut pyCases : Array Json := #[]
  pyCases := pyCases ++ (← runVQ1 ctx)
  pyCases := pyCases ++ (← runVM2 ctx)
  pyCases := pyCases ++ (← runVU3 ctx)
  pyCases := pyCases ++ (← runVF4 ctx)
  pyCases := pyCases ++ (← runVS5 ctx)
  pyCases := pyCases ++ (← runVN6 ctx)
  let manifest := Json.mkObj [("olean_cases", Json.arr pyCases)]
  IO.FS.writeFile (tmpDir / "py_manifest.json") manifest.compress
"##

private def runLiveAuditSuite : IO Unit := do
  let mkOut ← IO.Process.output {
    cmd := "mktemp"
    args := #["-d", "/tmp/anneal_ep2_qmu_XXXXXX"]
  }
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

    -- Compile production `trusted/audit/OleanEnvAuditor.lean` once into tmpDir.
    let buildOut ← IO.Process.output {
      cmd := leanBin
      args := #["-DwarningAsError=true", "-o", (tmpDir / "OleanEnvAuditor.olean").toString,
                "trusted/audit/OleanEnvAuditor.lean"]
    }
    if buildOut.exitCode != 0 then
      throw <| IO.userError s!"OleanEnvAuditor.lean build failed ({buildOut.exitCode}):\n{buildOut.stdout}\n{buildOut.stderr}"

    -- Write isolated CLI runner importing compiled production OleanEnvAuditor.
    IO.FS.writeFile (tmpDir / "RunAuditor.lean") "import OleanEnvAuditor\n"

    -- Write & execute the live 6-vector Lean harness.
    let harnessPath := tmpDir / "Ep2AuditHarness.lean"
    IO.FS.writeFile harnessPath harnessSource
    let runOut ← IO.Process.output {
      cmd := leanBin
      args := #[harnessPath.toString]
      env := #[
        ("LEAN_PATH", some childPath),
        ("ANNEAL_EP2_TMPDIR", some tmpDir.toString),
        ("ANNEAL_EP2_REPO", some repoDir.toString),
        ("ANNEAL_EP2_SYSROOT", some sysroot.toString),
        ("ANNEAL_EP2_LEAN_PATH", some childPath)
      ]
    }
    if runOut.exitCode != 0 then
      throw <| IO.userError s!"Ep2AuditHarness failed ({runOut.exitCode}):\n{runOut.stdout}\n{runOut.stderr}"
    for line in runOut.stdout.splitOn "\n" do
      if !line.isEmpty && !line.startsWith tmpDir.toString then
        IO.println line

    -- Execute live production `trusted/audit/check_trusted.py` checks.
    let pyScriptPath := tmpDir / "run_check_trusted_tests.py"
    IO.FS.writeFile pyScriptPath pythonAuditScript
    let pyOut ← IO.Process.output {
      cmd := "python3"
      args := #["-B", pyScriptPath.toString, repoDir.toString, (tmpDir / "py_manifest.json").toString]
    }
    if pyOut.exitCode != 0 then
      throw <| IO.userError s!"Python check_trusted harness failed ({pyOut.exitCode}):\n{pyOut.stdout}\n{pyOut.stderr}"
    for line in pyOut.stdout.splitOn "\n" do
      if !line.isEmpty then
        IO.println line
  finally
    IO.FS.removeDirAll tmpDir
  let stillExists ← tmpDir.pathExists
  IO.println s!"tmp_clean={!stillExists}"

/--
info: VQ1_forged_quot: bin=forgedQuotInfo rc=1 ok=false cat=policy
  tags=#[forgedQuotInfo, oleanBinaryInvalid]
VQ1_forged_quot_bad_kind: bin=forgedQuotInfo
VQ1_inmem_quot: nonTool=forgedQuotInfo fakePre=forgedQuotInfo
  badCanon=forgedQuotInfo isCanonLoaded=false
VQ1_alias_swap: bin=constNameAliasMismatch ok=false
  tags=#[constNameAliasMismatch, inventoryMismatch, oleanBinaryInvalid]
VQ1_dup_const: bin=constNameAliasMismatch ok=false short=constNameAliasMismatch
  tags=#[constNameAliasMismatch, inventoryMismatch, oleanBinaryInvalid]
VQ1_canonical_4_control: allOk=true nonPreludeRejected=true
VM2_expr_mdata: hash=forgedExprMData depth=forgedExprMData
  ok=false tags=#[forgedExprMData, oleanBinaryInvalid]
VM2_level_mdata: ok=false tags=#[forgedLevelMData, oleanBinaryInvalid]
  dupLp=forgedLevelMData unbLp=forgedLevelMData
VM2_name_hash: bin=forgedNameHash ok=false
  tags=#[forgedNameHash, oleanBinaryInvalid]
VM2_bad_safety: bin=malformedOleanRegion ok=false
  tags=#[malformedOleanRegion, oleanBinaryInvalid]
VM2_mpz_zeroTop: ok=false tags=#[malformedOleanRegion, oleanBinaryInvalid]
VM2_mpz_overlap: ok=false tags=#[malformedOleanRegion, oleanBinaryInvalid]
VM2_twin_child: topEq=true eq=true keyEq=true res=forgedExprMData
VM2_inmem_lp: dup=forgedLevelMData unbDecl=forgedLevelMData
  unbLvl=forgedLevelMData
VM2_dag40_linear: expr=true fresh=true lp=true fast=true
VM2_caps_1: lvl=auditFuelExhausted stx=auditFuelExhausted
VM2_caps_2: mdStx=auditFuelExhausted mdEnt=auditFuelExhausted
VM2_caps_3: name=auditFuelExhausted nameFresh=auditFuelExhausted
VM2_caps_4: constLvls=auditFuelExhausted
VM2_fuel0_1: name=auditFuelExhausted lvl=auditFuelExhausted
VM2_fuel0_2: stx=auditFuelExhausted md=auditFuelExhausted
VM2_fuel0_3: expr=auditFuelExhausted lp=auditFuelExhausted
VM2_fuel0_4: fresh=auditFuelExhausted lctx=auditFuelExhausted
VU3_lone_surrogate: bin=invalidUtf8Literal rc=1 ok=false cat=policy
  tags=#[invalidUtf8Literal, oleanBinaryInvalid]
VU3_trunc_3byte_e282: bin=invalidUtf8Literal rc=1 ok=false cat=policy
  tags=#[invalidUtf8Literal, oleanBinaryInvalid]
VU3_overlong_c0af: bin=invalidUtf8Literal rc=1 ok=false cat=policy
  tags=#[invalidUtf8Literal, oleanBinaryInvalid]
VU3_invalid_lead_ff: bin=invalidUtf8Literal rc=1 ok=false cat=policy
  tags=#[invalidUtf8Literal, oleanBinaryInvalid]
VU3_stray_cont_80: bin=invalidUtf8Literal rc=1 ok=false cat=policy
  tags=#[invalidUtf8Literal, oleanBinaryInvalid]
VU3_embedded_nul: bin=invalidUtf8Literal rc=1 ok=false cat=policy
  tags=#[invalidUtf8Literal, oleanBinaryInvalid]
VU3_mlength_mismatch: bin=invalidUtf8Literal rc=1 ok=false cat=policy
  tags=#[invalidUtf8Literal, oleanBinaryInvalid]
VU3_name_str_surrogate: bin=invalidUtf8Literal rc=1 ok=false cat=policy
  tags=#[invalidUtf8Literal, oleanBinaryInvalid]
VU3_mdata_surr: hon=OK bin=invalidUtf8Literal rc=1 ok=false cat=policy
  tags=#[invalidUtf8Literal, oleanBinaryInvalid]
VU3_tag245_entries: bin=malformedOleanRegion rc=1 ok=false cat=policy
  tags=#[malformedOleanRegion, oleanBinaryInvalid]
VU3_direct_utf8_mdata: pos=true allNeg=true richMdOk=true
VF4_live_VF4Decl: rc=1 ok=false cat=policy tags=#[kernelFreshCollision]
VF4_live_VF4Binder: rc=1 ok=false cat=policy tags=#[kernelFreshCollision]
VF4_live_VF4Level: rc=1 ok=false cat=policy tags=#[kernelFreshCollision]
VF4_empty_lctx_1: query=kernelFreshCollision isDefEq=kernelFreshCollision
VF4_empty_lctx_2: check=kernelFreshCollision whnf=kernelFreshCollision
VF4_pos_1: lp=kernelFreshCollision lm=kernelFreshCollision
VF4_pos_2: bind=kernelFreshCollision fvar=kernelFreshCollision
VF4_pos_3: const=kernelFreshCollision proj=kernelFreshCollision
VF4_pos_4: scanLP=true scanLM=true
VF4_bad_1: undFVar=undeclaredFVar/undeclaredFVar
VF4_bad_2: bvar=malformedKernelQuery mvar=malformedKernelQuery
VF4_bad_3: alias=malformedLocalContext idx=malformedLocalContext
VF4_bad_4: nonTele=malformedLocalContext selfLet=malformedLocalContext
VF4_bad_5: badAux=malformedLocalContext
VF4_honest_control: lctx=true check=true isDefEq=true whnf=true
VS5_export_attr: ok=false tags=#[compilerOverrideAttribute, forbiddenExportAttr]
VS5_unannotated_main: ok=false tags=#[forbiddenExportAttr]
VS5_honest_module: rc=0 ok=true replay=true tags=#[]
VM2_forward_layer_ptr: ok=false tags=#[malformedOleanRegion, oleanBinaryInvalid]
VS5_ir_exportAttr: ok=false
  tags=#[compilerOverrideAttribute, forbiddenExportAttr]
VS5_ir_nonempty_consts: ok=false tags=#[forgedIrDecl, oleanBinaryInvalid]
VS5_ir_foreign_extra: ok=false
  tags=#[environmentLoadFailed, forgedIrDecl, shadowedConstant]
VS5_ir_dup_extra: ok=false tags=#[forgedIrDecl, shadowedConstant]
VS5_ir_dup_decl: ok=false tags=#[environmentLoadFailed, forgedIrDecl]
VS5_ir_foreign_decl: ok=false
  tags=#[environmentLoadFailed, forgedIrDecl, shadowedConstant]
VN6_ext_1: hon=true/true zero=false #[forgedExportedAxioms]
VN6_ext_2: swap=false #[forgedExportedAxioms] modHon=true/true
VN6_ext_3: modDel=false #[forgedExportedAxioms]
VN6_ext_4: modOm=false #[forgedExportedAxioms]
VN6_natbitwise_1: ok=true replay=true tags=#[]
VN6_natbitwise_2: free=true prop=true both=true unexp=0
VN6_natbitwise_3: samples=(true,true,true)
VN6_lean_parity_1: drop=#[Nat.add] keep=#[Nat.xor, Nat.add]
VN6_lean_parity_2: honest=(true,true,true)
VN6_lean_parity_3: spurious=nanodaNatXorPropextMismatch
VN6_lean_parity_4: other=forgedExportedAxioms
PY_tags: exact=True pos=True neg=False
PY_tags_extracted: ['forgedQuotInfo', 'invalidUtf8Literal']
PY_filter_targets: drop=['Nat.add'] keep=['Nat.xor', 'Nat.add']
PY_classify_1: free=axiom_free prop=propext_only
PY_classify_2: both=propext_and_quot_sound unexp=unexpected
PY_parity_honest_1: free=axiom_free/[]
PY_parity_honest_2: prop=propext_only/['Nat.xor']
PY_parity_honest_3: both=propext_and_quot_sound/True
PY_parity_spurious: rc=1 ['nanodaNatXorPropextMismatch']
PY_parity_other: rc=1 ['forgedExportedAxioms']
PY_bin_vm2_mpz_zerotop: ok=false rc=1
  tags=['malformedOleanRegion', 'oleanBinaryInvalid']
PY_bin_vm2_mpz_overlap: ok=false rc=1
  tags=['malformedOleanRegion', 'oleanBinaryInvalid']
PY_bin_vu3_honest_control: ok=true
PY_bin_vu3_lone_surrogate: ok=false rc=1
  tags=['invalidUtf8Literal', 'oleanBinaryInvalid']
PY_bin_vu3_trunc_3byte_e282: ok=false rc=1
  tags=['invalidUtf8Literal', 'oleanBinaryInvalid']
PY_bin_vu3_overlong_c0af: ok=false rc=1
  tags=['invalidUtf8Literal', 'oleanBinaryInvalid']
PY_bin_vu3_invalid_lead_ff: ok=false rc=1
  tags=['invalidUtf8Literal', 'oleanBinaryInvalid']
PY_bin_vu3_stray_cont_80: ok=false rc=1
  tags=['invalidUtf8Literal', 'oleanBinaryInvalid']
PY_bin_vu3_embedded_nul: ok=false rc=1
  tags=['invalidUtf8Literal', 'oleanBinaryInvalid']
PY_bin_vu3_mlength_mismatch: ok=false rc=1
  tags=['invalidUtf8Literal', 'oleanBinaryInvalid']
PY_bin_vu3_name_str_surrogate: ok=false rc=1
  tags=['invalidUtf8Literal', 'oleanBinaryInvalid']
PY_bin_vu3_mdata_honest: ok=true
PY_bin_vu3_mdata_ofsyntax: ok=false rc=1
  tags=['invalidUtf8Literal', 'oleanBinaryInvalid']
PY_bin_vu3_tag245_entries: ok=false rc=1
  tags=['malformedOleanRegion', 'oleanBinaryInvalid']
PY_bin_vs5_mod_clean: ok=true
PY_bin_vm2_fwd_ptr: ok=false rc=1
  tags=['malformedOleanRegion', 'oleanBinaryInvalid']
PY_bin_vn6_natbitwise_live: ok=true
tmp_clean=true
-/
#guard_msgs in
#eval runLiveAuditSuite

end Anneal.OleanQuotMdataUtf8AuditTests
