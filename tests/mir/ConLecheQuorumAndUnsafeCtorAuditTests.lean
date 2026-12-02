-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Lean

/-!
# Kernel-replay guards of `OleanEnvAuditor` and the checker quorum

Run from the repository root. Everything here drives the production tools:
`trusted/audit/OleanEnvAuditor.lean` is compiled once and then run as a fresh
process per audit, and `trusted/audit/quorum_validator.py` runs its own
self-test. There is no second implementation of either in this file.

1. Honest modules are compiled with the pinned `lean` and must be accepted with
   a kernel replay: single, mutual, nested, mutual-and-nested and indexed
   inductive types, an inductive type whose name carries macro scopes, and a
   well-founded definition with its `_unsafe_rec` companion.
2. Copies of those compiled modules are then rewritten with
   `Lean.saveModuleData`, which no kernel ever sees, and must be rejected:
   * lean4#16894: an unsafe constructor or recursor (or a `partial` definition
     standing in for a recursor) of a safe inductive type, which the kernel
     replay skips;
   * a `.quotInfo` constant `Ep1FakeQuot : False`, which the kernel replay
     treats as the argument-less quotient declaration, alone and under an
     honestly compiled module that proves `False` from it;
   * forged `InductiveVal` metadata (`numParams`/`numIndices`, `isRec`,
     `numNested`), which the kernel replay never compares;
   * a forged proof in the copy of a theorem that `finalizeImport` serves when
     two modules store the same theorem, under an ordinary and under a reserved
     name, while two valid but different proofs stay accepted;
   * forged `all` lists of a definition and of a theorem.
3. lean4#16911: failed imports cost the caller nothing, because every audit is
   its own process.
-/

namespace Anneal.ConLecheQuorumAndUnsafeCtorAuditTests

open Lean

/-! ## Fixture modules -/

private def singleSrc : String := "prelude
import Init
inductive Ep1Color where
  | red | green | blue
inductive Ep1Tree where
  | leaf
  | node (l r : Ep1Tree)
structure Ep1Pt where
  x : Nat
  y : Nat
def ep1Double (n : Nat) : Nat := n + n
theorem ep1Double_zero : ep1Double 0 = 0 := rfl
"

private def mutualSrc : String := "prelude
import Init
mutual
inductive Ep1Even where
  | zero
  | succ (o : Ep1Odd)
inductive Ep1Odd where
  | succ (e : Ep1Even)
end
"

private def nestedSrc : String := "prelude
import Init
inductive Ep1Rose where
  | node (kids : List Ep1Rose)
"

private def mutualNestedSrc : String := "prelude
import Init
mutual
inductive Ep1Term where
  | var (n : Nat)
  | app (head : Ep1Head) (args : List Ep1Term)
inductive Ep1Head where
  | const (n : Nat)
  | lam (body : Ep1Term)
end
"

private def indexedSrc : String := "prelude
import Init
mutual
inductive Ep1QB : Bool → Type where
  | mk : Ep1QA true → Ep1QB true
inductive Ep1QA : Bool → Type where
  | nil : Ep1QA false
  | cons : Ep1QB true → Ep1QA true
end
inductive Ep1Vec (α : Type) : Nat → Type where
  | nil : Ep1Vec α 0
  | cons : α → Ep1Vec α n → Ep1Vec α (n + 1)
"

/-- Builds `Ep1Hygienic.olean` through the real Lean kernel (`addDeclCore`) with
a genuine macro-scoped hygienic nested inductive
(``Lean.addMacroScope `Ep1Hygienic `Ep1HygType 1``), so
``indName ++ `rec != Name.str indName "rec"`` and
``indName ++ `rec_1 != Name.str indName "rec_1"``, without emitting a
`Lean.Syntax`-referencing macro expander into the audited module. -/
private def buildHygienicModule (leanBin sysroot : String) (tmp clean : System.FilePath) : IO Unit := do
  IO.FS.createDirAll clean
  let script := tmp / "BuildEp1Hygienic.lean"
  let outPath := clean / "Ep1Hygienic.olean"
  let code : String :=
    "import Lean\n" ++
    "open Lean\n" ++
    "def main (args : List String) : IO Unit := do\n" ++
    "  let [sysroot, outPath] := args | throw <| IO.userError \"usage\"\n" ++
    "  searchPathRef.set [System.FilePath.mk sysroot / \"lib\" / \"lean\"]\n" ++
    "  let env ← importModules #[{ module := `Init }] {} (trustLevel := 0) (plugins := #[])\n" ++
    "    (loadExts := false) (level := .private)\n" ++
    "  let indName := Lean.addMacroScope `Ep1Hygienic `Ep1HygType 1\n" ++
    "  let ctorMk := Name.str indName \"mk\"\n" ++
    "  let ctorNode := Name.str indName \"node\"\n" ++
    "  if indName ++ `rec == Name.str indName \"rec\" || indName ++ `rec_1 == Name.str indName \"rec_1\" then\n" ++
    "    throw <| IO.userError \"fixture drift: expected hygienic macro-scoped inductive name\"\n" ++
    "  let listTy := mkApp (mkConst ``List [Level.zero]) (mkConst indName)\n" ++
    "  let decl := Declaration.inductDecl [] 0 [{\n" ++
    "    name := indName\n" ++
    "    type := mkSort Level.one\n" ++
    "    ctors := [\n" ++
    "      { name := ctorMk, type := mkConst indName },\n" ++
    "      { name := ctorNode, type := mkForall `kids .default listTy (mkConst indName) }\n" ++
    "    ]\n" ++
    "  }] false\n" ++
    "  let kenv ← match env.toKernelEnv.addDeclCore 0 0 decl none with\n" ++
    "    | .ok e => pure e\n" ++
    "    | .error _ => throw <| IO.userError \"kernel rejected hygienic inductive\"\n" ++
    "  let constants := kenv.constants.foldStage2 (fun cs _ c => cs.push c) #[]\n" ++
    "  if !constants.any (·.name == indName) ||\n" ++
    "     !constants.any (·.name == Name.str indName \"rec\") ||\n" ++
    "     !constants.any (·.name == Name.str indName \"rec_1\") then\n" ++
    "    throw <| IO.userError \"expected hygienic inductive and its primary/auxiliary recursors\"\n" ++
    "  let modData : ModuleData := {\n" ++
    "    isModule := false\n" ++
    "    imports := #[{ module := `Init }]\n" ++
    "    constNames := constants.map (·.name)\n" ++
    "    constants := constants\n" ++
    "    extraConstNames := #[]\n" ++
    "    entries := #[]\n" ++
    "  }\n" ++
    "  saveModuleData (System.FilePath.mk outPath) `Ep1Hygienic modData\n"
  IO.FS.writeFile script code
  let out ← IO.Process.output {
    cmd := leanBin
    args := #["--run", script.toString, sysroot, outPath.toString] }
  if out.exitCode != 0 then
    throw <| IO.userError s!"BuildEp1Hygienic failed:\n{out.stdout}\n{out.stderr}"

private def letAndReducibleIndSrc : String := "prelude
import Init
abbrev ep1ConstNat (_ : Type) : Type := Nat
inductive Ep1NonRecMention : Type where
  | mk : ep1ConstNat Ep1NonRecMention → Ep1NonRecMention
inductive Ep1LetRec : Type where
  | base
  | step (x : let T := Ep1LetRec; T) : Ep1LetRec
"

/-- Mixed `.defnInfo` / `.thmInfo` mutual block (`def` + `Prop`-valued
`instance` sharing `all`). Both declarations are marked `noncomputable` so Lean
skips `addAndCompilePartialRec` (which only checks
`!kind.isTheorem && !isNoncomputable`, not `isProp`, and would otherwise emit an
`_unsafe_rec` companion whose parent `ep1MutInst` is a `.thmInfo` rather than a
`.defnInfo`). -/
private def mutualDefInstSrc : String := "prelude
import Init
class Ep1P (n : Nat) : Prop where
  val : True
set_option warn.classDefReducibility false
mutual
noncomputable def ep1MutDef (n : Nat) : Ep1P n :=
  match n with
  | 0 => Ep1P.mk True.intro
  | k + 1 => Ep1P.mk (ep1MutInst k).val
noncomputable instance ep1MutInst (n : Nat) : Ep1P n :=
  match n with
  | 0 => Ep1P.mk True.intro
  | k + 1 => Ep1P.mk (ep1MutDef k).val
end
"

/-- Verifies that `Ep1MutualDefInst.olean` genuinely carries a mixed
`.defnInfo`/`.thmInfo` mutual `all` block with no `_unsafe_rec` companions (so
`clean_mutual_def_inst` is not vacuous). -/
private def assertMixedMutualBlock (path : System.FilePath) : IO Unit := do
  let (data, _) ← readModuleData path
  let mut defAll? : Option (List Name) := none
  let mut thmAll? : Option (List Name) := none
  for ci in data.constants do
    if (match ci.name with | .str _ "_unsafe_rec" => true | _ => false) then
      throw <| IO.userError s!"fixture drift: unexpected _unsafe_rec companion {ci.name} in Ep1MutualDefInst"
    match ci with
    | .defnInfo v => if v.name == `ep1MutDef then defAll? := some v.all
    | .thmInfo v => if v.name == `ep1MutInst then thmAll? := some v.all
    | _ => pure ()
  match defAll?, thmAll? with
  | some da, some ta =>
    unless da == ta && da.length == 2 && da.contains `ep1MutDef && da.contains `ep1MutInst do
      throw <| IO.userError s!"fixture drift: unexpected Ep1MutualDefInst all lists ({da}, {ta})"
  | _, _ =>
    throw <| IO.userError "fixture drift: Ep1MutualDefInst missing mixed defnInfo/thmInfo mutual block"

private def circASrc : String := "prelude
import Init
theorem ep1CircT : (0 : Nat) = 0 := rfl
theorem ep1CircHelper : (0 : Nat) = 0 := ep1CircT
"

private def circBSrc : String := "prelude
import Init
theorem ep1CircT : (0 : Nat) = 0 := id rfl
"

private def circCSrc : String := "prelude
import Init
theorem ep1CircBase : (0 : Nat) = 0 := rfl
theorem ep1CircUser : (0 : Nat) = 0 := ep1CircBase
"

private def circDSrc : String := "prelude
import Init
theorem ep1CircBase : (0 : Nat) = 0 := id rfl
"

private def triASrc : String := "prelude
import Init
theorem ep1TriX : (0 : Nat) = 0 := rfl
theorem ep1TriY : (0 : Nat) = 0 := rfl
"

private def triBSrc : String := "prelude
import Init
theorem ep1TriX : (0 : Nat) = 0 := id rfl
"

private def triCSrc : String := "prelude
import Init
theorem ep1TriY : (0 : Nat) = 0 := id rfl
"

private def triMidSrc : String := "prelude
import Init
theorem ep1TriX : (0 : Nat) = 0 := id rfl
theorem ep1TriY : (0 : Nat) = 0 := id rfl
"

private def triTailSrc : String := "prelude
import Init
theorem ep1TriX : (0 : Nat) = 0 := id rfl
theorem ep1TriY : (0 : Nat) = 0 := id rfl
"

private def locModSrc : String := "prelude
import Init
axiom ep1LocalAx : False
theorem ep1LocT : False := ep1LocalAx
theorem ep1LocHelper : False := ep1LocT
"

private def strictClaimSrc : String := "prelude
import Init
import Ep1LocMod
theorem ep1ClaimFalse : False := ep1LocT
"

private def wfSrc : String := "prelude
import Init
def ep1Ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ep1Ack m 1
  | m + 1, n + 1 => ep1Ack m (ep1Ack (m + 1) n)
termination_by m n => (m, n)
"

private def dupASrc : String := "prelude
import Init
theorem ep1Dup : (0 : Nat) = 0 := rfl
"

private def dupBSrc : String := "prelude
import Init
theorem ep1Dup : (0 : Nat) = 0 := id rfl
"

private def fnSrc : String := "prelude
import Init
def ep1F : Nat → Nat
  | 0 => 0
  | n + 1 => n
"

/-- Using `ep1F.eq_1` realizes that reserved theorem in the importing module. -/
private def useSrc (theoremName : String) : String :=
  "prelude\nimport Init\nimport Ep1Fn\ntheorem " ++ theoremName ++ " : ep1F 0 = 0 := ep1F.eq_1\n"

private def quotBaseSrc : String := "prelude
import Init
def ep1QuotCarrier : Nat := 0
"

/-- Compiled honestly against the forged `Ep1QuotBase`: the compiler's kernel
trusts imports. -/
private def quotUserSrc : String := "prelude
import Init
import Ep1QuotBase
theorem ep1QuotFalse : False := Ep1FakeQuot
"

/-! ## Forgeries: edits of stored declarations that bypass the kernel -/

private def unsafeCtor : ConstantInfo → Option ConstantInfo
  | .ctorInfo v => some (.ctorInfo { v with isUnsafe := true })
  | _ => none

private def unsafeRecursor : ConstantInfo → Option ConstantInfo
  | .recInfo v => some (.recInfo { v with isUnsafe := true })
  | _ => none

/-- A `partial` definition under the recursor's name and type: the replay skips
it as well. -/
private def partialRecursor : ConstantInfo → Option ConstantInfo
  | .recInfo v => some (.defnInfo {
      name := v.name
      levelParams := v.levelParams
      type := v.type
      value := mkConst v.name (v.levelParams.map mkLevelParam)
      hints := .opaque
      safety := .partial
      all := [v.name] })
  | _ => none

/-- An index re-labelled as a parameter. -/
private def indexAsParam : ConstantInfo → Option ConstantInfo
  | .inductInfo v =>
    some (.inductInfo { v with numParams := v.numParams + 1, numIndices := v.numIndices - 1 })
  | _ => none

private def notRecursive : ConstantInfo → Option ConstantInfo
  | .inductInfo v => some (.inductInfo { v with isRec := false })
  | _ => none

private def notNested : ConstantInfo → Option ConstantInfo
  | .inductInfo v => some (.inductInfo { v with numNested := 0 })
  | _ => none

private def forgedReflexive : ConstantInfo → Option ConstantInfo
  | .inductInfo v => some (.inductInfo { v with isReflexive := true })
  | _ => none

private def forgedCtorNumFields : ConstantInfo → Option ConstantInfo
  | .ctorInfo v => some (.ctorInfo { v with numFields := v.numFields + 1 })
  | _ => none

private def forgedRecK : ConstantInfo → Option ConstantInfo
  | .recInfo v => some (.recInfo { v with k := true })
  | _ => none

/-- An ill-typed proof: `True.intro` proves none of the fixture theorems. -/
private def forgedProof : ConstantInfo → Option ConstantInfo
  | .thmInfo v => some (.thmInfo { v with value := mkConst ``True.intro })
  | _ => none

/-- Another valid proof of the same statement: `(fun h => h) proof`. -/
private def otherProof : ConstantInfo → Option ConstantInfo
  | .thmInfo v =>
    some (.thmInfo { v with value := mkApp (.lam `h v.type (.bvar 0) .default) v.value })
  | _ => none

private def ghostPeer : ConstantInfo → Option ConstantInfo
  | .defnInfo v => some (.defnInfo { v with all := [v.name, `ep1GhostPeer] })
  | _ => none

private def emptyAll : ConstantInfo → Option ConstantInfo
  | .thmInfo v => some (.thmInfo { v with all := [] })
  | _ => none

private def fakeQuot : ConstantInfo :=
  .quotInfo { name := `Ep1FakeQuot, levelParams := [], type := mkConst ``False, kind := .type }

/-- Forged constructor claiming a toolchain inductive (`Nat`) as its parent. -/
private def fakeNatCtor : ConstantInfo :=
  .ctorInfo {
    name := `Ep1FakeNatCtor
    levelParams := []
    type := mkConst ``Nat
    induct := ``Nat
    cidx := 2
    numParams := 0
    numFields := 0
    isUnsafe := false }

/-- Forged recursor claiming a toolchain inductive (`Nat`) as its inductive
block. -/
private def fakeNatRec : ConstantInfo :=
  .recInfo {
    name := `Ep1FakeNatRec
    levelParams := [`u]
    type := mkConst ``Nat
    all := [``Nat]
    numParams := 0
    numIndices := 0
    numMotives := 1
    numMinors := 0
    rules := []
    k := false
    isUnsafe := false }

/-- Forges a theorem's proof body to refer to `helperName` (used for 2-hop
circularity tests). -/
private def proofToConst (helperName : Name) : ConstantInfo → Option ConstantInfo
  | .thmInfo v => some (.thmInfo { v with value := mkConst helperName })
  | _ => none

/-- Forged duplicate of `ep1LocT : False` proving it via `ep1LocHelper` to
create a 2-hop cycle that hides `ep1LocalAx` from `env.find? ep1LocT`. -/
private def forgedLocT : ConstantInfo :=
  .thmInfo {
    name := `ep1LocT
    levelParams := []
    type := mkConst ``False
    value := mkConst `ep1LocHelper
    all := [`ep1LocT] }

/-- Forged `.thmInfo` matching `Init.Core.propext`'s exact statement, so
`finalizeImport`'s `subsumesInfo` lets it replace the toolchain axiom in the
loaded environment. -/
private def forgedPropext : ConstantInfo :=
  let prop := mkSort Level.zero
  let ty :=
    mkForall `a .implicit prop <|
      mkForall `b .implicit prop <|
        mkForall `_ .default (mkApp2 (mkConst ``Iff []) (.bvar 1) (.bvar 0)) <|
          mkApp3 (mkConst ``Eq [Level.one]) prop (.bvar 2) (.bvar 1)
  .thmInfo {
    name := ``propext
    levelParams := []
    type := ty
    value := mkConst ``True.intro
    all := [``propext] }

/-- Writes a copy of the compiled module `src` in which `forge` rewrote the
declaration `target` and `extra` was appended. The copy goes through
`Lean.saveModuleData`, never through a kernel. -/
private def forgeModule (src dst : System.FilePath) (moduleName : String) (target : Name)
    (forge : ConstantInfo → Option ConstantInfo) (extra : Array ConstantInfo) : IO Unit := do
  let (data, _) ← readModuleData src
  let mut hit := false
  let mut constants : Array ConstantInfo := #[]
  for ci in data.constants do
    match (if ci.name == target then forge ci else none) with
    | some forged =>
      constants := constants.push forged
      hit := true
    | none => constants := constants.push ci
  unless hit || !extra.isEmpty do
    throw <| IO.userError s!"fixture drift: {moduleName} stores no forgeable declaration {target}"
  constants := constants ++ extra
  let forged : ModuleData :=
    { data with constants := constants, constNames := constants.map (·.name) }
  if let some dir := dst.parent then IO.FS.createDirAll dir
  saveModuleData dst moduleName.toName forged

/-- Forges `<clean>/<moduleName>.olean` into its own directory
`<tmp>/forged/<label>/`, which is returned. -/
private def forgeInto (tmp clean : System.FilePath) (label moduleName : String) (target : Name)
    (forge : ConstantInfo → Option ConstantInfo) (extra : Array ConstantInfo := #[]) :
    IO System.FilePath := do
  let dir := tmp / "forged" / label
  forgeModule (clean / s!"{moduleName}.olean") (dir / s!"{moduleName}.olean") moduleName target
    forge extra
  return dir

/-! ## Driving the production auditor -/

private structure Harness where
  leanBin : String
  sysroot : String
  tmp : System.FilePath
  /-- The file handed to `lean --run`: a one-line importer of the compiled
  auditor. -/
  entry : String
  leanPath : String

private structure Outcome where
  exitCode : UInt32
  ok : Bool
  policy : Bool
  replay : Bool
  message : String
  panicked : Bool

private def hasSub (s pattern : String) : Bool :=
  (s.splitOn pattern).length > 1

private def partsJson (dir : System.FilePath) (moduleName : String) : IO Json := do
  let mut olean : Array Json := #[]
  for ext in #["olean", "olean.server", "olean.private"] do
    let p := dir / s!"{moduleName}.{ext}"
    if ← p.pathExists then olean := olean.push (toJson p.toString)
  let mut ir : Array Json := #[]
  for ext in #["ir.sig", "ir"] do
    let p := dir / s!"{moduleName}.{ext}"
    if ← p.pathExists then ir := ir.push (toJson p.toString)
  return Json.arr #[Json.arr olean, Json.arr ir]

private def compileModule (leanBin : String) (dir : System.FilePath) (moduleName src : String) :
    IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / s!"{moduleName}.lean") src
  let out ← IO.Process.output {
    cmd := leanBin
    args := #["-R", dir.toString, "-o", (dir / s!"{moduleName}.olean").toString,
              (dir / s!"{moduleName}.lean").toString]
    env := #[("LEAN_PATH", some dir.toString)] }
  if out.exitCode != 0 then
    throw <| IO.userError s!"fixture module {moduleName} failed to compile:\n{out.stdout}\n{out.stderr}"

/-- One audit in one fresh process (the auditor is one-shot by design,
lean4#16911). `modules` are `(module, directory of its artifacts)` in root
order. -/
private def runAudit (h : Harness) (label : String) (modules : Array (String × System.FilePath))
    (localAxiomModules : Array String := #[]) : IO Outcome := do
  let requestPath := h.tmp / s!"{label}.request.json"
  let resultPath := h.tmp / s!"{label}.result.json"
  let mut artifacts : Array Json := #[]
  for (moduleName, dir) in modules do
    artifacts := artifacts.push (Json.arr #[toJson moduleName, ← partsJson dir moduleName])
  let names : Array String := modules.map (·.1)
  let axioms : Array (Array String) := #[
    #["propext", "Init.Core"], #["Quot.sound", "Init.Prelude"], #["Classical.choice", "Init.Prelude"]]
  let request := Json.mkObj [
    ("mode", toJson "olean-audit"),
    ("sysroot", toJson h.sysroot),
    ("artifacts", Json.arr artifacts),
    ("roots", toJson names),
    ("modules", toJson names),
    ("localAxiomModules", toJson localAxiomModules),
    ("axioms", toJson axioms),
    ("scope", toJson label),
    ("maxReportedViolations", toJson (200 : Nat))]
  IO.FS.writeFile requestPath request.compress
  let out ← IO.Process.output {
    cmd := h.leanBin
    args := #["--run", h.entry, requestPath.toString, resultPath.toString]
    env := #[("LEAN_PATH", some h.leanPath)] }
  let text ← try IO.FS.readFile resultPath catch _ => pure ""
  let json := (Json.parse text).toOption.getD Json.null
  let replay := match json.getObjVal? "result" with
    | .ok result => (result.getObjValAs? Bool "replay").toOption.getD false
    | .error _ => false
  return {
    exitCode := out.exitCode
    ok := (json.getObjValAs? Bool "ok").toOption.getD false
    policy := (json.getObjValAs? String "category").toOption.getD "" == "policy"
    replay := replay
    message := (json.getObjValAs? String "message").toOption.getD ""
    panicked := hasSub out.stderr "PANIC" || hasSub out.stdout "PANIC" }

/-- The first lines of a verdict, shown only when an expectation fails. -/
private def excerpt (o : Outcome) : String :=
  s!" exit={o.exitCode} message={(o.message.take 800).toString}"

private def acceptLine (label : String) (o : Outcome) : String :=
  s!"{label}: ok={o.ok} replay={o.replay}" ++ (if o.ok && o.replay then "" else excerpt o)

/-- A rejection must be a policy verdict (exit 1, no panic) that reports every
tag in `tags`. -/
private def rejectLine (label : String) (tags : List String) (o : Outcome) : String :=
  let clean := o.exitCode == 1 && o.policy && !o.panicked
  let reported (tag : String) : Bool := hasSub o.message (tag ++ "=")
  let found := tags.map fun tag => s!"{tag}={reported tag}"
  let expected := !o.ok && clean && tags.all reported
  s!"{label}: ok={o.ok} clean={clean} " ++ " ".intercalate found ++
    (if expected then "" else excerpt o)

private structure Scenario where
  label : String
  modules : Array (String × System.FilePath)
  /-- `none`: must be accepted with a replay; `some tags`: must be rejected with
  these tags. -/
  rejectTags : Option (List String)
  localAxiomModules : Array String := #[]

private def mkScenario (label : String) (modules : Array (String × System.FilePath))
    (rejectTags : Option (List String)) (localAxiomModules : Array String := #[]) : Scenario :=
  { label, modules, rejectTags, localAxiomModules }

private def Scenario.run (h : Harness) (s : Scenario) : IO String := do
  let o ← runAudit h s.label s.modules s.localAxiomModules
  return match s.rejectTags with
    | none => acceptLine s.label o
    | some tags => rejectLine s.label tags o

/-- Runs `jobs` at most `width` at a time, each on its own thread; results keep
their order. -/
private def inParallel {α : Type} (width : Nat) (jobs : Array (IO α)) : IO (Array α) := do
  let mut results : Array α := #[]
  for batch in [0:(jobs.size + width - 1) / width] do
    let mut tasks : Array (Task (Except IO.Error α)) := #[]
    for job in jobs.extract (batch * width) ((batch + 1) * width) do
      tasks := tasks.push (← IO.asTask (prio := .dedicated) job)
    for task in tasks do
      results := results.push (← IO.ofExcept task.get)
  return results

/-- Resident set size of this process in KiB (`0` where `/proc` is
unavailable). -/
private def residentKiB : IO Nat := do
  let text ← try IO.FS.readFile "/proc/self/status" catch _ => pure ""
  match (text.splitOn "\n").filter (·.startsWith "VmRSS:") with
  | line :: _ =>
    return line.foldl (fun acc c => if c.isDigit then acc * 10 + (c.toNat - '0'.toNat) else acc) 0
  | [] => return 0

private def runSuite : IO Unit := do
  let pid ← IO.Process.getPID
  let nanos ← IO.monoNanosNow
  let scratch : System.FilePath := s!"/tmp/anneal_ep1_quorum_tests_{pid}_{nanos}"
  IO.FS.createDirAll scratch
  try
    let tmp ← IO.FS.realPath scratch
    let leanBin := (← IO.getEnv "LEAN").getD "lean"
    let prefixOut ← IO.Process.output { cmd := leanBin, args := #["--print-prefix"] }
    if prefixOut.exitCode != 0 then
      throw <| IO.userError s!"lean --print-prefix failed: {prefixOut.stderr}"
    let sysroot ← IO.FS.realPath prefixOut.stdout.trimAscii.toString

    -- The production auditor, compiled once; `AuditEntry.lean` only imports it,
    -- so that `lean --run` executes the auditor's own `main` without
    -- elaborating it again.
    let auditorDir := tmp / "auditor"
    IO.FS.createDirAll auditorDir
    let build ← IO.Process.output {
      cmd := leanBin
      args := #["-DwarningAsError=true", "-o", (auditorDir / "OleanEnvAuditor.olean").toString,
                "trusted/audit/OleanEnvAuditor.lean"] }
    if build.exitCode != 0 then
      throw <| IO.userError s!"OleanEnvAuditor.lean failed to compile:\n{build.stdout}\n{build.stderr}"
    IO.println "auditor_build: ok=true"
    let entry := auditorDir / "AuditEntry.lean"
    IO.FS.writeFile entry "import OleanEnvAuditor\n"
    -- An empty request makes the auditor write a policy verdict at once. Should
    -- `--run` not reach the imported `main`, every audit falls back to running
    -- the source file itself.
    let probeRequest := tmp / "probe.request.json"
    let probeResult := tmp / "probe.result.json"
    IO.FS.writeFile probeRequest "{}"
    let _ ← IO.Process.output {
      cmd := leanBin
      args := #["--run", entry.toString, probeRequest.toString, probeResult.toString]
      env := #[("LEAN_PATH", some auditorDir.toString)] }
    let precompiled ← probeResult.pathExists
    let h : Harness := {
      leanBin := leanBin
      sysroot := sysroot.toString
      tmp := tmp
      entry := if precompiled then entry.toString else "trusted/audit/OleanEnvAuditor.lean"
      leanPath := auditorDir.toString }

    -- Honest fixture modules.
    let clean := tmp / "clean"
    for (moduleName, src) in #[
        ("Ep1Single", singleSrc), ("Ep1Mutual", mutualSrc), ("Ep1Nested", nestedSrc),
        ("Ep1MutualNested", mutualNestedSrc), ("Ep1Indexed", indexedSrc),
        ("Ep1LetAndReducible", letAndReducibleIndSrc), ("Ep1MutualDefInst", mutualDefInstSrc),
        ("Ep1Wf", wfSrc), ("Ep1DupA", dupASrc), ("Ep1DupB", dupBSrc),
        ("Ep1CircA", circASrc), ("Ep1CircB", circBSrc),
        ("Ep1CircC", circCSrc), ("Ep1CircD", circDSrc),
        ("Ep1TriA", triASrc), ("Ep1TriB", triBSrc), ("Ep1TriC", triCSrc),
        ("Ep1TriMid", triMidSrc), ("Ep1TriTail", triTailSrc),
        ("Ep1LocMod", locModSrc), ("Ep1StrictClaim", strictClaimSrc),
        ("Ep1Fn", fnSrc), ("Ep1UseA", useSrc "ep1UseA"), ("Ep1UseB", useSrc "ep1UseB"),
        ("Ep1QuotBase", quotBaseSrc)] do
      compileModule leanBin clean moduleName src
    assertMixedMutualBlock (clean / "Ep1MutualDefInst.olean")
    buildHygienicModule leanBin sysroot.toString tmp clean

    -- Forged copies, one directory per forgery.
    let unsafeCtorDir ← forgeInto tmp clean "unsafe_ctor" "Ep1Single" `Ep1Tree.leaf unsafeCtor
    let unsafeRecDir ← forgeInto tmp clean "unsafe_rec" "Ep1Mutual" `Ep1Odd.rec unsafeRecursor
    let unsafeAuxRecDir ←
      forgeInto tmp clean "unsafe_aux_rec" "Ep1Nested" `Ep1Rose.rec_1 unsafeRecursor
    let partialRecDir ←
      forgeInto tmp clean "partial_rec" "Ep1MutualNested" `Ep1Term.rec_1 partialRecursor
    let quotDir ← forgeInto tmp clean "quot" "Ep1Single" .anonymous (fun _ => none) #[fakeQuot]
    let quotDagDir ←
      forgeInto tmp clean "quot_dag" "Ep1QuotBase" .anonymous (fun _ => none) #[fakeQuot]
    compileModule leanBin quotDagDir "Ep1QuotUser" quotUserSrc
    let indexAsParamDir ← forgeInto tmp clean "index_as_param" "Ep1Indexed" `Ep1QB indexAsParam
    let notRecDir ← forgeInto tmp clean "not_rec" "Ep1Single" `Ep1Tree notRecursive
    let notRecNestedDir ← forgeInto tmp clean "not_rec_nested" "Ep1Nested" `Ep1Rose notRecursive
    let notNestedDir ← forgeInto tmp clean "not_nested" "Ep1Nested" `Ep1Rose notNested
    let forgedReflDir ← forgeInto tmp clean "forged_refl" "Ep1Single" `Ep1Tree forgedReflexive
    -- Forge constructor `numFields` and recursor `k` on `Ep1Hygienic` (which
    -- carries no `noConfusion`/`elim` intrinsic tags), reaching kernel replay.
    let hygIndName := Lean.addMacroScope `Ep1Hygienic `Ep1HygType 1
    let forgedCtorFieldsDir ←
      forgeInto tmp clean "forged_ctor_fields" "Ep1Hygienic" (Name.str hygIndName "node")
        forgedCtorNumFields
    let forgedRecKDir ←
      forgeInto tmp clean "forged_rec_k" "Ep1Hygienic" (Name.str hygIndName "rec") forgedRecK
    let forgedDupDir ← forgeInto tmp clean "forged_dup" "Ep1DupB" `ep1Dup forgedProof
    let otherReservedDir ← forgeInto tmp clean "other_reserved" "Ep1UseB" `ep1F.eq_1 otherProof
    let forgedReservedDir ← forgeInto tmp clean "forged_reserved" "Ep1UseB" `ep1F.eq_1 forgedProof
    let ghostPeerDir ← forgeInto tmp clean "ghost_peer" "Ep1Single" `ep1Double ghostPeer
    let emptyAllDir ← forgeInto tmp clean "empty_all" "Ep1Single" `ep1Double_zero emptyAll
    let circDupDir ←
      forgeInto tmp clean "circ_dup_2hop" "Ep1CircB" `ep1CircT (proofToConst `ep1CircHelper)
    let circBaseDir ←
      forgeInto tmp clean "circ_dup_base" "Ep1CircD" `ep1CircBase (proofToConst `ep1CircUser)
    let triXDir ←
      forgeInto tmp clean "tri_x" "Ep1TriB" `ep1TriX (proofToConst `ep1TriY)
    let triYDir ←
      forgeInto tmp clean "tri_y" "Ep1TriC" `ep1TriY (proofToConst `ep1TriX)
    let triMidStep1Dir ←
      forgeInto tmp clean "tri_mid_step1" "Ep1TriMid" `ep1TriX (proofToConst `ep1TriY)
    let triMidDir ←
      forgeInto tmp triMidStep1Dir "tri_mid_cycle" "Ep1TriMid" `ep1TriY (proofToConst `ep1TriX)
    let locHideDir ←
      forgeInto tmp clean "loc_axiom_hide" "Ep1StrictClaim" .anonymous (fun _ => none) #[forgedLocT]
    let subsumedPropextDir ←
      forgeInto tmp clean "subsumed_propext" "Ep1Single" .anonymous (fun _ => none) #[forgedPropext]
    let companionAllDir ←
      forgeInto tmp clean "companion_all" "Ep1Wf" `ep1Ack._unsafe_rec ghostPeer
    let fakeNatCtorDir ←
      forgeInto tmp clean "forged_nat_ctor" "Ep1Single" .anonymous (fun _ => none) #[fakeNatCtor]
    let fakeNatRecDir ←
      forgeInto tmp clean "forged_nat_rec" "Ep1Single" .anonymous (fun _ => none) #[fakeNatRec]

    let unsafeTags := ["unsafeCtorOrRec", "unsafeDeclaration"]
    let scenarios : Array Scenario := #[
      mkScenario "clean_single" #[("Ep1Single", clean)] none,
      mkScenario "clean_mutual" #[("Ep1Mutual", clean)] none,
      mkScenario "clean_nested" #[("Ep1Nested", clean)] none,
      mkScenario "clean_mutual_nested" #[("Ep1MutualNested", clean)] none,
      mkScenario "clean_indexed" #[("Ep1Indexed", clean)] none,
      mkScenario "clean_hygienic" #[("Ep1Hygienic", clean)] none,
      mkScenario "clean_let_and_reducible_ind" #[("Ep1LetAndReducible", clean)] none,
      mkScenario "clean_mutual_def_inst" #[("Ep1MutualDefInst", clean)] none,
      mkScenario "clean_wf_companion" #[("Ep1Wf", clean)] none,
      mkScenario "lean4_16894_unsafe_ctor_single" #[("Ep1Single", unsafeCtorDir)] (some unsafeTags),
      mkScenario "lean4_16894_unsafe_rec_mutual" #[("Ep1Mutual", unsafeRecDir)] (some unsafeTags),
      mkScenario "lean4_16894_unsafe_aux_rec_nested" #[("Ep1Nested", unsafeAuxRecDir)] (some unsafeTags),
      mkScenario "lean4_16894_partial_rec_mutual_nested" #[("Ep1MutualNested", partialRecDir)]
        (some ["partialOrUnsafeRecDependency", "inductiveMetadataMismatch"]),
      mkScenario "exploit1_fake_quot_single" #[("Ep1Single", quotDir)] (some ["forgedQuotDeclaration"]),
      mkScenario "exploit1_fake_quot_dag" #[("Ep1QuotBase", quotDagDir), ("Ep1QuotUser", quotDagDir)]
        (some ["forgedQuotDeclaration"]),
      mkScenario "exploit2_index_as_param_mutual" #[("Ep1Indexed", indexAsParamDir)]
        (some ["inductiveMetadataMismatch"]),
      mkScenario "exploit2_not_rec_single" #[("Ep1Single", notRecDir)] (some ["inductiveMetadataMismatch"]),
      mkScenario "exploit2_not_rec_nested" #[("Ep1Nested", notRecNestedDir)]
        (some ["inductiveMetadataMismatch"]),
      mkScenario "exploit2_not_nested" #[("Ep1Nested", notNestedDir)] (some ["inductiveMetadataMismatch"]),
      mkScenario "exploit2_forged_reflexive" #[("Ep1Single", forgedReflDir)]
        (some ["inductiveMetadataMismatch"]),
      mkScenario "exploit2_forged_ctor_num_fields" #[("Ep1Hygienic", forgedCtorFieldsDir)]
        (some ["kernelReplayFailed"]),
      mkScenario "exploit2_forged_rec_k" #[("Ep1Hygienic", forgedRecKDir)]
        (some ["kernelReplayFailed"]),
      mkScenario "exploit3_valid_duplicate" #[("Ep1DupA", clean), ("Ep1DupB", clean)] none,
      mkScenario "exploit3_forged_duplicate" #[("Ep1DupA", clean), ("Ep1DupB", forgedDupDir)]
        (some ["loadedEnvMismatch"]),
      mkScenario "exploit3_forged_duplicate_first" #[("Ep1DupB", forgedDupDir), ("Ep1DupA", clean)]
        (some ["kernelReplayFailed"]),
      mkScenario "exploit3_valid_reserved_duplicate"
        #[("Ep1Fn", clean), ("Ep1UseA", clean), ("Ep1UseB", otherReservedDir)] none,
      mkScenario "exploit3_forged_reserved_duplicate"
        #[("Ep1Fn", clean), ("Ep1UseA", clean), ("Ep1UseB", forgedReservedDir)]
        (some ["loadedEnvMismatch"]),
      mkScenario "exploit3_circular_dup_2hop" #[("Ep1CircA", clean), ("Ep1CircB", circDupDir)]
        (some ["loadedEnvMismatch"]),
      mkScenario "exploit3_circular_dup_base" #[("Ep1CircC", clean), ("Ep1CircD", circBaseDir)]
        (some ["loadedEnvMismatch"]),
      mkScenario "exploit3_circular_dup_tri"
        #[("Ep1TriA", clean), ("Ep1TriB", triXDir), ("Ep1TriC", triYDir)]
        (some ["loadedEnvMismatch"]),
      mkScenario "exploit3_acyclic_dup_tri_one" #[("Ep1TriA", clean), ("Ep1TriB", triXDir)] none,
      mkScenario "exploit3_circular_dup_shadowed_mid"
        #[("Ep1TriA", clean), ("Ep1TriMid", triMidDir), ("Ep1TriTail", clean)]
        (some ["loadedEnvMismatch"]),
      mkScenario "exploit3_local_axiom_dup_hiding"
        #[("Ep1LocMod", clean), ("Ep1StrictClaim", locHideDir)]
        (some ["unapprovedAxiom"]) #["Ep1LocMod"],
      mkScenario "exploit_subsumed_toolchain_axiom" #[("Ep1Single", subsumedPropextDir)]
        (some ["inventoryMismatch", "compilerOverrideAttribute"]),
      mkScenario "forged_defn_all" #[("Ep1Single", ghostPeerDir)] (some ["declarationAllMismatch"]),
      mkScenario "forged_thm_all" #[("Ep1Single", emptyAllDir)] (some ["declarationAllMismatch"]),
      mkScenario "forged_companion_all" #[("Ep1Wf", companionAllDir)] (some ["compilerOverrideAttribute"]),
      mkScenario "forged_toolchain_parent_ctor" #[("Ep1Single", fakeNatCtorDir)]
        (some ["inductiveMetadataMismatch"]),
      mkScenario "forged_toolchain_parent_rec" #[("Ep1Single", fakeNatRecDir)]
        (some ["inductiveMetadataMismatch"])]
    for line in ← inParallel 3 (scenarios.map (Scenario.run h)) do
      IO.println line

    -- lean4#16911: imports that fail leave their mapped regions behind in the
    -- process that attempted them. That process is the auditor's, and it is
    -- gone; this one does not grow.
    let corrupt := tmp / "corrupt"
    IO.FS.createDirAll corrupt
    IO.FS.writeFile (corrupt / "Ep1Corrupt.olean") "not an olean\n"
    let rssBefore ← residentKiB
    let mut failed := 0
    for round in [0:3] do
      let o ← runAudit h s!"lean4_16911_round_{round}" #[("Ep1Corrupt", corrupt)]
      if !o.ok && o.exitCode == 1 && hasSub o.message "environmentLoadFailed" then
        failed := failed + 1
    let rssAfter ← residentKiB
    let flat := decide (rssAfter < rssBefore + 262144)
    IO.println s!"lean4_16911_subprocess_isolation: failed_imports={failed} parent_rss_flat={flat}"

    -- The quorum validator's own fixtures (NDJSON rules, stand-in checker
    -- quorum, classifier).
    let quorum ← IO.Process.output {
      cmd := "python3", args := #["-B", "trusted/audit/quorum_validator.py", "--self-test"] }
    let quorumPass := hasSub quorum.stdout "PASS: quorum_validator self-test"
    IO.println s!"quorum_validator_self_test: exit={quorum.exitCode} pass={quorumPass}"
  finally
    IO.FS.removeDirAll scratch
  let leftover ← scratch.pathExists
  IO.println s!"tmp_clean={!leftover}"

-- `#guard_msgs` reads a newline as a space on both sides (its default
-- `whitespace := normalized`), so a scenario whose line is longer than 80
-- columns continues on the next line below. Every scenario is still compared.
/--
info: auditor_build: ok=true
clean_single: ok=true replay=true
clean_mutual: ok=true replay=true
clean_nested: ok=true replay=true
clean_mutual_nested: ok=true replay=true
clean_indexed: ok=true replay=true
clean_hygienic: ok=true replay=true
clean_let_and_reducible_ind: ok=true replay=true
clean_mutual_def_inst: ok=true replay=true
clean_wf_companion: ok=true replay=true
lean4_16894_unsafe_ctor_single: ok=false clean=true unsafeCtorOrRec=true
unsafeDeclaration=true
lean4_16894_unsafe_rec_mutual: ok=false clean=true unsafeCtorOrRec=true
unsafeDeclaration=true
lean4_16894_unsafe_aux_rec_nested: ok=false clean=true unsafeCtorOrRec=true
unsafeDeclaration=true
lean4_16894_partial_rec_mutual_nested: ok=false clean=true
partialOrUnsafeRecDependency=true inductiveMetadataMismatch=true
exploit1_fake_quot_single: ok=false clean=true forgedQuotDeclaration=true
exploit1_fake_quot_dag: ok=false clean=true forgedQuotDeclaration=true
exploit2_index_as_param_mutual: ok=false clean=true
inductiveMetadataMismatch=true
exploit2_not_rec_single: ok=false clean=true inductiveMetadataMismatch=true
exploit2_not_rec_nested: ok=false clean=true inductiveMetadataMismatch=true
exploit2_not_nested: ok=false clean=true inductiveMetadataMismatch=true
exploit2_forged_reflexive: ok=false clean=true inductiveMetadataMismatch=true
exploit2_forged_ctor_num_fields: ok=false clean=true kernelReplayFailed=true
exploit2_forged_rec_k: ok=false clean=true kernelReplayFailed=true
exploit3_valid_duplicate: ok=true replay=true
exploit3_forged_duplicate: ok=false clean=true loadedEnvMismatch=true
exploit3_forged_duplicate_first: ok=false clean=true kernelReplayFailed=true
exploit3_valid_reserved_duplicate: ok=true replay=true
exploit3_forged_reserved_duplicate: ok=false clean=true loadedEnvMismatch=true
exploit3_circular_dup_2hop: ok=false clean=true loadedEnvMismatch=true
exploit3_circular_dup_base: ok=false clean=true loadedEnvMismatch=true
exploit3_circular_dup_tri: ok=false clean=true loadedEnvMismatch=true
exploit3_acyclic_dup_tri_one: ok=true replay=true
exploit3_circular_dup_shadowed_mid: ok=false clean=true loadedEnvMismatch=true
exploit3_local_axiom_dup_hiding: ok=false clean=true unapprovedAxiom=true
exploit_subsumed_toolchain_axiom: ok=false clean=true inventoryMismatch=true
compilerOverrideAttribute=true
forged_defn_all: ok=false clean=true declarationAllMismatch=true
forged_thm_all: ok=false clean=true declarationAllMismatch=true
forged_companion_all: ok=false clean=true compilerOverrideAttribute=true
forged_toolchain_parent_ctor: ok=false clean=true inductiveMetadataMismatch=true
forged_toolchain_parent_rec: ok=false clean=true inductiveMetadataMismatch=true
lean4_16911_subprocess_isolation: failed_imports=3 parent_rss_flat=true
quorum_validator_self_test: exit=0 pass=true
tmp_clean=true
-/
#guard_msgs in
#eval runSuite

end Anneal.ConLecheQuorumAndUnsafeCtorAuditTests
