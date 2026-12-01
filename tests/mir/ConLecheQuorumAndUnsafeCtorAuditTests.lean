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

/-- The type is declared by a macro, so its name carries macro scopes and its recursor is
`Name.str <scoped name> "rec"`, which `++` would not produce. -/
private def hygienicSrc : String := "prelude
import Init
macro \"ep1_declare_hygienic_type\" : command => `(inductive Ep1HygType : Type)
ep1_declare_hygienic_type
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

/-- Compiled honestly against the forged `Ep1QuotBase`: the compiler's kernel trusts imports. -/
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

/-- A `partial` definition under the recursor's name and type: the replay skips it as well. -/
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

/-- Writes a copy of the compiled module `src` in which `forge` rewrote the declaration `target`
and `extra` was appended. The copy goes through `Lean.saveModuleData`, never through a kernel. -/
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

/-- Forges `<clean>/<moduleName>.olean` into its own directory `<tmp>/forged/<label>/`, which is
returned. -/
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
  /-- The file handed to `lean --run`: a one-line importer of the compiled auditor. -/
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

/-- One audit in one fresh process (the auditor is one-shot by design, lean4#16911).
`modules` are `(module, directory of its artifacts)` in root order. -/
private def runAudit (h : Harness) (label : String) (modules : Array (String × System.FilePath)) :
    IO Outcome := do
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

/-- A rejection must be a policy verdict (exit 1, no panic) that reports every tag in `tags`. -/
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
  /-- `none`: must be accepted with a replay; `some tags`: must be rejected with these tags. -/
  rejectTags : Option (List String)

private def Scenario.run (h : Harness) (s : Scenario) : IO String := do
  let o ← runAudit h s.label s.modules
  return match s.rejectTags with
    | none => acceptLine s.label o
    | some tags => rejectLine s.label tags o

/-- Runs `jobs` at most `width` at a time, each on its own thread; results keep their order. -/
private def inParallel {α : Type} (width : Nat) (jobs : Array (IO α)) : IO (Array α) := do
  let mut results : Array α := #[]
  for batch in [0:(jobs.size + width - 1) / width] do
    let mut tasks : Array (Task (Except IO.Error α)) := #[]
    for job in jobs.extract (batch * width) ((batch + 1) * width) do
      tasks := tasks.push (← IO.asTask (prio := .dedicated) job)
    for task in tasks do
      results := results.push (← IO.ofExcept task.get)
  return results

/-- Resident set size of this process in KiB (`0` where `/proc` is unavailable). -/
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

    -- The production auditor, compiled once; `AuditEntry.lean` only imports it, so that
    -- `lean --run` executes the auditor's own `main` without elaborating it again.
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
    -- An empty request makes the auditor write a policy verdict at once. Should `--run` not
    -- reach the imported `main`, every audit falls back to running the source file itself.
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
        ("Ep1Hygienic", hygienicSrc), ("Ep1Wf", wfSrc), ("Ep1DupA", dupASrc), ("Ep1DupB", dupBSrc),
        ("Ep1Fn", fnSrc), ("Ep1UseA", useSrc "ep1UseA"), ("Ep1UseB", useSrc "ep1UseB"),
        ("Ep1QuotBase", quotBaseSrc)] do
      compileModule leanBin clean moduleName src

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
    let forgedDupDir ← forgeInto tmp clean "forged_dup" "Ep1DupB" `ep1Dup forgedProof
    let otherReservedDir ← forgeInto tmp clean "other_reserved" "Ep1UseB" `ep1F.eq_1 otherProof
    let forgedReservedDir ← forgeInto tmp clean "forged_reserved" "Ep1UseB" `ep1F.eq_1 forgedProof
    let ghostPeerDir ← forgeInto tmp clean "ghost_peer" "Ep1Single" `ep1Double ghostPeer
    let emptyAllDir ← forgeInto tmp clean "empty_all" "Ep1Single" `ep1Double_zero emptyAll

    let unsafeTags := ["unsafeCtorOrRec", "unsafeDeclaration"]
    let scenarios : Array Scenario := #[
      ⟨"clean_single", #[("Ep1Single", clean)], none⟩,
      ⟨"clean_mutual", #[("Ep1Mutual", clean)], none⟩,
      ⟨"clean_nested", #[("Ep1Nested", clean)], none⟩,
      ⟨"clean_mutual_nested", #[("Ep1MutualNested", clean)], none⟩,
      ⟨"clean_indexed", #[("Ep1Indexed", clean)], none⟩,
      ⟨"clean_hygienic", #[("Ep1Hygienic", clean)], none⟩,
      ⟨"clean_wf_companion", #[("Ep1Wf", clean)], none⟩,
      ⟨"lean4_16894_unsafe_ctor_single", #[("Ep1Single", unsafeCtorDir)], some unsafeTags⟩,
      ⟨"lean4_16894_unsafe_rec_mutual", #[("Ep1Mutual", unsafeRecDir)], some unsafeTags⟩,
      ⟨"lean4_16894_unsafe_aux_rec_nested", #[("Ep1Nested", unsafeAuxRecDir)], some unsafeTags⟩,
      ⟨"lean4_16894_partial_rec_mutual_nested", #[("Ep1MutualNested", partialRecDir)],
        some ["partialOrUnsafeRecDependency", "inductiveMetadataMismatch"]⟩,
      ⟨"exploit1_fake_quot_single", #[("Ep1Single", quotDir)], some ["forgedQuotDeclaration"]⟩,
      ⟨"exploit1_fake_quot_dag", #[("Ep1QuotBase", quotDagDir), ("Ep1QuotUser", quotDagDir)],
        some ["forgedQuotDeclaration"]⟩,
      ⟨"exploit2_index_as_param_mutual", #[("Ep1Indexed", indexAsParamDir)],
        some ["inductiveMetadataMismatch"]⟩,
      ⟨"exploit2_not_rec_single", #[("Ep1Single", notRecDir)], some ["inductiveMetadataMismatch"]⟩,
      ⟨"exploit2_not_rec_nested", #[("Ep1Nested", notRecNestedDir)],
        some ["inductiveMetadataMismatch"]⟩,
      ⟨"exploit2_not_nested", #[("Ep1Nested", notNestedDir)], some ["inductiveMetadataMismatch"]⟩,
      ⟨"exploit3_valid_duplicate", #[("Ep1DupA", clean), ("Ep1DupB", clean)], none⟩,
      ⟨"exploit3_forged_duplicate", #[("Ep1DupA", clean), ("Ep1DupB", forgedDupDir)],
        some ["loadedEnvMismatch"]⟩,
      ⟨"exploit3_forged_duplicate_first", #[("Ep1DupB", forgedDupDir), ("Ep1DupA", clean)],
        some ["kernelReplayFailed"]⟩,
      ⟨"exploit3_valid_reserved_duplicate",
        #[("Ep1Fn", clean), ("Ep1UseA", clean), ("Ep1UseB", otherReservedDir)], none⟩,
      ⟨"exploit3_forged_reserved_duplicate",
        #[("Ep1Fn", clean), ("Ep1UseA", clean), ("Ep1UseB", forgedReservedDir)],
        some ["loadedEnvMismatch"]⟩,
      ⟨"forged_defn_all", #[("Ep1Single", ghostPeerDir)], some ["declarationAllMismatch"]⟩,
      ⟨"forged_thm_all", #[("Ep1Single", emptyAllDir)], some ["declarationAllMismatch"]⟩]
    for line in ← inParallel 3 (scenarios.map (Scenario.run h)) do
      IO.println line

    -- lean4#16911: imports that fail leave their mapped regions behind in the process that
    -- attempted them. That process is the auditor's, and it is gone; this one does not grow.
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

    -- The quorum validator's own fixtures (NDJSON rules, stand-in checker quorum, classifier).
    let quorum ← IO.Process.output {
      cmd := "python3", args := #["-B", "trusted/audit/quorum_validator.py", "--self-test"] }
    let quorumPass := hasSub quorum.stdout "PASS: quorum_validator self-test"
    IO.println s!"quorum_validator_self_test: exit={quorum.exitCode} pass={quorumPass}"
  finally
    IO.FS.removeDirAll scratch
  let leftover ← scratch.pathExists
  IO.println s!"tmp_clean={!leftover}"

/--
info: auditor_build: ok=true
clean_single: ok=true replay=true
clean_mutual: ok=true replay=true
clean_nested: ok=true replay=true
clean_mutual_nested: ok=true replay=true
clean_indexed: ok=true replay=true
clean_hygienic: ok=true replay=true
clean_wf_companion: ok=true replay=true
lean4_16894_unsafe_ctor_single: ok=false clean=true unsafeCtorOrRec=true unsafeDeclaration=true
lean4_16894_unsafe_rec_mutual: ok=false clean=true unsafeCtorOrRec=true unsafeDeclaration=true
lean4_16894_unsafe_aux_rec_nested: ok=false clean=true unsafeCtorOrRec=true unsafeDeclaration=true
lean4_16894_partial_rec_mutual_nested: ok=false clean=true partialOrUnsafeRecDependency=true inductiveMetadataMismatch=true
exploit1_fake_quot_single: ok=false clean=true forgedQuotDeclaration=true
exploit1_fake_quot_dag: ok=false clean=true forgedQuotDeclaration=true
exploit2_index_as_param_mutual: ok=false clean=true inductiveMetadataMismatch=true
exploit2_not_rec_single: ok=false clean=true inductiveMetadataMismatch=true
exploit2_not_rec_nested: ok=false clean=true inductiveMetadataMismatch=true
exploit2_not_nested: ok=false clean=true inductiveMetadataMismatch=true
exploit3_valid_duplicate: ok=true replay=true
exploit3_forged_duplicate: ok=false clean=true loadedEnvMismatch=true
exploit3_forged_duplicate_first: ok=false clean=true kernelReplayFailed=true
exploit3_valid_reserved_duplicate: ok=true replay=true
exploit3_forged_reserved_duplicate: ok=false clean=true loadedEnvMismatch=true
forged_defn_all: ok=false clean=true declarationAllMismatch=true
forged_thm_all: ok=false clean=true declarationAllMismatch=true
lean4_16911_subprocess_isolation: failed_imports=3 parent_rss_flat=true
quorum_validator_self_test: exit=0 pass=true
tmp_clean=true
-/
#guard_msgs in
#eval runSuite

end Anneal.ConLecheQuorumAndUnsafeCtorAuditTests
