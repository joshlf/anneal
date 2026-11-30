-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Lean
import Lean.Data.Json

/-!
# Checker Soundness Storm End-to-End Regression Suite (V1-V7)

Exercises positive benign controls and all seven soundness-storm vectors
directly against the production `trusted/audit/OleanEnvAuditor.lean`,
`trusted/audit/TrustedBoundary.lean`, and `trusted/audit/check_trusted.py`:

1. **V1**: `Bool` / `Bool.true` / `Bool.false` provenance, kind, universe,
   and canonicalized shadow-name invariants (`stage=pre_replay` and
   `stage=export_ndjson`).
2. **V2**: Nested inductive constructor prefixing, `_nested.*` collisions,
   alias-hidden nested containers, recursor rules, and `Expr.proj` integrity
   (`ammkrn/nanoda_lib#97`).
3. **V3**: Strict NDJSON framing, single-kind records, recursive duplicate
   keys (direct and Unicode-escaped), non-canonical numbers, bare CR, dangling
   references, dialect isolation, depth limits, and contradictory nested
   metadata (`ammkrn/nanoda_lib#96`).
4. **V4**: Exact syntactic constructor return universe levels, recursive
   occurrence levels, duplicate/undeclared parameters, unnormalized
   `imax 0 u` / `imax u 0` / disguised-zero forms, and alias-hidden
   `Sort (imax a b)` instantiations (`ammkrn/nanoda_lib#95`).
5. **V5**: Raw UTF-8 and BOM validation, raw Unicode line separators,
   backslash-parity-exact UTF-16 lone surrogate rejection, valid surrogate
   pairs, and strict ASCII `natVal` grammar (`leanprover/lean4#16877`).
6. **V6**: Authored-origin specification vacuity auditing vs. genuine compiler
   auxiliaries and genuine specifications (`google/zerocopy#4480`).
7. **V7**: Claim-cone containment for computational fixpoints and canonicalized
   native-evaluation constants while accepting `Prop`-erased coinductive and
   inductive fixpoints (`leanprover/lean4#16887`).
8. **Stage wiring**: Structured `stage` classification in `check_trusted.py`
   (`pre_replay`, `claim_cone`, `spec_vacuity`, `export_ndjson`).
-/

namespace Anneal.BoolTrueAndCheckerStormAuditTests

open Lean

private def pFixKw : String := "par" ++ "tial_fixpoint"
private def pFixAttr : String := "par" ++ "tial_fixpoint_monotone"

private def containsSub (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def assertTrue (label : String) (cond : Bool) (detail : String := "") :
    IO Unit := do
  unless cond do
    throw <| IO.userError s!"FAIL [{label}]: {detail}"

private def runCmd (cmd : String) (args : Array String)
    (env : Array (String × Option String) := #[]) : IO IO.Process.Output :=
  IO.Process.output { cmd, args, env }

private def writeRawOlean (path : System.FilePath) (modName : Name)
    (imports : Array Import) (constants : Array ConstantInfo)
    (extraConstNames : Array Name := #[]) : IO Unit :=
  Lean.saveModuleData path modName {
    isModule := false
    imports := imports
    constNames := constants.map ConstantInfo.name
    constants := constants
    extraConstNames := extraConstNames
    entries := #[]
  }

private def collectPartsJson (dir : System.FilePath) (modName : String) :
    IO Json := do
  let rel := modName.replace "." "/"
  let mut olean : Array Json := #[]
  let mut ir : Array Json := #[]
  for ext in #["olean", "olean.server", "olean.private"] do
    let p := dir / s!"{rel}.{ext}"
    if ← p.pathExists then olean := olean.push (toJson p.toString)
  for ext in #["ir.sig", "ir"] do
    let p := dir / s!"{rel}.{ext}"
    if ← p.pathExists then ir := ir.push (toJson p.toString)
  return Json.arr #[Json.arr olean, Json.arr ir]

private def compileLeanMod (leanBin : String) (dir : System.FilePath)
    (modName : String) (src : String) (baseLeanPath : String) :
    IO (System.FilePath × Json) := do
  let srcPath := dir / s!"{modName}.lean"
  let oleanPath := dir / s!"{modName}.olean"
  IO.FS.writeFile srcPath src
  let lp := if baseLeanPath.isEmpty then dir.toString
    else s!"{dir}:{baseLeanPath}"
  let out ← runCmd leanBin
    #["-R", dir.toString, "-o", oleanPath.toString, srcPath.toString]
    #[("LEAN_PATH", some lp)]
  if out.exitCode != 0 then
    throw <| IO.userError
      s!"compile {modName} failed ({out.exitCode}):\n{out.stdout}\n{out.stderr}"
  let parts ← collectPartsJson dir modName
  return (srcPath, parts)

private def buildAuditorBin (leanBin : String) (leancBin : System.FilePath)
    (tmpDir : System.FilePath) (srcPath : String) (stem : String) :
    IO (Option System.FilePath) := do
  if !(← leancBin.pathExists) then return none
  let cPath := tmpDir / s!"{stem}.c"
  let binPath := tmpDir / stem
  let cOut ← runCmd leanBin #["-c", cPath.toString, srcPath]
  if cOut.exitCode != 0 then return none
  let lOut ← runCmd leancBin.toString
    #["-O0", "-rdynamic", "-o", binPath.toString, cPath.toString]
  if lOut.exitCode != 0 then return none
  return some binPath

private def execAuditor (leanBin : String) (bin? : Option System.FilePath)
    (srcPath : String) (reqPath resPath : System.FilePath) :
    IO (Bool × String) := do
  let out ← match bin? with
    | some b => runCmd b.toString #[reqPath.toString, resPath.toString]
    | none => runCmd leanBin #["--run", srcPath, reqPath.toString, resPath.toString]
  if !(← resPath.pathExists) then
    return (false, s!"missing result (rc={out.exitCode}): {out.stderr}")
  let text ← IO.FS.readFile resPath
  match Json.parse text with
  | .error e => return (false, s!"invalid result json ({e}): {text}")
  | .ok j =>
    let ok := (j.getObjValAs? Bool "ok").toOption.getD false
    let msg := (j.getObjValAs? String "message").toOption.getD text
    return (ok, msg)

private def foundationalAxiomsJson : Json :=
  Json.arr #[
    Json.arr #[toJson "propext", toJson "Init.Core"],
    Json.arr #[toJson "Quot.sound", toJson "Init.Prelude"],
    Json.arr #[toJson "Classical.choice", toJson "Init.Prelude"]]

private def runOleanAudit (leanBin : String) (oeaBin? : Option System.FilePath)
    (sysroot : String) (tmpDir : System.FilePath) (label : String)
    (mods : Array (String × Json))
    (foundation : Array String := #["Init.Prelude"]) : IO (Bool × String) := do
  let reqPath := tmpDir / s!"oea_{label}.req.json"
  let resPath := tmpDir / s!"oea_{label}.res.json"
  let modNames := mods.map (·.1)
  let arts := Json.arr <| mods.map fun (m, p) => Json.arr #[toJson m, p]
  let req := Json.mkObj [
    ("mode", toJson "olean-audit"),
    ("sysroot", toJson sysroot),
    ("foundation", toJson foundation),
    ("artifacts", arts),
    ("roots", toJson modNames),
    ("modules", toJson modNames),
    ("axioms", foundationalAxiomsJson),
    ("scope", toJson label)]
  IO.FS.writeFile reqPath req.compress
  execAuditor leanBin oeaBin? "trusted/audit/OleanEnvAuditor.lean"
    reqPath resPath

private def runTbDownstream (leanBin : String)
    (tbBin? : Option System.FilePath) (sysroot : String)
    (tmpDir : System.FilePath) (label : String)
    (mods : Array (String × Json))
    (foundation : Array String := #["Init.Prelude"]) : IO (Bool × String) := do
  let reqPath := tmpDir / s!"tb_{label}.req.json"
  let resPath := tmpDir / s!"tb_{label}.res.json"
  let modNames := mods.map (·.1)
  let arts := Json.arr <| mods.map fun (m, p) => Json.arr #[toJson m, p]
  let req := Json.mkObj [
    ("mode", toJson "downstream-audit"),
    ("sysroot", toJson sysroot),
    ("foundation", toJson foundation),
    ("trusted", toJson (#[] : Array String)),
    ("theory", toJson modNames),
    ("examples", toJson (#[] : Array String)),
    ("claimModules", toJson (#[] : Array String)),
    ("testModules", toJson (#[] : Array String)),
    ("artifacts", arts),
    ("axioms", foundationalAxiomsJson)]
  IO.FS.writeFile reqPath req.compress
  execAuditor leanBin tbBin? "trusted/audit/TrustedBoundary.lean"
    reqPath resPath

private def runTbSpecVacuity (leanBin : String)
    (tbBin? : Option System.FilePath) (sysroot : String)
    (tmpDir : System.FilePath) (label : String)
    (mods : Array (String × Json)) (sources : Array (String × String)) :
    IO (Bool × String) := do
  let reqPath := tmpDir / s!"tbv6_{label}.req.json"
  let resPath := tmpDir / s!"tbv6_{label}.res.json"
  let arts := Json.arr <| mods.map fun (m, p) => Json.arr #[toJson m, p]
  let srcs := Json.arr <| sources.map fun (m, p) =>
    Json.arr #[toJson m, toJson p]
  let req := Json.mkObj [
    ("mode", toJson "spec-vacuity-audit"),
    ("sysroot", toJson sysroot),
    ("searchPath", toJson #[tmpDir.toString]),
    ("artifacts", arts),
    ("sources", srcs),
    ("modules", toJson (mods.map (·.1)))]
  IO.FS.writeFile reqPath req.compress
  execAuditor leanBin tbBin? "trusted/audit/TrustedBoundary.lean"
    reqPath resPath

private def runCheckTrustedNdjson (ndjsonPath : System.FilePath) :
    IO (UInt32 × Json) := do
  let out ← runCmd "python3"
    #["-B", "trusted/audit/check_trusted.py",
      "--validate-export-ndjson", ndjsonPath.toString, "--json"]
  let j ← IO.ofExcept (Json.parse out.stdout)
  return (out.exitCode, j)

private def ndjsonCodes (verdict : Json) : Array String :=
  match verdict.getObjVal? "findings" with
  | .ok (.arr xs) =>
    xs.filterMap fun x => (x.getObjValAs? String "code").toOption
  | _ => #[]

private def assertNdjsonPass (tmpDir : System.FilePath) (label : String)
    (content : String) : IO Unit := do
  let p := tmpDir / s!"{label}.ndjson"
  IO.FS.writeFile p content
  let (rc, j) ← runCheckTrustedNdjson p
  let ok := (j.getObjValAs? Bool "ok").toOption.getD false
  let stage := (j.getObjValAs? String "stage").toOption.getD ""
  assertTrue s!"ndjson:{label}" (rc == 0 && ok && stage == "export_ndjson" &&
    (ndjsonCodes j).isEmpty) s!"rc={rc} verdict={j.compress}"

private def assertNdjsonReject (tmpDir : System.FilePath) (label : String)
    (content : String) (expectedCode : String) : IO Unit := do
  let p := tmpDir / s!"{label}.ndjson"
  IO.FS.writeFile p content
  let (rc, j) ← runCheckTrustedNdjson p
  let ok := (j.getObjValAs? Bool "ok").toOption.getD true
  let stage := (j.getObjValAs? String "stage").toOption.getD ""
  let codes := ndjsonCodes j
  assertTrue s!"ndjson:{label}"
    (rc == 1 && !ok && stage == "export_ndjson" && codes.contains expectedCode)
    s!"expected code={expectedCode}, rc={rc}, stage={stage}, codes={codes}, verdict={j.compress}"

private def assertBothAccept (leanBin : String)
    (oeaBin? tbBin? : Option System.FilePath) (sysroot : String)
    (tmpDir : System.FilePath) (label : String)
    (mods : Array (String × Json))
    (foundation : Array String := #["Init.Prelude"]) : IO Unit := do
  let (okO, msgO) ← runOleanAudit leanBin oeaBin? sysroot tmpDir label mods foundation
  assertTrue s!"OEA:{label}" okO s!"expected accept, got: {msgO}"
  let (okT, msgT) ← runTbDownstream leanBin tbBin? sysroot tmpDir label mods foundation
  assertTrue s!"TB:{label}" okT s!"expected accept, got: {msgT}"

private def assertBothReject (leanBin : String)
    (oeaBin? tbBin? : Option System.FilePath) (sysroot : String)
    (tmpDir : System.FilePath) (label : String)
    (mods : Array (String × Json))
    (oeaNeedles tbNeedles : Array String)
    (foundation : Array String := #["Init.Prelude"]) : IO Unit := do
  let (okO, msgO) ← runOleanAudit leanBin oeaBin? sysroot tmpDir label mods foundation
  assertTrue s!"OEA:{label}:rejected" (!okO) s!"unexpectedly accepted: {msgO}"
  for needle in oeaNeedles do
    assertTrue s!"OEA:{label}:has({needle})" (containsSub msgO needle)
      s!"missing '{needle}' in: {msgO}"
  let (okT, msgT) ← runTbDownstream leanBin tbBin? sysroot tmpDir label mods foundation
  assertTrue s!"TB:{label}:rejected" (!okT) s!"unexpectedly accepted: {msgT}"
  for needle in tbNeedles do
    assertTrue s!"TB:{label}:has({needle})" (containsSub msgT needle)
      s!"missing '{needle}' in: {msgT}"

private def rawParts (p : System.FilePath) : Json :=
  Json.arr #[Json.arr #[toJson p.toString], Json.arr #[]]

private def preludeImport : Array Import := #[{ module := `Init.Prelude }]

private def runV1Tests (leanBin : String)
    (oeaBin? tbBin? : Option System.FilePath) (sysroot basePath : String)
    (tmpDir : System.FilePath) : IO Unit := do
  let (_, benignP) ← compileLeanMod leanBin tmpDir "V1Benign"
    "prelude\nimport Init.Prelude\ndef okBool (b : Bool) : Bool := b\n" basePath
  assertBothAccept leanBin oeaBin? tbBin? sysroot tmpDir "v1_benign"
    #[("V1Benign", benignP)]
  -- V1a: polymorphic Bool.true.{u} (prelude module with no Init.Prelude)
  let pPoly := tmpDir / "V1Poly.olean"
  writeRawOlean pPoly `V1Poly #[] #[
    .inductInfo {
      name := `Bool, levelParams := [], type := .sort (.succ .zero),
      numParams := 0, numIndices := 0, all := [`Bool],
      ctors := [`Bool.false, `Bool.true], numNested := 0,
      isRec := false, isUnsafe := false, isReflexive := false
    },
    .ctorInfo {
      name := `Bool.false, levelParams := [], type := .const `Bool [],
      induct := `Bool, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false
    },
    .ctorInfo {
      name := `Bool.true, levelParams := [`u], type := .const `Bool [],
      induct := `Bool, cidx := 1, numParams := 0, numFields := 0, isUnsafe := false
    }]
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v1_poly_bool_true"
    #[("V1Poly", rawParts pPoly)]
    #["stage=pre_replay", "v1BoolTrueBadLevels"]
    #["stage=pre_replay", "v1BoolTrueBadLevels"] #[]
  -- V1b: Bool.true with bad kind (defn instead of ctor)
  let pBadKind := tmpDir / "V1BadKind.olean"
  writeRawOlean pBadKind `V1BadKind #[] #[
    .inductInfo {
      name := `Bool, levelParams := [], type := .sort (.succ .zero),
      numParams := 0, numIndices := 0, all := [`Bool],
      ctors := [`Bool.false], numNested := 0,
      isRec := false, isUnsafe := false, isReflexive := false
    },
    .ctorInfo {
      name := `Bool.false, levelParams := [], type := .const `Bool [],
      induct := `Bool, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false
    },
    .defnInfo {
      name := `Bool.true, levelParams := [], type := .const `Bool [],
      value := .const `Bool.false [], hints := .opaque, safety := .safe
    }]
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v1_bad_kind"
    #[("V1BadKind", rawParts pBadKind)]
    #["stage=pre_replay", "v1BoolTrueBadKind"]
    #["stage=pre_replay", "v1BoolTrueBadKind"] #[]
  -- V1c: Bool redefined by a non-toolchain module
  let pBadOrig := tmpDir / "V1BadOrigin.olean"
  writeRawOlean pBadOrig `V1BadOrigin #[] #[
    .inductInfo {
      name := `Bool, levelParams := [], type := .sort (.succ .zero),
      numParams := 0, numIndices := 0, all := [`Bool],
      ctors := [`Bool.false, `Bool.true], numNested := 0,
      isRec := false, isUnsafe := false, isReflexive := false
    },
    .ctorInfo {
      name := `Bool.false, levelParams := [], type := .const `Bool [],
      induct := `Bool, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false
    },
    .ctorInfo {
      name := `Bool.true, levelParams := [], type := .const `Bool [],
      induct := `Bool, cidx := 1, numParams := 0, numFields := 0, isUnsafe := false
    }]
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v1_bad_origin"
    #[("V1BadOrigin", rawParts pBadOrig)]
    #["stage=pre_replay", "v1BoolBadOrigin"]
    #["stage=pre_replay", "v1BoolBadOrigin"] #[]
  -- V1d: escaped `«Bool.true»`
  let (_, escP) ← compileLeanMod leanBin tmpDir "V1Escaped"
    "prelude\nimport Init.Prelude\ndef «Bool.true» : Nat := 0\n" basePath
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v1_escaped"
    #[("V1Escaped", escP)]
    #["stage=pre_replay", "v1BoolShadowName"]
    #["stage=pre_replay", "v1BoolShadowName"]
  -- V1e: private `_private.V1Priv.0.Bool.true`
  let privName := Name.str (Name.str (Name.num (Name.str (Name.str .anonymous "_private")
    "V1Priv") 0) "Bool") "true"
  let pPriv := tmpDir / "V1Priv.olean"
  writeRawOlean pPriv `V1Priv preludeImport #[
    .defnInfo {
      name := privName, levelParams := [], type := .const `Nat [],
      value := .const `Nat.zero [], hints := .opaque, safety := .safe
    }]
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v1_private"
    #[("V1Priv", rawParts pPriv)]
    #["stage=pre_replay", "v1BoolShadowName"]
    #["stage=pre_replay", "v1BoolShadowName"]
  -- V1f: macro-hygiene `Bool.true._@.V1Macro._hyg.1`
  let macroName := Name.str (Name.str (Name.str (Name.str
    (Name.str (Name.str .anonymous "Bool") "true") "_@") "V1Macro") "_hyg") "1"
  let pMacro := tmpDir / "V1Macro.olean"
  writeRawOlean pMacro `V1Macro preludeImport #[
    .defnInfo {
      name := macroName, levelParams := [], type := .const `Nat [],
      value := .const `Nat.zero [], hints := .opaque, safety := .safe
    }]
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v1_macro"
    #[("V1Macro", rawParts pMacro)]
    #["stage=pre_replay", "v1BoolShadowName"]
    #["stage=pre_replay", "v1BoolShadowName"]
  -- V1g: nested `Foo.Bool.true`
  let (_, nestP) ← compileLeanMod leanBin tmpDir "V1Nested"
    "prelude\nimport Init.Prelude\nnamespace Foo\ndef Bool.true : Nat := 0\nend Foo\n"
    basePath
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v1_nested"
    #[("V1Nested", nestP)]
    #["stage=pre_replay", "v1BoolShadowName"]
    #["stage=pre_replay", "v1BoolShadowName"]
  IO.println "V1_LEAN_PASS"

private def runV2Tests (leanBin : String)
    (oeaBin? tbBin? : Option System.FilePath) (sysroot basePath : String)
    (tmpDir : System.FilePath) : IO Unit := do
  let (_, benignP) ← compileLeanMod leanBin tmpDir "V2Benign"
    "prelude\nimport Init.Prelude\ninductive RoseTree (a : Type u) : Type u where\n  | node : a -> List (RoseTree a) -> RoseTree a\nstructure Pair2 where\n  a : Nat\n  b : Nat\ndef getA (p : Pair2) : Nat := p.1\n"
    basePath
  assertBothAccept leanBin oeaBin? tbBin? sysroot tmpDir "v2_benign"
    #[("V2Benign", benignP)]
  -- V2a: non-prefixed constructor `Mk` on `Cov`
  let covTy := Expr.forallE `a (.sort (.succ .zero)) (.sort (.succ .zero)) .default
  let mkTy := Expr.forallE `a (.sort (.succ .zero))
    (.forallE `x (.bvar 0) (.app (.const `Cov []) (.bvar 1)) .default) .default
  let pCov := tmpDir / "V2NonPrefixed.olean"
  writeRawOlean pCov `V2NonPrefixed preludeImport #[
    .inductInfo {
      name := `Cov, levelParams := [], type := covTy,
      numParams := 1, numIndices := 0, all := [`Cov], ctors := [`Mk],
      numNested := 0, isRec := false, isUnsafe := false, isReflexive := false
    },
    .ctorInfo {
      name := `Mk, levelParams := [], type := mkTy,
      induct := `Cov, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false
    }]
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v2_non_prefixed"
    #[("V2NonPrefixed", rawParts pCov)]
    #["stage=pre_replay", "v2NonPrefixedCtor"]
    #["stage=pre_replay", "v2NonPrefixedCtor"]
  -- V2b: `_nested.*` name collision
  let (_, nestColP) ← compileLeanMod leanBin tmpDir "V2NestedCol"
    "prelude\nimport Init.Prelude\ndef _nested.Cov_1 : Nat := 0\n" basePath
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v2_nested_collision"
    #[("V2NestedCol", nestColP)]
    #["stage=pre_replay", "v2NestedNameCollision"]
    #["stage=pre_replay", "v2NestedNameCollision"]
  -- V2c: alias-hidden nested container with non-prefixed ctor
  let aliasVal := Expr.lam `a (.sort (.succ .zero)) (.app (.const `Cov []) (.bvar 0)) .default
  let treeCtorTy := Expr.forallE `xs (.app (.const `CovAlias []) (.const `Tree []))
    (.const `Tree []) .default
  let pAliasNest := tmpDir / "V2AliasNested.olean"
  writeRawOlean pAliasNest `V2AliasNested preludeImport #[
    .inductInfo {
      name := `Cov, levelParams := [], type := covTy,
      numParams := 1, numIndices := 0, all := [`Cov], ctors := [`Mk],
      numNested := 0, isRec := false, isUnsafe := false, isReflexive := false
    },
    .ctorInfo {
      name := `Mk, levelParams := [], type := mkTy,
      induct := `Cov, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false
    },
    .defnInfo {
      name := `CovAlias, levelParams := [], type := covTy, value := aliasVal,
      hints := .abbrev, safety := .safe
    },
    .inductInfo {
      name := `Tree, levelParams := [], type := .sort (.succ .zero),
      numParams := 0, numIndices := 0, all := [`Tree], ctors := [`Tree.node],
      numNested := 1, isRec := true, isUnsafe := false, isReflexive := false
    },
    .ctorInfo {
      name := `Tree.node, levelParams := [], type := treeCtorTy,
      induct := `Tree, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false
    }]
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v2_alias_nested"
    #[("V2AliasNested", rawParts pAliasNest)]
    #["stage=pre_replay", "v2NestedContainerNonPrefixedCtor"]
    #["stage=pre_replay", "v2NestedContainerNonPrefixedCtor"]
  -- V2d: mismatched `Expr.proj`
  let s1CtorTy := Expr.forallE `x (.const `Nat []) (.const `S1 []) .default
  let s2CtorTy := Expr.forallE `x (.const `Nat []) (.const `S2 []) .default
  let pBadProj := tmpDir / "V2BadProj.olean"
  writeRawOlean pBadProj `V2BadProj preludeImport #[
    .inductInfo {
      name := `S1, levelParams := [], type := .sort (.succ .zero),
      numParams := 0, numIndices := 0, all := [`S1], ctors := [`S1.mk],
      numNested := 0, isRec := false, isUnsafe := false, isReflexive := false
    },
    .ctorInfo {
      name := `S1.mk, levelParams := [], type := s1CtorTy,
      induct := `S1, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false
    },
    .inductInfo {
      name := `S2, levelParams := [], type := .sort (.succ .zero),
      numParams := 0, numIndices := 0, all := [`S2], ctors := [`S2.mk],
      numNested := 0, isRec := false, isUnsafe := false, isReflexive := false
    },
    .ctorInfo {
      name := `S2.mk, levelParams := [], type := s2CtorTy,
      induct := `S2, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false
    },
    .defnInfo {
      name := `badProj, levelParams := [], type := .const `Nat [],
      value := .proj `S1 0 (.app (.const `S2.mk []) (.const `Nat.zero [])),
      hints := .opaque, safety := .safe
    }]
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v2_bad_proj"
    #[("V2BadProj", rawParts pBadProj)]
    #["stage=pre_replay", "v2ProjIntegrity"]
    #["stage=pre_replay", "v2ProjIntegrity"]
  -- V2e: malformed recursor referencing foreign constructor
  let pBadRec := tmpDir / "V2BadRec.olean"
  writeRawOlean pBadRec `V2BadRec preludeImport #[
    .inductInfo {
      name := `A, levelParams := [], type := .sort (.succ .zero),
      numParams := 0, numIndices := 0, all := [`A], ctors := [`A.mk],
      numNested := 0, isRec := false, isUnsafe := false, isReflexive := false
    },
    .ctorInfo {
      name := `A.mk, levelParams := [], type := .const `A [],
      induct := `A, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false
    },
    .inductInfo {
      name := `B, levelParams := [], type := .sort (.succ .zero),
      numParams := 0, numIndices := 0, all := [`B], ctors := [`B.mk],
      numNested := 0, isRec := false, isUnsafe := false, isReflexive := false
    },
    .ctorInfo {
      name := `B.mk, levelParams := [], type := .const `B [],
      induct := `B, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false
    },
    .recInfo {
      name := `A.rec, levelParams := [], type := .sort .zero,
      all := [`A], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1,
      rules := [{ ctor := `B.mk, nfields := 0, rhs := .const `Nat.zero [] }],
      k := false, isUnsafe := false
    }]
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v2_bad_rec"
    #[("V2BadRec", rawParts pBadRec)]
    #["stage=pre_replay", "v2MalformedRecRules"]
    #["stage=pre_replay", "v2MalformedRecRules"]
  IO.println "V2_LEAN_PASS"

private def runV4Tests (leanBin : String)
    (oeaBin? tbBin? : Option System.FilePath) (sysroot basePath : String)
    (tmpDir : System.FilePath) : IO Unit := do
  let (_, benignP) ← compileLeanMod leanBin tmpDir "V4Benign"
    "prelude\nimport Init.Prelude\ninductive PolyBox.{u, v} (a : Type u) (b : Type v) : Type (max u v) where\n  | mk : a -> b -> PolyBox a b\n"
    basePath
  assertBothAccept leanBin oeaBin? tbBin? sysroot tmpDir "v4_benign"
    #[("V4Benign", benignP)]
  let lu := Level.param `u
  let lv := Level.param `v
  -- V4a: constructor return level `imax 0 u`
  let pImaxRet := tmpDir / "V4ImaxCtor.olean"
  writeRawOlean pImaxRet `V4ImaxCtor preludeImport #[
    .inductInfo {
      name := `Foo4, levelParams := [`u], type := .sort (.succ lu),
      numParams := 0, numIndices := 0, all := [`Foo4], ctors := [`Foo4.mk],
      numNested := 0, isRec := false, isUnsafe := false, isReflexive := false
    },
    .ctorInfo {
      name := `Foo4.mk, levelParams := [`u],
      type := .const `Foo4 [.imax .zero lu],
      induct := `Foo4, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false
    }]
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v4_imax_ctor"
    #[("V4ImaxCtor", rawParts pImaxRet)]
    #["stage=pre_replay", "v4NonCanonicalCtorReturnLevel", "v4UnnormalizedImaxZero"]
    #["stage=pre_replay", "v4NonCanonicalCtorReturnLevel", "v4UnnormalizedImaxZero"]
  -- V4b: nested `imax 0 (imax 0 u)`
  let pNestedImax := tmpDir / "V4NestedImax.olean"
  writeRawOlean pNestedImax `V4NestedImax preludeImport #[
    .defnInfo {
      name := `nestedIm, levelParams := [`u],
      type := .sort (.succ (.imax .zero (.imax .zero lu))),
      value := .sort (.imax .zero (.imax .zero lu)),
      hints := .opaque, safety := .safe
    }]
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v4_nested_imax"
    #[("V4NestedImax", rawParts pNestedImax)]
    #["stage=pre_replay", "v4UnnormalizedImaxZero"]
    #["stage=pre_replay", "v4UnnormalizedImaxZero"]
  -- V4c: disguised zero `imax (max 0 0) u` and `imax (imax u 0) u`
  let pDisg1 := tmpDir / "V4DisgMax.olean"
  writeRawOlean pDisg1 `V4DisgMax preludeImport #[
    .defnInfo {
      name := `disgMax, levelParams := [`u],
      type := .sort (.succ (.imax (.max .zero .zero) lu)),
      value := .sort (.imax (.max .zero .zero) lu),
      hints := .opaque, safety := .safe
    }]
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v4_disg_max"
    #[("V4DisgMax", rawParts pDisg1)]
    #["stage=pre_replay", "v4UnnormalizedImaxZero"]
    #["stage=pre_replay", "v4UnnormalizedImaxZero"]
  let pDisg2 := tmpDir / "V4DisgImax.olean"
  writeRawOlean pDisg2 `V4DisgImax preludeImport #[
    .defnInfo {
      name := `disgImax, levelParams := [`u],
      type := .sort (.succ (.imax (.imax lu .zero) lu)),
      value := .sort (.imax (.imax lu .zero) lu),
      hints := .opaque, safety := .safe
    }]
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v4_disg_imax"
    #[("V4DisgImax", rawParts pDisg2)]
    #["stage=pre_replay", "v4UnnormalizedImaxZero"]
    #["stage=pre_replay", "v4UnnormalizedImaxZero"]
  -- V4d: swapped constructor return universe params `Foo.{v, u}`
  let pSwapped := tmpDir / "V4Swapped.olean"
  writeRawOlean pSwapped `V4Swapped preludeImport #[
    .inductInfo {
      name := `Swap4, levelParams := [`u, `v], type := .sort (.succ (.max lu lv)),
      numParams := 0, numIndices := 0, all := [`Swap4], ctors := [`Swap4.mk],
      numNested := 0, isRec := false, isUnsafe := false, isReflexive := false
    },
    .ctorInfo {
      name := `Swap4.mk, levelParams := [`u, `v],
      type := .const `Swap4 [lv, lu],
      induct := `Swap4, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false
    }]
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v4_swapped"
    #[("V4Swapped", rawParts pSwapped)]
    #["stage=pre_replay", "v4NonCanonicalCtorReturnLevel"]
    #["stage=pre_replay", "v4NonCanonicalCtorReturnLevel"]
  -- V4e: duplicate & undeclared level params
  let pDupLp := tmpDir / "V4DupLp.olean"
  writeRawOlean pDupLp `V4DupLp preludeImport #[
    .defnInfo {
      name := `dupLp, levelParams := [`u, `u], type := .sort (.succ lu),
      value := .sort lu, hints := .opaque, safety := .safe
    }]
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v4_dup_lp"
    #[("V4DupLp", rawParts pDupLp)]
    #["stage=pre_replay", "v4DuplicateLevelParam"]
    #["stage=pre_replay", "v4DuplicateLevelParam"]
  let pUndecl := tmpDir / "V4Undecl.olean"
  writeRawOlean pUndecl `V4Undecl preludeImport #[
    .defnInfo {
      name := `undeclLp, levelParams := [`u], type := .sort (.succ lv),
      value := .sort lv, hints := .opaque, safety := .safe
    }]
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v4_undecl_lp"
    #[("V4Undecl", rawParts pUndecl)]
    #["stage=pre_replay", "v4UndeclaredLevelParam"]
    #["stage=pre_replay", "v4UndeclaredLevelParam"]
  -- V4f: alias-hidden `Sort (imax a b)` instantiated with `a = 0`
  let la := Level.param `a
  let lb := Level.param `b
  let pAliasIm := tmpDir / "V4AliasImax.olean"
  writeRawOlean pAliasIm `V4AliasImax preludeImport #[
    .defnInfo {
      name := `ImAlias, levelParams := [`a, `b],
      type := .sort (.succ (.imax la lb)),
      value := .sort (.imax la lb),
      hints := .abbrev, safety := .safe
    },
    .defnInfo {
      name := `UseAlias, levelParams := [`u],
      type := .sort (.succ (.succ lu)),
      value := .const `ImAlias [.zero, lu],
      hints := .opaque, safety := .safe
    }]
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v4_alias_imax"
    #[("V4AliasImax", rawParts pAliasIm)]
    #["stage=pre_replay", "v4UnnormalizedImaxZero"]
    #["stage=pre_replay", "v4UnnormalizedImaxZero"]
  IO.println "V4_LEAN_PASS"

private def runV6Tests (leanBin : String) (tbBin? : Option System.FilePath)
    (sysroot basePath : String) (tmpDir : System.FilePath) : IO Unit := do
  -- Positive controls: genuine compiler auxiliaries + genuine specs
  let v6BenignSrc := String.intercalate "\n" [
    "inductive Color where | red | green | blue",
    "def GenuineStrLen (s : String) : Prop := s.length = 5",
    "def GenuineDecide (n : Nat) : Prop := decide (n = 3) = true",
    "def GenuineListLen (x : Nat) : Prop := [x, x + 1].length = x"
  ]
  let (bSrc, bParts) ← compileLeanMod leanBin tmpDir "V6Benign" v6BenignSrc basePath
  let (okB, msgB) ← runTbSpecVacuity leanBin tbBin? sysroot tmpDir "v6_benign"
    #[("V6Benign", bParts)] #[("V6Benign", bSrc.toString)]
  assertTrue "V6:benign" okB s!"expected accept, got: {msgB}"

  -- Negative controls: spoofed compiler suffixes, list length, combinators
  let negCases : Array (String × String) := #[
    ("v6_spoof_noconf", "def Spoof.noConfusion (x : Nat) : Prop := True\n"),
    ("v6_nested_noconf", "def Foo.Bar.noConfusion (x : Nat) : Prop := True\n"),
    ("v6_spoof_ctoridx", "def Spoof.ctorIdx (x : Nat) : Prop := True\n"),
    ("v6_spoof_splitter", "def Spoof.splitter (x : Nat) : Prop := True\n"),
    ("v6_spoof_rec", "def Spoof.rec (x : Nat) : Prop := True\n"),
    ("v6_list_len", "def VacListLen (x : Nat) : Prop := [x].length = 1\n"),
    ("v6_ite", "def VacIte (x : Nat) : Prop := if true then True else x = 0\n"),
    ("v6_dite", "def VacDite (x : Nat) : Prop := if _h : 0 = 0 then True else x = 0\n"),
    ("v6_cond", "def VacCond (x : Nat) : Prop := cond true True (x = 0)\n"),
    ("v6_cast", "def VacCast (x : Nat) : Prop := cast (rfl : Prop = Prop) (x = x)\n"),
    ("v6_imp_self", "def VacImpSelf (P : Prop) : Prop := P -> P\n"),
    ("v6_and_false", "def VacAndFalse (x : Nat) : Prop := And (x = 0) False\n")
  ]
  for (lbl, src) in negCases do
    let modName := s!"Mod_{lbl}"
    let (sPath, parts) ← compileLeanMod leanBin tmpDir modName src basePath
    let (ok, msg) ← runTbSpecVacuity leanBin tbBin? sysroot tmpDir lbl
      #[(modName, parts)] #[(modName, sPath.toString)]
    assertTrue s!"V6:{lbl}" (!ok && containsSub msg "stage=spec_vacuity")
      s!"expected stage=spec_vacuity rejection, ok={ok}, msg={msg}"

  -- Cross-module helper padding (30 forwarding helpers in a separate module)
  let mut helperLines : Array String := #["def h0 (_ : Nat) : Prop := True"]
  for i in [1:31] do
    helperLines := helperLines.push s!"def h{i} (x : Nat) : Prop := h{i - 1} x"
  let (_, hParts) ← compileLeanMod leanBin tmpDir "V6HelperMod"
    (String.intercalate "\n" helperLines.toList ++ "\n") basePath
  let (cmSrc, cmParts) ← compileLeanMod leanBin tmpDir "V6CrossMod"
    "import V6HelperMod\ndef CrossVac (x : Nat) : Prop := h30 x\n" basePath
  let (okCm, msgCm) ← runTbSpecVacuity leanBin tbBin? sysroot tmpDir "v6_cross_mod"
    #[("V6HelperMod", hParts), ("V6CrossMod", cmParts)]
    #[("V6CrossMod", cmSrc.toString)]
  assertTrue "V6:cross_mod" (!okCm && containsSub msgCm "stage=spec_vacuity")
    s!"expected stage=spec_vacuity rejection, ok={okCm}, msg={msgCm}"

  -- P6DoS: exponential let-chain exhausts reducer step budget and fails closed
  let mut dosLines : Array String := #[
    "def P6DoS (x : Nat) : Prop :=",
    "  let y0 : Prop := x = 0"
  ]
  for i in [1:17] do
    dosLines := dosLines.push s!"  let y{i} : Prop := And y{i - 1} y{i - 1}"
  dosLines := dosLines.push "  y16"
  let (dosSrc, dosParts) ← compileLeanMod leanBin tmpDir "V6P6DoS"
    (String.intercalate "\n" dosLines.toList ++ "\n") basePath
  let (okDos, msgDos) ← runTbSpecVacuity leanBin tbBin? sysroot tmpDir "v6_p6dos"
    #[("V6P6DoS", dosParts)] #[("V6P6DoS", dosSrc.toString)]
  assertTrue "V6:P6DoS"
    (!okDos && containsSub msgDos "stage=spec_vacuity" && containsSub msgDos "auditFuelExhausted")
    s!"expected stage=spec_vacuity auditFuelExhausted on P6DoS, ok={okDos}, msg={msgDos}"
  IO.println "V6_LEAN_PASS"

private def runV7Tests (leanBin : String)
    (oeaBin? tbBin? : Option System.FilePath) (sysroot basePath : String)
    (tmpDir : System.FilePath) : IO Unit := do
  -- Positive: Prop-erased coinductive/inductive fixpoints with monotone attr
  let v7PosSrc := String.intercalate "\n" [
    "def propWrap (P : Nat -> Prop) (n : Nat) : Prop := P (n + 1)",
    s!"@[{pFixAttr}]",
    "theorem propWrap_mono_coind {a : Type} [Lean.Order.PartialOrder a] (n : Nat)",
    "    (f : a -> Nat -> Lean.Order.ReverseImplicationOrder) (hf : Lean.Order.monotone f) :",
    "    @Lean.Order.monotone _ _ _ Lean.Order.ReverseImplicationOrder.instOrder",
    "      (fun x => propWrap (f x) n) :=",
    "  fun x y hxy h => hf x y hxy (n + 1) h",
    "def propCoind (n : Nat) : Prop := propWrap propCoind n",
    "coinductive_fixpoint",
    "def propInd (n : Nat) : Prop := Or (n = 0) (propInd (n + 1))",
    "inductive_fixpoint"
  ]
  let (_, posP) ← compileLeanMod leanBin tmpDir "V7PropFix" v7PosSrc basePath
  assertBothAccept leanBin oeaBin? tbBin? sysroot tmpDir "v7_prop_fix"
    #[("V7PropFix", posP)] #["Init"]

  -- Negative 7a: computational Option fixpoint
  let optSrc := String.intercalate "\n" [
    "def optLoop (n : Nat) : Option Nat :=",
    "  if n == 0 then some 0 else optLoop (n - 1)",
    pFixKw
  ]
  let (_, optP) ← compileLeanMod leanBin tmpDir "V7OptFix" optSrc basePath
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v7_opt_fix"
    #[("V7OptFix", optP)]
    #["stage=pre_replay", "partialFixpointInClaimCone"]
    #["stage=claim_cone", "partialFixpointInClaimCone"] #["Init"]

  -- Negative 7b: computational ExceptT fixpoint
  let excSrc := String.intercalate "\n" [
    "def excLoop (n : Nat) : ExceptT String Option Nat :=",
    "  if n == 0 then pure 0 else excLoop (n - 1)",
    pFixKw
  ]
  let (_, excP) ← compileLeanMod leanBin tmpDir "V7ExceptFix" excSrc basePath
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v7_except_fix"
    #[("V7ExceptFix", excP)]
    #["stage=pre_replay", "partialFixpointInClaimCone"]
    #["stage=claim_cone", "partialFixpointInClaimCone"] #["Init"]

  -- Negative 7c: structure-hidden computational fixpoint
  let stSrc := String.intercalate "\n" [
    "structure FixBox where",
    "  run : Nat -> Option Nat",
    "def boxLoop (n : Nat) : Option Nat :=",
    "  if n == 0 then some 0 else boxLoop (n - 1)",
    pFixKw,
    "def hiddenBox : FixBox := { run := boxLoop }"
  ]
  let (_, stP) ← compileLeanMod leanBin tmpDir "V7StructFix" stSrc basePath
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v7_struct_fix"
    #[("V7StructFix", stP)]
    #["stage=pre_replay", "partialFixpointInClaimCone"]
    #["stage=claim_cone", "partialFixpointInClaimCone"] #["Init"]

  -- Negative 7d: escaped `«Lean.ofReduceBool»`
  let (_, escNatP) ← compileLeanMod leanBin tmpDir "V7EscNative"
    "prelude\nimport Init.Prelude\ndef «Lean.ofReduceBool» : Bool := true\n"
    basePath
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v7_esc_native"
    #[("V7EscNative", escNatP)]
    #["stage=pre_replay", "nativeDecideReached"]
    #["stage=claim_cone", "nativeDecideReached"]

  -- Negative 7e: `Lean.trustCompiler`
  let (_, trustP) ← compileLeanMod leanBin tmpDir "V7TrustComp"
    "set_option linter.deprecated false in\ntheorem useTrust : True := Lean.trustCompiler\n"
    basePath
  assertBothReject leanBin oeaBin? tbBin? sysroot tmpDir "v7_trust_comp"
    #[("V7TrustComp", trustP)]
    #["nativeDecideReached", "Lean.trustCompiler"]
    #["stage=claim_cone", "nativeDecideReached"] #["Init"]
  IO.println "V7_LEAN_PASS"

private def metaLine : String :=
  "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}"

private def runNdjsonAndStageTests (tmpDir : System.FilePath) : IO Unit := do
  -- Benign reference 3.1.0 export with Bool, Pair, proj, def, thm, literals
  let benignRef := String.intercalate "\n" [
    metaLine,
    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Bool\"}}",
    "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"false\"}}",
    "{\"in\":3,\"str\":{\"pre\":1,\"str\":\"true\"}}",
    "{\"in\":4,\"str\":{\"pre\":1,\"str\":\"rec\"}}",
    "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"u\"}}",
    "{\"in\":6,\"str\":{\"pre\":0,\"str\":\"Pair\"}}",
    "{\"in\":7,\"str\":{\"pre\":6,\"str\":\"mk\"}}",
    "{\"in\":8,\"str\":{\"pre\":6,\"str\":\"rec\"}}",
    "{\"in\":9,\"str\":{\"pre\":0,\"str\":\"x\"}}",
    "{\"in\":10,\"str\":{\"pre\":0,\"str\":\"get0\"}}",
    "{\"in\":11,\"str\":{\"pre\":0,\"str\":\"lit0\"}}",
    "{\"in\":12,\"str\":{\"pre\":0,\"str\":\"str0\"}}",
    "{\"in\":13,\"num\":{\"pre\":10,\"i\":1}}",
    "{\"il\":1,\"succ\":0}",
    "{\"il\":2,\"param\":5}",
    "{\"il\":3,\"succ\":2}",
    "{\"ie\":0,\"sort\":1}",
    "{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}",
    "{\"ie\":2,\"bvar\":0}",
    "{\"ie\":3,\"const\":{\"name\":6,\"us\":[]}}",
    "{\"ie\":4,\"forallE\":{\"name\":9,\"type\":1,\"body\":3,\"binderInfo\":\"default\"}}",
    "{\"ie\":5,\"forallE\":{\"name\":9,\"type\":3,\"body\":1,\"binderInfo\":\"default\"}}",
    "{\"ie\":6,\"proj\":{\"typeName\":6,\"idx\":0,\"struct\":2}}",
    "{\"ie\":7,\"lam\":{\"name\":9,\"type\":3,\"body\":6,\"binderInfo\":\"default\"}}",
    "{\"ie\":8,\"natVal\":\"0\"}",
    "{\"ie\":9,\"natVal\":\"10\"}",
    "{\"ie\":10,\"strVal\":\"\\\\ud800 \\uD83D\\uDE00 \\\\\\\\ud800\"}",
    "{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[1],\"ctors\":[2,3],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":2,\"levelParams\":[],\"type\":1,\"induct\":1,\"cidx\":0,\"numParams\":0,\"numFields\":0,\"isUnsafe\":false},{\"name\":3,\"levelParams\":[],\"type\":1,\"induct\":1,\"cidx\":1,\"numParams\":0,\"numFields\":0,\"isUnsafe\":false}],\"recs\":[{\"name\":4,\"levelParams\":[],\"type\":0,\"all\":[1],\"numParams\":0,\"numIndices\":0,\"numMotives\":1,\"numMinors\":2,\"rules\":[{\"ctor\":2,\"nfields\":0,\"rhs\":1},{\"ctor\":3,\"nfields\":0,\"rhs\":1}],\"k\":false,\"isUnsafe\":false}]}}",
    "{\"inductive\":{\"types\":[{\"name\":6,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[6],\"ctors\":[7],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":7,\"levelParams\":[],\"type\":4,\"induct\":6,\"cidx\":0,\"numParams\":0,\"numFields\":1,\"isUnsafe\":false}],\"recs\":[{\"name\":8,\"levelParams\":[],\"type\":0,\"all\":[6],\"numParams\":0,\"numIndices\":0,\"numMotives\":1,\"numMinors\":1,\"rules\":[{\"ctor\":7,\"nfields\":1,\"rhs\":2}],\"k\":false,\"isUnsafe\":false}]}}",
    "{\"def\":{\"name\":10,\"levelParams\":[],\"type\":5,\"value\":7,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[10]}}",
    "{\"def\":{\"name\":11,\"levelParams\":[],\"type\":1,\"value\":8,\"hints\":{\"regular\":1},\"all\":[11]}}",
    "{\"thm\":{\"name\":12,\"levelParams\":[],\"type\":1,\"value\":10,\"all\":[12]}}"
  ]
  assertNdjsonPass tmpDir "v3_v5_benign_ref" benignRef

  -- V3: dual-kind, dup keys (direct/Unicode), -0, NaN, CR, dangling refs,
  -- contradictory nested fields, mixed dialect, depth bomb, missing meta
  let v3Base := String.intercalate "\n" [
    metaLine,
    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"T\"}}",
    "{\"il\":1,\"succ\":0}",
    "{\"ie\":0,\"sort\":1}"
  ]
  assertNdjsonReject tmpDir "v3_dual_kind"
    (v3Base ++ "\n{\"def\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0},\"thm\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0}}")
    "v3_multiple_record_kinds"
  assertNdjsonReject tmpDir "v3_dup_direct"
    (v3Base ++ "\n{\"def\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0,\"type\":0}}")
    "v3_duplicate_json_key"
  assertNdjsonReject tmpDir "v3_dup_unicode"
    (v3Base ++ "\n{\"def\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0},\"d\\u0065f\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0}}")
    "v3_duplicate_json_key"
  assertNdjsonReject tmpDir "v3_neg_zero"
    (v3Base ++ "\n{\"ie\":-0,\"sort\":1}")
    "v3_non_canonical_int"
  assertNdjsonReject tmpDir "v3_nan"
    (v3Base ++ "\n{\"ie\":NaN,\"sort\":1}")
    "v3_non_canonical_int"
  assertNdjsonReject tmpDir "v3_dangling"
    (v3Base ++ "\n{\"def\":{\"name\":99,\"levelParams\":[],\"type\":0,\"value\":0}}")
    "v3_dangling_reference"
  assertNdjsonReject tmpDir "v3_contradictory_nested"
    (v3Base ++ "\n{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[1],\"ctors\":[],\"isNested\":false,\"numNested\":1}],\"ctors\":[],\"recs\":[]}}")
    "v3_contradictory_nested_fields"
  assertNdjsonReject tmpDir "v3_mixed_dialect"
    (v3Base ++ "\n{\"in\":2,\"num\":{\"pre\":1,\"i\":0}}\n{\"in\":3,\"num\":{\"pre\":1,\"num\":0}}")
    "v3_malformed_decl_schema"
  assertNdjsonReject tmpDir "v3_missing_meta"
    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}"
    "v3_malformed_decl_schema"

  -- V1 NDJSON: polymorphic Bool.true and flattened dot `Bool.true`
  assertNdjsonReject tmpDir "v1_ndjson_flat_dot"
    (metaLine ++ "\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Bool.true\"}}\n{\"il\":1,\"succ\":0}\n{\"ie\":0,\"sort\":1}\n{\"def\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0}}")
    "v1_export_bool_true_invariant"

  -- V2 NDJSON: non-prefixed ctor `Mk` on `Cov`
  assertNdjsonReject tmpDir "v2_ndjson_non_prefixed"
    (String.intercalate "\n" [
      metaLine,
      "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Cov\"}}",
      "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"Mk\"}}",
      "{\"il\":1,\"succ\":0}",
      "{\"ie\":0,\"sort\":1}",
      "{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}",
      "{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[1],\"ctors\":[2],\"numNested\":0}],\"ctors\":[{\"name\":2,\"levelParams\":[],\"type\":1,\"induct\":1,\"cidx\":0,\"numParams\":0,\"numFields\":0}],\"recs\":[]}}"
    ])
    "v2_non_prefixed_ctor"

  -- V4 NDJSON: `imax 0 u` in ctor return level
  assertNdjsonReject tmpDir "v4_ndjson_imax_0_u"
    (String.intercalate "\n" [
      metaLine,
      "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"u\"}}",
      "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"Foo\"}}",
      "{\"in\":3,\"str\":{\"pre\":2,\"str\":\"mk\"}}",
      "{\"il\":1,\"param\":1}",
      "{\"il\":2,\"succ\":1}",
      "{\"il\":3,\"imax\":[0,1]}",
      "{\"ie\":0,\"sort\":2}",
      "{\"ie\":1,\"const\":{\"name\":2,\"us\":[3]}}",
      "{\"inductive\":{\"types\":[{\"name\":2,\"levelParams\":[1],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[2],\"ctors\":[3],\"numNested\":0}],\"ctors\":[{\"name\":3,\"levelParams\":[1],\"type\":1,\"induct\":2,\"cidx\":0,\"numParams\":0,\"numFields\":0}],\"recs\":[]}}"
    ])
    "v4_unnormalized_imax_zero"

  -- V5 NDJSON (raw bytes, UTF-8 BOM, invalid UTF-8, U+2028/U+2029/U+0085,
  -- bare CR, surrogates with backslash parity, natVal grammar) + stage wiring
  let pyDriver := String.intercalate "\n" [
    "import json, subprocess, sys",
    "from pathlib import Path",
    "sys.path.insert(0, 'trusted/audit')",
    "import check_trusted as ct",
    "meta = b'{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\\n'",
    "def codes(b):",
    "    return [f['code'] for f in ct.validate_export_ndjson_strict(b)]",
    "# Strict bytes enforcement",
    "try:",
    "    ct.validate_export_ndjson_strict('{}')",
    "    raise AssertionError('str input must raise TypeError')",
    "except TypeError:",
    "    pass",
    "# V5 positive controls: valid pair, even backslashes, canonical natVal",
    "assert codes(meta + rb'{\"ie\":0,\"strVal\":\"\\\\ud800 \\\\\\\\ud800 \\uD83D\\uDE00\"}' + b'\\n{\"ie\":1,\"natVal\":\"0\"}\\n{\"ie\":2,\"natVal\":\"10\"}\\n') == []",
    "# V5 negative controls",
    "assert 'v5_invalid_utf8' in codes(b'\\xef\\xbb\\xbf' + meta)",
    "assert 'v5_invalid_utf8' in codes(meta + b'\\xff\\xfe\\n')",
    "assert 'v5_invalid_utf8' in codes(meta + b'{\"ie\":0,\"strVal\":\"\\xed\\xa0\\x80\"}\\n')",
    "assert 'v5_raw_unicode_line_separator' in codes(meta + '{\"ie\":0,\"strVal\":\"a\\u2028b\"}\\n'.encode('utf-8'))",
    "assert 'v5_raw_unicode_line_separator' in codes(meta + '{\"ie\":0,\"strVal\":\"a\\u2029b\"}\\n'.encode('utf-8'))",
    "assert 'v5_raw_unicode_line_separator' in codes(meta + '{\"ie\":0,\"strVal\":\"a\\u0085b\"}\\n'.encode('utf-8'))",
    "assert 'v3_embedded_cr' in codes(meta + b'{\"ie\":0,\"strVal\":\"a\\rb\"}\\n')",
    "assert 'v5_lone_high_surrogate' in codes(meta + rb'{\"ie\":0,\"strVal\":\"\\ud800\"}' + b'\\n')",
    "assert 'v5_lone_high_surrogate' in codes(meta + rb'{\"ie\":0,\"strVal\":\"\\uD800\"}' + b'\\n')",
    "assert 'v5_lone_low_surrogate' in codes(meta + rb'{\"ie\":0,\"strVal\":\"\\udc00\"}' + b'\\n')",
    "assert 'v5_lone_low_surrogate' in codes(meta + rb'{\"ie\":0,\"strVal\":\"\\udc00\\ud800\"}' + b'\\n')",
    "assert 'v5_lone_high_surrogate' in codes(meta + rb'{\"ie\":0,\"strVal\":\"\\\\\\ud800\"}' + b'\\n')",
    "assert 'v5_lone_high_surrogate' in codes(meta + rb'{\"ie\":0,\"strVal\":\"\\\\\\\\\\ud800\"}' + b'\\n')",
    "assert 'v5_lone_high_surrogate' in codes(meta + rb'{\"ie\":0,\"strVal\":\"x\\\"\\ud800\"}' + b'\\n')",
    "assert 'v5_lone_high_surrogate' in codes(meta + rb'{\"\\ud800\":1}' + b'\\n')",
    "for bad_nat in [b'\"1_0\"', b'\"01\"', b'\"+1\"', b'\"-1\"', b'\" 1\"', b'\"\"', b'10', '\"\\u0661\\u0660\"'.encode('utf-8')]:",
    "    assert 'v5_non_canonical_natval' in codes(meta + b'{\"ie\":0,\"natVal\":' + bad_nat + b'}\\n'), bad_nat",
    "# Deep nesting DoS",
    "assert 'v3_nesting_depth_exceeded' in codes(meta + b'[' * 200 + b']' * 200 + b'\\n')",
    "# Structured stage wiring checks",
    "assert ct.extract_failure_stage('policy:stage=pre_replay rejected') == 'pre_replay'",
    "assert ct.extract_failure_stage('policy:stage=claim_cone [partialFixpointInClaimCone]') == 'claim_cone'",
    "assert ct.extract_failure_stage('policy:stage=spec_vacuity rejected') == 'spec_vacuity'",
    "assert ct.extract_failure_stage('bad export', 'export_ndjson') == 'export_ndjson'",
    "f1 = ct.Failure(1, 'olean-audit', 'olean-audit rejected: [v1BoolTrueBadLevels] stage=pre_replay: bad')",
    "assert f1.stage == 'pre_replay' and f1.to_diagnostic()['stage'] == 'pre_replay'",
    "f2 = ct.Failure(1, 'downstream-audit', 'policy:stage=claim_cone [nativeDecideReached]')",
    "assert f2.stage == 'claim_cone' and f2.to_diagnostic()['stage'] == 'claim_cone'",
    "f3 = ct.Failure(1, 'vacuity-audit', '1 vacuity finding')",
    "assert f3.stage == 'spec_vacuity' and f3.to_diagnostic()['stage'] == 'spec_vacuity'",
    "print('PY_NDJSON_STAGE_PASS')"
  ]
  let pyOut ← runCmd "python3" #["-B", "-c", pyDriver]
  assertTrue "py_ndjson_stage"
    (pyOut.exitCode == 0 && containsSub pyOut.stdout "PY_NDJSON_STAGE_PASS")
    s!"rc={pyOut.exitCode} stdout={pyOut.stdout} stderr={pyOut.stderr}"
  IO.println "V3_V5_STAGE_PASS"

def runAllStormAuditTests : IO Unit := do
  let pid ← IO.Process.getPID
  let nanos ← IO.monoNanosNow
  let tmpDir : System.FilePath := s!"/tmp/anneal_storm_audit_{pid}_{nanos}"
  IO.FS.createDirAll tmpDir
  try
    let leanBin := (← IO.getEnv "LEAN").getD "lean"
    let basePath := (← IO.getEnv "LEAN_PATH").getD ""
    let prefOut ← runCmd leanBin #["--print-prefix"]
    assertTrue "print-prefix" (prefOut.exitCode == 0) prefOut.stderr
    let sysroot := prefOut.stdout.trimAscii.toString
    let leancBin : System.FilePath := System.FilePath.mk sysroot / "bin" / "leanc"
    let oeaBin? ← buildAuditorBin leanBin leancBin tmpDir
      "trusted/audit/OleanEnvAuditor.lean" "OleanEnvAuditor"
    let tbBin? ← buildAuditorBin leanBin leancBin tmpDir
      "trusted/audit/TrustedBoundary.lean" "TrustedBoundary"
    runV1Tests leanBin oeaBin? tbBin? sysroot basePath tmpDir
    runV2Tests leanBin oeaBin? tbBin? sysroot basePath tmpDir
    runV4Tests leanBin oeaBin? tbBin? sysroot basePath tmpDir
    runV6Tests leanBin tbBin? sysroot basePath tmpDir
    runV7Tests leanBin oeaBin? tbBin? sysroot basePath tmpDir
    runNdjsonAndStageTests tmpDir
  finally
    IO.FS.removeDirAll tmpDir
  let stillExists ← tmpDir.pathExists
  assertTrue "tmp_cleanup" (!stillExists) s!"temp dir leaked: {tmpDir}"
  IO.println "ALL_7_VECTORS_AND_STAGE_WIRING_PASS"

#eval runAllStormAuditTests

end Anneal.BoolTrueAndCheckerStormAuditTests
