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

/-- The first 400 lines of a verbatim `lean4export` 3.1.0 export of
`Init.Prelude` (Lean 4.36.0): real names, levels, expressions, inductive
blocks with recursors, and definitions. It must validate with zero findings. -/
private def realPreludeExportPrefix : String := r##"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}
{"in":1,"str":{"pre":0,"str":"Bool"}}
{"il":1,"succ":0}
{"ie":0,"sort":1}
{"in":2,"str":{"pre":1,"str":"false"}}
{"in":3,"str":{"pre":1,"str":"true"}}
{"const":{"name":1,"us":[]},"ie":1}
{"in":4,"str":{"pre":1,"str":"rec"}}
{"in":5,"str":{"pre":0,"str":"u"}}
{"il":2,"param":5}
{"in":6,"str":{"pre":0,"str":"motive"}}
{"in":7,"str":{"pre":0,"str":"t"}}
{"ie":2,"sort":2}
{"forallE":{"binderInfo":"default","body":2,"name":7,"type":1},"ie":3}
{"in":8,"str":{"pre":0,"str":"false"}}
{"bvar":0,"ie":4}
{"const":{"name":2,"us":[]},"ie":5}
{"app":{"arg":5,"fn":4},"ie":6}
{"in":9,"str":{"pre":0,"str":"true"}}
{"bvar":1,"ie":7}
{"const":{"name":3,"us":[]},"ie":8}
{"app":{"arg":8,"fn":7},"ie":9}
{"bvar":3,"ie":10}
{"app":{"arg":4,"fn":10},"ie":11}
{"forallE":{"binderInfo":"default","body":11,"name":7,"type":1},"ie":12}
{"forallE":{"binderInfo":"default","body":12,"name":9,"type":9},"ie":13}
{"forallE":{"binderInfo":"default","body":13,"name":8,"type":6},"ie":14}
{"forallE":{"binderInfo":"implicit","body":14,"name":6,"type":3},"ie":15}
{"ie":16,"lam":{"binderInfo":"default","body":7,"name":9,"type":9}}
{"ie":17,"lam":{"binderInfo":"default","body":16,"name":8,"type":6}}
{"ie":18,"lam":{"binderInfo":"default","body":17,"name":6,"type":3}}
{"ie":19,"lam":{"binderInfo":"default","body":4,"name":9,"type":9}}
{"ie":20,"lam":{"binderInfo":"default","body":19,"name":8,"type":6}}
{"ie":21,"lam":{"binderInfo":"default","body":20,"name":6,"type":3}}
{"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[],"name":2,"numFields":0,"numParams":0,"type":1},{"cidx":1,"induct":1,"isUnsafe":false,"levelParams":[],"name":3,"numFields":0,"numParams":0,"type":1}],"recs":[{"all":[1],"isUnsafe":false,"k":false,"levelParams":[5],"name":4,"numIndices":0,"numMinors":2,"numMotives":1,"numParams":0,"rules":[{"ctor":2,"nfields":0,"rhs":18},{"ctor":3,"nfields":0,"rhs":21}],"type":15}],"types":[{"all":[1],"ctors":[2,3],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}
{"in":10,"str":{"pre":0,"str":"PUnit"}}
{"in":11,"str":{"pre":10,"str":"unit"}}
{"const":{"name":10,"us":[2]},"ie":22}
{"in":12,"str":{"pre":10,"str":"rec"}}
{"in":13,"str":{"pre":0,"str":"u_1"}}
{"il":3,"param":13}
{"ie":23,"sort":3}
{"forallE":{"binderInfo":"default","body":23,"name":7,"type":22},"ie":24}
{"in":14,"str":{"pre":0,"str":"unit"}}
{"const":{"name":11,"us":[2]},"ie":25}
{"app":{"arg":25,"fn":4},"ie":26}
{"bvar":2,"ie":27}
{"app":{"arg":4,"fn":27},"ie":28}
{"forallE":{"binderInfo":"default","body":28,"name":7,"type":22},"ie":29}
{"forallE":{"binderInfo":"default","body":29,"name":14,"type":26},"ie":30}
{"forallE":{"binderInfo":"implicit","body":30,"name":6,"type":24},"ie":31}
{"ie":32,"lam":{"binderInfo":"default","body":4,"name":14,"type":26}}
{"ie":33,"lam":{"binderInfo":"default","body":32,"name":6,"type":24}}
{"inductive":{"ctors":[{"cidx":0,"induct":10,"isUnsafe":false,"levelParams":[5],"name":11,"numFields":0,"numParams":0,"type":22}],"recs":[{"all":[10],"isUnsafe":false,"k":false,"levelParams":[13,5],"name":12,"numIndices":0,"numMinors":1,"numMotives":1,"numParams":0,"rules":[{"ctor":11,"nfields":0,"rhs":33}],"type":31}],"types":[{"all":[10],"ctors":[11],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[5],"name":10,"numIndices":0,"numNested":0,"numParams":0,"type":2}]}}
{"in":15,"str":{"pre":0,"str":"Unit"}}
{"const":{"name":10,"us":[1]},"ie":34}
{"def":{"all":[15],"hints":"abbrev","levelParams":[],"name":15,"safety":"safe","type":0,"value":34}}
{"in":16,"str":{"pre":1,"str":"casesOn"}}
{"app":{"arg":5,"fn":7},"ie":35}
{"app":{"arg":8,"fn":27},"ie":36}
{"app":{"arg":27,"fn":10},"ie":37}
{"forallE":{"binderInfo":"default","body":37,"name":9,"type":36},"ie":38}
{"forallE":{"binderInfo":"default","body":38,"name":8,"type":35},"ie":39}
{"forallE":{"binderInfo":"default","body":39,"name":7,"type":1},"ie":40}
{"forallE":{"binderInfo":"implicit","body":40,"name":6,"type":3},"ie":41}
{"const":{"name":4,"us":[2]},"ie":42}
{"app":{"arg":10,"fn":42},"ie":43}
{"app":{"arg":7,"fn":43},"ie":44}
{"app":{"arg":4,"fn":44},"ie":45}
{"app":{"arg":27,"fn":45},"ie":46}
{"ie":47,"lam":{"binderInfo":"default","body":46,"name":9,"type":36}}
{"ie":48,"lam":{"binderInfo":"default","body":47,"name":8,"type":35}}
{"ie":49,"lam":{"binderInfo":"default","body":48,"name":7,"type":1}}
{"ie":50,"lam":{"binderInfo":"implicit","body":49,"name":6,"type":3}}
{"def":{"all":[16],"hints":"abbrev","levelParams":[5],"name":16,"safety":"safe","type":41,"value":50}}
{"in":17,"str":{"pre":15,"str":"unit"}}
{"const":{"name":15,"us":[]},"ie":51}
{"const":{"name":11,"us":[1]},"ie":52}
{"def":{"all":[17],"hints":"abbrev","levelParams":[],"name":17,"safety":"safe","type":51,"value":52}}
{"in":18,"str":{"pre":1,"str":"Internal"}}
{"in":19,"str":{"pre":18,"str":"and"}}
{"in":20,"str":{"pre":19,"str":"match_1"}}
{"in":21,"str":{"pre":0,"str":"x"}}
{"in":22,"str":{"pre":21,"str":"_@"}}
{"in":23,"str":{"pre":22,"str":"Init"}}
{"in":24,"str":{"pre":23,"str":"Prelude"}}
{"in":25,"num":{"i":2579035303,"pre":24}}
{"in":26,"str":{"pre":25,"str":"_hygCtx"}}
{"in":27,"str":{"pre":26,"str":"_hyg"}}
{"in":28,"num":{"i":8,"pre":27}}
{"forallE":{"binderInfo":"default","body":23,"name":28,"type":1},"ie":53}
{"in":29,"str":{"pre":0,"str":"h_1"}}
{"in":30,"str":{"pre":0,"str":"_"}}
{"app":{"arg":5,"fn":27},"ie":54}
{"forallE":{"binderInfo":"default","body":54,"name":30,"type":51},"ie":55}
{"in":31,"str":{"pre":0,"str":"h_2"}}
{"app":{"arg":8,"fn":10},"ie":56}
{"forallE":{"binderInfo":"default","body":56,"name":30,"type":51},"ie":57}
{"forallE":{"binderInfo":"default","body":37,"name":31,"type":57},"ie":58}
{"forallE":{"binderInfo":"default","body":58,"name":29,"type":55},"ie":59}
{"forallE":{"binderInfo":"default","body":59,"name":28,"type":1},"ie":60}
{"forallE":{"binderInfo":"default","body":60,"name":6,"type":53},"ie":61}
{"const":{"name":16,"us":[3]},"ie":62}
{"bvar":4,"ie":63}
{"app":{"arg":4,"fn":63},"ie":64}
{"ie":65,"lam":{"binderInfo":"default","body":64,"name":21,"type":1}}
{"app":{"arg":65,"fn":62},"ie":66}
{"app":{"arg":27,"fn":66},"ie":67}
{"const":{"name":17,"us":[]},"ie":68}
{"app":{"arg":68,"fn":7},"ie":69}
{"app":{"arg":69,"fn":67},"ie":70}
{"app":{"arg":68,"fn":4},"ie":71}
{"app":{"arg":71,"fn":70},"ie":72}
{"ie":73,"lam":{"binderInfo":"default","body":72,"name":31,"type":57}}
{"ie":74,"lam":{"binderInfo":"default","body":73,"name":29,"type":55}}
{"ie":75,"lam":{"binderInfo":"default","body":74,"name":28,"type":1}}
{"ie":76,"lam":{"binderInfo":"default","body":75,"name":6,"type":53}}
{"def":{"all":[20],"hints":"abbrev","levelParams":[13],"name":20,"safety":"safe","type":61,"value":76}}
{"in":32,"str":{"pre":1,"str":"not"}}
{"forallE":{"binderInfo":"default","body":1,"name":21,"type":1},"ie":77}
{"const":{"name":4,"us":[1]},"ie":78}
{"in":33,"num":{"i":2709464109,"pre":24}}
{"in":34,"str":{"pre":33,"str":"_hygCtx"}}
{"in":35,"str":{"pre":34,"str":"_hyg"}}
{"in":36,"num":{"i":6,"pre":35}}
{"ie":79,"lam":{"binderInfo":"default","body":1,"name":36,"type":1}}
{"app":{"arg":79,"fn":78},"ie":80}
{"app":{"arg":8,"fn":80},"ie":81}
{"app":{"arg":5,"fn":81},"ie":82}
{"app":{"arg":4,"fn":82},"ie":83}
{"ie":84,"lam":{"binderInfo":"default","body":83,"name":21,"type":1}}
{"def":{"all":[32],"hints":{"regular":1},"levelParams":[],"name":32,"safety":"safe","type":77,"value":84}}
{"in":37,"str":{"pre":1,"str":"beq"}}
{"in":38,"str":{"pre":0,"str":"a"}}
{"forallE":{"binderInfo":"default","body":77,"name":38,"type":1},"ie":85}
{"in":39,"str":{"pre":0,"str":"b"}}
{"const":{"name":20,"us":[1]},"ie":86}
{"app":{"arg":79,"fn":86},"ie":87}
{"app":{"arg":4,"fn":87},"ie":88}
{"const":{"name":32,"us":[]},"ie":89}
{"app":{"arg":27,"fn":89},"ie":90}
{"ie":91,"lam":{"binderInfo":"default","body":90,"name":30,"type":51}}
{"app":{"arg":91,"fn":88},"ie":92}
{"ie":93,"lam":{"binderInfo":"default","body":27,"name":30,"type":51}}
{"app":{"arg":93,"fn":92},"ie":94}
{"ie":95,"lam":{"binderInfo":"default","body":94,"name":39,"type":1}}
{"ie":96,"lam":{"binderInfo":"default","body":95,"name":38,"type":1}}
{"def":{"all":[37],"hints":{"regular":2},"levelParams":[],"name":37,"safety":"safe","type":85,"value":96}}
{"in":40,"str":{"pre":0,"str":"Nat"}}
{"in":41,"str":{"pre":40,"str":"zero"}}
{"in":42,"str":{"pre":40,"str":"succ"}}
{"const":{"name":40,"us":[]},"ie":97}
{"in":43,"str":{"pre":0,"str":"n"}}
{"forallE":{"binderInfo":"default","body":97,"name":43,"type":97},"ie":98}
{"in":44,"str":{"pre":40,"str":"rec"}}
{"forallE":{"binderInfo":"default","body":2,"name":7,"type":97},"ie":99}
{"in":45,"str":{"pre":0,"str":"zero"}}
{"const":{"name":41,"us":[]},"ie":100}
{"app":{"arg":100,"fn":4},"ie":101}
{"in":46,"str":{"pre":0,"str":"succ"}}
{"in":47,"str":{"pre":0,"str":"n_ih"}}
{"const":{"name":42,"us":[]},"ie":102}
{"app":{"arg":7,"fn":102},"ie":103}
{"app":{"arg":103,"fn":10},"ie":104}
{"forallE":{"binderInfo":"default","body":104,"name":47,"type":28},"ie":105}
{"forallE":{"binderInfo":"default","body":105,"name":43,"type":97},"ie":106}
{"forallE":{"binderInfo":"default","body":11,"name":7,"type":97},"ie":107}
{"forallE":{"binderInfo":"default","body":107,"name":46,"type":106},"ie":108}
{"forallE":{"binderInfo":"default","body":108,"name":45,"type":101},"ie":109}
{"forallE":{"binderInfo":"implicit","body":109,"name":6,"type":99},"ie":110}
{"ie":111,"lam":{"binderInfo":"default","body":7,"name":46,"type":106}}
{"ie":112,"lam":{"binderInfo":"default","body":111,"name":45,"type":101}}
{"ie":113,"lam":{"binderInfo":"default","body":112,"name":6,"type":99}}
{"app":{"arg":4,"fn":7},"ie":114}
{"const":{"name":44,"us":[2]},"ie":115}
{"app":{"arg":10,"fn":115},"ie":116}
{"app":{"arg":27,"fn":116},"ie":117}
{"app":{"arg":7,"fn":117},"ie":118}
{"app":{"arg":4,"fn":118},"ie":119}
{"app":{"arg":119,"fn":114},"ie":120}
{"ie":121,"lam":{"binderInfo":"default","body":120,"name":43,"type":97}}
{"ie":122,"lam":{"binderInfo":"default","body":121,"name":46,"type":106}}
{"ie":123,"lam":{"binderInfo":"default","body":122,"name":45,"type":101}}
{"ie":124,"lam":{"binderInfo":"default","body":123,"name":6,"type":99}}
{"inductive":{"ctors":[{"cidx":0,"induct":40,"isUnsafe":false,"levelParams":[],"name":41,"numFields":0,"numParams":0,"type":97},{"cidx":1,"induct":40,"isUnsafe":false,"levelParams":[],"name":42,"numFields":1,"numParams":0,"type":98}],"recs":[{"all":[40],"isUnsafe":false,"k":false,"levelParams":[5],"name":44,"numIndices":0,"numMinors":2,"numMotives":1,"numParams":0,"rules":[{"ctor":41,"nfields":0,"rhs":113},{"ctor":42,"nfields":1,"rhs":124}],"type":110}],"types":[{"all":[40],"ctors":[41,42],"isRec":true,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":40,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}
{"in":48,"str":{"pre":0,"str":"LT"}}
{"in":49,"str":{"pre":0,"str":"α"}}
{"il":4,"succ":2}
{"ie":125,"sort":4}
{"forallE":{"binderInfo":"default","body":125,"name":49,"type":125},"ie":126}
{"in":50,"str":{"pre":48,"str":"mk"}}
{"in":51,"str":{"pre":0,"str":"lt"}}
{"in":52,"str":{"pre":38,"str":"_@"}}
{"in":53,"str":{"pre":52,"str":"_internal"}}
{"in":54,"str":{"pre":53,"str":"_hyg"}}
{"in":55,"num":{"i":0,"pre":54}}
{"ie":127,"sort":0}
{"forallE":{"binderInfo":"default","body":127,"name":55,"type":7},"ie":128}
{"forallE":{"binderInfo":"default","body":128,"name":55,"type":4},"ie":129}
{"const":{"name":48,"us":[2]},"ie":130}
{"app":{"arg":7,"fn":130},"ie":131}
{"forallE":{"binderInfo":"default","body":131,"name":51,"type":129},"ie":132}
{"forallE":{"binderInfo":"implicit","body":132,"name":49,"type":125},"ie":133}
{"in":56,"str":{"pre":48,"str":"rec"}}
{"app":{"arg":4,"fn":130},"ie":134}
{"forallE":{"binderInfo":"default","body":23,"name":7,"type":134},"ie":135}
{"in":57,"str":{"pre":0,"str":"mk"}}
{"forallE":{"binderInfo":"default","body":127,"name":55,"type":27},"ie":136}
{"forallE":{"binderInfo":"default","body":136,"name":55,"type":7},"ie":137}
{"const":{"name":50,"us":[2]},"ie":138}
{"app":{"arg":27,"fn":138},"ie":139}
{"app":{"arg":4,"fn":139},"ie":140}
{"app":{"arg":140,"fn":7},"ie":141}
{"forallE":{"binderInfo":"default","body":141,"name":51,"type":137},"ie":142}
{"app":{"arg":27,"fn":130},"ie":143}
{"forallE":{"binderInfo":"default","body":28,"name":7,"type":143},"ie":144}
{"forallE":{"binderInfo":"default","body":144,"name":57,"type":142},"ie":145}
{"forallE":{"binderInfo":"implicit","body":145,"name":6,"type":135},"ie":146}
{"forallE":{"binderInfo":"implicit","body":146,"name":49,"type":125},"ie":147}
{"forallE":{"binderInfo":"default","body":127,"name":55,"type":10},"ie":148}
{"forallE":{"binderInfo":"default","body":148,"name":55,"type":27},"ie":149}
{"ie":150,"lam":{"binderInfo":"default","body":114,"name":51,"type":149}}
{"ie":151,"lam":{"binderInfo":"default","body":150,"name":57,"type":142}}
{"ie":152,"lam":{"binderInfo":"default","body":151,"name":6,"type":135}}
{"ie":153,"lam":{"binderInfo":"default","body":152,"name":49,"type":125}}
{"inductive":{"ctors":[{"cidx":0,"induct":48,"isUnsafe":false,"levelParams":[5],"name":50,"numFields":1,"numParams":1,"type":133}],"recs":[{"all":[48],"isUnsafe":false,"k":false,"levelParams":[13,5],"name":56,"numIndices":0,"numMinors":1,"numMotives":1,"numParams":1,"rules":[{"ctor":50,"nfields":1,"rhs":153}],"type":147}],"types":[{"all":[48],"ctors":[50],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[5],"name":48,"numIndices":0,"numNested":0,"numParams":1,"type":126}]}}
{"in":58,"str":{"pre":48,"str":"lt"}}
{"in":59,"str":{"pre":0,"str":"self"}}
{"forallE":{"binderInfo":"instImplicit","body":137,"name":59,"type":134},"ie":154}
{"forallE":{"binderInfo":"implicit","body":154,"name":49,"type":125},"ie":155}
{"ie":156,"proj":{"idx":0,"struct":4,"typeName":48}}
{"ie":157,"lam":{"binderInfo":"instImplicit","body":156,"name":59,"type":134}}
{"ie":158,"lam":{"binderInfo":"default","body":157,"name":49,"type":125}}
{"def":{"all":[58],"hints":"abbrev","levelParams":[5],"name":58,"safety":"safe","type":155,"value":158}}
{"in":60,"str":{"pre":40,"str":"le"}}
{"forallE":{"binderInfo":"default","body":127,"name":55,"type":97},"ie":159}
{"forallE":{"binderInfo":"default","body":159,"name":43,"type":97},"ie":160}
{"in":61,"str":{"pre":60,"str":"refl"}}
{"in":62,"str":{"pre":60,"str":"step"}}
{"const":{"name":60,"us":[]},"ie":161}
{"app":{"arg":4,"fn":161},"ie":162}
{"app":{"arg":4,"fn":162},"ie":163}
{"forallE":{"binderInfo":"implicit","body":163,"name":43,"type":97},"ie":164}
{"in":63,"str":{"pre":0,"str":"m"}}
{"app":{"arg":7,"fn":161},"ie":165}
{"app":{"arg":4,"fn":165},"ie":166}
{"app":{"arg":27,"fn":161},"ie":167}
{"app":{"arg":103,"fn":167},"ie":168}
{"forallE":{"binderInfo":"default","body":168,"name":55,"type":166},"ie":169}
{"forallE":{"binderInfo":"implicit","body":169,"name":63,"type":97},"ie":170}
{"forallE":{"binderInfo":"implicit","body":170,"name":43,"type":97},"ie":171}
{"in":64,"str":{"pre":60,"str":"rec"}}
{"forallE":{"binderInfo":"default","body":127,"name":7,"type":166},"ie":172}
{"forallE":{"binderInfo":"default","body":172,"name":55,"type":97},"ie":173}
{"in":65,"str":{"pre":0,"str":"refl"}}
{"app":{"arg":7,"fn":4},"ie":174}
{"const":{"name":61,"us":[]},"ie":175}
{"app":{"arg":7,"fn":175},"ie":176}
{"app":{"arg":176,"fn":174},"ie":177}
{"in":66,"str":{"pre":0,"str":"step"}}
{"app":{"arg":10,"fn":161},"ie":178}
{"app":{"arg":4,"fn":178},"ie":179}
{"in":67,"str":{"pre":0,"str":"a_ih"}}
{"in":68,"str":{"pre":67,"str":"_@"}}
{"in":69,"str":{"pre":68,"str":"_internal"}}
{"in":70,"str":{"pre":69,"str":"_hyg"}}
{"in":71,"num":{"i":0,"pre":70}}
{"app":{"arg":7,"fn":10},"ie":180}
{"app":{"arg":4,"fn":180},"ie":181}
{"app":{"arg":27,"fn":102},"ie":182}
{"app":{"arg":182,"fn":63},"ie":183}
{"const":{"name":62,"us":[]},"ie":184}
{"bvar":5,"ie":185}
{"app":{"arg":185,"fn":184},"ie":186}
{"app":{"arg":27,"fn":186},"ie":187}
{"app":{"arg":7,"fn":187},"ie":188}
{"app":{"arg":188,"fn":183},"ie":189}
{"forallE":{"binderInfo":"default","body":189,"name":71,"type":181},"ie":190}
{"forallE":{"binderInfo":"default","body":190,"name":55,"type":179},"ie":191}
{"forallE":{"binderInfo":"implicit","body":191,"name":63,"type":97},"ie":192}
{"app":{"arg":63,"fn":161},"ie":193}
{"app":{"arg":4,"fn":193},"ie":194}
{"app":{"arg":7,"fn":63},"ie":195}
{"app":{"arg":4,"fn":195},"ie":196}
{"forallE":{"binderInfo":"default","body":196,"name":7,"type":194},"ie":197}
{"forallE":{"binderInfo":"implicit","body":197,"name":55,"type":97},"ie":198}
{"forallE":{"binderInfo":"default","body":198,"name":66,"type":192},"ie":199}
{"forallE":{"binderInfo":"default","body":199,"name":65,"type":177},"ie":200}
{"forallE":{"binderInfo":"implicit","body":200,"name":6,"type":173},"ie":201}
{"forallE":{"binderInfo":"implicit","body":201,"name":43,"type":97},"ie":202}
{"ie":203,"lam":{"binderInfo":"default","body":7,"name":66,"type":192}}
{"ie":204,"lam":{"binderInfo":"default","body":203,"name":65,"type":177}}
{"ie":205,"lam":{"binderInfo":"default","body":204,"name":6,"type":173}}
{"ie":206,"lam":{"binderInfo":"default","body":205,"name":43,"type":97}}
{"app":{"arg":7,"fn":27},"ie":207}
{"app":{"arg":4,"fn":207},"ie":208}
{"const":{"name":64,"us":[]},"ie":209}
{"app":{"arg":185,"fn":209},"ie":210}
{"app":{"arg":63,"fn":210},"ie":211}
{"app":{"arg":10,"fn":211},"ie":212}
{"app":{"arg":27,"fn":212},"ie":213}
{"app":{"arg":7,"fn":213},"ie":214}
{"app":{"arg":4,"fn":214},"ie":215}
{"app":{"arg":215,"fn":208},"ie":216}
{"ie":217,"lam":{"binderInfo":"default","body":216,"name":55,"type":194}}
{"ie":218,"lam":{"binderInfo":"implicit","body":217,"name":63,"type":97}}
{"ie":219,"lam":{"binderInfo":"default","body":218,"name":66,"type":192}}
{"ie":220,"lam":{"binderInfo":"default","body":219,"name":65,"type":177}}
{"ie":221,"lam":{"binderInfo":"default","body":220,"name":6,"type":173}}
{"ie":222,"lam":{"binderInfo":"default","body":221,"name":43,"type":97}}
{"inductive":{"ctors":[{"cidx":0,"induct":60,"isUnsafe":false,"levelParams":[],"name":61,"numFields":0,"numParams":1,"type":164},{"cidx":1,"induct":60,"isUnsafe":false,"levelParams":[],"name":62,"numFields":2,"numParams":1,"type":171}],"recs":[{"all":[60],"isUnsafe":false,"k":false,"levelParams":[],"name":64,"numIndices":1,"numMinors":2,"numMotives":1,"numParams":1,"rules":[{"ctor":61,"nfields":0,"rhs":206},{"ctor":62,"nfields":2,"rhs":222}],"type":202}],"types":[{"all":[60],"ctors":[61,62],"isRec":true,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":60,"numIndices":1,"numNested":0,"numParams":1,"type":160}]}}
{"in":72,"str":{"pre":40,"str":"lt"}}
{"app":{"arg":103,"fn":161},"ie":223}
{"app":{"arg":4,"fn":223},"ie":224}
{"ie":225,"lam":{"binderInfo":"default","body":224,"name":63,"type":97}}
{"ie":226,"lam":{"binderInfo":"default","body":225,"name":43,"type":97}}
{"def":{"all":[72],"hints":{"regular":1},"levelParams":[],"name":72,"safety":"safe","type":160,"value":226}}
{"in":73,"str":{"pre":0,"str":"instLTNat"}}
{"const":{"name":48,"us":[0]},"ie":227}
{"app":{"arg":97,"fn":227},"ie":228}
{"const":{"name":50,"us":[0]},"ie":229}
{"app":{"arg":97,"fn":229},"ie":230}
{"const":{"name":72,"us":[]},"ie":231}
{"app":{"arg":231,"fn":230},"ie":232}
{"def":{"all":[73],"hints":{"regular":2},"levelParams":[],"name":73,"safety":"safe","type":228,"value":232}}
{"in":74,"str":{"pre":0,"str":"Fin"}}
{"forallE":{"binderInfo":"default","body":0,"name":43,"type":97},"ie":233}
{"in":75,"str":{"pre":74,"str":"mk"}}
{"in":76,"str":{"pre":0,"str":"val"}}
{"in":77,"str":{"pre":0,"str":"isLt"}}
{"const":{"name":58,"us":[0]},"ie":234}
{"app":{"arg":97,"fn":234},"ie":235}
{"const":{"name":73,"us":[]},"ie":236}
{"app":{"arg":236,"fn":235},"ie":237}
{"app":{"arg":4,"fn":237},"ie":238}
{"app":{"arg":7,"fn":238},"ie":239}
{"const":{"name":74,"us":[]},"ie":240}
{"app":{"arg":27,"fn":240},"ie":241}
{"forallE":{"binderInfo":"default","body":241,"name":77,"type":239},"ie":242}
{"forallE":{"binderInfo":"default","body":242,"name":76,"type":97},"ie":243}
{"forallE":{"binderInfo":"implicit","body":243,"name":43,"type":97},"ie":244}
{"in":78,"str":{"pre":74,"str":"rec"}}
{"app":{"arg":4,"fn":240},"ie":245}
{"forallE":{"binderInfo":"default","body":2,"name":7,"type":245},"ie":246}
{"app":{"arg":27,"fn":238},"ie":247}
{"const":{"name":75,"us":[]},"ie":248}
{"app":{"arg":10,"fn":248},"ie":249}
{"app":{"arg":7,"fn":249},"ie":250}
{"app":{"arg":4,"fn":250},"ie":251}
{"app":{"arg":251,"fn":27},"ie":252}
{"forallE":{"binderInfo":"default","body":252,"name":77,"type":247},"ie":253}
{"forallE":{"binderInfo":"default","body":253,"name":76,"type":97},"ie":254}
{"forallE":{"binderInfo":"default","body":28,"name":7,"type":241},"ie":255}
{"forallE":{"binderInfo":"default","body":255,"name":57,"type":254},"ie":256}
{"forallE":{"binderInfo":"implicit","body":256,"name":6,"type":246},"ie":257}
{"forallE":{"binderInfo":"implicit","body":257,"name":43,"type":97},"ie":258}
{"app":{"arg":10,"fn":238},"ie":259}
{"ie":260,"lam":{"binderInfo":"default","body":208,"name":77,"type":259}}
{"ie":261,"lam":{"binderInfo":"default","body":260,"name":76,"type":97}}
{"ie":262,"lam":{"binderInfo":"default","body":261,"name":57,"type":254}}
{"ie":263,"lam":{"binderInfo":"default","body":262,"name":6,"type":246}}
{"ie":264,"lam":{"binderInfo":"default","body":263,"name":43,"type":97}}
{"inductive":{"ctors":[{"cidx":0,"induct":74,"isUnsafe":false,"levelParams":[],"name":75,"numFields":2,"numParams":1,"type":244}],"recs":[{"all":[74],"isUnsafe":false,"k":false,"levelParams":[5],"name":78,"numIndices":0,"numMinors":1,"numMotives":1,"numParams":1,"rules":[{"ctor":75,"nfields":2,"rhs":264}],"type":258}],"types":[{"all":[74],"ctors":[75],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":74,"numIndices":0,"numNested":0,"numParams":1,"type":233}]}}
{"in":79,"str":{"pre":0,"str":"Eq"}}
{"forallE":{"binderInfo":"implicit","body":129,"name":49,"type":23},"ie":265}
{"in":80,"str":{"pre":79,"str":"refl"}}
{"const":{"name":79,"us":[3]},"ie":266}
{"app":{"arg":7,"fn":266},"ie":267}
{"app":{"arg":4,"fn":267},"ie":268}
{"app":{"arg":4,"fn":268},"ie":269}
{"forallE":{"binderInfo":"default","body":269,"name":38,"type":4},"ie":270}
{"forallE":{"binderInfo":"implicit","body":270,"name":49,"type":23},"ie":271}
{"in":81,"str":{"pre":79,"str":"rec"}}
{"app":{"arg":27,"fn":266},"ie":272}
{"app":{"arg":7,"fn":272},"ie":273}
{"app":{"arg":4,"fn":273},"ie":274}
{"forallE":{"binderInfo":"default","body":2,"name":7,"type":274},"ie":275}
{"forallE":{"binderInfo":"default","body":275,"name":55,"type":7},"ie":276}
{"const":{"name":80,"us":[3]},"ie":277}
{"app":{"arg":27,"fn":277},"ie":278}
{"app":{"arg":7,"fn":278},"ie":279}
{"app":{"arg":279,"fn":174},"ie":280}
{"app":{"arg":63,"fn":266},"ie":281}
{"app":{"arg":10,"fn":281},"ie":282}
{"app":{"arg":4,"fn":282},"ie":283}
{"forallE":{"binderInfo":"default","body":181,"name":7,"type":283},"ie":284}
{"forallE":{"binderInfo":"implicit","body":284,"name":55,"type":10},"ie":285}
{"forallE":{"binderInfo":"default","body":285,"name":65,"type":280},"ie":286}
{"forallE":{"binderInfo":"implicit","body":286,"name":6,"type":276},"ie":287}
{"forallE":{"binderInfo":"implicit","body":287,"name":55,"type":4},"ie":288}
{"forallE":{"binderInfo":"implicit","body":288,"name":49,"type":23},"ie":289}
{"ie":290,"lam":{"binderInfo":"default","body":4,"name":65,"type":280}}
{"ie":291,"lam":{"binderInfo":"default","body":290,"name":6,"type":276}}
{"ie":292,"lam":{"binderInfo":"default","body":291,"name":55,"type":4}}
{"ie":293,"lam":{"binderInfo":"implicit","body":292,"name":49,"type":23}}
{"inductive":{"ctors":[{"cidx":0,"induct":79,"isUnsafe":false,"levelParams":[13],"name":80,"numFields":0,"numParams":2,"type":271}],"recs":[{"all":[79],"isUnsafe":false,"k":true,"levelParams":[5,13],"name":81,"numIndices":1,"numMinors":1,"numMotives":1,"numParams":2,"rules":[{"ctor":80,"nfields":0,"rhs":293}],"type":289}],"types":[{"all":[79],"ctors":[80],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[13],"name":79,"numIndices":1,"numNested":0,"numParams":2,"type":265}]}}
{"in":82,"str":{"pre":0,"str":"HEq"}}
{"in":83,"str":{"pre":0,"str":"β"}}
{"forallE":{"binderInfo":"default","body":127,"name":55,"type":4},"ie":294}
{"forallE":{"binderInfo":"implicit","body":294,"name":83,"type":2},"ie":295}
"##

/-- Adversarial NDJSON regression driver run against the production
`validate_export_ndjson_strict`: export-level V1/V2/V4 bypass shapes
(universe-instantiated `Bool.true`, long alias chains, projections hidden
behind definitions, beta/let redexes, projection-of-projection, `mdata`
towers), V3 framing and shared-subterm work amplification, V5 surrogate and
`natVal` corner cases, a core-library false-positive control, and the real
export prefix above (zero findings, under 50 ms). -/
private def pyAdversarialDriver : String := r##"import json, sys, time
sys.path.insert(0, 'trusted/audit')
import check_trusted as ct

META = {'meta': {'format': {'version': '3.1.0'}}}


class Exp:
    """Minimal define-before-use builder for Lean 3.1.0 reference exports."""

    def __init__(self):
        self.recs = [META]
        self.nm = {(): 0}
        self.lv = {}
        self.ex = {}

    def name(self, dotted):
        cur = ()
        for part in dotted.split('.'):
            nxt = cur + (part,)
            if nxt not in self.nm:
                self.nm[nxt] = len(self.nm)
                self.recs.append({'in': self.nm[nxt], 'str': {'pre': self.nm[cur], 'str': part}})
            cur = nxt
        return self.nm[cur]

    def raw_name(self, pre, kind, val):
        idx = len(self.nm)
        self.nm[('raw', idx)] = idx
        self.recs.append({'in': idx, kind: {'pre': pre, ('str' if kind == 'str' else 'i'): val}})
        return idx

    def lvl(self, kind, val):
        key = (kind, json.dumps(val))
        if key not in self.lv:
            self.lv[key] = len(self.lv) + 1
            self.recs.append({'il': self.lv[key], kind: val})
        return self.lv[key]

    def e(self, kind, val, fresh=False):
        key = (kind, json.dumps(val, sort_keys=True))
        if fresh or key not in self.ex:
            idx = len(self.ex)
            self.ex[key if not fresh else ('fresh', idx)] = idx
            self.recs.append({'ie': idx, kind: val})
            return idx
        return self.ex[key]

    def param(self, n):
        return self.lvl('param', self.name(n))

    def succ(self, l):
        return self.lvl('succ', l)

    def sort(self, l):
        return self.e('sort', l)

    def c(self, n, us=()):
        return self.e('const', {'name': self.name(n), 'us': list(us)})

    def app(self, f, *xs):
        for x in xs:
            f = self.e('app', {'fn': f, 'arg': x})
        return f

    def bv(self, i):
        return self.e('bvar', i)

    def pi(self, ty, body):
        return self.e('forallE', {'name': self.name('x'), 'type': ty, 'body': body, 'binderInfo': 'default'})

    def lam(self, ty, body):
        return self.e('lam', {'name': self.name('x'), 'type': ty, 'body': body, 'binderInfo': 'default'})

    def let(self, ty, val, body):
        return self.e('letE', {'name': self.name('y'), 'type': ty, 'value': val, 'body': body, 'nondep': False})

    def proj(self, tn, i, s):
        return self.e('proj', {'typeName': self.name(tn), 'idx': i, 'struct': s})

    def mdata(self, x):
        return self.e('mdata', {'data': {}, 'expr': x}, fresh=True)

    def defn(self, n, ty, val, lps=()):
        self.recs.append({'def': {'name': self.name(n), 'levelParams': [self.name(p) for p in lps], 'type': ty,
                                  'value': val, 'hints': 'abbrev', 'safety': 'safe', 'all': [self.name(n)]}})

    def ind(self, n, ty, ctors, lps=(), nparams=0, extra=None, rec=None):
        nid = self.name(n)
        lp = [self.name(p) for p in lps]
        t = {'name': nid, 'levelParams': lp, 'type': ty, 'numParams': nparams, 'numIndices': 0, 'all': [nid],
             'ctors': [self.name(cn) for cn, _, _ in ctors], 'numNested': 0, 'isRec': False, 'isUnsafe': False,
             'isReflexive': False}
        t.update(extra or {})
        cs = [{'name': self.name(cn), 'levelParams': lp, 'type': cty, 'induct': nid, 'cidx': i, 'numParams': nparams,
               'numFields': nf, 'isUnsafe': False} for i, (cn, cty, nf) in enumerate(ctors)]
        self.recs.append({'inductive': {'types': [t], 'ctors': cs, 'recs': rec or []}})

    def raw(self):
        return ('\n'.join(json.dumps(r) for r in self.recs) + '\n').encode()


def codes(raw):
    return sorted({f['code'] for f in ct.validate_export_ndjson_strict(raw)})


FAILS = []


def expect(label, raw, code=None):
    got = codes(raw)
    ok = (not got) if code is None else (code in got)
    if not ok:
        FAILS.append(f'{label}: expected {code or "accept"}, got {got}')


def nat_s1_s2():
    x = Exp()
    t1 = x.sort(x.succ(0))
    nat = x.c('Nat')
    x.ind('Nat', t1, [('Nat.zero', nat, 0)])
    for s in ('S1', 'S2'):
        x.ind(s, t1, [(s + '.mk', x.pi(nat, x.c(s)), 1)])
    return x, nat, x.app(x.c('S2.mk'), x.c('Nat.zero'))


# ---------------- V1 (export-level Bool provenance) ----------------
x = Exp(); b = x.c('Bool'); t1 = x.sort(x.succ(0))
x.ind('Bool', t1, [('Bool.false', b, 0), ('Bool.true', b, 0)])
expect('v1_benign_bool', x.raw())
x = Exp(); b = x.c('Bool'); t1 = x.sort(x.succ(0))
x.ind('Bool', t1, [('Bool.false', b, 0), ('Bool.true', b, 0)], lps=('u',))
expect('v1_poly_bool_family', x.raw(), 'v1_export_bool_true_invariant')
x = Exp(); u = x.param('u')
x.defn('useBT', x.sort(x.succ(0)), x.c('Bool.true', [u]), lps=('u',))
expect('v1_poly_bool_true_reference', x.raw(), 'v1_export_bool_true_invariant')
x = Exp(); nat = x.c('Nat'); x.ind('Nat', x.sort(x.succ(0)), [('Nat.zero', nat, 0)])
x.defn('Foo.Bool.true', nat, x.c('Nat.zero'))
expect('v1_nested_shadow', x.raw(), 'v1_export_bool_true_invariant')
x = Exp(); nat = x.c('Nat'); x.ind('Nat', x.sort(x.succ(0)), [('Nat.zero', nat, 0)])
pv = x.name('_private.M'); n0 = len(x.nm); x.nm[('_private', 'M', 0)] = n0
x.recs.append({'in': n0, 'num': {'pre': pv, 'i': 0}})
for part in ('Bool', 'true'):
    nid = len(x.nm); x.nm[('_p', part, nid)] = nid
    x.recs.append({'in': nid, 'str': {'pre': n0, 'str': part}}); n0 = nid
x.recs.append({'def': {'name': n0, 'levelParams': [], 'type': nat, 'value': x.c('Nat.zero'), 'hints': 'abbrev',
                       'safety': 'safe'}})
expect('v1_private_num_shadow', x.raw(), 'v1_export_bool_true_invariant')

# ---------------- V2 (nested containers, proj, recursors) ----------------
def nested_alias(hops):
    x = Exp(); t1 = x.sort(x.succ(0)); covty = x.pi(t1, t1)
    x.ind('Cov', covty, [('Mk', x.pi(t1, x.pi(x.bv(0), x.app(x.c('Cov'), x.bv(1)))), 1)], nparams=1)
    x.defn('A0', covty, x.lam(t1, x.app(x.c('Cov'), x.bv(0))))
    for i in range(1, hops + 1):
        x.defn(f'A{i}', covty, x.lam(t1, x.app(x.c(f'A{i - 1}'), x.bv(0))))
    tree = x.c('Tree')
    x.ind('Tree', t1, [('Tree.node', x.pi(x.app(x.c(f'A{hops}'), tree), tree), 1)], extra={'numNested': 1, 'isRec': True})
    return x.raw()
expect('v2_alias_nested_5', nested_alias(5), 'v2_nested_container_non_prefixed_ctor')
expect('v2_alias_nested_1100', nested_alias(1100), 'v2_nested_container_non_prefixed_ctor')
x = Exp(); x.defn('_nested.Cov_1', x.sort(x.succ(0)), x.sort(0))
expect('v2_nested_name_collision', x.raw(), 'v2_nested_name_collision')

x, nat, mk2 = nat_s1_s2()
x.defn('good', nat, x.proj('S1', 0, x.app(x.c('S1.mk'), x.c('Nat.zero'))))
expect('v2_benign_proj', x.raw())
x, nat, mk2 = nat_s1_s2(); x.defn('bad', nat, x.proj('S1', 0, mk2))
expect('v2_proj_direct', x.raw(), 'v2_proj_integrity')
x, nat, mk2 = nat_s1_s2(); s2 = x.c('S2'); x.defn('a0', s2, mk2)
for i in range(1, 41):
    x.defn(f'a{i}', s2, x.c(f'a{i - 1}'))
x.defn('bad', nat, x.proj('S1', 0, x.c('a40')))
expect('v2_proj_40_hop_def_chain', x.raw(), 'v2_proj_integrity')
x, nat, mk2 = nat_s1_s2(); s2 = x.c('S2')
x.defn('idS2', x.pi(s2, s2), x.lam(s2, x.bv(0)))
x.defn('bad', nat, x.proj('S1', 0, x.app(x.c('idS2'), mk2)))
expect('v2_proj_identity_def', x.raw(), 'v2_proj_integrity')
x, nat, mk2 = nat_s1_s2(); s2 = x.c('S2')
x.defn('bad', nat, x.proj('S1', 0, x.app(x.lam(s2, x.bv(0)), mk2)))
expect('v2_proj_inline_beta', x.raw(), 'v2_proj_integrity')
x, nat, mk2 = nat_s1_s2(); s2 = x.c('S2')
x.ind('S3', x.sort(x.succ(0)), [('S3.mk', x.pi(s2, x.c('S3')), 1)])
x.defn('bad', nat, x.proj('S1', 0, x.proj('S3', 0, x.app(x.c('S3.mk'), mk2))))
expect('v2_proj_of_proj', x.raw(), 'v2_proj_integrity')
x, nat, mk2 = nat_s1_s2(); s2 = x.c('S2')
x.defn('bad', nat, x.proj('S1', 0, x.let(s2, mk2, x.bv(0))))
expect('v2_proj_let_in_scrutinee', x.raw(), 'v2_proj_integrity')
x, nat, mk2 = nat_s1_s2(); s2 = x.c('S2')
x.defn('bad', nat, x.let(s2, mk2, x.proj('S1', 0, x.bv(0))))
expect('v2_proj_let_bound', x.raw(), 'v2_proj_integrity')
x, nat, mk2 = nat_s1_s2()
x.defn('bad', nat, x.proj('S1', 0, x.app(x.c('Ghost.mk'), x.c('Nat.zero'))))
expect('v2_proj_onto_undeclared_ctor', x.raw(), 'v3_dangling_reference')
x, nat, mk2 = nat_s1_s2(); cur = mk2
for _ in range(300):
    cur = x.mdata(cur)
x.defn('bad', nat, x.proj('S1', 0, cur))
expect('v2_proj_300_mdata', x.raw(), 'v2_proj_integrity')
x = Exp(); t1 = x.sort(x.succ(0)); a = x.c('A'); bb = x.c('B')
x.ind('B', t1, [('B.mk', bb, 0)])
x.ind('A', t1, [('A.mk', a, 0)], rec=[{'name': x.name('A.rec'), 'levelParams': [], 'type': t1, 'all': [x.name('A')],
      'numParams': 0, 'numIndices': 0, 'numMotives': 1, 'numMinors': 1, 'k': False, 'isUnsafe': False,
      'rules': [{'ctor': x.name('B.mk'), 'nfields': 0, 'rhs': bb}]}])
expect('v2_malformed_rec_rules', x.raw(), 'v2_malformed_rec_rules')

# ---------------- V4 (universe levels) ----------------
def lvl_def(build):
    x = Exp(); u = x.param('u'); l = build(x, u)
    x.defn('d', x.sort(x.succ(l)), x.sort(l), lps=('u',)); return x.raw()
expect('v4_disguised_max00', lvl_def(lambda x, u: x.lvl('imax', [x.lvl('max', [0, 0]), u])), 'v4_unnormalized_imax_zero')
expect('v4_disguised_imax_u0', lvl_def(lambda x, u: x.lvl('imax', [x.lvl('imax', [u, 0]), u])), 'v4_unnormalized_imax_zero')
expect('v4_nested_imax0', lvl_def(lambda x, u: x.lvl('imax', [0, x.lvl('imax', [0, u])])), 'v4_unnormalized_imax_zero')
x = Exp(); u, v = x.param('u'), x.param('v')
x.ind('Sw', x.sort(x.succ(x.lvl('max', [u, v]))), [('Sw.mk', x.c('Sw', [v, u]), 0)], lps=('u', 'v'))
expect('v4_swapped_ctor_levels', x.raw(), 'v4_non_canonical_ctor_return_level')
x = Exp(); u = x.param('u'); x.defn('dup', x.sort(x.succ(u)), x.sort(u), lps=('u', 'u'))
expect('v4_duplicate_level_param', x.raw(), 'v4_duplicate_level_param')
x = Exp(); v = x.param('v'); x.defn('und', x.sort(x.succ(v)), x.sort(v), lps=('u',))
expect('v4_undeclared_level_param', x.raw(), 'v4_undeclared_level_param')
def imax_alias(hops):
    x = Exp(); la, lb = x.param('a'), x.param('b'); im = x.lvl('imax', [la, lb])
    x.defn('I0', x.sort(x.succ(im)), x.sort(im), lps=('a', 'b'))
    for i in range(1, hops + 1):
        x.defn(f'I{i}', x.sort(x.succ(im)), x.c(f'I{i - 1}', [la, lb]), lps=('a', 'b'))
    u = x.param('u')
    x.defn('Use', x.sort(x.succ(x.succ(u))), x.c(f'I{hops}', [0, u]), lps=('u',))
    return x.raw()
expect('v4_alias_sort_imax', imax_alias(0), 'v4_unnormalized_imax_zero')
expect('v4_alias_sort_imax_600', imax_alias(600), 'v4_unnormalized_imax_zero')
# False-positive control: a constant whose universe argument only becomes
# `imax 0 v` after instantiation (the shape of core `Lean.Order.instOrderPi`).
x = Exp(); w = x.param('w'); x.ind('PO', x.sort(x.succ(0)), [('PO.mk', x.c('PO', [w]), 0)], lps=('w',))
la, lb = x.param('a'), x.param('b'); im = x.lvl('imax', [la, lb])
x.defn('inst', x.c('PO', [im]), x.c('PO.mk', [im]), lps=('a', 'b'))
v = x.param('v'); x.defn('use', x.c('PO', [v]), x.c('inst', [0, v]), lps=('v',))
got = codes(x.raw())
if 'v4_unnormalized_imax_zero' in got:
    FAILS.append(f'v4_const_level_instantiation_fp: {got}')

# ---------------- V3 (framing, schema, DoS) ----------------
m = (json.dumps(META) + '\n').encode()
for lbl, val in (('float_id', b'1.0'), ('bool_id', b'true'), ('infinity_id', b'Infinity'), ('neg_inf_id', b'-Infinity')):
    expect('v3_' + lbl, m + b'{"ie":' + val + b',"strVal":"a"}\n', 'v3_non_canonical_int')
deep = b'{"ie":0,"mdata":{"data":' + b'{"k":' * 6 + b'{"a":1,"\\u0061":2}' + b'}' * 6 + b',"expr":0}}\n'
expect('v3_dup_key_7_deep_unicode', m + deep, 'v3_duplicate_json_key')
x = Exp(); x.ind('T', x.sort(x.succ(0)), [], extra={'isNested': True})
expect('v3_isnested_true_numnested_0', x.raw(), 'v3_contradictory_nested_fields')
expect('v3_duplicate_id', m + b'{"ie":0,"strVal":"a"}\n{"ie":0,"strVal":"b"}\n', 'v3_malformed_decl_schema')
expect('v3_trailing_garbage', m + b'{"ie":0,"strVal":"a"} x\n', 'v3_malformed_decl_schema')
expect('v3_empty_middle_line', m + b'\n{"ie":0,"strVal":"a"}\n', 'v3_malformed_decl_schema')
expect('v3_trailing_bare_cr_at_eof', m + b'{"ie":0,"strVal":"a"}\r', 'v3_embedded_cr')
expect('v3_crlf_accepted', m.replace(b'\n', b'\r\n') + b'{"ie":0,"strVal":"a"}\r\n')
# Linear-time sharing: a valid 20k-node subterm shared by 2000 decls must
# validate in linear time (< 2 s) without quadratic blowup or false positives.
x = Exp(); t1 = x.sort(x.succ(0)); nat = x.c('Nat'); x.ind('Nat', t1, [('Nat.zero', nat, 0)])
f = x.lam(nat, x.bv(0)); cur = x.c('Nat.zero')
for _ in range(20000):
    cur = x.app(f, cur)
for k in range(2000):
    x.defn(f'd{k}', nat, cur)
t0 = time.monotonic(); got = codes(x.raw()); dt = time.monotonic() - t0
if got or dt > 2.0:
    FAILS.append(f'v3_shared_subterm_linear: {got} in {dt:.2f}s')
# Reduction-amplification DoS: 2000 distinct proj scrutinees each forcing a
# 3000-step beta reduction must fail closed on the global linear work budget.
x, nat, s2v = nat_s1_s2()
s1 = x.c('S1'); s1v = x.app(x.c('S1.mk'), x.c('Nat.zero'))
idf = x.lam(s1, x.bv(0)); base = s1v
for _ in range(3000):
    base = x.app(idf, base)
for k in range(2000):
    scr = x.app(idf, base) if k == 0 else x.e('app', {'fn': idf, 'arg': base}, fresh=True)
    x.defn(f'p{k}', nat, x.proj('S1', 0, scr))
t0 = time.monotonic(); got = codes(x.raw()); dt = time.monotonic() - t0
if 'v3_analysis_budget_exceeded' not in got or dt > 10.0:
    FAILS.append(f'v3_work_budget_exhausted_dos: {got} in {dt:.2f}s')

# ---------------- V5 (surrogates, natVal) ----------------
expect('v5_high_then_bmp', m + rb'{"ie":0,"strVal":"\ud800\u0041"}' + b'\n', 'v5_lone_high_surrogate')
expect('v5_high_at_end', m + rb'{"ie":0,"strVal":"ab\ud800"}' + b'\n', 'v5_lone_high_surrogate')
for bad in (b'"0_0"', b'"00"', b'"+0"', b'"-0"', b'"0 "', rb'"\u0031\u0030"'):
    expect('v5_natval_' + bad.decode(), m + b'{"ie":0,"natVal":' + bad + b'}\n', 'v5_non_canonical_natval')

# ---------------- A1 hardening regressions ----------------
# V2: let-bound 4150-hop def chain (exhausted bound_e fails closed)
x, nat, s2v = nat_s1_s2()
x.defn('d0', x.c('S2'), s2v)
for i in range(1, 4150):
    x.defn(f'd{i}', x.c('S2'), x.c(f'd{i - 1}'))
x.defn('boom', nat, x.let(x.c('S1'), x.c('d4149'), x.proj('S1', 0, x.bv(0))))
expect('a1_let_4150hop_exhausted', x.raw(), 'v2_proj_integrity')
# V2: closed def lambda wrapper applyProj (S2.mk 0) and let-forwarded applyProj
x, nat, s2v = nat_s1_s2()
x.defn('applyProj', x.pi(x.c('S1'), nat), x.lam(x.c('S1'), x.proj('S1', 0, x.bv(0))))
x.defn('boom', nat, x.app(x.c('applyProj'), s2v))
expect('a1_def_apply_proj_beta', x.raw(), 'v2_proj_integrity')
x, nat, s2v = nat_s1_s2()
x.defn('applyProj', x.pi(x.c('S1'), nat), x.lam(x.c('S1'), x.proj('S1', 0, x.bv(0))))
x.defn('boom', nat, x.let(x.c('S1'), s2v, x.app(x.c('applyProj'), x.bv(0))))
expect('a1_let_def_apply_proj', x.raw(), 'v2_proj_integrity')
# V2: unapplied ctor bound in let and applied inside proj scrutinee
x, nat, _ = nat_s1_s2()
x.defn('boom', nat, x.let(x.pi(nat, x.c('S2')), x.c('S2.mk'), x.proj('S1', 0, x.app(x.bv(0), x.c('Nat.zero')))))
expect('a1_let_unapplied_ctor', x.raw(), 'v2_proj_integrity')
# V2: 260-arg lambda spine exceeds old 256 cap
x, nat, s2v = nat_s1_s2()
cur = x.proj('S1', 0, x.bv(0))
for _ in range(260):
    cur = x.lam(nat, cur)
for _ in range(259):
    cur = x.app(cur, x.c('Nat.zero'))
cur = x.app(cur, s2v)
x.defn('boom', nat, cur)
expect('a1_260arg_lam_spine', x.raw(), 'v2_proj_integrity')
# V2: non-safe def hiding S2.mk 0 in proj
x, nat, s2v = nat_s1_s2()
x.recs.append({'def': {'name': x.name('uWrap'), 'levelParams': [], 'type': x.c('S1'),
                       'value': s2v, 'safety': 'un' + 'safe', 'all': [x.name('uWrap')]}})
x.defn('boom', nat, x.proj('S1', 0, x.c('uWrap')))
expect('a1_nonsafe_def_proj', x.raw(), 'v2_proj_integrity')
# V2: private flattened-dot ctor `_private.Evil.0.«Cov.Mk»` rejected
x = Exp(); t1 = x.sort(x.succ(0))
p0 = x.name('_private.Evil')
p1 = x.raw_name(p0, 'num', 0)
flat_c = x.raw_name(p1, 'str', 'Cov.Mk')
cov_id = x.name('Cov')
x.recs.append({'inductive': {
    'types': [{'name': cov_id, 'levelParams': [], 'type': x.pi(t1, t1), 'numParams': 1, 'numIndices': 0,
               'all': [cov_id], 'ctors': [flat_c], 'numNested': 0}],
    'ctors': [{'name': flat_c, 'levelParams': [], 'type': x.pi(t1, x.app(x.c('Cov'), x.bv(0))),
               'induct': cov_id, 'cidx': 0, 'numParams': 1, 'numFields': 0}],
    'recs': []}})
expect('a1_priv_flat_dot_ctor', x.raw(), 'v2_non_prefixed_ctor')
# V2: nested container with private ctor hidden via `let C := Cov; C Tree`
x = Exp(); t1 = x.sort(x.succ(0))
p0 = x.name('_private.M')
p1 = x.raw_name(p0, 'num', 0)
pc1 = x.raw_name(p1, 'str', 'Cov')
pc2 = x.raw_name(pc1, 'str', 'mk')
cov_id = x.name('Cov')
x.recs.append({'inductive': {
    'types': [{'name': cov_id, 'levelParams': [], 'type': x.pi(t1, t1), 'numParams': 1, 'numIndices': 0,
               'all': [cov_id], 'ctors': [pc2], 'numNested': 0}],
    'ctors': [{'name': pc2, 'levelParams': [], 'type': x.pi(t1, x.app(x.c('Cov'), x.bv(0))),
               'induct': cov_id, 'cidx': 0, 'numParams': 1, 'numFields': 0}],
    'recs': []}})
let_cov = x.let(x.pi(t1, t1), x.c('Cov'), x.app(x.bv(0), x.c('Tree')))
x.ind('Tree', t1, [('Tree.node', x.pi(let_cov, x.c('Tree')), 1)], extra={'numNested': 1})
expect('a1_nested_priv_ctor_let', x.raw(), 'v2_nested_container_non_prefixed_ctor')
# V1: Bool with isNested=True without numNested
x = Exp(); b = x.c('Bool'); t1 = x.sort(x.succ(0))
t_id = x.name('Bool'); f_id = x.name('Bool.false'); tr_id = x.name('Bool.true')
x.recs.append({'inductive': {
    'types': [{'name': t_id, 'levelParams': [], 'type': t1, 'numParams': 0, 'numIndices': 0,
               'all': [t_id], 'ctors': [f_id, tr_id], 'isNested': True}],
    'ctors': [{'name': f_id, 'levelParams': [], 'type': b, 'induct': t_id, 'cidx': 0, 'numParams': 0, 'numFields': 0},
              {'name': tr_id, 'levelParams': [], 'type': b, 'induct': t_id, 'cidx': 1, 'numParams': 0, 'numFields': 0}],
    'recs': []}})
expect('a1_bool_isnested_true', x.raw(), 'v1_export_bool_true_invariant')
# V2: duplicate entries in inductive.all
x = Exp(); t1 = x.sort(x.succ(0)); tid = x.name('T')
x.ind('T', t1, [('T.mk', x.c('T'), 0)], extra={'all': [tid, tid]})
expect('a1_dup_ind_all', x.raw(), 'v2_inductive_metadata_mismatch')
# V2: recursor missing inductive levelParams
x = Exp(); u = x.param('u')
rec = [{'name': x.name('F.rec'), 'levelParams': [], 'type': x.sort(0), 'all': [x.name('F')],
        'numParams': 0, 'numIndices': 0, 'numMotives': 1, 'numMinors': 1,
        'rules': [{'ctor': x.name('F.mk'), 'nfields': 0, 'rhs': x.sort(0)}], 'k': False}]
x.ind('F', x.sort(x.succ(u)), [('F.mk', x.c('F', [u]), 0)], lps=('u',), rec=rec)
expect('a1_rec_missing_ind_lps', x.raw(), 'v2_malformed_rec_rules')
# V4: opaque & inductive Sort (imax a b) instantiated with a = 0
x = Exp(); la, lb, lu = x.param('a'), x.param('b'), x.param('u')
im = x.lvl('imax', [la, lb])
x.recs.append({'opaque': {'name': x.name('OpIm'), 'levelParams': [x.name('a'), x.name('b')],
                          'type': x.sort(x.succ(im)), 'value': x.sort(im), 'isUnsafe': False, 'all': [x.name('OpIm')]}})
x.defn('UseOp', x.sort(x.succ(x.succ(lu))), x.c('OpIm', [0, lu]), lps=('u',))
expect('a1_opaque_sort_imax', x.raw(), 'v4_unnormalized_imax_zero')
x = Exp(); la, lb, lu = x.param('a'), x.param('b'), x.param('u')
im = x.lvl('imax', [la, lb])
x.ind('IndIm', x.sort(im), [], lps=('a', 'b'))
x.defn('UseInd', x.sort(x.succ(lu)), x.c('IndIm', [0, lu]), lps=('u',))
expect('a1_ind_sort_imax', x.raw(), 'v4_unnormalized_imax_zero')

# ---------------- B2: type-directed projection checks ----------------
def ax(x, n, ty):
    x.recs.append({'axiom': {'name': x.name(n), 'levelParams': [], 'type': ty, 'isUnsafe': False}})
# A variable whose binder type is S2, projected as S1 (no constructor anywhere).
x, nat, mk2 = nat_s1_s2(); s2 = x.c('S2')
x.defn('bad', x.pi(s2, nat), x.lam(s2, x.proj('S1', 0, x.bv(0))))
expect('b2_proj_var_typed_s2', x.raw(), 'v2_proj_integrity')
x, nat, mk2 = nat_s1_s2(); s2 = x.c('S2')
x.defn('bad', x.pi(nat, nat), x.lam(nat, x.lam(s2, x.lam(nat, x.proj('S1', 0, x.bv(1))))))
expect('b2_proj_outer_var_typed_s2', x.raw(), 'v2_proj_integrity')
# Higher-order flow: apply (fun y : S2 => y.1 as S1) (S2.mk 0).
x, nat, mk2 = nat_s1_s2(); s2 = x.c('S2'); fty = x.pi(s2, nat)
x.defn('apply', x.pi(fty, x.pi(s2, nat)), x.lam(fty, x.lam(s2, x.app(x.bv(1), x.bv(0)))))
x.defn('bad', nat, x.app(x.c('apply'), x.lam(s2, x.proj('S1', 0, x.bv(0))), mk2))
expect('b2_proj_higher_order', x.raw(), 'v2_proj_integrity')
# Scrutinee is an axiom (or axiom function) whose declared type is S2.
x, nat, mk2 = nat_s1_s2(); s2 = x.c('S2'); ax(x, 'ax', s2)
x.defn('bad', nat, x.proj('S1', 0, x.c('ax')))
expect('b2_proj_axiom_typed_s2', x.raw(), 'v2_proj_integrity')
x, nat, mk2 = nat_s1_s2(); s2 = x.c('S2'); ax(x, 'mkAx', x.pi(nat, s2))
x.defn('bad', nat, x.proj('S1', 0, x.app(x.c('mkAx'), x.c('Nat.zero'))))
expect('b2_proj_axiom_fn_returning_s2', x.raw(), 'v2_proj_integrity')
# Let-bound constructor reaching applyProj through a 5000-def chain: lambda
# peeling runs out of fuel and must fail closed.
x, nat, mk2 = nat_s1_s2(); s1 = x.c('S1')
x.defn('w0', x.pi(s1, nat), x.lam(s1, x.proj('S1', 0, x.bv(0))))
for i in range(1, 5001):
    x.defn(f'w{i}', x.pi(s1, nat), x.c(f'w{i - 1}'))
x.defn('bad', nat, x.let(s1, mk2, x.app(x.c('w5000'), x.bv(0))))
expect('b2_peel_5000_def_chain', x.raw(), 'v2_proj_integrity')
# False-positive controls: binder typed through an alias of S1, and an
# axiom-typed S1 scrutinee.
x, nat, mk2 = nat_s1_s2(); s1 = x.c('S1'); x.defn('S1a', x.sort(x.succ(0)), s1)
x.defn('ok', x.pi(x.c('S1a'), nat), x.lam(x.c('S1a'), x.proj('S1', 0, x.bv(0))))
ax(x, 'axS1', s1); x.defn('ok2', nat, x.proj('S1', 0, x.c('axS1')))
expect('b2_proj_alias_typed_benign', x.raw())
# Context-explosion DoS: a 30-level DAG whose shared projection sees 2^30
# distinct binder contexts must fail closed quickly.
x, nat, mk2 = nat_s1_s2(); s1 = x.c('S1'); x.defn('S1a', x.sort(x.succ(0)), s1); alt = x.c('S1a')
mterm = x.proj('S1', 0, x.bv(0))
for _ in range(30):
    mterm = x.app(x.app(x.lam(s1, mterm), x.lam(alt, mterm)), x.bv(45))
for _ in range(50):
    mterm = x.lam(nat, mterm)
x.defn('boom', nat, mterm)
t0 = time.monotonic(); got = codes(x.raw()); dt = time.monotonic() - t0
if 'v3_analysis_budget_exceeded' not in got or dt > 10.0:
    FAILS.append(f'b2_context_explosion_dos: {got} in {dt:.2f}s')

# ---------------- A2 hardening regressions ----------------
# V2: function type alias & let-before-forall in axiom type
x, nat, _ = nat_s1_s2(); t1 = x.sort(x.succ(0))
x.defn('FnAlias', t1, x.pi(nat, x.c('S2'))); ax(x, 'mkAx', x.c('FnAlias'))
x.defn('bad', nat, x.proj('S1', 0, x.app(x.c('mkAx'), x.c('Nat.zero'))))
expect('a2_fn_type_alias', x.raw(), 'v2_proj_integrity')
x, nat, _ = nat_s1_s2(); t1 = x.sort(x.succ(0))
ax(x, 'mkAx', x.let(t1, nat, x.pi(x.bv(0), x.c('S2'))))
x.defn('bad', nat, x.proj('S1', 0, x.app(x.c('mkAx'), x.c('Nat.zero'))))
expect('a2_let_before_forall_type', x.raw(), 'v2_proj_integrity')
# V2: 4200-hop binder type alias fails closed on exhaustion
x, nat, _ = nat_s1_s2(); t1 = x.sort(x.succ(0))
x.defn('T0', t1, x.c('S2'))
for i in range(1, 4200):
    x.defn(f'T{i}', t1, x.c(f'T{i - 1}'))
x.defn('bad', x.pi(x.c('T4199'), nat), x.lam(x.c('T4199'), x.proj('S1', 0, x.bv(0))))
expect('a2_4200hop_type_alias_exhausted', x.raw(), 'v2_proj_integrity')
# V2: 150-layer mdata in axiom type & 260-layer mdata in applied lambda
x, nat, _ = nat_s1_s2(); ty = x.pi(nat, x.c('S2'))
for _ in range(150):
    ty = x.mdata(ty)
ax(x, 'mkAx', ty)
x.defn('bad', nat, x.proj('S1', 0, x.app(x.c('mkAx'), x.c('Nat.zero'))))
expect('a2_150_mdata_axiom_type', x.raw(), 'v2_proj_integrity')
x, nat, mk2 = nat_s1_s2(); fn = x.lam(x.c('S1'), x.proj('S1', 0, x.bv(0)))
for _ in range(260):
    fn = x.mdata(fn)
x.defn('bad', nat, x.app(fn, mk2))
expect('a2_260_mdata_peel_lam', x.raw(), 'v2_proj_integrity')
# V2: direct proj on natVal, strVal, lam, and sort
for lbl, mk_sc in (
    ('nat', lambda x, nat: x.e('natVal', '0')),
    ('str', lambda x, nat: x.e('strVal', 'hi')),
    ('lam', lambda x, nat: x.lam(nat, x.bv(0))),
    ('sort', lambda x, nat: x.sort(x.succ(0))),
):
    x, nat, _ = nat_s1_s2()
    x.defn('bad', nat, x.proj('S1', 0, mk_sc(x, nat)))
    expect('a2_proj_non_ind_' + lbl, x.raw(), 'v2_proj_integrity')
# V2: lie-typed letE aliasing an S2 binder or S2 axiom as S1
x, nat, _ = nat_s1_s2()
x.defn('bad', x.pi(x.c('S2'), nat), x.lam(x.c('S2'), x.let(x.c('S1'), x.bv(0), x.proj('S1', 0, x.bv(0)))))
expect('a2_lie_typed_let_binder', x.raw(), 'v2_proj_integrity')
x, nat, _ = nat_s1_s2(); ax(x, 'axS2', x.c('S2'))
x.defn('bad', nat, x.let(x.c('S1'), x.c('axS2'), x.proj('S1', 0, x.bv(0))))
expect('a2_lie_typed_let_axiom', x.raw(), 'v2_proj_integrity')
# V2: projection of a projection on a binder (`S3.mk : S2 -> S3`)
x, nat, _ = nat_s1_s2(); t1 = x.sort(x.succ(0))
x.ind('S3', t1, [('S3.mk', x.pi(x.c('S2'), x.c('S3')), 1)])
x.defn('bad', x.pi(x.c('S3'), nat), x.lam(x.c('S3'), x.proj('S1', 0, x.proj('S3', 0, x.bv(0)))))
expect('a2_proj_of_proj_binder', x.raw(), 'v2_proj_integrity')
# V3: float overflow `1e1000` -> inf rejected by parse_float
expect('a2_float_overflow_inf', b'{"meta":{"x":1e1000}}\n', 'v3_non_canonical_int')

# ---------------- B3: application argument types ----------------
def ax3(x, n, ty):
    x.recs.append({'axiom': {'name': x.name(n), 'levelParams': [], 'type': ty, 'isUnsafe': False}})
def b3_base():
    x, nat, mk2 = nat_s1_s2()
    return x, nat, x.c('S1'), x.c('S2'), mk2
# Beta application whose lambda binder lies about the argument's type.
x, nat, s1, s2, mk2 = b3_base()
x.defn('bad', x.pi(s2, nat), x.lam(s2, x.app(x.lam(s1, x.proj('S1', 0, x.bv(0))), x.bv(0))))
expect('b3_beta_binder_lie', x.raw(), 'v2_proj_integrity')
# A definition taking S1 called with an axiom of type S2.
x, nat, s1, s2, mk2 = b3_base(); ax3(x, 'ax', s2)
x.defn('f', x.pi(s1, nat), x.lam(s1, x.proj('S1', 0, x.bv(0))))
x.defn('bad', nat, x.app(x.c('f'), x.c('ax')))
expect('b3_def_call_axiom_s2', x.raw(), 'v2_proj_integrity')
# Higher-order helper `apply : (S1 -> Nat) -> S1 -> Nat` given an S2 axiom.
x, nat, s1, s2, mk2 = b3_base(); ax3(x, 'ax', s2); fty = x.pi(s1, nat)
x.defn('apply', x.pi(fty, x.pi(s1, nat)), x.lam(fty, x.lam(s1, x.app(x.bv(1), x.bv(0)))))
x.defn('bad', nat, x.app(x.c('apply'), x.lam(s1, x.proj('S1', 0, x.bv(0))), x.c('ax')))
expect('b3_higher_order_axiom_s2', x.raw(), 'v2_proj_integrity')
# A definition whose value is stuck but whose declared type is S2.
x, nat, s1, s2, mk2 = b3_base(); ax3(x, 'choice', x.pi(x.sort(x.succ(0)), x.bv(0)))
x.defn('d2', s2, x.app(x.c('choice'), s2))
x.defn('f', x.pi(s1, nat), x.lam(s1, x.proj('S1', 0, x.bv(0))))
x.defn('bad', nat, x.app(x.c('f'), x.c('d2')))
expect('b3_stuck_def_typed_s2_arg', x.raw(), 'v2_proj_integrity')
# False-positive controls: well-typed calls, beta redex, and a call through
# an alias-typed parameter.
x, nat, s1, s2, mk2 = b3_base(); ax3(x, 'axS1', s1); x.defn('S1a', x.sort(x.succ(0)), s1)
x.defn('f', x.pi(x.c('S1a'), nat), x.lam(x.c('S1a'), x.proj('S1', 0, x.bv(0))))
x.defn('ok', nat, x.app(x.c('f'), x.c('axS1')))
x.defn('ok2', nat, x.app(x.lam(s1, x.proj('S1', 0, x.bv(0))), x.app(x.c('S1.mk'), x.c('Nat.zero'))))
expect('b3_well_typed_calls', x.raw())

# ---------------- A3: reduced-lambda, decl/let parity, K-rec ----
def opq3(x, n, ty, val):
    x.recs.append({'opaque': {'name': x.name(n), 'levelParams': [], 'type': ty, 'value': val,
                              'isUnsafe': False, 'all': [x.name(n)]}})
# 1A: 2-arg curried lambda reduced before the S1 argument.
x, nat, s1, s2, _ = b3_base(); ax3(x, 'ax', s2)
x.defn('bad', nat, x.app(x.app(x.lam(nat, x.lam(s1, x.proj('S1', 0, x.bv(0)))), x.c('Nat.zero')), x.c('ax')))
expect('a3_2arg_lam_s2', x.raw(), 'v2_proj_integrity')
# 1B: let-wrapped lambda returning an S1-expecting function.
x, nat, s1, s2, _ = b3_base(); ax3(x, 'ax', s2)
x.defn('bad', nat, x.app(x.let(nat, x.c('Nat.zero'), x.lam(s1, x.proj('S1', 0, x.bv(0)))), x.c('ax')))
expect('a3_let_lam_s2', x.raw(), 'v2_proj_integrity')
# 1C: polymorphic identity wrapping an S1-expecting lambda.
x, nat, s1, s2, _ = b3_base(); ax3(x, 'ax', s2); t1 = x.sort(x.succ(0))
x.defn('polyId', x.pi(t1, x.pi(x.bv(0), x.bv(1))), x.lam(t1, x.lam(x.bv(0), x.bv(0))))
x.defn('bad', nat, x.app(x.app(x.app(x.c('polyId'), x.pi(s1, nat)), x.lam(s1, x.proj('S1', 0, x.bv(0)))), x.c('ax')))
expect('a3_poly_id_lam_s2', x.raw(), 'v2_proj_integrity')
# 1D: dependent lambda `(fun (T : Type) (z : T) => proj S1 0 z) S1 ax`.
x, nat, s1, s2, _ = b3_base(); ax3(x, 'ax', s2); t1 = x.sort(x.succ(0))
x.defn('bad', nat, x.app(x.app(x.lam(t1, x.lam(x.bv(0), x.proj('S1', 0, x.bv(0)))), s1), x.c('ax')))
expect('a3_dep_lam_s2', x.raw(), 'v2_proj_integrity')
# 2A/2B: opaque declaring S1 whose value is an S2 axiom or S2 ctor.
x, nat, s1, s2, _ = b3_base(); ax3(x, 'ax', s2)
opq3(x, 'lieOp', s1, x.c('ax'))
x.defn('bad', nat, x.proj('S1', 0, x.c('lieOp')))
expect('a3_lie_opaque_ax', x.raw(), 'v2_proj_integrity')
x, nat, s1, s2, mk2 = b3_base()
opq3(x, 'lieOp', s1, mk2)
x.defn('bad', nat, x.proj('S1', 0, x.c('lieOp')))
expect('a3_lie_opaque_ctor', x.raw(), 'v2_proj_integrity')
# 2C/2D/2E/2F/2G: function-typed decl/opaque/let domain and return lies.
x, nat, s1, s2, _ = b3_base(); mk1 = x.app(x.c('S1.mk'), x.c('Nat.zero'))
x.defn('lieFn', x.pi(s1, nat), x.lam(s2, x.proj('S2', 0, x.bv(0))))
x.defn('bad', nat, x.app(x.c('lieFn'), mk1))
expect('a3_def_fn_domain_lie', x.raw(), 'v2_proj_integrity')
x, nat, s1, s2, mk2 = b3_base()
opq3(x, 'lieRet', x.pi(nat, s1), x.lam(nat, mk2))
x.defn('bad', nat, x.proj('S1', 0, x.app(x.c('lieRet'), x.c('Nat.zero'))))
expect('a3_opaque_fn_ret_lie', x.raw(), 'v2_proj_integrity')
x, nat, s1, s2, _ = b3_base(); mk1 = x.app(x.c('S1.mk'), x.c('Nat.zero'))
x.defn('bad', nat, x.let(x.pi(s1, nat), x.lam(s2, x.proj('S2', 0, x.bv(0))), x.app(x.bv(0), mk1)))
expect('a3_let_fn_domain_lie', x.raw(), 'v2_proj_integrity')
x, nat, s1, s2, _ = b3_base(); mk1 = x.app(x.c('S1.mk'), x.c('Nat.zero'))
x.defn('fS2', x.pi(s2, nat), x.lam(s2, x.proj('S2', 0, x.bv(0))))
x.defn('lieAlias', x.pi(s1, nat), x.c('fS2'))
x.defn('bad', nat, x.app(x.c('lieAlias'), mk1))
expect('a3_def_fn_alias_lie', x.raw(), 'v2_proj_integrity')
x, nat, s1, s2, _ = b3_base(); mk1 = x.app(x.c('S1.mk'), x.c('Nat.zero')); t1 = x.sort(x.succ(0))
x.defn('FnTy', t1, x.pi(s1, nat))
x.defn('lieFn', x.c('FnTy'), x.lam(s2, x.proj('S2', 0, x.bv(0))))
x.defn('bad', nat, x.app(x.c('lieFn'), mk1))
expect('a3_def_fn_tyalias_lie', x.raw(), 'v2_proj_integrity')
# 3A/3B: literals, lambdas, and sorts passed to S1 param or let-bound as S1.
for lbl, mkv in (
    ('nat', lambda x, nat: x.e('natVal', '0')),
    ('str', lambda x, nat: x.e('strVal', 'hi')),
    ('lam', lambda x, nat: x.lam(nat, x.bv(0))),
    ('sort', lambda x, nat: x.sort(x.succ(0))),
):
    x, nat, s1, _, _ = b3_base()
    x.defn('f', x.pi(s1, nat), x.lam(s1, x.proj('S1', 0, x.bv(0))))
    x.defn('bad', nat, x.app(x.c('f'), mkv(x, nat)))
    expect('a3_app_non_ind_' + lbl, x.raw(), 'v2_proj_integrity')
    x, nat, s1, _, _ = b3_base()
    x.defn('bad', nat, x.let(s1, mkv(x, nat), x.proj('S1', 0, x.bv(0))))
    expect('a3_let_non_ind_' + lbl, x.raw(), 'v2_proj_integrity')
# 6: Bool.rec with illegal K-like reduction or flagged recursor.
for lbl, kflag, uflag in (('k_true', True, False), ('flagged', False, True)):
    x = Exp(); t1 = x.sort(x.succ(0)); b = x.c('Bool')
    bf, bt = x.name('Bool.false'), x.name('Bool.true')
    x.ind('Bool', t1, [('Bool.false', b, 0), ('Bool.true', b, 0)], rec=[{
        'name': x.name('Bool.rec'), 'levelParams': [], 'type': t1, 'all': [x.name('Bool')],
        'numParams': 0, 'numIndices': 0, 'numMotives': 1, 'numMinors': 2,
        'rules': [{'ctor': bf, 'nfields': 0, 'rhs': x.c('Bool.false')},
                  {'ctor': bt, 'nfields': 0, 'rhs': x.c('Bool.true')}],
        'k': kflag, 'isUnsafe': uflag,
    }])
    expect('a3_bool_rec_' + lbl, x.raw(), 'v2_malformed_rec_rules')
# Positive control: well-typed function defs, opaques, and let-functions.
x, nat, s1, _, _ = b3_base(); mk1 = x.app(x.c('S1.mk'), x.c('Nat.zero')); t1 = x.sort(x.succ(0))
x.defn('FnTy', t1, x.pi(s1, nat))
x.defn('okFn', x.c('FnTy'), x.lam(s1, x.proj('S1', 0, x.bv(0))))
opq3(x, 'okRet', x.pi(nat, s1), x.lam(nat, mk1))
x.defn('okLet', nat, x.let(x.pi(s1, nat), x.lam(s1, x.proj('S1', 0, x.bv(0))),
                           x.app(x.bv(0), x.app(x.c('okRet'), x.c('Nat.zero')))))
expect('a3_well_typed_controls', x.raw())

# ---------------- B4: declaration value checks past 256 binders ----------
def b4_base():
    x, nat, mk2 = nat_s1_s2(); s1 = x.c('S1')
    x.defn('useProj', x.pi(s1, nat), x.lam(s1, x.proj('S1', 0, x.bv(0))))
    return x, nat, s1, x.c('S2'), mk2
# Parameter 300 declared S1 while the lambda binds S2.
x, nat, s1, s2, mk2 = b4_base()
ty, val = x.pi(s1, nat), x.lam(s2, x.proj('S2', 0, x.bv(0)))
for _ in range(299):
    ty, val = x.pi(nat, ty), x.lam(nat, val)
x.defn('lie300', ty, val)
expect('b4_param_lie_after_299_binders', x.raw(), 'v2_proj_integrity')
# Result declared S1 while the body after 300 binders is an S2 constructor.
x, nat, s1, s2, mk2 = b4_base(); ty, val = s1, mk2
for _ in range(300):
    ty, val = x.pi(nat, ty), x.lam(nat, val)
x.defn('ret300', ty, val)
expect('b4_result_lie_after_300_binders', x.raw(), 'v2_proj_integrity')
# Control: a well-typed 300-binder definition.
x, nat, s1, s2, mk2 = b4_base(); ty, val = nat, x.proj('S1', 0, x.bv(0))
ty, val = x.pi(s1, ty), x.lam(s1, val)
for _ in range(299):
    ty, val = x.pi(nat, ty), x.lam(nat, val)
x.defn('ok300', ty, val)
expect('b4_well_typed_300_binders', x.raw())

# ---------------- A4: let/alias decl types and eta-reduced tails ---------
# C1: letE between lambdas in an opaque returning a mismatched struct.
x, nat, s1, s2, mk2 = b4_base(); mk1 = x.app(x.c('S1.mk'), x.c('Nat.zero'))
opq3(x, 'lieRet2', x.pi(nat, x.pi(s1, s1)),
     x.lam(nat, x.let(nat, x.c('Nat.zero'), x.lam(s1, mk2))))
x.defn('boom', nat, x.proj('S1', 0, x.app(x.c('lieRet2'), x.c('Nat.zero'), mk1)))
expect('a4_let_between_lams', x.raw(), 'v2_proj_integrity')
# C2: dependent letE in the declared type (`let T := S1; T -> Nat`).
x, nat, s1, s2, _ = b4_base(); ax3(x, 'ax1', s1); t1 = x.sort(x.succ(0))
x.defn('lie', x.let(t1, s1, x.pi(x.bv(0), nat)), x.lam(s2, x.proj('S2', 0, x.bv(0))))
x.defn('boom', nat, x.app(x.c('lie'), x.c('ax1')))
expect('a4_let_in_decl_type', x.raw(), 'v2_proj_integrity')
# C3: applied type alias `IdTy (S1 -> Nat)`.
x, nat, s1, s2, _ = b4_base(); ax3(x, 'ax1', s1); t1 = x.sort(x.succ(0))
x.defn('IdTy', x.pi(t1, t1), x.lam(t1, x.bv(0)))
x.defn('lie', x.app(x.c('IdTy'), x.pi(s1, nat)), x.lam(s2, x.proj('S2', 0, x.bv(0))))
x.defn('boom', nat, x.app(x.c('lie'), x.c('ax1')))
expect('a4_applied_type_alias', x.raw(), 'v2_proj_integrity')
# C4a/C4b: eta-reduced value lying about its 2nd parameter or return type.
x, nat, s1, s2, _ = b4_base(); ax3(x, 'ax1', s1)
x.defn('badH', x.pi(nat, x.pi(s2, nat)), x.lam(nat, x.lam(s2, x.proj('S2', 0, x.bv(0)))))
x.defn('lieEta', x.pi(nat, x.pi(s1, nat)), x.c('badH'))
x.defn('boom', nat, x.app(x.c('lieEta'), x.c('Nat.zero'), x.c('ax1')))
expect('a4_eta_second_param_lie', x.raw(), 'v2_proj_integrity')
x, nat, s1, s2, mk2 = b4_base()
x.defn('badS2Fn', x.pi(nat, s2), x.lam(nat, mk2))
opq3(x, 'lieEtaRet', x.pi(nat, s1), x.c('badS2Fn'))
x.defn('boom', nat, x.proj('S1', 0, x.app(x.c('lieEtaRet'), x.c('Nat.zero'))))
expect('a4_eta_return_lie', x.raw(), 'v2_proj_integrity')
# C5: non-safe def type alias hiding a mismatched function parameter.
x, nat, s1, s2, _ = b4_base(); ax3(x, 'ax1', s1); t1 = x.sort(x.succ(0))
x.recs.append({'def': {'name': x.name('FnTy'), 'levelParams': [], 'type': t1,
                       'value': x.pi(s1, nat), 'hints': 'abbrev',
                       'safety': 'par' + 'tial', 'all': [x.name('FnTy')]}})
x.defn('lie', x.c('FnTy'), x.lam(s2, x.proj('S2', 0, x.bv(0))))
x.defn('boom', nat, x.app(x.c('lie'), x.c('ax1')))
expect('a4_nonsafe_type_alias', x.raw(), 'v2_proj_integrity')
# Positive control: well-typed eta alias, applied type alias, and let-lam.
x, nat, s1, _, _ = b4_base(); mk1 = x.app(x.c('S1.mk'), x.c('Nat.zero')); t1 = x.sort(x.succ(0))
x.defn('IdTy', x.pi(t1, t1), x.lam(t1, x.bv(0)))
x.defn('okH', x.pi(nat, x.pi(s1, nat)), x.lam(nat, x.lam(s1, x.proj('S1', 0, x.bv(0)))))
x.defn('okEta', x.pi(nat, x.pi(s1, nat)), x.c('okH'))
x.defn('okAppAlias', x.app(x.c('IdTy'), x.pi(s1, nat)), x.lam(s1, x.proj('S1', 0, x.bv(0))))
opq3(x, 'okRet2', x.pi(nat, x.pi(s1, s1)),
     x.lam(nat, x.let(nat, x.c('Nat.zero'), x.lam(s1, mk1))))
expect('a4_well_typed_controls', x.raw())

# ---------------- Real lean4export prefix: 0 findings, low latency --------
real = open(sys.argv[1], 'rb').read()
best = min((lambda t: (ct.validate_export_ndjson_strict(real), time.monotonic() - t)[1])(time.monotonic()) for _ in range(3))
if ct.validate_export_ndjson_strict(real):
    FAILS.append('real_prefix: unexpected findings')
if best > 0.05:
    FAILS.append(f'real_prefix_latency: {best * 1000:.1f} ms')

if FAILS:
    print('\n'.join(FAILS))
    sys.exit(1)
print('PY_NDJSON_ADVERSARIAL_PASS')
"##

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
    "{\"in\":14,\"str\":{\"pre\":0,\"str\":\"Nat\"}}",
    "{\"in\":15,\"str\":{\"pre\":0,\"str\":\"String\"}}",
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
    "{\"ie\":11,\"const\":{\"name\":14,\"us\":[]}}",
    "{\"ie\":12,\"const\":{\"name\":15,\"us\":[]}}",
    "{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[1],\"ctors\":[2,3],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":2,\"levelParams\":[],\"type\":1,\"induct\":1,\"cidx\":0,\"numParams\":0,\"numFields\":0,\"isUnsafe\":false},{\"name\":3,\"levelParams\":[],\"type\":1,\"induct\":1,\"cidx\":1,\"numParams\":0,\"numFields\":0,\"isUnsafe\":false}],\"recs\":[{\"name\":4,\"levelParams\":[],\"type\":0,\"all\":[1],\"numParams\":0,\"numIndices\":0,\"numMotives\":1,\"numMinors\":2,\"rules\":[{\"ctor\":2,\"nfields\":0,\"rhs\":1},{\"ctor\":3,\"nfields\":0,\"rhs\":1}],\"k\":false,\"isUnsafe\":false}]}}",
    "{\"inductive\":{\"types\":[{\"name\":6,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[6],\"ctors\":[7],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":7,\"levelParams\":[],\"type\":4,\"induct\":6,\"cidx\":0,\"numParams\":0,\"numFields\":1,\"isUnsafe\":false}],\"recs\":[{\"name\":8,\"levelParams\":[],\"type\":0,\"all\":[6],\"numParams\":0,\"numIndices\":0,\"numMotives\":1,\"numMinors\":1,\"rules\":[{\"ctor\":7,\"nfields\":1,\"rhs\":2}],\"k\":false,\"isUnsafe\":false}]}}",
    "{\"axiom\":{\"name\":14,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}",
    "{\"axiom\":{\"name\":15,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}",
    "{\"def\":{\"name\":10,\"levelParams\":[],\"type\":5,\"value\":7,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[10]}}",
    "{\"def\":{\"name\":11,\"levelParams\":[],\"type\":11,\"value\":8,\"hints\":{\"regular\":1},\"all\":[11]}}",
    "{\"thm\":{\"name\":12,\"levelParams\":[],\"type\":12,\"value\":10,\"all\":[12]}}"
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
  -- Real `lean4export` output through the CLI, then the adversarial driver.
  assertNdjsonPass tmpDir "real_prelude_prefix" realPreludeExportPrefix
  let realPath := tmpDir / "real_prelude_prefix.ndjson"
  let advOut ← runCmd "python3" #["-B", "-c", pyAdversarialDriver, realPath.toString]
  assertTrue "py_ndjson_adversarial"
    (advOut.exitCode == 0 && containsSub advOut.stdout "PY_NDJSON_ADVERSARIAL_PASS")
    s!"rc={advOut.exitCode} stdout={advOut.stdout} stderr={advOut.stderr}"
  -- CLI text mode must name the stage and exit 1 on a rejected export.
  let badPath := tmpDir / "cli_text_reject.ndjson"
  IO.FS.writeFile badPath (metaLine ++ "\n{\"ie\":-0,\"sort\":0}\n")
  let txtOut ← runCmd "python3"
    #["-B", "trusted/audit/check_trusted.py", "--validate-export-ndjson", badPath.toString]
  assertTrue "cli_text_stage"
    (txtOut.exitCode == 1 && containsSub txtOut.stderr "Trusted check failed (export_ndjson)"
      && containsSub txtOut.stderr "v3_non_canonical_int")
    s!"rc={txtOut.exitCode} stderr={txtOut.stderr}"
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
