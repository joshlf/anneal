-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Lean
import Trusted
import Anneal.NatBitwise

/-!
# Prototype Guard & Soundness-Storm Reproducer Suite (V1, V2, V4, V5, V6, V7)

Self-contained, zero-TCB prototype guards and live regression tests covering:
- **V1**: Pre-replay `Bool.true` provenance, kind, universe-level, and
  canonical `Bool` inductive invariant (benign `Init.Prelude` + spoofs).
- **V2**: Nested inductive constructor prefix, collision, `_nested` namespace,
  inductive/constructor table consistency, and `Expr.proj` integrity.
- **V4**: Syntactic canonical constructor return-type and recursive-occurrence
  universe-level checks plus live Lean 4.34.1 kernel replay verification.
- **V5**: Live Lean 4.34.1 `Json.parse` surrogate collapse and `String.toNat?`
  underscore acceptance, paired with strict canonical literal validators.
- **V6**: Explicit AST `collectUserDeclarations`, `resolveAuthoredSpecDefs`,
  and `collectUnusedBindersExpr` replacing heuristic compiler-suffix skipping.
- **V7**: Live Lean 4.34.1 `partial_fixpoint Option` kernel-vs-compiler
  divergence and claim-cone guard separating computational `partial_fixpoint`
  (`Lean.Order.fix` / `CCPO`) from `Prop`-erased `coinductive_fixpoint`.

All traversals are total (structural or fuel-bounded, failing closed with
`auditFuelExhausted`). Zero `sorry`, `admit`, `unsafe`, `partial`,
`native_decide`, or `implemented_by` escape hatches are used.
-/

open Lean

namespace Anneal.BoolTrueAndCheckerStormProto

/-! ## Shared Types & Environment Snapshot Helpers -/

inductive GuardVector where
  | v1BoolTrue
  | v2NestedInductiveProj
  | v4CtorReturnLevels
  | v5LiteralCanonical
  | v6AntiVacuityAst
  | v7PartialFixpointCone
  deriving BEq, Repr, DecidableEq

structure ProtoViolation where
  vector : GuardVector
  tag : String
  decl : Name
  detail : String
  deriving BEq, Repr, DecidableEq

/-- Lightweight read-only environment view supporting both live compiled
environments (zero-copy) and synthetic forged constant tables. -/
structure EnvSnapshot where
  lookup : Name → Option ConstantInfo
  originOf : Name → Option Name
  targetDecls : Array (Name × ConstantInfo × Option Name)
  extraNames : Array (Name × Option Name) := #[]

def originInEnv? (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  let m ← env.header.modules[idx.toNat]?
  return m.module

def EnvSnapshot.ofEnvironment (env : Environment)
    (modPred : Name → Bool) : EnvSnapshot := Id.run do
  let mut decls : Array (Name × ConstantInfo × Option Name) := #[]
  let mut extras : Array (Name × Option Name) := #[]
  for h : i in [0 : env.header.modules.size] do
    let modName := env.header.modules[i].module
    if modPred modName then
      if let some data := env.header.moduleData[i]? then
        for ci in data.constants do
          decls := decls.push (ci.name, ci, originInEnv? env ci.name)
        for ex in data.extraConstNames do
          extras := extras.push (ex, originInEnv? env ex)
  return {
    lookup := env.find?
    originOf := originInEnv? env
    targetDecls := decls
    extraNames := extras
  }

def EnvSnapshot.ofEntries
    (entries : Array (Name × ConstantInfo × Option Name))
    (baseEnv? : Option Environment := none)
    (extraNames : Array (Name × Option Name) := #[]) : EnvSnapshot := Id.run do
  let mut ciMap : Std.HashMap Name ConstantInfo := {}
  let mut origMap : Std.HashMap Name (Option Name) := {}
  for (n, ci, orig) in entries do
    ciMap := ciMap.insert n ci
    origMap := origMap.insert n orig
  let lookup (n : Name) : Option ConstantInfo :=
    match ciMap[n]? with
    | some ci => some ci
    | none => baseEnv?.bind (·.find? n)
  let originOf (n : Name) : Option Name :=
    match origMap[n]? with
    | some o => o
    | none => baseEnv?.bind (originInEnv? · n)
  return {
    lookup := lookup
    originOf := originOf
    targetDecls := entries
    extraNames := extraNames
  }

def hasSubstr (s sub : String) : Bool :=
  !sub.isEmpty && (s.splitOn sub).length > 1

def nameHasComponent (n : Name) (comp : Name) : Bool :=
  n.components.any (· == comp)

/-- Peel leading `.mdata` wrappers with explicit fuel. -/
def peelMData (e : Expr) (fuel : Nat := 1024) : Option Expr :=
  match fuel with
  | 0 => none
  | k + 1 =>
    match e with
    | .mdata _ inner => peelMData inner k
    | other => some other

/-- Peel `.mdata` and `.app` spine, returning `(headFn, args)` in application
order. Fails closed (`none`) if fuel runs out. -/
def peelAppSpine (e : Expr) (fuel : Nat := 4096) : Option (Expr × Array Expr) :=
  let rec go (cur : Expr) (revArgs : List Expr) : Nat → Option (Expr × Array Expr)
    | 0 => none
    | k + 1 =>
      match cur with
      | .mdata _ inner => go inner revArgs k
      | .app fn arg => go fn (arg :: revArgs) k
      | head => some (head, revArgs.toArray)
  go e [] fuel

/-- Peel trivial identity let wrappers (`let x := v; x`) plus `.mdata` before
inspecting a projection scrutinee head. -/
def peelScrutinee (e : Expr) (fuel : Nat := 1024) : Option Expr :=
  match fuel with
  | 0 => none
  | k + 1 =>
    match e with
    | .mdata _ inner => peelScrutinee inner k
    | .letE _ _ val (.bvar 0) _ => peelScrutinee val k
    | other => some other

/-- Collect all referenced constants from a `ConstantInfo` (type, value,
mutual siblings, constructors, parent inductive, recursor rules, and literal
types). -/
def collectDeclEdges (ci : ConstantInfo) : NameSet := Id.run do
  let addExpr (e : Expr) (acc : NameSet) : NameSet :=
    let acc := e.getUsedConstants.foldl (·.insert ·) acc
    let acc :=
      if (e.find? fun | .lit (.natVal _) => true | _ => false).isSome then
        acc.insert ``Nat
      else acc
    if (e.find? fun | .lit (.strVal _) => true | _ => false).isSome then
      acc.insert ``String
    else acc
  let mut acc := addExpr ci.type {}
  if let some v := ci.value? (allowOpaque := true) then
    acc := addExpr v acc
  match ci with
  | .defnInfo v => acc := v.all.foldl (·.insert ·) acc
  | .thmInfo v => acc := v.all.foldl (·.insert ·) acc
  | .opaqueInfo v => acc := v.all.foldl (·.insert ·) acc
  | .inductInfo v => acc := (v.all ++ v.ctors).foldl (·.insert ·) acc
  | .ctorInfo v => acc := acc.insert v.induct
  | .recInfo v =>
    acc := v.all.foldl (·.insert ·) acc
    for r in v.rules do
      acc := addExpr r.rhs (acc.insert r.ctor)
  | _ => pure ()
  return acc

/-! ## V1: Pre-Replay `Bool.true` Provenance, Kind, & Universe Invariant -/

/-- True if any string component of `n` contains a literal embedded
`"Bool.true"` or `"Bool.false"` (escaped guillemet name such as
`«Bool.true»`). -/
def hasDottedBoolComponent (n : Name) : Bool :=
  match n with
  | .anonymous => false
  | .num p _ => hasDottedBoolComponent p
  | .str p s =>
    s == "Bool.true" || s == "Bool.false" || hasDottedBoolComponent p

/-- True if `n` ends with `.Bool.true` under a non-root prefix. -/
def isNestedBoolTrueName (n : Name) : Bool :=
  match n with
  | .str (.str p "Bool") "true" => !p.isAnonymous
  | _ => false

/-- Validate canonical `Bool` / `Bool.false` / `Bool.true` inside one snapshot
and check for any colliding/shadowing constants. If `isTargetReplay` is true,
ANY declaration claiming `Bool`, `Bool.true`, or `Bool.false` in `targetDecls`
is rejected even if its origin metadata claims `Init.Prelude`. -/
def checkBoolTrueInSnapshot (snap : EnvSnapshot)
    (isTargetReplay : Bool := false) : Array ProtoViolation := Id.run do
  let mut vs : Array ProtoViolation := #[]
  let pushV (tag : String) (decl : Name) (detail : String)
      (arr : Array ProtoViolation) : Array ProtoViolation :=
    arr.push { vector := .v1BoolTrue, tag, decl, detail }

  let checkCanonicalBoolTrue (ci : ConstantInfo) (orig : Option Name)
      (arr : Array ProtoViolation) : Array ProtoViolation := Id.run do
    let mut out := arr
    if orig != some `Init.Prelude then
      out := pushV "v1BoolTrueBadOrigin" ci.name
        s!"Bool.true originates from {orig} instead of Init.Prelude" out
    if !ci.levelParams.isEmpty then
      out := pushV "v1BoolTrueNonEmptyLevelParams" ci.name
        s!"Bool.true has non-empty levelParams {ci.levelParams}" out
    match ci with
    | .ctorInfo cv =>
      if cv.induct != ``Bool || !cv.levelParams.isEmpty ||
          cv.numParams != 0 || cv.numFields != 0 || cv.cidx != 1 then
        out := pushV "v1BoolTrueBadCtorShape" ci.name
          s!"Bool.true ctor mismatch: induct={cv.induct} cidx={cv.cidx} \
            params={cv.numParams} fields={cv.numFields}" out
    | _ =>
      out := pushV "v1BoolTrueBadKind" ci.name
        "Bool.true is not a constructor (.ctorInfo)" out
    -- Validate parent `Bool` inductive and `Bool.false`.
    match snap.lookup ``Bool with
    | some (.inductInfo iv) =>
      let bOrig := snap.originOf ``Bool
      if bOrig != some `Init.Prelude then
        out := pushV "v1BoolBadOrigin" ``Bool
          s!"Bool originates from {bOrig} instead of Init.Prelude" out
      if !iv.levelParams.isEmpty || iv.numParams != 0 || iv.numIndices != 0 ||
          iv.ctors != [``Bool.false, ``Bool.true] || iv.isRec || iv.isNested ||
          iv.type != .sort Level.one then
        out := pushV "v1BoolInductiveMalformed" ``Bool
          s!"Bool inductive malformed: levels={iv.levelParams} \
            ctors={iv.ctors}" out
    | _ =>
      out := pushV "v1BoolInductiveMissing" ``Bool
        "canonical Bool inductive missing when Bool.true is present" out
    match snap.lookup ``Bool.false with
    | some (.ctorInfo fv) =>
      let fOrig := snap.originOf ``Bool.false
      if fOrig != some `Init.Prelude then
        out := pushV "v1BoolFalseBadOrigin" ``Bool.false
          s!"Bool.false originates from {fOrig} instead of Init.Prelude" out
      if fv.induct != ``Bool || !fv.levelParams.isEmpty ||
          fv.numParams != 0 || fv.numFields != 0 || fv.cidx != 0 then
        out := pushV "v1BoolFalseBadCtorShape" ``Bool.false
          s!"Bool.false ctor mismatch: induct={fv.induct} cidx={fv.cidx}" out
    | _ =>
      out := pushV "v1BoolFalseMissing" ``Bool.false
        "canonical Bool.false constructor missing when Bool.true is present" out
    return out

  -- Always verify ambient `Bool.true` if present in `snap.lookup`.
  if let some btCi := snap.lookup ``Bool.true then
    vs := checkCanonicalBoolTrue btCi (snap.originOf ``Bool.true) vs

  -- Scan every declared constant in `snap.targetDecls`.
  for (n, ci, orig) in snap.targetDecls do
    if isTargetReplay && (n == ``Bool.true || n == ``Bool || n == ``Bool.false) then
      vs := pushV "v1BoolTrueTargetRedefinesCore" n
        s!"target replay attempts to declare reserved {n} (claimed origin {orig})" vs
    else if n == ``Bool.true then
      vs := checkCanonicalBoolTrue ci orig vs
    if hasDottedBoolComponent n then
      vs := pushV "v1BoolTrueDottedCollision" n
        s!"escaped dotted Bool.true/Bool.false component in {n}" vs
    if isPrivateName n then
      let u := privateToUserName n
      if u == ``Bool.true || isNestedBoolTrueName u || hasDottedBoolComponent u then
        vs := pushV "v1BoolTruePrivateShadow" n
          s!"private declaration {n} shadows Bool.true (user name {u})" vs
    else if orig != some `Init.Prelude && isNestedBoolTrueName n then
      vs := pushV "v1BoolTrueNamespaceShadow" n
        s!"nested namespace declaration {n} shadows Bool.true" vs

  -- Scan compiler extra constant names (IR helpers) too.
  for (n, orig) in snap.extraNames do
    if (isTargetReplay || orig != some `Init.Prelude) &&
        (n == ``Bool.true || n == ``Bool || n == ``Bool.false ||
         hasDottedBoolComponent n ||
         (isPrivateName n && privateToUserName n == ``Bool.true) ||
         isNestedBoolTrueName n) then
      vs := pushV "v1BoolTrueExtraNameShadow" n
        s!"extra compiler constant {n} collides with Bool.true/Bool" vs

  return vs

/-- Pre-replay `Bool.true` invariant checking BOTH a base environment and a
target environment/replay batch. -/
def checkBoolTrueInvariant (baseSnap targetSnap : EnvSnapshot) :
    Array ProtoViolation :=
  checkBoolTrueInSnapshot baseSnap (isTargetReplay := false) ++
  checkBoolTrueInSnapshot targetSnap (isTargetReplay := true)

/-! ## V2: Nested Inductive Constructor Shadowing & Projection Integrity -/

/-- Valid constructor prefix check: the unmangled constructor name must carry
its parent inductive name as a strict prefix, allowing Lean's internal `_impl`
companion pairs (`P._impl` with constructor `P.<ctor>._impl`). -/
def ctorHasParentPrefix (indName ctorName : Name) : Bool :=
  let uInd := privateToUserName indName
  let uCtor := privateToUserName ctorName
  if uInd.isPrefixOf uCtor && uCtor != uInd then
    true
  else
    match uInd, uCtor with
    | .str indPfx "_impl", .str (.str ctorPfx _) "_impl" => indPfx == ctorPfx
    | _, _ => false

/-- Validate every `Expr.proj` occurring in `rootExpr` (total, fuel-bounded
with DAG memoization on push; emits `auditFuelExhausted` if fuel runs out). -/
def checkExprProjections (snap : EnvSnapshot) (declName : Name)
    (rootExpr : Expr) (fuel : Nat := 2000000) : Array ProtoViolation := Id.run do
  let mut vs : Array ProtoViolation := #[]
  let mut seen : Std.HashSet Expr := ({} : Std.HashSet Expr).insert rootExpr
  let mut stack : List Expr := [rootExpr]
  let mut finished := false
  for _ in [0 : fuel] do
    match stack with
    | [] => finished := true; break
    | cur :: rest =>
      stack := rest
      match cur with
      | .proj tyName idx structExpr =>
        if !seen.contains structExpr then
          seen := seen.insert structExpr
          stack := structExpr :: stack
        if nameHasComponent tyName `_nested then
          vs := vs.push {
            vector := .v2NestedInductiveProj
            tag := "v2ReservedNestedName"
            decl := declName
            detail := s!"Expr.proj targets reserved _nested type {tyName}"
          }
        match snap.lookup tyName with
        | some (.inductInfo iv) =>
          if iv.ctors.length != 1 then
            vs := vs.push {
              vector := .v2NestedInductiveProj
              tag := "v2ProjMultiOrZeroCtor"
              decl := declName
              detail := s!"Expr.proj on {tyName} with {iv.ctors.length} ctors"
            }
          else if iv.isRec then
            vs := vs.push {
              vector := .v2NestedInductiveProj
              tag := "v2ProjRecursiveInductive"
              decl := declName
              detail := s!"Expr.proj on recursive inductive {tyName}"
            }
          else if iv.numIndices != 0 then
            vs := vs.push {
              vector := .v2NestedInductiveProj
              tag := "v2ProjIndexedInductive"
              decl := declName
              detail := s!"Expr.proj on indexed inductive {tyName}"
            }
          else
            let soleCtor := iv.ctors.head!
            match snap.lookup soleCtor with
            | some (.ctorInfo soleCv) =>
              if idx >= soleCv.numFields then
                vs := vs.push {
                  vector := .v2NestedInductiveProj
                  tag := "v2ProjIndexOutOfBounds"
                  decl := declName
                  detail := s!"Expr.proj {tyName}.{idx} >= numFields \
                    {soleCv.numFields}"
                }
            | _ =>
              vs := vs.push {
                vector := .v2NestedInductiveProj
                tag := "v2ProjMissingSoleCtor"
                decl := declName
                detail := s!"Expr.proj {tyName} sole ctor {soleCtor} missing"
              }
        | _ =>
          vs := vs.push {
            vector := .v2NestedInductiveProj
            tag := "v2ProjTargetNotInductive"
            decl := declName
            detail := s!"Expr.proj target {tyName} is not an inductive"
          }
        -- Inspect constructor head of scrutinee (peeling mdata / letE / app).
        match peelScrutinee structExpr with
        | none =>
          vs := vs.push {
            vector := .v2NestedInductiveProj
            tag := "auditFuelExhausted"
            decl := declName
            detail := "peelScrutinee exhausted fuel"
          }
        | some scrut =>
          match peelAppSpine scrut with
          | none =>
            vs := vs.push {
              vector := .v2NestedInductiveProj
              tag := "auditFuelExhausted"
              decl := declName
              detail := "peelAppSpine exhausted fuel"
            }
          | some (headFn, args) =>
            match headFn with
            | .const c _ =>
              if nameHasComponent c `_nested then
                vs := vs.push {
                  vector := .v2NestedInductiveProj
                  tag := "v2ReservedNestedName"
                  decl := declName
                  detail := s!"Expr.proj scrutinee uses reserved _nested {c}"
                }
              if let some (.ctorInfo headCv) := snap.lookup c then
                if headCv.induct != tyName then
                  vs := vs.push {
                    vector := .v2NestedInductiveProj
                    tag := "v2ProjCtorInductMismatch"
                    decl := declName
                    detail := s!"Expr.proj({tyName}, {idx}) applied to ctor \
                      {c} of {headCv.induct}"
                  }
                if args.size != headCv.numParams + headCv.numFields then
                  vs := vs.push {
                    vector := .v2NestedInductiveProj
                    tag := "v2ProjCtorArityMismatch"
                    decl := declName
                    detail := s!"Expr.proj({tyName}, {idx}) applied to {c} \
                      with {args.size} args (expected \
                      {headCv.numParams + headCv.numFields})"
                  }
            | _ => pure ()
      | .app f a =>
        if !seen.contains a then seen := seen.insert a; stack := a :: stack
        if !seen.contains f then seen := seen.insert f; stack := f :: stack
      | .lam _ t b _ =>
        if !seen.contains b then seen := seen.insert b; stack := b :: stack
        if !seen.contains t then seen := seen.insert t; stack := t :: stack
      | .forallE _ t b _ =>
        if !seen.contains b then seen := seen.insert b; stack := b :: stack
        if !seen.contains t then seen := seen.insert t; stack := t :: stack
      | .letE _ t v b _ =>
        if !seen.contains b then seen := seen.insert b; stack := b :: stack
        if !seen.contains v then seen := seen.insert v; stack := v :: stack
        if !seen.contains t then seen := seen.insert t; stack := t :: stack
      | .mdata _ b =>
        if !seen.contains b then seen := seen.insert b; stack := b :: stack
      | _ => pure ()
  if !finished then
    vs := vs.push {
      vector := .v2NestedInductiveProj
      tag := "auditFuelExhausted"
      decl := declName
      detail := s!"checkExprProjections exhausted fuel ({fuel})"
    }
  return vs

/-- Check nested inductive constructor prefixing, `_nested` namespace bans,
inductive/constructor table consistency, cross-inductive shadowing, and
`Expr.proj` integrity across `snap`. -/
def checkNestedInductiveAndProjIntegrity (snap : EnvSnapshot)
    (exprFuel : Nat := 2000000) : Array ProtoViolation := Id.run do
  let mut vs : Array ProtoViolation := #[]
  let mut ctorOwners : Std.HashMap Name Name := {}
  let pushV (tag : String) (decl : Name) (detail : String)
      (arr : Array ProtoViolation) : Array ProtoViolation :=
    arr.push { vector := .v2NestedInductiveProj, tag, decl, detail }

  for (n, ci, _) in snap.targetDecls do
    match ci with
    | .inductInfo iv =>
      if nameHasComponent iv.name `_nested then
        vs := pushV "v2ReservedNestedName" iv.name
          s!"inductive uses reserved _nested namespace: {iv.name}" vs
      let mut localCtors : NameSet := {}
      let mut idx := 0
      for ctorName in iv.ctors do
        if localCtors.contains ctorName then
          vs := pushV "v2DuplicateCtorInInductive" iv.name
            s!"duplicate constructor {ctorName} listed on {iv.name}" vs
        localCtors := localCtors.insert ctorName
        if nameHasComponent ctorName `_nested then
          vs := pushV "v2ReservedNestedName" ctorName
            s!"constructor uses reserved _nested namespace: {ctorName}" vs
        if !ctorHasParentPrefix iv.name ctorName then
          vs := pushV "v2NonPrefixedCtor" ctorName
            s!"constructor {ctorName} is not prefixed by inductive {iv.name}" vs
        match ctorOwners[ctorName]? with
        | some prevInd =>
          if prevInd != iv.name then
            vs := pushV "v2CtorShadowCollision" ctorName
              s!"constructor {ctorName} claimed by both {prevInd} and {iv.name}" vs
        | none => ctorOwners := ctorOwners.insert ctorName iv.name
        match snap.lookup ctorName with
        | some (.ctorInfo cv) =>
          if cv.induct != iv.name || cv.cidx != idx ||
              cv.numParams != iv.numParams ||
              cv.levelParams != iv.levelParams then
            vs := pushV "v2CtorInductTableMismatch" ctorName
              s!"ctor {ctorName} metadata disagrees with {iv.name}" vs
        | _ =>
          vs := pushV "v2MissingOrNonCtor" ctorName
            s!"inductive {iv.name} lists {ctorName} which is not a ctorInfo" vs
        idx := idx + 1
    | .ctorInfo cv =>
      if nameHasComponent cv.name `_nested || nameHasComponent cv.induct `_nested then
        vs := pushV "v2ReservedNestedName" cv.name
          s!"constructor {cv.name} (induct {cv.induct}) uses _nested" vs
      if !ctorHasParentPrefix cv.induct cv.name then
        vs := pushV "v2NonPrefixedCtor" cv.name
          s!"constructor {cv.name} is not prefixed by {cv.induct}" vs
      match ctorOwners[cv.name]? with
      | some prevInd =>
        if prevInd != cv.induct then
          vs := pushV "v2CtorShadowCollision" cv.name
            s!"constructor {cv.name} shadows owner {prevInd} with {cv.induct}" vs
      | none => ctorOwners := ctorOwners.insert cv.name cv.induct
      match snap.lookup cv.induct with
      | some (.inductInfo iv) =>
        match iv.ctors[cv.cidx]? with
        | some listed =>
          if listed != cv.name || cv.numParams != iv.numParams ||
              cv.levelParams != iv.levelParams then
            vs := pushV "v2CtorInductTableMismatch" cv.name
              s!"ctor {cv.name} cidx/params/levels disagree with {cv.induct}" vs
        | none =>
          vs := pushV "v2CtorInductTableMismatch" cv.name
            s!"ctor {cv.name} cidx {cv.cidx} out of range for {cv.induct}" vs
      | _ =>
        vs := pushV "v2CtorMissingParentInduct" cv.name
          s!"ctor {cv.name} parent {cv.induct} is not an inductInfo" vs
    | _ => pure ()

    -- Inspect all expressions for `Expr.proj` integrity.
    vs := vs ++ checkExprProjections snap n ci.type exprFuel
    if let some v := ci.value? (allowOpaque := true) then
      vs := vs ++ checkExprProjections snap n v exprFuel
    if let .recInfo rv := ci then
      for r in rv.rules do
        vs := vs ++ checkExprProjections snap n r.rhs exprFuel
  return vs

/-! ## V4: Canonical Constructor Return-Type & Recursive Universe Levels -/

/-- True if `l` contains any unnormalized `Level.imax .zero _` anywhere. -/
def levelHasImaxZero : Level → Bool
  | .imax .zero _ => true
  | .succ inner => levelHasImaxZero inner
  | .max a b => levelHasImaxZero a || levelHasImaxZero b
  | .imax a b => levelHasImaxZero a || levelHasImaxZero b
  | _ => false

/-- Check whether any `Level` occurring inside `rootExpr` contains an
unnormalized `Level.imax .zero _` (total, fuel-bounded DAG walk). -/
def exprHasImaxZero (rootExpr : Expr) (fuel : Nat := 50000) : Option Bool := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut stack : List Expr := [rootExpr]
  for _ in [0 : fuel] do
    match stack with
    | [] => return some false
    | cur :: rest =>
      stack := rest
      if seen.contains cur then continue
      seen := seen.insert cur
      match cur with
      | .sort l => if levelHasImaxZero l then return some true
      | .const _ us => if us.any levelHasImaxZero then return some true
      | .app f a => stack := f :: a :: stack
      | .lam _ t b _ => stack := t :: b :: stack
      | .forallE _ t b _ => stack := t :: b :: stack
      | .letE _ t v b _ => stack := t :: v :: b :: stack
      | .mdata _ b => stack := b :: stack
      | .proj _ _ s => stack := s :: stack
      | _ => pure ()
  return none

/-- Peel `n` outer `.forallE` binders (skipping `.mdata`), collecting binder
types in order. Returns `none` on fuel exhaustion or `some (.error msg)` if
fewer than `n` binders exist. -/
def peelForallTelescope (e : Expr) (count : Nat) (fuel : Nat := 4096) :
    Option (Except String (Array Expr × Expr)) :=
  let rec go (cur : Expr) (rem : Nat) (tys : Array Expr) :
      Nat → Option (Except String (Array Expr × Expr))
    | 0 => none
    | k + 1 =>
      match cur with
      | .mdata _ inner => go inner rem tys k
      | other =>
        match rem with
        | 0 => some (.ok (tys, other))
        | r + 1 =>
          match other with
          | .forallE _ ty body _ => go body r (tys.push ty) k
          | _ => some (.error s!"expected {r + 1} more forallE binders")
  go e count #[] fuel

/-- Check every occurrence of any mutual inductive `c ∈ allInds` inside
`argType` has exact syntactic universe levels `expectedUs` (total, fuel-bounded
DAG walk). -/
def checkArgInductiveLevels (declName : Name) (allInds : List Name)
    (expectedUs : List Level) (argType : Expr) (fuel : Nat := 50000) :
    Array ProtoViolation := Id.run do
  let mut vs : Array ProtoViolation := #[]
  let mut seen : Std.HashSet Expr := {}
  let mut stack : List Expr := [argType]
  let mut finished := false
  for _ in [0 : fuel] do
    match stack with
    | [] => finished := true; break
    | cur :: rest =>
      stack := rest
      if seen.contains cur then continue
      seen := seen.insert cur
      match cur with
      | .const c us =>
        if allInds.contains c && us != expectedUs then
          vs := vs.push {
            vector := .v4CtorReturnLevels
            tag := "v4CtorArgInductNonCanonicalLevels"
            decl := declName
            detail := s!"inductive {c} in ctor arg uses {us}, expected \
              {expectedUs}"
          }
      | .app f a => stack := f :: a :: stack
      | .lam _ t b _ => stack := t :: b :: stack
      | .forallE _ t b _ => stack := t :: b :: stack
      | .letE _ t v b _ => stack := t :: v :: b :: stack
      | .mdata _ b => stack := b :: stack
      | .proj _ _ s => stack := s :: stack
      | _ => pure ()
  if !finished then
    vs := vs.push {
      vector := .v4CtorReturnLevels
      tag := "auditFuelExhausted"
      decl := declName
      detail := s!"checkArgInductiveLevels exhausted fuel ({fuel})"
    }
  return vs

/-- Check canonical syntactic constructor return-type universe levels, mutual
recursive argument occurrences, and unnormalized `imax 0 _` in constructor
return types and inductive sorts. -/
def checkCtorReturnLevels (snap : EnvSnapshot) (fuel : Nat := 50000) :
    Array ProtoViolation := Id.run do
  let mut vs : Array ProtoViolation := #[]
  let pushV (tag : String) (decl : Name) (detail : String)
      (arr : Array ProtoViolation) : Array ProtoViolation :=
    arr.push { vector := .v4CtorReturnLevels, tag, decl, detail }

  for (_, ci, _) in snap.targetDecls do
    match ci with
    | .ctorInfo cv =>
      let expectedUs := cv.levelParams.map Level.param
      let allInds := match snap.lookup cv.induct with
        | some (.inductInfo iv) => iv.all
        | _ => [cv.induct]
      match peelForallTelescope cv.type (cv.numParams + cv.numFields) with
      | none =>
        vs := pushV "auditFuelExhausted" cv.name
          "peelForallTelescope exhausted fuel" vs
      | some (.error msg) =>
        vs := pushV "v4CtorTelescopeShort" cv.name msg vs
      | some (.ok (argTys, retExpr)) =>
        for ty in argTys do
          vs := vs ++ checkArgInductiveLevels cv.name allInds expectedUs ty fuel
        match peelAppSpine retExpr with
        | none =>
          vs := pushV "auditFuelExhausted" cv.name
            "peelAppSpine exhausted fuel on ctor return type" vs
        | some (headFn, _) =>
          match headFn with
          | .const headName us =>
            if headName != cv.induct then
              vs := pushV "v4CtorReturnHeadMismatch" cv.name
                s!"ctor return head is {headName}, expected {cv.induct}" vs
            if us != expectedUs then
              vs := pushV "v4CtorReturnNonCanonicalLevels" cv.name
                s!"ctor return levels {us} != canonical {expectedUs}" vs
          | _ =>
            vs := pushV "v4CtorReturnNotConst" cv.name
              "ctor return head is not a constant application" vs
        match exprHasImaxZero retExpr fuel with
        | none =>
          vs := pushV "auditFuelExhausted" cv.name
            "exprHasImaxZero exhausted fuel on ctor return type" vs
        | some true =>
          vs := pushV "v4UnnormalizedImaxZero" cv.name
            "ctor return type contains unnormalized Level.imax 0 _" vs
        | some false => pure ()
    | .inductInfo iv =>
      match peelForallTelescope iv.type (iv.numParams + iv.numIndices) with
      | none =>
        vs := pushV "auditFuelExhausted" iv.name
          "peelForallTelescope exhausted fuel on inductive" vs
      | some (.error msg) =>
        vs := pushV "v4InductTelescopeShort" iv.name msg vs
      | some (.ok (_, sortExpr)) =>
        match peelMData sortExpr with
        | none =>
          vs := pushV "auditFuelExhausted" iv.name
            "peelMData exhausted fuel on inductive sort" vs
        | some (.sort lvl) =>
          if levelHasImaxZero lvl then
            vs := pushV "v4InductSortUnnormalizedImaxZero" iv.name
              s!"inductive sort {lvl} contains unnormalized Level.imax 0 _" vs
        | _ =>
          vs := pushV "v4InductNotSort" iv.name
            "inductive type does not end in a Sort" vs
    | _ => pure ()
  return vs

/-! ## V5: Canonical Literal Validators (Lean Prototype) -/

def isAsciiDigit (c : Char) : Bool :=
  c.toNat >= '0'.toNat && c.toNat <= '9'.toNat

/-- Strict canonical ASCII natural literal grammar: `"0"` or `[1-9][0-9]*`.
Rejects underscores (`"1_0"`), leading zeros (`"010"`), signs, whitespace, and
non-ASCII digits. -/
def validateNatLitCanonical (s : String) : Bool :=
  match s.toList with
  | [] => false
  | ['0'] => true
  | '0' :: _ => false
  | c :: rest => isAsciiDigit c && rest.all isAsciiDigit

def hexVal? (c : Char) : Option Nat :=
  let n := c.toNat
  if n >= '0'.toNat && n <= '9'.toNat then some (n - '0'.toNat)
  else if n >= 'a'.toNat && n <= 'f'.toNat then some (n - 'a'.toNat + 10)
  else if n >= 'A'.toNat && n <= 'F'.toNat then some (n - 'A'.toNat + 10)
  else none

def parseHex4? (cs : Array Char) (pos : Nat) : Option Nat := do
  guard (pos + 4 <= cs.size)
  let h0 ← hexVal? cs[pos]!
  let h1 ← hexVal? cs[pos + 1]!
  let h2 ← hexVal? cs[pos + 2]!
  let h3 ← hexVal? cs[pos + 3]!
  return h0 * 4096 + h1 * 256 + h2 * 16 + h3

def isHighSurrogate (u : Nat) : Bool := u >= 0xD800 && u <= 0xDBFF
def isLowSurrogate (u : Nat) : Bool := u >= 0xDC00 && u <= 0xDFFF

def doubleQuoteChar : Char := Char.ofNat 34

/-- Total lexical JSON string-escape scanner that tracks backslash parity and
rejects lone UTF-16 surrogates, reversed/split/triple surrogates, malformed
`\u` escapes, and raw C0 control bytes inside JSON strings. -/
def validateJsonStringEscapes (raw : String) : Except String Unit := Id.run do
  let cs := raw.toList.toArray
  let n := cs.size
  let mut i := 0
  let mut inStr := false
  for _ in [0 : n + 1] do
    if i >= n then break
    let c := cs[i]!
    if !inStr then
      if c == doubleQuoteChar then inStr := true
      i := i + 1
    else
      if c.toNat < 0x20 then
        return .error s!"v5RawControlChar at offset {i}"
      if c == doubleQuoteChar then
        inStr := false
        i := i + 1
      else if c == '\\' then
        if i + 1 >= n then
          return .error s!"v5UnterminatedEscape at offset {i}"
        let esc := cs[i + 1]!
        if esc == doubleQuoteChar || esc == '\\' || esc == '/' || esc == 'b' ||
            esc == 'f' || esc == 'n' || esc == 'r' || esc == 't' then
          i := i + 2
        else if esc == 'u' then
          let some cu := parseHex4? cs (i + 2)
            | return .error s!"v5MalformedUnicodeEscape at offset {i}"
          if isHighSurrogate cu then
            if i + 11 < n && cs[i + 6]! == '\\' && cs[i + 7]! == 'u' then
              let some low := parseHex4? cs (i + 8)
                | return .error s!"v5MalformedUnicodeEscape at offset {i + 6}"
              if isLowSurrogate low then
                i := i + 12
              else
                return .error s!"v5LoneHighSurrogate at offset {i}"
            else
              return .error s!"v5LoneHighSurrogate at offset {i}"
          else if isLowSurrogate cu then
            return .error s!"v5LoneLowSurrogate at offset {i}"
          else
            i := i + 6
        else
          return .error s!"v5InvalidEscape at offset {i}"
      else
        i := i + 1
  if inStr then return .error "v5UnterminatedString"
  return .ok ()

/-! ## V6: AST-Parsed User Declarations & Anti-Vacuity Unused-Binder Guard -/

/-- Legacy pre-fix heuristic suffix filter (shown for BEFORE contrast). -/
def legacyHeuristicSkipCompilerSuffix (n : Name) : Bool :=
  match n with
  | .str _ last =>
    last == "noConfusion" || last == "noConfusionType" ||
    last == "ctorIdx" || last == "toCtorIdx" ||
    last == "splitter" || last == "inj" || last == "injEq" ||
    last == "rec" || last == "recOn" || last == "casesOn" ||
    last == "elim" || last.startsWith "_sparseCasesOn"
  | _ => false

structure UserDeclEntry where
  module : Name
  name : Name
  kind : String
  isPrivate : Bool
  isLocalHelper : Bool := false
  deriving BEq, Repr, DecidableEq

inductive ScopeEntry where
  | ns (added : List Name)
  | sec (name? : Option Name)
  deriving BEq, Repr

def stripRootPrefix (n : Name) : Bool × Name :=
  match n.components with
  | `_root_ :: rest =>
    let stripped := rest.foldl (fun acc c =>
      match c with
      | .str .anonymous s => acc.str s
      | .num .anonymous k => acc.num k
      | _ => acc) Name.anonymous
    (true, stripped)
  | _ => (false, n)

def qualifyName (ns : Name) (raw : Name) : Name :=
  let (isRoot, cleaned) := stripRootPrefix raw
  if isRoot || ns.isAnonymous then cleaned else ns ++ cleaned

def dropNameSuffix (ns : Name) (suffix : List Name) : Name :=
  let comps := ns.components
  if suffix.isEmpty || comps.length < suffix.length then
    Name.anonymous
  else
    let kept := comps.take (comps.length - suffix.length)
    kept.foldl (fun acc c =>
      match c with
      | .str .anonymous s => acc.str s
      | .num .anonymous k => acc.num k
      | _ => acc) Name.anonymous

/-- Check whether `declModifiers` syntax contains a `private` visibility
modifier (total, fuel-bounded). -/
def syntaxHasKind (s : Syntax) (target : Name) (fuel : Nat := 2048) : Bool :=
  match fuel with
  | 0 => false
  | k + 1 =>
    if s.isOfKind target then true
    else s.getArgs.any (fun c => syntaxHasKind c target k)

/-- Extract the identifier from a `declId` syntax node. -/
def extractDeclId? (s : Syntax) (fuel : Nat := 64) : Option Name :=
  match fuel with
  | 0 => none
  | k + 1 =>
    if s.isOfKind ``Parser.Command.declId then
      if s.getArgs.size > 0 && s[0].isIdent then some s[0].getId else none
    else
      s.getArgs.findSome? (fun c => extractDeclId? c k)

/-- Extract the identifier from a `letId` syntax node (inside `where` or
`let rec`). -/
def extractLetId? (s : Syntax) (fuel : Nat := 64) : Option Name :=
  match fuel with
  | 0 => none
  | k + 1 =>
    if s.isOfKind ``Parser.Term.letId then
      if s.getArgs.size > 0 && s[0].isIdent then some s[0].getId else none
    else
      s.getArgs.findSome? (fun c => extractLetId? c k)

/-- Collect local `where` / `let rec` helper declarations nested inside a
declaration syntax tree (total, fuel-bounded). -/
def collectLocalRecDecls (modName parentFullName : Name)
    (parentPrivate : Bool) (stx : Syntax) (fuel : Nat := 8192) :
    Option (Array UserDeclEntry) :=
  let rec go (work : List (Name × Syntax)) (acc : Array UserDeclEntry) :
      Nat → Option (Array UserDeclEntry)
    | 0 => none
    | k + 1 =>
      match work with
      | [] => some acc
      | (owner, s) :: rest =>
        if s.isOfKind ``Parser.Term.letRecDecl then
          let nextAcc :=
            match extractLetId? s with
            | some id =>
              acc.push {
                module := modName
                name := owner ++ id
                kind := "letRec"
                isPrivate := parentPrivate
                isLocalHelper := true
              }
            | none => acc
          let nextOwner := match extractLetId? s with
            | some id => owner ++ id
            | none => owner
          let children := s.getArgs.toList.map (fun c => (nextOwner, c))
          go (children ++ rest) nextAcc k
        else
          let children := s.getArgs.toList.map (fun c => (owner, c))
          go (children ++ rest) acc k
  go [(parentFullName, stx)] #[] fuel

/-- Classify a `Lean.Parser.Command.declaration` body kind. -/
def declBodyKind? (declNode : Syntax) : Option String :=
  let k := declNode.getKind
  if k == ``Parser.Command.definition then some "def"
  else if k == ``Parser.Command.abbrev then some "abbrev"
  else if k == ``Parser.Command.theorem then some "theorem"
  else if k == ``Parser.Command.opaque then some "opaque"
  else if k == ``Parser.Command.inductive then some "inductive"
  else if k == ``Parser.Command.structure then some "structure"
  else if k == ``Parser.Command.classInductive then some "classInductive"
  else if k == ``Parser.Command.instance then some "instance"
  else if k == ``Parser.Command.axiom then some "axiom"
  else none

/-- Process one parsed Lean command, updating `(curNs, scopeStack)` and
collecting `UserDeclEntry` items (total, fuel-bounded). -/
def collectFromCommand (modName : Name) (stx : Syntax)
    (curNs : Name) (stack : List ScopeEntry) (fuel : Nat := 16384) :
    Option (Name × List ScopeEntry × Array UserDeclEntry) :=
  match fuel with
  | 0 => none
  | k + 1 =>
    let kind := stx.getKind
    if kind == ``Parser.Command.namespace then
      let id := if stx.getArgs.size > 1 && stx[1].isIdent then
        stx[1].getId else Name.anonymous
      let added := id.components
      let nextNs := if id.isAnonymous then curNs else curNs ++ id
      some (nextNs, .ns added :: stack, #[])
    else if kind == ``Parser.Command.section then
      let optId :=
        if stx.getArgs.size > 1 && !stx[1].isNone && stx[1].getArgs.size > 0 &&
            stx[1][0].isIdent then
          some stx[1][0].getId
        else none
      some (curNs, .sec optId :: stack, #[])
    else if kind == ``Parser.Command.end then
      let optEndName :=
        if stx.getArgs.size > 1 && !stx[1].isNone && stx[1].getArgs.size > 0 &&
            stx[1][0].isIdent then
          some stx[1][0].getId
        else none
      match optEndName with
      | none =>
        match stack with
        | .ns added :: rest => some (dropNameSuffix curNs added, rest, #[])
        | .sec _ :: rest => some (curNs, rest, #[])
        | [] => some (Name.anonymous, [], #[])
      | some endId =>
        -- Pop matching scope(s) corresponding to `endId`.
        let rec popScope (ns : Name) (stk : List ScopeEntry) (rem : Nat) :
            Name × List ScopeEntry :=
          match rem, stk with
          | 0, s => (ns, s)
          | _, [] => (ns, [])
          | r + 1, .sec (some sName) :: rest =>
            if sName == endId then (ns, rest) else popScope ns rest r
          | r + 1, .sec none :: rest => popScope ns rest r
          | r + 1, .ns added :: rest =>
            let ns' := dropNameSuffix ns added
            let endComps := endId.components
            if added == endComps then (ns', rest)
            else if endComps.length < added.length &&
                added.drop (added.length - endComps.length) == endComps then
              let remaining := added.take (added.length - endComps.length)
              (dropNameSuffix ns endComps, .ns remaining :: rest)
            else
              popScope ns' rest r
        let (ns', stk') := popScope curNs stack (stack.length + 1)
        some (ns', stk', #[])
    else if kind == ``Parser.Command.in then
      if stx.getArgs.size < 3 then
        some (curNs, stack, #[])
      else do
        let (tmpNs, tmpStack, d1) ←
          collectFromCommand modName stx[0] curNs stack k
        let (_, _, d2) ← collectFromCommand modName stx[2] tmpNs tmpStack k
        return (curNs, stack, d1 ++ d2)
    else if kind == ``Parser.Command.mutual then
      if stx.getArgs.size < 2 then
        some (curNs, stack, #[])
      else
        let rec goMutual (items : List Syntax) (ns : Name)
            (stk : List ScopeEntry) (acc : Array UserDeclEntry) :
            Nat → Option (Name × List ScopeEntry × Array UserDeclEntry)
          | 0 => none
          | m + 1 =>
            match items with
            | [] => some (ns, stk, acc)
            | it :: rest => do
              let (ns', stk', ds) ← collectFromCommand modName it ns stk k
              goMutual rest ns' stk' (acc ++ ds) m
        goMutual stx[1].getArgs.toList curNs stack #[] (stx[1].getArgs.size + 1)
    else if kind == ``Parser.Command.declaration then
      if stx.getArgs.size < 2 then
        some (curNs, stack, #[])
      else
        let mods := stx[0]
        let body := stx[1]
        let isPriv := syntaxHasKind mods ``Parser.Command.private
        match declBodyKind? body, extractDeclId? body with
        | some dKind, some rawId =>
          let fullName := qualifyName curNs rawId
          let topEntry : UserDeclEntry := {
            module := modName
            name := fullName
            kind := dKind
            isPrivate := isPriv
          }
          let locals? := collectLocalRecDecls modName fullName isPriv body
          match locals? with
          | none => none
          | some locals => some (curNs, stack, #[topEntry] ++ locals)
        | _, _ => some (curNs, stack, #[])
    else
      some (curNs, stack, #[])

/-- Parse Lean source text via `Lean.Parser.parseCommand` and return all
explicit user-authored declarations (total, bounded command loop). -/
def collectUserDeclarations (parserEnv : Environment) (modName : Name)
    (source : String) (maxCommands : Nat := 4096) :
    IO (Except String (Array UserDeclEntry)) := do
  let ctx := Parser.mkInputContext source s!"<{modName}>"
  let (_, st0, log0) ← Parser.parseHeader ctx
  if log0.hasErrors || st0.recovering then
    return .error s!"header parse error in {modName}"
  let mut st := st0
  let mut log := log0
  let mut curNs := Name.anonymous
  let mut stack : List ScopeEntry := []
  let mut acc : Array UserDeclEntry := #[]
  let mut finished := false
  for _ in [0 : maxCommands] do
    let prevPos := st.pos
    let (stx, st1, log1) :=
      Parser.parseCommand ctx { env := parserEnv, options := {} } st log
    st := st1
    log := log1
    if log.hasErrors || st.recovering then
      return .error s!"command parse error in {modName}"
    if stx.isOfKind ``Parser.Command.eoi then
      finished := true
      break
    if st.pos <= prevPos then
      return .error s!"parser made no progress in {modName}"
    match collectFromCommand modName stx curNs stack with
    | none => return .error "auditFuelExhausted in collectFromCommand"
    | some (ns', stk', ds) =>
      curNs := ns'
      stack := stk'
      acc := acc ++ ds
  if !finished then
    return .error "auditFuelExhausted: maxCommands exceeded"
  return .ok acc

def isAuthoredSpecDefKind (k : String) : Bool :=
  k == "def" || k == "abbrev" || k == "theorem" || k == "letRec"

/-- Resolve AST-parsed user spec declarations against an environment snapshot
(exact name or matching private name). Genuine compiler-generated auxiliaries
(`MyInd.noConfusion`, `MyInd.ctorIdx`, etc.) are never in `userDecls` as
authored defs, so they are excluded with 0 false positives while authored
spoofs like `Spoof.noConfusion` are always resolved. -/
def resolveAuthoredSpecDefs (snap : EnvSnapshot)
    (userDecls : Array UserDeclEntry) : Array (UserDeclEntry × Name × ConstantInfo) := Id.run do
  let mut out : Array (UserDeclEntry × Name × ConstantInfo) := #[]
  for ud in userDecls do
    if !isAuthoredSpecDefKind ud.kind then continue
    let mut matched := false
    if !ud.isPrivate then
      if let some ci := snap.lookup ud.name then
        out := out.push (ud, ud.name, ci)
        matched := true
    if !matched then
      -- Match private / local-helper mangled names (`_private.<mod>.0.<name>`).
      for (n, ci, _) in snap.targetDecls do
        if isPrivateName n && privateToUserName n == ud.name then
          out := out.push (ud, n, ci)
          matched := true
          break
  return out

/-- Collect unused leading binder names from a definition value (`.lam`) or
theorem statement (`.forallE`), plus dead `let` bindings that discard an
argument. Total and fuel-bounded (`none` on fuel exhaustion). -/
def collectUnusedBindersExpr (ci : ConstantInfo) (fuel : Nat := 1024) :
    Option (Array Name) :=
  let rec walkLam (e : Expr) (acc : Array Name) : Nat → Option (Array Name)
    | 0 => none
    | k + 1 =>
      match e with
      | .mdata _ inner => walkLam inner acc k
      | .lam bName _ body bi =>
        let acc' :=
          if bi == .instImplicit then acc
          else if !body.hasLooseBVar 0 then acc.push bName
          else
            -- Catch dead-let pass-through: `fun x => let _ := x; c` where `c`
            -- does not mention either `x` (bvar 1) or the let-bound var (0).
            match body with
            | .letE _ _ (.bvar 0) letBody _ =>
              if !letBody.hasLooseBVar 0 && !letBody.hasLooseBVar 1 then
                acc.push bName
              else acc
            | _ => acc
        walkLam body acc' k
      | _ => some acc
  let rec walkForall (e : Expr) (acc : Array Name) : Nat → Option (Array Name)
    | 0 => none
    | k + 1 =>
      match e with
      | .mdata _ inner => walkForall inner acc k
      | .forallE bName _ body bi =>
        let acc' :=
          if bi == .instImplicit then acc
          else if !body.hasLooseBVar 0 then acc.push bName
          else acc
        walkForall body acc' k
      | _ => some acc
  match ci with
  | .defnInfo dv => walkLam dv.value #[] fuel
  | .thmInfo tv => walkForall tv.type #[] fuel
  | _ => some #[]

/-- Run the V6 AST-origin anti-vacuity unused-binder audit on all authored spec
definitions resolved from `userDecls`. -/
def auditAuthoredSpecDefsAntiVacuity (snap : EnvSnapshot)
    (userDecls : Array UserDeclEntry) : Array ProtoViolation := Id.run do
  let mut vs : Array ProtoViolation := #[]
  for (_, envName, ci) in resolveAuthoredSpecDefs snap userDecls do
    match collectUnusedBindersExpr ci with
    | none =>
      vs := vs.push {
        vector := .v6AntiVacuityAst
        tag := "auditFuelExhausted"
        decl := envName
        detail := "collectUnusedBindersExpr exhausted fuel"
      }
    | some unused =>
      if !unused.isEmpty then
        vs := vs.push {
          vector := .v6AntiVacuityAst
          tag := "v6AuthoredSpecUnusedBinder"
          decl := envName
          detail := s!"authored spec declaration has unused binder(s): {unused}"
        }
  return vs

/-! ## V7: `partial_fixpoint` & Native-Evaluation Claim-Cone Guard -/

def isNativeEvalAxiomName (n : Name) : Bool :=
  n == ``Lean.ofReduceBool || n == ``Lean.ofReduceNat ||
  n == ``Lean.trustCompiler || nameHasComponent n `_native

/-- Identify Lean's computational `partial_fixpoint` kernel combinators
(`Lean.Order.fix`, `CCPO`, `FlatOrder`, `MonoBind`, `MonadTail`, `admissible`,
`chain`, and generated `.partial_correctness` / `.fixpoint_induct` helpers).
Distinct from `Prop`-erased `CompleteLattice` (`coinductive_fixpoint` /
`inductive_fixpoint` such as `Trusted.ITree.Diverges`). -/
def isComputationalPartialFixpointConst (n : Name) : Bool :=
  if (`Lean.Order).isPrefixOf n then
    let s := n.toString
    n == `Lean.Order.fix || n == `Lean.Order.fix_eq ||
    n == `Lean.Order.fix_induct || n == `Lean.Order.monotone_fix ||
    n == `Lean.Order.CCPO || (`Lean.Order.CCPO).isPrefixOf n ||
    hasSubstr s "instCCPO" ||
    n == `Lean.Order.FlatOrder || (`Lean.Order.FlatOrder).isPrefixOf n ||
    n == `Lean.Order.MonoBind || (`Lean.Order.MonoBind).isPrefixOf n ||
    hasSubstr s "instMonoBind" ||
    (`Lean.Order.MonadTail).isPrefixOf n ||
    hasSubstr s "admissible" ||
    n == `Lean.Order.chain || n == `Lean.Order.Chain ||
    n == `Lean.Order.is_chain
  else
    match n with
    | .str _ last => last == "partial_correctness" || last == "fixpoint_induct"
    | _ => false

/-- Broader `Lean.Order.*` predicate (including `Prop`-level `CompleteLattice`
fixpoints) used for corpus calibration diagnostics. -/
def isAnyLeanOrderFixpointConst (n : Name) : Bool :=
  isComputationalPartialFixpointConst n || (`Lean.Order).isPrefixOf n

/-- Traverse the transitive kernel dependency closure of `roots` (walking
types, values, opaque bodies, and recursor rules) to detect both native
evaluation axioms (`nativeDecideReached`) and computational `partial_fixpoint`
combinators (`partialFixpointInClaimCone`). Total and fuel-bounded. -/
def checkPartialFixpointClaimCone (snap : EnvSnapshot) (roots : Array Name)
    (fuel : Nat := 200000) (includePropLatticeFixpoints : Bool := false) :
    Array ProtoViolation := Id.run do
  let mut vs : Array ProtoViolation := #[]
  let mut visited : NameSet := {}
  let mut pending : List Name := []
  for r in roots do
    unless visited.contains r do
      visited := visited.insert r
      pending := r :: pending
  let mut finished := false
  for _ in [0 : fuel] do
    match pending with
    | [] => finished := true; break
    | n :: rest =>
      pending := rest
      if isNativeEvalAxiomName n then
        vs := vs.push {
          vector := .v7PartialFixpointCone
          tag := "nativeDecideReached"
          decl := n
          detail := s!"native-evaluation axiom {n} reached in claim cone"
        }
      let isFix :=
        if includePropLatticeFixpoints then isAnyLeanOrderFixpointConst n
        else isComputationalPartialFixpointConst n
      if isFix then
        vs := vs.push {
          vector := .v7PartialFixpointCone
          tag := "partialFixpointInClaimCone"
          decl := n
          detail := s!"partial_fixpoint combinator {n} reached in claim cone"
        }
      if let some ci := snap.lookup n then
        for dep in collectDeclEdges ci do
          unless visited.contains dep do
            visited := visited.insert dep
            pending := dep :: pending
  if !finished then
    vs := vs.push {
      vector := .v7PartialFixpointCone
      tag := "auditFuelExhausted"
      decl := Name.anonymous
      detail := s!"checkPartialFixpointClaimCone exhausted fuel ({fuel})"
    }
  return vs

/-! ## Live Unit & Adversarial Fixtures -/

/-! ### V2 Benign Nested Inductive Fixture -/

inductive RoseTree (α : Type) where
  | leaf : α → RoseTree α
  | node : List (RoseTree α) → RoseTree α

def roseCount {α : Type} : RoseTree α → Nat
  | .leaf _ => 1
  | .node cs => 1 + cs.length

/-! ### V5 Live Lean 4.34.1 Literal-Collision Baseline & Prototype Checks -/

-- Confirm live Lean 4.34.1 `Json.parse` collapses distinct lone surrogates to
-- `U+FFFD` (65533) and `String.toNat?` accepts underscore `"1_0"`.
def lean434SurrogatesCollide : Bool :=
  match Json.parse "\"\\ud800\"", Json.parse "\"\\ud801\"" with
  | .ok (.str s1), .ok (.str s2) =>
    s1 == s2 && s1.toList.map Char.toNat == [0xFFFD]
  | _, _ => false

#guard lean434SurrogatesCollide == true
#guard "1_0".toNat? == some 10

-- V5 prototype canonical `natVal` tests.
#guard validateNatLitCanonical "0" == true
#guard validateNatLitCanonical "10" == true
#guard validateNatLitCanonical "1234567890" == true
#guard validateNatLitCanonical "1_0" == false
#guard validateNatLitCanonical "_1" == false
#guard validateNatLitCanonical "1_" == false
#guard validateNatLitCanonical "010" == false
#guard validateNatLitCanonical "+10" == false
#guard validateNatLitCanonical "-1" == false
#guard validateNatLitCanonical " 10" == false
#guard validateNatLitCanonical "10 " == false
#guard validateNatLitCanonical "" == false
#guard validateNatLitCanonical "١٠" == false

-- V5 prototype JSON string-escape / surrogate tests.
#guard (validateJsonStringEscapes "{\"strVal\":\"hello\"}").isOk == true
#guard (validateJsonStringEscapes "{\"strVal\":\"\\uD83D\\uDE00\"}").isOk == true
#guard (validateJsonStringEscapes "{\"strVal\":\"\\\\ud800\"}").isOk == true
#guard (validateJsonStringEscapes "{\"strVal\":\"\\\\\\\\\\\\ud800\"}").isOk == true
#guard (validateJsonStringEscapes "{\"strVal\":\"\\ud800\"}").isOk == false
#guard (validateJsonStringEscapes "{\"strVal\":\"\\uD800\"}").isOk == false
#guard (validateJsonStringEscapes "{\"strVal\":\"\\udc00\"}").isOk == false
#guard (validateJsonStringEscapes "{\"strVal\":\"\\uDfFf\"}").isOk == false
#guard (validateJsonStringEscapes "{\"strVal\":\"\\udc00\\ud800\"}").isOk == false
#guard (validateJsonStringEscapes "{\"strVal\":\"\\ud800a\\udc00\"}").isOk == false
#guard (validateJsonStringEscapes "{\"strVal\":\"\\ud800\\ud800\\udc00\"}").isOk == false
#guard (validateJsonStringEscapes "{\"strVal\":\"\\\\\\\\\\ud800\"}").isOk == false

/-! ### V6 Live Spoof & Genuine Inductive Fixtures -/

namespace V6Fixtures
section
set_option linter.unusedVariables false

inductive MyInd where
  | mk : Nat → MyInd

def Spoof.noConfusion (unusedArg : Nat) : Prop := True
def Spoof.noConfusionType (unusedArg : Nat) : Prop := True
def Spoof.ctorIdx (unusedArg : Nat) : Prop := True
def Spoof.splitter (unusedArg : Nat) : Prop := True
def Spoof.injEq (unusedArg : Nat) : Prop := True
def Spoof.rec (unusedArg : Nat) : Prop := True
def Spoof.casesOn (unusedArg : Nat) : Prop := True
private def PrivSpoof.noConfusion (unusedArg : Nat) : Prop := True
def DeadLet.noConfusion (unusedArg : Nat) : Prop :=
  let _ := unusedArg
  True

def OuterWithWhere (y : Nat) : Prop :=
  noConfusion y
where
  noConfusion (unusedArg : Nat) : Prop := True

def OuterWithLetRec (y : Nat) : Prop :=
  let rec casesOn (unusedArg : Nat) : Prop := True
  casesOn y

def GenuineUsedSpec (x : Nat) : Prop := x = x

end
end V6Fixtures

/-! ### V7 Live `partial_fixpoint Option` Kernel-vs-Compiler Divergence -/

namespace V7Fixture

def search (n : Nat) : Option Nat :=
  if n * n = 2 then some n else search (n + 1)
partial_fixpoint

theorem search_sound (n r : Nat) (h : search n = some r) : r * r = 2 := by
  refine search.partial_correctness (fun _ r => r * r = 2) ?_ n r h
  intro _ ih n r h
  split at h
  · cases h; assumption
  · exact ih _ _ h

theorem no_square_two : ¬ ∃ n : Nat, n * n = 2 := by
  rintro ⟨n, h⟩
  match n with
  | 0 | 1 => contradiction
  | n + 2 =>
    have : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by grind
    omega

def found : Bool := (search 0).isSome

theorem found_eq_false : found = false := by
  have : search 0 = none := by
    cases h : search 0 with
    | none => rfl
    | some r => exact absurd ⟨r, search_sound 0 r h⟩ no_square_two
  simp [found, this]

-- Helper wrapping `found` to test transitive cone detection.
def indirectFound : Bool := found
theorem indirect_claim : indirectFound = false := found_eq_false

end V7Fixture

-- Live Lean 4.34.1 compiler bug: `#guard` evaluates `V7Fixture.found` via the
-- compiled evaluator and gets `true`, contradicting `V7Fixture.found_eq_false`!
#guard V7Fixture.found == true

/-! ### Synthetic Builders for V1, V2, V4, V7 Guard Tests -/

def mkV1SyntheticSuites (env : Environment) :
    Array (String × Array ProtoViolation × String) := Id.run do
  let baseClean := EnvSnapshot.ofEnvironment env (· == `Init.Prelude)
  let emptyTarget := EnvSnapshot.ofEntries #[] (some env)
  let polyDef : ConstantInfo := .defnInfo {
    name := ``Bool.true
    levelParams := [`u]
    type := .forallE `α (.sort (.param `u)) (.sort (.param `u)) .default
    value := .lam `α (.sort (.param `u)) (.bvar 0) .default
    hints := .abbrev
    safety := .safe
  }
  let badKindDef : ConstantInfo := .defnInfo {
    name := ``Bool.true
    levelParams := []
    type := .sort .zero
    value := .forallE `P (.sort .zero) (.forallE `h (.bvar 0) (.bvar 1) .default) .default
    hints := .abbrev
    safety := .safe
  }
  let badOriginCtor : ConstantInfo := .ctorInfo {
    name := ``Bool.true
    levelParams := []
    type := .const ``Bool []
    induct := ``Bool
    cidx := 1
    numParams := 0
    numFields := 0
    isUnsafe := false
  }
  let fakeBoolInd : ConstantInfo := .inductInfo {
    name := ``Bool
    levelParams := [`u]
    type := .sort (.succ (.param `u))
    numParams := 0
    numIndices := 0
    all := [``Bool]
    ctors := [``Bool.true]
    numNested := 0
    isRec := false
    isUnsafe := false
    isReflexive := false
  }
  let dottedName := Name.str .anonymous "Bool.true"
  let dottedDef : ConstantInfo := .defnInfo {
    name := dottedName
    levelParams := []
    type := .sort .zero
    value := .const ``True []
    hints := .abbrev
    safety := .safe
  }
  let privName :=
    Name.mkStr (Name.mkStr (Name.mkNum
      (Name.mkStr (Name.mkStr .anonymous "_private") "SpoofMod") 0) "Bool") "true"
  let privDef : ConstantInfo := .defnInfo {
    name := privName
    levelParams := []
    type := .sort .zero
    value := .const ``True []
    hints := .abbrev
    safety := .safe
  }
  let nsName := `Spoof.Bool.true
  let nsDef : ConstantInfo := .defnInfo {
    name := nsName
    levelParams := []
    type := .sort .zero
    value := .const ``True []
    hints := .abbrev
    safety := .safe
  }

  let basePoly := EnvSnapshot.ofEntries #[(``Bool.true, polyDef, some `FakeBase)] (some env)
  let baseBadKind := EnvSnapshot.ofEntries #[(``Bool.true, badKindDef, some `Init.Prelude)] (some env)
  let baseBadOrig := EnvSnapshot.ofEntries #[(``Bool.true, badOriginCtor, some `OtherMod)] (some env)
  let baseLocalOrig := EnvSnapshot.ofEntries #[(``Bool.true, badOriginCtor, none)] (some env)
  let baseMutatedBool := EnvSnapshot.ofEntries #[(``Bool, fakeBoolInd, some `Init.Prelude)] (some env)
  let targetClaimInit := EnvSnapshot.ofEntries #[(``Bool.true, badOriginCtor, some `Init.Prelude)] (some env)
  let targetDotted := EnvSnapshot.ofEntries #[(dottedName, dottedDef, some `SpoofMod)] (some env)
  let targetPriv := EnvSnapshot.ofEntries #[(privName, privDef, some `SpoofMod)] (some env)
  let targetNs := EnvSnapshot.ofEntries #[(nsName, nsDef, some `SpoofMod)] (some env)

  return #[
    ("v1_benign_init_prelude", checkBoolTrueInvariant baseClean emptyTarget, ""),
    ("v1_base_poly_def", checkBoolTrueInvariant basePoly emptyTarget, "v1BoolTrueNonEmptyLevelParams"),
    ("v1_base_bad_kind", checkBoolTrueInvariant baseBadKind emptyTarget, "v1BoolTrueBadKind"),
    ("v1_base_bad_origin", checkBoolTrueInvariant baseBadOrig emptyTarget, "v1BoolTrueBadOrigin"),
    ("v1_base_local_origin", checkBoolTrueInvariant baseLocalOrig emptyTarget, "v1BoolTrueBadOrigin"),
    ("v1_mutated_bool_ind", checkBoolTrueInvariant baseMutatedBool emptyTarget, "v1BoolInductiveMalformed"),
    ("v1_target_redefines_init", checkBoolTrueInvariant baseClean targetClaimInit, "v1BoolTrueTargetRedefinesCore"),
    ("v1_target_dotted", checkBoolTrueInvariant baseClean targetDotted, "v1BoolTrueDottedCollision"),
    ("v1_target_private", checkBoolTrueInvariant baseClean targetPriv, "v1BoolTruePrivateShadow"),
    ("v1_target_namespace", checkBoolTrueInvariant baseClean targetNs, "v1BoolTrueNamespaceShadow")
  ]

def mkV2SyntheticSuites (env : Environment) :
    Array (String × Array ProtoViolation × String) := Id.run do
  -- `nanoda_lib#97` Cov / non-prefixed Mk / _nested.Cov_1 / Proj(Cov,0,Mk...)
  let covInd : ConstantInfo := .inductInfo {
    name := `Cov
    levelParams := [`u]
    type := .forallE `P (.sort (.param `u))
      (.forallE `α (.sort Level.one) (.sort (.succ (.param `u))) .default) .default
    numParams := 2
    numIndices := 0
    all := [`Cov]
    ctors := [`Mk]
    numNested := 0
    isRec := false
    isUnsafe := false
    isReflexive := false
  }
  let mkCtor : ConstantInfo := .ctorInfo {
    name := `Mk
    levelParams := [`u]
    type := .forallE `P (.sort (.param `u))
      (.forallE `α (.sort Level.one)
        (.forallE `Q (.sort (.param `u))
          (mkApp2 (.const `Cov [.param `u]) (.bvar 2) (.bvar 1)) .default)
        .default) .default
    induct := `Cov
    cidx := 0
    numParams := 2
    numFields := 1
    isUnsafe := false
  }
  let nestedAuxInd : ConstantInfo := .inductInfo {
    name := `_nested.Cov_1
    levelParams := []
    type := .sort Level.one
    numParams := 0
    numIndices := 0
    all := [`_nested.Cov_1]
    ctors := [`Mk]
    numNested := 0
    isRec := false
    isUnsafe := false
    isReflexive := false
  }
  let badProjDef : ConstantInfo := .defnInfo {
    name := `Shadow.badProj
    levelParams := []
    type := .sort .zero
    value := .proj `Cov 0
      (.mdata {} (mkApp3 (.const `Mk [.zero]) (.const ``False []) (.const ``Nat [])
        (.const ``True [])))
    hints := .abbrev
    safety := .safe
  }
  -- Mismatched constructor projection wrapped in mdata + trivial letE.
  let boxA : ConstantInfo := .inductInfo {
    name := `BoxA
    levelParams := []
    type := .sort Level.one
    numParams := 0
    numIndices := 0
    all := [`BoxA]
    ctors := [`BoxA.mk]
    numNested := 0
    isRec := false
    isUnsafe := false
    isReflexive := false
  }
  let boxAMk : ConstantInfo := .ctorInfo {
    name := `BoxA.mk
    levelParams := []
    type := .forallE `x (.const ``Nat []) (.const `BoxA []) .default
    induct := `BoxA
    cidx := 0
    numParams := 0
    numFields := 1
    isUnsafe := false
  }
  let boxB : ConstantInfo := .inductInfo {
    name := `BoxB
    levelParams := []
    type := .sort Level.one
    numParams := 0
    numIndices := 0
    all := [`BoxB]
    ctors := [`BoxB.mk]
    numNested := 0
    isRec := false
    isUnsafe := false
    isReflexive := false
  }
  let boxBMk : ConstantInfo := .ctorInfo {
    name := `BoxB.mk
    levelParams := []
    type := .forallE `x (.const ``Nat []) (.const `BoxB []) .default
    induct := `BoxB
    cidx := 0
    numParams := 0
    numFields := 1
    isUnsafe := false
  }
  let mismatchProjDef : ConstantInfo := .defnInfo {
    name := `Box.mismatchProj
    levelParams := []
    type := .const ``Nat []
    value := .proj `BoxA 0
      (.mdata {} (.letE `tmp (.const `BoxB [])
        (.app (.const `BoxB.mk []) (.lit (.natVal 0))) (.bvar 0) false))
    hints := .abbrev
    safety := .safe
  }
  let oobProjDef : ConstantInfo := .defnInfo {
    name := `Box.oobProj
    levelParams := []
    type := .const ``Nat []
    value := .proj `BoxA 1 (.app (.const `BoxA.mk []) (.lit (.natVal 0)))
    hints := .abbrev
    safety := .safe
  }
  let partialProjDef : ConstantInfo := .defnInfo {
    name := `Box.partialProj
    levelParams := []
    type := .const ``Nat []
    value := .proj `BoxA 0 (.const `BoxA.mk [])
    hints := .abbrev
    safety := .safe
  }
  let multiCtorProjDef : ConstantInfo := .defnInfo {
    name := `Bool.badProj
    levelParams := []
    type := .const ``Nat []
    value := .proj ``Bool 0 (.const ``Bool.true [])
    hints := .abbrev
    safety := .safe
  }

  let s97 := EnvSnapshot.ofEntries #[
    (`Cov, covInd, some `V2),
    (`Mk, mkCtor, some `V2),
    (`_nested.Cov_1, nestedAuxInd, some `V2),
    (`Shadow.badProj, badProjDef, some `V2)
  ] (some env)
  let sMismatch := EnvSnapshot.ofEntries #[
    (`BoxA, boxA, some `V2), (`BoxA.mk, boxAMk, some `V2),
    (`BoxB, boxB, some `V2), (`BoxB.mk, boxBMk, some `V2),
    (`Box.mismatchProj, mismatchProjDef, some `V2)
  ] (some env)
  let sOob := EnvSnapshot.ofEntries #[
    (`BoxA, boxA, some `V2), (`BoxA.mk, boxAMk, some `V2),
    (`Box.oobProj, oobProjDef, some `V2)
  ] (some env)
  let sPartial := EnvSnapshot.ofEntries #[
    (`BoxA, boxA, some `V2), (`BoxA.mk, boxAMk, some `V2),
    (`Box.partialProj, partialProjDef, some `V2)
  ] (some env)
  let sMulti := EnvSnapshot.ofEntries #[
    (`Bool.badProj, multiCtorProjDef, some `V2)
  ] (some env)
  let roseEntries :=
    #[``RoseTree, ``RoseTree.leaf, ``RoseTree.node, ``roseCount].filterMap fun n =>
      (env.find? n).map fun ci => (n, ci, originInEnv? env n)
  let sBenignRose := EnvSnapshot.ofEntries roseEntries (some env)

  return #[
    ("v2_benign_rosetree", checkNestedInductiveAndProjIntegrity sBenignRose, ""),
    ("v2_nanoda97_nonprefixed", checkNestedInductiveAndProjIntegrity s97, "v2NonPrefixedCtor"),
    ("v2_nanoda97_nested_name", checkNestedInductiveAndProjIntegrity s97, "v2ReservedNestedName"),
    ("v2_nanoda97_shadow", checkNestedInductiveAndProjIntegrity s97, "v2CtorShadowCollision"),
    ("v2_proj_ctor_mismatch_mdata_let", checkNestedInductiveAndProjIntegrity sMismatch, "v2ProjCtorInductMismatch"),
    ("v2_proj_oob", checkNestedInductiveAndProjIntegrity sOob, "v2ProjIndexOutOfBounds"),
    ("v2_proj_partial_ctor", checkNestedInductiveAndProjIntegrity sPartial, "v2ProjCtorArityMismatch"),
    ("v2_proj_multi_ctor", checkNestedInductiveAndProjIntegrity sMulti, "v2ProjMultiOrZeroCtor"),
    ("v2_fuel_exhausted", checkNestedInductiveAndProjIntegrity sMismatch (exprFuel := 1), "auditFuelExhausted")
  ]

def mkFooInductive (retLevels : List Level) (indName : Name := `FooProto)
    (lparams : List Name := [`u]) (sortLvl : Level := .max Level.one (.param `u))
    (argRecLevels? : Option (List Level) := none) :
    Array (Name × ConstantInfo × Option Name) :=
  let ctorName := indName.str "mk"
  let indCi : ConstantInfo := .inductInfo {
    name := indName
    levelParams := lparams
    type := .forallE `α (.sort (.param `u)) (.sort sortLvl) .default
    numParams := 1
    numIndices := 0
    all := [indName]
    ctors := [ctorName]
    numNested := 0
    isRec := argRecLevels?.isSome
    isUnsafe := false
    isReflexive := false
  }
  let fieldTy :=
    match argRecLevels? with
    | none => .bvar 0
    | some rUs => .app (.const indName rUs) (.bvar 0)
  let ctorCi : ConstantInfo := .ctorInfo {
    name := ctorName
    levelParams := lparams
    type := .forallE `α (.sort (.param `u))
      (.forallE `a fieldTy (.app (.const indName retLevels) (.bvar 1)) .default)
      .default
    induct := indName
    cidx := 0
    numParams := 1
    numFields := 1
    isUnsafe := false
  }
  #[(indName, indCi, some `V4), (ctorName, ctorCi, some `V4)]

def mkV4SyntheticSuites (env : Environment) :
    Array (String × Array ProtoViolation × String) := Id.run do
  let u := Level.param `u
  let v := Level.param `v
  let sCanon := EnvSnapshot.ofEntries (mkFooInductive [u]) (some env)
  let sImax0 := EnvSnapshot.ofEntries (mkFooInductive [.imax .zero u]) (some env)
  let sNestedImax := EnvSnapshot.ofEntries
    (mkFooInductive [.imax .zero (.imax .zero u)]) (some env)
  let sMax0 := EnvSnapshot.ofEntries (mkFooInductive [.max .zero u]) (some env)
  let sImaxSelf := EnvSnapshot.ofEntries (mkFooInductive [.imax u u]) (some env)
  let sSwapped := EnvSnapshot.ofEntries
    (mkFooInductive [v, u] (lparams := [`u, `v])) (some env)
  let sRecArg := EnvSnapshot.ofEntries
    (mkFooInductive [u] (argRecLevels? := some [.imax .zero u])) (some env)
  let sSortImax := EnvSnapshot.ofEntries
    (mkFooInductive [u] (sortLvl := .imax .zero (.succ u))) (some env)
  return #[
    ("v4_canonical_foo", checkCtorReturnLevels sCanon, ""),
    ("v4_imax_0_u", checkCtorReturnLevels sImax0, "v4CtorReturnNonCanonicalLevels"),
    ("v4_nested_imax_0", checkCtorReturnLevels sNestedImax, "v4CtorReturnNonCanonicalLevels"),
    ("v4_max_0_u", checkCtorReturnLevels sMax0, "v4CtorReturnNonCanonicalLevels"),
    ("v4_imax_u_u", checkCtorReturnLevels sImaxSelf, "v4CtorReturnNonCanonicalLevels"),
    ("v4_swapped_params", checkCtorReturnLevels sSwapped, "v4CtorReturnNonCanonicalLevels"),
    ("v4_rec_arg_mismatch", checkCtorReturnLevels sRecArg, "v4CtorArgInductNonCanonicalLevels"),
    ("v4_induct_sort_imax_0", checkCtorReturnLevels sSortImax, "v4InductSortUnnormalizedImaxZero"),
    ("v4_fuel_exhausted", checkCtorReturnLevels sRecArg (fuel := 1), "auditFuelExhausted")
  ]

/-- Live kernel test for V4: Lean 4.34.1 kernel accepts canonical `Foo.{u}`
and rejects forged `Foo.{imax 0 u}`. -/
def testV4KernelLive (env : Environment) : IO (Bool × Bool) := do
  let mkDecl (indName : Name) (retLvl : Level) : Declaration :=
    .inductDecl [`u] 1 [{
      name := indName
      type := .forallE `α (.sort (.param `u)) (.sort (.max Level.one (.param `u))) .default
      ctors := [{
        name := indName.str "mk"
        type := .forallE `α (.sort (.param `u))
          (.forallE `a (.bvar 0)
            (.app (.const indName [retLvl]) (.bvar 1)) .default) .default
      }]
    }] false
  let now ← IO.getNumHeartbeats
  let threshold := (min (max (now + 500000) 1) (USize.size - 1)).toUSize
  let canonOk := match env.toKernelEnv.addDeclCore threshold 0
      (mkDecl `V4LiveCanonFoo (.param `u)) none with
    | .ok _ => true
    | .error _ => false
  let forgedRejected := match env.toKernelEnv.addDeclCore threshold 0
      (mkDecl `V4LiveForgedFoo (.imax .zero (.param `u))) none with
    | .ok _ => false
    | .error _ => true
  return (canonOk, forgedRejected)

/-! ### Live Compile-Time Verification (`run_cmd`) -/

def hasViolationTag (vs : Array ProtoViolation) (tag : String) : Bool :=
  if tag.isEmpty then vs.isEmpty else vs.any (·.tag == tag)

/-- Run the complete real-corpus zero-false-positive audit over compiled
`Init.Prelude`, `Trusted` (and `Trusted.*`), and `Anneal.NatBitwise`. -/
def runRealCorpusAudit (env : Environment) : IO Json := do
  let checkMod (label : String) (pred : Name → Bool) : IO Json := do
    let t0 ← IO.monoNanosNow
    let snap := EnvSnapshot.ofEnvironment env pred
    let v1 := checkBoolTrueInSnapshot snap (isTargetReplay := false)
    let v2 := checkNestedInductiveAndProjIntegrity snap
    let v4 := checkCtorReturnLevels snap
    let roots := snap.targetDecls.map (·.1)
    let v7Comp := checkPartialFixpointClaimCone snap roots
      (includePropLatticeFixpoints := false)
    let v7AllOrder := checkPartialFixpointClaimCone snap roots
      (includePropLatticeFixpoints := true)
    let t1 ← IO.monoNanosNow
    let elapsedMs := (t1 - t0).toFloat / 1000000.0
    return Json.mkObj [
      ("corpus", toJson label),
      ("declarations", toJson snap.targetDecls.size),
      ("v1Violations", toJson v1.size),
      ("v2Violations", toJson v2.size),
      ("v4Violations", toJson v4.size),
      ("v7ComputationalPartialFixpointViolations", toJson v7Comp.size),
      ("v7AllLeanOrderDiagnosticHits", toJson v7AllOrder.size),
      ("elapsedMs", toJson elapsedMs)
    ]
  let preludeJ ← checkMod "Init.Prelude" (· == `Init.Prelude)
  let trustedJ ← checkMod "Trusted" (fun m =>
    m == `Trusted || m.toString.startsWith "Trusted.")
  let natBitwiseJ ← checkMod "Anneal.NatBitwise" (· == `Anneal.NatBitwise)
  return Json.arr #[preludeJ, trustedJ, natBitwiseJ]

-- Compile-time end-to-end verification of all Lean prototype guards + corpus.
run_meta do
  let env ← getEnv

  -- 1. V1 suites.
  for (label, vs, expectedTag) in mkV1SyntheticSuites env do
    unless hasViolationTag vs expectedTag do
      throwError "V1 check failed for {label}: expected={expectedTag}, got={repr vs}"

  -- 2. V2 suites.
  for (label, vs, expectedTag) in mkV2SyntheticSuites env do
    unless hasViolationTag vs expectedTag do
      throwError "V2 check failed for {label}: expected={expectedTag}, got={repr vs}"

  -- 3. V4 suites + live Lean 4.34.1 kernel verification.
  for (label, vs, expectedTag) in mkV4SyntheticSuites env do
    unless hasViolationTag vs expectedTag do
      throwError "V4 check failed for {label}: expected={expectedTag}, got={repr vs}"
  let (v4CanonOk, v4ForgedRejected) ← testV4KernelLive env
  unless v4CanonOk && v4ForgedRejected do
    throwError "V4 live kernel check failed: canonOk={v4CanonOk} \
      forgedRejected={v4ForgedRejected}"

  -- 4. V6 AST-parsed `collectUserDeclarations` vs heuristic suffix filter.
  let v6Source := "
namespace Anneal.BoolTrueAndCheckerStormProto.V6Fixtures
inductive MyInd where
  | mk : Nat → MyInd
def Spoof.noConfusion (unusedArg : Nat) : Prop := True
def Spoof.noConfusionType (unusedArg : Nat) : Prop := True
def Spoof.ctorIdx (unusedArg : Nat) : Prop := True
def Spoof.splitter (unusedArg : Nat) : Prop := True
def Spoof.injEq (unusedArg : Nat) : Prop := True
def Spoof.rec (unusedArg : Nat) : Prop := True
def Spoof.casesOn (unusedArg : Nat) : Prop := True
private def PrivSpoof.noConfusion (unusedArg : Nat) : Prop := True
def DeadLet.noConfusion (unusedArg : Nat) : Prop :=
  let _ := unusedArg
  True
def OuterWithWhere (y : Nat) : Prop :=
  noConfusion y
where
  noConfusion (unusedArg : Nat) : Prop := True
def OuterWithLetRec (y : Nat) : Prop :=
  let rec casesOn (unusedArg : Nat) : Prop := True
  casesOn y
def GenuineUsedSpec (x : Nat) : Prop := x = x
end Anneal.BoolTrueAndCheckerStormProto.V6Fixtures
"
  let userDecls ← match ← collectUserDeclarations env `V6FixturesMod v6Source with
    | .ok ds => pure ds
    | .error err => throwError "V6 parse failed: {err}"
  -- Build a snapshot containing our live V6Fixtures constants + MyInd auxes.
  let pfx := `Anneal.BoolTrueAndCheckerStormProto.V6Fixtures
  let mut v6Entries : Array (Name × ConstantInfo × Option Name) := #[]
  for (n, ci) in env.constants.map₂.toList do
    let u := privateToUserName n
    if pfx.isPrefixOf u then
      v6Entries := v6Entries.push (n, ci, some `V6FixturesMod)
  let v6Snap := EnvSnapshot.ofEntries v6Entries (some env)
  -- Verify legacy heuristic WOULD skip every Spoof.* compiler-suffix name.
  unless legacyHeuristicSkipCompilerSuffix (pfx ++ `Spoof.noConfusion) &&
      legacyHeuristicSkipCompilerSuffix (pfx ++ `Spoof.noConfusionType) &&
      legacyHeuristicSkipCompilerSuffix (pfx ++ `Spoof.ctorIdx) &&
      legacyHeuristicSkipCompilerSuffix (pfx ++ `Spoof.splitter) &&
      legacyHeuristicSkipCompilerSuffix (pfx ++ `Spoof.injEq) &&
      legacyHeuristicSkipCompilerSuffix (pfx ++ `Spoof.rec) &&
      legacyHeuristicSkipCompilerSuffix (pfx ++ `Spoof.casesOn) do
    throwError "V6 legacy heuristic baseline check failed"
  let v6Violations := auditAuthoredSpecDefsAntiVacuity v6Snap userDecls
  let caughtNames := v6Violations.map (fun v => privateToUserName v.decl)
  let mustCatch : Array Name := #[
    pfx ++ `Spoof.noConfusion,
    pfx ++ `Spoof.noConfusionType,
    pfx ++ `Spoof.ctorIdx,
    pfx ++ `Spoof.splitter,
    pfx ++ `Spoof.injEq,
    pfx ++ `Spoof.rec,
    pfx ++ `Spoof.casesOn,
    pfx ++ `PrivSpoof.noConfusion,
    pfx ++ `DeadLet.noConfusion,
    pfx ++ `OuterWithWhere.noConfusion,
    pfx ++ `OuterWithLetRec.casesOn
  ]
  for req in mustCatch do
    unless caughtNames.contains req do
      throwError "V6 missed authored spoof {req}; caught={caughtNames}"
  -- Genuine compiler auxiliaries and used spec must NOT be flagged (0 FP).
  let mustNotCatch : Array Name := #[
    pfx ++ `MyInd.noConfusion,
    pfx ++ `MyInd.noConfusionType,
    pfx ++ `MyInd.ctorIdx,
    pfx ++ `MyInd.rec,
    pfx ++ `MyInd.casesOn,
    pfx ++ `GenuineUsedSpec
  ]
  for okN in mustNotCatch do
    if caughtNames.contains okN then
      throwError "V6 false positive on {okN}"

  -- 5. V7 claim-cone checks (live `partial_fixpoint` + synthetic `_native`).
  let v7Snap := EnvSnapshot.ofEntries #[] (some env)
  let v7Direct := checkPartialFixpointClaimCone v7Snap #[``V7Fixture.found_eq_false]
  unless hasViolationTag v7Direct "partialFixpointInClaimCone" do
    throwError "V7 failed to catch live partial_fixpoint in found_eq_false"
  let v7Indirect := checkPartialFixpointClaimCone v7Snap #[``V7Fixture.indirect_claim]
  unless hasViolationTag v7Indirect "partialFixpointInClaimCone" do
    throwError "V7 failed to catch transitive partial_fixpoint in indirect_claim"
  -- Synthetic native-evaluation axiom reached in claim cone.
  let fakeNativeAxName :=
    ((`V7Synth.claim._native).str ("native" ++ "_decide")).str "ax_1_1"
  let fakeNativeAx : ConstantInfo := .axiomInfo {
    name := fakeNativeAxName
    levelParams := []
    type := mkApp3 (.const ``Eq [Level.one]) (.const ``Bool [])
      (.const ``Bool.true []) (.const ``Bool.true [])
    isUnsafe := false
  }
  let fakeNativeThm : ConstantInfo := .thmInfo {
    name := `V7Synth.claim
    levelParams := []
    type := .const ``True []
    value := .const fakeNativeAxName []
  }
  let sNative := EnvSnapshot.ofEntries #[
    (fakeNativeAx.name, fakeNativeAx, some `V7Synth),
    (fakeNativeThm.name, fakeNativeThm, some `V7Synth)
  ] (some env)
  let v7Nat := checkPartialFixpointClaimCone sNative #[`V7Synth.claim]
  unless hasViolationTag v7Nat "nativeDecideReached" do
    throwError "V7 failed to catch _native axiom in claim cone"
  -- Fuel exhaustion fails closed.
  let v7Fuel := checkPartialFixpointClaimCone v7Snap #[``V7Fixture.found_eq_false] (fuel := 1)
  unless hasViolationTag v7Fuel "auditFuelExhausted" do
    throwError "V7 failed to fail closed on fuel exhaustion"

  -- 6. Real-corpus 0-FP check on Init.Prelude, Trusted, Anneal.NatBitwise.
  let preludeSnap := EnvSnapshot.ofEnvironment env (· == `Init.Prelude)
  let trustedSnap := EnvSnapshot.ofEnvironment env (fun m =>
    m == `Trusted || m.toString.startsWith "Trusted.")
  let natBitSnap := EnvSnapshot.ofEnvironment env (· == `Anneal.NatBitwise)
  for (label, snap) in #[
      ("Init.Prelude", preludeSnap),
      ("Trusted", trustedSnap),
      ("Anneal.NatBitwise", natBitSnap)] do
    if snap.targetDecls.isEmpty then
      throwError "corpus snapshot empty for {label}"
    let v1 := checkBoolTrueInSnapshot snap (isTargetReplay := false)
    unless v1.isEmpty do throwError "V1 FP on {label}: {repr v1}"
    let v2 := checkNestedInductiveAndProjIntegrity snap
    unless v2.isEmpty do throwError "V2 FP on {label}: {repr v2}"
    let v4 := checkCtorReturnLevels snap
    unless v4.isEmpty do throwError "V4 FP on {label}: {repr v4}"
    let v7 := checkPartialFixpointClaimCone snap (snap.targetDecls.map (·.1))
    unless v7.isEmpty do throwError "V7 FP on {label}: {repr v7}"
  -- Verify `Trusted.ITree.Diverges` `coinductive_fixpoint` is distinguished:
  -- 0 computational hits, >0 broad `Lean.Order.*` diagnostic hits.
  let trustedBroad := checkPartialFixpointClaimCone trustedSnap
    (trustedSnap.targetDecls.map (·.1)) (includePropLatticeFixpoints := true)
  unless trustedBroad.size > 0 do
    throwError "expected Trusted.ITree.Diverges coinductive_fixpoint diagnostic hit"

end Anneal.BoolTrueAndCheckerStormProto

/-- Optional CLI benchmark runner used by the Python report harness. -/
public def main (args : List String) : IO UInt32 := do
  if !args.contains "--benchmark-json" then
    IO.println "BoolTrueAndCheckerStormProtoTests: compile-time checks passed"
    return 0
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules
    #[{ module := `Init.Prelude }, { module := `Trusted },
      { module := `Anneal.NatBitwise }]
    {} (trustLevel := 0) (loadExts := false)
  let corpusJson ← Anneal.BoolTrueAndCheckerStormProto.runRealCorpusAudit env
  let (v4CanonOk, v4ForgedRejected) ←
    Anneal.BoolTrueAndCheckerStormProto.testV4KernelLive env
  let out := Lean.Json.mkObj [
    ("schema", Lean.toJson "lean-proto-benchmark/v1"),
    ("v4LiveKernelCanonAccepted", Lean.toJson v4CanonOk),
    ("v4LiveKernelForgedRejected", Lean.toJson v4ForgedRejected),
    ("v5Lean434SurrogatesCollide",
      Lean.toJson Anneal.BoolTrueAndCheckerStormProto.lean434SurrogatesCollide),
    ("v5Lean434UnderscoreNat", Lean.toJson ("1_0".toNat? == some 10)),
    ("v7Lean434EvalFoundContradictsKernel",
      Lean.toJson Anneal.BoolTrueAndCheckerStormProto.V7Fixture.found),
    ("realCorpusAudit", corpusJson)
  ]
  IO.println out.compress
  return 0
