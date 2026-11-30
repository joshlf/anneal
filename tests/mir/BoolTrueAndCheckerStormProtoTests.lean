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
  canonical `Bool` inductive invariant (benign `Init.Prelude` + spoofs),
  including constructor type/safety, flattened dotted spellings, and
  macro-scoped shadows.
- **V2**: Nested inductive constructor prefix, collision, `_nested` namespace,
  inductive/constructor/recursor table consistency, nested-container
  prefixing, and `Expr.proj` integrity under bounded weak-head normalization.
- **V4**: Syntactic canonical constructor return-type and recursive-occurrence
  universe-level checks plus live Lean 4.34.1 kernel replay verification.
- **V5**: Live Lean 4.34.1 `Json.parse` surrogate collapse and `String.toNat?`
  underscore acceptance, paired with strict canonical literal validators.
- **V6**: Explicit AST `collectUserDeclarations`, `resolveAuthoredSpecDefs`,
  and `collectUnusedBindersExpr` replacing heuristic compiler-suffix skipping,
  failing closed on unattributable commands, unresolved authored
  declarations, and unaccounted compiler-suffix definitions.
- **V7**: Live Lean 4.34.1 `partial_fixpoint Option` kernel-vs-compiler
  divergence and claim-cone guard separating computational `partial_fixpoint`
  (`Lean.Order.fix` / `CCPO`) from `Prop`-erased `coinductive_fixpoint`.

All traversals are total (structural or fuel-bounded, failing closed with
`auditFuelExhausted`). Zero `sorry`, `admit`, `unsafe`, `partial`,
`native_decide`, or `implemented_by` escape hatches are used.

The file doubles as a CLI runner (`lean --run`): `--benchmark-json` re-runs
every synthetic suite and the real-corpus audit, and `--probe-json` runs the
guards on compiled fixture modules, so reports quote computed verdicts only.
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

/-- Flattened dot-separated string segments of `n`: every string component is
split on `.` (so the escaped single component `«A.B»` and the structural name
`A.B` flatten identically) and numeric components render in decimal. Catches
string-level collisions that structural `Name` equality misses. -/
def flattenedSegments (n : Name) : List String :=
  let rec go : Name → List String → List String
    | .anonymous, acc => acc
    | .str p s, acc => go p (s.splitOn "." ++ acc)
    | .num p k, acc => go p (toString k :: acc)
  go n []

/-- True if `n` uses the reserved `_nested` auxiliary namespace either as a
structural component or inside an escaped dotted component such as
`«_nested.Cov_1»`. -/
def nameUsesReservedNested (n : Name) : Bool :=
  nameHasComponent n `_nested || (flattenedSegments n).contains "_nested"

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

/-- Collect all referenced constants from a `ConstantInfo` (type, value,
mutual siblings, constructors, parent inductive, recursor rules, and literal
types). `Expr.getUsedConstants` also reports the structure name of every
`Expr.proj` node, which the `v7_fixpoint_behind_proj_structure_name` suite
pins. -/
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

/-- Bounded weak-head normalization used to expose the constructor head of a
projection scrutinee: strips `.mdata`, zeta-reduces `let`, beta-reduces
applied lambdas, delta-unfolds definitions and theorems found in `snap`, and
reduces well-formed projections of constructor applications. Recursors,
opaque constants, and axioms stay stuck. Total: every step consumes fuel and
`none` means the fuel ran out (callers fail closed). -/
def whnfLite (snap : EnvSnapshot) (e : Expr) (fuel : Nat := 512) :
    Option Expr :=
  match fuel with
  | 0 => none
  | k + 1 =>
    let unfold? (c : Name) (us : List Level) : Option Expr :=
      match snap.lookup c with
      | some (.defnInfo dv) =>
        if dv.levelParams.length == us.length then
          some (dv.value.instantiateLevelParams dv.levelParams us)
        else none
      | some (.thmInfo tv) =>
        if tv.levelParams.length == us.length then
          some (tv.value.instantiateLevelParams tv.levelParams us)
        else none
      | _ => none
    let projStep? (tyName : Name) (idx : Nat) (s : Expr) :
        Option (Option Expr) :=
      match whnfLite snap s k with
      | none => none
      | some s' =>
        match s'.getAppFn with
        | .const c _ =>
          match snap.lookup c with
          | some (.ctorInfo cv) =>
            if cv.induct == tyName then
              some (s'.getAppArgs[cv.numParams + idx]?)
            else some none
          | _ => some none
        | _ => some none
    match e with
    | .mdata _ inner => whnfLite snap inner k
    | .letE _ _ v b _ => whnfLite snap (b.instantiate1 v) k
    | .const c us =>
      match unfold? c us with
      | some v => whnfLite snap v k
      | none => some e
    | .proj tyName idx s =>
      match projStep? tyName idx s with
      | none => none
      | some (some field) => whnfLite snap field k
      | some none => some e
    | .app .. =>
      let fn := e.getAppFn
      let args := e.getAppArgs
      match fn with
      | .mdata _ inner => whnfLite snap (mkAppN inner args) k
      | .lam .. => whnfLite snap (fn.beta args) k
      | .letE _ _ v b _ => whnfLite snap (mkAppN (b.instantiate1 v) args) k
      | .const c us =>
        match unfold? c us with
        | some v => whnfLite snap (mkAppN v args) k
        | none => some e
      | .proj tyName idx s =>
        match projStep? tyName idx s with
        | none => none
        | some (some field) => whnfLite snap (mkAppN field args) k
        | some none => some e
      | _ => some e
    | _ => some e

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

/-- True if the flattened dot-separated segments of `n` end in `Bool.true` or
`Bool.false` although `n` is not structurally the canonical constructor nor a
structural `NS.Bool.true` (for example `«A.Bool.true»`, `«A.Bool».true`,
or `A.«Bool.true»`; `«Bool».«true»` is the canonical name itself). -/
def isFlattenedBoolCtorCollision (n : Name) : Bool :=
  if n == ``Bool.true || n == ``Bool.false then false
  else
    match (flattenedSegments n).reverse with
    | "true" :: "Bool" :: _ => !isNestedBoolTrueName n
    | "false" :: "Bool" :: _ =>
      match n with
      | .str (.str _ "Bool") "false" => false
      | _ => true
    | _ => false

/-- True if `n` carries macro scopes that pretty-printers erase down to a
name ending in `Bool.true` (rendered as `Bool.true✝`). -/
def isMacroScopedBoolTrueShadow (n : Name) : Bool :=
  n.hasMacroScopes &&
    (let e := n.eraseMacroScopes
     e == ``Bool.true || isNestedBoolTrueName e ||
       hasDottedBoolComponent e || isFlattenedBoolCtorCollision e)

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
      -- Metadata alone is forgeable: the constructor type itself must be
      -- the closed constant `Bool`, and the constructor must be safe.
      if cv.type != .const ``Bool [] || cv.isUnsafe then
        out := pushV "v1BoolTrueBadCtorType" ci.name
          s!"Bool.true ctor type/safety mismatch: type={cv.type} \
            isUnsafe={cv.isUnsafe}" out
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
          iv.type != .sort Level.one || iv.all != [``Bool] || iv.isUnsafe ||
          iv.isReflexive then
        out := pushV "v1BoolInductiveMalformed" ``Bool
          s!"Bool inductive malformed: levels={iv.levelParams} \
            ctors={iv.ctors} all={iv.all} isUnsafe={iv.isUnsafe}" out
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
          fv.numParams != 0 || fv.numFields != 0 || fv.cidx != 0 ||
          fv.type != .const ``Bool [] || fv.isUnsafe then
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
    else if isFlattenedBoolCtorCollision (privateToUserName n) then
      vs := pushV "v1BoolTrueDottedCollision" n
        s!"flattened segments of {n} collide with Bool.true/Bool.false" vs
    if isMacroScopedBoolTrueShadow n then
      vs := pushV "v1BoolTrueMacroScopedShadow" n
        s!"macro-scoped declaration {n} erases to a Bool.true shadow" vs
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
         isFlattenedBoolCtorCollision (privateToUserName n) ||
         isMacroScopedBoolTrueShadow n ||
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
        if nameUsesReservedNested tyName then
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
        -- Expose the constructor head of the scrutinee through bounded
        -- weak-head normalization (mdata / zeta / beta / delta / proj).
        match whnfLite snap structExpr with
        | none =>
          vs := vs.push {
            vector := .v2NestedInductiveProj
            tag := "auditFuelExhausted"
            decl := declName
            detail := "whnfLite exhausted fuel on projection scrutinee"
          }
        | some scrut =>
          let headFn := scrut.getAppFn
          let args := scrut.getAppArgs
          match headFn with
          | .const c _ =>
            if nameUsesReservedNested c then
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

/-- Inductive types used as *nested containers* inside `fieldTy`: constants
`C` outside the mutual block `allInds` that resolve to an inductive and are
applied to at least one argument mentioning a type of the block. This is the
occurrence shape for which checkers synthesize auxiliary `_nested.*` types.
Total: `Expr.forEach'` visits each shared subterm once. -/
def nestedContainersOf (snap : EnvSnapshot) (allInds : List Name)
    (fieldTy : Expr) : NameSet :=
  runST fun σ => do
    let ref : ST.Ref σ NameSet ← ST.mkRef {}
    fieldTy.forEach' (ω := σ) (m := ST σ) fun sub => do
      if sub.isApp then
        if let .const c _ := sub.getAppFn.consumeMData then
          if !allInds.contains c then
            if let some (.inductInfo _) := snap.lookup c then
              let mentions := sub.getAppArgs.any fun a =>
                (a.find? fun
                  | .const d _ => allInds.contains d
                  | _ => false).isSome
              if mentions then
                ref.modify (·.insert c)
      pure true
    ref.get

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
      if nameUsesReservedNested iv.name then
        vs := pushV "v2ReservedNestedName" iv.name
          s!"inductive uses reserved _nested namespace: {iv.name}" vs
      let mut localCtors : NameSet := {}
      let mut idx := 0
      for ctorName in iv.ctors do
        if localCtors.contains ctorName then
          vs := pushV "v2DuplicateCtorInInductive" iv.name
            s!"duplicate constructor {ctorName} listed on {iv.name}" vs
        localCtors := localCtors.insert ctorName
        if nameUsesReservedNested ctorName then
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
      if nameUsesReservedNested cv.name || nameUsesReservedNested cv.induct then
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
      -- `numFields` must match the constructor type telescope exactly.
      match peelForallTelescope cv.type (cv.numParams + cv.numFields) with
      | none =>
        vs := pushV "auditFuelExhausted" cv.name
          "peelForallTelescope exhausted fuel on ctor field count" vs
      | some (.error msg) =>
        vs := pushV "v2CtorFieldCountMismatch" cv.name
          s!"ctor {cv.name} declares more params+fields than binders: {msg}" vs
      | some (.ok (argTys, ret)) =>
        if ret.isForall then
          vs := pushV "v2CtorFieldCountMismatch" cv.name
            s!"ctor {cv.name} type has binders beyond numParams+numFields" vs
        -- A container whose constructors are not strictly prefixed must
        -- never be used as a nested container: that is the exact shape in
        -- which prefix-rewriting auxiliary `_nested.*` generation leaves
        -- the constructor name unchanged (no `_impl` exemption applies).
        let allInds := match snap.lookup cv.induct with
          | some (.inductInfo iv) => iv.all
          | _ => [cv.induct]
        for ty in argTys do
          for c in nestedContainersOf snap allInds ty do
            if let some (.inductInfo civ) := snap.lookup c then
              for cn in civ.ctors do
                let uInd := privateToUserName c
                let uCtor := privateToUserName cn
                unless uInd.isPrefixOf uCtor && uCtor != uInd do
                  vs := pushV "v2NestedContainerNonPrefixedCtor" cn
                    s!"nested container {c} (used by {cv.name}) has \
                      non-prefixed constructor {cn}" vs
    | .recInfo rv =>
      if nameUsesReservedNested rv.name then
        vs := pushV "v2ReservedNestedName" rv.name
          s!"recursor uses reserved _nested namespace: {rv.name}" vs
      for r in rv.rules do
        if nameUsesReservedNested r.ctor then
          vs := pushV "v2ReservedNestedName" rv.name
            s!"recursor rule targets reserved _nested ctor {r.ctor}" vs
        match snap.lookup r.ctor with
        | some (.ctorInfo rcv) =>
          if rcv.numFields != r.nfields then
            vs := pushV "v2RecRuleCtorMismatch" rv.name
              s!"rule for {r.ctor} has nfields={r.nfields} but the ctor \
                has numFields={rcv.numFields}" vs
        | _ =>
          vs := pushV "v2RecRuleCtorMismatch" rv.name
            s!"recursor rule constructor {r.ctor} is not a ctorInfo" vs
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

/-- True if `l` is syntactically guaranteed to denote universe `0` without
normalization: `0`, `max` of two such levels, or `imax _ z` with such a `z`.
Lets the guard see through disguised zeros like `max 0 0`. -/
def levelIsDefinitelyZero : Level → Bool
  | .zero => true
  | .max a b => levelIsDefinitelyZero a && levelIsDefinitelyZero b
  | .imax _ b => levelIsDefinitelyZero b
  | _ => false

/-- True if `l` contains any unnormalized `Level.imax z _` anywhere, where
`z` is `0` or a disguised zero such as `max 0 0` or `imax u 0`. -/
def levelHasImaxZero : Level → Bool
  | .succ inner => levelHasImaxZero inner
  | .max a b => levelHasImaxZero a || levelHasImaxZero b
  | .imax a b =>
    levelIsDefinitelyZero a || levelHasImaxZero a || levelHasImaxZero b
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

/-- Check every occurrence of any mutual inductive `c ∈ allInds` inside
`argType` has exact syntactic universe levels `expectedUs` (total, fuel-bounded
DAG walk). -/
def checkArgInductiveLevels (declName : Name) (allInds : List Name)
    (expectedUs : List Level) (argType : Expr) (fuel : Nat := 50000)
    (tag : String := "v4CtorArgInductNonCanonicalLevels") :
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
            tag := tag
            decl := declName
            detail := s!"inductive {c} in ctor type uses {us}, expected \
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
      -- The constructor must be polymorphic over exactly the universe
      -- parameter list its inductive declares (same names, same order).
      if let some (.inductInfo iv) := snap.lookup cv.induct then
        if iv.levelParams != cv.levelParams then
          vs := pushV "v4CtorLevelParamsMismatch" cv.name
            s!"ctor levelParams {cv.levelParams} differ from inductive \
              {cv.induct} levelParams {iv.levelParams}" vs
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
        | some (headFn, retArgs) =>
          -- Occurrences of the block inside return-type arguments (params
          -- and indices) must use the canonical level list as well.
          for ra in retArgs do
            vs := vs ++ checkArgInductiveLevels cv.name allInds expectedUs ra
              fuel (tag := "v4CtorReturnArgInductNonCanonicalLevels")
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

/-- One open scope, mirroring Lean's own scope stack: `namespace A.B` opens
one `.ns` scope per component and `section S` opens `.sec (some S)` (an
anonymous `section` opens `.sec none`). The innermost scope comes first. -/
inductive ScopeEntry where
  | ns (comp : Name)
  | sec (name? : Option Name)
  deriving BEq, Repr

/-- Result of the AST pass: authored declarations plus every command kind
that may introduce constants the AST cannot attribute (macros, custom
commands, `run_cmd`, `initialize`, ...). -/
structure UserDeclCollection where
  decls : Array UserDeclEntry := #[]
  opaqueCommands : Array Name := #[]
  deriving Repr

def nameOfComponents (comps : List Name) : Name :=
  comps.foldl (· ++ ·) Name.anonymous

/-- Namespace denoted by a scope stack (sections contribute nothing). -/
def currentNamespace (stack : List ScopeEntry) : Name :=
  stack.foldr (fun s acc =>
    match s with
    | .ns c => acc ++ c
    | .sec _ => acc) Name.anonymous

def stripRootPrefix (n : Name) : Bool × Name :=
  match n.components with
  | `_root_ :: rest => (true, nameOfComponents rest)
  | _ => (false, n)

def qualifyName (ns : Name) (raw : Name) : Name :=
  let (isRoot, cleaned) := stripRootPrefix raw
  if isRoot || ns.isAnonymous then cleaned else ns ++ cleaned

def scopeHeaderName (s : ScopeEntry) : Option Name :=
  match s with
  | .ns c => some c
  | .sec n? => n?

/-- Close scopes for `end` / `end X.Y` exactly as Lean does: an anonymous
`end` closes one anonymous `section`; `end A.B` closes one scope per
component, innermost first, and every scope header must match. A mismatch is
an error (Lean itself rejects such a file) and never a best-effort pop, so
namespace tracking cannot silently desynchronize. -/
def closeScopes (stack : List ScopeEntry) (endName? : Option Name) :
    Except String (List ScopeEntry) :=
  match endName? with
  | none =>
    match stack with
    | .sec none :: rest => .ok rest
    | [] => .error "v6ScopeMismatch: `end` without an open scope"
    | _ :: _ => .error "v6ScopeMismatch: anonymous `end` closes a named scope"
  | some endId =>
    let rec go (comps : List Name) (stk : List ScopeEntry) :
        Except String (List ScopeEntry) :=
      match comps with
      | [] => .ok stk
      | c :: more =>
        match stk with
        | s :: rest =>
          if scopeHeaderName s == some c then go more rest
          else .error s!"v6ScopeMismatch: `end {endId}` does not match the \
            innermost open scope"
        | [] => .error s!"v6ScopeMismatch: `end {endId}` without an open scope"
    go endId.components.reverse stack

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

/-- First identifier among the direct children of `stx` from index `start`
on, looking through one level of optional (`null`) wrapper nodes. Used for
`namespace X`, `section X` (whose identifier follows a `sectionHeader` node
and the `section` keyword), and `end X`. -/
def firstIdentFrom? (stx : Syntax) (start : Nat) : Option Name :=
  (stx.getArgs.toList.drop start).findSome? fun a =>
    if a.isIdent then some a.getId
    else a.getArgs.toList.findSome? fun b =>
      if b.isIdent then some b.getId else none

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

/-- Closed allowlist of command kinds that never introduce constants. Every
other non-declaration command (macros, `syntax`, `notation`, `elab`,
`run_cmd`, `initialize`, `deriving instance`, custom commands, ...) is
recorded as unattributable so the audit fails closed instead of trusting an
AST that cannot see the declarations such a command generates. -/
def isConstantFreeCommandKind (k : Name) : Bool :=
  k == ``Parser.Command.open || k == ``Parser.Command.universe ||
  k == ``Parser.Command.variable || k == ``Parser.Command.set_option ||
  k == ``Parser.Command.omit || k == ``Parser.Command.include ||
  k == ``Parser.Command.check || k == ``Parser.Command.print ||
  k == ``Parser.Command.printAxioms || k == ``Parser.Command.moduleDoc ||
  k == ``Parser.Command.export || k == ``Parser.Command.attribute

/-- Process one parsed Lean command, updating the scope stack and collecting
`UserDeclEntry` items (total, fuel-bounded). `none` means fuel exhaustion;
`some (.error _)` reports a scope mismatch. -/
def collectFromCommand (modName : Name) (stx : Syntax)
    (stack : List ScopeEntry) (acc : UserDeclCollection)
    (fuel : Nat := 16384) :
    Option (Except String (List ScopeEntry × UserDeclCollection)) :=
  match fuel with
  | 0 => none
  | k + 1 =>
    let kind := stx.getKind
    if kind == ``Parser.Command.namespace then
      match firstIdentFrom? stx 1 with
      | some id =>
        some (.ok ((id.components.reverse.map ScopeEntry.ns) ++ stack, acc))
      | none => some (.error "v6ScopeMismatch: `namespace` without a name")
    else if kind == ``Parser.Command.section then
      match firstIdentFrom? stx 1 with
      | some id =>
        some (.ok ((id.components.reverse.map
          (fun c => ScopeEntry.sec (some c))) ++ stack, acc))
      | none => some (.ok (.sec none :: stack, acc))
    else if kind == ``Parser.Command.end then
      match closeScopes stack (firstIdentFrom? stx 1) with
      | .ok stack' => some (.ok (stack', acc))
      | .error msg => some (.error msg)
    else if kind == ``Parser.Command.in then
      if stx.getArgs.size < 3 then
        some (.ok (stack, acc))
      else
        let acc1 :=
          if isConstantFreeCommandKind stx[0].getKind then acc
          else { acc with opaqueCommands := acc.opaqueCommands.push stx[0].getKind }
        match collectFromCommand modName stx[2] stack acc1 k with
        | none => none
        | some (.error msg) => some (.error msg)
        | some (.ok (_, acc2)) => some (.ok (stack, acc2))
    else if kind == ``Parser.Command.mutual then
      if stx.getArgs.size < 2 then
        some (.ok (stack, acc))
      else
        let rec goMutual (items : List Syntax) (cur : UserDeclCollection) :
            Nat → Option (Except String UserDeclCollection)
          | 0 => none
          | m + 1 =>
            match items with
            | [] => some (.ok cur)
            | it :: rest =>
              match collectFromCommand modName it stack cur k with
              | none => none
              | some (.error msg) => some (.error msg)
              | some (.ok (_, next)) => goMutual rest next m
        match goMutual stx[1].getArgs.toList acc (stx[1].getArgs.size + 1) with
        | none => none
        | some (.error msg) => some (.error msg)
        | some (.ok acc') => some (.ok (stack, acc'))
    else if kind == ``Parser.Command.declaration then
      if stx.getArgs.size < 2 then
        some (.ok (stack, acc))
      else
        let mods := stx[0]
        let body := stx[1]
        let isPriv := syntaxHasKind mods ``Parser.Command.private
        match declBodyKind? body, extractDeclId? body with
        | some dKind, some rawId =>
          let fullName := qualifyName (currentNamespace stack) rawId
          let topEntry : UserDeclEntry := {
            module := modName
            name := fullName
            kind := dKind
            isPrivate := isPriv
          }
          match collectLocalRecDecls modName fullName isPriv body with
          | none => none
          | some locals =>
            some (.ok (stack,
              { acc with decls := (acc.decls.push topEntry) ++ locals }))
        | some _, none =>
          -- Anonymous `instance`: introduces a constant the AST cannot name.
          some (.ok (stack,
            { acc with opaqueCommands := acc.opaqueCommands.push body.getKind }))
        | none, _ =>
          if body.getKind == ``Parser.Command.example then
            some (.ok (stack, acc))
          else
            some (.ok (stack,
              { acc with opaqueCommands := acc.opaqueCommands.push body.getKind }))
    else if isConstantFreeCommandKind kind then
      some (.ok (stack, acc))
    else
      some (.ok (stack, { acc with opaqueCommands := acc.opaqueCommands.push kind }))

/-- Parse Lean source text via `Lean.Parser.parseCommand` and return all
explicit user-authored declarations plus unattributable command kinds
(total, bounded command loop). -/
def collectUserDeclarations (parserEnv : Environment) (modName : Name)
    (source : String) (maxCommands : Nat := 4096) :
    IO (Except String UserDeclCollection) := do
  let ctx := Parser.mkInputContext source s!"<{modName}>"
  let (_, st0, log0) ← Parser.parseHeader ctx
  if log0.hasErrors || st0.recovering then
    return .error s!"header parse error in {modName}"
  let mut st := st0
  let mut log := log0
  let mut stack : List ScopeEntry := []
  let mut acc : UserDeclCollection := {}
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
    match collectFromCommand modName stx stack acc with
    | none => return .error "auditFuelExhausted in collectFromCommand"
    | some (.error msg) => return .error msg
    | some (.ok (stack', acc')) =>
      stack := stack'
      acc := acc'
  if !finished then
    return .error "auditFuelExhausted: maxCommands exceeded"
  return .ok acc

def isAuthoredSpecDefKind (k : String) : Bool :=
  k == "def" || k == "abbrev" || k == "theorem" || k == "letRec"

/-- Authored spec declarations split into those resolved against the
environment snapshot and those the snapshot cannot account for. -/
structure ResolvedSpecDefs where
  resolved : Array (UserDeclEntry × Name × ConstantInfo) := #[]
  unresolved : Array UserDeclEntry := #[]

/-- Resolve AST-parsed user spec declarations against an environment snapshot
(exact name or matching private name). Genuine compiler-generated auxiliaries
(`MyInd.noConfusion`, `MyInd.ctorIdx`, etc.) are never in `userDecls` as
authored defs, so they are excluded with 0 false positives while authored
spoofs like `Spoof.noConfusion` are always resolved. Authored declarations
that cannot be resolved are returned separately so the audit fails closed. -/
def resolveAuthoredSpecDefs (snap : EnvSnapshot)
    (userDecls : Array UserDeclEntry) : ResolvedSpecDefs := Id.run do
  let mut out : ResolvedSpecDefs := {}
  for ud in userDecls do
    if !isAuthoredSpecDefKind ud.kind then continue
    let mut matched := false
    if !ud.isPrivate then
      if let some ci := snap.lookup ud.name then
        out := { out with resolved := out.resolved.push (ud, ud.name, ci) }
        matched := true
    if !matched then
      -- Match private / local-helper mangled names (`_private.<mod>.0.<name>`).
      for (n, ci, _) in snap.targetDecls do
        if isPrivateName n && privateToUserName n == ud.name then
          out := { out with resolved := out.resolved.push (ud, n, ci) }
          matched := true
          break
    if !matched then
      out := { out with unresolved := out.unresolved.push ud }
  return out

/-- Remove every `.mdata` wrapper (structural recursion, total). -/
def stripMData : Expr → Expr
  | .mdata _ e => stripMData e
  | .app f a => .app (stripMData f) (stripMData a)
  | .lam n t b bi => .lam n (stripMData t) (stripMData b) bi
  | .forallE n t b bi => .forallE n (stripMData t) (stripMData b) bi
  | .letE n t v b nd => .letE n (stripMData t) (stripMData v) (stripMData b) nd
  | .proj s i e => .proj s i (stripMData e)
  | e => e

/-- Does loose bound variable `idx` contribute to `e` once dead code is
discarded? A use inside the value (or type) of a `let` whose variable is
itself unused, or inside the argument of an applied lambda that ignores its
parameter, does not count. Structural recursion on `e` (total, no fuel);
expects `.mdata`-free input (`stripMData`). -/
def bvarEssentiallyUsed : Expr → Nat → Bool
  | .bvar i, idx => i == idx
  | .app (.lam _ t b _) a, idx =>
    bvarEssentiallyUsed t idx || bvarEssentiallyUsed b (idx + 1) ||
      (bvarEssentiallyUsed b 0 && bvarEssentiallyUsed a idx)
  | .app f a, idx => bvarEssentiallyUsed f idx || bvarEssentiallyUsed a idx
  | .lam _ t b _, idx =>
    bvarEssentiallyUsed t idx || bvarEssentiallyUsed b (idx + 1)
  | .forallE _ t b _, idx =>
    bvarEssentiallyUsed t idx || bvarEssentiallyUsed b (idx + 1)
  | .letE _ t v b _, idx =>
    bvarEssentiallyUsed b (idx + 1) ||
      (bvarEssentiallyUsed b 0 &&
        (bvarEssentiallyUsed v idx || bvarEssentiallyUsed t idx))
  | .mdata _ e, idx => bvarEssentiallyUsed e idx
  | .proj _ _ s, idx => bvarEssentiallyUsed s idx
  | _, _ => false

/-- Collect unused leading binder names from a definition value (`.lam`) or
theorem statement (`.forallE`). A binder is unused when it is not
essentially used (`bvarEssentiallyUsed`), which also catches dead `let` /
`have` pass-throughs at any depth and arguments of constant lambdas. Total
and fuel-bounded (`none` on fuel exhaustion). -/
def collectUnusedBindersExpr (ci : ConstantInfo) (fuel : Nat := 1024) :
    Option (Array Name) :=
  let rec walkLam (e : Expr) (acc : Array Name) : Nat → Option (Array Name)
    | 0 => none
    | k + 1 =>
      match e with
      | .lam bName _ body bi =>
        let acc' :=
          if bi == .instImplicit then acc
          else if !bvarEssentiallyUsed body 0 then acc.push bName
          else acc
        walkLam body acc' k
      | _ => some acc
  let rec walkForall (e : Expr) (acc : Array Name) : Nat → Option (Array Name)
    | 0 => none
    | k + 1 =>
      match e with
      | .forallE bName _ body bi =>
        let acc' :=
          if bi == .instImplicit then acc
          else if !bvarEssentiallyUsed body 0 then acc.push bName
          else acc
        walkForall body acc' k
      | _ => some acc
  match ci with
  | .defnInfo dv => walkLam (stripMData dv.value) #[] fuel
  | .thmInfo tv => walkForall (stripMData tv.type) #[] fuel
  | _ => some #[]

/-- Run the V6 AST-origin anti-vacuity audit. Fails closed on every way the
AST can lose track of a declaration: unattributable commands
(`v6UnattributableCommand`), authored declarations missing from the
environment (`v6AuthoredSpecUnresolved`), and compiler-suffix-named
definitions of the target that no authored declaration accounts for
(`v6UnaccountedCompilerSuffixDecl`). -/
def auditAuthoredSpecDefsAntiVacuity (snap : EnvSnapshot)
    (collection : UserDeclCollection) : Array ProtoViolation := Id.run do
  let mut vs : Array ProtoViolation := #[]
  let mut seenKinds : NameSet := {}
  for k in collection.opaqueCommands do
    unless seenKinds.contains k do
      seenKinds := seenKinds.insert k
      vs := vs.push {
        vector := .v6AntiVacuityAst
        tag := "v6UnattributableCommand"
        decl := k
        detail := s!"command kind {k} may introduce declarations the AST \
          cannot attribute"
      }
  let res := resolveAuthoredSpecDefs snap collection.decls
  for ud in res.unresolved do
    vs := vs.push {
      vector := .v6AntiVacuityAst
      tag := "v6AuthoredSpecUnresolved"
      decl := ud.name
      detail := s!"authored {ud.kind} {ud.name} is missing from the audited \
        environment"
    }
  let mut resolvedNames : NameSet := {}
  for (_, envName, ci) in res.resolved do
    resolvedNames := resolvedNames.insert envName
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
  -- Environment-side cross-check: a definition whose name the legacy
  -- heuristic would skip must be authored itself or sit strictly below an
  -- authored declaration (its inductive, structure, or parent definition).
  for (n, ci, _) in snap.targetDecls do
    let u := (privateToUserName n).eraseMacroScopes
    if legacyHeuristicSkipCompilerSuffix u && !resolvedNames.contains n then
      let isDefLike := match ci with
        | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .axiomInfo _ => true
        | _ => false
      let parentAuthored := collection.decls.any fun ud =>
        ud.name != u && ud.name.isPrefixOf u
      if isDefLike && !parentAuthored then
        vs := vs.push {
          vector := .v6AntiVacuityAst
          tag := "v6UnaccountedCompilerSuffixDecl"
          decl := n
          detail := s!"{n} has a compiler-auxiliary suffix but no authored \
            declaration accounts for it"
        }
  return vs

/-- `v6_fixture name "src"` elaborates every command of `src`, so that its
declarations really exist in the environment, and defines
`name : String := src`. The AST input of the V6 guard and the elaborated
fixtures therefore come from one source of truth and cannot drift apart. -/
elab "v6_fixture " id:ident src:str : command => do
  let source := src.getString
  let ctx := Parser.mkInputContext source "<v6_fixture>"
  let mut st : Parser.ModuleParserState := {}
  let mut log : MessageLog := {}
  let mut finished := false
  for _ in [0 : 4096] do
    let scope := (← get).scopes.head!
    let pmctx : Parser.ParserModuleContext := {
      env := ← getEnv
      options := scope.opts
      currNamespace := scope.currNamespace
      openDecls := scope.openDecls
    }
    let (stx, st', log') := Parser.parseCommand ctx pmctx st log
    st := st'
    log := log'
    if log.hasErrors then
      throwError "v6_fixture: parse error in fixture source"
    if stx.isOfKind ``Parser.Command.eoi then
      finished := true
      break
    Elab.Command.elabCommand stx
  unless finished do
    throwError "v6_fixture: too many commands in fixture source"
  Elab.Command.elabCommand
    (← `(command| def $id : String := $src))

/-! ## V7: `partial_fixpoint` & Native-Evaluation Claim-Cone Guard -/

def isNativeEvalAxiomName (n : Name) : Bool :=
  n == ``Lean.ofReduceBool || n == ``Lean.ofReduceNat ||
  n == ``Lean.trustCompiler || n == ``Lean.reduceBool ||
  n == ``Lean.reduceNat || nameHasComponent n `_native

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

/-- V5 canonical `natVal` cases `(input, expectedAccept)`, checked at compile
time (`#guard`) and re-evaluated at run time by the benchmark runner. -/
def v5NatLitCases : Array (String × Bool) := #[
  ("0", true), ("10", true), ("1234567890", true),
  ("1_0", false), ("_1", false), ("1_", false), ("010", false), ("00", false),
  ("+10", false), ("-1", false), (" 10", false), ("10 ", false), ("", false),
  ("0x10", false), ("1e1", false), ("١٠", false), ("１０", false)
]

/-- V5 JSON string-escape cases `(rawLine, expectedAccept)`. -/
def v5EscapeCases : Array (String × Bool) := #[
  ("{\"strVal\":\"hello\"}", true),
  ("{\"strVal\":\"\\u00e9\"}", true),
  ("{\"strVal\":\"\\uD83D\\uDE00\"}", true),
  ("{\"strVal\":\"\\\\ud800\"}", true),
  ("{\"strVal\":\"\\\\\\\\\\\\ud800\"}", true),
  ("{\"strVal\":\"\\ud800\"}", false),
  ("{\"strVal\":\"\\uD800\"}", false),
  ("{\"strVal\":\"\\udc00\"}", false),
  ("{\"strVal\":\"\\uDfFf\"}", false),
  ("{\"strVal\":\"\\udc00\\ud800\"}", false),
  ("{\"strVal\":\"\\ud800a\\udc00\"}", false),
  ("{\"strVal\":\"\\ud800\\ud800\\udc00\"}", false),
  ("{\"strVal\":\"\\ud800\\udc00\\udc00\"}", false),
  ("{\"strVal\":\"\\ud800\\\\udc00\"}", false),
  ("{\"strVal\":\"\\\\\\\\\\ud800\"}", false),
  ("{\"\\ud800\":1}", false),
  ("{\"strVal\":\"\\ud80\"}", false),
  ("{\"strVal\":\"\\x41\"}", false),
  ("{\"strVal\":\"unterminated}", false)
]

#guard v5NatLitCases.all fun (s, ok) => validateNatLitCanonical s == ok
#guard v5EscapeCases.all fun (s, ok) => (validateJsonStringEscapes s).isOk == ok

/-! ### V6 Live Spoof & Genuine Inductive Fixtures

The fixture sources below are elaborated by `v6_fixture`, which also binds
each source string to a constant, so the AST guard parses exactly the text
that produced the environment declarations it audits. -/

end Anneal.BoolTrueAndCheckerStormProto

set_option linter.unusedVariables false in
v6_fixture Anneal.BoolTrueAndCheckerStormProto.v6FixtureSource "
namespace Anneal.BoolTrueAndCheckerStormProto.V6Fixtures
inductive MyInd where
  | mk : Nat → MyInd
structure MyStruct where
  field : Nat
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
def NestedDeadLet.noConfusion (unusedArg : Nat) : Prop :=
  let a := unusedArg
  let b := a
  True
def BetaDead.noConfusion (unusedArg : Nat) : Prop := (fun _ => True) unusedArg
def HaveDead.noConfusion (unusedArg : Nat) : Prop :=
  have _ := unusedArg
  True
theorem ThmSpoof.noConfusion (unusedArg : Nat) : True := True.intro
def Quoted.«noConfusion» (unusedArg : Nat) : Prop := True
def OuterWithWhere (y : Nat) : Prop :=
  noConfusion y
where
  noConfusion (unusedArg : Nat) : Prop := True
def OuterWithLetRec (y : Nat) : Prop :=
  let rec casesOn (unusedArg : Nat) : Prop := True
  casesOn y
def TacticLetRec (y : Nat) : Prop := by
  let rec injEq (unusedArg : Nat) : Prop := True
  exact injEq y
namespace NS.Inner
def Spoof.noConfusion (unusedArg : Nat) : Prop := True
def _root_.Anneal.BoolTrueAndCheckerStormProto.V6Fixtures.RootSpoof.casesOn
    (unusedArg : Nat) : Prop := True
end NS.Inner
section NamedSec
def SecSpoof.ctorIdx (unusedArg : Nat) : Prop := True
end NamedSec
def AfterNamedSec.noConfusion (unusedArg : Nat) : Prop := True
noncomputable section
def NcSpoof.rec (unusedArg : Nat) : Prop := True
end
mutual
def MutA.noConfusion (unusedArg : Nat) : Prop := True
def MutB.noConfusionType (unusedArg : Nat) : Prop := True
end
open Nat in
def OpenIn.splitter (unusedArg : Nat) : Prop := True
def GenuineUsedSpec (x : Nat) : Prop := x = x
def GenuineDepUse (n : Nat) (v : Fin n) : Prop := v.val < n
def GenuineLiveLet (x : Nat) : Prop :=
  let y := x
  y = 0
end Anneal.BoolTrueAndCheckerStormProto.V6Fixtures
"

-- A macro-generated spoof: the AST only sees a `macro` definition and a
-- custom command, never a `def`, yet the environment gains a
-- compiler-suffix-named definition with an unused binder.
set_option linter.unusedVariables false in
v6_fixture Anneal.BoolTrueAndCheckerStormProto.v6MacroFixtureSource "
namespace Anneal.BoolTrueAndCheckerStormProto.V6MacroFixtures
macro \"mk_v6_macro_spoof\" : command =>
  `(def $(Lean.mkIdent `MacroSpoof.noConfusion) (unusedArg : Nat) : Prop := True)
mk_v6_macro_spoof
end Anneal.BoolTrueAndCheckerStormProto.V6MacroFixtures
"

namespace Anneal.BoolTrueAndCheckerStormProto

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

-- Evasion fixtures: the `partial_fixpoint` definition is hidden behind a
-- structure field, an instance, and a mutual block.
structure Wrap where
  val : Option Nat

def wrapped : Wrap := ⟨search 0⟩
theorem wrapped_claim : wrapped.val.isSome = found := rfl

instance instInhabitedViaSearch : Inhabited (Option Nat) := ⟨search 0⟩
def viaInstance : Option Nat := @default _ instInhabitedViaSearch
theorem via_instance_claim : viaInstance = search 0 := rfl

mutual
def evenSearch (n : Nat) : Option Nat :=
  if n = 7 then some n else oddSearch (n + 1)
partial_fixpoint
def oddSearch (n : Nat) : Option Nat := evenSearch (n + 1)
partial_fixpoint
end

def usesMutual : Option Nat := oddSearch 0

-- Benign control: a claim whose cone has no fixpoint or native evaluation.
theorem benign_claim : 1 + 1 = 2 := rfl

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

  -- Round B1 evasions: forged constructor metadata with a wrong type or an
  -- unsafe flag, a mutual/unsafe `Bool`, flattened dotted spellings, a
  -- macro-scoped shadow, a private nested shadow, and an IR extra name.
  let mkPropDef (nm : Name) : ConstantInfo := .defnInfo {
    name := nm
    levelParams := []
    type := .sort .zero
    value := .const ``True []
    hints := .abbrev
    safety := .safe
  }
  let badTypeCtor : ConstantInfo := .ctorInfo {
    name := ``Bool.true
    levelParams := []
    type := .sort .zero
    induct := ``Bool
    cidx := 1
    numParams := 0
    numFields := 0
    isUnsafe := false
  }
  let unsafeCtor : ConstantInfo := .ctorInfo {
    name := ``Bool.true
    levelParams := []
    type := .const ``Bool []
    induct := ``Bool
    cidx := 1
    numParams := 0
    numFields := 0
    isUnsafe := true
  }
  let mkBoolInd (all : List Name) (isUnsafe : Bool) : ConstantInfo := .inductInfo {
    name := ``Bool
    levelParams := []
    type := .sort Level.one
    numParams := 0
    numIndices := 0
    all := all
    ctors := [``Bool.false, ``Bool.true]
    numNested := 0
    isRec := false
    isUnsafe := isUnsafe
    isReflexive := false
  }
  let flatSingle := Name.str .anonymous "A.Bool.true"
  let flatSplit := Name.str (Name.str .anonymous "A.Bool") "true"
  let flatTail := Name.str (Name.str .anonymous "A") "Bool.true"
  let scopedName := addMacroScope `SpoofMod ``Bool.true 1
  let privNested :=
    Name.mkStr (Name.mkStr (Name.mkStr (Name.mkNum
      (Name.mkStr (Name.mkStr .anonymous "_private") "SpoofMod") 0) "NS") "Bool") "true"
  let mkTarget (nm : Name) : EnvSnapshot :=
    EnvSnapshot.ofEntries #[(nm, mkPropDef nm, some `SpoofMod)] (some env)
  let baseBadCtorType := EnvSnapshot.ofEntries
    #[(``Bool.true, badTypeCtor, some `Init.Prelude)] (some env)
  let baseUnsafeCtor := EnvSnapshot.ofEntries
    #[(``Bool.true, unsafeCtor, some `Init.Prelude)] (some env)
  let baseMutualBool := EnvSnapshot.ofEntries
    #[(``Bool, mkBoolInd [``Bool, `Evil] false, some `Init.Prelude)] (some env)
  let baseUnsafeBool := EnvSnapshot.ofEntries
    #[(``Bool, mkBoolInd [``Bool] true, some `Init.Prelude)] (some env)
  let targetExtraName := EnvSnapshot.ofEntries #[] (some env)
    (extraNames := #[(``Bool.true, some `SpoofMod)])
  -- Benign look-alikes that must stay unflagged (0 false positives).
  let benignNames : Array Name :=
    #[`MyBool.true, `Bool.trueish, `Boolean.true, `Foo.true, `NS.Bool.truth,
      Name.str .anonymous "Bool_true", `NS.Bool.toNat]
  let targetBenign := EnvSnapshot.ofEntries
    (benignNames.map fun nm => (nm, mkPropDef nm, some `BenignMod)) (some env)

  return #[
    ("v1_base_bad_ctor_type", checkBoolTrueInvariant baseBadCtorType emptyTarget, "v1BoolTrueBadCtorType"),
    ("v1_base_unsafe_ctor", checkBoolTrueInvariant baseUnsafeCtor emptyTarget, "v1BoolTrueBadCtorType"),
    ("v1_base_mutual_bool", checkBoolTrueInvariant baseMutualBool emptyTarget, "v1BoolInductiveMalformed"),
    ("v1_base_unsafe_bool", checkBoolTrueInvariant baseUnsafeBool emptyTarget, "v1BoolInductiveMalformed"),
    ("v1_target_flat_single", checkBoolTrueInvariant baseClean (mkTarget flatSingle), "v1BoolTrueDottedCollision"),
    ("v1_target_flat_split", checkBoolTrueInvariant baseClean (mkTarget flatSplit), "v1BoolTrueDottedCollision"),
    ("v1_target_flat_tail", checkBoolTrueInvariant baseClean (mkTarget flatTail), "v1BoolTrueDottedCollision"),
    ("v1_target_macro_scoped", checkBoolTrueInvariant baseClean (mkTarget scopedName), "v1BoolTrueMacroScopedShadow"),
    ("v1_target_private_nested", checkBoolTrueInvariant baseClean (mkTarget privNested), "v1BoolTruePrivateShadow"),
    ("v1_target_extra_name", checkBoolTrueInvariant baseClean targetExtraName, "v1BoolTrueExtraNameShadow"),
    ("v1_benign_lookalike_names", checkBoolTrueInvariant baseClean targetBenign, ""),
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
  -- Benign real nested inductive from `Init.Prelude` (`Lean.Syntax` nests
  -- through `Array`). A missing fixture constant is itself a failure so the
  -- control can never pass vacuously.
  let realNestedNames : Array Name :=
    #[``Lean.Syntax, ``Lean.Syntax.missing, ``Lean.Syntax.node,
      ``Lean.Syntax.atom, ``Lean.Syntax.ident, ``Lean.Syntax.rec,
      ``Array, ``Array.mk, ``List, ``List.nil, ``List.cons]
  let realNestedEntries := realNestedNames.filterMap fun n =>
    (env.find? n).map fun ci => (n, ci, originInEnv? env n)
  let benignRealNested : Array ProtoViolation :=
    if realNestedEntries.size != realNestedNames.size then
      #[{ vector := .v2NestedInductiveProj, tag := "fixtureMissing",
          decl := ``Lean.Syntax, detail := "real nested fixture incomplete" }]
    else
      checkNestedInductiveAndProjIntegrity
        (EnvSnapshot.ofEntries realNestedEntries (some env))

  -- Round B1 evasions against the projection scrutinee head check: the
  -- mismatched constructor is hidden behind `let x := c; (mdata x)`, an
  -- applied identity lambda, nested lets, a definitional alias, a let whose
  -- body builds the constructor, and a projection of a pair constructor.
  let bmk0 : Expr := .app (.const `BoxB.mk []) (.lit (.natVal 0))
  let amk0 : Expr := .app (.const `BoxA.mk []) (.lit (.natVal 0))
  let boxBTy : Expr := .const `BoxB []
  let aliasDef : ConstantInfo := .defnInfo {
    name := `Box.alias
    levelParams := []
    type := boxBTy
    value := bmk0
    hints := .abbrev
    safety := .safe
  }
  let pairInd : ConstantInfo := .inductInfo {
    name := `BoxPair
    levelParams := []
    type := .sort Level.one
    numParams := 0
    numIndices := 0
    all := [`BoxPair]
    ctors := [`BoxPair.mk]
    numNested := 0
    isRec := false
    isUnsafe := false
    isReflexive := false
  }
  let pairMk : ConstantInfo := .ctorInfo {
    name := `BoxPair.mk
    levelParams := []
    type := .forallE `fst boxBTy (.forallE `snd (.const ``Nat [])
      (.const `BoxPair []) .default) .default
    induct := `BoxPair
    cidx := 0
    numParams := 0
    numFields := 2
    isUnsafe := false
  }
  let mkProbe (v : Expr) : EnvSnapshot :=
    EnvSnapshot.ofEntries #[
      (`BoxA, boxA, some `V2), (`BoxA.mk, boxAMk, some `V2),
      (`BoxB, boxB, some `V2), (`BoxB.mk, boxBMk, some `V2),
      (`BoxPair, pairInd, some `V2), (`BoxPair.mk, pairMk, some `V2),
      (`Box.alias, aliasDef, some `V2),
      (`Box.probe, .defnInfo {
        name := `Box.probe
        levelParams := []
        type := .const ``Nat []
        value := v
        hints := .abbrev
        safety := .safe }, some `V2)
    ] (some env)
  let evLetMdata := mkProbe (.proj `BoxA 0
    (.letE `t boxBTy bmk0 (.mdata {} (.bvar 0)) false))
  let evBetaId := mkProbe (.proj `BoxA 0
    (.app (.lam `x boxBTy (.bvar 0) .default) bmk0))
  let evNestedLet := mkProbe (.proj `BoxA 0
    (.letE `t boxBTy bmk0 (.letE `s boxBTy (.bvar 0) (.bvar 0) false) false))
  let evAlias := mkProbe (.proj `BoxA 0 (.const `Box.alias []))
  let evLetBuild := mkProbe (.proj `BoxA 0
    (.letE `t (.const ``Nat []) (.lit (.natVal 0))
      (.app (.const `BoxB.mk []) (.bvar 0)) false))
  let evProjOfProj := mkProbe (.proj `BoxA 0
    (.proj `BoxPair 0 (mkApp2 (.const `BoxPair.mk []) bmk0 (.lit (.natVal 1)))))
  -- Benign controls: well-formed projections through the same wrappers.
  let okDirect := mkProbe (.proj `BoxA 0 amk0)
  let okLet := mkProbe (.proj `BoxA 0
    (.letE `t (.const `BoxA []) amk0 (.mdata {} (.bvar 0)) false))
  let okBeta := mkProbe (.proj `BoxA 0
    (.app (.lam `x (.const `BoxA []) (.bvar 0) .default) amk0))

  -- Escaped dotted `«_nested.Cov_1»` single-component inductive name.
  let dottedNestedName := Name.str .anonymous "_nested.Cov_1"
  let dottedNestedInd : ConstantInfo := .inductInfo {
    name := dottedNestedName
    levelParams := []
    type := .sort Level.one
    numParams := 0
    numIndices := 0
    all := [dottedNestedName]
    ctors := []
    numNested := 0
    isRec := false
    isUnsafe := false
    isReflexive := false
  }
  let sDottedNested := EnvSnapshot.ofEntries
    #[(dottedNestedName, dottedNestedInd, some `V2)] (some env)

  -- `_impl` companion exemption abuse: `Evil._impl` with constructor
  -- `Evil.Mk._impl` passes the prefix exemption, so it must be rejected as
  -- soon as another inductive uses it as a nested container.
  let implInd : ConstantInfo := .inductInfo {
    name := `Evil._impl
    levelParams := []
    type := .forallE `α (.sort Level.one) (.sort Level.one) .default
    numParams := 1
    numIndices := 0
    all := [`Evil._impl]
    ctors := [`Evil.Mk._impl]
    numNested := 0
    isRec := false
    isUnsafe := false
    isReflexive := false
  }
  let implCtor : ConstantInfo := .ctorInfo {
    name := `Evil.Mk._impl
    levelParams := []
    type := .forallE `α (.sort Level.one)
      (.app (.const `Evil._impl []) (.bvar 0)) .default
    induct := `Evil._impl
    cidx := 0
    numParams := 1
    numFields := 0
    isUnsafe := false
  }
  let shadow2Ind : ConstantInfo := .inductInfo {
    name := `Shadow2
    levelParams := []
    type := .sort Level.one
    numParams := 0
    numIndices := 0
    all := [`Shadow2]
    ctors := [`Shadow2.step]
    numNested := 1
    isRec := true
    isUnsafe := false
    isReflexive := false
  }
  let shadow2Step : ConstantInfo := .ctorInfo {
    name := `Shadow2.step
    levelParams := []
    type := .forallE `c (.app (.const `Evil._impl []) (.const `Shadow2 []))
      (.const `Shadow2 []) .default
    induct := `Shadow2
    cidx := 0
    numParams := 0
    numFields := 1
    isUnsafe := false
  }
  let sImplNested := EnvSnapshot.ofEntries #[
    (`Evil._impl, implInd, some `V2), (`Evil.Mk._impl, implCtor, some `V2),
    (`Shadow2, shadow2Ind, some `V2), (`Shadow2.step, shadow2Step, some `V2)
  ] (some env)
  let sImplAlone := EnvSnapshot.ofEntries #[
    (`Evil._impl, implInd, some `V2), (`Evil.Mk._impl, implCtor, some `V2)
  ] (some env)

  -- Forged `numFields` (over- and under-declared) and recursor rules.
  let mkBoxACtor (numFields : Nat) : ConstantInfo := .ctorInfo {
    name := `BoxA.mk
    levelParams := []
    type := .forallE `x (.const ``Nat []) (.const `BoxA []) .default
    induct := `BoxA
    cidx := 0
    numParams := 0
    numFields := numFields
    isUnsafe := false
  }
  let sFieldsOver := EnvSnapshot.ofEntries #[
    (`BoxA, boxA, some `V2), (`BoxA.mk, mkBoxACtor 2, some `V2)] (some env)
  let sFieldsUnder := EnvSnapshot.ofEntries #[
    (`BoxA, boxA, some `V2), (`BoxA.mk, mkBoxACtor 0, some `V2)] (some env)
  let mkBoxARec (ruleCtor : Name) (nfields : Nat) : ConstantInfo := .recInfo {
    name := `BoxA.rec
    levelParams := [`u]
    type := .sort .zero
    all := [`BoxA]
    numParams := 0
    numIndices := 0
    numMotives := 1
    numMinors := 1
    rules := [{ ctor := ruleCtor, nfields := nfields, rhs := .bvar 0 }]
    k := false
    isUnsafe := false
  }
  let mkRecSnap (ruleCtor : Name) (nfields : Nat) : EnvSnapshot :=
    EnvSnapshot.ofEntries #[
      (`BoxA, boxA, some `V2), (`BoxA.mk, boxAMk, some `V2),
      (`BoxA.rec, mkBoxARec ruleCtor nfields, some `V2)] (some env)

  return #[
    ("v2_benign_real_nested_syntax", benignRealNested, ""),
    ("v2_benign_proj_direct", checkNestedInductiveAndProjIntegrity okDirect, ""),
    ("v2_benign_proj_let_mdata", checkNestedInductiveAndProjIntegrity okLet, ""),
    ("v2_benign_proj_beta", checkNestedInductiveAndProjIntegrity okBeta, ""),
    ("v2_benign_impl_not_nested", checkNestedInductiveAndProjIntegrity sImplAlone, ""),
    ("v2_benign_rec_rule", checkNestedInductiveAndProjIntegrity (mkRecSnap `BoxA.mk 1), ""),
    ("v2_proj_mismatch_let_mdata_bvar", checkNestedInductiveAndProjIntegrity evLetMdata, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_beta_identity", checkNestedInductiveAndProjIntegrity evBetaId, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_nested_let", checkNestedInductiveAndProjIntegrity evNestedLet, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_alias_def", checkNestedInductiveAndProjIntegrity evAlias, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_let_builds_ctor", checkNestedInductiveAndProjIntegrity evLetBuild, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_proj_of_proj", checkNestedInductiveAndProjIntegrity evProjOfProj, "v2ProjCtorInductMismatch"),
    ("v2_dotted_nested_component", checkNestedInductiveAndProjIntegrity sDottedNested, "v2ReservedNestedName"),
    ("v2_impl_exemption_nested_container", checkNestedInductiveAndProjIntegrity sImplNested, "v2NestedContainerNonPrefixedCtor"),
    ("v2_ctor_fields_over_declared", checkNestedInductiveAndProjIntegrity sFieldsOver, "v2CtorFieldCountMismatch"),
    ("v2_ctor_fields_under_declared", checkNestedInductiveAndProjIntegrity sFieldsUnder, "v2CtorFieldCountMismatch"),
    ("v2_rec_rule_nfields_mismatch", checkNestedInductiveAndProjIntegrity (mkRecSnap `BoxA.mk 3), "v2RecRuleCtorMismatch"),
    ("v2_rec_rule_not_a_ctor", checkNestedInductiveAndProjIntegrity (mkRecSnap `BoxA 1), "v2RecRuleCtorMismatch"),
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
  -- Round B1 evasions: disguised zeros (`max 0 0`, `imax u 0`) as the first
  -- `imax` argument, a non-canonical occurrence hidden in a return-type
  -- index argument, and a constructor quantifying over a different
  -- universe parameter list than its inductive.
  let sSortDisguisedMax := EnvSnapshot.ofEntries
    (mkFooInductive [u] (sortLvl := .imax (.max .zero .zero) (.succ u)))
    (some env)
  let sSortDisguisedImax := EnvSnapshot.ofEntries
    (mkFooInductive [u] (sortLvl := .imax (.imax u .zero) (.succ u)))
    (some env)
  let idxInd : ConstantInfo := .inductInfo {
    name := `FooIdx
    levelParams := [`u]
    type := .forallE `i (.sort (.succ u)) (.sort (.succ u)) .default
    numParams := 0
    numIndices := 1
    all := [`FooIdx]
    ctors := [`FooIdx.mk]
    numNested := 0
    isRec := false
    isUnsafe := false
    isReflexive := false
  }
  let mkIdxCtor (innerUs : List Level) : ConstantInfo := .ctorInfo {
    name := `FooIdx.mk
    levelParams := [`u]
    type := .app (.const `FooIdx [u])
      (.app (.const `FooIdx innerUs) (.sort u))
    induct := `FooIdx
    cidx := 0
    numParams := 0
    numFields := 0
    isUnsafe := false
  }
  let sRetArg := EnvSnapshot.ofEntries #[
    (`FooIdx, idxInd, some `V4),
    (`FooIdx.mk, mkIdxCtor [.max .zero u], some `V4)] (some env)
  let lpEntries := mkFooInductive [v]
  let sLevelParams := EnvSnapshot.ofEntries (lpEntries.map fun (n, ci, o) =>
    match ci with
    | .ctorInfo cv => (n, ConstantInfo.ctorInfo { cv with levelParams := [`v] }, o)
    | _ => (n, ci, o)) (some env)
  return #[
    ("v4_induct_sort_imax_disguised_max", checkCtorReturnLevels sSortDisguisedMax, "v4InductSortUnnormalizedImaxZero"),
    ("v4_induct_sort_imax_disguised_imax", checkCtorReturnLevels sSortDisguisedImax, "v4InductSortUnnormalizedImaxZero"),
    ("v4_return_arg_non_canonical", checkCtorReturnLevels sRetArg, "v4CtorReturnArgInductNonCanonicalLevels"),
    ("v4_ctor_level_params_mismatch", checkCtorReturnLevels sLevelParams, "v4CtorLevelParamsMismatch"),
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

/-- Live kernel baseline for V2: the Lean 4.34.1 kernel itself accepts an
inductive whose constructor name does not carry the inductive's name as a
prefix (`V2LiveCov` with constructor `V2LiveMk`). Name prefixing is an
elaborator convention, not a kernel invariant, so only a dedicated guard
keeps such declarations away from prefix-rewriting external checkers. -/
def testV2KernelLive (env : Environment) : IO Bool := do
  let decl : Declaration :=
    .inductDecl [] 0 [{
      name := `V2LiveCov
      type := .sort Level.one
      ctors := [{ name := `V2LiveMk, type := .const `V2LiveCov [] }]
    }] false
  let now ← IO.getNumHeartbeats
  let threshold := (min (max (now + 500000) 1) (USize.size - 1)).toUSize
  return match env.toKernelEnv.addDeclCore threshold 0 decl none with
    | .ok _ => true
    | .error _ => false

/-- Synthetic V7 claim-cone suites that need no compiled fixture: a
`_native` axiom component, the `Lean.reduceBool` opaque constant without its
`trustCompiler` body, a fixpoint combinator reachable only through the
structure name of an `Expr.proj`, a benign control, and fuel exhaustion. -/
def mkV7SyntheticSuites : Array (String × Array ProtoViolation × String) :=
  Id.run do
  let boolTy : Expr := .const ``Bool []
  let trueTy : Expr := .const ``True []
  let fakeNativeAxName :=
    ((`V7Synth.claim._native).str ("native" ++ "_decide")).str "ax_1_1"
  let fakeNativeAx : ConstantInfo := .axiomInfo {
    name := fakeNativeAxName
    levelParams := []
    type := mkApp3 (.const ``Eq [Level.one]) boolTy
      (.const ``Bool.true []) (.const ``Bool.true [])
    isUnsafe := false
  }
  let mkThm (nm : Name) (value : Expr) : ConstantInfo := .thmInfo {
    name := nm
    levelParams := []
    type := trueTy
    value := value
  }
  let sNative := EnvSnapshot.ofEntries #[
    (fakeNativeAxName, fakeNativeAx, some `V7Synth),
    (`V7Synth.claim, mkThm `V7Synth.claim (.const fakeNativeAxName []),
      some `V7Synth)]
  let reduceBoolOpaque : ConstantInfo := .opaqueInfo {
    name := ``Lean.reduceBool
    levelParams := []
    type := .forallE `b boolTy boolTy .default
    value := .lam `b boolTy (.bvar 0) .default
    isUnsafe := false
    all := [``Lean.reduceBool]
  }
  let sReduce := EnvSnapshot.ofEntries #[
    (``Lean.reduceBool, reduceBoolOpaque, some `Base),
    (`V7Synth.viaReduce, mkThm `V7Synth.viaReduce
      (.app (.const ``Lean.reduceBool []) (.const ``Bool.true [])),
      some `V7Synth)]
  let wrapInd : ConstantInfo := .inductInfo {
    name := `V7Synth.Wrap
    levelParams := []
    type := .sort Level.one
    numParams := 0
    numIndices := 0
    all := [`V7Synth.Wrap]
    ctors := [`V7Synth.Wrap.mk]
    numNested := 0
    isRec := false
    isUnsafe := false
    isReflexive := false
  }
  let wrapMk : ConstantInfo := .ctorInfo {
    name := `V7Synth.Wrap.mk
    levelParams := []
    type := .forallE `f (.const `Lean.Order.fix []) (.const `V7Synth.Wrap [])
      .default
    induct := `V7Synth.Wrap
    cidx := 0
    numParams := 0
    numFields := 1
    isUnsafe := false
  }
  let sProjOnly := EnvSnapshot.ofEntries #[
    (`V7Synth.Wrap, wrapInd, some `V7Synth),
    (`V7Synth.Wrap.mk, wrapMk, some `V7Synth),
    (`V7Synth.viaProj, mkThm `V7Synth.viaProj
      (.lam `x (.sort .zero) (.proj `V7Synth.Wrap 0 (.bvar 0)) .default),
      some `V7Synth)]
  let sBenign := EnvSnapshot.ofEntries #[
    (`V7Synth.benign, mkThm `V7Synth.benign (.const ``True.intro []),
      some `V7Synth)]
  return #[
    ("v7_native_axiom_component",
      checkPartialFixpointClaimCone sNative #[`V7Synth.claim],
      "nativeDecideReached"),
    ("v7_reduce_bool_opaque_without_trust_compiler",
      checkPartialFixpointClaimCone sReduce #[`V7Synth.viaReduce],
      "nativeDecideReached"),
    ("v7_fixpoint_behind_proj_structure_name",
      checkPartialFixpointClaimCone sProjOnly #[`V7Synth.viaProj],
      "partialFixpointInClaimCone"),
    ("v7_benign_synthetic_claim",
      checkPartialFixpointClaimCone sBenign #[`V7Synth.benign], ""),
    ("v7_fuel_exhausted",
      checkPartialFixpointClaimCone sNative #[`V7Synth.claim] (fuel := 1),
      "auditFuelExhausted")
  ]

/-! ### Live Compile-Time Verification (`run_cmd`) -/

def hasViolationTag (vs : Array ProtoViolation) (tag : String) : Bool :=
  if tag.isEmpty then vs.isEmpty else vs.any (·.tag == tag)

/-- One suite verdict row shared by the compile-time gate and the runner. -/
def suiteRow (vector label expectedTag : String) (observed : Array String)
    (pass : Bool) : Json :=
  Json.mkObj [
    ("vector", toJson vector),
    ("label", toJson label),
    ("expectedTag", toJson expectedTag),
    ("observedTags", toJson observed),
    ("pass", toJson pass)
  ]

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
  -- Every verdict below becomes a row of `compileTimeSuitesJson`, which the
  -- CLI runner re-emits, so reports quote computed results only.
  let mut rows : Array Json := #[]
  let collectV6 (modName : Name) (src : String) : MetaM UserDeclCollection := do
    match ← collectUserDeclarations env modName src with
    | .ok c => pure c
    | .error err => throwError "V6 parse failed for {modName}: {err}"
  let snapOfPrefix (pfx modName : Name) : EnvSnapshot := Id.run do
    let mut entries : Array (Name × ConstantInfo × Option Name) := #[]
    for (n, ci) in env.constants.map₂.toList do
      if pfx.isPrefixOf (privateToUserName n) then
        entries := entries.push (n, ci, some modName)
    return EnvSnapshot.ofEntries entries (some env)
  let pfx := `Anneal.BoolTrueAndCheckerStormProto.V6Fixtures
  let v6Coll ← collectV6 `V6FixturesMod v6FixtureSource
  rows := rows.push (suiteRow "V6" "v6_main_fixture_has_no_unattributable_command"
    "accept" (v6Coll.opaqueCommands.map toString) v6Coll.opaqueCommands.isEmpty)
  let v6Snap := snapOfPrefix pfx `V6FixturesMod
  -- Spoofs whose final component is a compiler suffix: the legacy heuristic
  -- skips every one of them (BEFORE), the AST guard must catch them (AFTER).
  let suffixSpoofs : Array Name := #[
    `Spoof.noConfusion, `Spoof.noConfusionType, `Spoof.ctorIdx,
    `Spoof.splitter, `Spoof.injEq, `Spoof.rec, `Spoof.casesOn,
    `PrivSpoof.noConfusion, `DeadLet.noConfusion, `NestedDeadLet.noConfusion,
    `BetaDead.noConfusion, `HaveDead.noConfusion, `ThmSpoof.noConfusion,
    `Quoted.noConfusion, `OuterWithWhere.noConfusion,
    `OuterWithLetRec.casesOn, `TacticLetRec.injEq,
    `NS.Inner.Spoof.noConfusion, `RootSpoof.casesOn, `SecSpoof.ctorIdx,
    `AfterNamedSec.noConfusion, `NcSpoof.rec, `MutA.noConfusion,
    `MutB.noConfusionType, `OpenIn.splitter
  ]
  let v6Violations := auditAuthoredSpecDefsAntiVacuity v6Snap v6Coll
  let tagsOn (vs : Array ProtoViolation) (full : Name) : Array String :=
    (vs.filter fun v => privateToUserName v.decl == full).map (·.tag)
  for rel in suffixSpoofs do
    let skipped := legacyHeuristicSkipCompilerSuffix (pfx ++ rel)
    rows := rows.push (suiteRow "V6" s!"v6_legacy_heuristic_skips_{rel}"
      "legacyHeuristicSkips"
      (if skipped then #["legacyHeuristicSkips"] else #[]) skipped)
    let tags := tagsOn v6Violations (pfx ++ rel)
    rows := rows.push (suiteRow "V6" s!"v6_spoof_{rel}"
      "v6AuthoredSpecUnusedBinder" tags
      (tags == #["v6AuthoredSpecUnusedBinder"]))
  -- Exactly the spoofs are flagged: genuine compiler-generated auxiliaries
  -- and the used specifications are not (0 false positives).
  rows := rows.push (suiteRow "V6" "v6_main_fixture_flags_exactly_the_spoofs"
    "accept" (v6Violations.map fun v => s!"{v.tag}:{v.decl}")
    (v6Violations.size == suffixSpoofs.size))
  let mustExistUnflagged : Array Name := #[
    `MyInd.noConfusion, `MyInd.noConfusionType, `MyInd.rec, `MyInd.casesOn,
    `MyStruct.rec, `MyStruct.casesOn, `MyStruct.noConfusion,
    `GenuineUsedSpec, `GenuineDepUse, `GenuineLiveLet
  ]
  for rel in mustExistUnflagged do
    let tags := tagsOn v6Violations (pfx ++ rel)
    rows := rows.push (suiteRow "V6" s!"v6_benign_{rel}" "accept" tags
      ((v6Snap.lookup (pfx ++ rel)).isSome && tags.isEmpty))
  -- Fail closed: an authored spec declaration the environment lacks.
  let ghostColl ← collectV6 `GhostMod "
namespace Anneal.BoolTrueAndCheckerStormProto.V6Fixtures
def Ghost.noConfusion (unusedArg : Nat) : Prop := True
end Anneal.BoolTrueAndCheckerStormProto.V6Fixtures
"
  let ghostVs := auditAuthoredSpecDefsAntiVacuity v6Snap ghostColl
  rows := rows.push (suiteRow "V6" "v6_unresolved_authored_decl"
    "v6AuthoredSpecUnresolved" (ghostVs.map (·.tag))
    (hasViolationTag ghostVs "v6AuthoredSpecUnresolved"))
  -- A named `section ... end` must not pop the enclosing namespace: before
  -- this fix every later spoof lost its namespace and silently evaded.
  let secColl ← collectV6 `SecMod "
namespace A.B
section S
end S
def Spoof.noConfusion (x : Nat) : Prop := True
end B
def Mid.rec (x : Nat) : Prop := True
end A
def Top.casesOn (x : Nat) : Prop := True
"
  let secNames := secColl.decls.map (·.name)
  rows := rows.push (suiteRow "V6" "v6_named_section_keeps_namespace"
    "accept" (secNames.map toString)
    (secNames == #[`A.B.Spoof.noConfusion, `A.Mid.rec, `Top.casesOn]))
  -- Mismatched `end` commands are errors, never best-effort pops.
  for (label, bad) in #[
      ("end_name_mismatch", "namespace A\nend B\n"),
      ("anonymous_end_closes_named_section", "section S\nend\n"),
      ("end_without_scope", "end\n"),
      ("named_end_closes_anonymous_section", "namespace A\nsection\nend A\n")] do
    let msg ← match ← collectUserDeclarations env `BadScopeMod bad with
      | .error msg => pure msg
      | .ok _ => pure "accepted"
    rows := rows.push (suiteRow "V6" s!"v6_scope_mismatch_{label}"
      "v6ScopeMismatch" #[msg] (hasSubstr msg "v6ScopeMismatch"))
  -- Macro-generated spoof: flagged through both the unattributable command
  -- kinds and the environment-side compiler-suffix cross-check.
  let macroPfx := `Anneal.BoolTrueAndCheckerStormProto.V6MacroFixtures
  let macroColl ← collectV6 `V6MacroMod v6MacroFixtureSource
  let macroSnap := snapOfPrefix macroPfx `V6MacroMod
  let macroVs := auditAuthoredSpecDefsAntiVacuity macroSnap macroColl
  rows := rows.push (suiteRow "V6" "v6_macro_fixture_generates_spoof_decl"
    "accept" #[]
    (macroSnap.lookup (macroPfx ++ `MacroSpoof.noConfusion)).isSome)
  rows := rows.push (suiteRow "V6" "v6_macro_unattributable_command"
    "v6UnattributableCommand" (macroVs.map (·.tag))
    (hasViolationTag macroVs "v6UnattributableCommand"))
  rows := rows.push (suiteRow "V6" "v6_macro_generated_spoof_unaccounted"
    "v6UnaccountedCompilerSuffixDecl" (macroVs.map (·.tag))
    (macroVs.any fun v => v.tag == "v6UnaccountedCompilerSuffixDecl" &&
      v.decl == macroPfx ++ `MacroSpoof.noConfusion))

  -- 5. V7 claim-cone checks (live `partial_fixpoint` + synthetic `_native`).
  let v7Snap := EnvSnapshot.ofEntries #[] (some env)
  for root in #[``V7Fixture.found_eq_false, ``V7Fixture.indirect_claim,
      ``V7Fixture.wrapped_claim, ``V7Fixture.via_instance_claim,
      ``V7Fixture.usesMutual, ``V7Fixture.evenSearch] do
    let vs := checkPartialFixpointClaimCone v7Snap #[root]
    rows := rows.push (suiteRow "V7" s!"v7_live_cone_{root}"
      "partialFixpointInClaimCone" (vs.map (·.tag)).toList.eraseDups.toArray
      ((env.find? root).isSome &&
        hasViolationTag vs "partialFixpointInClaimCone"))
  let v7Benign := checkPartialFixpointClaimCone v7Snap #[``V7Fixture.benign_claim]
  rows := rows.push (suiteRow "V7" "v7_live_benign_claim" "accept"
    (v7Benign.map (·.tag)) v7Benign.isEmpty)
  let v7Fuel := checkPartialFixpointClaimCone v7Snap
    #[``V7Fixture.found_eq_false] (fuel := 1)
  rows := rows.push (suiteRow "V7" "v7_live_fuel_exhaustion_fails_closed"
    "auditFuelExhausted" (v7Fuel.map (·.tag))
    (hasViolationTag v7Fuel "auditFuelExhausted"))
  for (label, vs, expectedTag) in mkV7SyntheticSuites do
    unless hasViolationTag vs expectedTag do
      throwError "V7 check failed for {label}: expected={expectedTag}, got={repr vs}"

  -- 5b. V2 benign compiled nested inductive (`RoseTree` through `List`).
  let roseNames := #[``RoseTree, ``RoseTree.leaf, ``RoseTree.node,
    ``RoseTree.rec, ``roseCount]
  let roseEntries := roseNames.filterMap fun n =>
    (env.find? n).map fun ci => (n, ci, originInEnv? env n)
  let roseVs := checkNestedInductiveAndProjIntegrity
    (EnvSnapshot.ofEntries roseEntries (some env))
  rows := rows.push (suiteRow "V2" "v2_live_benign_rosetree" "accept"
    (roseVs.map (·.tag))
    (roseEntries.size == roseNames.size && roseVs.isEmpty))
  let v2KernelAccepts ← testV2KernelLive env
  unless v2KernelAccepts do
    throwError "V2 live baseline changed: the kernel now rejects a \
      non-prefixed constructor name"

  -- Gate on every row, then freeze the rows into a constant for the runner.
  for row in rows do
    unless (row.getObjValAs? Bool "pass").toOption == some true do
      throwError "compile-time fixture suite failed: {row.compress}"
  addAndCompile <| .defnDecl {
    name := `Anneal.BoolTrueAndCheckerStormProto.compileTimeSuitesJson
    levelParams := []
    type := mkConst ``String
    value := mkStrLit (Json.arr rows).compress
    hints := .abbrev
    safety := .safe
  }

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

/-- Render synthetic suite verdicts for the benchmark runner. Each verdict is
recomputed at run time, so the report never repeats a hardcoded result. -/
def suitesToJson (vector : String)
    (suites : Array (String × Array ProtoViolation × String)) : Array Json :=
  suites.map fun (label, vs, expectedTag) =>
    suiteRow vector label expectedTag (vs.map (·.tag))
      (hasViolationTag vs expectedTag)

/-- Run-time V5 Lean validator verdicts (`kind`, `input`, expected, actual). -/
def v5LeanSuiteJson : Array Json :=
  (v5NatLitCases.map fun (s, ok) =>
    let actual := validateNatLitCanonical s
    Json.mkObj [("kind", toJson "natVal"), ("input", toJson s),
      ("expectedAccept", toJson ok), ("actualAccept", toJson actual),
      ("pass", toJson (actual == ok))]) ++
  (v5EscapeCases.map fun (s, ok) =>
    let actual := (validateJsonStringEscapes s).isOk
    Json.mkObj [("kind", toJson "jsonStringEscapes"), ("input", toJson s),
      ("expectedAccept", toJson ok), ("actualAccept", toJson actual),
      ("pass", toJson (actual == ok))])

/-- Live AFTER probe: import one compiled fixture module from `dirs` and run
the prototype guard selected by `kind` on exactly the artifact that the
production auditors judged in the BEFORE probe. Errors are reported in the
result (`blocked = false`), never swallowed. -/
def runProbe (sysroot : System.FilePath) (probe : Json) : IO Json := do
  let id := (probe.getObjValAs? String "id").toOption.getD "?"
  let kind := (probe.getObjValAs? String "kind").toOption.getD "?"
  let body : IO Json := do
    let modStr ← IO.ofExcept (probe.getObjValAs? String "module")
    let dirs ← IO.ofExcept (probe.getObjValAs? (Array String) "dirs")
    let modName := modStr.toName
    initSearchPath sysroot (dirs.toList.map System.FilePath.mk)
    let env ← importModules #[{ module := modName }] {}
      (trustLevel := 0) (loadExts := false)
    let target := EnvSnapshot.ofEnvironment env (· == modName)
    let base := EnvSnapshot.ofEnvironment env (· != modName)
    let vs ← match kind with
      | "v1" => pure (checkBoolTrueInvariant base target)
      | "v2" => pure (checkNestedInductiveAndProjIntegrity target)
      | "v4" => pure (checkCtorReturnLevels target)
      | "v6" => do
        let srcPath ← IO.ofExcept (probe.getObjValAs? String "source")
        let src ← IO.FS.readFile srcPath
        match ← collectUserDeclarations env modName src with
        | .ok coll => pure (auditAuthoredSpecDefsAntiVacuity target coll)
        | .error err => throw (IO.userError s!"v6 source parse failed: {err}")
      | "v7" =>
        pure (checkPartialFixpointClaimCone target
          (target.targetDecls.map (·.1)))
      | other => throw (IO.userError s!"unknown probe kind {other}")
    return Json.mkObj [
      ("id", toJson id),
      ("kind", toJson kind),
      ("module", toJson modStr),
      ("declarations", toJson target.targetDecls.size),
      ("violationTags", toJson (vs.map (·.tag))),
      ("violations", Json.arr ((vs.extract 0 64).map fun v =>
        Json.mkObj [("tag", toJson v.tag), ("decl", toJson v.decl.toString)])),
      ("blocked", toJson !vs.isEmpty),
      ("error", Json.null)
    ]
  try body
  catch e =>
    return Json.mkObj [
      ("id", toJson id),
      ("kind", toJson kind),
      ("violationTags", toJson (#[] : Array String)),
      ("blocked", toJson false),
      ("error", toJson (toString e))
    ]

def argValue? (flag : String) : List String → Option String
  | a :: b :: rest => if a == flag then some b else argValue? flag (b :: rest)
  | _ => none

end Anneal.BoolTrueAndCheckerStormProto

open Anneal.BoolTrueAndCheckerStormProto in
/-- Optional CLI runner used by the Python report harness:
`--benchmark-json` re-runs every synthetic suite and the real-corpus audit,
`--probe-json <request.json>` runs live AFTER probes on compiled fixtures. -/
public def main (args : List String) : IO UInt32 := do
  let probePath? := argValue? "--probe-json" args
  let wantBench := args.contains "--benchmark-json"
  if !wantBench && probePath?.isNone then
    IO.println "BoolTrueAndCheckerStormProtoTests: compile-time checks passed"
    return 0
  let sysroot ← Lean.findSysroot
  let mut fields : List (String × Lean.Json) :=
    [("schema", Lean.toJson "lean-proto-benchmark/v2")]
  if let some probePath := probePath? then
    let req ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile probePath))
    let probes ← IO.ofExcept (req.getObjValAs? (Array Lean.Json) "probes")
    let mut results : Array Lean.Json := #[]
    for pr in probes do
      results := results.push (← runProbe sysroot pr)
    fields := fields ++ [("probes", Lean.Json.arr results)]
  if wantBench then
    Lean.initSearchPath sysroot
    let env ← Lean.importModules
      #[{ module := `Init.Prelude }, { module := `Trusted },
        { module := `Anneal.NatBitwise }]
      {} (trustLevel := 0) (loadExts := false)
    let corpusJson ← runRealCorpusAudit env
    let (v4CanonOk, v4ForgedRejected) ← testV4KernelLive env
    let v2KernelAccepts ← testV2KernelLive env
    let suites :=
      suitesToJson "V1" (mkV1SyntheticSuites env) ++
      suitesToJson "V2" (mkV2SyntheticSuites env) ++
      suitesToJson "V4" (mkV4SyntheticSuites env) ++
      suitesToJson "V7" mkV7SyntheticSuites
    fields := fields ++ [
      ("v2LiveKernelAcceptsNonPrefixedCtor", Lean.toJson v2KernelAccepts),
      ("v4LiveKernelCanonAccepted", Lean.toJson v4CanonOk),
      ("v4LiveKernelForgedRejected", Lean.toJson v4ForgedRejected),
      ("v5Lean434SurrogatesCollide", Lean.toJson lean434SurrogatesCollide),
      ("v5Lean434UnderscoreNat", Lean.toJson ("1_0".toNat? == some 10)),
      ("v5LeanSuites", Lean.Json.arr v5LeanSuiteJson),
      ("v7Lean434EvalFoundContradictsKernel", Lean.toJson V7Fixture.found),
      ("syntheticSuites", Lean.Json.arr suites),
      ("compileTimeSuites",
        (Lean.Json.parse compileTimeSuitesJson).toOption.getD
          (Lean.Json.arr #[])),
      ("realCorpusAudit", corpusJson)
    ]
  IO.println (Lean.Json.mkObj fields).compress
  return 0
