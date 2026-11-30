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

def isAsciiDigit (c : Char) : Bool :=
  c.toNat >= '0'.toNat && c.toNat <= '9'.toNat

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
    | .str p s, acc =>
      go p ((s.splitOn "." |>.filter (!·.isEmpty)) ++ acc)
    | .num p k, acc => go p (toString k :: acc)
  go n []

/-- Canonicalized flattened segments of `n`: splits every component on `.`,
drops any trailing `_@.*` macro-scope suffix, and strips a leading
`_private.<mod...>.<digits>.` prefix using the last all-digit segment that
leaves a non-empty user name (so modules with numeric components such as
`«_private.M.2026.A.0.Bool»` also unmangle to `["Bool"]`). -/
def canonicalizedFlatSegments (n : Name) : List String :=
  let beforeMacro := (flattenedSegments n).takeWhile (· != "_@")
  match beforeMacro with
  | "_private" :: rest =>
    let rec lastAfterDigits (xs : List String) (best : Option (List String)) :
        List String :=
      match xs with
      | [] => best.getD beforeMacro
      | s :: tail =>
        let nextBest :=
          if !s.isEmpty && s.toList.all isAsciiDigit && !tail.isEmpty then
            some tail
          else best
        lastAfterDigits tail nextBest
    lastAfterDigits rest none
  | _ => beforeMacro

/-- If `c` is a structure projection function (`fun x_0 ... x_{k-1} =>
Expr.proj tyName idx (bvar 0)`), return `(tyName, idx, k - 1)` where `k - 1`
is the argument index of the structure scrutinee. -/
def projectionFnInfo? (snap : EnvSnapshot) (c : Name) :
    Option (Name × Nat × Nat) :=
  match snap.lookup c with
  | some (.defnInfo dv) =>
    let rec go (e : Expr) (depth : Nat) : Nat → Option (Name × Nat × Nat)
      | 0 => none
      | k + 1 =>
        match e with
        | .lam _ _ b _ => go b (depth + 1) k
        | .mdata _ b => go b depth k
        | .proj tyName idx (.bvar 0) =>
          if depth > 0 then some (tyName, idx, depth - 1) else none
        | _ => none
    go dv.value 0 64
  | _ => none

/-- True if `c` is a structure projection function: a definition whose body,
under its leading lambdas, is a primitive `Expr.proj`. -/
def isProjectionFn (snap : EnvSnapshot) (c : Name) : Bool :=
  match snap.lookup c with
  | some (.defnInfo dv) =>
    let rec body : Expr → Nat → Bool
      | .lam _ _ b _, k + 1 => body b k
      | .mdata _ b, k + 1 => body b k
      | .proj .., _ => true
      | _, _ => false
    body dv.value 64
  | _ => false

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

/-- Closure pairing an expression with its local binding environment (`none`
for an unapplied binder, `some cl` for a `let` or beta-applied value). -/
inductive WClosure where
  | mk (expr : Expr) (env : List (Option WClosure))

instance : Inhabited WClosure := ⟨.mk (.sort .zero) []⟩

/-- Outcome of bounded weak-head normalization with inline projection checking:
- `val`: weak-head normal form reached (closure head + pending arguments).
- `badProj`: a malformed `Expr.proj` was encountered during reduction.
- `fuel`: the step budget ran out (explicit projections fail closed). -/
inductive WhnfOutcome where
  | val (head : Expr) (args : Array WClosure)
  | badProj (tag : String) (detail : String)
  | fuel

/-- Check a single `Expr.proj` target against a resolved constructor head. -/
def checkProjHeadAgainstCtor (snap : EnvSnapshot) (tyName : Name) (idx : Nat)
    (ctorName : Name) (argCount : Nat) : Option (String × String) :=
  if nameUsesReservedNested ctorName then
    some ("v2ReservedNestedName",
      s!"Expr.proj scrutinee uses reserved _nested {ctorName}")
  else
    match snap.lookup ctorName with
    | some (.ctorInfo headCv) =>
      if headCv.induct != tyName then
        some ("v2ProjCtorInductMismatch",
          s!"Expr.proj({tyName}, {idx}) applied to ctor {ctorName} \
            of {headCv.induct}")
      else if argCount != headCv.numParams + headCv.numFields then
        some ("v2ProjCtorArityMismatch",
          s!"Expr.proj({tyName}, {idx}) applied to {ctorName} with \
            {argCount} args (expected {headCv.numParams + headCv.numFields})")
      else if idx >= headCv.numFields then
        some ("v2ProjIndexOutOfBounds",
          s!"Expr.proj {tyName}.{idx} >= numFields {headCv.numFields}")
      else none
    | _ => none

/-- Bounded closure-machine weak-head normalization: strips `.mdata`, resolves
`.bvar` through `env`, zeta-reduces `let`, beta-reduces applied lambdas,
delta-unfolds `def`/`thm` constants in `snap`, iota-reduces `.recInfo` rules
whose major premise reduces to a matching constructor, and reduces well-formed
`Expr.proj` while flagging any malformed `Expr.proj` encountered along the way.
Total: every step consumes `fuel`. -/
def whnfClosure (snap : EnvSnapshot) (e : Expr)
    (env : List (Option WClosure) := []) (args : List WClosure := [])
    (fuel : Nat := 512) : WhnfOutcome :=
  match fuel with
  | 0 => .fuel
  | k + 1 =>
    match e with
    | .mdata _ inner => whnfClosure snap inner env args k
    | .bvar i =>
      match env[i]? with
      | some (some (.mk ce cenv)) => whnfClosure snap ce cenv args k
      | _ => .val e args.toArray
    | .letE _ _ v b _ =>
      whnfClosure snap b (some (.mk v env) :: env) args k
    | .app fn arg =>
      whnfClosure snap fn env (.mk arg env :: args) k
    | .lam _ _ b _ =>
      match args with
      | [] => .val e #[]
      | a :: rest => whnfClosure snap b (some a :: env) rest k
    | .const c us =>
      match snap.lookup c with
      | some (.defnInfo dv) =>
        if dv.levelParams.length == us.length then
          let body :=
            if dv.levelParams.isEmpty then dv.value
            else dv.value.instantiateLevelParams dv.levelParams us
          whnfClosure snap body [] args k
        else .val e args.toArray
      | some (.thmInfo tv) =>
        if tv.levelParams.length == us.length then
          let body :=
            if tv.levelParams.isEmpty then tv.value
            else tv.value.instantiateLevelParams tv.levelParams us
          whnfClosure snap body [] args k
        else .val e args.toArray
      | some (.recInfo rv) =>
        let prefixLen := rv.numParams + rv.numMotives + rv.numMinors
        let majorIdx := prefixLen + rv.numIndices
        if rv.levelParams.length == us.length && args.length > majorIdx then
          let argsArr := args.toArray
          match argsArr[majorIdx]! with
          | WClosure.mk me menv =>
            match whnfClosure snap me menv [] k with
            | .fuel => .fuel
            | .badProj tag detail => .badProj tag detail
            | .val (.const ctorName _) ctorArgs =>
              match rv.rules.find? (·.ctor == ctorName), snap.lookup ctorName with
              | some rule, some (.ctorInfo rcv) =>
                if ctorArgs.size == rcv.numParams + rule.nfields then
                  let prefixArgs := (argsArr.extract 0 prefixLen).toList
                  let fieldArgs :=
                    (ctorArgs.extract rcv.numParams ctorArgs.size).toList
                  let trailingArgs :=
                    (argsArr.extract (majorIdx + 1) argsArr.size).toList
                  let rhs :=
                    if rv.levelParams.isEmpty then rule.rhs
                    else rule.rhs.instantiateLevelParams rv.levelParams us
                  whnfClosure snap rhs []
                    (prefixArgs ++ fieldArgs ++ trailingArgs) k
                else .val e argsArr
              | _, _ => .val e argsArr
            | .val _ _ => .val e argsArr
        else .val e args.toArray
      | _ => .val e args.toArray
    | .proj tyName idx s =>
      match whnfClosure snap s env [] k with
      | .fuel => .fuel
      | .badProj tag detail => .badProj tag detail
      | .val (.const c _) cArgs =>
        match checkProjHeadAgainstCtor snap tyName idx c cArgs.size with
        | some (tag, detail) => .badProj tag detail
        | none =>
          match snap.lookup c with
          | some (.ctorInfo cv) =>
            match cArgs[cv.numParams + idx]? with
            | some (.mk fe fenv) => whnfClosure snap fe fenv args k
            | none => .val e args.toArray
          | _ => .val e args.toArray
      | .val _ _ => .val e args.toArray
    | _ => .val e args.toArray

/-- Materialize a `WClosure` back into an `Expr` (total, fuel-bounded) for
callers that need to inspect both the normalized head and its arguments. -/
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
        | none =>
          match snap.lookup c with
          | some (.recInfo rv) =>
            let prefixLen := rv.numParams + rv.numMotives + rv.numMinors
            let majorIdx := prefixLen + rv.numIndices
            if rv.levelParams.length == us.length && args.size > majorIdx then
              match whnfLite snap args[majorIdx]! k with
              | none => none
              | some m' =>
                match m'.getAppFn with
                | .const ctorName _ =>
                  let ctorArgs := m'.getAppArgs
                  match rv.rules.find? (·.ctor == ctorName),
                      snap.lookup ctorName with
                  | some rule, some (.ctorInfo rcv) =>
                    if ctorArgs.size == rcv.numParams + rule.nfields then
                      let rhs := rule.rhs.instantiateLevelParams rv.levelParams us
                      let allArgs := args.extract 0 prefixLen ++
                        ctorArgs.extract rcv.numParams ctorArgs.size ++
                        args.extract (majorIdx + 1) args.size
                      whnfLite snap (mkAppN rhs allArgs) k
                    else some e
                  | _, _ => some e
                | _ => some e
            else some e
          | _ => some e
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

/-- True if `n` ends with `.Bool.true` or `.Bool.false` under a non-root
prefix. -/
def isNestedBoolCtorName (n : Name) : Bool :=
  match n with
  | .str (.str p "Bool") "true" => !p.isAnonymous
  | .str (.str p "Bool") "false" => !p.isAnonymous
  | _ => false

/-- True if the flattened dot-separated segments of `n` denote `Bool` or end in
`Bool.true` / `Bool.false` although `n` is not structurally the canonical core
constant nor a structural `NS.Bool.true` / `NS.Bool.false` (for example
`«A.Bool.true»`, `«A.Bool».true`, `«Bool..true»`, `«.Bool»`, or
`A.«Bool.true»`). -/
def isFlattenedBoolCtorCollision (n : Name) : Bool :=
  if n == ``Bool.true || n == ``Bool.false || n == ``Bool then false
  else
    let segs := flattenedSegments n
    segs == ["Bool"] ||
      match segs.reverse with
      | "true" :: "Bool" :: _ => !isNestedBoolCtorName n
      | "false" :: "Bool" :: _ => !isNestedBoolCtorName n
      | _ => false

/-- True if flattened segments `segs` denote `Bool` or end in `Bool.true` /
`Bool.false`. -/
def flatSegmentsCollideWithBool (segs : List String) : Bool :=
  segs == ["Bool"] ||
    match segs.reverse with
    | "true" :: "Bool" :: _ => true
    | "false" :: "Bool" :: _ => true
    | _ => false

/-- True if `n` carries macro scopes (either structural `_@` components or
an escaped dotted `._@.` segment) that erase down to a name colliding with
`Bool`, `Bool.true`, or `Bool.false`. -/
def isMacroScopedBoolTrueShadow (n : Name) : Bool :=
  (n.hasMacroScopes &&
    (let e := privateToUserName n.eraseMacroScopes
     e == ``Bool || e == ``Bool.true || e == ``Bool.false ||
       isNestedBoolCtorName e ||
       hasDottedBoolComponent e || isFlattenedBoolCtorCollision e)) ||
  ((flattenedSegments n).contains "_@" &&
    flatSegmentsCollideWithBool (canonicalizedFlatSegments n))

/-- True if `n` is a private declaration (either structural `_private` or
escaped single-component `«_private.Mod.0.Bool...»`) that shadows `Bool`,
`Bool.true`, or `Bool.false`. -/
def isPrivateBoolTrueShadow (n : Name) : Bool :=
  if isPrivateName n then
    let u := privateToUserName n
    u == ``Bool || u == ``Bool.true || u == ``Bool.false ||
      isNestedBoolCtorName u || hasDottedBoolComponent u ||
      isFlattenedBoolCtorCollision u ||
      flatSegmentsCollideWithBool (canonicalizedFlatSegments n)
  else
    (flattenedSegments n).head? == some "_private" &&
      flatSegmentsCollideWithBool (canonicalizedFlatSegments n)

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

  let checkCanonicalBoolInd (ci : ConstantInfo) (orig : Option Name)
      (arr : Array ProtoViolation) : Array ProtoViolation := Id.run do
    let mut out := arr
    match ci with
    | .inductInfo iv =>
      if orig != some `Init.Prelude then
        out := pushV "v1BoolBadOrigin" ``Bool
          s!"Bool originates from {orig} instead of Init.Prelude" out
      if !iv.levelParams.isEmpty || iv.numParams != 0 || iv.numIndices != 0 ||
          iv.ctors != [``Bool.false, ``Bool.true] || iv.isRec || iv.isNested ||
          iv.type != .sort Level.one || iv.all != [``Bool] || iv.isUnsafe ||
          iv.isReflexive then
        out := pushV "v1BoolInductiveMalformed" ``Bool
          s!"Bool inductive malformed: levels={iv.levelParams} \
            ctors={iv.ctors} all={iv.all} isUnsafe={iv.isUnsafe}" out
    | _ =>
      out := pushV "v1BoolInductiveMalformed" ``Bool
        "Bool is not an inductive (.inductInfo)" out
    return out

  let checkCanonicalBoolFalse (ci : ConstantInfo) (orig : Option Name)
      (arr : Array ProtoViolation) : Array ProtoViolation := Id.run do
    let mut out := arr
    match ci with
    | .ctorInfo fv =>
      if orig != some `Init.Prelude then
        out := pushV "v1BoolFalseBadOrigin" ``Bool.false
          s!"Bool.false originates from {orig} instead of Init.Prelude" out
      if fv.induct != ``Bool || !fv.levelParams.isEmpty ||
          fv.numParams != 0 || fv.numFields != 0 || fv.cidx != 0 ||
          fv.type != .const ``Bool [] || fv.isUnsafe then
        out := pushV "v1BoolFalseBadCtorShape" ``Bool.false
          s!"Bool.false ctor mismatch: induct={fv.induct} cidx={fv.cidx}" out
    | _ =>
      out := pushV "v1BoolFalseBadCtorShape" ``Bool.false
        "Bool.false is not a constructor (.ctorInfo)" out
    return out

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
    -- Validate parent `Bool` inductive and `Bool.false` are also present.
    if (snap.lookup ``Bool).isNone then
      out := pushV "v1BoolInductiveMissing" ``Bool
        "canonical Bool inductive missing when Bool.true is present" out
    if (snap.lookup ``Bool.false).isNone then
      out := pushV "v1BoolFalseMissing" ``Bool.false
        "canonical Bool.false constructor missing when Bool.true is present" out
    return out

  -- Always verify ambient `Bool`, `Bool.true`, and `Bool.false` independently
  -- whenever any of them is present in `snap.lookup`.
  if let some bCi := snap.lookup ``Bool then
    vs := checkCanonicalBoolInd bCi (snap.originOf ``Bool) vs
    if (snap.lookup ``Bool.true).isNone then
      vs := pushV "v1BoolTrueMissing" ``Bool.true
        "canonical Bool.true constructor missing when Bool is present" vs
    if (snap.lookup ``Bool.false).isNone then
      vs := pushV "v1BoolFalseMissing" ``Bool.false
        "canonical Bool.false constructor missing when Bool is present" vs
  if let some btCi := snap.lookup ``Bool.true then
    vs := checkCanonicalBoolTrue btCi (snap.originOf ``Bool.true) vs
  if let some bfCi := snap.lookup ``Bool.false then
    vs := checkCanonicalBoolFalse bfCi (snap.originOf ``Bool.false) vs
    if (snap.lookup ``Bool).isNone then
      vs := pushV "v1BoolInductiveMissing" ``Bool
        "canonical Bool inductive missing when Bool.false is present" vs

  -- Scan every declared constant in `snap.targetDecls`.
  for (n, ci, orig) in snap.targetDecls do
    if isTargetReplay && (n == ``Bool.true || n == ``Bool || n == ``Bool.false) then
      vs := pushV "v1BoolTrueTargetRedefinesCore" n
        s!"target replay attempts to declare reserved {n} (claimed origin {orig})" vs
    else if n == ``Bool.true then
      vs := checkCanonicalBoolTrue ci orig vs
    else if n == ``Bool then
      vs := checkCanonicalBoolInd ci orig vs
    else if n == ``Bool.false then
      vs := checkCanonicalBoolFalse ci orig vs
    if hasDottedBoolComponent n then
      vs := pushV "v1BoolTrueDottedCollision" n
        s!"escaped dotted Bool.true/Bool.false component in {n}" vs
    else if isFlattenedBoolCtorCollision (privateToUserName n) then
      vs := pushV "v1BoolTrueDottedCollision" n
        s!"flattened segments of {n} collide with Bool.true/Bool.false" vs
    if isMacroScopedBoolTrueShadow n then
      vs := pushV "v1BoolTrueMacroScopedShadow" n
        s!"macro-scoped declaration {n} erases to a Bool/Bool.true/Bool.false shadow" vs
    if isPrivateBoolTrueShadow n then
      let u := privateToUserName n
      vs := pushV "v1BoolTruePrivateShadow" n
        s!"private declaration {n} shadows Bool/Bool.true/Bool.false (user name {u})" vs
    else if !isPrivateName n &&
        (isTargetReplay || orig != some `Init.Prelude) &&
        isNestedBoolCtorName n then
      vs := pushV "v1BoolTrueNamespaceShadow" n
        s!"nested namespace declaration {n} shadows Bool.true/Bool.false" vs

  -- Scan compiler extra constant names (IR helpers) too.
  for (n, orig) in snap.extraNames do
    let u := privateToUserName n
    if (isTargetReplay || orig != some `Init.Prelude) &&
        (n == ``Bool.true || n == ``Bool || n == ``Bool.false ||
         hasDottedBoolComponent n ||
         isFlattenedBoolCtorCollision u ||
         isMacroScopedBoolTrueShadow n ||
         isPrivateBoolTrueShadow n ||
         isNestedBoolCtorName n) then
      vs := pushV "v1BoolTrueExtraNameShadow" n
        s!"extra compiler constant {n} collides with Bool/Bool.true/Bool.false" vs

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

/-- Compute in one post-order DAG pass the exact set of subexpressions of
`rootExpr` that syntactically contain an `Expr.proj` or a reference to a
definition in `projCarryingDefs`. Returns `none` on fuel exhaustion (callers
fail closed). -/
def computeProjInterestingSet (rootExpr : Expr) (projCarryingDefs : NameSet)
    (fuel : Nat := 2000000) : Option (Std.HashSet Expr) := Id.run do
  let mut interesting : Std.HashSet Expr := {}
  let markNode (e : Expr) (curSet : Std.HashSet Expr) : Bool :=
    match e with
    | .proj .. => true
    | .const c _ => projCarryingDefs.contains c
    | .app f a => curSet.contains f || curSet.contains a
    | .lam _ t b _ | .forallE _ t b _ => curSet.contains t || curSet.contains b
    | .letE _ t v b _ =>
      curSet.contains t || curSet.contains v || curSet.contains b
    | .mdata _ b => curSet.contains b
    | _ => false
  -- Explicit `(expr, expanded)` post-order DFS guarantees exact single-pass
  -- bottom-up propagation on arbitrary DAGs.
  let mut visited : Std.HashSet Expr := {}
  let mut postStack : List (Expr × Bool) := [(rootExpr, false)]
  let mut postFinished := false
  for _ in [0 : fuel * 2 + 1] do
    match postStack with
    | [] => postFinished := true; break
    | (cur, expanded) :: rest =>
      postStack := rest
      if expanded then
        if markNode cur interesting then
          interesting := interesting.insert cur
      else if !visited.contains cur then
        visited := visited.insert cur
        postStack := (cur, true) :: postStack
        match cur with
        | .proj _ _ s =>
          if !visited.contains s then postStack := (s, false) :: postStack
        | .app f a =>
          if !visited.contains a then postStack := (a, false) :: postStack
          if !visited.contains f then postStack := (f, false) :: postStack
        | .lam _ t b _ | .forallE _ t b _ =>
          if !visited.contains b then postStack := (b, false) :: postStack
          if !visited.contains t then postStack := (t, false) :: postStack
        | .letE _ t v b _ =>
          if !visited.contains b then postStack := (b, false) :: postStack
          if !visited.contains v then postStack := (v, false) :: postStack
          if !visited.contains t then postStack := (t, false) :: postStack
        | .mdata _ b =>
          if !visited.contains b then postStack := (b, false) :: postStack
        | _ => pure ()
  if !postFinished then return none
  return some interesting

/-- Validate every `Expr.proj` occurring in `rootExpr` (including projections
hidden under outer `let` bindings, applied beta redexes, iota-reducible
recursors, `let`/`proj`-headed applications, higher-order combinators, or
helper definitions/theorems/recursors in `projCarryingDefs`). Total and
fuel-bounded with exact bottom-up interesting-subtree pruning and
scope-indexed DAG memoization; emits `auditFuelExhausted` on fuel exhaustion. -/
def checkExprProjections (snap : EnvSnapshot) (declName : Name)
    (rootExpr : Expr) (fuel : Nat := 2000000)
    (projCarryingDefs : NameSet := {})
    (baseProjMap : Std.HashMap Name (Name × Nat × Nat) := {})
    (hoCombinators : NameSet := {}) : Array ProtoViolation := Id.run do
  let mut vs : Array ProtoViolation := #[]
  let pushV (tag : String) (detail : String) (arr : Array ProtoViolation) :
      Array ProtoViolation :=
    arr.push { vector := .v2NestedInductiveProj, tag, decl := declName, detail }

  -- Validate a direct call to a base-env structure projection function
  -- (`tyName`, `fieldIdx`, `structArgIdx`) by checking its scrutinee argument
  -- directly without expanding the extracted field (`Bind.bind`, `HAdd.hAdd`,
  -- `OfNat.ofNat`, etc.) for 256 steps.
  let checkBaseProjScrutinee (tyName : Name) (fieldIdx : Nat)
      (scrut : Expr) (env : List (Option WClosure)) :
      Option (String × String) :=
    let sHead := scrut.getAppFn.consumeMData
    let fastOk : Bool :=
      match sHead with
      | .const k _ =>
        match snap.lookup k with
        | some (.ctorInfo cv) =>
          cv.induct == tyName &&
            scrut.getAppArgs.size == cv.numParams + cv.numFields &&
            fieldIdx < cv.numFields
        | _ => false
      | _ => false
    if fastOk then none
    else
      match whnfClosure snap scrut env [] 64 with
      | .badProj tag detail => some (tag, detail)
      | .val (.const c _) cArgs =>
        checkProjHeadAgainstCtor snap tyName fieldIdx c cArgs.size
      | _ => none

  let hasProj := (rootExpr.find? fun | .proj .. => true | _ => false).isSome
  let usedConsts :=
    if hasProj then #[] else rootExpr.getUsedConstants
  let mentionsTargetProj :=
    !hasProj && !projCarryingDefs.isEmpty &&
      usedConsts.any (projCarryingDefs.contains ·)
  let mentionsBaseProj :=
    !hasProj && !baseProjMap.isEmpty &&
      usedConsts.any (baseProjMap.contains ·)
  -- Fast compiled short-circuit: if `rootExpr` contains no syntactic `.proj`,
  -- no `projCarryingDefs`, and no `baseProjMap` constant, skip in O(1).
  if !hasProj && !mentionsTargetProj && !mentionsBaseProj then
    return vs

  -- Fast compiled path when `rootExpr` has no `.proj`, no `targetProjDefs`,
  -- and no `let` / applied-`lam` context: check direct base-env projection
  -- scrutinees via compiled `Expr.forEach'` without allocating HashSets.
  if !hasProj && !mentionsTargetProj then
    let hasCtx :=
      usedConsts.any (hoCombinators.contains ·) ||
      (rootExpr.find? fun
        | .letE .. => true
        | .app f _ => f.consumeMData.isLambda
        | _ => false).isSome
    if !hasCtx then
      let baseBad : Array (String × String) := runST fun σ => do
        let ref : ST.Ref σ (Array (String × String)) ← ST.mkRef #[]
        rootExpr.forEach' (ω := σ) (m := ST σ) fun sub => do
          if sub.isApp then
            if let .const c _ := sub.getAppFn.consumeMData then
              if let some (tyName, fieldIdx, argIdx) := baseProjMap[c]? then
                if let some scrut := sub.getAppArgs[argIdx]? then
                  if let some bad :=
                      checkBaseProjScrutinee tyName fieldIdx scrut [] then
                    ref.modify (·.push bad)
          pure true
        ref.get
      for (tag, detail) in baseBad do
        vs := pushV tag detail vs
      return vs

  -- Peel leading `.lam` binders (pushing `none` onto `rootEnv`) and probe via
  -- `whnfClosure` when `rootBody` is headed by a reducible construct.
  let mut rootBody := rootExpr
  let mut rootEnv : List (Option WClosure) := []
  for _ in [0 : 64] do
    match rootBody.consumeMData with
    | .lam _ _ b _ =>
      rootEnv := none :: rootEnv
      rootBody := b
    | _ => break
  let rb := rootBody.consumeMData
  let shouldProbeRoot :=
    match rb with
    | .proj .. | .letE .. => true
    | .const c _ => projCarryingDefs.contains c || baseProjMap.contains c
    | .app .. =>
      match rb.getAppFn.consumeMData with
      | .lam .. | .letE .. | .proj .. => true
      | .const c _ =>
        projCarryingDefs.contains c || baseProjMap.contains c ||
          hoCombinators.contains c
      | _ => false
    | _ => false
  if shouldProbeRoot then
    match whnfClosure snap rootBody rootEnv [] 128 with
    | .badProj tag detail => vs := pushV tag detail vs
    | _ => pure ()

  -- Exact linear DAG pre-scan: identify every subterm that syntactically
  -- contains an `Expr.proj`, a `projCarryingDefs` constant, or a referenced
  -- `baseProjMap` projection function.
  let interestingSeeds :=
    let cs := if hasProj then rootExpr.getUsedConstants else usedConsts
    cs.foldl (fun s c => if baseProjMap.contains c then s.insert c else s)
      projCarryingDefs
  let some interesting := computeProjInterestingSet rootExpr interestingSeeds fuel
    | return pushV "auditFuelExhausted"
        s!"checkExprProjections pre-scan exhausted fuel ({fuel})" vs
  if !interesting.contains rootExpr then
    return vs

  let hasBVarApp :=
    (rootExpr.find? fun
      | .app fn _ => fn.consumeMData.isBVar
      | _ => false).isSome

  let mut seen : Std.HashSet (Expr × Nat) :=
    ({} : Std.HashSet (Expr × Nat)).insert (rootExpr, 0)
  -- Stack entries: `(expr, env, scopeId, someIndices, inAppHead, envHasProj)`.
  -- `someIndices` lists the exact de Bruijn indices bound to `some _` in `env`
  -- so subterms referencing none of them collapse immediately to `scopeId = 0`,
  -- preserving full DAG sharing across large tactic proofs.
  let mut stack :
      List (Expr × List (Option WClosure) × Nat × List Nat × Bool × Bool) :=
    [(rootExpr, [], 0, [], false, false)]
  let mut nextScope : Nat := 1
  let mut finished := false
  for _ in [0 : fuel] do
    match stack with
    | [] => finished := true; break
    | (cur, env, sid, someIdxs, inAppHead, envHasProj) :: rest =>
      stack := rest
      let pushChild (e : Expr) (cenv : List (Option WClosure)) (csid : Nat)
          (cSome : List Nat) (cInHead : Bool) (cHasProj : Bool)
          (s : Std.HashSet (Expr × Nat))
          (st : List (Expr × List (Option WClosure) × Nat × List Nat × Bool × Bool)) :
          Std.HashSet (Expr × Nat) ×
            List (Expr × List (Option WClosure) × Nat × List Nat × Bool × Bool) :=
        if !interesting.contains e && !(cHasProj && e.hasLooseBVars) then
          (s, st)
        else
          let activeSome :=
            if cSome.isEmpty || !e.hasLooseBVars then []
            else cSome.filter (e.hasLooseBVar ·)
          let (eEnv, eSid, eSome, eHasProj) :=
            if activeSome.isEmpty then ([], 0, [], false)
            else (cenv, csid, activeSome, cHasProj)
          if s.contains (e, eSid) then (s, st)
          else
            (s.insert (e, eSid),
             (e, eEnv, eSid, eSome, cInHead, eHasProj) :: st)
      match cur with
      | .proj tyName idx structExpr =>
        let (seen', stack') :=
          pushChild structExpr env sid someIdxs false envHasProj seen stack
        seen := seen'; stack := stack'
        if nameUsesReservedNested tyName then
          vs := pushV "v2ReservedNestedName"
            s!"Expr.proj targets reserved _nested type {tyName}" vs
        match snap.lookup tyName with
        | some (.inductInfo iv) =>
          if iv.ctors.length != 1 then
            vs := pushV "v2ProjMultiOrZeroCtor"
              s!"Expr.proj on {tyName} with {iv.ctors.length} ctors" vs
          else if iv.isRec then
            vs := pushV "v2ProjRecursiveInductive"
              s!"Expr.proj on recursive inductive {tyName}" vs
          else if iv.numIndices != 0 then
            vs := pushV "v2ProjIndexedInductive"
              s!"Expr.proj on indexed inductive {tyName}" vs
          else
            let soleCtor := iv.ctors.head!
            match snap.lookup soleCtor with
            | some (.ctorInfo soleCv) =>
              if idx >= soleCv.numFields then
                vs := pushV "v2ProjIndexOutOfBounds"
                  s!"Expr.proj {tyName}.{idx} >= numFields {soleCv.numFields}" vs
            | _ =>
              vs := pushV "v2ProjMissingSoleCtor"
                s!"Expr.proj {tyName} sole ctor {soleCtor} missing" vs
        | _ =>
          vs := pushV "v2ProjTargetNotInductive"
            s!"Expr.proj target {tyName} is not an inductive" vs
        -- Expose the constructor head of the scrutinee through bounded
        -- closure-machine normalization (mdata / bvar / zeta / beta / delta /
        -- iota / proj).
        match whnfClosure snap structExpr env [] 512 with
        | .fuel =>
          vs := pushV "auditFuelExhausted"
            "whnfClosure exhausted fuel on projection scrutinee" vs
        | .badProj tag detail =>
          vs := pushV tag detail vs
        | .val (.const c _) cArgs =>
          if let some (tag, detail) :=
              checkProjHeadAgainstCtor snap tyName idx c cArgs.size then
            vs := pushV tag detail vs
        | .val _ _ => pure ()
      | .app f a =>
        if !inAppHead then
          let fnHead := cur.getAppFn.consumeMData
          match fnHead with
          | .lam .. =>
            let appArgs := cur.getAppArgs
            let mut argHasProj := envHasProj
            for argE in appArgs do
              if hasBVarApp && !argHasProj &&
                  (interesting.contains argE ||
                    (envHasProj && argE.hasLooseBVars)) then
                argHasProj := true
              let (s', st') :=
                pushChild argE env sid someIdxs false envHasProj seen stack
              seen := s'; stack := st'
            let mut lamCur := fnHead
            let mut bEnv := env
            let mut bSid := sid
            let mut bSome := someIdxs
            let mut argIdx := 0
            for _ in [0 : appArgs.size] do
              match lamCur.consumeMData with
              | .lam _ t b _ =>
                let (s', st') :=
                  pushChild t bEnv bSid bSome false argHasProj seen stack
                seen := s'; stack := st'
                if b.hasLooseBVar 0 then
                  bEnv := some (.mk appArgs[argIdx]! env) :: bEnv
                  bSid := nextScope; nextScope := nextScope + 1
                  bSome := 0 :: bSome.map (· + 1)
                else
                  if !bSome.isEmpty then
                    bEnv := none :: bEnv
                    bSid := nextScope; nextScope := nextScope + 1
                    bSome := bSome.map (· + 1)
                lamCur := b
                argIdx := argIdx + 1
              | _ => break
            if argIdx < appArgs.size then
              let remExpr := mkAppN lamCur (appArgs.extract argIdx appArgs.size)
              -- If the over-applied body is a `proj`-carrying helper call or
              -- a bound variable / redex returning one, probe it immediately.
              let probeOverApp := match lamCur.getAppFn.consumeMData with
                | .const c _ =>
                  projCarryingDefs.contains c || baseProjMap.contains c ||
                    hoCombinators.contains c
                | .bvar _ | .letE .. | .proj .. => true
                | _ => false
              if probeOverApp then
                match whnfClosure snap remExpr bEnv [] 256 with
                | .badProj tag detail => vs := pushV tag detail vs
                | _ => pure ()
            let (s', st') :=
              pushChild lamCur bEnv bSid bSome false argHasProj seen stack
            seen := s'; stack := st'
          | .const c _ =>
            if let some (tyName, fieldIdx, argIdx) := baseProjMap[c]? then
              let appArgs := cur.getAppArgs
              if let some scrut := appArgs[argIdx]? then
                if let some (tag, detail) :=
                    checkBaseProjScrutinee tyName fieldIdx scrut env then
                  vs := pushV tag detail vs
                if appArgs.size > argIdx + 1 &&
                    (interesting.contains scrut ||
                      (envHasProj && scrut.hasLooseBVars)) then
                  match whnfClosure snap cur env [] 128 with
                  | .badProj tag detail => vs := pushV tag detail vs
                  | _ => pure ()
            else if projCarryingDefs.contains c then
              -- Only probe when at least one argument is not a bare unbound
              -- lambda parameter (a bare unbound parameter cannot introduce
              -- a constructor mismatch absent from `c`'s own body).
              let appArgs := cur.getAppArgs
              let hasConcreteArg := appArgs.any fun argE =>
                match argE.consumeMData with
                | .bvar i =>
                  match env[i]? with
                  | some (some _) => true
                  | _ => false
                | .sort _ | .forallE .. => false
                | _ => true
              if hasConcreteArg then
                match whnfClosure snap cur env [] 128 with
                | .badProj tag detail => vs := pushV tag detail vs
                | _ => pure ()
            else if hoCombinators.contains c then
              if cur.getAppArgs.any (fun argE =>
                  interesting.contains argE ||
                    (envHasProj && argE.hasLooseBVars)) then
                match whnfClosure snap cur env [] 128 with
                | .badProj tag detail => vs := pushV tag detail vs
                | _ => pure ()
            let (s1, st1) :=
              pushChild a env sid someIdxs false envHasProj seen stack
            let (s2, st2) :=
              pushChild f env sid someIdxs true envHasProj s1 st1
            seen := s2; stack := st2
          | .bvar _ =>
            if !env.isEmpty then
              match whnfClosure snap cur env [] 256 with
              | .badProj tag detail => vs := pushV tag detail vs
              | _ => pure ()
            let (s1, st1) :=
              pushChild a env sid someIdxs false envHasProj seen stack
            let (s2, st2) :=
              pushChild f env sid someIdxs true envHasProj s1 st1
            seen := s2; stack := st2
          | .letE .. | .proj .. =>
            -- Application headed by a `let` or `proj` (e.g.
            -- `((let f := projHelper; f) (BoxB.mk n))` or
            -- `(FnWrap.mk projHelper).0 (BoxB.mk n)`): probe via `whnfClosure`.
            match whnfClosure snap cur env [] 256 with
            | .badProj tag detail => vs := pushV tag detail vs
            | _ => pure ()
            let (s1, st1) :=
              pushChild a env sid someIdxs false envHasProj seen stack
            let (s2, st2) :=
              pushChild f env sid someIdxs true envHasProj s1 st1
            seen := s2; stack := st2
          | _ =>
            let (s1, st1) :=
              pushChild a env sid someIdxs false envHasProj seen stack
            let (s2, st2) :=
              pushChild f env sid someIdxs true envHasProj s1 st1
            seen := s2; stack := st2
        else
          let (s1, st1) :=
            pushChild a env sid someIdxs false envHasProj seen stack
          let (s2, st2) :=
            pushChild f env sid someIdxs true envHasProj s1 st1
          seen := s2; stack := st2
      | .lam _ t b _ =>
        let bEnv := if someIdxs.isEmpty then [] else none :: env
        let bSid := if someIdxs.isEmpty then 0 else nextScope
        let bSome := someIdxs.map (· + 1)
        if !someIdxs.isEmpty then nextScope := nextScope + 1
        let (s1, st1) :=
          pushChild b bEnv bSid bSome false envHasProj seen stack
        let (s2, st2) :=
          pushChild t env sid someIdxs false envHasProj s1 st1
        seen := s2; stack := st2
      | .forallE _ t b _ =>
        let bEnv := if someIdxs.isEmpty then [] else none :: env
        let bSid := if someIdxs.isEmpty then 0 else nextScope
        let bSome := someIdxs.map (· + 1)
        if !someIdxs.isEmpty then nextScope := nextScope + 1
        let (s1, st1) :=
          pushChild b bEnv bSid bSome false envHasProj seen stack
        let (s2, st2) :=
          pushChild t env sid someIdxs false envHasProj s1 st1
        seen := s2; stack := st2
      | .letE _ t v b _ =>
        let (bEnv, bSid, bSome, bHasProj) :=
          if b.hasLooseBVar 0 then
            let nsid := nextScope
            (some (.mk v env) :: env, nsid, 0 :: someIdxs.map (· + 1),
              hasBVarApp &&
                (envHasProj || interesting.contains v ||
                  (envHasProj && v.hasLooseBVars)))
          else if someIdxs.isEmpty then
            ([], 0, [], false)
          else
            (none :: env, nextScope, someIdxs.map (· + 1), envHasProj)
        if b.hasLooseBVar 0 || !someIdxs.isEmpty then
          nextScope := nextScope + 1
        let (s1, st1) := pushChild b bEnv bSid bSome false bHasProj seen stack
        let (s2, st2) :=
          pushChild v env sid someIdxs false envHasProj s1 st1
        let (s3, st3) :=
          pushChild t env sid someIdxs false envHasProj s2 st2
        seen := s3; stack := st3
      | .mdata _ b =>
        let (s1, st1) :=
          pushChild b env sid someIdxs inAppHead envHasProj seen stack
        seen := s1; stack := st1
      | _ => pure ()
  if !finished then
    vs := pushV "auditFuelExhausted"
      s!"checkExprProjections exhausted fuel ({fuel})" vs
  return vs

/-- Inductive types used as *nested containers* inside `fieldTy`: constants
`C` outside the mutual block `allInds` that resolve (directly or after bounded
`whnfLite` unfolding of type aliases / beta redexes) to an inductive applied to
at least one argument mentioning a type of `allInds`. Returns `none` on fuel
exhaustion so callers fail closed. -/
def nestedContainersOf (snap : EnvSnapshot) (allInds : List Name)
    (fieldTy : Expr) (fuel : Nat := 50000) : Option NameSet := Id.run do
  let exprMentionsBlock (e : Expr) : Option Bool :=
    let direct := (e.find? fun
      | .const d _ => allInds.contains d
      | _ => false).isSome
    if direct then some true
    else
      match whnfLite snap e 64 with
      | none => none
      | some e' =>
        some (e'.find? fun
          | .const d _ => allInds.contains d
          | _ => false).isSome
  let mut seen : Std.HashSet Expr := ({} : Std.HashSet Expr).insert fieldTy
  let mut stack : List Expr := [fieldTy]
  let mut out : NameSet := {}
  let mut finished := false
  for _ in [0 : fuel] do
    match stack with
    | [] => finished := true; break
    | cur :: rest =>
      stack := rest
      let shouldNorm := cur.isApp || cur.isLet
      let candidates : List Expr :=
        if shouldNorm then
          match whnfLite snap cur 128 with
          | none => []
          | some norm => if norm == cur then [cur] else [cur, norm]
        else []
      if shouldNorm && candidates.isEmpty then
        return none
      for cand in candidates do
        if cand.isApp then
          if let .const c _ := cand.getAppFn.consumeMData then
            if !allInds.contains c then
              if let some (.inductInfo _) := snap.lookup c then
                let mut mentions := false
                for a in cand.getAppArgs do
                  match exprMentionsBlock a with
                  | none => return none
                  | some true => mentions := true; break
                  | some false => pure ()
                if mentions then
                  out := out.insert c
      match cur with
      | .app f a =>
        if let .lam .. := cur.getAppFn.consumeMData then
          let betaE := cur.getAppFn.consumeMData.beta cur.getAppArgs
          if !seen.contains betaE then seen := seen.insert betaE; stack := betaE :: stack
        if !seen.contains a then seen := seen.insert a; stack := a :: stack
        if !seen.contains f then seen := seen.insert f; stack := f :: stack
      | .lam _ t b _ | .forallE _ t b _ =>
        if !seen.contains b then seen := seen.insert b; stack := b :: stack
        if !seen.contains t then seen := seen.insert t; stack := t :: stack
      | .letE _ t v b _ =>
        let substB := b.instantiate1 v
        if !seen.contains substB then seen := seen.insert substB; stack := substB :: stack
        if !seen.contains b then seen := seen.insert b; stack := b :: stack
        if !seen.contains v then seen := seen.insert v; stack := v :: stack
        if !seen.contains t then seen := seen.insert t; stack := t :: stack
      | .mdata _ b =>
        if !seen.contains b then seen := seen.insert b; stack := b :: stack
      | .proj _ _ s =>
        if !seen.contains s then seen := seen.insert s; stack := s :: stack
      | _ => pure ()
  if !finished then return none
  return some out

/-- Analyze the weak-head reachable spine of `body` (matching `whnfClosure`):
returns `(isProjSeed, isHoCombinator, whnfCallees)`. Declarations whose weak
head is an inductive, constructor, axiom, opaque, `forallE`, or `sort` can
never evaluate a projection under `whnfClosure`, keeping `projDefs` exact and
small on large corpora while preserving unbounded call-chain precision. -/
def weakHeadProjAnalysis (snap : EnvSnapshot) (body : Expr)
    (fuel : Nat := 256) : Bool × Bool × Array Name := Id.run do
  let mut head0 := body
  for _ in [0 : 64] do
    match head0.consumeMData with
    | .lam _ _ b _ => head0 := b
    | _ => break
  let isHo := match head0.getAppFn.consumeMData with
    | .bvar _ => true
    | _ => false
  let mut isProjSeed := false
  let mut callees : Array Name := #[]
  let mut seen : Std.HashSet Expr := ({} : Std.HashSet Expr).insert head0
  let mut stack : List Expr := [head0]
  let mut finished := false
  for _ in [0 : fuel] do
    match stack with
    | [] => finished := true; break
    | cur :: rest =>
      stack := rest
      let pushE (e : Expr) (s : Std.HashSet Expr) (st : List Expr) :
          Std.HashSet Expr × List Expr :=
        if s.contains e then (s, st) else (s.insert e, e :: st)
      match cur.consumeMData with
      | .proj _ _ scrut =>
        if scrut.hasLooseBVars then isProjSeed := true
      | .letE _ _ v b _ =>
        let (s1, st1) := pushE b seen stack
        let (s2, st2) := pushE v s1 st1
        seen := s2; stack := st2
      | .lam _ _ b _ =>
        let (s1, st1) := pushE b seen stack
        seen := s1; stack := st1
      | .app .. =>
        let fn := cur.getAppFn.consumeMData
        match fn with
        | .proj _ _ scrut =>
          if scrut.hasLooseBVars then isProjSeed := true
        | .letE .. =>
          let (s1, st1) := pushE fn seen stack
          seen := s1; stack := st1
        | .lam .. =>
          if (cur.find? fun | .proj _ _ s => s.hasLooseBVars | _ => false).isSome then
            isProjSeed := true
          for c in cur.getUsedConstants do
            callees := callees.push c
        | .bvar _ =>
          for c in cur.getUsedConstants do
            callees := callees.push c
        | .const c _ =>
          match projectionFnInfo? snap c with
          | some (_, _, argIdx) =>
            let appArgs := cur.getAppArgs
            match appArgs[argIdx]? with
            | some scrut =>
              if scrut.hasLooseBVars then
                isProjSeed := true
                callees := callees.push c
            | none =>
              -- Partially applied projection function (eta-reduced wrapper):
              -- caller will supply the scrutinee argument.
              isProjSeed := true
              callees := callees.push c
          | none =>
            if isProjectionFn snap c then
              isProjSeed := true
              callees := callees.push c
            else
              match snap.lookup c with
              | some (.defnInfo _) | some (.thmInfo _) =>
                callees := callees.push c
              | some (.recInfo rv) =>
                callees := callees.push c
                let majorIdx :=
                  rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices
                if let some major := cur.getAppArgs[majorIdx]? then
                  let (s1, st1) := pushE major seen stack
                  seen := s1; stack := st1
              | _ => pure ()
        | _ => pure ()
      | .const c _ =>
        if isProjectionFn snap c then
          isProjSeed := true
          callees := callees.push c
        else
          match snap.lookup c with
          | some (.defnInfo _) | some (.thmInfo _) | some (.recInfo _) =>
            callees := callees.push c
          | _ => pure ()
      | _ => pure ()
  if !finished then
    isProjSeed := true
  return (isProjSeed, isHo, callees)

/-- Check nested inductive constructor prefixing, `_nested` namespace bans,
inductive/constructor/recursor table consistency, mutual-block `all` integrity,
cross-inductive shadowing, and `Expr.proj` integrity across `snap`. -/
def checkNestedInductiveAndProjIntegrity (snap : EnvSnapshot)
    (exprFuel : Nat := 2000000) (probeProjections : Bool := true) :
    Array ProtoViolation := Id.run do
  let mut vs : Array ProtoViolation := #[]
  let mut ctorOwners : Std.HashMap Name Name := {}
  let pushV (tag : String) (decl : Name) (detail : String)
      (arr : Array ProtoViolation) : Array ProtoViolation :=
    arr.push { vector := .v2NestedInductiveProj, tag, decl, detail }

  -- Precompute target declarations (`def`, `thm`, `rec` rules) whose weak-head
  -- spine can evaluate `Expr.proj` (or call a base-env structure projection
  -- function), closed over the reverse weak-head call graph via a worklist
  -- (order-independent, hop-unbounded). Also collect `hoCombinators` (defs
  -- whose weak head is a bound variable, e.g. `apply`/`Function.comp`) so
  -- higher-order calls passing a projection helper are probed too.
  let mut projDefs : NameSet := {}
  let mut baseProjMap : Std.HashMap Name (Name × Nat × Nat) := {}
  let mut callers : Std.HashMap Name (Array Name) := {}
  let mut work : Array Name := #[]
  let mut baseChecked : NameSet := {}
  let mut hoCombinators : NameSet := {}
  if probeProjections then
    let recordBody (owner : Name) (body : Expr) (recordHo : Bool)
        (pDefs : NameSet) (bMap : Std.HashMap Name (Name × Nat × Nat))
        (cMap : Std.HashMap Name (Array Name))
        (w : Array Name) (bChk : NameSet) (ho : NameSet) :
        NameSet × Std.HashMap Name (Name × Nat × Nat) ×
          Std.HashMap Name (Array Name) × Array Name × NameSet ×
          NameSet := Id.run do
      let mut pd := pDefs
      let mut bm := bMap
      let mut cm := cMap
      let mut wk := w
      let mut bc := bChk
      let mut hoSet := ho
      -- Index every direct structure projection function (both base-env and
      -- target-defined) in `baseProjMap` for O(1) scrutinee-only checks,
      -- while keeping multi-hop wrappers and non-simple projections in
      -- `projDefs`.
      for c in body.getUsedConstants do
        unless bc.contains c do
          bc := bc.insert c
          if let some pInfo := projectionFnInfo? snap c then
            bm := bm.insert c pInfo
          else if isProjectionFn snap c && !pd.contains c then
            pd := pd.insert c
            wk := wk.push c
      let (isSeed, isHo, whnfCallees) := weakHeadProjAnalysis snap body
      if recordHo && isHo then
        hoSet := hoSet.insert owner
      for c in whnfCallees do
        cm := cm.insert c ((cm.getD c #[]).push owner)
      if isSeed && !pd.contains owner then
        if let some pInfo := projectionFnInfo? snap owner then
          bm := bm.insert owner pInfo
        pd := pd.insert owner
        wk := wk.push owner
      return (pd, bm, cm, wk, bc, hoSet)
    for (n, ci, _) in snap.targetDecls do
      match ci with
      | .defnInfo dv =>
        let (pd, bm, cm, wk, bc, ho) :=
          recordBody n dv.value true projDefs baseProjMap callers work
            baseChecked hoCombinators
        projDefs := pd; baseProjMap := bm; callers := cm; work := wk
        baseChecked := bc; hoCombinators := ho
      | .thmInfo tv =>
        let (pd, bm, cm, wk, bc, ho) :=
          recordBody n tv.value false projDefs baseProjMap callers work
            baseChecked hoCombinators
        projDefs := pd; baseProjMap := bm; callers := cm; work := wk
        baseChecked := bc; hoCombinators := ho
      | .recInfo rv =>
        for r in rv.rules do
          let (pd, bm, cm, wk, bc, ho) :=
            recordBody n r.rhs false projDefs baseProjMap callers work
              baseChecked hoCombinators
          projDefs := pd; baseProjMap := bm; callers := cm; work := wk
          baseChecked := bc; hoCombinators := ho
      | _ => pure ()
    let mut cursor := 0
    for _ in [0 : snap.targetDecls.size + baseChecked.size + 1] do
      match work[cursor]? with
      | none => break
      | some d =>
        cursor := cursor + 1
        for caller in callers.getD d #[] do
          unless projDefs.contains caller do
            projDefs := projDefs.insert caller
            work := work.push caller
    -- Direct structure projection functions are checked via O(1) scrutinee
    -- inspection in `baseProjMap`; remove them from `projDefs` after reverse
    -- call-graph propagation so multi-hop wrappers remain in `projDefs`.
    projDefs := baseProjMap.fold (fun s k _ => s.erase k) projDefs

  for (n, ci, _) in snap.targetDecls do
    match ci with
    | .inductInfo iv =>
      if nameUsesReservedNested iv.name then
        vs := pushV "v2ReservedNestedName" iv.name
          s!"inductive uses reserved _nested namespace: {iv.name}" vs
      -- Mutual-block `all` table must include `iv.name`, have no duplicates,
      -- and agree across every sibling inductive.
      if !iv.all.contains iv.name || iv.all.eraseDups.length != iv.all.length then
        vs := pushV "v2InductAllMalformed" iv.name
          s!"inductive {iv.name} has malformed mutual block all={iv.all}" vs
      for sib in iv.all do
        match snap.lookup sib with
        | some (.inductInfo siv) =>
          if siv.all != iv.all || siv.levelParams != iv.levelParams ||
              siv.numParams != iv.numParams then
            vs := pushV "v2InductAllMalformed" iv.name
              s!"inductive {iv.name} disagrees with mutual sibling {sib}" vs
        | _ =>
          vs := pushV "v2InductAllMalformed" iv.name
            s!"inductive {iv.name} lists non-inductive {sib} in all" vs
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
        -- Always include `cv.induct` in `allInds` even if `iv.all` was forged.
        let allInds := match snap.lookup cv.induct with
          | some (.inductInfo iv) =>
            if iv.all.contains cv.induct then iv.all else cv.induct :: iv.all
          | _ => [cv.induct]
        for ty in argTys do
          match nestedContainersOf snap allInds ty with
          | none =>
            vs := pushV "auditFuelExhausted" cv.name
              "nestedContainersOf exhausted fuel" vs
          | some containers =>
            for c in containers do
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
      if rv.all.isEmpty || rv.all.eraseDups.length != rv.all.length then
        vs := pushV "v2RecRuleCtorMismatch" rv.name
          s!"recursor {rv.name} has empty or duplicate all={rv.all}" vs
      if rv.numMotives == 0 || rv.rules.length > rv.numMinors then
        vs := pushV "v2RecRuleCtorMismatch" rv.name
          s!"recursor {rv.name} has invalid numMotives={rv.numMotives} \
            or rules.length={rv.rules.length} > numMinors={rv.numMinors}" vs
      let mut anyNested := false
      for sib in rv.all do
        match snap.lookup sib with
        | some (.inductInfo siv) =>
          if siv.isNested then anyNested := true
          if siv.numParams != rv.numParams then
            vs := pushV "v2RecRuleCtorMismatch" rv.name
              s!"recursor {rv.name} numParams={rv.numParams} disagrees with \
                inductive {sib} numParams={siv.numParams}" vs
        | _ =>
          vs := pushV "v2RecRuleCtorMismatch" rv.name
            s!"recursor {rv.name} lists non-inductive {sib} in all" vs
      let isAuxRec := match rv.name with
        | .str _ last => last.startsWith "rec_"
        | _ => false
      let mut seenRuleCtors : NameSet := {}
      for r in rv.rules do
        if seenRuleCtors.contains r.ctor then
          vs := pushV "v2RecRuleCtorMismatch" rv.name
            s!"recursor {rv.name} has duplicate rule for ctor {r.ctor}" vs
        seenRuleCtors := seenRuleCtors.insert r.ctor
        if nameUsesReservedNested r.ctor then
          vs := pushV "v2ReservedNestedName" rv.name
            s!"recursor rule targets reserved _nested ctor {r.ctor}" vs
        match snap.lookup r.ctor with
        | some (.ctorInfo rcv) =>
          if rcv.numFields != r.nfields then
            vs := pushV "v2RecRuleCtorMismatch" rv.name
              s!"rule for {r.ctor} has nfields={r.nfields} but the ctor \
                has numFields={rcv.numFields}" vs
          if (!anyNested || !isAuxRec) && !rv.all.contains rcv.induct then
            vs := pushV "v2RecRuleCtorMismatch" rv.name
              s!"recursor {rv.name} rule targets foreign ctor {r.ctor} of \
                {rcv.induct} not in all={rv.all}" vs
        | _ =>
          vs := pushV "v2RecRuleCtorMismatch" rv.name
            s!"recursor rule constructor {r.ctor} is not a ctorInfo" vs
    | _ => pure ()

    -- Inspect all expressions for `Expr.proj` integrity.
    if probeProjections then
      vs := vs ++ checkExprProjections snap n ci.type exprFuel projDefs
        baseProjMap hoCombinators
      if let some v := ci.value? (allowOpaque := true) then
        vs := vs ++ checkExprProjections snap n v exprFuel projDefs
          baseProjMap hoCombinators
      if let .recInfo rv := ci then
        for r in rv.rules do
          vs := vs ++ checkExprProjections snap n r.rhs exprFuel projDefs
            baseProjMap hoCombinators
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

/-- True if `l` contains any unnormalized `Level.imax z _` or `Level.imax _ z`
anywhere, where `z` is `0` or a disguised zero (`max 0 0` or `imax u 0`). -/
def levelHasImaxZero : Level → Bool
  | .succ inner => levelHasImaxZero inner
  | .max a b => levelHasImaxZero a || levelHasImaxZero b
  | .imax a b =>
    levelIsDefinitelyZero a || levelIsDefinitelyZero b ||
      levelHasImaxZero a || levelHasImaxZero b
  | _ => false

/-- True if `l` mentions any universe parameter outside `allowed`. -/
def levelHasUndeclaredParam (allowed : List Name) : Level → Bool
  | .param p => !allowed.contains p
  | .succ inner => levelHasUndeclaredParam allowed inner
  | .max a b | .imax a b =>
    levelHasUndeclaredParam allowed a || levelHasUndeclaredParam allowed b
  | _ => false

/-- Compiled fast check: true if any `Level` inside `e` references a universe
parameter not listed in `allowed`. -/
def exprHasUndeclaredLevelParamFast (allowed : List Name) (e : Expr) : Bool :=
  (e.find? fun
    | .sort l => levelHasUndeclaredParam allowed l
    | .const _ us => us.any (levelHasUndeclaredParam allowed)
    | _ => false).isSome

/-- Purely syntactic level-parameter substitution using raw `Level` constructors
(never calling `mkLevelMax` / `mkLevelIMax` normalization, so unnormalized
`imax 0 u` and `max 0 u` remain visible after unfolding a type alias). -/
def substLevelSyntactic (sub : List (Name × Level)) : Level → Level
  | .zero => .zero
  | .succ l => .succ (substLevelSyntactic sub l)
  | .max a b => .max (substLevelSyntactic sub a) (substLevelSyntactic sub b)
  | .imax a b => .imax (substLevelSyntactic sub a) (substLevelSyntactic sub b)
  | .param p =>
    match sub.find? (fun (k, _) => k == p) with
    | some (_, v) => v
    | none => .param p
  | l => l

/-- True if `l` syntactically contains any `Level.imax` node. -/
def levelContainsAnyImax : Level → Bool
  | .succ inner => levelContainsAnyImax inner
  | .max a b => levelContainsAnyImax a || levelContainsAnyImax b
  | .imax .. => true
  | _ => false

/-- Compiled fast check: true if `e` syntactically contains any `Level.imax`. -/
def exprContainsAnyImaxFast (e : Expr) : Bool :=
  (e.find? fun
    | .sort l => levelContainsAnyImax l
    | .const _ us => us.any levelContainsAnyImax
    | _ => false).isSome

/-- Reverse BFS over a `Name → Array Name` adjacency table (fuel-bounded). -/
def reverseReachableNames (revGraph : Std.HashMap Name (Array Name))
    (seeds : Array Name) (fuel : Nat := 200000) : NameSet := Id.run do
  let mut visited : NameSet := {}
  let mut pending : List Name := []
  for s in seeds do
    unless visited.contains s do
      visited := visited.insert s
      pending := s :: pending
  for _ in [0 : fuel] do
    match pending with
    | [] => break
    | cur :: rest =>
      pending := rest
      if let some parents := revGraph[cur]? then
        for p in parents do
          unless visited.contains p do
            visited := visited.insert p
            pending := p :: pending
  return visited

/-- Compiled fast check: true if `e` syntactically contains any unnormalized
`Level.imax` with a zero argument. -/
def exprHasImaxZeroFast (e : Expr) : Bool :=
  (e.find? fun
    | .sort l => levelHasImaxZero l
    | .const _ us => us.any levelHasImaxZero
    | _ => false).isSome

/-- Check whether any `Level` occurring inside `rootExpr` (including behind
`.defnInfo` type aliases in `unfoldSet`, or `baseEnv` polymorphic sort aliases
instantiated with a zero level, using purely syntactic level substitution)
contains an unnormalized `Level.imax` with a zero argument. -/
def exprHasImaxZero (snap : EnvSnapshot) (rootExpr : Expr)
    (fuel : Nat := 50000) (unfoldSet : NameSet := {})
    (targetDefNames : NameSet := {}) : Option Bool := Id.run do
  let mut seen : Std.HashSet (Expr × List (Name × Level)) := {}
  let mut seenDefs : Std.HashSet (Name × List Level) := {}
  let mut stack : List (Expr × List (Name × Level)) := [(rootExpr, [])]
  for _ in [0 : fuel] do
    match stack with
    | [] => return some false
    | (cur, sub) :: rest =>
      stack := rest
      if seen.contains (cur, sub) then continue
      seen := seen.insert (cur, sub)
      match cur with
      | .sort l =>
        if levelHasImaxZero (substLevelSyntactic sub l) then return some true
      | .const c us =>
        let us' := us.map (substLevelSyntactic sub)
        if us'.any levelHasImaxZero then return some true
        let wantUnfold := unfoldSet.contains c ||
          (!targetDefNames.contains c && us'.any levelIsDefinitelyZero)
        if wantUnfold then
          if let some (.defnInfo dv) := snap.lookup c then
            if dv.levelParams.length == us'.length &&
                !seenDefs.contains (c, us') &&
                (unfoldSet.contains c || exprContainsAnyImaxFast dv.value) then
              seenDefs := seenDefs.insert (c, us')
              stack := (dv.value, dv.levelParams.zip us') :: stack
      | .app f a => stack := (f, sub) :: (a, sub) :: stack
      | .lam _ t b _ => stack := (t, sub) :: (b, sub) :: stack
      | .forallE _ t b _ => stack := (t, sub) :: (b, sub) :: stack
      | .letE _ t v b _ => stack := (t, sub) :: (v, sub) :: (b, sub) :: stack
      | .mdata _ b => stack := (b, sub) :: stack
      | .proj _ _ s => stack := (s, sub) :: stack
      | _ => pure ()
  return none

/-- Check every occurrence of any mutual inductive `c ∈ allInds` inside
`argType` (including behind `.defnInfo` type aliases in `unfoldSet` with
purely syntactic level substitution) has exact syntactic universe levels
`expectedUs` (total, fuel-bounded DAG walk). -/
def checkArgInductiveLevels (snap : EnvSnapshot) (declName : Name)
    (allInds : List Name) (expectedUs : List Level) (argType : Expr)
    (fuel : Nat := 50000)
    (tag : String := "v4CtorArgInductNonCanonicalLevels")
    (unfoldSet : NameSet := {}) :
    Array ProtoViolation := Id.run do
  let mut vs : Array ProtoViolation := #[]
  let mut seen : Std.HashSet (Expr × List (Name × Level)) := {}
  let mut seenDefs : Std.HashSet (Name × List Level) := {}
  let mut stack : List (Expr × List (Name × Level)) := [(argType, [])]
  let mut finished := false
  for _ in [0 : fuel] do
    match stack with
    | [] => finished := true; break
    | (cur, sub) :: rest =>
      stack := rest
      if seen.contains (cur, sub) then continue
      seen := seen.insert (cur, sub)
      match cur with
      | .const c us =>
        let us' := us.map (substLevelSyntactic sub)
        if allInds.contains c && us' != expectedUs then
          vs := vs.push {
            vector := .v4CtorReturnLevels
            tag := tag
            decl := declName
            detail := s!"inductive {c} in ctor type uses {us'}, expected \
              {expectedUs}"
          }
        else if unfoldSet.contains c then
          if let some (.defnInfo dv) := snap.lookup c then
            if dv.levelParams.length == us'.length &&
                !seenDefs.contains (c, us') then
              seenDefs := seenDefs.insert (c, us')
              stack := (dv.value, dv.levelParams.zip us') :: stack
      | .app f a => stack := (f, sub) :: (a, sub) :: stack
      | .lam _ t b _ => stack := (t, sub) :: (b, sub) :: stack
      | .forallE _ t b _ => stack := (t, sub) :: (b, sub) :: stack
      | .letE _ t v b _ => stack := (t, sub) :: (v, sub) :: (b, sub) :: stack
      | .mdata _ b => stack := (b, sub) :: stack
      | .proj _ _ s => stack := (s, sub) :: stack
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
recursive argument occurrences, undeclared/duplicate universe parameters, and
unnormalized `imax` with zero arguments in inductive parameter/index binders,
inductive sorts, and constructor argument and return types. -/
def checkCtorReturnLevels (snap : EnvSnapshot) (fuel : Nat := 50000) :
    Array ProtoViolation := Id.run do
  let mut vs : Array ProtoViolation := #[]
  let pushV (tag : String) (decl : Name) (detail : String)
      (arr : Array ProtoViolation) : Array ProtoViolation :=
    arr.push { vector := .v4CtorReturnLevels, tag, decl, detail }

  -- Build a single reverse dependency graph over target `.defnInfo`s and the
  -- exact set of target `.defnInfo`s that transitively mention any `Level.imax`
  -- so type-alias unfolding skips unrelated semantics definitions in O(1).
  let mut revGraph : Std.HashMap Name (Array Name) := {}
  let mut imaxSeeds : Array Name := #[]
  let mut targetDefNames : NameSet := {}
  for (n, ci, _) in snap.targetDecls do
    if let .defnInfo dv := ci then
      targetDefNames := targetDefNames.insert n
      if exprContainsAnyImaxFast dv.value then
        imaxSeeds := imaxSeeds.push n
      for dep in dv.value.getUsedConstants do
        let prev := revGraph[dep]?.getD #[]
        revGraph := revGraph.insert dep (prev.push n)
  let imaxUnfoldSet := reverseReachableNames revGraph imaxSeeds

  for (n, ci, _) in snap.targetDecls do
    let lps := ci.levelParams
    if lps.eraseDups.length != lps.length then
      vs := pushV "v4DuplicateLevelParams" n
        s!"declaration {n} repeats a universe parameter in {lps}" vs
    if exprHasUndeclaredLevelParamFast lps ci.type then
      vs := pushV "v4UndeclaredLevelParam" n
        s!"declaration {n} type mentions a universe param outside {lps}" vs
    if let some val := ci.value? (allowOpaque := true) then
      if exprHasUndeclaredLevelParamFast lps val then
        vs := pushV "v4UndeclaredLevelParam" n
          s!"declaration {n} value mentions a universe param outside {lps}" vs
      if exprHasImaxZeroFast val then
        vs := pushV "v4UnnormalizedImaxZero" n
          s!"declaration {n} value contains unnormalized Level.imax with 0" vs
    if exprHasImaxZeroFast ci.type then
      match ci with
      | .ctorInfo _ | .inductInfo _ => pure ()
      | _ =>
        vs := pushV "v4UnnormalizedImaxZero" n
          s!"declaration {n} type contains unnormalized Level.imax with 0" vs
    if let .recInfo rv := ci then
      for r in rv.rules do
        if exprHasUndeclaredLevelParamFast lps r.rhs then
          vs := pushV "v4UndeclaredLevelParam" n
            s!"recursor {n} rule for {r.ctor} mentions a universe param \
              outside {lps}" vs
        if exprHasImaxZeroFast r.rhs then
          vs := pushV "v4UnnormalizedImaxZero" n
            s!"recursor {n} rule for {r.ctor} contains unnormalized \
              Level.imax with 0" vs
    match ci with
    | .ctorInfo cv =>
      let expectedUs := cv.levelParams.map Level.param
      let allInds := match snap.lookup cv.induct with
        | some (.inductInfo iv) =>
          if iv.all.contains cv.induct then iv.all else cv.induct :: iv.all
        | _ => [cv.induct]
      let blockUnfoldSet := reverseReachableNames revGraph allInds.toArray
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
          vs := vs ++ checkArgInductiveLevels snap cv.name allInds expectedUs
            ty fuel (unfoldSet := blockUnfoldSet)
          match exprHasImaxZero snap ty fuel (unfoldSet := imaxUnfoldSet)
              (targetDefNames := targetDefNames) with
          | none =>
            vs := pushV "auditFuelExhausted" cv.name
              "exprHasImaxZero exhausted fuel on ctor arg type" vs
          | some true =>
            vs := pushV "v4UnnormalizedImaxZero" cv.name
              "ctor argument type contains unnormalized Level.imax with 0" vs
          | some false => pure ()
        match peelAppSpine retExpr with
        | none =>
          vs := pushV "auditFuelExhausted" cv.name
            "peelAppSpine exhausted fuel on ctor return type" vs
        | some (headFn, retArgs) =>
          -- Occurrences of the block inside return-type arguments (params
          -- and indices) must use the canonical level list as well.
          for ra in retArgs do
            vs := vs ++ checkArgInductiveLevels snap cv.name allInds expectedUs
              ra fuel (tag := "v4CtorReturnArgInductNonCanonicalLevels")
              (unfoldSet := blockUnfoldSet)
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
        match exprHasImaxZero snap retExpr fuel (unfoldSet := imaxUnfoldSet)
            (targetDefNames := targetDefNames) with
        | none =>
          vs := pushV "auditFuelExhausted" cv.name
            "exprHasImaxZero exhausted fuel on ctor return type" vs
        | some true =>
          vs := pushV "v4UnnormalizedImaxZero" cv.name
            "ctor return type contains unnormalized Level.imax with 0" vs
        | some false => pure ()
    | .inductInfo iv =>
      if !iv.all.contains iv.name then
        vs := pushV "v4InductAllMissingSelf" iv.name
          s!"inductive {iv.name} omits itself from all={iv.all}" vs
      match peelForallTelescope iv.type (iv.numParams + iv.numIndices) with
      | none =>
        vs := pushV "auditFuelExhausted" iv.name
          "peelForallTelescope exhausted fuel on inductive" vs
      | some (.error msg) =>
        vs := pushV "v4InductTelescopeShort" iv.name msg vs
      | some (.ok (paramTys, sortExpr)) =>
        for pty in paramTys do
          match exprHasImaxZero snap pty fuel (unfoldSet := imaxUnfoldSet)
              (targetDefNames := targetDefNames) with
          | none =>
            vs := pushV "auditFuelExhausted" iv.name
              "exprHasImaxZero exhausted fuel on inductive param/index type" vs
          | some true =>
            vs := pushV "v4UnnormalizedImaxZero" iv.name
              "inductive binder type contains unnormalized Level.imax with 0" vs
          | some false => pure ()
        match peelMData sortExpr with
        | none =>
          vs := pushV "auditFuelExhausted" iv.name
            "peelMData exhausted fuel on inductive sort" vs
        | some (.sort lvl) =>
          if levelHasImaxZero lvl then
            vs := pushV "v4InductSortUnnormalizedImaxZero" iv.name
              s!"inductive sort {lvl} contains unnormalized Level.imax with 0" vs
        | _ =>
          vs := pushV "v4InductNotSort" iv.name
            "inductive type does not end in a Sort" vs
    | _ => pure ()
  return vs

/-! ## V5: Canonical Literal Validators (Lean Prototype) -/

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
    if c.toNat == 0x0085 || c.toNat == 0x2028 || c.toNat == 0x2029 then
      return .error s!"v5RawUnicodeLineSeparator at offset {i}"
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
        let lhsKind := stx[0].getKind
        if lhsKind == ``Parser.Command.namespace ||
            lhsKind == ``Parser.Command.section then
          match collectFromCommand modName stx[0] stack acc k with
          | none => none
          | some (.error msg) => some (.error msg)
          | some (.ok (tempStack, acc1)) =>
            match collectFromCommand modName stx[2] tempStack acc1 k with
            | none => none
            | some (.error msg) => some (.error msg)
            | some (.ok (_, acc2)) => some (.ok (stack, acc2))
        else
          let acc1 :=
            if isConstantFreeCommandKind lhsKind then acc
            else { acc with opaqueCommands := acc.opaqueCommands.push lhsKind }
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
  k == "def" || k == "abbrev" || k == "theorem" || k == "opaque" ||
    k == "letRec" || k == "instance"

/-- Authored spec declarations split into those resolved against the
environment snapshot and those the snapshot cannot account for. -/
structure ResolvedSpecDefs where
  resolved : Array (UserDeclEntry × Name × ConstantInfo) := #[]
  unresolved : Array UserDeclEntry := #[]

/-- Resolve AST-parsed user spec declarations against an environment snapshot
(exact name or matching private name). Genuine compiler-generated auxiliaries
(`MyInd.noConfusion`, `MyInd.ctorIdx`, etc.) are never in `userDecls` as
authored defs, so they are excluded with 0 false positives while authored
spoofs like `Spoof.noConfusion` are always resolved. Local `where`/`let rec`
helpers are resolved against private mangled names first so a same-named
public declaration cannot shadow a vacuous local helper. Authored declarations
that cannot be resolved are returned separately so the audit fails closed. -/
def resolveAuthoredSpecDefs (snap : EnvSnapshot)
    (userDecls : Array UserDeclEntry) : ResolvedSpecDefs := Id.run do
  -- Index `snap.targetDecls` only (never fall back to `baseEnv` via
  -- `snap.lookup`), so an authored declaration missing from the target
  -- module cannot silently resolve against a same-named base constant.
  let mut targetMap : Std.HashMap Name ConstantInfo := {}
  for (n, ci, _) in snap.targetDecls do
    targetMap := targetMap.insert n ci
  let mut out : ResolvedSpecDefs := {}
  for ud in userDecls do
    if !isAuthoredSpecDefKind ud.kind then continue
    let mut matched := false
    if ud.isPrivate || ud.isLocalHelper then
      for (n, ci, _) in snap.targetDecls do
        if isPrivateName n && privateToUserName n == ud.name then
          out := { out with resolved := out.resolved.push (ud, n, ci) }
          matched := true
    if !matched && !ud.isPrivate then
      if let some ci := targetMap[ud.name]? then
        out := { out with resolved := out.resolved.push (ud, ud.name, ci) }
        matched := true
    if !matched then
      -- Fallback for any non-local private mangling.
      for (n, ci, _) in snap.targetDecls do
        if isPrivateName n && privateToUserName n == ud.name then
          out := { out with resolved := out.resolved.push (ud, n, ci) }
          matched := true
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
parameter, or inside the condition/discriminant of an `ite`/`dite`/`cond`
whose branches are identical does not count. Structural recursion on `e`
(total, no fuel); expects `.mdata`-free input (`stripMData`). -/
def bvarEssentiallyUsed : Expr → Nat → Bool
  | .bvar i, idx => i == idx
  | .app (.lam _ t b _) a, idx =>
    bvarEssentiallyUsed t idx || bvarEssentiallyUsed b (idx + 1) ||
      (bvarEssentiallyUsed b 0 && bvarEssentiallyUsed a idx)
  | .app (.app (.app (.app (.app (.const ``ite _) α) c) inst) t) e, idx =>
    if t == e then bvarEssentiallyUsed α idx || bvarEssentiallyUsed t idx
    else bvarEssentiallyUsed α idx || bvarEssentiallyUsed c idx ||
      bvarEssentiallyUsed inst idx || bvarEssentiallyUsed t idx ||
      bvarEssentiallyUsed e idx
  | .app (.app (.app (.app (.const ``cond _) α) c) t) e, idx =>
    if t == e then bvarEssentiallyUsed α idx || bvarEssentiallyUsed t idx
    else bvarEssentiallyUsed α idx || bvarEssentiallyUsed c idx ||
      bvarEssentiallyUsed t idx || bvarEssentiallyUsed e idx
  | .app (.app (.app (.app (.app (.const ``dite _) α) c) inst)
      (.lam _ bt tb _)) (.lam _ et eb _), idx =>
    if !bvarEssentiallyUsed tb 0 && !bvarEssentiallyUsed eb 0 && tb == eb then
      bvarEssentiallyUsed α idx || bvarEssentiallyUsed tb (idx + 1)
    else bvarEssentiallyUsed α idx || bvarEssentiallyUsed c idx ||
      bvarEssentiallyUsed inst idx || bvarEssentiallyUsed bt idx ||
      bvarEssentiallyUsed tb (idx + 1) || bvarEssentiallyUsed et idx ||
      bvarEssentiallyUsed eb (idx + 1)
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

/-- Peel exactly `count` leading `.lam` binders whose bound variables are not
essentially used in the body (ignoring dependencies solely between the stripped
binders' own types, such as `Eq.rec`'s `fun x (h : a = x) => Prop` or
`Subtype`'s `fun val (_ : P val) => True`), preserving any remaining
return-value lambdas so over-applied eliminators can beta-reduce trailing
arguments. -/
def stripExactUnusedLams (e : Expr) (count : Nat) : Option Expr :=
  let rec peel (cur : Expr) : Nat → Option Expr
    | 0 => some cur
    | r + 1 =>
      match cur with
      | .lam _ _ b _ => peel b r
      | _ => none
  match peel e count with
  | none => none
  | some body =>
    let anyUsed := (List.range count).any (fun i => bvarEssentiallyUsed body i)
    if anyUsed then none
    else
      let rec lower (cur : Expr) : Nat → Expr
        | 0 => cur
        | r + 1 => lower (cur.instantiate1 (.const ``Unit.unit [])) r
      some (lower body count)

/-- Count leading `.forallE` binders (looking through `.mdata`). -/
def countLeadingForalls (e : Expr) (fuel : Nat := 64) : Option Nat :=
  let rec go (cur : Expr) (acc : Nat) : Nat → Option Nat
    | 0 => none
    | k + 1 =>
      match cur with
      | .mdata _ inner => go inner acc k
      | .forallE _ _ b _ => go b (acc + 1) k
      | _ => some acc
  go e 0 fuel

/-- Recognize a constructor application (including natural literals `0` ->
`Nat.zero` and `n + 1` -> `Nat.succ n`) for iota reduction in
`reduceForVacuity`. -/
def asCtorApp? (snap : EnvSnapshot) (e : Expr) : Option (Name × Array Expr) :=
  match e with
  | .lit (.natVal 0) => some (``Nat.zero, #[])
  | .lit (.natVal (n + 1)) => some (``Nat.succ, #[.lit (.natVal n)])
  | _ =>
    match e.getAppFn.consumeMData with
    | .const c _ =>
      match snap.lookup c with
      | some (.ctorInfo _) => some (c, e.getAppArgs)
      | _ => none
    | _ => none

/-- Recursor-like eliminator applications that `reduceForVacuity` may reduce
(via iota reduction on a constructor major premise) or collapse (when motives
are constant and all minor premises reduce to one field-independent body). -/
structure ElimLayout where
  indName : Name
  suf : String
  motives : Array (Nat × Nat)
  minors : Array (Nat × Nat)
  majorIdx : Nat
  prefixLen : Nat
  arity : Nat

/-- Argument layout of `c` if it is `I.rec`, `I.recOn`, or `I.casesOn` for an
inductive `I` whose recursor is in `snap`. `rec` takes params, motives,
minors, indices, major; `recOn` and `casesOn` (single-motive only) take
params, motive, indices, major, minors (`casesOn` has one minor per
constructor, `recOn` the recursor's minors). -/
def elimLayout? (snap : EnvSnapshot) (c : Name) : Option ElimLayout := do
  let .str indName suf := c | none
  guard (suf == "rec" || suf == "recOn" || suf == "casesOn")
  let .recInfo rv ← snap.lookup (indName.str "rec") | none
  let p := rv.numParams
  let m := rv.numMotives
  let q := rv.numIndices
  let some (.ok (recBinders, _)) :=
    peelForallTelescope rv.type (p + m + rv.numMinors) | none
  let mut motiveEntries : Array (Nat × Nat) := #[]
  for j in [0 : m] do
    let mArity ← countLeadingForalls recBinders[p + j]!
    motiveEntries := motiveEntries.push (p + j, mArity)
  if suf == "rec" then
    let mut minorEntries : Array (Nat × Nat) := #[]
    for j in [0 : rv.numMinors] do
      let arity ← countLeadingForalls recBinders[p + m + j]!
      minorEntries := minorEntries.push (p + m + j, arity)
    return {
      indName
      suf
      motives := motiveEntries
      minors := minorEntries
      majorIdx := p + m + rv.numMinors + q
      prefixLen := p + m + rv.numMinors
      arity := p + m + rv.numMinors + q + 1
    }
  guard (m == 1)
  let mArity := motiveEntries[0]!.2
  if suf == "recOn" then
    let mut minorEntries : Array (Nat × Nat) := #[]
    for j in [0 : rv.numMinors] do
      let arity ← countLeadingForalls recBinders[p + 1 + j]!
      minorEntries := minorEntries.push (p + 1 + q + 1 + j, arity)
    return {
      indName
      suf
      motives := #[(p, mArity)]
      minors := minorEntries
      majorIdx := p + 1 + q
      prefixLen := p + 1
      arity := p + 1 + q + 1 + rv.numMinors
    }
  else
    let some (.inductInfo iv) := snap.lookup indName | none
    let mut minorEntries : Array (Nat × Nat) := #[]
    let mut idx := 0
    for ctorName in iv.ctors do
      let some (.ctorInfo cv) := snap.lookup ctorName | none
      minorEntries := minorEntries.push (p + 1 + q + 1 + idx, cv.numFields)
      idx := idx + 1
    return {
      indName
      suf
      motives := #[(p, mArity)]
      minors := minorEntries
      majorIdx := p + 1 + q
      prefixLen := p + 1
      arity := p + 1 + q + 1 + iv.ctors.length
    }

/-- True if `c` is a compiler-generated inductive auxiliary that should not be
blindly unfolded as a general library definition (`casesOn`/`recOn` have
dedicated rules in `elimLayout?`, and `noConfusion`/`ctorIdx` are large
generated auxiliaries). -/
def isCompilerAuxDefName (c : Name) : Bool :=
  match c with
  | .str _ last =>
    last == "casesOn" || last == "recOn" || last == "noConfusion" ||
      last == "noConfusionType" || last == "below" || last == "ibelow" ||
      last == "brecOn" || last == "binductionOn" || last == "ctorIdx" ||
      last == "toCtorIdx"
  | _ => false

/-- True if `c` is a structural-recursion combinator (`brecOn`, `brecOn.go`,
`binductionOn`, `binductionOn.go`, `below`, `ibelow`) that may be unfolded
when applied to a known constructor argument. -/
def isBrecAuxName (c : Name) : Bool :=
  match c with
  | .str _ "brecOn" | .str _ "binductionOn"
  | .str _ "below" | .str _ "ibelow" => true
  | .str (.str _ "brecOn") "go" | .str (.str _ "binductionOn") "go" => true
  | _ => false

/-- True if `c` is a safe, non-opaque, non-auxiliary definition whose value is
not recursive: it mentions neither `c` itself nor a recursion combinator
(`WellFounded.fix`, `._unary` wrappers, a structural `brecOn` / `binductionOn`,
or the `partial_fixpoint` combinator `Lean.Order.fix`). -/
def isNonRecursiveDef (snap : EnvSnapshot) (c : Name) : Bool :=
  !isCompilerAuxDefName c &&
    match snap.lookup c with
    | some (.defnInfo dv) =>
      dv.hints != .opaque && dv.safety == .safe &&
        !(dv.value.getUsedConstants.any fun d =>
          d == c || d == ``WellFounded.fix || d == `Lean.Order.fix ||
            match d with
            | .str _ last =>
              last == "brecOn" || last == "binductionOn" || last == "_unary"
            | _ => false)
    | _ => false

/-- True if `c` is a structurally recursive definition (`brecOn`/`binductionOn`
or a definition whose body uses them) that can safely unfold on known
constructor arguments (e.g. `List.foldr`/`List.foldl`/`List.map` on `[x]`). -/
def isStructuralRecDef (snap : EnvSnapshot) (c : Name) : Bool :=
  isBrecAuxName c ||
    (!isCompilerAuxDefName c &&
      match snap.lookup c with
      | some (.defnInfo dv) =>
        dv.hints != .opaque && dv.safety == .safe &&
          dv.value.getUsedConstants.any fun d =>
            match d with
            | .str _ last => last == "brecOn" || last == "binductionOn"
            | _ => false
      | _ => false)

/-- Heads that `reduceForVacuity` simplifies with dedicated rules (branch
collapse and identity transports) and must therefore not unfold first. -/
def vacuityRuleHeads : List Name :=
  [``ite, ``dite, ``cond, ``Eq.mp, ``Eq.mpr, ``cast]

/-- Simplify an authored spec body so that vacuous uses of a binder disappear
before the unused-binder check: beta and zeta reduction (including inlining
`let` values into bodies so projections/applications simplify), projections of
constructor applications, known-decidable and identical-branch `ite`/`dite`/
`cond` (including over-applied calls), general iota reduction on known
constructor major premises (including natural literals), eliminators
(`rec`/`recOn`/`casesOn`, including over-applied calls) whose motives are
constant and whose minor premises all reduce to one field-independent body,
identity equality transports (`Eq.mp`/`Eq.mpr`/`cast` on identical endpoints
and `Eq.ndrec`/`Eq.recOn`/`Eq.subst`), vacuous propositions (`P → True`,
`False → P`, non-dependent `P → P`, `True ∨ P` / `P ∨ True`, `False ∧ P` /
`P ∧ False`, `Exists False _`, and `P ↔ P`), core combinators and target
definitions, plus bounded unfolding (`libUnfoldBudget`) of external
non-recursive library definitions and constructor-applied structurally
recursive definitions (`List.foldr`/`List.foldl`/`List.map`). Separating
`libUnfoldBudget` from AST `fuel` prevents deep stdlib internals (such as
`String.length`) from tripping `auditFuelExhausted`. Total and fuel-bounded
(`none` on AST fuel exhaustion; callers fail closed). -/
def reduceForVacuity (snap : EnvSnapshot) (targetNames : NameSet)
    (e : Expr) (fuel : Nat := 128) (libUnfoldBudget : Nat := 24) :
    Option Expr :=
  let isCoreUnfold (c : Name) : Bool :=
    c == ``Function.const || c == ``id || c == ``Function.comp ||
      c == ``flip || c == ``letFun || c == ``Function.uncurry ||
      c == ``Option.getD || c == ``Sum.elim || c == ``Prod.swap ||
      c == ``Decidable.byCases || c == ``instDecidableTrue ||
      c == ``instDecidableFalse || c == ``instOfNatNat ||
      c == ``Eq.ndrec || c == ``Eq.recOn || c == ``Eq.subst ||
      c == ``Not ||
      targetNames.contains c || isProjectionFn snap c ||
      (match snap.lookup c with
       | some (.defnInfo dv) => dv.hints == .abbrev
       | _ => false) ||
      match c with
      | .str _ last => last.startsWith "match_"
      | _ => false
  let unfoldDef? (c : Name) (us : List Level) : Option Expr :=
    match snap.lookup c with
    | some (.defnInfo dv) =>
      if dv.levelParams.length == us.length then
        some (if dv.levelParams.isEmpty then dv.value
          else dv.value.instantiateLevelParams dv.levelParams us)
      else none
    | _ => none
  -- Thread `libBudget` as a *total* across-tree unfold counter (`StateT Nat
  -- Option Expr`), preventing exponential blowup on deep stdlib bodies such
  -- as `String.length` / `Option.get.match_1`.
  let tryConsumeLib : StateT Nat Option Bool := do
    let rem ← get
    if rem > 0 then
      set (rem - 1)
      return true
    else
      return false
  let rec go (cur : Expr) : Nat → StateT Nat Option Expr
    | 0 => fun _ => none
    | k + 1 =>
      match cur with
      | .mdata _ inner => go inner k
      | .letE _ _ v b _ => do
        if !bvarEssentiallyUsed b 0 then
          go (b.instantiate1 (.const ``Unit.unit [])) k
        else
          let v' ← go v k
          go (b.instantiate1 v') k
      | .const c us => do
        if isCoreUnfold c then
          match unfoldDef? c us with
          | some body => go body k
          | none => pure cur
        else if !vacuityRuleHeads.contains c && isNonRecursiveDef snap c then
          if ← tryConsumeLib then
            match unfoldDef? c us with
            | some body => go body k
            | none => pure cur
          else pure cur
        else pure cur
      | .proj s i inner => do
        let inner' ← go inner k
        match inner'.getAppFn with
        | .const c _ =>
          match snap.lookup c with
          | some (.ctorInfo cv) =>
            if cv.induct == s then
              match inner'.getAppArgs[cv.numParams + i]? with
              | some field => go field k
              | none => return .proj s i inner'
            else return .proj s i inner'
          | _ => return .proj s i inner'
        | _ => return .proj s i inner'
      | .app .. => do
        let fn := cur.getAppFn.consumeMData
        let rawArgs := cur.getAppArgs
        match fn with
        | .lam .. => go (fn.beta rawArgs) k
        | .letE _ _ v b _ => go (mkAppN (b.instantiate1 v) rawArgs) k
        | .const c us =>
          if isCoreUnfold c then
            match unfoldDef? c us with
            | some body => go (mkAppN body rawArgs) k
            | none => pure cur
          else if !vacuityRuleHeads.contains c && isNonRecursiveDef snap c &&
              (← tryConsumeLib) then
            match unfoldDef? c us with
            | some body => go (mkAppN body rawArgs) k
            | none => pure cur
          else
            let mut normArgs : Array Expr := #[]
            for a in rawArgs do
              let a' ← go a k
              normArgs := normArgs.push a'
            let applyTrailing (res : Expr) (consumed : Nat) :
                StateT Nat Option Expr :=
              if normArgs.size == consumed then pure res
              else
                go (mkAppN res (normArgs.extract consumed normArgs.size)) k
            -- Collapse vacuous `Or` with `True` (`True ∨ P` / `P ∨ True`).
            if c == ``Or && normArgs.size == 2 then
              if normArgs[0]! == .const ``True [] ||
                  normArgs[1]! == .const ``True [] then
                return .const ``True []
            -- Collapse vacuous `And` with `False` (`False ∧ P` / `P ∧ False`).
            if c == ``And && normArgs.size == 2 then
              if normArgs[0]! == .const ``False [] ||
                  normArgs[1]! == .const ``False [] then
                return .const ``False []
            -- Collapse vacuous `Exists` over an empty `False` domain.
            if c == ``Exists && normArgs.size == 2 then
              if normArgs[0]! == .const ``False [] then
                return .const ``False []
            -- Collapse tautological `P ↔ P`.
            if c == ``Iff && normArgs.size == 2 then
              if normArgs[0]! == normArgs[1]! then
                return .const ``True []
            -- Collapse identity equality transports (`Eq.mp`/`Eq.mpr`/`cast`)
            -- whose reduced endpoint types are identical.
            if (c == ``Eq.mp || c == ``Eq.mpr || c == ``cast) &&
                normArgs.size >= 4 && normArgs[0]! == normArgs[1]! then
              return ← applyTrailing normArgs[3]! 4
            -- Collapse known-decidable or identical-branch `ite`/`cond`/`dite`
            -- (including over-applied calls).
            if c == ``ite && normArgs.size >= 5 then
              if normArgs[3]! == normArgs[4]! then
                return ← applyTrailing normArgs[3]! 5
              match normArgs[2]!.getAppFn.consumeMData with
              | .const ``Decidable.isTrue _ =>
                return ← applyTrailing normArgs[3]! 5
              | .const ``Decidable.isFalse _ =>
                return ← applyTrailing normArgs[4]! 5
              | _ => pure ()
            if c == ``cond && normArgs.size >= 4 then
              if normArgs[1]! == .const ``Bool.true [] then
                return ← applyTrailing normArgs[2]! 4
              if normArgs[1]! == .const ``Bool.false [] then
                return ← applyTrailing normArgs[3]! 4
              if normArgs[2]! == normArgs[3]! then
                return ← applyTrailing normArgs[2]! 4
            if c == ``dite && normArgs.size >= 5 then
              match normArgs[2]!.getAppFn.consumeMData with
              | .const ``Decidable.isTrue _ =>
                if let some h := normArgs[2]!.getAppArgs[1]? then
                  return ← go (mkAppN normArgs[3]!
                    (#[h] ++ normArgs.extract 5 normArgs.size)) k
              | .const ``Decidable.isFalse _ =>
                if let some h := normArgs[2]!.getAppArgs[1]? then
                  return ← go (mkAppN normArgs[4]!
                    (#[h] ++ normArgs.extract 5 normArgs.size)) k
              | _ => pure ()
              match normArgs[3]!, normArgs[4]! with
              | .lam _ _ tb _, .lam _ _ eb _ =>
                if !bvarEssentiallyUsed tb 0 && !bvarEssentiallyUsed eb 0 &&
                    tb == eb then
                  return ← applyTrailing
                    (tb.instantiate1 (.const ``Unit.unit [])) 5
              | _, _ => pure ()
            -- Eliminators (`rec`/`recOn`/`casesOn`): first perform general
            -- iota reduction when the major premise is a known constructor,
            -- then collapse if all motives are constant and all minor
            -- premises reduce to one field- and IH-independent body.
            if let some lay := elimLayout? snap c then
              if normArgs.size >= lay.arity && !lay.minors.isEmpty then
                if let some (ctorName, ctorArgs) :=
                    asCtorApp? snap normArgs[lay.majorIdx]! then
                  if lay.suf == "casesOn" then
                    if let some (.ctorInfo cv) := snap.lookup ctorName then
                      if cv.induct == lay.indName &&
                          ctorArgs.size == cv.numParams + cv.numFields then
                        if let some (mIdx, _) := lay.minors[cv.cidx]? then
                          let fieldArgs :=
                            ctorArgs.extract cv.numParams ctorArgs.size
                          let trailing :=
                            normArgs.extract lay.arity normArgs.size
                          return ← go (mkAppN normArgs[mIdx]!
                            (fieldArgs ++ trailing)) k
                  else if lay.suf == "rec" then
                    if let some (.recInfo rv) := snap.lookup c then
                      if rv.levelParams.length == us.length then
                        match rv.rules.find? (·.ctor == ctorName),
                            snap.lookup ctorName with
                        | some rule, some (.ctorInfo cv) =>
                          if ctorArgs.size == cv.numParams + rule.nfields then
                            let rhs :=
                              if rv.levelParams.isEmpty then rule.rhs
                              else rule.rhs.instantiateLevelParams
                                rv.levelParams us
                            let allArgs := normArgs.extract 0 lay.prefixLen ++
                              ctorArgs.extract cv.numParams ctorArgs.size ++
                              normArgs.extract (lay.majorIdx + 1) normArgs.size
                            return ← go (mkAppN rhs allArgs) k
                        | _, _ => pure ()
                  else if lay.suf == "recOn" then
                    if let some body := unfoldDef? c us then
                      return ← go (mkAppN body normArgs) k
                let mut motivesConst := true
                for (mi, mArity) in lay.motives do
                  if (stripExactUnusedLams normArgs[mi]! mArity).isNone then
                    motivesConst := false
                if motivesConst then
                  let (m0, a0) := lay.minors[0]!
                  if let some common := stripExactUnusedLams normArgs[m0]! a0 then
                    let mut allSame := true
                    for (mi, ai) in lay.minors do
                      if stripExactUnusedLams normArgs[mi]! ai != some common then
                        allSame := false
                    if allSame then
                      return ← applyTrailing common lay.arity
            -- Constructor-guided structural-recursion unfolding (e.g.
            -- `List.foldr` / `List.foldl` / `List.map` applied to `[x]`).
            if isStructuralRecDef snap c &&
                normArgs.any (fun a => (asCtorApp? snap a).isSome) &&
                (← tryConsumeLib) then
              if let some body := unfoldDef? c us then
                return ← go (mkAppN body normArgs) k
            return mkAppN fn normArgs
        | _ => do
          let fn' ← go fn k
          let mut normArgs : Array Expr := #[]
          for a in rawArgs do
            let a' ← go a k
            normArgs := normArgs.push a'
          match fn' with
          | .lam .. => go (fn'.beta normArgs) k
          | _ => return mkAppN fn' normArgs
      | .lam n t b bi => do
        let t' ← go t k
        let b' ← go b k
        return .lam n t' b' bi
      | .forallE n t b bi => do
        let t' ← go t k
        let b' ← go b k
        -- `P → True`, `False → P`, and non-dependent `P → P` are
        -- unconditionally provable.
        if b' == .const ``True [] || t' == .const ``False [] ||
            (!b'.hasLooseBVar 0 &&
              b'.instantiate1 (.const ``Unit.unit []) == t') then
          return .const ``True []
        return .forallE n t' b' bi
      | _ => pure cur
  (go (stripMData e) fuel).run' libUnfoldBudget

/-- Names of the non-instance binders of a telescope that are not essentially
used, after `reduceForVacuity`, in the body or in the type of any later
binder (dependent arguments such as `(n : Nat) (v : Fin n)` count as uses).
`binders[i]` holds the name, binder info, and type of binder `i`, whose type
lives under binders `0 .. i-1`; in `body`, binder `i` is loose `bvar (n-1-i)`.
Instance-implicit binders carry no data a spec could ignore and are skipped.
`none` on fuel exhaustion. -/
def unusedTelescopeBinders (snap : EnvSnapshot) (targetNames : NameSet)
    (binders : Array (Name × BinderInfo × Expr)) (body : Expr) :
    Option (Array Name) := do
  let normBody ← reduceForVacuity snap targetNames body
  let mut normTys : Array Expr := #[]
  for (_, _, t) in binders do
    normTys := normTys.push (← reduceForVacuity snap targetNames t)
  let n := binders.size
  let mut unused : Array Name := #[]
  for h : i in [0 : n] do
    let (bName, bi, _) := binders[i]
    if bi != .instImplicit then
      let mut used := bvarEssentiallyUsed normBody (n - 1 - i)
      for j in [i + 1 : n] do
        if !used then
          if let some tj := normTys[j]? then
            if bvarEssentiallyUsed tj (j - 1 - i) then
              used := true
      if !used then
        unused := unused.push bName
  return unused

/-- Split `e` into its leading binders (`.lam` if `lam`, else `.forallE`) and
the remaining body, looking through `.mdata`, zeta-reducing leading `.letE`,
and unfolding `abbrev` / target type aliases when peeling type binders so
point-free definitions typed via an alias cannot hide parameters. -/
def peelBinders (snap : EnvSnapshot) (targetNames : NameSet) (lam : Bool)
    (e : Expr) (fuel : Nat := 1024) :
    Option (Array (Name × BinderInfo × Expr) × Expr) :=
  let canUnfoldHead (c : Name) : Bool :=
    targetNames.contains c ||
      match snap.lookup c with
      | some (.defnInfo dv) => dv.hints == .abbrev
      | _ => false
  let rec go (cur : Expr) (acc : Array (Name × BinderInfo × Expr)) :
      Nat → Option (Array (Name × BinderInfo × Expr) × Expr)
    | 0 => none
    | k + 1 =>
      match cur, lam with
      | .mdata _ inner, _ => go inner acc k
      | .letE _ _ v b _, _ => go (b.instantiate1 v) acc k
      | .lam n t b bi, true => go b (acc.push (n, bi, t)) k
      | .forallE n t b bi, false => go b (acc.push (n, bi, t)) k
      | .const c us, false =>
        if canUnfoldHead c then
          match snap.lookup c with
          | some (.defnInfo dv) =>
            if dv.levelParams.length == us.length then
              go (dv.value.instantiateLevelParams dv.levelParams us) acc k
            else some (acc, cur)
          | _ => some (acc, cur)
        else some (acc, cur)
      | .app .., false =>
        match cur.getAppFn.consumeMData with
        | .lam .. => go (cur.getAppFn.consumeMData.beta cur.getAppArgs) acc k
        | .const c us =>
          if canUnfoldHead c then
            match snap.lookup c with
            | some (.defnInfo dv) =>
              if dv.levelParams.length == us.length then
                let unfolded := dv.value.instantiateLevelParams dv.levelParams us
                go (mkAppN unfolded cur.getAppArgs) acc k
              else some (acc, cur)
            | _ => some (acc, cur)
          else some (acc, cur)
        | _ => some (acc, cur)
      | .app .., true =>
        match cur.getAppFn.consumeMData with
        | .lam .. => go (cur.getAppFn.consumeMData.beta cur.getAppArgs) acc k
        | _ => some (acc, cur)
      | other, _ => some (acc, other)
  go e #[] fuel

/-- Collect unused binder names of an authored spec declaration. Definitions
and opaques are checked on their value, eta-expanded against the leading
binders of their type so point-free bodies such as `Function.const Nat True`
cannot hide a binder; theorems are checked on their statement. Both paths
run the same `reduceForVacuity` simplification, so a combinator or
eliminator that hides a binder in a definition hides nothing in a theorem
statement either. Total and fuel-bounded (`none` on fuel exhaustion). -/
def collectUnusedBindersExpr (snap : EnvSnapshot) (targetNames : NameSet)
    (ci : ConstantInfo) (fuel : Nat := 1024) :
    Option (Array Name) :=
  let checkValueBinders (ty val : Expr) : Option (Array Name) := do
    let (tyBinders, _) ← peelBinders snap targetNames false ty fuel
    let (lamBinders, rawBody) ← peelBinders snap targetNames true val fuel
    let (allBinders, body) :=
      if lamBinders.size < tyBinders.size then
        let extra := tyBinders.extract lamBinders.size tyBinders.size
        let k := extra.size
        let args := Array.ofFn (n := k) fun i => Expr.bvar (k - 1 - i.1)
        (lamBinders ++ extra, mkAppN (rawBody.liftLooseBVars 0 k) args)
      else
        (lamBinders, rawBody)
    unusedTelescopeBinders snap targetNames allBinders body
  match ci with
  | .defnInfo dv => checkValueBinders dv.type dv.value
  | .opaqueInfo ov => checkValueBinders ov.type ov.value
  | .thmInfo tv => do
    let (binders, body) ← peelBinders snap targetNames false tv.type fuel
    unusedTelescopeBinders snap targetNames binders body
  | _ => some #[]

/-- True if environment declaration `u` (unmangled, macro-erased) is a
legitimate compiler-generated auxiliary directly owned by authored declaration
`ud`. Prevents an unrelated authored `def Foo` from excusing a smuggled
`Foo.noConfusion` and prevents `inductive MyInd` from excusing an unrelated
`MyInd.Fake.noConfusion`. -/
def isLegitimateCompilerAuxOf (snap : EnvSnapshot) (u : Name)
    (ud : UserDeclEntry) : Bool :=
  if ud.kind == "inductive" || ud.kind == "structure" ||
      ud.kind == "classInductive" then
    match u with
    | .str parent suf =>
      if parent == ud.name then
        suf == "noConfusion" || suf == "noConfusionType" ||
        suf == "ctorIdx" || suf == "toCtorIdx" ||
        suf == "rec" || suf == "recOn" || suf == "casesOn" ||
        suf == "elim" || suf == "brecOn" || suf == "below" ||
        suf == "binductionOn" || suf.startsWith "rec_"
      else if suf == "inj" || suf == "injEq" || suf == "noConfusion" then
        -- Constructor injectivity / per-ctor noConfusion auxiliary: `parent`
        -- must be a declared constructor of `ud.name`.
        match snap.lookup parent with
        | some (.ctorInfo cv) => privateToUserName cv.induct == ud.name
        | _ =>
          snap.targetDecls.any fun (cn, cci, _) =>
            match cci with
            | .ctorInfo cv =>
              privateToUserName cn == parent &&
                privateToUserName cv.induct == ud.name
            | _ => false
      else false
    | _ => false
  else
    -- Defs / abbrevs / theorems / instances / letRecs only legitimately own
    -- `_sparseCasesOn*` directly, or `match_N.{splitter,elim}` auxiliaries
    -- directly under a compiler-generated `match_N` helper.
    match u with
    | .str parent suf =>
      if parent == ud.name && suf.startsWith "_sparseCasesOn" then true
      else if suf == "splitter" || suf == "elim" then
        match parent with
        | .str grandParent m =>
          grandParent == ud.name && m.startsWith "match_"
        | _ => false
      else false
    | _ => false

/-- Run the V6 AST-origin anti-vacuity audit. Fails closed on every way the
AST can lose track of a declaration: unattributable commands
(`v6UnattributableCommand`), authored declarations missing from the
environment (`v6AuthoredSpecUnresolved`), and compiler-suffix-named
definitions of the target that no authored declaration legitimately owns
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
  let mut targetDefNames : NameSet := {}
  for (n, ci, _) in snap.targetDecls do
    if let .defnInfo _ := ci then
      targetDefNames := targetDefNames.insert n
  let mut resolvedNames : NameSet := {}
  for (_, envName, ci) in res.resolved do
    resolvedNames := resolvedNames.insert envName
    match collectUnusedBindersExpr snap targetDefNames ci with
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
  -- heuristic would skip must be authored itself or be a legitimate
  -- compiler-generated auxiliary directly owned by an authored declaration.
  for (n, ci, _) in snap.targetDecls do
    let u := (privateToUserName n).eraseMacroScopes
    if legacyHeuristicSkipCompilerSuffix u && !resolvedNames.contains n then
      let isDefLike := match ci with
        | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .axiomInfo _ => true
        | _ => false
      let ownedAux := collection.decls.any fun ud =>
        isLegitimateCompilerAuxOf snap u ud
      if isDefLike && !ownedAux then
        vs := vs.push {
          vector := .v6AntiVacuityAst
          tag := "v6UnaccountedCompilerSuffixDecl"
          decl := n
          detail := s!"{n} has a compiler-auxiliary suffix but no authored \
            declaration legitimately owns it"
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
  let segs := flattenedSegments n
  let csegs := canonicalizedFlatSegments n
  n == ``Lean.ofReduceBool || n == ``Lean.ofReduceNat ||
  n == ``Lean.trustCompiler || n == ``Lean.reduceBool ||
  n == ``Lean.reduceNat || nameHasComponent n `_native ||
  segs.contains "_native" ||
  segs == ["Lean", "ofReduceBool"] || segs == ["Lean", "ofReduceNat"] ||
  segs == ["Lean", "trustCompiler"] || segs == ["Lean", "reduceBool"] ||
  segs == ["Lean", "reduceNat"] ||
  csegs == ["Lean", "ofReduceBool"] || csegs == ["Lean", "ofReduceNat"] ||
  csegs == ["Lean", "trustCompiler"] || csegs == ["Lean", "reduceBool"] ||
  csegs == ["Lean", "reduceNat"]

/-- Identify Lean's computational `partial_fixpoint` kernel combinators
(`Lean.Order.fix`, `CCPO`, `FlatOrder`, `MonoBind`, `MonadTail`, `admissible`,
`chain`, `iterates`, and generated `.partial_correctness` / `.fixpoint_induct`
helpers), including escaped dotted, private, or macro-scoped spellings.
Distinct from `Prop`-erased `CompleteLattice` (`coinductive_fixpoint` /
`inductive_fixpoint` such as `Trusted.ITree.Diverges`). -/
def isComputationalPartialFixpointConst (n : Name) : Bool :=
  let matchOrderTail (tail : List String) : Bool :=
    match tail with
    | [] => false
    | head :: _ =>
      head == "fix" || head == "fix_eq" || head == "fix_induct" ||
      head == "monotone_fix" || head == "CCPO" || head == "FlatOrder" ||
      head == "MonoBind" || head == "MonadTail" || head == "iterates" ||
      head == "chain_iterates" || head == "chain" || head == "Chain" ||
      head == "is_chain" ||
      tail.any (fun s =>
        hasSubstr s "instCCPO" || hasSubstr s "instMonoBind" ||
        hasSubstr s "instMonadTail" || hasSubstr s "admissible")
  let csegs := canonicalizedFlatSegments n
  match csegs with
  | "Lean" :: "Order" :: tail => matchOrderTail tail
  | _ =>
    match csegs.reverse with
    | "partial_correctness" :: _ | "fixpoint_induct" :: _ => true
    | _ => false

/-- Broader `Lean.Order.*` predicate (including `Prop`-level `CompleteLattice`
fixpoints) used for corpus calibration diagnostics. -/
def isAnyLeanOrderFixpointConst (n : Name) : Bool :=
  isComputationalPartialFixpointConst n || (`Lean.Order).isPrefixOf n ||
    match canonicalizedFlatSegments n with
    | "Lean" :: "Order" :: _ => true
    | _ => false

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
  ("{\"strVal\":\"unterminated}", false),
  -- Round A2: raw Unicode line separators (U+2028, U+2029, U+0085) split
  -- lines differently across NDJSON readers; JSON-escaped forms stay valid.
  ("{\"strVal\":\"\\u2028\"}", true),
  (s!"\{\"strVal\":\"a{Char.ofNat 0x2028}b\"}", false),
  (s!"\{\"strVal\":\"a{Char.ofNat 0x2029}b\"}", false),
  (s!"\{\"strVal\":\"a{Char.ofNat 0x0085}b\"}", false)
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
universe v6u in
def UnivInSpoof.ctorIdx (unusedArg : Nat) : Prop := True
set_option linter.unusedVariables false in
def SetOptIn.noConfusion (unusedArg : Nat) : Prop := True
open scoped Nat in
def OpenScopedIn.casesOn (unusedArg : Nat) : Prop := True
def PointFreeConst.noConfusion : Nat → Prop := Function.const Nat True
def SafeCondHelper (b : Bool) (x : Nat) : Prop := cond b (x = x) True
def PointFreeAlias.noConfusion : Nat → Prop := SafeCondHelper false
def VacuousMatchWild.noConfusion (unusedArg : Nat) : Prop :=
  match unusedArg with
  | _ => True
def VacuousMatchCtor.noConfusion (unusedArg : Nat) : Prop :=
  match unusedArg with
  | 0 => True
  | _ + 1 => True
def VacuousIte.noConfusion (unusedArg : Nat) : Prop :=
  if unusedArg = 0 then True else True
def VacuousCond.noConfusion (unusedArg : Bool) : Prop :=
  cond unusedArg True True
opaque OpaqueSpoof.noConfusion (unusedArg : Nat) : Prop := True
def GenuineUsedSpec (x : Nat) : Prop := x = x
def GenuineDepUse (n : Nat) (v : Fin n) : Prop := v.val < n
def GenuineLiveLet (x : Nat) : Prop :=
  let y := x
  y = 0
def GenuineMatchUse (x : Nat) : Prop :=
  match x with
  | 0 => True
  | _ + 1 => False
def GenuineIteUse (x : Nat) : Prop :=
  if x = 0 then True else False
theorem ThmConst.noConfusion (unusedArg : Nat) :
    Function.const Nat True unusedArg := trivial
theorem ThmFlip.noConfusion (unusedArg : Nat) :
    flip (fun (_ : Nat) (_ : Nat) => True) unusedArg 0 := trivial
def ProjDead.noConfusion (unusedArg : Nat) : Prop := (unusedArg, True).2
def SndDead.noConfusion (unusedArg : Nat) : Prop := Prod.snd (unusedArg, True)
def StructDead.noConfusion (unusedArg : Nat) : Prop :=
  ({ fst := unusedArg, snd := True } : Nat × Prop).snd
def RecDead.noConfusion (unusedArg : Nat) : Prop :=
  Nat.rec (motive := fun _ => Prop) True (fun _ _ => True) unusedArg
def RecOnDead.noConfusion (unusedArg : Nat) : Prop :=
  Nat.recOn (motive := fun _ => Prop) unusedArg True (fun _ _ => True)
def FlipDead.noConfusion (unusedArg : Nat) : Prop :=
  flip (fun (_ : Nat) (_ : Nat) => True) unusedArg 0
def GenuineProj (p : Nat × Nat) : Prop := p.2 = 0
def GenuineRec (x : Nat) : Prop :=
  Nat.rec (motive := fun _ => Prop) True (fun _ _ => False) x
theorem GenuineThm (x : Nat) : Function.const Nat (x = x) 0 := rfl
abbrev TrueAlias : Prop := True
abbrev SpecFn := Nat → Prop
def LetPairDead.noConfusion (unusedArg : Nat) : Prop :=
  let p := (unusedArg, True)
  p.2
def LetFunDead.noConfusion (unusedArg : Nat) : Prop :=
  let f : Nat → Prop := fun _ => True
  f unusedArg
def AbbrevIteDead.noConfusion (unusedArg : Nat) : Prop :=
  if unusedArg = 0 then TrueAlias else True
def OverAppRecDead.noConfusion (unusedArg : Nat) : Prop :=
  (Nat.casesOn (motive := fun _ => Nat → Prop) unusedArg
    (fun _ => True) (fun _ _ => True)) 0
def OverAppRecSneaky.noConfusion (unusedArg : Nat) : Prop :=
  (Nat.casesOn (motive := fun _ => Nat → Prop) unusedArg
    (fun _ => True) (fun _ _ => True)) unusedArg
def AliasTypeSpoof.noConfusion : SpecFn := Function.const Nat True
def LetBeforeLam.noConfusion : Nat → Prop :=
  let c := True
  fun _ => c
def EqNdrecDead.noConfusion (unusedArg : Nat) : Prop :=
  Eq.ndrec (motive := fun _ => Prop) True (rfl : unusedArg = unusedArg)
def EqMprDead.noConfusion (unusedArg : Nat) : Prop :=
  Eq.mpr (congrArg (fun _ => Prop) (rfl : unusedArg = unusedArg)) True
def CastDead.noConfusion (unusedArg : Nat) : Prop :=
  cast (congrArg (fun _ => Prop) (rfl : unusedArg = unusedArg)) True
def ImpTrueDead.noConfusion (unusedArg : Nat) : Prop :=
  (unusedArg = 0) → True
def OrTrueDead.noConfusion (unusedArg : Nat) : Prop :=
  True ∨ (unusedArg = 0)
def SubtypeDead.noConfusion (unusedArg : { x : Nat // x > 0 }) : Prop :=
  match unusedArg with
  | ⟨_, _⟩ => True
def GenuineLetPair (x : Nat) : Prop :=
  let p := (x, True)
  p.1 = 0
def GenuineImp (x : Nat) : Prop :=
  (x = 0) → (x < 1)
def GenuineCast (α : Type) (h : α = Prop) (a : α) : Prop :=
  cast h a
def GenuineEqNdrec (x : Nat) (P : Nat → Type) (h : 0 = x) (hp : P 0) : P x :=
  Eq.ndrec (motive := P) hp h
def GenuineOverAppRec (x : Nat) : Prop :=
  (Nat.casesOn (motive := fun _ => Nat → Prop) x
    (fun k => k = 0) (fun n k => k = n)) 0
def IotaKnownCtorDead.noConfusion (unusedArg : Nat) : Prop :=
  match (some True : Option Prop) with
  | some P => P
  | none => unusedArg = 0
def IotaBoolTrueDead.noConfusion (unusedArg : Nat) : Prop :=
  match true with
  | true => True
  | false => unusedArg = 0
def IotaNatZeroDead.noConfusion (unusedArg : Nat) : Prop :=
  match (0 : Nat) with
  | 0 => True
  | _ + 1 => unusedArg = 0
def IteKnownTrueDead.noConfusion (unusedArg : Nat) : Prop :=
  if True then True else (unusedArg = 0)
def IteKnownFalseDead.noConfusion (unusedArg : Nat) : Prop :=
  if False then (unusedArg = 0) else True
def OptionGetDDead.noConfusion (unusedArg : Nat) : Prop :=
  (some True).getD (unusedArg = 0)
def SumElimDead.noConfusion (unusedArg : Nat) : Prop :=
  Sum.elim (fun _ => True) (fun _ => True) (Sum.inl (β := Nat) unusedArg)
def ProdSwapDead.noConfusion (unusedArg : Nat) : Prop :=
  (Prod.swap (unusedArg, True)).1
def ByCasesDead.noConfusion (unusedArg : Nat) : Prop :=
  Decidable.byCases (p := unusedArg = 0) (fun _ => True) (fun _ => True)
def FalseImpDead.noConfusion (unusedArg : Nat) : Prop :=
  False → (unusedArg = 0)
class V6AlwaysTrue (p : Prop) where
  ok : True
instance SpoofInst.noConfusion (unusedArg : Nat) :
    V6AlwaysTrue (Function.const Nat True unusedArg) := ⟨trivial⟩
def GenuineOptionGetD (o : Option Prop) (x : Nat) : Prop :=
  o.getD (x = 0)
def MapDead.noConfusion (unusedArg : Nat) : Prop :=
  (Prod.map id (fun _ => True) (unusedArg, unusedArg)).2
def OptMapDead.noConfusion (unusedArg : Nat) : Prop :=
  ((some unusedArg).map (fun _ => True)).getD True
def GenuineMap (x : Nat) : Prop := (Prod.map id id (x, x)).2 = 0
def GenuineAdd (x : Nat) : Prop := x + 1 = 2
def GenuineDecide (x : Nat) : Prop := decide (x = 0) = true
def AndFalseDead.noConfusion (unusedArg : Nat) : Prop :=
  (unusedArg = 0) ∧ False
def FalseAndDead.noConfusion (unusedArg : Nat) : Prop :=
  False ∧ (unusedArg = 0)
def ExistsFalseDead.noConfusion (unusedArg : Nat) : Prop :=
  ∃ (_ : False), unusedArg = 0
def NotFalseDead.noConfusion (unusedArg : Nat) : Prop :=
  ¬(False ∧ (unusedArg = 0))
def IffSelfDead.noConfusion (unusedArg : Nat) : Prop :=
  (unusedArg = 0) ↔ (unusedArg = 0)
def ImpSelfDead.noConfusion (unusedArg : Nat) : Prop :=
  (unusedArg = 0) → (unusedArg = 0)
def ListFoldrDead.noConfusion (unusedArg : Nat) : Prop :=
  [unusedArg].foldr (fun _ acc => acc) True
def ListFoldlDead.noConfusion (unusedArg : Nat) : Prop :=
  [unusedArg].foldl (fun acc _ => acc) True
def ListMapDead.noConfusion (unusedArg : Nat) : Prop :=
  ([unusedArg].map (fun _ => True)).headD False
def GenuineStrLen (s : String) : Prop := s.length > 0
def GenuineListLen (xs : List Nat) : Prop := xs.length > 0
def GenuineListAppend (xs ys : List Nat) : Prop :=
  (xs ++ ys).length = xs.length + ys.length
def GenuineListMap (xs : List Nat) : Prop :=
  (xs.map (· + 1)).length = xs.length
def GenuineArrSize (a : Array Nat) : Prop := a.size > 0
def GenuineBitVec (b : BitVec 8) : Prop := b.toNat < 256
def GenuineNatMul (x y : Nat) : Prop := x * y = y * x
def GenuineIntAdd (x y : Int) : Prop := x + y = y + x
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

-- Round A1: non-Option computational `partial_fixpoint` shapes (tail-recursive
-- `Nat → Nat` via `FlatOrder` and `OptionT Id Nat` via `MonadTail`).
def tailLoop (n : Nat) : Nat := tailLoop (n + 1)
partial_fixpoint

def optionTLoop (n : Nat) : OptionT Id Nat := optionTLoop (n + 1)
partial_fixpoint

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
  -- Round A1 evasions: forged `Bool` alone without `Bool.true` in `baseSnap`,
  -- `Spoof.Bool.false`, `private def Bool.false`, `private def Bool`, and
  -- macro-scoped `Bool.false`.
  let badBoolOnly : ConstantInfo := .inductInfo {
    name := ``Bool
    levelParams := [`u]
    type := .sort (.succ (.param `u))
    numParams := 0
    numIndices := 0
    all := [``Bool]
    ctors := []
    numNested := 0
    isRec := false
    isUnsafe := false
    isReflexive := false
  }
  let baseBoolOnly := EnvSnapshot.ofEntries
    #[(``Bool, badBoolOnly, some `SpoofBase)] none
  let nsFalse := `Spoof.Bool.false
  let privFalse :=
    Name.mkStr (Name.mkStr (Name.mkNum
      (Name.mkStr (Name.mkStr .anonymous "_private") "SpoofMod") 0) "Bool") "false"
  let privBool :=
    Name.mkStr (Name.mkNum
      (Name.mkStr (Name.mkStr .anonymous "_private") "SpoofMod") 0) "Bool"
  let scopedFalse := addMacroScope `SpoofMod ``Bool.false 1
  -- Round A2 evasions: escaped single-component dotted macro-scoped and
  -- private names (`«Bool.true._@.Mod.1»`, `«_private.Mod.0.Bool»`).
  let flatMacroScoped := Name.str .anonymous "Bool.true._@.Mod.1"
  let flatPrivBool := Name.str .anonymous "_private.Mod.0.Bool"
  let flatPrivBoolTrue := Name.str .anonymous "_private.Mod.0.Bool.true"
  -- Round A3 evasion: escaped private name whose module carries numeric
  -- segments.
  let flatPrivNumModBool := Name.str .anonymous "_private.M.2026.A.0.Bool"
  -- Round A4 evasions: target replay declaring `NS.Bool.true` while spoofing
  -- origin `Init.Prelude`, plus consecutive/leading dot names (`«Bool..true»`,
  -- `«.Bool»`).
  let targetNsClaimInit := EnvSnapshot.ofEntries
    #[(`NS.Bool.true, mkPropDef `NS.Bool.true, some `Init.Prelude)] (some env)
  let doubleDotBoolTrue := Name.str .anonymous "Bool..true"
  let leadingDotBool := Name.str .anonymous ".Bool"
  -- Benign look-alikes that must stay unflagged (0 false positives).
  let benignNames : Array Name :=
    #[`MyBool.true, `Bool.trueish, `Boolean.true, `Foo.true, `NS.Bool.truth,
      Name.str .anonymous "Bool_true", `NS.Bool.toNat]
  let targetBenign := EnvSnapshot.ofEntries
    (benignNames.map fun nm => (nm, mkPropDef nm, some `BenignMod)) (some env)

  return #[
    ("v1_target_ns_claiming_init", checkBoolTrueInvariant baseClean targetNsClaimInit, "v1BoolTrueNamespaceShadow"),
    ("v1_target_double_dot_bool_true", checkBoolTrueInvariant baseClean (mkTarget doubleDotBoolTrue), "v1BoolTrueDottedCollision"),
    ("v1_target_leading_dot_bool", checkBoolTrueInvariant baseClean (mkTarget leadingDotBool), "v1BoolTrueDottedCollision"),
    ("v1_target_escaped_private_numeric_mod_bool", checkBoolTrueInvariant baseClean (mkTarget flatPrivNumModBool), "v1BoolTruePrivateShadow"),
    ("v1_target_escaped_macro_scoped", checkBoolTrueInvariant baseClean (mkTarget flatMacroScoped), "v1BoolTrueMacroScopedShadow"),
    ("v1_target_escaped_private_bool", checkBoolTrueInvariant baseClean (mkTarget flatPrivBool), "v1BoolTruePrivateShadow"),
    ("v1_target_escaped_private_bool_true", checkBoolTrueInvariant baseClean (mkTarget flatPrivBoolTrue), "v1BoolTruePrivateShadow"),
    ("v1_base_forged_bool_without_true", checkBoolTrueInvariant baseBoolOnly emptyTarget, "v1BoolInductiveMalformed"),
    ("v1_target_namespace_bool_false", checkBoolTrueInvariant baseClean (mkTarget nsFalse), "v1BoolTrueNamespaceShadow"),
    ("v1_target_private_bool_false", checkBoolTrueInvariant baseClean (mkTarget privFalse), "v1BoolTruePrivateShadow"),
    ("v1_target_private_bool", checkBoolTrueInvariant baseClean (mkTarget privBool), "v1BoolTruePrivateShadow"),
    ("v1_target_macro_scoped_false", checkBoolTrueInvariant baseClean (mkTarget scopedFalse), "v1BoolTrueMacroScopedShadow"),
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

  -- Round A1 evasions: outer `let` and outer beta redex hiding mismatched
  -- `Expr.proj`, projection hidden inside a helper `def`, iota-reducible
  -- `Bool.casesOn` hiding mismatched `Expr.proj`, nested container `Evil._impl`
  -- hidden behind a type alias, and forged `all := []` omitting self.
  let evOuterLet := mkProbe
    (.letE `x boxBTy bmk0 (.proj `BoxA 0 (.bvar 0)) false)
  let evOuterBeta := mkProbe
    (.app (.lam `x boxBTy (.proj `BoxA 0 (.bvar 0)) .default) bmk0)
  let projHelperDef : ConstantInfo := .defnInfo {
    name := `Box.projHelper
    levelParams := []
    type := .forallE `x (.const `BoxA []) (.const ``Nat []) .default
    value := .lam `x (.const `BoxA []) (.proj `BoxA 0 (.bvar 0)) .default
    hints := .abbrev
    safety := .safe
  }
  let sHelperCall := EnvSnapshot.ofEntries #[
    (`BoxA, boxA, some `V2), (`BoxA.mk, boxAMk, some `V2),
    (`BoxB, boxB, some `V2), (`BoxB.mk, boxBMk, some `V2),
    (`Box.projHelper, projHelperDef, some `V2),
    (`Box.badCall, .defnInfo {
      name := `Box.badCall
      levelParams := []
      type := .const ``Nat []
      value := .app (.const `Box.projHelper []) bmk0
      hints := .abbrev
      safety := .safe }, some `V2)
  ] (some env)
  let sHelperCallInLam := EnvSnapshot.ofEntries #[
    (`BoxA, boxA, some `V2), (`BoxA.mk, boxAMk, some `V2),
    (`BoxB, boxB, some `V2), (`BoxB.mk, boxBMk, some `V2),
    (`Box.projHelper, projHelperDef, some `V2),
    (`Box.badCallLam, .defnInfo {
      name := `Box.badCallLam
      levelParams := []
      type := .forallE `n (.const ``Nat []) (.const ``Nat []) .default
      value := .lam `n (.const ``Nat [])
        (.app (.const `Box.projHelper []) (.app (.const `BoxB.mk []) (.bvar 0)))
        .default
      hints := .abbrev
      safety := .safe }, some `V2)
  ] (some env)
  let evIotaCasesOn := mkProbe (.proj `BoxA 0
    (mkAppN (.const ``Bool.casesOn [Level.one])
      #[.lam `b (.const ``Bool []) boxBTy .default,
        .const ``Bool.true [], amk0, bmk0]))
  let okIotaCasesOn := mkProbe (.proj `BoxA 0
    (mkAppN (.const ``Bool.casesOn [Level.one])
      #[.lam `b (.const ``Bool []) (.const `BoxA []) .default,
        .const ``Bool.false [], amk0, bmk0]))
  let aliasContainerDef : ConstantInfo := .defnInfo {
    name := `EvilAlias
    levelParams := []
    type := .forallE `α (.sort Level.one) (.sort Level.one) .default
    value := .lam `α (.sort Level.one)
      (.app (.const `Evil._impl []) (.bvar 0)) .default
    hints := .abbrev
    safety := .safe
  }
  let shadowAliasStep : ConstantInfo := .ctorInfo {
    name := `Shadow2.step
    levelParams := []
    type := .forallE `c (.app (.const `EvilAlias []) (.const `Shadow2 []))
      (.const `Shadow2 []) .default
    induct := `Shadow2
    cidx := 0
    numParams := 0
    numFields := 1
    isUnsafe := false
  }
  let sImplAliasNested := EnvSnapshot.ofEntries #[
    (`Evil._impl, implInd, some `V2), (`Evil.Mk._impl, implCtor, some `V2),
    (`EvilAlias, aliasContainerDef, some `V2),
    (`Shadow2, shadow2Ind, some `V2), (`Shadow2.step, shadowAliasStep, some `V2)
  ] (some env)
  let shadowEmptyAllInd : ConstantInfo := .inductInfo {
    name := `Shadow2
    levelParams := []
    type := .sort Level.one
    numParams := 0
    numIndices := 0
    all := []
    ctors := [`Shadow2.step]
    numNested := 1
    isRec := true
    isUnsafe := false
    isReflexive := false
  }
  let sImplEmptyAll := EnvSnapshot.ofEntries #[
    (`Evil._impl, implInd, some `V2), (`Evil.Mk._impl, implCtor, some `V2),
    (`Shadow2, shadowEmptyAllInd, some `V2), (`Shadow2.step, shadow2Step, some `V2)
  ] (some env)

  -- Round A2 evasions: `lam + let` calling `projHelper`, 2-hop wrapper
  -- `wrapHelper`, `lam` passing `Box.alias` def, over-applied lambda redex
  -- inside `lam`, and `let`-bound nested container `Evil._impl`.
  let wrapHelperDef : ConstantInfo := .defnInfo {
    name := `Box.wrapHelper
    levelParams := []
    type := .forallE `x (.const `BoxA []) (.const ``Nat []) .default
    value := .lam `x (.const `BoxA [])
      (.app (.const `Box.projHelper []) (.bvar 0)) .default
    hints := .abbrev
    safety := .safe
  }
  let mkLamHelperSnap (declNm : Name) (body : Expr) : EnvSnapshot :=
    EnvSnapshot.ofEntries #[
      (`BoxA, boxA, some `V2), (`BoxA.mk, boxAMk, some `V2),
      (`BoxB, boxB, some `V2), (`BoxB.mk, boxBMk, some `V2),
      (`Box.alias, aliasDef, some `V2),
      (`Box.projHelper, projHelperDef, some `V2),
      (`Box.wrapHelper, wrapHelperDef, some `V2),
      (declNm, .defnInfo {
        name := declNm
        levelParams := []
        type := .forallE `n (.const ``Nat []) (.const ``Nat []) .default
        value := .lam `n (.const ``Nat []) body .default
        hints := .abbrev
        safety := .safe }, some `V2)
    ] (some env)
  let sLamLetHelper := mkLamHelperSnap `Box.badLamLet
    (.letE `y boxBTy (.app (.const `BoxB.mk []) (.bvar 0))
      (.app (.const `Box.projHelper []) (.bvar 0)) false)
  let sLamTwoHop := mkLamHelperSnap `Box.badLamTwoHop
    (.app (.const `Box.wrapHelper []) (.app (.const `BoxB.mk []) (.bvar 0)))
  let sLamAliasArg := mkLamHelperSnap `Box.badLamAlias
    (.app (.const `Box.projHelper []) (.const `Box.alias []))
  let idFnLam : Expr :=
    .lam `f (.forallE `x (.const `BoxA []) (.const ``Nat []) .default)
      (.bvar 0) .default
  -- Round B3 evasion: the helper call sits in an argument position
  -- (`opaqueSucc (wrap7 (BoxB.mk n))`) behind 8 wrapper definitions listed
  -- in reverse dependency order, which outran a fixed 6-pass closure.
  let natArrow : Expr := .forallE `x (.const ``Nat []) (.const ``Nat []) .default
  let boxAArrow : Expr := .forallE `x (.const `BoxA []) (.const ``Nat []) .default
  let opaqueSuccAx : ConstantInfo := .axiomInfo {
    name := `Box.opaqueSucc, levelParams := [], type := natArrow, isUnsafe := false }
  let wrapName (k : Nat) : Name := (`Box).str s!"wrap{k}"
  let chainHops := 8
  let wrapperEntries : Array (Name × ConstantInfo × Option Name) :=
    (List.range chainHops).toArray.map fun k =>
      let callee := if k == 0 then `Box.projHelper else wrapName (k - 1)
      (wrapName k, .defnInfo {
        name := wrapName k
        levelParams := []
        type := boxAArrow
        value := .lam `x (.const `BoxA []) (.app (.const callee []) (.bvar 0)) .default
        hints := .abbrev
        safety := .safe }, some `V2)
  let mkChainSnap (wrappers : Array (Name × ConstantInfo × Option Name)) :
      EnvSnapshot :=
    EnvSnapshot.ofEntries (#[
      (`BoxA, boxA, some `V2), (`BoxA.mk, boxAMk, some `V2),
      (`BoxB, boxB, some `V2), (`BoxB.mk, boxBMk, some `V2),
      (`Box.opaqueSucc, opaqueSuccAx, some `V2),
      (`Box.badChain, .defnInfo {
        name := `Box.badChain
        levelParams := []
        type := natArrow
        value := .lam `n (.const ``Nat [])
          (.app (.const `Box.opaqueSucc [])
            (.app (.const (wrapName (chainHops - 1)) [])
              (.app (.const `BoxB.mk []) (.bvar 0)))) .default
        hints := .abbrev
        safety := .safe }, some `V2)] ++ wrappers ++
      #[(`Box.projHelper, projHelperDef, some `V2)]) (some env)
  let sChainReversed := mkChainSnap wrapperEntries.reverse
  let sChainForward := mkChainSnap wrapperEntries
  let sLamOverAppBeta := mkLamHelperSnap `Box.badLamOverApp
    (.app (.app idFnLam (.const `Box.projHelper []))
      (.app (.const `BoxB.mk []) (.bvar 0)))
  let shadowLetStep : ConstantInfo := .ctorInfo {
    name := `Shadow2.step
    levelParams := []
    type := .forallE `c
      (.letE `C (.forallE `α (.sort Level.one) (.sort Level.one) .default)
        (.const `Evil._impl []) (.app (.bvar 0) (.const `Shadow2 [])) false)
      (.const `Shadow2 []) .default
    induct := `Shadow2
    cidx := 0
    numParams := 0
    numFields := 1
    isUnsafe := false
  }
  let sImplLetNested := EnvSnapshot.ofEntries #[
    (`Evil._impl, implInd, some `V2), (`Evil.Mk._impl, implCtor, some `V2),
    (`Shadow2, shadow2Ind, some `V2), (`Shadow2.step, shadowLetStep, some `V2)
  ] (some env)

  -- Round A3 evasions:
  -- 1. `let f := projHelper; f (BoxB.mk n)` in argument position (`bvar` head).
  -- 2. `(fun f => f (BoxB.mk n)) projHelper` in argument position (HO beta).
  -- 3. `thmInfo` wrapper around `projHelper` in argument position.
  -- 4. `recInfo` rule RHS containing `Expr.proj` called in argument position.
  -- 5. Base-env `Prod.fst` wrapped by a target `def` in argument position.
  -- 6. `let T := Evil._impl; Nat → T Shadow2` (`let` under `forallE`).
  -- 7. Foreign constructor (`BoxB.mk`) in `BoxA.rec` rules.
  let sArgLetBvarHead := EnvSnapshot.ofEntries #[
    (`BoxA, boxA, some `V2), (`BoxA.mk, boxAMk, some `V2),
    (`BoxB, boxB, some `V2), (`BoxB.mk, boxBMk, some `V2),
    (`Box.opaqueSucc, opaqueSuccAx, some `V2),
    (`Box.projHelper, projHelperDef, some `V2),
    (`Box.badLetFn, .defnInfo {
      name := `Box.badLetFn, levelParams := [], type := natArrow
      value := .lam `n (.const ``Nat [])
        (.app (.const `Box.opaqueSucc [])
          (.letE `f boxAArrow (.const `Box.projHelper [])
            (.app (.bvar 0) (.app (.const `BoxB.mk []) (.bvar 1))) false))
        .default
      hints := .abbrev, safety := .safe }, some `V2)
  ] (some env)
  let sArgHoBetaBvarHead := EnvSnapshot.ofEntries #[
    (`BoxA, boxA, some `V2), (`BoxA.mk, boxAMk, some `V2),
    (`BoxB, boxB, some `V2), (`BoxB.mk, boxBMk, some `V2),
    (`Box.opaqueSucc, opaqueSuccAx, some `V2),
    (`Box.projHelper, projHelperDef, some `V2),
    (`Box.badHoBeta, .defnInfo {
      name := `Box.badHoBeta, levelParams := [], type := natArrow
      value := .lam `n (.const ``Nat [])
        (.app (.const `Box.opaqueSucc [])
          (.app
            (.lam `f boxAArrow
              (.app (.bvar 0) (.app (.const `BoxB.mk []) (.bvar 1))) .default)
            (.const `Box.projHelper [])))
        .default
      hints := .abbrev, safety := .safe }, some `V2)
  ] (some env)
  let sThmWrapper := EnvSnapshot.ofEntries #[
    (`BoxA, boxA, some `V2), (`BoxA.mk, boxAMk, some `V2),
    (`BoxB, boxB, some `V2), (`BoxB.mk, boxBMk, some `V2),
    (`Box.opaqueSucc, opaqueSuccAx, some `V2),
    (`Box.projHelper, projHelperDef, some `V2),
    (`Box.thmWrap, .thmInfo {
      name := `Box.thmWrap, levelParams := [], type := boxAArrow
      value := .lam `x (.const `BoxA [])
        (.app (.const `Box.projHelper []) (.bvar 0)) .default }, some `V2),
    (`Box.badViaThm, .defnInfo {
      name := `Box.badViaThm, levelParams := [], type := natArrow
      value := .lam `n (.const ``Nat [])
        (.app (.const `Box.opaqueSucc [])
          (.app (.const `Box.thmWrap [])
            (.app (.const `BoxB.mk []) (.bvar 0)))) .default
      hints := .abbrev, safety := .safe }, some `V2)
  ] (some env)
  let tagInd : ConstantInfo := .inductInfo {
    name := `TagA3, levelParams := [], type := .sort Level.one
    numParams := 0, numIndices := 0, all := [`TagA3], ctors := [`TagA3.t]
    numNested := 0, isRec := false, isUnsafe := false, isReflexive := false
  }
  let tagCtor : ConstantInfo := .ctorInfo {
    name := `TagA3.t, levelParams := [], type := .const `TagA3 []
    induct := `TagA3, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false
  }
  let tagRec : ConstantInfo := .recInfo {
    name := `TagA3.rec, levelParams := [], type := .sort Level.one
    all := [`TagA3], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1
    rules := [{
      ctor := `TagA3.t, nfields := 0
      rhs := .lam `m (.sort Level.one)
        (.lam `mr (.sort Level.one)
          (.lam `box (.const `BoxA []) (.proj `BoxA 0 (.bvar 0)) .default)
          .default) .default
    }]
    k := false, isUnsafe := false
  }
  let sRecRhsProj := EnvSnapshot.ofEntries #[
    (`BoxA, boxA, some `V2), (`BoxA.mk, boxAMk, some `V2),
    (`BoxB, boxB, some `V2), (`BoxB.mk, boxBMk, some `V2),
    (`TagA3, tagInd, some `V2), (`TagA3.t, tagCtor, some `V2),
    (`TagA3.rec, tagRec, some `V2),
    (`Box.opaqueSucc, opaqueSuccAx, some `V2),
    (`Box.badRecRhs, .defnInfo {
      name := `Box.badRecRhs, levelParams := [], type := natArrow
      value := .lam `n (.const ``Nat [])
        (.app (.const `Box.opaqueSucc [])
          (mkAppN (.const `TagA3.rec [])
            #[.sort .zero, .sort .zero, .const `TagA3.t [],
              .app (.const `BoxB.mk []) (.bvar 0)])) .default
      hints := .abbrev, safety := .safe }, some `V2)
  ] (some env)
  let sBaseProjWrap := EnvSnapshot.ofEntries #[
    (`BoxB, boxB, some `V2), (`BoxB.mk, boxBMk, some `V2),
    (`Box.opaqueSucc, opaqueSuccAx, some `V2),
    (`Box.wrapProdFst, .defnInfo {
      name := `Box.wrapProdFst, levelParams := []
      type := .forallE `p (mkApp2 (.const ``Prod [.zero, .zero]) (.const ``Nat []) (.const ``Nat []))
        (.const ``Nat []) .default
      value := .lam `p (mkApp2 (.const ``Prod [.zero, .zero]) (.const ``Nat []) (.const ``Nat []))
        (mkApp3 (.const ``Prod.fst [.zero, .zero]) (.const ``Nat []) (.const ``Nat []) (.bvar 0))
        .default
      hints := .abbrev, safety := .safe }, some `V2),
    (`Box.badBaseProjWrap, .defnInfo {
      name := `Box.badBaseProjWrap, levelParams := [], type := natArrow
      value := .lam `n (.const ``Nat [])
        (.app (.const `Box.opaqueSucc [])
          (.app (.const `Box.wrapProdFst [])
            (.app (.const `BoxB.mk []) (.bvar 0)))) .default
      hints := .abbrev, safety := .safe }, some `V2)
  ] (some env)
  let shadowLetForallStep : ConstantInfo := .ctorInfo {
    name := `Shadow2.step, levelParams := []
    type := .forallE `c
      (.letE `T (.forallE `α (.sort Level.one) (.sort Level.one) .default)
        (.const `Evil._impl [])
        (.forallE `k (.const ``Nat []) (.app (.bvar 1) (.const `Shadow2 [])) .default)
        false)
      (.const `Shadow2 []) .default
    induct := `Shadow2, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false
  }
  let sImplLetForall := EnvSnapshot.ofEntries #[
    (`Evil._impl, implInd, some `V2), (`Evil.Mk._impl, implCtor, some `V2),
    (`Shadow2, shadow2Ind, some `V2), (`Shadow2.step, shadowLetForallStep, some `V2)
  ] (some env)
  let sForeignRecRule := EnvSnapshot.ofEntries #[
    (`BoxA, boxA, some `V2), (`BoxA.mk, boxAMk, some `V2),
    (`BoxB, boxB, some `V2), (`BoxB.mk, boxBMk, some `V2),
    (`BoxA.rec, mkBoxARec `BoxB.mk 1, some `V2)
  ] (some env)

  -- Round A4 evasions:
  -- 1. `let b := BoxB.mk n; opaqueSucc (projHelper b)` (`let`-bound ctor).
  -- 2. `(fun b => opaqueSucc (projHelper b)) (BoxB.mk n)` (beta-bound ctor).
  -- 3. `let f := projHelper; opaqueSucc (f (BoxB.mk n))` (`let`-bound helper).
  -- 4. `opaqueSucc (projHelper (id (BoxB.mk n)))` (`id`-wrapped ctor arg).
  -- 5. `opaqueSucc ((let f := projHelper; f) (BoxB.mk n))` (`let`-headed app).
  -- 6. `opaqueSucc ((FnWrap.mk projHelper).0 (BoxB.mk n))` (`proj`-headed app).
  -- 7. `opaqueSucc (applyHelper projHelper (BoxB.mk n))` (HO combinator).
  let fnWrapInd : ConstantInfo := .inductInfo {
    name := `Box.FnWrap, levelParams := [], type := .sort Level.one
    numParams := 0, numIndices := 0, all := [`Box.FnWrap]
    ctors := [`Box.FnWrap.mk], numNested := 0, isRec := false
    isUnsafe := false, isReflexive := false
  }
  let fnWrapCtor : ConstantInfo := .ctorInfo {
    name := `Box.FnWrap.mk, levelParams := []
    type := .forallE `f boxAArrow (.const `Box.FnWrap []) .default
    induct := `Box.FnWrap, cidx := 0, numParams := 0, numFields := 1
    isUnsafe := false
  }
  let applyHelperDef : ConstantInfo := .defnInfo {
    name := `Box.applyHelper, levelParams := []
    type := .forallE `f boxAArrow boxAArrow .default
    value := .lam `f boxAArrow
      (.lam `x (.const `BoxA []) (.app (.bvar 1) (.bvar 0)) .default) .default
    hints := .abbrev, safety := .safe
  }
  let mkA4V2Snap (nm : Name) (body : Expr) : EnvSnapshot :=
    EnvSnapshot.ofEntries #[
      (`BoxA, boxA, some `V2), (`BoxA.mk, boxAMk, some `V2),
      (`BoxB, boxB, some `V2), (`BoxB.mk, boxBMk, some `V2),
      (`Box.FnWrap, fnWrapInd, some `V2), (`Box.FnWrap.mk, fnWrapCtor, some `V2),
      (`Box.opaqueSucc, opaqueSuccAx, some `V2),
      (`Box.projHelper, projHelperDef, some `V2),
      (`Box.applyHelper, applyHelperDef, some `V2),
      (nm, .defnInfo {
        name := nm, levelParams := [], type := natArrow
        value := .lam `n (.const ``Nat []) body .default
        hints := .abbrev, safety := .safe }, some `V2)
    ] (some env)
  let boxB0 := Expr.app (.const `BoxB.mk []) (.bvar 0)
  let sA4LetCtor := mkA4V2Snap `Box.a4LetCtor
    (.letE `b (.const `BoxB []) boxB0
      (.app (.const `Box.opaqueSucc [])
        (.app (.const `Box.projHelper []) (.bvar 0))) false)
  let sA4BetaCtor := mkA4V2Snap `Box.a4BetaCtor
    (.app (.lam `b (.const `BoxB [])
      (.app (.const `Box.opaqueSucc [])
        (.app (.const `Box.projHelper []) (.bvar 0))) .default) boxB0)
  let sA4LetFn := mkA4V2Snap `Box.a4LetFn
    (.letE `f boxAArrow (.const `Box.projHelper [])
      (.app (.const `Box.opaqueSucc [])
        (.app (.bvar 0) (.app (.const `BoxB.mk []) (.bvar 1)))) false)
  let sA4IdCtor := mkA4V2Snap `Box.a4IdCtor
    (.app (.const `Box.opaqueSucc [])
      (.app (.const `Box.projHelper [])
        (.app (.app (.const ``id [Level.one]) (.const `BoxB [])) boxB0)))
  let sA4LetHeadApp := mkA4V2Snap `Box.a4LetHeadApp
    (.app (.const `Box.opaqueSucc [])
      (.app (.letE `f boxAArrow (.const `Box.projHelper []) (.bvar 0) false)
        boxB0))
  let sA4ProjHeadApp := mkA4V2Snap `Box.a4ProjHeadApp
    (.app (.const `Box.opaqueSucc [])
      (.app (.proj `Box.FnWrap 0
        (.app (.const `Box.FnWrap.mk []) (.const `Box.projHelper []))) boxB0))
  let sA4HoApply := mkA4V2Snap `Box.a4HoApply
    (.app (.const `Box.opaqueSucc [])
      (.app (.app (.const `Box.applyHelper []) (.const `Box.projHelper []))
        boxB0))

  return #[
    ("v2_proj_mismatch_let_ctor_in_opaque", checkNestedInductiveAndProjIntegrity sA4LetCtor, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_beta_ctor_in_opaque", checkNestedInductiveAndProjIntegrity sA4BetaCtor, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_let_fn_in_opaque", checkNestedInductiveAndProjIntegrity sA4LetFn, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_id_ctor_in_opaque", checkNestedInductiveAndProjIntegrity sA4IdCtor, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_let_head_app_in_opaque", checkNestedInductiveAndProjIntegrity sA4LetHeadApp, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_proj_head_app_in_opaque", checkNestedInductiveAndProjIntegrity sA4ProjHeadApp, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_ho_apply_in_opaque", checkNestedInductiveAndProjIntegrity sA4HoApply, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_arg_let_bvar_head", checkNestedInductiveAndProjIntegrity sArgLetBvarHead, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_arg_ho_beta_bvar_head", checkNestedInductiveAndProjIntegrity sArgHoBetaBvarHead, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_thm_wrapper", checkNestedInductiveAndProjIntegrity sThmWrapper, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_rec_rhs_in_arg_pos", checkNestedInductiveAndProjIntegrity sRecRhsProj, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_base_env_proj_wrapper", checkNestedInductiveAndProjIntegrity sBaseProjWrap, "v2ProjCtorInductMismatch"),
    ("v2_impl_nested_behind_let_under_forall", checkNestedInductiveAndProjIntegrity sImplLetForall, "v2NestedContainerNonPrefixedCtor"),
    ("v2_rec_rule_foreign_induct_ctor", checkNestedInductiveAndProjIntegrity sForeignRecRule, "v2RecRuleCtorMismatch"),
    ("v2_proj_mismatch_lam_let_helper", checkNestedInductiveAndProjIntegrity sLamLetHelper, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_lam_two_hop_helper", checkNestedInductiveAndProjIntegrity sLamTwoHop, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_reversed_8_hop_chain", checkNestedInductiveAndProjIntegrity sChainReversed, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_forward_8_hop_chain", checkNestedInductiveAndProjIntegrity sChainForward, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_lam_alias_arg_helper", checkNestedInductiveAndProjIntegrity sLamAliasArg, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_lam_overapp_beta_helper", checkNestedInductiveAndProjIntegrity sLamOverAppBeta, "v2ProjCtorInductMismatch"),
    ("v2_impl_nested_behind_let_container", checkNestedInductiveAndProjIntegrity sImplLetNested, "v2NestedContainerNonPrefixedCtor"),
    ("v2_proj_mismatch_outer_let", checkNestedInductiveAndProjIntegrity evOuterLet, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_outer_beta", checkNestedInductiveAndProjIntegrity evOuterBeta, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_helper_call", checkNestedInductiveAndProjIntegrity sHelperCall, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_helper_call_in_lam", checkNestedInductiveAndProjIntegrity sHelperCallInLam, "v2ProjCtorInductMismatch"),
    ("v2_proj_mismatch_iota_caseson", checkNestedInductiveAndProjIntegrity evIotaCasesOn, "v2ProjCtorInductMismatch"),
    ("v2_benign_proj_iota_caseson", checkNestedInductiveAndProjIntegrity okIotaCasesOn, ""),
    ("v2_impl_nested_behind_type_alias", checkNestedInductiveAndProjIntegrity sImplAliasNested, "v2NestedContainerNonPrefixedCtor"),
    ("v2_induct_empty_all_malformed", checkNestedInductiveAndProjIntegrity sImplEmptyAll, "v2InductAllMalformed"),
    ("v2_impl_nested_despite_empty_all", checkNestedInductiveAndProjIntegrity sImplEmptyAll, "v2NestedContainerNonPrefixedCtor"),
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
  -- Round A1 evasions: forged `all := []` hiding non-canonical recursive arg
  -- levels, `Sort (imax 0 u)` in constructor field and inductive parameter
  -- binder types, and `Sort (imax u 0)` unnormalized second-arg zero.
  let indEmptyAll : ConstantInfo := .inductInfo {
    name := `BadAll
    levelParams := [`u]
    type := .sort (.succ u)
    numParams := 0
    numIndices := 0
    all := []
    ctors := [`BadAll.mk]
    numNested := 0
    isRec := true
    isUnsafe := false
    isReflexive := false
  }
  let ctorEmptyAll : ConstantInfo := .ctorInfo {
    name := `BadAll.mk
    levelParams := [`u]
    type := .forallE `x (.const `BadAll [.imax .zero u])
      (.const `BadAll [u]) .default
    induct := `BadAll
    cidx := 0
    numParams := 0
    numFields := 1
    isUnsafe := false
  }
  let sEmptyAll := EnvSnapshot.ofEntries #[
    (`BadAll, indEmptyAll, some `V4),
    (`BadAll.mk, ctorEmptyAll, some `V4)] (some env)
  let indImaxField : ConstantInfo := .inductInfo {
    name := `BadField
    levelParams := [`u]
    type := .sort (.succ u)
    numParams := 0
    numIndices := 0
    all := [`BadField]
    ctors := [`BadField.mk]
    numNested := 0
    isRec := false
    isUnsafe := false
    isReflexive := false
  }
  let ctorImaxField : ConstantInfo := .ctorInfo {
    name := `BadField.mk
    levelParams := [`u]
    type := .forallE `x (.sort (.imax .zero u)) (.const `BadField [u]) .default
    induct := `BadField
    cidx := 0
    numParams := 0
    numFields := 1
    isUnsafe := false
  }
  let sImaxField := EnvSnapshot.ofEntries #[
    (`BadField, indImaxField, some `V4),
    (`BadField.mk, ctorImaxField, some `V4)] (some env)
  let indImaxParam : ConstantInfo := .inductInfo {
    name := `BadParam
    levelParams := [`u]
    type := .forallE `x (.sort (.imax .zero u)) (.sort (.succ u)) .default
    numParams := 1
    numIndices := 0
    all := [`BadParam]
    ctors := [`BadParam.mk]
    numNested := 0
    isRec := false
    isUnsafe := false
    isReflexive := false
  }
  let ctorImaxParam : ConstantInfo := .ctorInfo {
    name := `BadParam.mk
    levelParams := [`u]
    type := .forallE `x (.sort (.imax .zero u))
      (.app (.const `BadParam [u]) (.bvar 0)) .default
    induct := `BadParam
    cidx := 0
    numParams := 1
    numFields := 0
    isUnsafe := false
  }
  let sImaxParam := EnvSnapshot.ofEntries #[
    (`BadParam, indImaxParam, some `V4),
    (`BadParam.mk, ctorImaxParam, some `V4)] (some env)
  let sSortImaxSecondZero := EnvSnapshot.ofEntries
    (mkFooInductive [u] (sortLvl := .imax u .zero)) (some env)
  -- Round A2 evasions: non-canonical recursive arg hidden behind a type
  -- alias, `imax u v` instantiated with `0` behind a polymorphic sort alias,
  -- undeclared universe param `v ∉ [u]`, and duplicate `levelParams`.
  let aliasInd : ConstantInfo := .inductInfo {
    name := `V4AliasInd
    levelParams := [`u]
    type := .sort (.succ u)
    numParams := 0
    numIndices := 0
    all := [`V4AliasInd]
    ctors := [`V4AliasInd.mk]
    numNested := 0
    isRec := true
    isUnsafe := false
    isReflexive := false
  }
  let badAliasDef : ConstantInfo := .defnInfo {
    name := `V4BadAlias
    levelParams := [`u]
    type := .sort (.succ u)
    value := .const `V4AliasInd [.imax .zero u]
    hints := .abbrev
    safety := .safe
  }
  let aliasCtor : ConstantInfo := .ctorInfo {
    name := `V4AliasInd.mk
    levelParams := [`u]
    type := .forallE `x (.const `V4BadAlias [u]) (.const `V4AliasInd [u]) .default
    induct := `V4AliasInd
    cidx := 0
    numParams := 0
    numFields := 1
    isUnsafe := false
  }
  let sAliasRecArg := EnvSnapshot.ofEntries #[
    (`V4BadAlias, badAliasDef, some `V4),
    (`V4AliasInd, aliasInd, some `V4),
    (`V4AliasInd.mk, aliasCtor, some `V4)] (some env)
  let hiddenSortDef : ConstantInfo := .defnInfo {
    name := `V4HiddenSort
    levelParams := [`a, `b]
    type := .sort (.succ (.imax (.param `a) (.param `b)))
    value := .sort (.imax (.param `a) (.param `b))
    hints := .abbrev
    safety := .safe
  }
  let hiddenSortInd : ConstantInfo := .inductInfo {
    name := `V4HiddenInd
    levelParams := [`u]
    type := .sort (.succ u)
    numParams := 0
    numIndices := 0
    all := [`V4HiddenInd]
    ctors := [`V4HiddenInd.mk]
    numNested := 0
    isRec := false
    isUnsafe := false
    isReflexive := false
  }
  let hiddenSortCtor : ConstantInfo := .ctorInfo {
    name := `V4HiddenInd.mk
    levelParams := [`u]
    type := .forallE `x (.const `V4HiddenSort [.zero, u])
      (.const `V4HiddenInd [u]) .default
    induct := `V4HiddenInd
    cidx := 0
    numParams := 0
    numFields := 1
    isUnsafe := false
  }
  let sAliasHiddenImax := EnvSnapshot.ofEntries #[
    (`V4HiddenSort, hiddenSortDef, some `V4),
    (`V4HiddenInd, hiddenSortInd, some `V4),
    (`V4HiddenInd.mk, hiddenSortCtor, some `V4)] (some env)
  let freeUInd : ConstantInfo := .inductInfo {
    name := `V4FreeU
    levelParams := [`u]
    type := .sort (.succ u)
    numParams := 0
    numIndices := 0
    all := [`V4FreeU]
    ctors := [`V4FreeU.mk]
    numNested := 0
    isRec := false
    isUnsafe := false
    isReflexive := false
  }
  let freeUCtor : ConstantInfo := .ctorInfo {
    name := `V4FreeU.mk
    levelParams := [`u]
    type := .forallE `x (.sort v) (.const `V4FreeU [u]) .default
    induct := `V4FreeU
    cidx := 0
    numParams := 0
    numFields := 1
    isUnsafe := false
  }
  let sFreeU := EnvSnapshot.ofEntries #[
    (`V4FreeU, freeUInd, some `V4),
    (`V4FreeU.mk, freeUCtor, some `V4)] (some env)
  let dupLpDef : ConstantInfo := .defnInfo {
    name := `V4DupLp
    levelParams := [`u, `u]
    type := .sort (.succ u)
    value := .sort u
    hints := .abbrev
    safety := .safe
  }
  let sDupLp := EnvSnapshot.ofEntries #[(`V4DupLp, dupLpDef, some `V4)] (some env)
  -- Round A3 evasions: unnormalized `imax 0 u` inside a non-inductive `def`,
  -- and a `baseEnv`-only polymorphic sort alias instantiated with `0`.
  let defImax0 : ConstantInfo := .defnInfo {
    name := `V4DefImax0, levelParams := [`u], type := .sort (.succ u)
    value := .sort (.imax .zero u), hints := .abbrev, safety := .safe
  }
  let sDefImax0 := EnvSnapshot.ofEntries #[(`V4DefImax0, defImax0, some `V4)] (some env)
  let baseLookup (nm : Name) : Option ConstantInfo :=
    if nm == `V4HiddenSort then some hiddenSortDef
    else if nm == `V4HiddenInd then some hiddenSortInd
    else if nm == `V4HiddenInd.mk then some hiddenSortCtor
    else env.find? nm
  let sBaseAliasHiddenImax : EnvSnapshot := {
    lookup := baseLookup
    originOf := fun nm =>
      if nm == `V4HiddenSort then some `BaseMod
      else if nm == `V4HiddenInd || nm == `V4HiddenInd.mk then some `V4
      else originInEnv? env nm
    targetDecls := #[
      (`V4HiddenInd, hiddenSortInd, some `V4),
      (`V4HiddenInd.mk, hiddenSortCtor, some `V4)
    ]
  }
  return #[
    ("v4_def_unnormalized_imax_0_u", checkCtorReturnLevels sDefImax0, "v4UnnormalizedImaxZero"),
    ("v4_imax_zero_behind_base_env_poly_alias", checkCtorReturnLevels sBaseAliasHiddenImax, "v4UnnormalizedImaxZero"),
    ("v4_rec_arg_hidden_behind_type_alias", checkCtorReturnLevels sAliasRecArg, "v4CtorArgInductNonCanonicalLevels"),
    ("v4_imax_zero_hidden_behind_poly_alias", checkCtorReturnLevels sAliasHiddenImax, "v4UnnormalizedImaxZero"),
    ("v4_undeclared_level_param", checkCtorReturnLevels sFreeU, "v4UndeclaredLevelParam"),
    ("v4_duplicate_level_params", checkCtorReturnLevels sDupLp, "v4DuplicateLevelParams"),
    ("v4_all_empty_still_catches_rec_arg", checkCtorReturnLevels sEmptyAll, "v4CtorArgInductNonCanonicalLevels"),
    ("v4_all_empty_missing_self", checkCtorReturnLevels sEmptyAll, "v4InductAllMissingSelf"),
    ("v4_ctor_field_sort_imax_0", checkCtorReturnLevels sImaxField, "v4UnnormalizedImaxZero"),
    ("v4_induct_param_sort_imax_0", checkCtorReturnLevels sImaxParam, "v4UnnormalizedImaxZero"),
    ("v4_induct_sort_imax_u_0", checkCtorReturnLevels sSortImaxSecondZero, "v4InductSortUnnormalizedImaxZero"),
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
  let dottedNativeName := Name.str .anonymous "V7Synth._native.ax_1"
  let dottedNativeAx : ConstantInfo := .axiomInfo {
    name := dottedNativeName
    levelParams := []
    type := trueTy
    isUnsafe := false
  }
  let sDottedNative := EnvSnapshot.ofEntries #[
    (dottedNativeName, dottedNativeAx, some `V7Synth),
    (`V7Synth.viaDottedNative, mkThm `V7Synth.viaDottedNative
      (.const dottedNativeName []), some `V7Synth)]
  -- Round A2: escaped single-component `«Lean.ofReduceBool»`.
  let dottedReduceBool := Name.str .anonymous "Lean.ofReduceBool"
  let dottedReduceBoolAx : ConstantInfo := .axiomInfo {
    name := dottedReduceBool
    levelParams := []
    type := trueTy
    isUnsafe := false
  }
  let sDottedReduceBool := EnvSnapshot.ofEntries #[
    (dottedReduceBool, dottedReduceBoolAx, some `V7Synth),
    (`V7Synth.viaDottedReduceBool, mkThm `V7Synth.viaDottedReduceBool
      (.const dottedReduceBool []), some `V7Synth)]
  -- Round A3: escaped single-component `«Lean.Order.fix»` and private native.
  let dottedOrderFix := Name.str .anonymous "Lean.Order.fix"
  let dottedOrderFixAx : ConstantInfo := .axiomInfo {
    name := dottedOrderFix, levelParams := [], type := trueTy, isUnsafe := false
  }
  let sDottedOrderFix := EnvSnapshot.ofEntries #[
    (dottedOrderFix, dottedOrderFixAx, some `V7Synth),
    (`V7Synth.viaDottedOrderFix, mkThm `V7Synth.viaDottedOrderFix
      (.const dottedOrderFix []), some `V7Synth)]
  let privReduceBool := Name.str .anonymous "_private.Mod.0.Lean.ofReduceBool"
  let privReduceBoolAx : ConstantInfo := .axiomInfo {
    name := privReduceBool, levelParams := [], type := trueTy, isUnsafe := false
  }
  let sPrivReduceBool := EnvSnapshot.ofEntries #[
    (privReduceBool, privReduceBoolAx, some `V7Synth),
    (`V7Synth.viaPrivReduceBool, mkThm `V7Synth.viaPrivReduceBool
      (.const privReduceBool []), some `V7Synth)]
  return #[
    ("v7_native_axiom_component",
      checkPartialFixpointClaimCone sNative #[`V7Synth.claim],
      "nativeDecideReached"),
    ("v7_native_axiom_escaped_dotted",
      checkPartialFixpointClaimCone sDottedNative #[`V7Synth.viaDottedNative],
      "nativeDecideReached"),
    ("v7_of_reduce_bool_escaped_dotted",
      checkPartialFixpointClaimCone sDottedReduceBool #[`V7Synth.viaDottedReduceBool],
      "nativeDecideReached"),
    ("v7_of_reduce_bool_escaped_private",
      checkPartialFixpointClaimCone sPrivReduceBool #[`V7Synth.viaPrivReduceBool],
      "nativeDecideReached"),
    ("v7_order_fix_escaped_dotted",
      checkPartialFixpointClaimCone sDottedOrderFix #[`V7Synth.viaDottedOrderFix],
      "partialFixpointInClaimCone"),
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

/-- Run one guard and measure its wall-clock time in milliseconds. The
result size feeds an `IO` branch before the second clock read, so the pure
guard cannot be scheduled after the measurement. -/
def timeGuard (f : Unit → Array ProtoViolation) :
    IO (Array ProtoViolation × Float) := do
  let t0 ← IO.monoNanosNow
  let vs := f ()
  if vs.size > 1000000000 then
    IO.eprintln s!"timeGuard: implausible violation count {vs.size}"
  let t1 ← IO.monoNanosNow
  return (vs, (t1 - t0).toFloat / 1000000.0)

/-- Audit the modules selected by `pred` with every Lean prototype guard and
report per-guard violation counts and per-guard latency. -/
def auditCorpus (env : Environment) (label : String) (pred : Name → Bool) :
    IO Json := do
  let t0 ← IO.monoNanosNow
  let snap := EnvSnapshot.ofEnvironment env pred
  let roots := snap.targetDecls.map (·.1)
  let (v1, v1Ms) ← timeGuard fun _ =>
    checkBoolTrueInSnapshot snap (isTargetReplay := false)
  let (v2, v2Ms) ← timeGuard fun _ => checkNestedInductiveAndProjIntegrity snap
  -- The table/name half of V2 alone, to separate it from projection probing.
  let (_, v2TablesMs) ← timeGuard fun _ =>
    checkNestedInductiveAndProjIntegrity snap (probeProjections := false)
  let (v4, v4Ms) ← timeGuard fun _ => checkCtorReturnLevels snap
  let (v7Comp, v7Ms) ← timeGuard fun _ =>
    checkPartialFixpointClaimCone snap roots
      (includePropLatticeFixpoints := false)
  let (v7AllOrder, _) ← timeGuard fun _ =>
    checkPartialFixpointClaimCone snap roots
      (includePropLatticeFixpoints := true)
  let t1 ← IO.monoNanosNow
  let elapsedMs := (t1 - t0).toFloat / 1000000.0
  let orderDecls := (v7AllOrder.map (·.decl.toString)).toList.eraseDups
  return Json.mkObj [
    ("corpus", toJson label),
    ("declarations", toJson snap.targetDecls.size),
    ("v1Violations", toJson v1.size),
    ("v2Violations", toJson v2.size),
    ("v4Violations", toJson v4.size),
    ("v7ComputationalPartialFixpointViolations", toJson v7Comp.size),
    ("v7AllLeanOrderDiagnosticHits", toJson v7AllOrder.size),
    ("v7AllLeanOrderDiagnosticConsts", toJson (orderDecls.take 12)),
    ("guardMs", Json.mkObj [
      ("v1", toJson v1Ms), ("v2", toJson v2Ms),
      ("v2TablesOnly", toJson v2TablesMs), ("v4", toJson v4Ms),
      ("v7", toJson v7Ms)]),
    ("elapsedMs", toJson elapsedMs)
  ]

/-- Run the complete real-corpus zero-false-positive audit over compiled
`Init.Prelude`, `Trusted` (and `Trusted.*`), and `Anneal.NatBitwise`. -/
def runRealCorpusAudit (env : Environment) : IO Json := do
  let checkMod (label : String) (pred : Name → Bool) : IO Json :=
    auditCorpus env label pred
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
    `MutB.noConfusionType, `OpenIn.splitter,
    `UnivInSpoof.ctorIdx, `SetOptIn.noConfusion, `OpenScopedIn.casesOn,
    `PointFreeConst.noConfusion, `PointFreeAlias.noConfusion,
    `VacuousMatchWild.noConfusion, `VacuousMatchCtor.noConfusion,
    `VacuousIte.noConfusion, `VacuousCond.noConfusion,
    `OpaqueSpoof.noConfusion,
    -- Round B2: binders hidden behind combinators, projections, and
    -- eliminators, in definitions and in theorem statements.
    `ThmConst.noConfusion, `ThmFlip.noConfusion, `ProjDead.noConfusion,
    `SndDead.noConfusion, `StructDead.noConfusion, `RecDead.noConfusion,
    `RecOnDead.noConfusion, `FlipDead.noConfusion,
    -- Round A2: let-bound pairs/lambdas, 0-ary abbrev in `ite`, over-applied
    -- eliminators, type-alias point-free defs, `let` before `lam`, equality
    -- transports (`Eq.ndrec`/`Eq.mpr`/`cast`), and vacuous `→ True` / `True ∨`.
    `LetPairDead.noConfusion, `LetFunDead.noConfusion,
    `AbbrevIteDead.noConfusion, `OverAppRecDead.noConfusion,
    `OverAppRecSneaky.noConfusion, `AliasTypeSpoof.noConfusion,
    `LetBeforeLam.noConfusion, `EqNdrecDead.noConfusion,
    `EqMprDead.noConfusion, `CastDead.noConfusion,
    `ImpTrueDead.noConfusion, `OrTrueDead.noConfusion,
    `SubtypeDead.noConfusion,
    -- Round A3: known-constructor iota reduction (Option/Bool/Nat literals),
    -- known-decidable `ite`, `Option.getD`/`Sum.elim`/`Prod.swap`/`byCases`,
    -- `False → P`, public-shadowed local `where`, and named `instance`.
    `IotaKnownCtorDead.noConfusion, `IotaBoolTrueDead.noConfusion,
    `IotaNatZeroDead.noConfusion, `IteKnownTrueDead.noConfusion,
    `IteKnownFalseDead.noConfusion, `OptionGetDDead.noConfusion,
    `SumElimDead.noConfusion, `ProdSwapDead.noConfusion,
    `ByCasesDead.noConfusion, `FalseImpDead.noConfusion,
    `SpoofInst.noConfusion,
    -- Round B4: library combinators outside the unfold allowlist, now seen
    -- through by unfolding any non-recursive definition.
    `MapDead.noConfusion, `OptMapDead.noConfusion,
    -- Round A4: vacuous conjunctions/existentials/tautologies and structural
    -- recursive combinators (`List.foldr`/`List.foldl`/`List.map`) on known
    -- constructor lists.
    `AndFalseDead.noConfusion, `FalseAndDead.noConfusion,
    `ExistsFalseDead.noConfusion, `NotFalseDead.noConfusion,
    `IffSelfDead.noConfusion, `ImpSelfDead.noConfusion,
    `ListFoldrDead.noConfusion, `ListFoldlDead.noConfusion,
    `ListMapDead.noConfusion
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
  -- Transitive wrappers that pass their parameter solely to a vacuous local
  -- helper (`where` / `let rec`) also have an unused parameter after unfolding.
  let transitiveVacuousWrappers : Array Name := #[
    `OuterWithWhere, `OuterWithLetRec, `TacticLetRec
  ]
  for rel in transitiveVacuousWrappers do
    let tags := tagsOn v6Violations (pfx ++ rel)
    rows := rows.push (suiteRow "V6" s!"v6_transitive_wrapper_{rel}"
      "v6AuthoredSpecUnusedBinder" tags
      (tags == #["v6AuthoredSpecUnusedBinder"]))
  -- Exactly the spoofs and their vacuous wrappers are flagged: genuine
  -- compiler-generated auxiliaries and used specs are not (0 false positives).
  rows := rows.push (suiteRow "V6" "v6_main_fixture_flags_exactly_the_spoofs"
    "accept" (v6Violations.map fun v => s!"{v.tag}:{v.decl}")
    (v6Violations.size == suffixSpoofs.size + transitiveVacuousWrappers.size))
  let mustExistUnflagged : Array Name := #[
    `MyInd.noConfusion, `MyInd.noConfusionType, `MyInd.rec, `MyInd.casesOn,
    `MyStruct.rec, `MyStruct.casesOn, `MyStruct.noConfusion,
    `SafeCondHelper, `GenuineUsedSpec, `GenuineDepUse, `GenuineLiveLet,
    `GenuineMatchUse, `GenuineIteUse, `GenuineProj, `GenuineRec, `GenuineThm,
    `GenuineLetPair, `GenuineImp, `GenuineCast, `GenuineEqNdrec,
    `GenuineOverAppRec, `GenuineOptionGetD, `GenuineMap, `GenuineAdd,
    `GenuineDecide, `GenuineStrLen, `GenuineListLen, `GenuineListAppend,
    `GenuineListMap, `GenuineArrSize, `GenuineBitVec, `GenuineNatMul,
    `GenuineIntAdd
  ]
  for rel in mustExistUnflagged do
    let tags := tagsOn v6Violations (pfx ++ rel)
    rows := rows.push (suiteRow "V6" s!"v6_benign_{rel}" "accept" tags
      ((v6Snap.lookup (pfx ++ rel)).isSome && tags.isEmpty))
  -- Round A1: smuggled `Foo.noConfusion` under authored `def Foo` and
  -- `MyInd.Fake.noConfusion` under authored `inductive MyInd` must NOT be
  -- excused as legitimate compiler auxiliaries.
  let smuggledColl : UserDeclCollection := {
    decls := #[
      { module := `SmugMod, name := `SmugFoo, kind := "def", isPrivate := false },
      { module := `SmugMod, name := `SmugInd, kind := "inductive", isPrivate := false }
    ]
  }
  let mkSimpleDef (nm : Name) : ConstantInfo := .defnInfo {
    name := nm
    levelParams := []
    type := .forallE `x (.const ``Nat []) (.sort .zero) .default
    value := .lam `x (.const ``Nat []) (.const ``True []) .default
    hints := .abbrev
    safety := .safe
  }
  let smugSnap := EnvSnapshot.ofEntries #[
    (`SmugFoo, .defnInfo {
      name := `SmugFoo, levelParams := [], type := .const ``Nat [],
      value := .lit (.natVal 0), hints := .abbrev, safety := .safe }, some `SmugMod),
    (`SmugFoo.noConfusion, mkSimpleDef `SmugFoo.noConfusion, some `SmugMod),
    (`SmugInd.Fake.noConfusion, mkSimpleDef `SmugInd.Fake.noConfusion, some `SmugMod)
  ] (some env)
  let smugVs := auditAuthoredSpecDefsAntiVacuity smugSnap smuggledColl
  rows := rows.push (suiteRow "V6" "v6_smuggled_noConfusion_under_def_rejected"
    "v6UnaccountedCompilerSuffixDecl"
    (smugVs.map fun v => s!"{v.tag}:{v.decl}")
    (smugVs.any fun v => v.tag == "v6UnaccountedCompilerSuffixDecl" &&
      v.decl == `SmugFoo.noConfusion))
  rows := rows.push (suiteRow "V6" "v6_smuggled_nested_noConfusion_under_ind_rejected"
    "v6UnaccountedCompilerSuffixDecl"
    (smugVs.map fun v => s!"{v.tag}:{v.decl}")
    (smugVs.any fun v => v.tag == "v6UnaccountedCompilerSuffixDecl" &&
      v.decl == `SmugInd.Fake.noConfusion))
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
  -- Round A2: an authored declaration whose name matches a `baseEnv` constant
  -- (`Nat.noConfusion`) must fail closed as unresolved rather than falling
  -- back to `baseEnv` via `snap.lookup`.
  let ghostBaseColl ← collectV6 `GhostBaseMod "
def Nat.noConfusion (unusedArg : Nat) : Prop := True
"
  let ghostBaseVs := auditAuthoredSpecDefsAntiVacuity v6Snap ghostBaseColl
  rows := rows.push (suiteRow "V6" "v6_unresolved_authored_decl_matching_base_env"
    "v6AuthoredSpecUnresolved" (ghostBaseVs.map (·.tag))
    (hasViolationTag ghostBaseVs "v6AuthoredSpecUnresolved"))
  -- Round A3: a local `where`/`let rec` helper must resolve against its
  -- private mangled constant first so a same-named clean public declaration
  -- in a forged `.olean` cannot mask a vacuous private local helper.
  let privLocalName :=
    Name.mkStr (Name.mkStr (Name.mkNum
      (Name.mkStr (Name.mkStr .anonymous "_private") "ShadowMod") 0)
      "ShadowOwner") "helper"
  let shadowLocalColl : UserDeclCollection := {
    decls := #[
      { module := `ShadowMod, name := `ShadowOwner.helper, kind := "def",
        isPrivate := false },
      { module := `ShadowMod, name := `ShadowOwner.helper, kind := "letRec",
        isPrivate := false, isLocalHelper := true }
    ]
  }
  let cleanUsedDef : ConstantInfo := .defnInfo {
    name := `ShadowOwner.helper, levelParams := []
    type := .forallE `x (.const ``Nat []) (.sort .zero) .default
    value := .lam `x (.const ``Nat [])
      (mkApp3 (.const ``Eq [Level.one]) (.const ``Nat []) (.bvar 0) (.bvar 0))
      .default
    hints := .abbrev, safety := .safe
  }
  let shadowLocalSnap := EnvSnapshot.ofEntries #[
    (`ShadowOwner.helper, cleanUsedDef, some `ShadowMod),
    (privLocalName, mkSimpleDef privLocalName, some `ShadowMod)
  ] (some env)
  let shadowLocalVs :=
    auditAuthoredSpecDefsAntiVacuity shadowLocalSnap shadowLocalColl
  rows := rows.push (suiteRow "V6" "v6_local_helper_not_shadowed_by_public_def"
    "v6AuthoredSpecUnusedBinder"
    (shadowLocalVs.map fun v => s!"{v.tag}:{v.decl}")
    (shadowLocalVs.any fun v => v.tag == "v6AuthoredSpecUnusedBinder" &&
      v.decl == privLocalName))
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
      ``V7Fixture.usesMutual, ``V7Fixture.evenSearch,
      ``V7Fixture.tailLoop, ``V7Fixture.optionTLoop] do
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

/-- Render a `v5EscapeCases` raw input safely for JSON-lines output (escaping
raw Unicode line separators U+0085 / U+2028 / U+2029 as `<U+XXXX>`). -/
def sanitizeV5Label (s : String) : String :=
  String.ofList (s.toList.flatMap fun c =>
    if c.toNat == 0x0085 then "<U+0085>".toList
    else if c.toNat == 0x2028 then "<U+2028>".toList
    else if c.toNat == 0x2029 then "<U+2029>".toList
    else [c])

/-- Run-time V5 Lean validator verdicts (`kind`, `input`, expected, actual). -/
def v5LeanSuiteJson : Array Json :=
  (v5NatLitCases.map fun (s, ok) =>
    let actual := validateNatLitCanonical s
    Json.mkObj [("kind", toJson "natVal"), ("input", toJson s),
      ("expectedAccept", toJson ok), ("actualAccept", toJson actual),
      ("pass", toJson (actual == ok))]) ++
  (v5EscapeCases.map fun (s, ok) =>
    let actual := (validateJsonStringEscapes s).isOk
    Json.mkObj [("kind", toJson "jsonStringEscapes"),
      ("input", toJson (sanitizeV5Label s)),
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
        let roots :=
          match (probe.getObjValAs? (Array String) "roots").toOption with
          | some rs => rs.map String.toName
          | none => target.targetDecls.map (·.1)
        pure (checkPartialFixpointClaimCone target roots)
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
    -- The brief asks whether any `theory/Anneal` module uses
    -- `partial_fixpoint`. The modules that use Lean's fixpoint machinery
    -- (via `@[partial_fixpoint_monotone]`) are audited with the V7 guard; an
    -- import failure is reported, never replaced by a verdict.
    let annealFixpointMods : List Name :=
      [`Anneal.EffectWP, `Anneal.ITree, `Anneal.Pass]
    let annealCensus ← try
        let aEnv ← Lean.importModules
          (annealFixpointMods.toArray.map fun m => { module := m })
          {} (trustLevel := 0) (loadExts := false)
        let j ← auditCorpus aEnv "Anneal.{EffectWP,ITree,Pass}"
          (annealFixpointMods.contains ·)
        pure (Lean.Json.mkObj [("audit", j), ("error", Lean.Json.null)])
      catch e =>
        pure (Lean.Json.mkObj [("audit", Lean.Json.null),
          ("error", Lean.toJson (toString e))])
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
      ("realCorpusAudit", corpusJson),
      ("annealFixpointModulesAudit", annealCensus)
    ]
  IO.println (Lean.Json.mkObj fields).compress
  return 0
