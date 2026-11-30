import Lean.Elab.Import
import Lean.Parser.Tactic
import Lean.Replay
import Lean.Meta.Instances
import Lean.Meta.Tactic.Simp.Attr

/-! Pinned to Lean 4.34.1. This inspector never imports project extensions for
execution. Its parser environment and audited environment are separate from
the tooling environment used to run this file. See trusted/README.md and
trusted/audit/README.md. -/

open Lean

namespace TrustedBoundary

def fail (message : String) : IO α := throw <| IO.userError s!"policy:{message}"

def field [FromJson α] (j : Json) (key : String) : IO α :=
  IO.ofExcept <| j.getObjValAs? α key

/-! ## Structured `Name` validation (`ammkrn/nanoda_lib#94`)

Flattened `Name.toString` renderings are not injective (`Name.str .anonymous
"Quot.sound"` vs. `` `Quot.sound ``, guillemet stripping in `String.toName`,
`Name.num` components satisfying every `toString.startsWith` prefix test), so
every request/policy name is parsed with `parseCanonicalName?` and every
compiled name is matched component-wise. -/

/-- Characters never admitted inside any name component: control characters,
path separators, the component separator, guillemets, `✝`, whitespace, and
Unicode invisible / bidirectional-control / variation-selector / tag code
points. -/
def isForbiddenNameChar (c : Char) : Bool :=
  let v := c.val
  v < 0x20 || v == 0x7f || (0x80 ≤ v && v ≤ 0xa0) || v == 0xad || v == 0x34f || v == 0x61c ||
  v == 0x115f || v == 0x1160 || v == 0x1680 || v == 0x17b4 || v == 0x17b5 || v == 0x180e ||
  (0x2000 ≤ v && v ≤ 0x200f) || (0x2028 ≤ v && v ≤ 0x202f) || (0x205f ≤ v && v ≤ 0x206f) ||
  v == 0x3000 || v == 0x3164 || (0xfe00 ≤ v && v ≤ 0xfe0f) || v == 0xfeff || v == 0xffa0 ||
  (0xfff0 ≤ v && v ≤ 0xfffb) || (0xe0000 ≤ v && v ≤ 0xe0fff) || c.isWhitespace ||
  c == '.' || c == '/' || c == '\\' || c == '«' || c == '»' || c == '✝' || c == ' '

/-- Lean-internal components a module, option, or user-written declaration name
never contains. -/
def reservedInternalSegments : List String :=
  ["_root_", "_private", "_hyg", "_hygCtx", "_@", "_at_", "_unsafe_rec", "_inaccessible", "_kernel_fresh"]

def isIdentSegmentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || (c.val ≥ 0x80 && !isForbiddenNameChar c)

def identSegmentOk (s : String) (allowBangQ : Bool) : Bool :=
  !reservedInternalSegments.contains s &&
  match s.toList with
  | [] => false
  | c :: rest =>
    !c.isDigit && c != '\'' && isIdentSegmentChar c &&
      rest.all fun d => isIdentSegmentChar d || (allowBangQ && (d == '!' || d == '?'))

inductive NameTier where
  | module
  | option
  | userDecl
  deriving BEq

def nameComponentsWellFormed (tier : NameTier) : Name → Bool
  | .anonymous => false
  | n => go n
where
  go : Name → Bool
    | .anonymous => true
    | .num _ _ => false
    | .str p s => go p && identSegmentOk s (tier == .userDecl)

/-- Strict canonical parse of a dotted request/policy string (see
`OleanEnvAuditor`). -/
def parseCanonicalName? (tier : NameTier) (s : String) : Option Name :=
  if s.isEmpty then none
  else
    let n := (s.splitOn ".").foldl (fun acc seg => Name.str acc seg) Name.anonymous
    if nameComponentsWellFormed tier n then some n else none

def validModuleName (n : Name) : Bool := nameComponentsWellFormed .module n

def namePartsOf : Name → List (String ⊕ Nat) → List (String ⊕ Nat)
  | .anonymous, acc => acc
  | .str p s, acc => namePartsOf p (.inl s :: acc)
  | .num p k, acc => namePartsOf p (.inr k :: acc)

def isHygSegment (s : String) : Bool := s == "_hyg" || s == "_hygCtx"

def compiledSegmentOk (s : String) : Bool :=
  !s.isEmpty && !s.any isForbiddenNameChar && s != "_root_" && s != "_private" &&
    s != "_@" && s != "_at_" && !isHygSegment s

def macroScopeTailOk (ps : List (String ⊕ Nat)) : Bool :=
  let rec dropNums : List (String ⊕ Nat) → Nat → List (String ⊕ Nat) × Nat
    | .inr _ :: r, k => dropNums r (k + 1)
    | r, k => (r, k)
  let (restRev, nums) := dropNums ps.reverse 0
  match restRev with
  | .inl "_hyg" :: ctxRev =>
    nums ≥ 1 && !ctxRev.isEmpty &&
      ctxRev.all fun
        | .inl s => s == "_hygCtx" || (!s.isEmpty && !s.any isForbiddenNameChar && s != "_@" &&
            s != "_hyg" && s != "_root_" && s != "_private")
        | .inr _ => true
  | _ => false

/-- Well-formedness of a compiled declaration name (see `OleanEnvAuditor`): at
most one canonical `_private.<mod>.0` prefix, no `Name.num` / `_root_` / stray
`_hyg` / forbidden characters in user components, `_unsafe_rec` only as the
final component, an optional single macro-scope suffix, and no `?`/`#`
pseudo-syntax root. -/
def compiledSegmentPartsWellFormed (ps : List (String ⊕ Nat)) (allowInnerUnsafeRec : Bool) : Bool :=
  let body? : Option (List (String ⊕ Nat)) :=
    match ps with
    | .inl "_private" :: rest =>
      let rec splitMod (seen : Bool) : List (String ⊕ Nat) → Option (List (String ⊕ Nat))
        | .inl s :: xs => if identSegmentOk s false then splitMod true xs else none
        | .inr 0 :: xs => if seen && !xs.isEmpty then some xs else none
        | _ => none
      splitMod false rest
    | _ => some ps
  match body? with
  | none => false
  | some body =>
    let (user, macroTail) := body.span fun | .inl "_@" => false | _ => true
    let userOk := !user.isEmpty &&
      (match user.head? with
       | some (.inl s) => !(s.startsWith "?" || s.startsWith "#") && s != "_"
       | _ => false) &&
      user.all (fun | .inl s => compiledSegmentOk s | .inr _ => false) &&
      (allowInnerUnsafeRec || user.dropLast.all fun | .inl s => s != "_unsafe_rec" | .inr _ => true) &&
      (macroTail.isEmpty || user.getLast? != some (.inl "_unsafe_rec"))
    let tailOk := match macroTail with
      | [] => true
      | _ :: rest => macroScopeTailOk rest
    userOk && tailOk

/-- Split name parts at every `_at_` component (IR specialization helpers
such as `List.mapTR.loop._at_._private.M.0.f.spec_0`). -/
def splitAtSpecSep : List (String ⊕ Nat) → List (List (String ⊕ Nat))
  | [] => [[]]
  | .inl "_at_" :: rest => [] :: splitAtSpecSep rest
  | x :: rest =>
    match splitAtSpecSep rest with
    | cur :: segs => (x :: cur) :: segs
    | [] => [[x]]

def compiledDeclNameWellFormed (n : Name) (allowInnerUnsafeRec : Bool := false) : Bool :=
  let ps := namePartsOf n []
  -- Compiler helper names (`allowInnerUnsafeRec`) may chain full declaration
  -- names, each with its own canonical `_private.<mod>.0` prefix, through
  -- `_at_` specialization separators; every segment must be well formed.
  if allowInnerUnsafeRec then
    (splitAtSpecSep ps).all fun seg => compiledSegmentPartsWellFormed seg true
  else
    compiledSegmentPartsWellFormed ps false

def mkNameOfParts (parts : List String) : Name := parts.foldl Name.str .anonymous

def scalarsModule : Name := mkNameOfParts ["Anneal", "Scalars"]

/-- The exact `_root_`-bearing namespace header admitted (only) in module
`Anneal.Scalars`. -/
def scalarsRootNamespace : Name :=
  mkNameOfParts ["_root_", "Trusted", "Rustc", "V2026_06_01", "MirAst", "ScalarInt"]

/-- The exact two `Anneal.Scalars` constants produced by the legacy nested
`namespace _root_.Trusted.Rustc.V2026_06_01.MirAst.ScalarInt`; no other embedded
`_root_`. -/
def scalarsRootCarveOut (m n : Name) : Bool :=
  m == scalarsModule &&
    (n == mkNameOfParts ["Anneal", "Scalars", "_root_", "Trusted", "Rustc", "V2026_06_01", "MirAst",
          "ScalarInt", "toBitVec"] ||
     n == mkNameOfParts ["Anneal", "Scalars", "_root_", "Trusted", "Rustc", "V2026_06_01", "MirAst",
          "ScalarInt", "ofBitVec"])

/-- IR helpers (`_boxed`, `_redArg`, ...) of the two `scalarsRootCarveOut`
declarations. -/
def scalarsRootHelperCarveOut (m n : Name) : Bool :=
  let rec go : Name → List String → Bool
    | .str p s, acc =>
      (scalarsRootCarveOut m p && !(s :: acc).isEmpty && (s :: acc).all compiledSegmentOk) ||
        go p (s :: acc)
    | _, _ => false
  go n []

def compiledDeclNameAdmitted (m n : Name) (allowInnerUnsafeRec : Bool := false) : Bool :=
  compiledDeclNameWellFormed n allowInnerUnsafeRec || scalarsRootCarveOut m n ||
    (allowInnerUnsafeRec && scalarsRootHelperCarveOut m n)

def nameComponentsJson (n : Name) : Json :=
  let rec go : Name → List Json → List Json
    | .anonymous, acc => acc
    | .str p s, acc => go p (Json.str s :: acc)
    | .num p k, acc => go p ((toJson k) :: acc)
  Json.arr (go n []).toArray

def parseModuleName (s : String) (label : String) : IO Name :=
  match parseCanonicalName? .module s with
  | some n => pure n
  | none => fail s!"[malformedModuleName] invalid {label} {s.quote}"

def names (j : Json) (key : String) : IO (Array Name) := do
  (← field (α := Array String) key (j := j)).mapM (parseModuleName · key)

def artifacts (j : Json) : IO (NameMap ImportArtifacts) := do
  let entries ← field (α := Array (String × Array (Array String))) j "artifacts"
  let mut result := {}
  for (n, parts) in entries do
    let mn ← parseModuleName n "artifact module"
    if (result.find? mn).isSome then fail s!"duplicate artifact module {n}"
    result := result.insert mn (.ofArrays (parts.map (·.map System.FilePath.mk)))
  return result

/-- Strict structured axiom policy `(axiom, declaring module)` parsed from
`"axioms"`. -/
def axiomPolicyOf (j : Json) : IO (Array (Name × Name)) := do
  let raw ← field (α := Array (String × String)) j "axioms"
  raw.mapM fun (a, m) => do
    let some an := parseCanonicalName? .userDecl a
      | fail s!"[malformedDeclName] invalid axiom policy name {a.quote}"
    let some mn := parseCanonicalName? .module m
      | fail s!"[malformedModuleName] invalid axiom policy module {m.quote}"
    pure (an, mn)

/-- Component-wise axiom policy membership (never through `Name.toString`). -/
def structuredAxiomAllowed (policy : Array (Name × Name)) (n m : Name) : Bool :=
  nameComponentsWellFormed .userDecl n && validModuleName m &&
    policy.any fun (pn, pm) => pn == n && pm == m

/-- `m` is a well-formed module whose root component is `r` (`allowBare` admits
`m == r`); immune to `Name.num`, embedded dots, and `✝` / `_hyg` / `?` escaping
kill-switches. -/
def hasModRoot (r : Name) (m : Name) (allowBare : Bool := false) : Bool :=
  validModuleName m && m.getRoot == r && (allowBare || m != r)

def isStdlibMod (m : Name) : Bool :=
  hasModRoot `Init m true || hasModRoot `Std m true

def graph (env : Environment) : Json :=
  Json.mkObj <| (env.header.modules.zip env.header.moduleData).toList.map fun (m, d) =>
    (m.module.toString, toJson d.imports)

def graphFor (env : Environment) (tracked : Array Name) : Json :=
  Json.mkObj <| (env.header.modules.zip env.header.moduleData).toList.filterMap fun (m, d) =>
    if tracked.contains m.module then some (m.module.toString, toJson d.imports) else none

def importEnv (j : Json) (roots : Array Name) (extensions := false)
    (level : OLeanLevel := .private) : IO Environment := do
  let arts ← artifacts j
  -- Admitted project/locked modules resolve strictly through `arts`; standard
  -- library modules (`Init.*`, `Std.*`) resolve from the pinned `sysroot`
  -- initialized by `initSearchPath`, and any non-stdlib/unadmitted module is
  -- rejected by complete-DAG admission and `audit` / `downstreamAudit`.
  if extensions then unsafe enableInitializersExecution
  let env ← importModules (roots.map fun n => {module := n}) {}
    (trustLevel := 0) (plugins := #[]) (loadExts := extensions)
    (level := level) (arts := arts)
  unless env.header.modules.size == env.header.moduleData.size do
    throw <| IO.userError "module/data array alignment failure"
  return env.setExporting false

def validateGraph (j : Json) (env : Environment) (tracked : Array Name) : IO Unit := do
  let expected ← field (α := Json) j "graph"
  unless graphFor env tracked == expected do fail "compiled module/import DAG differs from admitted DAG"

def commandKinds : List Name := [
  ``Parser.Command.declaration, ``Parser.Command.namespace, ``Parser.Command.section,
  ``Parser.Command.end, ``Parser.Command.universe, ``Parser.Command.variable,
  ``Parser.Command.open, ``Parser.Command.openScoped, ``Parser.Command.export,
  ``Parser.Command.mutual, ``Parser.Command.in, ``Parser.Command.attribute,
  ``Parser.Command.moduleDoc, ``Parser.Command.set_option, ``Parser.Command.deriving,
  `Lean.Parser.Command.notation, `Lean.Parser.Command.mixfix]

/-- Benign `set_option` names, matched structurally (never through
`toString.startsWith`, so `pp.0`, `«pp.x»`, or `✝`-escaped names never qualify).
-/
def isAllowedOptionName (opt : Name) : Bool :=
  opt == `maxHeartbeats || opt == `maxRecDepth ||
    (nameComponentsWellFormed .option opt && (opt.getRoot == `pp || opt.getRoot == `linter) &&
      opt != `pp && opt != `linter)

partial def atomWithin (s : Syntax) (value : String) : Bool :=
  s.isAtom && s.getAtomVal == value || s.getArgs.any (atomWithin · value)

partial def identWithin (s : Syntax) (value : Name) : Bool :=
  s.isIdent && s.getId == value || s.getArgs.any (identWithin · value)

def allowedAttributeNames : List Name := [
  `simp, `instance, `reducible, `instance_reducible, `semireducible, `irreducible,
  `ext, `grind, `partial_fixpoint_monotone, `inline, `always_inline,
  `specialize, `match_pattern, `coe, `default_instance]

def allowedDerivingClasses : List Name := [
  `DecidableEq, `BEq, `Repr, `Inhabited, `Ord, `Hashable, `ToString, `Nonempty]

def inspectAttribute (s : Syntax) : IO Unit := do
  let k := s.getKind
  if k == ``Parser.Attr.simple then
    unless allowedAttributeNames.contains s[0].getId do fail s!"unsupported attribute {s[0].getId}"
  else if k != ``Parser.Attr.instance && k != `Lean.Parser.Attr.simp &&
          k != `Lean.Parser.Attr.ext && k != `Lean.Parser.Attr.grind then
    fail s!"unsupported attribute form {k}"

/-- Structural native-evaluation axiom recognition (fail-closed, never gated on
name well-formedness): exact structural `_native` component (never
`toString.splitOn "._native."`, which `«foo._native.bar»` spoofs). -/
def isNativeDecideAxiom (n : Name) : Bool :=
  n == ``Lean.ofReduceBool || n == ``Lean.ofReduceNat || n == ``Lean.trustCompiler ||
    n.components.any (· == `_native)

/-- An admissible provisional native-evaluation axiom reached from a verified
theorem: either a builtin (`Lean.ofReduceBool` / `Lean.ofReduceNat`) from the
standard library, or a generated `native_decide` axiom (exact `_native`
component, final `ax_` component, no universe parameters, type exactly
`@Eq.{1} Bool e Bool.true` for closed non-`Bool.false` `e` over stdlib `Eq` /
`Bool` / `Bool.true`) declared in a `Proof.*` workspace module. -/
def admissibleNativeAxiom (env : Environment) (n modName : Name) (ci : ConstantInfo) : Bool :=
  let stdlibOrigin (c : Name) : Bool :=
    match env.getModuleIdxFor? c with
    | some idx => match env.header.modules[idx]? with
      | some m => isStdlibMod m.module
      | none => false
    | none => false
  ((n == ``Lean.ofReduceBool || n == ``Lean.ofReduceNat) && isStdlibMod modName) ||
  (hasModRoot `Proof modName && compiledDeclNameWellFormed n &&
    n.components.any (· == `_native) &&
    (match n with | .str _ last => last.startsWith "ax_" | _ => false) &&
    ci.levelParams.isEmpty &&
    stdlibOrigin ``Eq && stdlibOrigin ``Bool && stdlibOrigin ``Bool.true &&
    (let ty := ci.type
     ty.isAppOfArity ``Eq 3 &&
       (match ty.getAppFn with | .const _ [lvl] => lvl == Level.one | _ => false) &&
       ty.getAppArgs[0]! == mkConst ``Bool && ty.getAppArgs[2]! == mkConst ``Bool.true &&
       ty.getAppArgs[1]! != mkConst ``Bool.false &&
       !(ty.getAppArgs[1]!.hasFVar || ty.getAppArgs[1]!.hasMVar ||
         ty.getAppArgs[1]!.hasLooseBVars || ty.getAppArgs[1]!.hasLevelParam ||
         ty.getAppArgs[1]!.hasLevelMVar)))

/-! ## Source preflight surface (`google/zerocopy#4492`, `google/zerocopy#4703`) -/

/-- Debug, pointer-identity / reference-count inspection (`Init.Util`),
dynamic-library loading, file-embedding, unchecked-cast, and
`autoParam`/`optParam` identifiers. -/
def forbiddenPureIdentifiers : List Name := [
  `dbgTrace, `dbgTraceVal, `dbgTraceIfShared, `dbgStackTrace, `dbgStackTraceIf, `dbgSleep,
  `lean_dbg_trace, `lean_dbg_trace_if_shared, `lean_dbg_stack_trace, `lean_dbg_sleep,
  `withPtrAddr, `withPtrEq, `withPtrEqDecEq, `ptrAddrUnsafe, `withPtrAddrUnsafe, `withPtrEqUnsafe,
  `ptrEq, `ptrEqList, `isExclusiveUnsafe, `lean_ptr_addr, `lean_is_exclusive_obj,
  `loadDynlib, `loadPlugin, `Lean.loadDynlib, `Lean.loadPlugin, `lean_load_dynlib,
  `lean_load_plugin, `lean_dynlib_load, `lean_dynlib_get, `lean_dynlib_symbol_run_as_init,
  `includeStr, `unsafeCast, `unsafeBaseIO, `unsafeEIO, `unsafeIO, `lcProof, `lcUnreachable,
  `autoParam, `optParam]

/-- Runtime panic primitives and panicking helpers (`google/zerocopy#4703`). -/
def forbiddenRepoPanicIdentifiers : List Name := [
  `panic, `panicCore, `panicWithPos, `panicWithPosWithDecl, `outOfBounds,
  `mkPanicMessage, `mkPanicMessageWithDecl, `String.Pos.sliceOrPanic, `String.Slice.Pos.sliceOrPanic]

/-- Internal `%`-elaborator, debug, panic, and SAT-solver term/tactic kinds. -/
def forbiddenTermKinds : List Name := [
  `Lean.Parser.Term.defaultOrOfNonempty, `Lean.Parser.Term.valueOf, `Lean.Parser.Term.letMVar,
  `Lean.Parser.Term.waitIfTypeMVar, `Lean.Parser.Term.waitIfTypeContainsMVar,
  `Lean.Parser.Term.waitIfContainsMVar, `Lean.Parser.Term.waitForExpectedType,
  `Lean.Parser.Term.clear, `Lean.Parser.Term.noErrorIfUnused, `Lean.Parser.Term.typeOf,
  `Lean.Parser.Term.ensureTypeOf, `Lean.Parser.Term.ensureExpectedType,
  `Lean.Parser.Term.noImplicitLambda, `Lean.Parser.Term.structInstDefault,
  `Lean.Parser.Term.forInMacro, `Lean.Parser.Term.forInMacro', `Lean.Parser.Term.declName,
  `Lean.Parser.Term.withDeclName, `Lean.Parser.Term.includeStr, `Lean.Parser.Term.dbgTrace,
  `Lean.Parser.Term.doDbgTrace, `Lean.Parser.Tactic.dbgTrace, `Lean.Parser.Term.panic,
  `Lean.Parser.Term.unreachable, `Lean.Parser.Term.assert, `Lean.Parser.Term.doIdbg,
  `Lean.Parser.Tactic.bvDecide, `Lean.Parser.Tactic.bvDecide',
  `Lean.Parser.Tactic.bvNormalize, `Lean.Parser.Tactic.bvCheck]

/-- Strip every leading `_root_` component (fuel-bounded by the component
count). -/
def stripLeadingRoot (n : Name) : Name :=
  let rec go : List (String ⊕ Nat) → List (String ⊕ Nat)
    | .inl "_root_" :: rest => go rest
    | ps => ps
  (go (namePartsOf n [])).foldl (fun acc p => match p with
    | .inl s => acc.str s | .inr k => acc.num k) .anonymous

/-- Strip leading `_root_` and canonical `_private.<mod>.<idx>` prefixes to a
bounded fixpoint. -/
def stripRootAndPrivate (n : Name) : Name :=
  let rec go : Nat → List (String ⊕ Nat) → List (String ⊕ Nat)
    | 0, ps => ps
    | fuel + 1, .inl "_root_" :: rest => go fuel rest
    | fuel + 1, .inl "_private" :: rest =>
      let rec dropPriv : List (String ⊕ Nat) → Option (List (String ⊕ Nat))
        | .inl _ :: xs => dropPriv xs
        | .inr _ :: xs => some xs
        | [] => none
      match dropPriv rest with
      | some after => go fuel after
      | none => .inl "_private" :: rest
    | _, ps => ps
  (go 16 (namePartsOf n [])).foldl (fun acc p => match p with
    | .inl s => acc.str s | .inr k => acc.num k) .anonymous

def hasRootComponent (n : Name) : Bool := n.components.any (· == `_root_)

/-- Kernel-accelerated primitive names in Lean's C++ reducer (`reduce_nat` and
`reduce_string`): non-stdlib modules may never declare them. -/
def kernelAcceleratedNames : List Name :=
  [`Nat.zero, `Nat.succ, `Nat.add, `Nat.sub, `Nat.mul, `Nat.pow, `Nat.gcd,
   `Nat.mod, `Nat.div, `Nat.beq, `Nat.ble, `Nat.land, `Nat.lor, `Nat.xor,
   `Nat.shiftLeft, `Nat.shiftRight, `String.ofList]

/-- Panic primitives, `sliceOrPanic` helpers, and every `'!'`-containing helper.
-/
def isForbiddenRepoPanicRef (n : Name) : Bool :=
  let u := stripRootAndPrivate n
  forbiddenRepoPanicIdentifiers.contains u ||
    u.components.any fun
      | .str .anonymous seg => seg.contains '!' || seg == "sliceOrPanic"
      | _ => false

/-- Pure `Init.*` helper namespaces under the `Lean` root that surfaces may
name. -/
def isAllowedLeanHelperTarget (n : Name) : Bool :=
  [`Lean.opaqueId, `Lean.injEq_helper, `Lean.Arrow, `Lean.arrow_congr, `Lean.arrow_congr_left,
   `Lean.arrow_congr_right, `Lean.arrow_true, `Lean.arrow_true_congr, `Lean.true_arrow,
   `Lean.true_arrow_congr, `Lean.true_arrow_congr_left, `Lean.true_arrow_congr_right,
   `Lean.false_arrow, `Lean.false_arrow_congr, `Lean.instForInLoopUnitOfMonad,
   `Lean.instGetElemRArrayNatTrue].contains n ||
    [`Lean.Loop, `Lean.Order, `Lean.Grind, `Lean.Omega, `Lean.RArray, `Lean.Data.AC, `Lean.Sym].any
      fun pre => pre == n || pre.isPrefixOf n

def forbiddenRootNamespaces : List Name := [`Lean, `Lake, `IO, `BaseIO, `EIO, `EST, `ST, `Task, `System]

/-- Effectful, metaprogramming, and system namespaces that may not be opened,
exported from, or targeted by attributes. -/
def isForbiddenNamespace (ns : Name) : Bool :=
  let u := stripRootAndPrivate ns
  (forbiddenRootNamespaces.contains u.getRoot && !(u.getRoot == `Lean && isAllowedLeanHelperTarget u)) ||
    [`Init.Meta, `Init.System, `Std.Internal, `Std.Async, `Std.Http].any
      (fun pre => pre == u || pre.isPrefixOf u)

/-- Directly forbidden imports (`Init.Meta*`, `Init.System*`, umbrella `Std`,
`Std.Internal*`, `Std.Async*`, `Std.Http*`, `Lean*`, `Lake*`), preserving
`Std.Do` and `Std.Data.*`. -/
def isForbiddenImport (m : Name) : Bool :=
  let r := m.getRoot
  r == `Lean || r == `Lake || m == `Std ||
    [`Init.Meta, `Init.System, `Std.Internal, `Std.Async, `Std.Http].any
      (fun pre => pre == m || pre.isPrefixOf m)

/-- Target-root namespaces reserved for verification targets and the audit
tooling itself. -/
def reservedRepoTargetDeclRoots : List Name :=
  [`Expected, `Captured, `Proof, `IncorrectnessCheck, `IncorrectnessExpected, `Spec, `Specs,
   `SpecPreflight, `TrustedBoundary]

/-- `Proof` is admitted only in `Proof.*` modules and `Specs` only in `Specs.*`
modules. Strips leading `_root_` and `_private.<mod>.0` so private declarations
cannot squat reserved roots. -/
def reservedRootSquat (m n : Name) : Bool :=
  let r := (stripRootAndPrivate n).getRoot
  reservedRepoTargetDeclRoots.contains r &&
    !((r == `Proof && m.getRoot == `Proof) || (r == `Specs && m.getRoot == `Specs))

/-- `unsafe`, `partial`, codegen-companion, or `partial def` (opaque + partial
`_unsafe_rec`) constant of `env`. -/
def isUnsafeOrPartialConst (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some ci =>
    ci.isUnsafe || ci.isPartial || (match n with | .str _ "_unsafe_rec" => true | _ => false) ||
      (ci matches .opaqueInfo _ &&
        (match env.find? (n.str "_unsafe_rec") with
         | some sib => sib.isPartial || sib.isUnsafe
         | none => false))
  | none => false

structure PreflightScope where
  isNamespace : Bool
  header : String

/-- Conservative lexical state for source preflight: the scope stack (innermost
first), every namespace ever opened (never removed within the current scope),
and every `open ... (x)` / `renaming` / `export` alias. -/
structure PreflightState where
  scopes : List PreflightScope := []
  opens : List Name := []
  aliases : List (Name × Name) := []

def PreflightState.currNs (st : PreflightState) : Name :=
  st.scopes.reverse.foldl (fun acc s => if s.isNamespace then acc.str s.header else acc) .anonymous

def namespacePrefixes : Name → List Name
  | .anonymous => []
  | n@(.str p _) => n :: namespacePrefixes p
  | n@(.num p _) => n :: namespacePrefixes p

/-- Every name `id` could resolve to under the conservative state `st`. -/
def resolutionCandidates (st : PreflightState) (id : Name) : List Name :=
  if id.getRoot == `_root_ then [stripLeadingRoot id]
  else
    -- (Duplicates are harmless for the membership checks of every caller.)
    let scope := (namespacePrefixes st.currNs).map (Name.appendCore · id)
    let opened := st.opens.map (Name.appendCore · id)
    let aliased := st.aliases.filterMap fun (a, t) =>
      if a == id then some t
      else if a.isPrefixOf id then some (Name.appendCore t (id.replacePrefix a .anonymous))
      else none
    id :: scope ++ opened ++ aliased

/-- Bare `panic` / `outOfBounds` also name user constructors and `cases`
alternatives throughout the corpus (`Trusted.Effect.Outcome.panic`,
`| panic => ...`), which source preflight cannot disambiguate without
elaboration; they are rejected only when written `_root_`-qualified, while the
compiled audit rejects every resolved reference to the toolchain panic helpers.
-/
def isAmbiguousBarePanicName (val : Name) : Bool :=
  val == `panic || val == `outOfBounds

/-- Roots under which `isForbiddenNamespace` can hold (it strips `_root_` /
`_private` and tests effectful roots plus `Init.*` / `Std.*` prefixes). -/
def forbiddenNamespaceRootCandidates : NameSet :=
  ([`Init, `Std, `_root_, `_private] ++ forbiddenRootNamespaces).foldl (·.insert ·) {}

def forbiddenPureIdentifierSet : NameSet :=
  forbiddenPureIdentifiers.foldl (·.insert ·) {}

/-- Final components of every forbidden pure / panic identifier. -/
def forbiddenLastComponents : NameSet :=
  (forbiddenPureIdentifiers ++ forbiddenRepoPanicIdentifiers).foldl (init := {}) fun acc n =>
    match n with
    | .str _ s => acc.insert (Name.mkSimple s)
    | _ => acc

/-- Exact pre-filter for `isForbiddenRepoPanicRef` (stripping prefixes never
changes the final component). -/
def mayBePanicRef (c : Name) : Bool :=
  match c with
  | .str _ s => forbiddenLastComponents.contains (Name.mkSimple s) || c.components.any fun
      | .str .anonymous seg => seg.contains '!' || seg == "sliceOrPanic"
      | _ => false
  | _ => true

/-- Exact precomputed index of unsafe / partial constants in `parserEnv`
(their full names and final components), built once per `parserEnv` so
`checkIdentRef` avoids per-identifier `env.find?` lookups and candidate
allocations. -/
structure PreflightIndex where
  unsafeOrPartial : NameSet := {}
  unsafeLastComps : NameSet := {}

def buildPreflightIndex (env : Environment) : PreflightIndex := Id.run do
  let mut up : NameSet := {}
  let mut last : NameSet := {}
  for data in env.header.moduleData do
    for ci in data.constants do
      let n := ci.name
      if isUnsafeOrPartialConst env n then
        up := up.insert n
        if let .str _ s := n then last := last.insert (Name.mkSimple s)
  return { unsafeOrPartial := up, unsafeLastComps := last }

def PreflightState.hasForbiddenRootScope (st : PreflightState) : Bool :=
  forbiddenNamespaceRootCandidates.contains st.currNs.getRoot ||
    st.opens.any fun o => forbiddenNamespaceRootCandidates.contains o.getRoot

def PreflightState.aliasMatchesRoot (st : PreflightState) (val : Name) : Bool :=
  !st.aliases.isEmpty &&
    let vr := val.getRoot
    st.aliases.any fun (a, _) => a.getRoot == vr

/-- Exact O(1) prefilter: if `false`, no candidate in `resolutionCandidates` can
match `forbiddenPureIdentifierSet`, `isForbiddenNamespace`,
`idx.unsafeOrPartial`, or `isForbiddenRepoPanicRef`. -/
def mayHitAnyForbidden (idx : PreflightIndex) (st : PreflightState) (val : Name) : Bool :=
  st.hasForbiddenRootScope ||
  forbiddenNamespaceRootCandidates.contains val.getRoot ||
  st.aliasMatchesRoot val ||
  match val with
  | .str _ s =>
    let mk := Name.mkSimple s
    forbiddenLastComponents.contains mk || idx.unsafeLastComps.contains mk ||
      val.components.any fun
        | .str .anonymous seg => seg.contains '!' || seg == "sliceOrPanic"
        | _ => false
  | _ => true

def checkIdentRef (idx : PreflightIndex) (st : PreflightState) (val : Name)
    (allowedFieldOrCtor? : Option Name) : IO Unit := do
  unless mayHitAnyForbidden idx st val do return
  for cand in resolutionCandidates st val do
    if forbiddenPureIdentifierSet.contains cand then
      fail s!"[forbiddenPureOrUtilIdent] disallowed reference {val}"
    if forbiddenNamespaceRootCandidates.contains cand.getRoot && isForbiddenNamespace cand then
      fail s!"[forbiddenNamespaceRef] disallowed forbidden-namespace reference {val} ({cand})"
    if idx.unsafeOrPartial.contains cand then
      fail s!"[forbiddenNamespaceRef] disallowed unsafe/partial reference {val} ({cand})"
    if mayBePanicRef cand && isForbiddenRepoPanicRef cand &&
        allowedFieldOrCtor? != some (stripLeadingRoot val) &&
        !(isAmbiguousBarePanicName val && cand == val) then
      fail s!"[forbiddenPanicRef] disallowed panicking reference {val}"

/-- Validate a declared (or nested `let rec` / `where` / constructor / alias)
name: every segment is a valid identifier (no guillemets, embedded `.`/`/`/NUL,
`✝`, or reserved internals), no embedded `_root_` (outside the exact two-entry
`Anneal.Scalars` carve-out), and no squatting of reserved target, stdlib,
effectful, or kernel-accelerated names. -/
def checkDeclaredName (moduleName currNs id : Name) (primary : Bool) : IO Unit := do
  let ps := namePartsOf id []
  let leadingRoot := ps.head? == some (.inl "_root_")
  let rest := if leadingRoot then ps.drop 1 else ps
  if rest.isEmpty || rest.any (fun
      | .inl s => !identSegmentOk s true
      | .inr _ => true) then
    fail s!"[malformedRootOrPrivate] malformed declaration name {id}"
  let effective := if leadingRoot then stripLeadingRoot id else if primary then currNs ++ id else id
  if hasRootComponent (stripLeadingRoot effective) && !scalarsRootCarveOut moduleName effective then
    fail s!"[malformedRootOrPrivate] declaration {effective} embeds forbidden _root_"
  let er := effective.getRoot
  if (leadingRoot || primary) &&
      (reservedRootSquat moduleName effective ||
        er == `Init || er == `Std || er == `Lean || er == `Lake ||
        forbiddenRootNamespaces.contains er ||
        kernelAcceleratedNames.contains effective) then
    fail s!"[reservedRootSquat] cannot declare {effective} in reserved target or kernel namespace {er}"

/-- Validate one `open` declaration node, returning the extended state. -/
def applyOpenDecl (env : Environment) (moduleName : Name) (st : PreflightState) (openDecl : Syntax) :
    IO PreflightState := do
  let k := openDecl.getKind
  -- Return ALL matching namespace candidates (do NOT drop namespaces already in
  -- `st.opens`, otherwise a second `open Array (mapMUnsafe)` or
  -- `open Array renaming mapMUnsafe -> benign` after `open Array` would skip
  -- item validation and alias recording!).
  let nsCands (id : Name) : IO (List Name) := do
    if hasRootComponent (stripLeadingRoot id) then
      fail s!"[malformedScope] malformed open namespace {id}"
    let cs := resolutionCandidates st id
    for c in cs do
      if isForbiddenNamespace c then
        fail s!"[forbiddenNamespaceRef] cannot open forbidden namespace {c}"
    let inScope := (namespacePrefixes st.currNs).map (· ++ id)
    return cs.filter fun c => c == stripLeadingRoot id || inScope.contains c || env.isNamespace c
  let addOpen (opens : List Name) (c : Name) : List Name :=
    if opens.contains c then opens else c :: opens
  let checkItem (full : Name) : IO Unit := do
    if isForbiddenNamespace full || forbiddenPureIdentifiers.contains full ||
        isForbiddenRepoPanicRef full || isUnsafeOrPartialConst env full then
      fail s!"[forbiddenNamespaceRef] disallowed open item {full}"
  if k == ``Parser.Command.openSimple || k == ``Parser.Command.openScoped then
    let ids := (if k == ``Parser.Command.openSimple then openDecl[0] else openDecl[1]).getArgs.filter (·.isIdent)
    let mut st' := st
    for idStx in ids do
      for c in ← nsCands idStx.getId do
        st' := { st' with opens := addOpen st'.opens c }
    return st'
  else if k == ``Parser.Command.openOnly || k == ``Parser.Command.openHiding then
    let nsId := openDecl[0].getId
    let cs ← nsCands nsId
    let mut st' := st
    let items := openDecl[2].getArgs.filter (·.isIdent)
    for c in cs do
      if k == ``Parser.Command.openHiding then
        st' := { st' with opens := addOpen st'.opens c }
      else
        for it in items do
          checkItem (c ++ it.getId)
          st' := { st' with aliases := (it.getId, c ++ it.getId) :: st'.aliases }
    return st'
  else if k == ``Parser.Command.openRenaming then
    let nsId := openDecl[0].getId
    let cs ← nsCands nsId
    let mut st' := st
    for item in openDecl[2].getArgs do
      let fromId := item[0].getId
      let toId := item[2].getId
      if hasRootComponent toId then
        fail s!"[malformedScope] malformed open renaming alias {toId}"
      checkDeclaredName moduleName .anonymous toId true
      if forbiddenPureIdentifiers.contains toId || isForbiddenRepoPanicRef toId ||
          isForbiddenNamespace toId then
        fail s!"[forbiddenNamespaceRef] disallowed open renaming alias {toId}"
      for c in cs do
        checkItem (c ++ fromId)
        st' := { st' with aliases := (toId, c ++ fromId) :: st'.aliases }
    return st'
  else
    fail s!"[forbiddenNamespaceRef] unsupported open form {k}"

/-- Identifier references (forbidden `Init.Util` / debug / cast / `autoParam` /
forbidden-namespace / unsafe-const identifiers and panic helpers, admitting
`{ panic := ... }`, `(x).panic`, and `.outOfBounds` slots), with term- and
tactic-level `open ... in` validated and scoped (fuel-bounded by syntax depth).
-/
def checkIdentRefs (env : Environment) (idx : PreflightIndex) (moduleName : Name)
    (cache? : Option (IO.Ref NameSet) := none) :
    Nat → PreflightState → Syntax → Option Name → IO Unit
  | 0, _, _, _ => fail "[malformedScope] syntax nesting exceeds the preflight fuel"
  | fuel + 1, st, stx, allowed? => do
    match stx with
    | .ident _ _ val _ =>
      -- `cache?` memoizes identifiers already validated under the unchanged
      -- state `st` with no field/constructor exemption.
      match cache?, allowed? with
      | some cache, none =>
        unless (← cache.get).contains val do
          checkIdentRef idx st val none
          cache.modify (·.insert val)
      | _, _ => checkIdentRef idx st val allowed?
    | .node _ k args =>
      if (k == ``Parser.Term.open || k == `Lean.Parser.Tactic.open) && args.size == 4 then
        let st' ← applyOpenDecl env moduleName st args[1]!
        -- The opened state differs from the cached one: validate uncached.
        checkIdentRefs env idx moduleName none fuel st' args[3]! none
      else if k == ``Parser.Term.structInstLVal && args.size ≥ 1 then
        checkIdentRefs env idx moduleName cache? fuel st args[0]! (some `panic)
        for c in args.extract 1 args.size do checkIdentRefs env idx moduleName cache? fuel st c none
      else if k == ``Parser.Term.proj && args.size == 3 then
        checkIdentRefs env idx moduleName cache? fuel st args[0]! none
        checkIdentRefs env idx moduleName cache? fuel st args[2]! (some `panic)
      else if k == ``Parser.Term.dotIdent && args.size == 2 then
        let dotted := args[1]!.getId
        unless dotted == `outOfBounds || dotted == `panic do
          checkIdentRefs env idx moduleName cache? fuel st args[1]! none
      else
        for c in args do checkIdentRefs env idx moduleName cache? fuel st c none
    | _ => pure ()

/-- Identifier of the `declId` node directly under a declaration body (depth ≤
2). -/
def declIdIdent? (decl : Syntax) : Option Name := Id.run do
  for c in decl.getArgs do
    if c.isOfKind ``Parser.Command.declId then return some c[0].getId
    for d in c.getArgs do
      if d.isOfKind ``Parser.Command.declId then return some d[0].getId
  return none

/-- Nested declared identifiers: `let rec` / `where` (`letId`), structure
constructors, and inductive constructors (fuel-bounded). -/
def nestedDeclIdents : Nat → Syntax → Array Name → Array Name
  | 0, _, acc => acc
  | fuel + 1, stx, acc =>
    let acc :=
      if stx.isOfKind ``Parser.Term.letId && stx.getNumArgs ≥ 1 && stx[0].isIdent then acc.push stx[0].getId
      else if stx.isOfKind ``Parser.Command.structCtor && stx.getNumArgs ≥ 2 && stx[1].isIdent then acc.push stx[1].getId
      else if stx.isOfKind ``Parser.Command.ctor && stx.getNumArgs ≥ 4 && stx[3].isIdent then acc.push stx[3].getId
      else acc
    stx.getArgs.foldl (fun a c => nestedDeclIdents fuel c a) acc

def preflightFuel : Nat := 100000

/-- Apply one top-level (or `mutual` / `in`-nested) command to the preflight
state, enforcing structured scopes (`namespace _root_`, `section A.B; end A.B`,
unbalanced / cross-kind `end`), validated `open` / `export` / `attribute`
targets, and declared-name root checks. -/
def applyPreflightCommand (env : Environment) (idx : PreflightIndex) (moduleName : Name)
    (identCache? : Option (IO.Ref NameSet) := none) :
    Nat → PreflightState → Syntax → IO PreflightState
  | 0, _, _ => fail "[malformedScope] command nesting exceeds the preflight fuel"
  | fuel + 1, st, stx => do
    let k := stx.getKind
    if k == ``Parser.Command.in then
      let st1 ← applyPreflightCommand env idx moduleName none fuel st stx[0]
      let _ ← applyPreflightCommand env idx moduleName none fuel st1 stx[2]
      -- `cmd1 in cmd2` scopes `cmd1` strictly to `cmd2`; never leak `st1`
      -- (scopes, opens, or aliases) to subsequent commands.
      return st
    if k == ``Parser.Command.mutual then
      let mut st' := st
      for child in stx[1].getArgs do
        st' ← applyPreflightCommand env idx moduleName none fuel st' child
      -- `mutual ... end` scopes inner opens/declarations to the mutual block.
      return st
    -- Check identifier references inside commands (skipping `open` / `export` /
    -- `namespace` / `section` / `end` / `attribute` / `set_option` whose header
    -- identifiers are validated with exact scope/target rules below).
    if k == ``Parser.Command.declaration || k == ``Parser.Command.variable ||
        k == ``Parser.Command.universe || k == ``Parser.Command.deriving ||
        k == `Lean.Parser.Command.notation || k == `Lean.Parser.Command.mixfix then
      let cache ← match identCache? with | some c => pure c | none => IO.mkRef {}
      checkIdentRefs env idx moduleName (some cache) preflightFuel st stx none
    if k == ``Parser.Command.namespace then
      let id := stx[1].getId
      if hasRootComponent id && !(moduleName == scalarsModule && id == scalarsRootNamespace) then
        fail s!"[malformedScope] namespace {id} escapes through _root_"
      let comps := namePartsOf id []
      if comps.isEmpty || comps.any (fun | .inl s => s.isEmpty || (s != "_root_" && !identSegmentOk s true) | .inr _ => true) then
        fail s!"[malformedScope] malformed namespace {id}"
      let pushed := comps.filterMap fun | .inl s => some ({ isNamespace := true, header := s } : PreflightScope) | .inr _ => none
      let nextSt := { st with scopes := pushed.reverse ++ st.scopes }
      if isForbiddenNamespace id || isForbiddenNamespace nextSt.currNs then
        fail s!"[forbiddenNamespaceRef] cannot open forbidden namespace {id}"
      return nextSt
    if k == ``Parser.Command.section then
      let ids := (collectIdentsOf stx).toList
      match ids with
      | [] => return { st with scopes := { isNamespace := false, header := "" } :: st.scopes }
      | [id] =>
        let comps := namePartsOf id []
        -- Reject multi-segment `section A.B` (which desyncs with `end A.B` /
        -- `end B` across scope kinds).
        if comps.length != 1 || comps.any (fun | .inl s => !identSegmentOk s true | .inr _ => true) then
          fail s!"[malformedScope] malformed or multi-segment section header {id}"
        let pushed := comps.filterMap fun | .inl s => some ({ isNamespace := false, header := s } : PreflightScope) | .inr _ => none
        return { st with scopes := pushed.reverse ++ st.scopes }
      | _ => fail "[malformedScope] malformed section header"
    if k == ``Parser.Command.end then
      let ids := (collectIdentsOf stx).toList
      match ids with
      | [] =>
        match st.scopes with
        | { isNamespace := false, header := "" } :: rest => return { st with scopes := rest }
        | _ => fail "[malformedScope] anonymous end does not close an anonymous section"
      | [id] =>
        let comps := (namePartsOf id []).filterMap fun | .inl s => some s | .inr _ => none
        if comps.length != (namePartsOf id []).length || comps.isEmpty then
          fail s!"[malformedScope] malformed end header {id}"
        let n := comps.length
        if st.scopes.length < n then fail s!"[malformedScope] unbalanced end {id}"
        let closing := (st.scopes.take n).reverse
        unless closing.map (·.header) == comps do
          fail s!"[malformedScope] end {id} does not match the open scopes"
        unless closing.all (·.isNamespace) || closing.all (!·.isNamespace) do
          fail s!"[malformedScope] end {id} closes scopes of different kinds"
        return { st with scopes := st.scopes.drop n }
      | _ => fail "[malformedScope] malformed end header"
    if k == ``Parser.Command.open || k == ``Parser.Command.openScoped then
      return ← applyOpenDecl env moduleName st (if k == ``Parser.Command.open then stx[1] else stx)
    if k == ``Parser.Command.export then
      unless stx.getNumArgs == 5 do fail "[forbiddenExport] unsupported export shape"
      let nsId := stx[1].getId
      if hasRootComponent (stripLeadingRoot nsId) then fail s!"[forbiddenExport] malformed export namespace {nsId}"
      let items := (stx[3].getArgs.filter (·.isIdent)).map (·.getId)
      if items.isEmpty then fail "[forbiddenExport] empty export item list"
      let cands := resolutionCandidates st nsId
      let mut st' := st
      for c in cands do
        if isForbiddenNamespace c then fail s!"[forbiddenExport] cannot export from forbidden namespace {c}"
        for it in items do
          let full := c ++ it
          if isForbiddenNamespace full || forbiddenPureIdentifiers.contains full ||
              isForbiddenRepoPanicRef full || isUnsafeOrPartialConst env full then
            fail s!"[forbiddenExport] disallowed export item {full}"
          if c == stripLeadingRoot nsId || env.isNamespace c then
            st' := { st' with aliases := (it, full) :: (st.currNs ++ it, full) :: st'.aliases }
      for it in items do
        if hasRootComponent it then fail s!"[forbiddenExport] malformed export item {it}"
        let aliasName := st.currNs ++ it
        let ar := aliasName.getRoot
        if ar == `Init || ar == `Std || ar == `Lean || reservedRootSquat moduleName aliasName ||
            kernelAcceleratedNames.contains aliasName || forbiddenRootNamespaces.contains ar ||
            (ar == `Trusted && moduleName.getRoot != `Trusted) then
          fail s!"[forbiddenExport] export alias {aliasName} squats reserved root {ar}"
      return st'
    if k == ``Parser.Command.attribute then
      for idStx in stx[4].getArgs.filter (·.isIdent) do
        for c in resolutionCandidates st idStx.getId do
          if isForbiddenNamespace c || isUnsafeOrPartialConst env c ||
              forbiddenPureIdentifiers.contains c || isForbiddenRepoPanicRef c then
            fail s!"[forbiddenAttributeTarget] attribute target {idStx.getId} resolves to forbidden {c}"
      return st
    if k == ``Parser.Command.declaration || k == `Lean.Parser.Command.notation ||
        k == `Lean.Parser.Command.mixfix || k == ``Parser.Command.deriving then
      let decl := stx[1]
      match (if k == ``Parser.Command.declaration then declIdIdent? decl else none) with
      | some id => checkDeclaredName moduleName st.currNs id true
      | none =>
        -- Anonymous instances, notations, and mixfix declarations generate
        -- constants inside the current namespace: its root must be admissible.
        let r := st.currNs.getRoot
        if !st.currNs.isAnonymous &&
            (hasRootComponent (stripLeadingRoot st.currNs) ||
              reservedRootSquat moduleName st.currNs || r == `Init || r == `Std || r == `Lean ||
              forbiddenRootNamespaces.contains r) then
          fail s!"[reservedRootSquat] cannot generate declarations in reserved namespace {st.currNs}"
      for id in nestedDeclIdents preflightFuel decl #[] do
        checkDeclaredName moduleName st.currNs id false
      return st
    return st
where
  collectIdentsOf (s : Syntax) : Array Name :=
    let rec go : Nat → Syntax → Array Name → Array Name
      | 0, _, acc => acc
      | f + 1, s, acc =>
        let acc := if s.isIdent then acc.push s.getId else acc
        s.getArgs.foldl (fun a c => go f c a) acc
    go 64 s #[]

-- Admission of syntax is a versioned cooperative policy, not a Lean sandbox.
-- A term `unsafe t` can generate a *safe* opaque kernel choice body with a
-- different native implemented_by function. isUnsafe alone does not catch it.
partial def inspectSyntax (s : Syntax) (allowAxioms : Bool := false)
    (allowProvisionalNative : Bool := false) : IO Unit := do
  let k := s.getKind
  if [``Parser.Command.unsafe, ``Parser.Command.partial, ``Parser.Command.meta,
      ``Parser.Command.example, ``Parser.Command.coinductive,
      ``Parser.Term.unsafe,
      `Lean.byElab, `Lean.Parser.Tactic.runTac].contains k then
    fail s!"unsupported source form {k}"
  if forbiddenTermKinds.contains k then
    fail s!"[forbiddenTermKind] unsupported term form {k}"
  if k == `Lean.Parser.Tactic.nativeDecide then
    unless allowProvisionalNative do
      fail s!"unsupported source form {k} (provisional native evaluation requires --provisional)"
  if k == ``Parser.Command.axiom then
    unless allowAxioms do
      fail s!"unsupported source form {k} (axioms are only permitted in Assumptions.* modules)"
  if k == ``Parser.Command.set_option || k == ``Parser.Term.set_option || k == ``Parser.Tactic.set_option then
    let optName := s[1].getId
    unless isAllowedOptionName optName do
      fail s!"unsupported set_option {optName}"
  if k == ``Parser.Command.derivingClass then
    let cls := s[1].getId
    unless allowedDerivingClasses.contains cls do
      fail s!"unsupported deriving class {cls}"
  if k == ``Parser.Term.attrInstance then
    unless s.getArgs.size == 2 do fail "unsupported attribute-operation shape"
    inspectAttribute s[1]
  if k == ``Parser.Command.eraseAttr then
    unless allowedAttributeNames.contains s[1].getId do fail s!"unsupported attribute removal {s[1].getId}"
  if k == `Lean.Parser.Tactic.decide then
    if (identWithin s `native || atomWithin s "native") && !allowProvisionalNative then
      fail "native decide configuration is unsupported"
  for child in s.getArgs do inspectSyntax child allowAxioms allowProvisionalNative

partial def inspectCommand (s : Syntax) (allowAxioms : Bool := false)
    (allowProvisionalNative : Bool := false) : IO Unit := do
  unless commandKinds.contains s.getKind do fail s!"unsupported command {s.getKind}"
  inspectSyntax s allowAxioms allowProvisionalNative
  if s.isOfKind ``Parser.Command.in then
    unless s.getArgs.size == 3 do fail "unsupported command-wrapper shape"
    inspectCommand s[0] allowAxioms allowProvisionalNative
    inspectCommand s[2] allowAxioms allowProvisionalNative
  if s.isOfKind ``Parser.Command.mutual then
    unless s.getArgs.size == 3 do fail "unsupported mutual-block shape"
    for child in s[1].getArgs do inspectCommand child allowAxioms allowProvisionalNative

partial def collectIdents (s : Syntax) (acc : Array Name := #[]) : Array Name :=
  let acc := if s.isIdent then acc.push s.getId else acc
  s.getArgs.foldl (fun a c => collectIdents c a) acc

def inspectSource (parserEnv : Environment) (moduleName : Name) (path : System.FilePath)
    (allowedAxiomModules : Array Name := #[]) (allowProvisionalNative : Bool := false)
    (idx? : Option PreflightIndex := none) : IO Json := do
  unless validModuleName moduleName do
    fail s!"[malformedModuleName] malformed source module name {moduleName}"
  let pfIdx := idx?.getD (buildPreflightIndex parserEnv)
  let text ← IO.FS.readFile path
  let ctx := Parser.mkInputContext text path.toString
  let (header, initial, log) ← Parser.parseHeader ctx
  if log.hasErrors || initial.recovering then fail s!"header parser error in {moduleName}"
  if Elab.HeaderSyntax.isModule header then fail "module headers are unsupported"
  let hasPrelude := atomWithin header.raw "prelude"
  if atomWithin header.raw "public" || atomWithin header.raw "meta" || atomWithin header.raw "all" then
    fail "explicit import modifiers are unsupported"
  let imports := Elab.HeaderSyntax.imports header
  for imp in imports do
    let isImplicitInitMeta := !hasPrelude && imp.module == `Init && !imp.importAll && imp.isExported && imp.isMeta
    if !isImplicitInitMeta && (imp.importAll || imp.isMeta || !imp.isExported) then
      fail "import modifiers are unsupported"
    unless validModuleName imp.module do
      fail s!"[malformedModuleName] malformed import {imp.module}"
    if isForbiddenImport imp.module then
      fail s!"[forbiddenImport] direct import of {imp.module} is forbidden"
  let allowAxioms :=
    hasModRoot `Assumptions moduleName || allowedAxiomModules.contains moduleName
  let allowModProvisional :=
    allowProvisionalNative && hasModRoot `Proof moduleName
  let mut pEnv := parserEnv
  let mut state := initial
  let mut messages := log
  let mut pst : PreflightState := {}
  let identCache ← IO.mkRef ({} : NameSet)
  repeat
    let previous := state.pos
    let (stx, next, nextMessages) := Parser.parseCommand ctx {env := pEnv, options := {}} state messages
    state := next
    messages := nextMessages
    if messages.hasErrors || state.recovering then fail s!"command parser error in {moduleName}"
    if stx.isOfKind ``Parser.Command.eoi then break
    if state.pos <= previous then throw <| IO.userError "parser made no progress"
    inspectCommand stx allowAxioms allowModProvisional
    let prevKey := (pst.scopes.length, pst.opens.length, pst.aliases.length, pst.currNs)
    pst ← applyPreflightCommand parserEnv pfIdx moduleName (some identCache) 64 pst stx
    let nextKey := (pst.scopes.length, pst.opens.length, pst.aliases.length, pst.currNs)
    if nextKey != prevKey then identCache.set {}
    if stx.isOfKind ``Parser.Command.open || stx.isOfKind ``Parser.Command.openScoped then
      for id in collectIdents stx do
        pEnv := Parser.parserExtension.activateScoped pEnv id
  return Json.mkObj [("module", toJson moduleName), ("imports", toJson imports)]

-- Unlike ConstantInfo.getUsedConstantsAsSet, include all recursor-rule bodies,
-- constructor parents, mutual metadata and literal types, as well as types.
def expressionEdges (e : Expr) : IO NameSet := do
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then fail "open expression in stored declaration"
  let mut result := e.getUsedConstantsAsSet
  if (e.find? fun | .lit (.natVal _) => true | _ => false).isSome then
    result := result.insert `Nat
  if (e.find? fun | .lit (.strVal _) => true | _ => false).isSome then
    result := result.insert `String
  return result

def declarationEdges (ci : ConstantInfo) : IO NameSet := do
  let mut result ← expressionEdges ci.type
  if let some value := ci.value? (allowOpaque := true) then
    result := result ++ (← expressionEdges value)
  match ci with
  | .defnInfo v => result := result ++ .ofList v.all
  | .thmInfo v => result := result ++ .ofList v.all
  | .opaqueInfo v => result := result ++ .ofList v.all
  | .inductInfo v => result := result ++ .ofList (v.all ++ v.ctors)
  | .ctorInfo v => result := result.insert v.induct
  | .recInfo v =>
    result := result ++ .ofList v.all
    for rule in v.rules do
      result := (result.insert rule.ctor) ++ (← expressionEdges rule.rhs)
  | _ => pure ()
  return result

def mkCachedDeclarationEdges : IO (ConstantInfo → IO NameSet) := do
  let cache ← IO.mkRef ({} : Std.HashMap Name NameSet)
  return fun ci => do
    if let some cached := (← cache.get)[ci.name]? then
      return cached
    let computed ← declarationEdges ci
    cache.modify (·.insert ci.name computed)
    return computed

def kind (ci : ConstantInfo) : String :=
  match ci with
  | .axiomInfo _ => "axiom" | .defnInfo _ => "definition" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quotient" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

def origin (env : Environment) (n : Name) : IO Name := do
  let some idx := env.getModuleIdxFor? n | fail s!"unknown declaration origin: {n}"
  let some mod := env.header.modules[idx]? | fail s!"invalid module index: {n}"
  return mod.module

def origin? (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  let mod ← env.header.modules[idx]?
  return mod.module

def kernelConstExactEq : ConstantInfo → ConstantInfo → Bool
  | .axiomInfo a, .axiomInfo b => a == b
  | .defnInfo a, .defnInfo b => a == b
  | .thmInfo a, .thmInfo b => a == b
  | .opaqueInfo a, .opaqueInfo b => a == b
  | .inductInfo a, .inductInfo b =>
    a.toConstantVal == b.toConstantVal && a.numParams == b.numParams &&
      a.numIndices == b.numIndices && a.all == b.all && a.ctors == b.ctors &&
      a.numNested == b.numNested && a.isRec == b.isRec && a.isUnsafe == b.isUnsafe &&
      a.isReflexive == b.isReflexive
  | .ctorInfo a, .ctorInfo b => a == b
  | .recInfo a, .recInfo b => a == b
  | _, _ => false

/-- Fresh kernel scratch name for companion and reserved-theorem checks. -/
def freshCheckName (env : Environment) : Name := Id.run do
  let base := `_trusted_boundary_companion_check
  let mut candidate := base
  for i in [0:1000] do
    if !env.contains candidate then return candidate
    candidate := base.appendIndexAfter i
  return base.str "exhausted"

/-- Bounded reachability from `roots` to any predicate `stop` in `env`
(fails closed with `true` on fuel exhaustion). -/
def reachesPred (env : Environment) (roots : NameSet) (stop : Name → Bool) (fuel : Nat) : Bool := Id.run do
  let mut visited : NameSet := {}
  let mut pending := roots.toList
  for _ in [0:fuel] do
    match pending with
    | [] => return false
    | cur :: rest =>
      pending := rest
      if stop cur then return true
      if visited.contains cur then continue
      visited := visited.insert cur
      let some ci := env.checked.get.find? cur | continue
      let mut next := ci.type.getUsedConstantsAsSet
      if let some v := ci.value? (allowOpaque := true) then
        next := next ++ v.getUsedConstantsAsSet
      for d in next do
        if stop d then return true
        unless visited.contains d do
          pending := d :: pending
  return true

/-- A lazily realized reserved theorem (`.eq_def`, `.eq_1`, ...) may be stored
by several audited sibling modules with different valid proofs of the exact
same statement. Accept a non-identical copy only if it is a closed theorem
with matching type/universe parameters, non-circular, free of kernel-native
evaluators, and accepted by the kernel (`addDeclCore`). -/
def reservedTheoremCopyOk (env : Environment) (n : Name) (ref cand : ConstantInfo) : IO Bool := do
  unless Lean.isReservedName env n do return false
  let .thmInfo rv := ref | return false
  let .thmInfo cv := cand | return false
  let closed (e : Expr) := !(e.hasFVar || e.hasMVar || e.hasLooseBVars || e.hasLevelMVar)
  unless rv.type == cv.type && rv.levelParams == cv.levelParams &&
      closed cv.type && closed cv.value do return false
  let fuel := env.checked.get.constants.map₁.size + 65536
  if reachesPred env cv.value.getUsedConstantsAsSet (· == n) fuel then return false
  if reachesPred env (cv.type.getUsedConstantsAsSet ++ cv.value.getUsedConstantsAsSet)
      (fun c => c == ``Lean.reduceBool || c == ``Lean.reduceNat) fuel then return false
  let decl := Declaration.thmDecl {
    name := freshCheckName env, levelParams := cv.levelParams, type := cv.type, value := cv.value }
  match env.toKernelEnv.addDeclCore 0 0 decl none with
  | .ok _ => return true
  | .error _ => return false

/-- Verify that `ci` in `m`'s constant inventory either has primary
    `origin env ci.name == m`, or is a Lean-reserved auxiliary declaration
    (`Lean.isReservedName env ci.name`, e.g., lazily realized `.eq_def` /
    `.eq_k` / `.congr_simp` / `.splitter` theorems) realized by an audited
    sibling module `origMod` in `allowedSiblings`. When `stored` differs from
    `ci` (first-writer `const2ModIdx` vs. last-writer `env.constants`), verify
    BOTH copies via `reservedTheoremCopyOk` and return both proofs' edges so
    callers audit every dependency. -/
def checkInventoryOrigin (env : Environment) (m : Name)
    (allowedSiblings : Name → Bool) (ci : ConstantInfo) : IO NameSet := do
  let origMod ← origin env ci.name
  if origMod != m then
    unless allowedSiblings origMod && Lean.isReservedName env ci.name do
      fail s!"inventory origin mismatch {ci.name}"
  let some stored := env.checked.get.find? ci.name
    | fail s!"missing stored declaration {ci.name}"
  unless kernelConstExactEq stored ci do
    let bothOk ←
      if (← reservedTheoremCopyOk env ci.name stored ci) then
        reservedTheoremCopyOk env ci.name ci stored
      else pure false
    unless bothOk do
      fail s!"stored declaration differs from inventory {ci.name}"
    return (← declarationEdges ci) ++ (← declarationEdges stored)
  return {}

/-! ## Codegen `_unsafe_rec` companions (V3) -/

def isUnsafeRecName : Name → Bool
  | .str _ "_unsafe_rec" => true
  | _ => false

/-- Does `c` name a recursion/fixpoint combinator emitted by Lean's equation
compiler? -/
def isRecursionCombinator (env : Environment) (c : Name) : Bool :=
  c == ``WellFounded.fix || c == ``WellFounded.Nat.fix || c == ``WellFounded.fixF ||
  c == ``Acc.rec || (`Lean.Order).isPrefixOf c ||
  (match c with
   | .str p s =>
     (s == "brecOn" || s.startsWith "brecOn_" || s == "binductionOn") &&
       (env.find? p matches some (.inductInfo _))
   | _ => false)

/-- All `Nat`/`String` literals of `e` (fuel-bounded; `none` on exhaustion so
callers fail closed). -/
def exprLiterals (e : Expr) (fuel : Nat := 400000) : Option (Std.HashSet Literal) := Id.run do
  let mut lits : Std.HashSet Literal := {}
  let mut seen : Std.HashSet Expr := {}
  let mut stack : List Expr := [e]
  for _ in [0:fuel] do
    match stack with
    | [] => return some lits
    | x :: rest =>
      stack := rest
      if seen.contains x then continue
      seen := seen.insert x
      match x with
      | .lit l => lits := lits.insert l
      | .app f a => stack := f :: a :: stack
      | .lam _ t b _ | .forallE _ t b _ => stack := t :: b :: stack
      | .letE _ t v b _ => stack := t :: v :: b :: stack
      | .mdata _ b | .proj _ _ b => stack := b :: stack
      | _ => pure ()
  return none

/-- Is `ci` (stored in `modName`) a genuine equation-compiler codegen companion
`p._unsafe_rec` of a total, safe, recursive definition `p`? Mirrors
`OleanEnvAuditor.genuineCompanion`: the parent is a safe `.defnInfo` (so real
single and mutual `partial def`s, whose parents are `opaque`, never qualify),
type / universe parameters agree, the declaration is closed, the companion block
is exactly the parent block suffixed by `_unsafe_rec`, the body calls no foreign
`_unsafe_rec`, every constant and literal of the body already occurs in the
parent's same-module closure, and the kernel accepts the body as a `partial`
definition (`addDecl` catches undeclared `Level.param`s). Anything else is
audited as an ordinary (rejected) `partial` declaration. -/
def isCodegenUnsafeRec (env : Environment) (modName : Name) (ci : ConstantInfo) : IO Bool := do
  let .str parent "_unsafe_rec" := ci.name | return false
  if isUnsafeRecName parent then return false
  let .defnInfo cv := ci | return false
  unless cv.safety == .partial do return false
  let some (.defnInfo pv) := env.checked.get.find? parent | return false
  unless pv.safety == .safe do return false
  unless origin? env ci.name == some modName && origin? env parent == some modName do return false
  unless cv.type == pv.type && cv.levelParams == pv.levelParams do return false
  let closed (e : Expr) := !(e.hasFVar || e.hasMVar || e.hasLooseBVars || e.hasLevelMVar)
  unless closed cv.type && closed cv.value do return false
  unless cv.all.contains ci.name && cv.all == pv.all.map (·.str "_unsafe_rec") do return false
  for comp in cv.all do
    unless origin? env comp == some modName do return false
  for member in pv.all do
    match env.checked.get.find? member with
    | some (.defnInfo mv) =>
      unless mv.safety == .safe && origin? env member == some modName && mv.all == pv.all do
        return false
    | _ => return false
  let bodyConsts := cv.value.getUsedConstants
  unless bodyConsts.any (fun c => isUnsafeRecName c && origin? env c == some modName) do return false
  for c in bodyConsts do
    if isUnsafeRecName c && !cv.all.contains c then return false
  -- Parent uses a recursion combinator (directly or via its same-module
  -- `_unary` / `_mutual`).
  let usesComb (x : ConstantInfo) : Bool :=
    match x.value? (allowOpaque := true) with
    | some v => v.getUsedConstants.any (isRecursionCombinator env)
    | none => false
  let helperUses := #["_unary", "_mutual"].any fun sfx =>
    origin? env (parent.str sfx) == some modName &&
      (match env.checked.get.find? (parent.str sfx) with | some h => usesComb h | none => false)
  unless usesComb (.defnInfo pv) || helperUses do return false
  -- Parent same-module closure containment (constants and literals).
  let mut visited : NameSet := NameSet.empty.insert parent
  let mut pending : List Name := [parent]
  let mut pConsts : NameSet := NameSet.empty.insert parent
  let mut pLits : Std.HashSet Literal := {}
  let mut done := false
  for _ in [0:65536] do
    match pending with
    | [] => done := true; break
    | cur :: rest =>
      pending := rest
      if let some xci := env.checked.get.find? cur then
        if let some xv := xci.value? (allowOpaque := true) then
          let some ls := exprLiterals xv | return false
          pLits := ls.fold (·.insert ·) pLits
          for c in xv.getUsedConstants do
            pConsts := pConsts.insert c
            if !visited.contains c && origin? env c == some modName then
              visited := visited.insert c
              pending := c :: pending
  unless done do return false
  for c in bodyConsts do
    unless pConsts.contains c || cv.all.contains c do return false
  let some cLits := exprLiterals cv.value | return false
  for l in cLits do
    unless pLits.contains l do return false
  -- Kernel check of the companion body as a fresh `partial` definition.
  let decl := Declaration.mutualDefnDecl [{
    name := freshCheckName env, levelParams := cv.levelParams, type := cv.type, value := cv.value,
    hints := .opaque, safety := .partial }]
  match env.toKernelEnv.addDeclCore 0 0 decl none with
  | .ok _ => return true
  | .error _ => return false

/-- A `partial def` in disguise: an `opaque` whose `_unsafe_rec` codegen sibling
is `partial` / `unsafe` (its compiled code is not the kernel's opaque body). -/
def isPartialDefOpaque (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  ci matches .opaqueInfo _ &&
    (match env.checked.get.find? (n.str "_unsafe_rec") with
     | some sib => sib.isPartial || sib.isUnsafe
     | none => false)

def closure (lookup : Name → IO ConstantInfo) (provenance : Name → IO Name)
    (allowed : Array Name) (axioms : Array (Name × Name)) (roots : Array Name)
    (edgesOf : ConstantInfo → IO NameSet := declarationEdges)
    (isPartialDef : Name → ConstantInfo → Bool := fun _ _ => false) :
    IO (Array Name × Nat) := do
  let mut pending := roots.toList
  let mut visited : NameSet := {}
  let mut reachedAxioms : NameSet := {}
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if !visited.contains n then
      visited := visited.insert n
      let m ← provenance n
      unless allowed.contains m || isStdlibMod m do fail s!"foreign dependency {n} from {m}"
      let ci ← lookup n
      if ci.isUnsafe || ci.isPartial || isPartialDef n ci then
        fail s!"dependency on unsafe/partial declaration {n} from {m}"
      if ci.isAxiom then
        unless structuredAxiomAllowed axioms n m do fail s!"unapproved axiom {n} from {m}"
        reachedAxioms := reachedAxioms.insert n
      pending := (← edgesOf ci).toList ++ pending
  return (reachedAxioms.toArray.qsort Name.lt, visited.size)

/-- Enforce Statement (`ci.type`) vs. Proof (`ci.value?`) Origin Separation:
    Starting from `ci.type` of a claim theorem `rootName`, walk all referenced
    constants (unfolding intermediate definitions in `unfoldModules` such as
    `Mir.<Item>.claim`, while stopping at `trusted ++ foundation`), and reject
    any constant whose module origin belongs to `forbiddenInType` (`theory/`). -/
def checkStatementOrigins (lookup : Name → IO ConstantInfo) (provenance : Name → IO Name)
    (forbiddenInType : Array Name) (unfoldModules : Array Name)
    (rootName : Name) (rootType : Expr)
    (edgesOf : ConstantInfo → IO NameSet := declarationEdges) : IO Unit := do
  let initial ← expressionEdges rootType
  let mut pending := initial.toList
  let mut visited : NameSet := {}
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if !visited.contains n then
      visited := visited.insert n
      let m ← provenance n
      if forbiddenInType.contains m then
        fail s!"theorem statement of {rootName} depends on untrusted theory declaration {n} from {m}"
      if unfoldModules.contains m then
        let ci ← lookup n
        pending := (← edgesOf ci).toList ++ pending

/-! ## Compiled module surface and names (V2, V4) -/

def privateExtName (modParts : List String) (rest : List String) : Name :=
  rest.foldl Name.str ((mkNameOfParts ("_private" :: modParts)).num 0)

/-- Corpus-calibrated extensions whose non-empty `ModuleData.entries` audited
modules may carry (no compiler-override, parser, macro, delaborator, or simproc
extension). -/
def allowedCompiledExtensions : NameSet :=
  let plain : List Name := [
    `Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt, `Lean.Compiler.LCNF.baseExt,
    `Lean.Compiler.LCNF.impureSigExt, `Lean.Compiler.LCNF.monoExt, `Lean.Compiler.LCNF.monoTypeExt,
    `Lean.Compiler.LCNF.specExtension, `Lean.Compiler.inlineAttrs,
    `Lean.Elab.PartialFixpoint.eqnInfoExt, `Lean.Elab.Structural.eqnInfoExt, `Lean.Elab.Term.elabAsElim,
    `Lean.Elab.WF.eqnInfoExt, `Lean.IR.declMapExt, `Lean.Meta.Ext.extExtension, `Lean.Meta.Grind.grindExt,
    `Lean.Meta.Match.Extension.extension, `Lean.Meta.Monotonicity.monotoneExt,
    `Lean.Meta.completionBlackListExt, `Lean.Meta.congrKindsExt, `Lean.Meta.funIndInfoExt,
    `Lean.Meta.instanceExtension, `Lean.Meta.defaultInstanceExtension, `Lean.Meta.matcherLikeExt,
    `Lean.Meta.simpExtension, `Lean.aliasExtension, `Lean.auxRecExt, `Lean.backwardDefeqAttr,
    `Lean.classExtension, `Lean.declRangeExt, `Lean.defeqAttr, `Lean.deprecatedModuleExt,
    `Lean.docStringExt, `Lean.matchPatternAttr, `Lean.noConfusionExt, `Lean.noncomputableExt,
    `Lean.projectionFnInfoExt, `Lean.protectedExt, `recExt, `reducibilityCore, `sineQueNon,
    `symbolFrequency]
  let priv : List Name := [
    privateExtName ["Lean", "AuxRecursor"] ["Lean", "sparseCasesOnExt"],
    privateExtName ["Lean", "Compiler", "LCNF", "MonoTypes"] ["Lean", "Compiler", "LCNF", "trivialStructureInfoExt"],
    privateExtName ["Lean", "Compiler", "LCNF", "Specialize"] ["Lean", "Compiler", "LCNF", "Specialize", "specCacheExt"],
    privateExtName ["Lean", "Compiler", "LCNF", "ToImpureType"] ["Lean", "Compiler", "LCNF", "ctorLayoutExt"],
    privateExtName ["Lean", "Compiler", "LCNF", "ToImpureType"] ["Lean", "Compiler", "LCNF", "impureTrivialStructureInfoExt"],
    privateExtName ["Lean", "Compiler", "LCNF", "ToImpureType"] ["Lean", "Compiler", "LCNF", "impureTypeExt"],
    privateExtName ["Lean", "Compiler", "MetaAttr"] ["Lean", "metaExt"],
    privateExtName ["Lean", "Compiler", "ModPkgExt"] ["Lean", "modPkgExt"],
    privateExtName ["Lean", "DocString", "Extension"] ["Lean", "moduleDocExt"],
    privateExtName ["Lean", "ExtraModUses"] ["Lean", "extraModUses"],
    privateExtName ["Lean", "Meta", "Constructions", "SparseCasesOn"] ["Lean", "Meta", "sparseCasesOnInfoExt"],
    privateExtName ["Lean", "Meta", "MethodSpecs"] ["Lean", "methodSpecsAttr"],
    privateExtName ["Lean", "Namespace"] ["Lean", "namespacesExt"],
    privateExtName ["Lean", "OriginalConstKind"] ["Lean", "privateConstKindsExt"],
    privateExtName ["Lean", "Structure"] ["Lean", "structureExt"],
    privateExtName ["Lean", "Util", "CollectAxioms"] ["Lean", "exportedAxiomsExt"]]
  (plain ++ priv).foldl (·.insert ·) {}

def metaExtName : Name :=
  privateExtName ["Lean", "Compiler", "MetaAttr"] ["Lean", "metaExt"]

def forbiddenCompiledIdentifiers : List Name :=
  forbiddenPureIdentifiers ++ forbiddenRepoPanicIdentifiers

/-- Compiled surface target forbidden by namespace or identifier (strips
leading `_root_` and `_private.<mod>.0`). -/
def isForbiddenCompiledTarget (n : Name) : Bool :=
  let u := stripRootAndPrivate n
  isForbiddenNamespace u || forbiddenCompiledIdentifiers.contains u || isForbiddenRepoPanicRef u

/-- Is `n` an `autoParam` tactic helper name (`_auto_<N>(_<M>)*` or `_autoParam`
final component)? -/
def isAutoParamHelperName (n : Name) : Bool :=
  match stripRootAndPrivate n with
  | .str _ "_autoParam" => true
  | .str _ s =>
    match s.dropPrefix? "_auto_" with
    | some rest =>
      let parts := rest.copy.splitOn "_"
      !parts.isEmpty && parts.all fun seg => !seg.isEmpty && seg.all Char.isDigit
    | none => false
  | _ => false

/-- Pure fuel-bounded decoder for `Lean.Syntax` literal constructor trees
emitted by `Lean.Elab.Term.quoteAutoTactic` (`google/zerocopy#4492`). -/
def decodePureAutoNat? : Expr → Option Nat
  | .lit (.natVal n) => some n
  | .app (.app (.app (.const ``OfNat.ofNat [.zero]) (.const ``Nat []))
      (.lit (.natVal n)))
      (.app (.const ``instOfNatNat []) (.lit (.natVal m))) =>
    if n == m then some n else none
  | _ => none

def mkStrArity? : Name → Option Nat
  | ``Lean.Name.mkStr1 => some 1 | ``Lean.Name.mkStr2 => some 2
  | ``Lean.Name.mkStr3 => some 3 | ``Lean.Name.mkStr4 => some 4
  | ``Lean.Name.mkStr5 => some 5 | ``Lean.Name.mkStr6 => some 6
  | ``Lean.Name.mkStr7 => some 7 | ``Lean.Name.mkStr8 => some 8
  | _ => none

def decodePureAutoName? : Nat → Expr → Option Name
  | 0, _ => none
  | fuel + 1, e =>
    match e with
    | .const ``Lean.Name.anonymous [] => some .anonymous
    | .app (.app (.const ``Lean.Name.str []) p) (.lit (.strVal s)) => do
      return .str (← decodePureAutoName? fuel p) s
    | .app (.app (.const ``Lean.Name.num []) p) nE => do
      return .num (← decodePureAutoName? fuel p) (← decodePureAutoNat? nE)
    | _ => do
      let .const fn [] := e.getAppFn | none
      let arity ← mkStrArity? fn
      let args := e.getAppArgs
      guard (args.size == arity)
      let mut acc : Name := .anonymous
      for a in args do
        let .lit (.strVal s) := a | none
        acc := .str acc s
      return acc

def decodePureStringList? : Nat → Expr → Option (List String)
  | 0, _ => none
  | fuel + 1, e =>
    match e with
    | .app (.const ``List.nil [.zero]) (.const ``String []) => some []
    | .app (.app (.app (.const ``List.cons [.zero]) (.const ``String [])) (.lit (.strVal s))) tl => do
      return s :: (← decodePureStringList? fuel tl)
    | _ => none

def decodePurePreresolvedList? : Nat → Expr → Option (List Syntax.Preresolved)
  | 0, _ => none
  | fuel + 1, e =>
    match e with
    | .app (.const ``List.nil [.zero]) (.const ``Lean.Syntax.Preresolved []) => some []
    | .app (.app (.app (.const ``List.cons [.zero]) (.const ``Lean.Syntax.Preresolved [])) hd) tl => do
      let item ← match hd with
        | .app (.const ``Lean.Syntax.Preresolved.namespace []) nsE =>
          some (Syntax.Preresolved.namespace (← decodePureAutoName? fuel nsE))
        | .app (.app (.const ``Lean.Syntax.Preresolved.decl []) dE) lsE =>
          some (Syntax.Preresolved.decl (← decodePureAutoName? fuel dE) (← decodePureStringList? fuel lsE))
        | _ => none
      return item :: (← decodePurePreresolvedList? fuel tl)
    | _ => none

def decodePureAutoSyntax? : Nat → Expr → Option Syntax
  | 0, _ => none
  | fuel + 1, e =>
    match e with
    | .const ``Lean.Syntax.missing [] => some .missing
    | .app (.const ``Lean.mkAtom []) (.lit (.strVal val)) => some (Lean.mkAtom val)
    | .app (.app (.const ``Lean.Syntax.atom []) (.const ``Lean.SourceInfo.none [])) (.lit (.strVal val)) =>
      some (.atom .none val)
    | .app (.app (.app (.app (.const ``Lean.Syntax.ident [])
        (.const ``Lean.SourceInfo.none []))
        (.app (.const ``String.toRawSubstring []) (.lit (.strVal raw))))
        valE) prereE => do
      let val ← decodePureAutoName? fuel valE
      let prere ← decodePurePreresolvedList? fuel prereE
      return .ident .none (String.toRawSubstring raw) val prere
    | .app (.app (.app (.const ``Lean.Syntax.node [])
        (.const ``Lean.SourceInfo.none [])) kindE) argsE => do
      let k ← decodePureAutoName? fuel kindE
      let args ← decodeArr fuel argsE #[]
      return .node .none k args
    | _ => none
where
  decodeArr : Nat → Expr → Array Syntax → Option (Array Syntax)
    | 0, _, _ => none
    | f + 1, e, acc =>
      match e with
      | .app (.const ``Array.empty [.zero]) (.const ``Lean.Syntax []) => some acc.reverse
      | .app (.app (.app (.const ``Array.push [.zero]) (.const ``Lean.Syntax [])) arrE) elemE => do
        let elem ← decodePureAutoSyntax? f elemE
        decodeArr f arrE (acc.push elem)
      | _ => none

/-- Extract the module name from a canonical leading `_private.<mod>.0` prefix.
-/
def privatePrefixModule? (n : Name) : Option Name :=
  match namePartsOf n [] with
  | .inl "_private" :: rest =>
    let rec go (ms : List String) : List (String ⊕ Nat) → Option Name
      | .inl s :: xs => go (s :: ms) xs
      | .inr 0 :: _ => if ms.isEmpty then none else some (mkNameOfParts ms.reverse)
      | _ => none
    go [] rest
  | _ => none

def stripTrailingNums : Name → Name
  | .num p _ => stripTrailingNums p
  | n => n

/-- Validate an identifier or `Syntax.Preresolved` target `(cand, fields)`
inside a decoded `autoParam` tactic: well-formed compiled name (no embedded
dots/slashes/invisibles/`Name.num`, allowing trailing numeric tuple projections
such as `h.1` only on raw `.ident` names), no malformed `_root_`/`_private`/
macro scopes, no forbidden private-origin module, no forbidden/unsafe target,
and no forbidden/unsafe field projection `cand ++ f1 ++ ...`. -/
def preresolvedTargetOk (env : Environment) (cand : Name) (fields : List String)
    (allowMacroScopes : Bool := false) : Bool :=
  let c0 := stripLeadingRoot cand
  let cCheck := if allowMacroScopes then stripTrailingNums c0 else c0
  let u := stripRootAndPrivate c0
  let privModBad :=
    if c0.getRoot == `_private then
      match privatePrefixModule? c0 with
      | some pm => isForbiddenImport pm || isForbiddenNamespace pm
      | none => true
    else false
  let embeddedRoot := hasRootComponent u
  let fieldsOk :=
    let rec go (cur : Name) : List String → Bool
      | [] => true
      | f :: fs =>
        let next := cur.str f
        compiledSegmentOk f && !f.contains '!' && f != "sliceOrPanic" && f != "_unsafe_rec" &&
          !isForbiddenCompiledTarget next && !isUnsafeOrPartialConst env next &&
          go next fs
    go u fields && go cand fields
  !c0.isAnonymous && compiledDeclNameWellFormed cCheck &&
    (allowMacroScopes || !c0.hasMacroScopes) && !embeddedRoot && !privModBad &&
    !u.isAnonymous && !isForbiddenCompiledTarget u && !isUnsafeOrPartialConst env cand &&
    !isUnsafeOrPartialConst env u && fieldsOk

def validateAutoSyntax (env : Environment) : Nat → Syntax → Bool
  | 0, _ => false
  | fuel + 1, stx =>
    match stx with
    | .ident _ _ val prere =>
      let valU := stripRootAndPrivate val
      (val.isAnonymous || preresolvedTargetOk env val [] (allowMacroScopes := true)) &&
        valU != `autoParam && valU != `optParam &&
      prere.all fun
        | .namespace ns => preresolvedTargetOk env ns []
        | .decl d fs => preresolvedTargetOk env d fs
    | .node _ k args =>
      let isCmdKind := (`Lean.Parser.Command).isPrefixOf k
      let isNativeDecideNode :=
        k == `Lean.Parser.Tactic.decide &&
          args.any fun a => hasNativeToken fuel a
      !isCmdKind && !isNativeDecideNode &&
        ![``Parser.Term.unsafe, `Lean.byElab, `Lean.Parser.Tactic.runTac,
          `Lean.Parser.Tactic.nativeDecide, ``Parser.Term.open, `Lean.Parser.Tactic.open,
          ``Parser.Term.set_option, ``Parser.Tactic.set_option].contains k &&
        !forbiddenTermKinds.contains k &&
        args.all (validateAutoSyntax env fuel)
    | .atom _ _ => true
    | .missing => false
where
  hasNativeToken : Nat → Syntax → Bool
    | 0, _ => true
    | f + 1, s => match s with
      | .atom _ v => v == "native"
      | .ident _ _ v _ => v == `native
      | .node _ _ cs => cs.any (hasNativeToken f)
      | .missing => false

/-- Verify a compiled expression: `autoParam` may appear only as a complete
2-argument application `(autoParam dom tac)` targeting an authenticated
`_auto_*` / `_autoParam` helper, `validatedAutos` helpers may not be referenced
directly outside `autoParam`, and no forbidden namespace, `Init.Util`/debug/cast
identifier, or panic helper may be referenced (admitting `List.get!Internal`
strictly inside erased `.thmInfo` proof values). -/
def checkCompiledExpr (env : Environment) (validatedAutos : NameSet) (m cName : Name)
    (rootExpr : Expr) (inThmProof : Bool) : IO Unit := do
  let isAllowedAutoTac (tac : Name) : Bool :=
    isAutoParamHelperName tac &&
      (validatedAutos.contains tac ||
        match env.find? tac with
        | some (.defnInfo dv) =>
          dv.type == mkConst ``Lean.Syntax && dv.safety == .safe &&
            (match decodePureAutoSyntax? 4096 dv.value with
             | some stx => validateAutoSyntax env 4096 stx
             | none => false)
        | _ => false)
  let checkConst (c : Name) : IO Unit := do
    if c == ``optParam then return
    let cu := stripRootAndPrivate c
    if isForbiddenNamespace cu then
      fail s!"[forbiddenNamespaceRef] {cName} in {m} references forbidden namespace constant {c}"
    let isToolchain := match origin? env c with
      | some om => isStdlibMod om
      | none => false
    if isToolchain && c != ``autoParam &&
        (isForbiddenRepoPanicRef c || forbiddenCompiledIdentifiers.contains c) &&
        !(inThmProof && c == ``List.get!Internal) then
      fail s!"[forbiddenPanicRef] {cName} in {m} references forbidden toolchain helper {c}"
  let used := rootExpr.getUsedConstants
  let hasAuto := used.any fun n =>
    n == ``autoParam || validatedAutos.contains n || isAutoParamHelperName n
  if !hasAuto then
    for c in used do checkConst c
    return
  let mut seen : Std.HashSet Expr := {}
  let mut stack : List Expr := [rootExpr]
  let mut done := false
  for _ in [0:500000] do
    match stack with
    | [] => done := true; break
    | e :: rest =>
      stack := rest
      if seen.contains e then continue
      seen := seen.insert e
      match e with
      | .app (.app (.const ``autoParam [_]) dom) (.const tacName []) =>
        unless isAllowedAutoTac tacName do
          fail s!"[autoParamInjection] disallowed autoParam tactic {tacName} in {cName} ({m})"
        stack := dom :: stack
      | .const n _ =>
        if n == ``autoParam then
          fail s!"[autoParamInjection] malformed autoParam application in {cName} ({m})"
        if validatedAutos.contains n || isAutoParamHelperName n then
          fail s!"[autoParamInjection] direct reference to autoParam helper {n} in {cName} ({m})"
        checkConst n
      | .app a b | .forallE _ a b _ | .lam _ a b _ => stack := a :: b :: stack
      | .letE _ t v b _ => stack := t :: v :: b :: stack
      | .mdata _ b => stack := b :: stack
      | .proj s _ b => checkConst s; stack := b :: stack
      | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => pure ()
  unless done do
    fail s!"[autoParamInjection] compiled expression audit fuel exhausted on {cName} ({m})"

def hasAutoSyntaxType (e : Expr) : Bool :=
  e.getUsedConstants.any fun n =>
    let u := stripRootAndPrivate n
    u == `Lean.Syntax || (`Lean.Syntax).isPrefixOf u ||
      u == `Lean.TSyntax || (`Lean.TSyntax).isPrefixOf u

/-- Audit loaded module names, `constNames` alignment, declared/IR-helper names
of audited module `m`, direct imports, duplicate / unlisted `ModuleData.entries`
keys, exact `metaExt` / `autoParam` authentication, and alias / `simp` /
`instance` targets across both `.olean` and `.ir` parts. -/
def checkCompiledModule (env : Environment) (i : Nat) (m : Name) (data : ModuleData) : IO Unit := do
  unless validModuleName m do fail s!"[malformedModuleName] malformed audited module name {m}"
  unless data.constNames == data.constants.map ConstantInfo.name do
    fail s!"[malformedOleanTable] constNames mismatch in {m}"
  let mut seenLocal : NameSet := {}
  for cn in data.constNames do
    if seenLocal.contains cn then
      fail s!"[malformedOleanTable] intra-module duplicate constant {cn} in {m}"
    seenLocal := seenLocal.insert cn
  for imp in data.imports do
    unless validModuleName imp.module do
      fail s!"[malformedModuleName] {m} directly imports malformed module {imp.module}"
    if isForbiddenImport imp.module then
      fail s!"[forbiddenImport] {m} directly imports forbidden module {imp.module}"
  let mut validatedAutos : NameSet := {}
  let mut localMarkedAuthCount : Nat := 0
  for ci in data.constants do
    unless compiledDeclNameAdmitted m ci.name do
      fail s!"[malformedDeclName] malformed declaration name {repr ci.name} in {m}"
    let userName := stripRootAndPrivate ci.name
    let userRoot := userName.getRoot
    if reservedRootSquat m ci.name || userRoot == `Init || userRoot == `Std || userRoot == `Lean ||
        kernelAcceleratedNames.contains userName then
      fail s!"[reservedRootSquat] {m} cannot declare {ci.name} in reserved target or kernel root {userRoot}"
    if ci matches .quotInfo _ then fail s!"quotient declaration {ci.name} in {m}"
    if hasAutoSyntaxType ci.type then
      let authOk := origin? env ci.name == some m && isAutoParamHelperName ci.name &&
        (match ci with
         | .defnInfo dv =>
           dv.type == mkConst ``Lean.Syntax && dv.safety == .safe &&
             (match decodePureAutoSyntax? 4096 dv.value with
              | some stx => validateAutoSyntax env 4096 stx
              | none => false)
         | _ => false)
      unless authOk do
        fail s!"[autoParamInjection] unauthenticated Lean.Syntax constant {ci.name} in {m}"
      validatedAutos := validatedAutos.insert ci.name
      if Lean.isMarkedMeta env ci.name then
        localMarkedAuthCount := localMarkedAuthCount + 1
  for ci in data.constants do
    if validatedAutos.contains ci.name then continue
    checkCompiledExpr env validatedAutos m ci.name ci.type false
    if let some v := ci.value? (allowOpaque := true) then
      checkCompiledExpr env validatedAutos m ci.name v (ci matches .thmInfo _)
    if let .recInfo rv := ci then
      for r in rv.rules do checkCompiledExpr env validatedAutos m ci.name r.rhs false
  for n in data.extraConstNames do
    unless compiledDeclNameAdmitted m n (allowInnerUnsafeRec := true) do
      fail s!"[malformedDeclName] malformed compiled helper name {repr n} in {m}"
  let mut seenExt : NameSet := {}
  for (extName, ents) in data.entries do
    if seenExt.contains extName then
      fail s!"[duplicateExtensionEntries] duplicate ModuleData.entries extension key {extName} in {m}"
    seenExt := seenExt.insert extName
    if !ents.isEmpty && !allowedCompiledExtensions.contains extName then
      fail s!"[forbiddenCompiledExtension] {m} carries entries for extension {extName}"
    if extName == metaExtName && ents.size != localMarkedAuthCount then
      fail (s!"[forbiddenCompiledExtension] {m} carries non-authenticated or foreign metaExt entries " ++
        s!"({ents.size} entries vs {localMarkedAuthCount} authenticated local helpers)")
  let isTrustedMod := m.getRoot == `Trusted
  for (a, t) in aliasExtension.getModuleEntries env i ++ aliasExtension.getModuleIREntries env i do
    let au := stripRootAndPrivate a
    let ar := au.getRoot
    if !compiledDeclNameAdmitted m a || (!isTrustedMod && ar == `Trusted) || ar == `Init ||
        ar == `Std || ar == `Lean || reservedRootSquat m a || kernelAcceleratedNames.contains au then
      fail s!"[forbiddenExport] {m} exports alias {a} into a reserved or malformed name"
    if (env.find? t).isNone || isUnsafeOrPartialConst env t || isForbiddenCompiledTarget t ||
        isForbiddenCompiledTarget a then
      fail s!"[forbiddenExport] {m} exports alias {a} of forbidden, unsafe, or partial {t}"
  let checkTarget (lbl : String) (t : Name) : IO Unit := do
    if (env.find? t).isNone || isUnsafeOrPartialConst env t || isForbiddenCompiledTarget t then
      fail s!"[forbiddenAttributeTarget] {m} registers {lbl} entry for forbidden, unsafe, or partial {t}"
  for e in Meta.simpExtension.ext.getModuleEntries env i ++ Meta.simpExtension.ext.getModuleIREntries env i do
    let ent : Meta.SimpEntry := match e with
      | ScopedEnvExtension.Entry.global a => a
      | ScopedEnvExtension.Entry.scoped _ a => a
    match ent with
    | .thm thm =>
      match thm.origin with
      | .decl d .. => checkTarget "simp" d
      | _ => pure ()
      for c in thm.proof.getUsedConstants do checkTarget "simp" c
    | .toUnfold d => checkTarget "simp" d
    | .toUnfoldThms d thms =>
      checkTarget "simp" d
      for th in thms do checkTarget "simp" th
  for e in Meta.instanceExtension.ext.getModuleEntries env i ++ Meta.instanceExtension.ext.getModuleIREntries env i do
    let ent := match e with
      | ScopedEnvExtension.Entry.global a => a
      | ScopedEnvExtension.Entry.scoped _ a => a
    if let some g := ent.globalName? then checkTarget "instance" g
    for c in ent.val.getUsedConstants do checkTarget "instance" c
  for d in Meta.defaultInstanceExtension.getModuleEntries env i ++ Meta.defaultInstanceExtension.getModuleIREntries env i do
    checkTarget "default_instance" d.instanceName

/-- Every loaded module name must be well formed (no `Name.num`, embedded
`.`/`/`/NUL, etc.). -/
def checkLoadedModuleNames (env : Environment) : IO Unit := do
  for m in env.header.modules do
    unless validModuleName m.module do
      fail s!"[malformedModuleName] malformed loaded module name {m.module}"

/-- For any audited 3-part `module`-system file (`data.isModule == true`),
importing at `OLeanLevel.private` exposes only the final (`.olean.private`)
part in `env.header.moduleData`, while public/server consumers see part 0
(`.olean`) or part 1 (`.olean.server`). Re-import at `.exported` and `.server`
and audit those parts too (zero cost when no audited module uses `module`). -/
def checkModulePartLevels (loadAt : OLeanLevel → IO Environment) (env : Environment)
    (isAudited : Name → Bool) : IO Unit := do
  let hasModSys := (env.header.modules.zip env.header.moduleData).any fun (m, d) =>
    isAudited m.module && d.isModule
  unless hasModSys do return
  for lvl in #[OLeanLevel.exported, OLeanLevel.server] do
    let partEnv ← loadAt lvl
    checkLoadedModuleNames partEnv
    let mut modIdx := 0
    for m in partEnv.header.modules, data in partEnv.header.moduleData do
      if isAudited m.module && data.isModule then
        checkCompiledModule partEnv modIdx m.module data
      modIdx := modIdx + 1

/-! ## Strict kernel replay (V3) -/

/-- `Lean.Kernel.Environment.replay` silently skips `unsafe` / `partial`
constants and ignores a re-submitted base theorem, so: reject any such candidate
or base shadow before replay, then require every candidate in the replayed
kernel environment with exact kernel equality. -/
def strictReplay (base : Environment) (locals : Std.HashMap Name ConstantInfo) : IO Unit := do
  for (n, ci) in locals.toList do
    if ci.isPartial then fail s!"[partialReplayCandidate] partial declaration {n} reached replay"
    if ci.isUnsafe || ci matches .quotInfo _ then
      fail s!"[unsafeReplayCandidate] unsafe or quotient declaration {n} reached replay"
    if base.contains n then
      fail s!"[replayShadowsBase] replay candidate {n} re-submits a base constant"
  let kenv ← base.toKernelEnv.replay locals
  for (n, ci) in locals.toList do
    match kenv.find? n with
    | some kci =>
      unless kernelConstExactEq ci kci do
        fail s!"[replayIncomplete] replayed kernel constant {n} differs from the candidate"
    | none => fail s!"[replayIncomplete] replay candidate {n} is missing after replay"

def axiomComponentsJson (env : Environment) (axioms : Array Name) : Json :=
  Json.arr <| ((axioms.map fun n => (n.toString, n)).qsort (fun a b => a.1 < b.1)).map fun (_, n) =>
    Json.mkObj [("axiom", nameComponentsJson n),
      ("module", nameComponentsJson ((origin? env n).getD .anonymous))]

def audit (j : Json) (env : Environment) : IO Json := do
  let trusted ← names j "trusted"
  let foundation ← names j "foundation"
  validateGraph j env (trusted ++ foundation)
  let axiomPolicy ← axiomPolicyOf j
  checkLoadedModuleNames env
  checkModulePartLevels (fun lvl => importEnv j (foundation ++ trusted) false lvl) env trusted.contains
  let edgesOf ← mkCachedDeclarationEdges
  let mut locals : Std.HashMap Name ConstantInfo := {}
  let mut allNames : NameSet := {}
  let mut extraNames : NameSet := {}
  let mut inventory := #[]
  let mut modIdx := 0
  for m in env.header.modules, data in env.header.moduleData do
    unless data.constNames == data.constants.map ConstantInfo.name do fail s!"invalid inventory {m.module}"
    unless (trusted ++ foundation).contains m.module || isStdlibMod m.module do
      fail s!"foreign module {m.module}"
    if trusted.contains m.module then checkCompiledModule env modIdx m.module data
    modIdx := modIdx + 1
    if !trusted.contains m.module then
      for ci in data.constants do
        if locals.contains ci.name then fail s!"duplicate declaration {ci.name}"
        allNames := allNames.insert ci.name
    else
      for ci in data.constants do
        if allNames.contains ci.name then fail s!"duplicate declaration {ci.name}"
        allNames := allNames.insert ci.name
        unless (← origin env ci.name) == m.module do fail s!"inventory origin mismatch {ci.name}"
        let some stored := env.checked.get.find? ci.name | fail s!"missing stored declaration {ci.name}"
        unless kernelConstExactEq stored ci do
          fail s!"stored declaration differs from inventory {ci.name}"
        if (← isCodegenUnsafeRec env m.module ci) then
          extraNames := extraNames.insert ci.name
        else
          if ci.isUnsafe || ci.isPartial then fail s!"unsafe/partial Trusted declaration {ci.name}"
          if ci matches .quotInfo _ then fail s!"Trusted quotient declaration {ci.name}"
          if ci.isAxiom then fail s!"Trusted axiom {ci.name}"
          if ci.hasValue true && (ci.value? true).isNone then fail s!"missing stored body {ci.name}"
          locals := locals.insert ci.name ci
          inventory := inventory.push <| Json.mkObj [
            ("name", toJson ci.name), ("module", toJson m.module), ("kind", toJson (kind ci)),
            ("dependencies", toJson ((← edgesOf ci).toArray.qsort Name.lt))]
      for n in data.extraConstNames do
        unless (← origin env n) == m.module do fail s!"IR helper provenance mismatch {n}"
        if (env.checked.get.find? n).isSome then
          unless locals.contains n || extraNames.contains n do fail s!"uninventoried kernel compiler helper {n}"
        else
          extraNames := extraNames.insert n
  for (n, _) in env.checked.get.constants do
    if trusted.contains (← origin env n) && !locals.contains n && !extraNames.contains n then
      fail s!"uninventoried Trusted constant {n}"
  let roots := locals.toArray.map (·.1)
  let lookup n := match env.checked.get.find? n with
    | some ci => pure ci | none => fail s!"missing dependency declaration {n}"
  let (reachedAxioms, visited) ← closure lookup (origin env) (trusted ++ foundation) axiomPolicy roots edgesOf
    (isPartialDefOpaque env)
  let baseRoots := env.header.modules.filterMap fun m =>
    if foundation.contains m.module || isStdlibMod m.module then some m.module else none
  let base ← importEnv j baseRoots
  strictReplay base locals
  return Json.mkObj [
    ("graph", graphFor env (trusted ++ foundation)), ("declarations", .arr inventory),
    ("kernelDeclarations", toJson locals.size), ("compilerOnlyNames", toJson extraNames.size),
    ("reachableDeclarations", toJson visited), ("axioms", toJson reachedAxioms),
    ("axiomComponents", axiomComponentsJson env reachedAxioms),
    ("replay", toJson true)]

/-- Audit downstream `theory/`, `examples/`, and `tests/` modules:
    1. Enforce Statement (`ci.type`) vs. Proof (`ci.value?`) Origin Separation on
       all theorem declarations in `claimModules` (rejecting any reference in
       `ci.type` to `theory`).
    2. Enforce the strict zero-custom-axiom policy on `theory`, `examples`, and
       `claimModules`, and the `file-local-axioms` policy on `testModules`.
    3. Replay all safe, axiom-free declarations in `base.toKernelEnv.replay`. -/
def downstreamAudit (j : Json) (env : Environment) : IO Json := do
  let foundation ← names j "foundation"
  let trusted ← names j "trusted"
  let theory ← names j "theory"
  let examples ← names j "examples"
  let claimModules ← names j "claimModules"
  let testModules ← names j "testModules"
  let axiomPolicy ← axiomPolicyOf j
  checkLoadedModuleNames env
  let strictDownstream := theory ++ examples ++ claimModules
  let allDownstream := strictDownstream ++ testModules
  let allowedAll := foundation ++ trusted ++ allDownstream
  checkModulePartLevels (fun lvl => importEnv j allowedAll false lvl) env
    (fun m => trusted.contains m || allDownstream.contains m)
  let lookup n := match env.checked.get.find? n with
    | some ci => pure ci | none => fail s!"missing dependency declaration {n}"
  let edgesOf ← mkCachedDeclarationEdges
  let mut replayLocals : Std.HashMap Name ConstantInfo := {}
  let mut claimTheoremsChecked := 0
  let mut claimRoots : Array Name := #[]
  let mut theoryExampleRoots : Array Name := #[]
  let mut localTestAxioms : NameSet := {}
  let mut seenModules : NameSet := {}
  let mut modIdx := 0
  for m in env.header.modules, data in env.header.moduleData do
    unless allowedAll.contains m.module || isStdlibMod m.module do fail s!"foreign module {m.module}"
    if trusted.contains m.module || allDownstream.contains m.module then
      checkCompiledModule env modIdx m.module data
    modIdx := modIdx + 1
    if allDownstream.contains m.module then
      seenModules := seenModules.insert m.module
    if trusted.contains m.module || allDownstream.contains m.module then
      let mut testModRoots : List (Name × Name) := []
      let allowedSiblings : Name → Bool :=
        if strictDownstream.contains m.module then strictDownstream.contains
        else if testModules.contains m.module then allDownstream.contains
        else fun _ => false
      for ci in data.constants do
        let altDeps ← checkInventoryOrigin env m.module allowedSiblings ci
        if !(← isCodegenUnsafeRec env m.module ci) then
          if trusted.contains m.module || strictDownstream.contains m.module then
            if ci.isUnsafe || ci.isPartial then fail s!"unsafe/partial declaration {ci.name} in {m.module}"
            if ci matches .quotInfo _ then fail s!"quotient declaration {ci.name} in {m.module}"
            if ci.isAxiom then fail s!"strict axiom declaration {ci.name} in {m.module}"
            replayLocals := replayLocals.insert ci.name ci
          else if testModules.contains m.module then
            if ci.isUnsafe || ci.isPartial then fail s!"unsafe/partial test declaration {ci.name} in {m.module}"
            if ci.isAxiom then localTestAxioms := localTestAxioms.insert ci.name
          if claimModules.contains m.module && kind ci == "theorem" then
            checkStatementOrigins lookup (origin env) theory claimModules ci.name ci.type edgesOf
            claimTheoremsChecked := claimTheoremsChecked + 1
            claimRoots := claimRoots.push ci.name
            for d in altDeps do claimRoots := claimRoots.push d
          else if (theory ++ examples).contains m.module then
            theoryExampleRoots := theoryExampleRoots.push ci.name
            for d in altDeps do theoryExampleRoots := theoryExampleRoots.push d
          else if testModules.contains m.module then
            testModRoots := (ci.name, ci.name) :: testModRoots
            for d in altDeps do testModRoots := (ci.name, d) :: testModRoots
      if testModules.contains m.module && !testModRoots.isEmpty then
        -- File-local test axioms: only foundational axioms or axioms declared in `m.module` itself.
        let mut pending := testModRoots.reverse
        let mut visited : NameSet := {}
        while !pending.isEmpty do
          let (rootName, n) := pending.head!
          pending := pending.tail!
          if !visited.contains n then
            visited := visited.insert n
            let modName ← origin env n
            unless allowedAll.contains modName || isStdlibMod modName do
              fail s!"foreign dependency {n} from {modName}"
            let depCi ← lookup n
            if depCi.isUnsafe || depCi.isPartial || isPartialDefOpaque env n depCi then
              fail s!"{rootName} in {m.module} depends on unsafe/partial declaration {n} from {modName}"
            if depCi.isAxiom then
              if n == `sorryAx then fail s!"{rootName} in {m.module} depends on sorryAx"
              let isFoundational := structuredAxiomAllowed axiomPolicy n modName
              let isSameFile := modName == m.module
              unless isFoundational || isSameFile do
                fail s!"{rootName} in {m.module} depends on foreign axiom {n} from {modName}"
            let deps := (← edgesOf depCi).toList.map fun d => (rootName, d)
            pending := deps ++ pending
  if !claimRoots.isEmpty then
    let _ ← closure lookup (origin env) (foundation ++ trusted ++ theory ++ claimModules) axiomPolicy claimRoots edgesOf
      (isPartialDefOpaque env)
  if !theoryExampleRoots.isEmpty then
    let _ ← closure lookup (origin env) (foundation ++ trusted ++ theory ++ examples) axiomPolicy theoryExampleRoots edgesOf
      (isPartialDefOpaque env)
  for reqMod in allDownstream do
    unless seenModules.contains reqMod do fail s!"missing required downstream module {reqMod}"
  let baseRoots := env.header.modules.filterMap fun m =>
    if foundation.contains m.module || isStdlibMod m.module then some m.module else none
  let base ← importEnv j baseRoots
  strictReplay base replayLocals
  return Json.mkObj [
    ("downstreamModules", toJson (allDownstream.map Name.toString)),
    ("replayedDeclarations", toJson replayLocals.size),
    ("claimTheoremsChecked", toJson claimTheoremsChecked),
    ("localTestAxioms", toJson localTestAxioms.size),
    ("replay", toJson true)]

def graphTests : IO Json := do
  let hidden := `Foreign.onlyInRule
  let recInfo : ConstantInfo := .recInfo {
    name := `Trusted.rec, levelParams := [], type := .sort .zero,
    all := [`Trusted.Data], numParams := 0, numIndices := 0, numMotives := 0, numMinors := 0,
    rules := [{ctor := `Trusted.ctor, nfields := 0, rhs := .const hidden []}], k := false, isUnsafe := false}
  let edges ← declarationEdges recInfo
  unless [hidden, `Trusted.Data, `Trusted.ctor].all edges.contains do
    throw <| IO.userError "recursor-rule graph regression"
  let opaqueInfo : ConstantInfo := .opaqueInfo {
    name := `Trusted.sealed, levelParams := [], type := .sort .zero,
    value := .const `Foreign.body [], isUnsafe := false}
  unless (← declarationEdges opaqueInfo).contains `Foreign.body do
    throw <| IO.userError "opaque-body graph regression"
  let ctor : ConstantInfo := .ctorInfo {
    name := `Trusted.ctor, levelParams := [], type := .sort .zero,
    induct := `Foreign.Parent, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false}
  unless (← declarationEdges ctor).contains `Foreign.Parent do
    throw <| IO.userError "constructor-parent graph regression"
  let typeOnly : ConstantInfo := .defnInfo {
    name := `Trusted.typeOnly, levelParams := [], type := .const `Foreign.Type [],
    value := .sort .zero, hints := .opaque, safety := .safe}
  unless (← declarationEdges typeOnly).contains `Foreign.Type do
    throw <| IO.userError "type-only graph regression"
  unless (← expressionEdges (.proj `Foreign.Struct 0 (.lit (.strVal "x")))).contains `Foreign.Struct
      && (← expressionEdges (.lit (.strVal "x"))).contains `String
      && (← expressionEdges (.lit (.natVal 3))).contains `Nat do
    throw <| IO.userError "projection/literal graph regression"
  let lookup (n : Name) : IO ConstantInfo := do
    if n == `Trusted.rec then return recInfo
    if n == `Proof.claimHelper then
      return .defnInfo {
        name := n, levelParams := [], type := .sort .zero,
        value := .const `Anneal.SecretHelper [], hints := .opaque, safety := .safe}
    return .defnInfo {
      name := n, levelParams := [], type := .sort .zero,
      value := .sort .zero, hints := .opaque, safety := .safe}
  let provenance n := pure <|
    if n == hidden then `Foreign
    else if n == `Anneal.SecretHelper then `Anneal
    else if n == `Proof.claimHelper then `Proof
    else `Trusted
  let rejected ← try
    let _ ← closure lookup provenance #[`Trusted] #[] #[`Trusted.rec]
    pure false
  catch error => pure <| error.toString.endsWith s!"foreign dependency {hidden} from Foreign"
  unless rejected do throw <| IO.userError "foreign closure was accepted"
  -- Verify that Statement-vs.-Proof origin check catches a `theory/` reference
  -- hidden inside an unfolded claim definition in `ci.type`.
  let stmtRejected ← try
    checkStatementOrigins lookup provenance #[`Anneal] #[`Proof] `Proof.prove_foo (.const `Proof.claimHelper [])
    pure false
  catch error =>
    pure <| error.toString.endsWith "theorem statement of Proof.prove_foo depends on untrusted theory declaration Anneal.SecretHelper from Anneal"
  unless stmtRejected do throw <| IO.userError "statement origin leak into theory/ was accepted"
  return Json.mkObj [("graphTests", toJson true)]

/-- Audit a `.anneal/` verification workspace compiled by `cargo anneal verify`:
    1. Run `inspectSource` on all generated and authored workspace `.lean` files,
       permitting `axiom` declarations only in `Assumptions.*` modules and
       benign `set_option` forms (`maxHeartbeats`, `maxRecDepth`, `pp.*`,
       `linter.*`).
    2. Enforce Statement (`ci.type`) vs. Proof (`ci.value?`) Origin Separation on
       each `Verify.<Item>.verified` theorem (`checkStatementOrigins`),
       unfolding workspace definitions (`Verify.*`, `Obligations.*`, `Specs.*`,
       `Mir.*`, `Assumptions.*`, `Proof.*`) and rejecting any reference in
       `ci.type` to `Anneal.*` (`theory/`).
    3. Walk the constant closure of each `Verify.<Item>.verified` theorem,
       rejecting `sorryAx` and any axiom outside foundational axioms (`propext`,
       `Quot.sound`, `Classical.choice`) and `Assumptions.*`, and classifying
       each item as `VerifiedUnconditional` or `VerifiedConditional`.
    4. Replay all workspace declarations in `baseEnv.toKernelEnv.replay`. -/
def verifyAudit (j : Json) : IO Json := do
  let searchDirs := (← match j.getObjValAs? (Array String) "searchPath" with
    | .ok d => pure d
    | .error _ => pure #[]).toList.map System.FilePath.mk
  initSearchPath (← field (α := String) j "sysroot") searchDirs
  let allowAssumptions ← match j.getObjValAs? Bool "allowAssumptions" with
    | .ok b => pure b
    | .error _ => pure false
  let allowProvisionalNative ← match j.getObjValAs? Bool "allowProvisionalNative" with
    | .ok b => pure b
    | .error _ => pure false
  let sources ← match j.getObjValAs? (Array (String × String)) "sources" with
    | .ok s => pure s
    | .error _ => pure #[]
  if !sources.isEmpty then
    unsafe enableInitializersExecution
    let parserEnv ← importModules #[{ module := `Init }, { module := `Std }] {}
      (trustLevel := 0) (plugins := #[]) (loadExts := true) (level := .private)
    let pfIdx := buildPreflightIndex parserEnv
    for (modStr, srcPath) in sources do
      let _ ← inspectSource parserEnv (← parseModuleName modStr "source module") srcPath #[] allowProvisionalNative (some pfIdx)
  let verifyModules ← names j "verifyModules"
  if verifyModules.isEmpty then fail "verifyModules must not be empty"
  let crateRollupMods ← match j.getObjValAs? (Array String) "crateRollupModules" with
    | .ok arr => arr.mapM (parseModuleName · "crate rollup module")
    | .error _ => pure #[]
  let allAuditModules := verifyModules ++ crateRollupMods
  let env ← importModules (allAuditModules.map fun n => { module := n }) {}
    (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private)
  unless env.header.modules.size == env.header.moduleData.size do
    throw <| IO.userError "module/data array alignment failure"
  let env := env.setExporting false
  checkLoadedModuleNames env
  let isFoundationMod := isStdlibMod
  let isTrustedMod (m : Name) : Bool := hasModRoot `Trusted m true
  let isTheoryMod (m : Name) : Bool := hasModRoot `Anneal m true
  let isAssumptionsMod (m : Name) : Bool := hasModRoot `Assumptions m
  let isWorkspaceMod (m : Name) : Bool :=
    hasModRoot `Mir m || hasModRoot `Obligations m || hasModRoot `Specs m ||
    hasModRoot `Assumptions m || hasModRoot `Proof m || hasModRoot `Verify m ||
    hasModRoot `CrateVerify m true
  checkModulePartLevels
    (fun lvl => do
      let pe ← importModules (allAuditModules.map fun n => { module := n }) {}
        (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := lvl)
      return pe.setExporting false)
    env isWorkspaceMod
  -- Exact foundational axiom pairs (structural name and declaring-module
  -- equality).
  let isFoundationalPair (n modName : Name) : Bool :=
    (n == ``propext && modName == `Init.Core) || (n == ``Quot.sound && modName == `Init.Prelude) ||
    (n == ``Classical.choice && modName == `Init.Prelude)
  let lookup n := match env.checked.get.find? n with
    | some ci => pure ci
    | none => fail s!"missing dependency declaration {n}"
  let mut theoryMods : Array Name := #[]
  let mut workspaceMods : Array Name := #[]
  let mut baseMods : Array Name := #[]
  let mut replayLocals : Std.HashMap Name ConstantInfo := {}
  let mut modIdx := 0
  for m in env.header.modules, data in env.header.moduleData do
    unless isFoundationMod m.module || isTrustedMod m.module ||
           isTheoryMod m.module || isWorkspaceMod m.module do
      fail s!"foreign module {m.module}"
    if isWorkspaceMod m.module then checkCompiledModule env modIdx m.module data
    modIdx := modIdx + 1
    if isTheoryMod m.module then
      theoryMods := theoryMods.push m.module
    if isWorkspaceMod m.module then
      workspaceMods := workspaceMods.push m.module
    else
      baseMods := baseMods.push m.module
    if isWorkspaceMod m.module then
      for ci in data.constants do
        let _ ← checkInventoryOrigin env m.module isWorkspaceMod ci
        if !(← isCodegenUnsafeRec env m.module ci) then
          if ci.isUnsafe || ci.isPartial then
            fail s!"unsafe/partial declaration {ci.name} in {m.module}"
          if ci matches .quotInfo _ then
            fail s!"quotient declaration {ci.name} in {m.module}"
          if ci.isAxiom then
            if ci.name == `sorryAx then
              fail s!"incomplete proof (sorryAx) in {m.module}"
            else if isNativeDecideAxiom ci.name then
              unless allowProvisionalNative && admissibleNativeAxiom env ci.name m.module ci do
                fail s!"unapproved native_decide axiom {ci.name} in {m.module} (provisional native evaluation requires --provisional and valid shape)"
            else unless isAssumptionsMod m.module do
              fail s!"unapproved axiom declaration {ci.name} in {m.module} (axioms are only permitted in Assumptions.*)"
          replayLocals := replayLocals.insert ci.name ci
  let edgesOf ← mkCachedDeclarationEdges
  let mut cleanNonWorkspace : NameSet := {}
  let mut itemReports : Array Json := #[]
  for verifyMod in verifyModules do
    unless hasModRoot `Verify verifyMod do
      fail s!"invalid Verify module name {verifyMod}"
    let thmName := verifyMod.str "verified"
    let ci ← lookup thmName
    unless (← origin env thmName) == verifyMod do
      fail s!"{thmName} not defined in {verifyMod}"
    unless kind ci == "theorem" do
      fail s!"{thmName} must be a theorem declaration (found {kind ci})"
    let headConst := ci.type.getAppFn
    let isUbException :=
      headConst.isConstOf `Trusted.VerificationResult.UbExceptionVerificationResult
    unless headConst.isConstOf `Trusted.VerificationResult.VerificationResult ||
           headConst.isConstOf `Trusted.VerificationResult.StatefulVerificationResult ||
           headConst.isConstOf `Trusted.VerificationResult.ModularVerificationResult ||
           headConst.isConstOf `Trusted.VerificationResult.TraceVerificationResult ||
           headConst.isConstOf `Trusted.VerificationResult.TotalVerificationResult ||
           headConst.isConstOf `Trusted.VerificationResult.StatefulEquivVerificationResult ||
           isUbException ||
           headConst.isConstOf `Trusted.VerificationResult.CrateVerificationResult do
      fail s!"{thmName} statement must be a Trusted.VerificationResult certificate type"
    if isUbException then
      unless allowAssumptions do
        fail s!"{thmName} is a scoped UB exception (UbExceptionVerificationResult) (conditional verification requires allow_assumptions)"
    checkStatementOrigins lookup (origin env) theoryMods workspaceMods thmName ci.type edgesOf
    let mut pending := [thmName]
    let mut visited : NameSet := {}
    let mut visitedNonWorkspace : NameSet := {}
    let mut reachedAssumptions : NameSet := {}
    let mut reachedProvisional : NameSet := {}
    while !pending.isEmpty do
      let n := pending.head!
      pending := pending.tail!
      if !visited.contains n && !cleanNonWorkspace.contains n then
        visited := visited.insert n
        let modName ← origin env n
        if !isWorkspaceMod modName && !isNativeDecideAxiom n then
          visitedNonWorkspace := visitedNonWorkspace.insert n
        let depCi ← lookup n
        if depCi.isUnsafe || depCi.isPartial || isPartialDefOpaque env n depCi then
          fail s!"{thmName} depends on unsafe/partial declaration {n} from {modName}"
        if depCi.isAxiom then
          if n == `sorryAx then
            fail s!"{thmName} depends on sorryAx"
          let isFoundational := isFoundationalPair n modName
          if !isFoundational then
            if isNativeDecideAxiom n then
              unless allowProvisionalNative do
                fail s!"{thmName} depends on provisional native_decide axiom {n} from {modName} (provisional native evaluation requires --provisional)"
              unless admissibleNativeAxiom env n modName depCi do
                fail s!"{thmName} depends on malformed or spoofed native-evaluation axiom {n} from {modName}"
              reachedProvisional := reachedProvisional.insert n
            else if isAssumptionsMod modName then
              unless allowAssumptions do
                fail s!"{thmName} depends on assumption axiom {n} from {modName} (conditional verification requires allow_assumptions)"
              reachedAssumptions := reachedAssumptions.insert n
            else
              fail s!"{thmName} depends on unapproved axiom {n} from {modName}"
        pending := (← edgesOf depCi).toList ++ pending
    cleanNonWorkspace := cleanNonWorkspace ++ visitedNonWorkspace
    let itemSuffix := (verifyMod.toString.drop 7).toString
    let sortedAssumptions := (reachedAssumptions.toArray.qsort Name.lt).map Name.toString
    let sortedProvisional := (reachedProvisional.toArray.qsort Name.lt).map Name.toString
    let status :=
      if !sortedProvisional.isEmpty then "ProvisionalNative"
      else if isUbException then "VerifiedUbException"
      else if sortedAssumptions.isEmpty then "VerifiedUnconditional"
      else "VerifiedConditional"
    let combinedDeps :=
      if !sortedProvisional.isEmpty then sortedProvisional ++ sortedAssumptions
      else sortedAssumptions
    let assumptionsCsv := String.intercalate "," combinedDeps.toList
    IO.println s!"VERIFY_AUDIT_ITEM\t{verifyMod}\t{status}\t{assumptionsCsv}"
    itemReports := itemReports.push <| Json.mkObj [
      ("item", toJson itemSuffix),
      ("theorem", toJson thmName.toString),
      ("status", toJson status),
      ("assumptions", toJson combinedDeps)
    ]
  for rollupMod in crateRollupMods do
    let thmName := rollupMod.str "verified"
    let ci ← lookup thmName
    unless (← origin env thmName) == rollupMod do
      fail s!"{thmName} not defined in {rollupMod}"
    unless kind ci == "theorem" do
      fail s!"{thmName} must be a theorem declaration (found {kind ci})"
    let headConst := ci.type.getAppFn
    unless headConst.isConstOf `Trusted.VerificationResult.CrateVerificationResult do
      fail s!"{thmName} statement must be Trusted.VerificationResult.CrateVerificationResult"
    checkStatementOrigins lookup (origin env) theoryMods workspaceMods thmName ci.type edgesOf
    let mut pending := [thmName]
    let mut visited : NameSet := {}
    let mut visitedNonWorkspace : NameSet := {}
    while !pending.isEmpty do
      let n := pending.head!
      pending := pending.tail!
      if !visited.contains n && !cleanNonWorkspace.contains n then
        visited := visited.insert n
        let modName ← origin env n
        if !isWorkspaceMod modName && !isNativeDecideAxiom n then
          visitedNonWorkspace := visitedNonWorkspace.insert n
        let depCi ← lookup n
        if depCi.isUnsafe || depCi.isPartial || isPartialDefOpaque env n depCi then
          fail s!"{thmName} depends on unsafe/partial declaration {n} from {modName}"
        if depCi.isAxiom then
          if n == `sorryAx then
            fail s!"{thmName} depends on sorryAx"
          let isFoundational := isFoundationalPair n modName
          if !isFoundational then
            if isNativeDecideAxiom n then
              unless allowProvisionalNative do
                fail s!"{thmName} depends on provisional native_decide axiom {n} from {modName} (provisional native evaluation requires --provisional)"
              unless admissibleNativeAxiom env n modName depCi do
                fail s!"{thmName} depends on malformed or spoofed native-evaluation axiom {n} from {modName}"
            else if isAssumptionsMod modName then
              unless allowAssumptions do
                fail s!"{thmName} depends on assumption axiom {n} from {modName} (conditional verification requires allow_assumptions)"
            else
              fail s!"{thmName} depends on unapproved axiom {n} from {modName}"
        pending := (← edgesOf depCi).toList ++ pending
    cleanNonWorkspace := cleanNonWorkspace ++ visitedNonWorkspace
  let baseEnv ← importModules (baseMods.map fun n => { module := n }) {}
    (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private)
  strictReplay baseEnv replayLocals
  return Json.mkObj [
    ("items", .arr itemReports),
    ("replayedDeclarations", toJson replayLocals.size),
    ("replay", toJson true)
  ]

def runVerifyAuditCli (rest : List String) : IO Json := do
  let sysroot ← Lean.findSysroot "lean"
  let leanPathStr := (← IO.getEnv "LEAN_PATH").getD ""
  let sp := System.SearchPath.parse leanPathStr
  let mut allowAssumptions := false
  let mut allowProvisionalNative := false
  let mut verifyModules : Array Json := #[]
  let mut crateRollupModules : Array Json := #[]
  let mut sources : Array Json := #[]
  for arg in rest do
    if arg == "--allow-assumptions=true" then
      allowAssumptions := true
    else if arg == "--allow-assumptions=false" then
      allowAssumptions := false
    else if arg == "--allow-provisional-native=true" then
      allowProvisionalNative := true
    else if arg == "--allow-provisional-native=false" then
      allowProvisionalNative := false
    else if arg.startsWith "--verify-modules=" then
      let csv := (arg.drop 17).toString
      for m in csv.splitOn "," do
        if !m.isEmpty then
          verifyModules := verifyModules.push (toJson m)
    else if arg.startsWith "--crate-rollup-modules=" then
      let csv := (arg.drop 23).toString
      for m in csv.splitOn "," do
        if !m.isEmpty then
          crateRollupModules := crateRollupModules.push (toJson m)
    else if arg.startsWith "--source=" then
      let kv := (arg.drop 9).toString
      match kv.splitOn "=" with
      | modName :: pathParts =>
        let p := String.intercalate "=" pathParts
        sources := sources.push (toJson (modName, p))
      | [] => pure ()
  let j := Json.mkObj [
    ("mode", toJson "verify-audit"),
    ("sysroot", toJson sysroot.toString),
    ("searchPath", toJson (sp.map (·.toString)).toArray),
    ("allowAssumptions", toJson allowAssumptions),
    ("allowProvisionalNative", toJson allowProvisionalNative),
    ("verifyModules", .arr verifyModules),
    ("crateRollupModules", .arr crateRollupModules),
    ("sources", .arr sources)
  ]
  verifyAudit j

def run (j : Json) : IO Json := do
  let mode ← field (α := String) j "mode"
  if mode == "graph-tests" then return ← graphTests
  if mode == "verify-audit" then return ← verifyAudit j
  initSearchPath (← field (α := String) j "sysroot")
  if mode == "setup" then
    let moduleName ← parseModuleName (← field (α := String) j "module") "setup module"
    let imports ← field (α := Array Import) j "imports"
    for imp in imports do
      unless validModuleName imp.module do
        fail s!"[malformedModuleName] malformed setup import {imp.module}"
    let setup : ModuleSetup := {
      name := moduleName, imports? := some imports, importArts := (← artifacts j)}
    return toJson setup
  let foundation ← names j "foundation"
  if mode == "foundation" then
    let env ← importEnv j foundation
    return Json.mkObj [("graph", graphFor env foundation)]
  if mode == "preflight" then
    let fEnv ← importEnv j foundation
    validateGraph j fEnv foundation
    let sources ← field (α := Array (String × String)) j "sources"
    let allowedAxiomMods ← match j.getObjValAs? (Array String) "allowedAxiomModules" with
      | .ok arr => arr.mapM (parseModuleName · "allowed axiom module")
      | .error _ => pure #[]
    let allowProvisionalNative := match j.getObjValAs? Bool "allowProvisionalNative" with
      | .ok b => b
      | .error _ => false
    let mut needsStd := false
    for (_, p) in sources do
      let txt ← IO.FS.readFile p
      if (txt.splitOn "Std").length > 1 then needsStd := true
    let parserRoots := (if needsStd then #[`Init, `Std] else #[`Init]) ++
      foundation.filter (!isStdlibMod ·)
    let parserEnv ← importEnv j parserRoots true
    let pfIdx := buildPreflightIndex parserEnv
    let headers ← sources.mapM fun (n, p) => do
      inspectSource parserEnv (← parseModuleName n "source module") p allowedAxiomMods allowProvisionalNative (some pfIdx)
    return Json.mkObj [("headers", .arr headers), ("graph", graphFor fEnv foundation)]
  if mode == "audit" then
    let trusted ← names j "trusted"
    let env ← importEnv j (foundation ++ trusted)
    return ← audit j env
  if mode == "downstream-audit" then
    let trusted ← names j "trusted"
    let theory ← names j "theory"
    let examples ← names j "examples"
    let claimModules ← names j "claimModules"
    let testModules ← names j "testModules"
    let env ← importEnv j (foundation ++ trusted ++ theory ++ examples ++ claimModules ++ testModules)
    return ← downstreamAudit j env
  throw <| IO.userError s!"unknown inspector mode {mode}"

end TrustedBoundary

def main (args : List String) : IO UInt32 := do
  match args with
  | "verify-audit" :: rest =>
    try
      let _ ← TrustedBoundary.runVerifyAuditCli rest
      return 0
    catch error =>
      let message := error.toString
      let category := if message.startsWith "policy:" then "policy" else "operational"
      IO.eprintln message
      return if category == "policy" then 1 else 2
  | [request, output] =>
    try
      let j ← IO.ofExcept <| Json.parse (← IO.FS.readFile request)
      let result ← TrustedBoundary.run j
      IO.FS.writeFile output <| (Json.mkObj [("ok", toJson true), ("result", result)]).pretty
      return 0
    catch error =>
      let message := error.toString
      let category := if message.startsWith "policy:" then "policy" else "operational"
      IO.FS.writeFile output <| (Json.mkObj [
        ("ok", toJson false), ("category", toJson category), ("message", toJson message)]).pretty
      IO.eprintln message
      return if category == "policy" then 1 else 2
  | _ =>
    IO.eprintln "expected request and result files"
    return 2
