import Lean.Elab.Import
import Lean.Parser.Tactic
import Lean.Replay

/-! Pinned to Lean 4.34.1. This inspector never imports project extensions for
execution. Its parser environment and audited environment are separate from
the tooling environment used to run this file. See trusted/README.md and
trusted/audit/README.md. -/

open Lean

namespace TrustedBoundary

def fail (message : String) : IO α := throw <| IO.userError s!"policy:{message}"

def field [FromJson α] (j : Json) (key : String) : IO α :=
  IO.ofExcept <| j.getObjValAs? α key

def names (j : Json) (key : String) : IO (Array Name) := do
  return (← field (α := Array String) key (j := j)).map String.toName

def artifacts (j : Json) : IO (NameMap ImportArtifacts) := do
  let entries ← field (α := Array (String × Array (Array String))) j "artifacts"
  let mut result := {}
  for (n, parts) in entries do
    if (result.find? n.toName).isSome then fail s!"duplicate artifact module {n}"
    result := result.insert n.toName (.ofArrays (parts.map (·.map System.FilePath.mk)))
  return result

def isStdlibMod (m : Name) : Bool :=
  let s := m.toString
  m == `Init || s.startsWith "Init." || m == `Std || s.startsWith "Std."

def graph (env : Environment) : Json :=
  Json.mkObj <| (env.header.modules.zip env.header.moduleData).toList.map fun (m, d) =>
    (m.module.toString, toJson d.imports)

def graphFor (env : Environment) (tracked : Array Name) : Json :=
  Json.mkObj <| (env.header.modules.zip env.header.moduleData).toList.filterMap fun (m, d) =>
    if tracked.contains m.module then some (m.module.toString, toJson d.imports) else none

def importEnv (j : Json) (roots : Array Name) (extensions := false) : IO Environment := do
  let arts ← artifacts j
  -- Admitted project/locked modules resolve strictly through `arts`; standard
  -- library modules (`Init.*`, `Std.*`) resolve from the pinned `sysroot`
  -- initialized by `initSearchPath`, and any non-stdlib/unadmitted module is
  -- rejected by complete-DAG admission and `audit` / `downstreamAudit`.
  if extensions then unsafe enableInitializersExecution
  let env ← importModules (roots.map fun n => {module := n}) {}
    (trustLevel := 0) (plugins := #[]) (loadExts := extensions)
    (level := .private) (arts := arts)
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

def isAllowedOptionName (opt : Name) : Bool :=
  let s := opt.toString
  s == "maxHeartbeats" || s == "maxRecDepth" ||
  s.startsWith "pp." || s.startsWith "linter."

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

/-! Canonical name segments (shared by the native-evaluation and checker
soundness storm guards). -/

def isDigitSegment (s : String) : Bool := !s.isEmpty && s.all Char.isDigit

/-- Name segments with every string component split on `.` (so escaped
`«Bool.true»`, `Bool..true` and `.Bool` flatten like their dotted spellings) and
empty segments dropped. -/
def stormRawSegments (n : Name) : List String :=
  n.components.foldr (init := []) fun c acc =>
    match c with
    | .str _ s => (s.splitOn ".").filter (!·.isEmpty) ++ acc
    | .num _ k => toString k :: acc
    | .anonymous => acc

def stripAfterLastDigit (segs : List String) : Option (List String) :=
  let rec go : List String → Option (List String) → Option (List String)
    | [], best => best
    | s :: rest, best =>
      let best' := if isDigitSegment s && !rest.isEmpty then some rest else best
      go rest best'
  go segs none

def stripPrivateSegments : List String → Nat → List String
  | segs, 0 => segs
  | "_private" :: rest, k + 1 =>
    match stripAfterLastDigit rest with
    | some after => stripPrivateSegments after k
    | none => stripPrivateSegments rest k
  | segs, _ + 1 => segs

/-- Strip flattened macro-hygiene suffixes (`_@.<mod>._hyg.<n>`) while never
letting a leading or forged `_@` segment erase the real name. -/
def stripMacroSegments (segs : List String) : List String :=
  let rec go (prefixRev : List String) : List String → List String
    | [] => prefixRev.reverse
    | "_@" :: rest =>
      if !prefixRev.isEmpty && prefixRev != ["_private"] &&
          (rest.contains "_hyg" || rest.contains "_hygCtx") then
        prefixRev.reverse
      else
        go prefixRev rest
    | s :: rest => go (s :: prefixRev) rest
  go [] segs

/-- Canonical user-facing segments: flattened, macro scopes erased (structurally
and as a flattened `_@` suffix) and `_private.<module>.<n>` prefixes stripped.
-/
def stormCanonSegments (n : Name) : List String :=
  let segs := stripMacroSegments (stormRawSegments n.eraseMacroScopes)
  stripPrivateSegments segs 8

def nativeEvalCanonNames : List (List String) :=
  [["Lean", "ofReduceBool"], ["Lean", "ofReduceNat"], ["Lean", "trustCompiler"],
   ["Lean", "reduceBool"], ["Lean", "reduceNat"]]

/-- Native-evaluation constant by canonicalized name. -/
def isCanonicalNativeEval (n : Name) : Bool :=
  (stormRawSegments n).contains "_native" || (stormCanonSegments n).contains "_native" ||
    nativeEvalCanonNames.contains (stormCanonSegments n)

/-- Native-evaluation constants never admitted provisionally (even under
`--provisional`): `Lean.trustCompiler`, `Lean.reduceBool`, `Lean.reduceNat`. -/
def isUnconditionalNativeForbidden (n : Name) : Bool :=
  let c := stormCanonSegments n
  c == ["Lean", "trustCompiler"] || c == ["Lean", "reduceBool"] || c == ["Lean", "reduceNat"]

/-- The exact provisional `native_decide` axiom spellings (`Lean.ofReduceBool`,
`Lean.ofReduceNat`, and exact `_native` auxiliaries). Excludes
`Lean.trustCompiler`, `Lean.reduceBool`, and `Lean.reduceNat`. -/
def isExactNativeEval (n : Name) : Bool :=
  n == `Lean.ofReduceBool || n == `Lean.ofReduceNat || n.components.any (· == `_native)

def segmentHas (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- Computational `partial_fixpoint` machinery in `Lean.Order` by canonicalized
name; the lattice-theoretic (`Prop`) `inductive_fixpoint` /
`coinductive_fixpoint` machinery is not matched. -/
def isComputationalPartialFixpoint (n : Name) : Bool :=
  match stormCanonSegments n with
  | "Lean" :: "Order" :: rest =>
    rest.any fun s =>
      s == "fix" || s.startsWith "fix_" || segmentHas s "CCPO" || segmentHas s "MonoBind" ||
        segmentHas s "MonadTail" || segmentHas s "FlatOrder" || segmentHas s "flatOrder" ||
        segmentHas s "csup" || s == "iterates" || s == "chain" || s.startsWith "chain_" ||
        s == "empty_chain" || s == "admissible" || s.startsWith "admissible_" ||
        s == "bot" || s == "bot'" || s == "bot_le" ||
        s.startsWith "instPartialOrderOption" || s.startsWith "instPartialOrderExcept" ||
        s.startsWith "instPartialOrderReader" || s.startsWith "instPartialOrderState"
  | _ => false

/-- Claim-cone check for one reached constant `n` from module `m`. -/
def checkClaimConeConst (n m : Name) : IO Unit := do
  if isComputationalPartialFixpoint n then
    fail s!"stage=claim_cone [partialFixpointInClaimCone] dependency on computational partial_fixpoint combinator {n} from {m}"
  if isUnconditionalNativeForbidden n then
    fail s!"stage=claim_cone [nativeDecideReached] dependency on forbidden native-evaluation constant {n} from {m}"
  if isCanonicalNativeEval n && !isExactNativeEval n then
    fail s!"stage=claim_cone [nativeDecideReached] dependency on spoofed native-evaluation name {n} from {m}"

/-- Provisional `native_decide` axiom (`Lean.ofReduceBool`, `Lean.ofReduceNat`,
and `_native` auxiliaries). Excludes `Lean.trustCompiler`, `Lean.reduceBool`,
and `Lean.reduceNat`, which are unconditionally rejected by
`checkClaimConeConst`. -/
def isNativeDecideAxiom (n : Name) : Bool :=
  !isUnconditionalNativeForbidden n &&
    (n == `Lean.ofReduceBool || n == `Lean.ofReduceNat ||
     (n.toString.splitOn "._native.").length > 1 || isCanonicalNativeEval n)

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
    (allowedAxiomModules : Array Name := #[]) (allowProvisionalNative : Bool := false) : IO Json := do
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
  let allowAxioms :=
    moduleName.toString.startsWith "Assumptions." || allowedAxiomModules.contains moduleName
  let allowModProvisional :=
    allowProvisionalNative && moduleName.toString.startsWith "Proof."
  let mut pEnv := parserEnv
  let mut state := initial
  let mut messages := log
  repeat
    let previous := state.pos
    let (stx, next, nextMessages) := Parser.parseCommand ctx {env := pEnv, options := {}} state messages
    state := next
    messages := nextMessages
    if messages.hasErrors || state.recovering then fail s!"command parser error in {moduleName}"
    if stx.isOfKind ``Parser.Command.eoi then break
    if state.pos <= previous then throw <| IO.userError "parser made no progress"
    inspectCommand stx allowAxioms allowModProvisional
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

/-- Verify that `ci` in `m`'s constant inventory either has primary
    `origin env ci.name == m`, or is a Lean-reserved auxiliary declaration
    (`Lean.isReservedName env ci.name`, e.g., lazily realized `.eq_k` /
    `.congr_simp` / `.splitter` theorems) identically realized by an audited
    sibling module `origMod` in `allowedSiblings` with identical kernel `type`
    and `value`. -/
def checkInventoryOrigin (env : Environment) (m : Name)
    (allowedSiblings : Name → Bool) (ci : ConstantInfo) : IO Unit := do
  let origMod ← origin env ci.name
  if origMod != m then
    unless allowedSiblings origMod && Lean.isReservedName env ci.name do
      fail s!"inventory origin mismatch {ci.name}"
    let some stored := env.checked.get.find? ci.name
      | fail s!"missing stored declaration {ci.name}"
    unless stored.type == ci.type && stored.value? true == ci.value? true do
      fail s!"stored declaration differs from inventory {ci.name}"

/-- Check whether `ci` is the Lean equation compiler's codegen-only `_unsafe_rec`
    companion for a total, safe, non-partial recursive definition `parent` in the
    same module. Such companions are never referenced by kernel terms and are
    rejected if reached in `closure`. -/
def isCodegenUnsafeRec (env : Environment) (modName : Name) (ci : ConstantInfo) : IO Bool := do
  if ci.isUnsafe || !ci.isPartial then return false
  let .str parent "_unsafe_rec" := ci.name | return false
  let some parentCi := env.checked.get.find? parent | return false
  if parentCi.isUnsafe || parentCi.isPartial then return false
  return (← origin env parent) == modName

def closure (lookup : Name → IO ConstantInfo) (provenance : Name → IO Name)
    (allowed : Array Name) (axioms : Array (String × String)) (roots : Array Name)
    (edgesOf : ConstantInfo → IO NameSet := declarationEdges) : IO (Array Name × Nat) := do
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
      checkClaimConeConst n m
      let ci ← lookup n
      if ci.isUnsafe || ci.isPartial then
        fail s!"dependency on unsafe/partial declaration {n} from {m}"
      if ci.isAxiom then
        unless axioms.contains (n.toString, m.toString) do fail s!"unapproved axiom {n} from {m}"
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

/-! ## Checker soundness storm guards

Pre-replay guards run immediately before every `Environment.replay` call
(`audit`, `downstreamAudit`, `verifyAudit`) and fail closed with
`stage=pre_replay`:

* `checkBoolTrueInvariant` / `checkBoolShadowNames`: `Bool`, `Bool.true` and
  `Bool.false` must be the universe-monomorphic standard-library `Init.Prelude`
  inductive and constructors (the kernel has a built-in fast path keyed on these
  names) in both the replay base and the audited environment, and no audited
  name may collide with them after canonicalization.
* `checkNestedInductiveAndProjIntegrity`: constructor naming and metadata
  consistency, nested container constructors, `_nested` names, recursor rules
  and `Expr.proj` targets (`ammkrn/nanoda_lib#97`).
* `checkCtorReturnLevels`: duplicate or undeclared universe parameters,
  unnormalized `imax` with a syntactically zero argument, and exact constructor
  return levels (`ammkrn/nanoda_lib#95`).

Dependency closures additionally reject computational `partial_fixpoint`
combinators and canonicalized native-evaluation spoofs
(`leanprover/lean4#16887`). The `spec-vacuity-audit` mode audits authored
specification declarations for vacuous binders (`google/zerocopy#4480`). All new
helpers are total (structural recursion or explicit fuel). -/

def originOf? (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  let mod ← env.header.modules[idx]?
  return mod.module

def renderIssue (tag : String) (decl module : Name) (detail : String) : String :=
  s!"[{tag}] {decl} ({module}): {detail}"

/-- `Bool` / `Bool.true` / `Bool.false` provenance, kind and universe invariant
on one environment (`label` is `base` or `env`). -/
def checkBoolTrueInvariant (label : String) (env : Environment) (isToolchainMod : Name → Bool) :
    Array String := Id.run do
  let mut vs : Array String := #[]
  let originIssue (n : Name) (pfx : String) : Option String :=
    match originOf? env n with
    | some m =>
      if m != `Init.Prelude then
        some (renderIssue s!"{pfx}BadOrigin" n m s!"{label}: originates from {m}, expected the standard-library Init.Prelude")
      else if !isToolchainMod m then
        some (renderIssue s!"{pfx}TargetRedefinesCore" n m s!"{label}: declared by an audited module named Init.Prelude")
      else none
    | none => some (renderIssue s!"{pfx}BadOrigin" n .anonymous s!"{label}: no module origin, expected Init.Prelude")
  match env.find? ``Bool with
  | none => vs := vs.push (renderIssue "v1BoolInductiveMissing" ``Bool .anonymous s!"{label}: Bool is not declared")
  | some ci =>
    let m := (originOf? env ``Bool).getD .anonymous
    if let some d := originIssue ``Bool "v1Bool" then vs := vs.push d
    unless ci.levelParams.isEmpty do
      vs := vs.push (renderIssue "v1BoolBadLevels" ``Bool m s!"{label}: {ci.levelParams.length} universe parameter(s), expected 0")
    let shapeOk : Bool := match ci with
      | .inductInfo iv =>
        !iv.isUnsafe && !iv.isRec && !iv.isReflexive && iv.numParams == 0 && iv.numIndices == 0 &&
          iv.numNested == 0 && iv.all == [``Bool] && iv.ctors == [``Bool.false, ``Bool.true] &&
          iv.type == .sort (.succ .zero)
      | _ => false
    unless shapeOk do
      vs := vs.push (renderIssue "v1BoolBadKind" ``Bool m s!"{label}: not the inductive `Bool : Type` with constructors [Bool.false, Bool.true]")
  for (ctor, idx, pfx) in [(``Bool.false, 0, "v1BoolFalse"), (``Bool.true, 1, "v1BoolTrue")] do
    match env.find? ctor with
    | none => vs := vs.push (renderIssue s!"{pfx}Missing" ctor .anonymous s!"{label}: not declared")
    | some ci =>
      let m := (originOf? env ctor).getD .anonymous
      if let some d := originIssue ctor pfx then vs := vs.push d
      unless ci.levelParams.isEmpty do
        vs := vs.push (renderIssue s!"{pfx}BadLevels" ctor m s!"{label}: {ci.levelParams.length} universe parameter(s), expected 0")
      let shapeOk : Bool := match ci with
        | .ctorInfo cv =>
          !cv.isUnsafe && cv.induct == ``Bool && cv.cidx == idx && cv.numParams == 0 &&
            cv.numFields == 0 && cv.type == mkConst ``Bool
        | _ => false
      unless shapeOk do
        vs := vs.push (renderIssue s!"{pfx}BadKind" ctor m s!"{label}: not the field-less constructor #{idx} of Bool")
  return vs

def boolCanonNames : List (List String) := [["Bool"], ["Bool", "true"], ["Bool", "false"]]

/-- No audited declaration or IR helper (`(name, module)`) may canonicalize to
`Bool`, `Bool.true` or `Bool.false`. -/
def checkBoolShadowNames (names : Array (Name × Name)) : Array String :=
  names.foldl (init := #[]) fun vs (n, m) =>
    let c := stormCanonSegments n
    let tail2 := c.drop (c.length - 2)
    if boolCanonNames.contains c then
      vs.push (renderIssue "v1BoolShadowName" n m "audited name canonicalizes to Bool, Bool.true or Bool.false")
    else if tail2 == ["Bool", "true"] || tail2 == ["Bool", "false"] then
      vs.push (renderIssue "v1BoolShadowName" n m
        "audited name ends in a nested Bool.true / Bool.false constructor spelling")
    else vs

/-- Memoized, fuel-bounded fold over every distinct subterm (`none` on fuel
exhaustion). -/
def foldSubterms {σ : Type} (roots : List Expr) (fuel : Nat) (init : σ) (f : σ → Expr → σ) :
    Option σ := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut stack := roots
  let mut acc := init
  for _ in [0:fuel] do
    match stack with
    | [] => break
    | x :: rest =>
      stack := rest
      if seen.contains x then continue
      seen := seen.insert x
      acc := f acc x
      match x with
      | .app g a => stack := g :: a :: stack
      | .lam _ t b _ | .forallE _ t b _ => stack := t :: b :: stack
      | .letE _ t v b _ => stack := t :: v :: b :: stack
      | .mdata _ b | .proj _ _ b => stack := b :: stack
      | _ => pure ()
  if stack.isEmpty then some acc else none

def storedExprs (ci : ConstantInfo) : List Expr :=
  let base := ci.type :: (match ci.value? (allowOpaque := true) with | some v => [v] | none => [])
  match ci with
  | .recInfo rv => base ++ rv.rules.map (·.rhs)
  | _ => base

def stormExprFuel : Nat := 8000000

def ctorNamePrefixed (ind ctor : Name) : Bool := ind.isPrefixOf ctor && ctor != ind

/-- Same macro scopes (context, imports and scope numbers), so erasing them is a
faithful comparison. -/
def sameMacroScopes (a b : Name) : Bool :=
  a.hasMacroScopes && b.hasMacroScopes &&
    (let ma := extractMacroScopes a
     let mb := extractMacroScopes b
     ma.ctx == mb.ctx && ma.imported == mb.imported && ma.scopes == mb.scopes)

/-- Constructor naming accepted from genuine Lean output: a strict prefix, a
same-module private constructor (`structure S where private mk ::`), identical
macro scopes (`S._@.M._hyg.1` / `S.mk._@.M._hyg.1`), or the same-module
computed-field implementation pattern `X._impl` / `X.c._impl` for a constructor
`X.c` of the inductive `X`. -/
def ctorNameOk (env : Environment) (ind ctor : Name) : Bool :=
  ctorNamePrefixed ind ctor ||
  (!isPrivateName ind && isPrivateName ctor &&
    match originOf? env ind, originOf? env ctor with
    | some mi, some mc =>
      mi == mc && ctor == mkPrivateNameCore mi (privateToUserName ctor) &&
        ctorNamePrefixed ind (privateToUserName ctor)
    | _, _ => false) ||
  (sameMacroScopes ind ctor &&
    (ctorNamePrefixed ind.eraseMacroScopes ctor.eraseMacroScopes ||
      (!isPrivateName ind.eraseMacroScopes && isPrivateName ctor.eraseMacroScopes &&
        match originOf? env ind, originOf? env ctor with
        | some mi, some mc =>
          mi == mc && ctorNamePrefixed ind.eraseMacroScopes (privateToUserName ctor.eraseMacroScopes)
        | _, _ => false))) ||
  (match ind, ctor with
   | .str x "_impl", .str c "_impl" =>
     ctorNamePrefixed x c && originOf? env x == originOf? env ind &&
       (match env.find? x with
        | some (.inductInfo xv) => xv.ctors.contains c
        | _ => false)
   | _, _ => false)

def unprefixedCtors (env : Environment) (targetInds : Std.HashMap Name InductiveVal) (c : Name) : List Name :=
  match targetInds[c]? <|> (match env.find? c with | some (.inductInfo iv) => some iv | _ => none) with
  | some iv => iv.ctors.filter (!ctorNamePrefixed c ·)
  | none => []

def getAppFnConsumeMData : Expr → Expr
  | .mdata _ b => getAppFnConsumeMData b
  | .app f _ => getAppFnConsumeMData f
  | e => e

def getAppArgsConsumeMData : Expr → List Expr
  | .mdata _ b => getAppArgsConsumeMData b
  | .app f a => a :: getAppArgsConsumeMData f
  | _ => []

/-- Bounded head reduction of an `Expr.proj` scrutinee or `let` value: peels
`mdata` (also inside the application spine), substitutes `let`, beta-reduces a
lambda head, and unfolds each local definition in `targetDefs` at most once. One
recursive call per step, so the work is linear in `fuel`. -/
def whnfProjScrut (targetDefs : Std.HashMap Name DefinitionVal := {})
    (seen : NameSet := {}) : Nat → Expr → Expr
  | 0, e => e
  | fuel + 1, e =>
    match e with
    | .mdata _ b => whnfProjScrut targetDefs seen fuel b
    | .letE _ _ v b _ => whnfProjScrut targetDefs seen fuel (b.instantiate1 v)
    | .const c _ =>
      if !seen.contains c then
        match targetDefs[c]? with
        | some dv => whnfProjScrut targetDefs (seen.insert c) fuel dv.value
        | none => e
      else e
    | .app .. =>
      let h := getAppFnConsumeMData e
      let args := (getAppArgsConsumeMData e).reverse.toArray
      match h with
      | .lam .. => whnfProjScrut targetDefs seen fuel (h.beta args)
      | .letE _ _ v b _ => whnfProjScrut targetDefs seen fuel (mkAppN (b.instantiate1 v) args)
      | .const c _ =>
        if !seen.contains c then
          match targetDefs[c]? with
          | some dv => whnfProjScrut targetDefs (seen.insert c) fuel (mkAppN dv.value args)
          | none => mkAppN h args
        else mkAppN h args
      | _ => mkAppN h args
    | _ => e

/-- Shared per-declaration budget for `let`-bound constructor projection walks.
-/
def letProjBudget : Nat := 4000000

/-- If `f` is a lambda spine `(fun x_0 ... x_k => b)` applied to `k` arguments
(peeling `mdata`), return `b` so that the next argument `a` in `.app f a`
corresponds to `.bvar 0` inside `b`. -/
def peelLamAtApp (f : Expr) : Option Expr :=
  let rec spine (e : Expr) (k : Nat) : Expr × Nat :=
    match e with
    | .mdata _ b => spine b k
    | .app g _ => spine g (k + 1)
    | _ => (e, k)
  let rec dropLams : Expr → Nat → Option Expr
    | .mdata _ b, k => dropLams b k
    | .lam _ _ b _, 0 => some b
    | .lam _ _ b _, k + 1 => dropLams b k
    | _, _ => none
  let (h, k) := spine f 0
  dropLams h k

/-- Projections of the `let`-bound or lambda-bound variable (`bvar` at the
binder depth) inside `body` whose structure differs from the bound constructor's
inductive. Memoized on (subterm, depth), pruned by the cached loose-bvar range,
and bounded by a shared `budget`; returns the issues and the remaining budget,
or `none` on exhaustion so callers fail closed. -/
def letBoundCtorProjIssues (targetDefs : Std.HashMap Name DefinitionVal)
    (sv : ConstructorVal) (ctorName : Name) (body : Expr)
    (budget : Nat) : Option (Array String × Nat) := Id.run do
  let mut seen : Std.HashSet (Expr × Nat) := {}
  let mut stack : List (Expr × Nat) := [(body, 0)]
  let mut acc : Array String := #[]
  let mut left := budget
  while left > 0 do
    match stack with
    | [] => break
    | (e, depth) :: rest =>
      stack := rest
      left := left - 1
      if e.looseBVarRange ≤ depth || seen.contains (e, depth) then continue
      seen := seen.insert (e, depth)
      match e with
      | .proj s _ scrut =>
        if let .bvar k := whnfProjScrut targetDefs {} 16 scrut then
          if k == depth && sv.induct != s then
            acc := acc.push s!"projection of {s} applied to bound constructor {ctorName} of {sv.induct}"
        stack := (scrut, depth) :: stack
      | .mdata _ b => stack := (b, depth) :: stack
      | .app f a =>
        if let some b := peelLamAtApp f then
          if let .bvar k := whnfProjScrut targetDefs {} 16 a then
            if k == depth then stack := (b, 0) :: stack
        stack := (f, depth) :: (a, depth) :: stack
      | .lam _ t b _ | .forallE _ t b _ => stack := (t, depth) :: (b, depth + 1) :: stack
      | .letE _ t v b _ =>
        if let .bvar k := whnfProjScrut targetDefs {} 16 v then
          if k == depth then stack := (b, 0) :: stack
        stack := (t, depth) :: (v, depth) :: (b, depth + 1) :: stack
      | _ => pure ()
  if stack.isEmpty then some (acc, left) else none

def peelForalls : Expr → Nat → Option Expr
  | e, 0 => some e.consumeMData
  | e, n + 1 =>
    match e.consumeMData with
    | .forallE _ _ b _ => peelForalls b n
    | _ => none

/-- Is `dv` a type former (its type ends in a `Sort` after binders, `letE`, and
bounded unfolding of type aliases)? Returns `none` on fuel exhaustion so callers
fail closed. -/
def isTypeFormerDefFuel (env : Environment) (targetDefs : Std.HashMap Name DefinitionVal)
    (dv : DefinitionVal) (fuel : Nat := 128) : Option Bool := Id.run do
  let mut cur := dv.type
  let mut seen : NameSet := ({} : NameSet).insert dv.name
  for _ in [0:fuel] do
    match cur.consumeMData with
    | .forallE _ _ b _ => cur := b
    | .letE _ _ _ b _ => cur := b
    | .sort _ => return some true
    | e' =>
      match getAppFnConsumeMData e' with
      | .const c _ =>
        if seen.contains c then return some false
        seen := seen.insert c
        match targetDefs[c]? <|> (match env.find? c with | some (.defnInfo d) => some d | _ => none) with
        | some d => cur := d.value
        | none => return some false
      | _ => return some false
  return none

def buildTypeFormerMap (env : Environment) (targetDefs : Std.HashMap Name DefinitionVal) :
    Std.HashMap Name Bool × Array Name := Id.run do
  let mut m : Std.HashMap Name Bool := {}
  let mut exh : Array Name := #[]
  for (n, dv) in targetDefs.toList do
    match isTypeFormerDefFuel env targetDefs dv with
    | some b => m := m.insert n b
    | none => exh := exh.push n
  return (m, exh)

def forallDomains : Expr → Nat → List Expr
  | _, 0 => []
  | e, n + 1 =>
    match e.consumeMData with
    | .forallE _ t b _ => t :: forallDomains b n
    | _ => []

/-- Inductives the kernel accepts as `Expr.proj` targets: exactly one
constructor and no indices (recursive and nested structures included). -/
def projTargetCtor? (env : Environment) (targetInds : Std.HashMap Name InductiveVal)
    (targetCtors : Std.HashMap Name ConstructorVal) (indName : Name) : Option ConstructorVal := do
  let iv ← targetInds[indName]? <|> (match env.find? indName with | some (.inductInfo iv) => some iv | _ => none)
  guard (iv.ctors.length == 1 && iv.numIndices == 0)
  let c ← iv.ctors.head?
  targetCtors[c]? <|> (match env.find? c with | some (.ctorInfo cv) => some cv | _ => none)

/-- Nested inductive and `Expr.proj` integrity (`ammkrn/nanoda_lib#97`). -/
def checkNestedInductiveAndProjIntegrity (env : Environment)
    (targets : Array (Name × ConstantInfo)) (names : Array (Name × Name))
    (fuel : Nat := stormExprFuel) : Array String := Id.run do
  let mut vs : Array String := #[]
  for (n, m) in names do
    if (stormRawSegments n).any (·.startsWith "_nested") || (stormCanonSegments n).any (·.startsWith "_nested") then
      vs := vs.push (renderIssue "v2NestedNameCollision" n m "audited name uses the reserved nested-auxiliary `_nested` namespace")
  let mut ctorOwner : Std.HashMap Name Name := {}
  for (m, ci) in targets do
    if let .inductInfo iv := ci then
      for c in iv.ctors do
        match ctorOwner[c]? with
        | some other => vs := vs.push (renderIssue "v2CtorCollision" c m s!"constructor listed by both {other} and {iv.name}")
        | none => ctorOwner := ctorOwner.insert c iv.name
  let targetDefs : NameSet := targets.foldl (init := {}) fun s (_, ci) =>
    match ci with | .defnInfo _ => s.insert ci.name | _ => s
  let targetInds : Std.HashMap Name InductiveVal := targets.foldl (init := {}) fun s (_, ci) =>
    match ci with | .inductInfo iv => s.insert ci.name iv | _ => s
  let targetCtors : Std.HashMap Name ConstructorVal := targets.foldl (init := {}) fun s (_, ci) =>
    match ci with | .ctorInfo cv => s.insert ci.name cv | _ => s
  let targetDefVals : Std.HashMap Name DefinitionVal := targets.foldl (init := {}) fun s (_, ci) =>
    match ci with | .defnInfo dv => s.insert ci.name dv | _ => s
  let (typeFormerMap, tfExhausted) := buildTypeFormerMap env targetDefVals
  for n in tfExhausted do
    vs := vs.push (renderIssue "auditFuelExhausted" n ((originOf? env n).getD .anonymous)
      "type-former alias chain exceeded its fuel")
  for (m, ci) in targets do
    match ci with
    | .inductInfo iv =>
      unless iv.all.contains iv.name do
        vs := vs.push (renderIssue "v2InductiveMetadataMismatch" iv.name m "inductive missing from its own `all` list")
      for j in iv.all do
        match targetInds[j]?.map ConstantInfo.inductInfo <|> env.find? j with
        | some (.inductInfo jv) =>
          unless jv.all == iv.all && jv.numParams == iv.numParams && jv.levelParams == iv.levelParams do
            vs := vs.push (renderIssue "v2InductiveMetadataMismatch" iv.name m s!"mutual block member {j} disagrees on all/numParams/levelParams")
        | _ => vs := vs.push (renderIssue "v2InductiveMetadataMismatch" iv.name m s!"mutual block member {j} is not an inductive")
      let mut idx := 0
      for c in iv.ctors do
        match targetCtors[c]?.map ConstantInfo.ctorInfo <|> env.find? c with
        | some (.ctorInfo cv) =>
          unless cv.induct == iv.name && cv.cidx == idx && cv.numParams == iv.numParams && cv.levelParams == iv.levelParams do
            vs := vs.push (renderIssue "v2InductiveMetadataMismatch" c m s!"constructor metadata disagrees with {iv.name}")
        | _ => vs := vs.push (renderIssue "v2InductiveMetadataMismatch" c m s!"listed constructor of {iv.name} is not a constructor")
        idx := idx + 1
      let mentionsBlock (e : Expr) : Bool := (e.find? fun x => match x with
        | .const c _ => iv.all.contains c
        | _ => false).isSome
      let mut pending : List (Expr × Bool) := []
      for c in iv.ctors do
        if let some cv := targetCtors[c]? <|> (match env.find? c with | some (.ctorInfo cv) => some cv | _ => none) then
          pending := (forallDomains cv.type (cv.numParams + cv.numFields)).map (·, false) ++ pending
      let mut seenDefs : NameSet := {}
      let mut reported : NameSet := {}
      let mut exhausted := false
      let mut steps := 0
      while steps < 4096 do
        steps := steps + 1
        match pending with
        | [] => break
        | (e, inAlias) :: rest =>
          pending := rest
          let heads? := foldSubterms [e] fuel (#[] : Array Name) fun acc x =>
            let x' := whnfProjScrut {} {} 32 x
            match getAppFnConsumeMData x' with
            | .const c _ =>
              if iv.all.contains c then acc
              else if inAlias || (getAppArgsConsumeMData x').any mentionsBlock then acc.push c
              else acc
            | _ => acc
          let some heads := heads? | exhausted := true; break
          for c in heads do
            if reported.contains c then continue
            match targetInds[c]?.map ConstantInfo.inductInfo <|> targetDefVals[c]?.map ConstantInfo.defnInfo <|> env.find? c with
            | some (.inductInfo _) =>
              let bad := unprefixedCtors env targetInds c
              unless bad.isEmpty do
                reported := reported.insert c
                vs := vs.push (renderIssue "v2NestedContainerNonPrefixedCtor" iv.name m
                  s!"nested container {c} has constructors {bad} that lack the {c} prefix")
            | some (.defnInfo dv) =>
              if targetDefs.contains c && !seenDefs.contains c && typeFormerMap.getD c false then
                seenDefs := seenDefs.insert c
                pending := (dv.value, true) :: pending
            | _ => pure ()
      if exhausted || !pending.isEmpty then
        vs := vs.push (renderIssue "auditFuelExhausted" iv.name m "nested-container alias walk exhausted its fuel")
    | .ctorInfo cv =>
      unless ctorNameOk env cv.induct cv.name do
        vs := vs.push (renderIssue "v2NonPrefixedCtor" cv.name m s!"constructor name does not carry its inductive {cv.induct} as a strict prefix")
      match targetInds[cv.induct]?.map ConstantInfo.inductInfo <|> env.find? cv.induct with
      | some (.inductInfo iv) =>
        unless iv.ctors[cv.cidx]? == some cv.name do
          vs := vs.push (renderIssue "v2InductiveMetadataMismatch" cv.name m s!"constructor is not entry #{cv.cidx} of {cv.induct}.ctors")
      | _ => vs := vs.push (renderIssue "v2InductiveMetadataMismatch" cv.name m s!"constructor parent {cv.induct} is not an inductive")
      if (peelForalls cv.type (cv.numParams + cv.numFields)).isNone then
        vs := vs.push (renderIssue "v2InductiveMetadataMismatch" cv.name m "constructor type has fewer than numParams + numFields binders")
    | .recInfo rv =>
      let major? : Option Name := match rv.name with
        | .str p "rec" => if rv.all.contains p then some p else none
        | _ => none
      let ruleCtors := rv.rules.map (·.ctor)
      let owner? : Option Name := match ruleCtors.head? with
        | some c => match targetCtors[c]? <|> (match env.find? c with | some (.ctorInfo cv) => some cv | _ => none) with
          | some cv => some cv.induct
          | none => none
        | none => major?
      let majorInd? : Option InductiveVal := match major? <|> owner? with
        | some ind => targetInds[ind]? <|> (match env.find? ind with | some (.inductInfo iv) => some iv | _ => none)
        | none => none
      let expected : Option (List Name) := majorInd?.map (·.ctors)
      let headParams := match rv.all.head? with
        | some h => (targetInds[h]? <|> (match env.find? h with | some (.inductInfo iv) => some iv | _ => none)).map (·.numParams)
        | none => none
      let mut ok := expected == some ruleCtors && headParams == some rv.numParams &&
        rv.numMotives ≥ rv.all.length && rv.numMotives > 0 && rv.numMinors ≥ rv.rules.length &&
        rv.all.eraseDups.length == rv.all.length
      for j in rv.all do
        match targetInds[j]? <|> (match env.find? j with | some (.inductInfo jv) => some jv | _ => none) with
        | some jv => ok := ok && jv.all == rv.all && jv.numParams == rv.numParams
        | none => ok := false
      if let some miv := majorInd? then
        ok := ok && rv.numIndices == miv.numIndices
      if let (some ind, some own) := (major?, owner?) then
        ok := ok && ind == own
      if major?.isNone then
        ok := ok && (match owner? with | some own => !rv.all.contains own | none => false)
      for r in rv.rules do
        match targetCtors[r.ctor]? <|> (match env.find? r.ctor with | some (.ctorInfo cv) => some cv | _ => none) with
        | some cv => ok := ok && r.nfields == cv.numFields
        | none => ok := false
      unless ok do
        vs := vs.push (renderIssue "v2MalformedRecRules" rv.name m
          s!"recursor rules {ruleCtors} / numParams {rv.numParams} do not match the constructors of its major inductive")
    | _ => pure ()
  for (m, ci) in targets do
    let ctorOf? (c : Name) : Option ConstructorVal :=
      targetCtors[c]? <|> (match env.find? c with | some (.ctorInfo sv) => some sv | _ => none)
    let r := foldSubterms (storedExprs ci) fuel ((#[] : Array String), some letProjBudget)
      fun (acc, budget?) e =>
      match e with
      | .proj s idx scrut =>
        match projTargetCtor? env targetInds targetCtors s with
        | none => (acc.push s!"projection .{idx} of {s}, which is not a one-constructor, index-free inductive", budget?)
        | some cv =>
          if idx ≥ cv.numFields then
            (acc.push s!"projection .{idx} of {s} is out of range ({cv.numFields} fields)", budget?)
          else
            match getAppFnConsumeMData (whnfProjScrut targetDefVals {} 32 scrut) with
            | .const c _ =>
              match ctorOf? c with
              | some sv =>
                if sv.induct != s then (acc.push s!"projection of {s} applied to constructor {c} of {sv.induct}", budget?)
                else (acc, budget?)
              | none => (acc, budget?)
            | _ => (acc, budget?)
      | .letE _ _ v b _ =>
        match getAppFnConsumeMData (whnfProjScrut targetDefVals {} 32 v), budget? with
        | .const c _, some budget =>
          match ctorOf? c with
          | some sv =>
            match letBoundCtorProjIssues targetDefVals sv c b budget with
            | some (issues, left) => (acc ++ issues, some left)
            | none => (acc, none)
          | none => (acc, budget?)
        | _, _ => (acc, budget?)
      | .app f a =>
        match peelLamAtApp f, budget? with
        | some b, some budget =>
          match getAppFnConsumeMData (whnfProjScrut targetDefVals {} 32 a) with
          | .const c _ =>
            match ctorOf? c with
            | some sv =>
              match letBoundCtorProjIssues targetDefVals sv c b budget with
              | some (issues, left) => (acc ++ issues, some left)
              | none => (acc, none)
            | none => (acc, budget?)
          | _ => (acc, budget?)
        | _, _ => (acc, budget?)
      | _ => (acc, budget?)
    match r with
    | none | some (_, none) =>
      vs := vs.push (renderIssue "auditFuelExhausted" ci.name m "projection walk exhausted its fuel")
    | some (issues, some _) =>
      for d in issues.toList.eraseDups do vs := vs.push (renderIssue "v2ProjIntegrity" ci.name m d)
  return vs

def stormLevelFuel : Nat := 1000000

/-- Memoized, fuel-bounded post-order analysis of a `Level` DAG:
`(defZero, hasUnnormalizedImax, hasLeftZeroImax, hasMVar, hasAnyImax, undeclared)`,
or `none` on fuel exhaustion so callers fail closed. -/
def inspectLevelDag (l : Level) (lps : List Name) (fuel : Nat := stormLevelFuel) :
    Option (Bool × Bool × Bool × Bool × Bool × List Name) := Id.run do
  match l with
  | .zero => return some (true, false, false, false, false, [])
  | .param p => return some (false, false, false, false, false, if lps.contains p then [] else [p])
  | .mvar _ => return some (false, false, false, true, false, [])
  | .succ .zero => return some (false, false, false, false, false, [])
  | .succ (.param p) => return some (false, false, false, false, false, if lps.contains p then [] else [p])
  | _ => pure ()
  let mut res : Std.HashMap Level (Bool × Bool × Bool × Bool × Bool) := {}
  let mut undeclared : List Name := []
  let mut seenUndecl : NameSet := {}
  let mut stack : List (Level × Bool) := [(l, false)]
  let mut left := fuel
  while left > 0 do
    match stack with
    | [] => break
    | (cur, ready) :: rest =>
      stack := rest
      left := left - 1
      if res.contains cur then continue
      match cur with
      | .zero => res := res.insert cur (true, false, false, false, false)
      | .param p =>
        if !lps.contains p && !seenUndecl.contains p then
          seenUndecl := seenUndecl.insert p
          undeclared := p :: undeclared
        res := res.insert cur (false, false, false, false, false)
      | .mvar _ => res := res.insert cur (false, false, false, true, false)
      | .succ a =>
        if ready then
          let (_, im, lzim, mv, anyIm) := res.getD a (false, true, true, true, true)
          res := res.insert cur (false, im, lzim, mv, anyIm)
        else
          stack := (a, false) :: (cur, true) :: stack
      | .max a b =>
        if ready then
          let (za, ima, lzima, mva, anyA) := res.getD a (false, true, true, true, true)
          let (zb, imb, lzimb, mvb, anyB) := res.getD b (false, true, true, true, true)
          res := res.insert cur (za && zb, ima || imb, lzima || lzimb, mva || mvb, anyA || anyB)
        else
          stack := (a, false) :: (b, false) :: (cur, true) :: stack
      | .imax a b =>
        if ready then
          let (za, ima, lzima, mva, _) := res.getD a (false, true, true, true, true)
          let (zb, imb, lzimb, mvb, _) := res.getD b (false, true, true, true, true)
          res := res.insert cur (zb, za || zb || ima || imb, (za && !zb) || lzima || lzimb, mva || mvb, true)
        else
          stack := (a, false) :: (b, false) :: (cur, true) :: stack
  if !stack.isEmpty then return none
  let some (dz, im, lzim, mv, anyIm) := res[l]? | return none
  return some (dz, im, lzim, mv, anyIm, undeclared)

def substLevelSyntacticFuel (σ : List (Name × Level)) (l : Level) (fuel : Nat := stormLevelFuel) :
    Option Level := Id.run do
  if σ.isEmpty then return some l
  match l with
  | .zero | .mvar _ => return some l
  | .param p => return some ((σ.lookup p).getD (.param p))
  | _ => pure ()
  let mut res : Std.HashMap Level Level := {}
  let mut stack : List (Level × Bool) := [(l, false)]
  let mut left := fuel
  while left > 0 do
    match stack with
    | [] => break
    | (cur, ready) :: rest =>
      stack := rest
      left := left - 1
      if res.contains cur then continue
      match cur with
      | .zero | .mvar _ => res := res.insert cur cur
      | .param p => res := res.insert cur ((σ.lookup p).getD (.param p))
      | .succ a =>
        if ready then res := res.insert cur (.succ (res.getD a a))
        else stack := (a, false) :: (cur, true) :: stack
      | .max a b =>
        if ready then res := res.insert cur (.max (res.getD a a) (res.getD b b))
        else stack := (a, false) :: (b, false) :: (cur, true) :: stack
      | .imax a b =>
        if ready then res := res.insert cur (.imax (res.getD a a) (res.getD b b))
        else stack := (a, false) :: (b, false) :: (cur, true) :: stack
  if !stack.isEmpty then return none
  return res[l]?

def levelDefZeroFuel (l : Level) : Option Bool :=
  (inspectLevelDag l []).map (·.1)

def levelHasUnnormalizedImax (l : Level) : Bool :=
  match inspectLevelDag l [] with
  | some (_, im, _, _, _, _) => im
  | none => true

/-- Non-normalizing universe substitution (`imax 0 u` stays `imax 0 u`). -/
def substLevelSyntactic (σ : List (Name × Level)) (l : Level) : Level :=
  (substLevelSyntacticFuel σ l).getD l

def exprLevels (e : Expr) : List Level :=
  match e with
  | .sort l => [l]
  | .const _ ls => ls
  | _ => []

def buildImaxDefSet (targetDefs : Std.HashMap Name DefinitionVal) (fuel : Nat) :
    NameSet × Array Name := Id.run do
  let mut direct : NameSet := {}
  let mut callers : Std.HashMap Name (Array Name) := {}
  let mut exh : Array Name := #[]
  for (n, dv) in targetDefs.toList do
    if dv.levelParams.isEmpty then continue
    let r := foldSubterms [dv.type, dv.value] fuel (false, false, (#[] : Array Name)) fun (hasIm, lExh, deps) x =>
      let (hasIm, lExh) := (exprLevels x).foldl (init := (hasIm, lExh)) fun (hi, le) l =>
        if hi || le then (hi, le)
        else match inspectLevelDag l dv.levelParams with
          | some (_, _, _, _, anyIm, _) => (hi || anyIm, le)
          | none => (hi, true)
      let deps := match x with
        | .const c _ => if targetDefs.contains c then deps.push c else deps
        | _ => deps
      (hasIm, lExh, deps)
    match r with
    | none => exh := exh.push n
    | some (hasIm, lExh, deps) =>
      if lExh then exh := exh.push n
      if hasIm then direct := direct.insert n
      for d in deps do
        callers := callers.insert d ((callers.getD d #[]).push n)
  let mut reach := direct
  let mut work := direct.toList
  for _ in [0:targetDefs.size + 1] do
    match work with
    | [] => break
    | cur :: rest =>
      work := rest
      for p in callers.getD cur #[] do
        unless reach.contains p do
          reach := reach.insert p
          work := p :: work
  return (reach, exh)

/-- Universe-level integrity (`ammkrn/nanoda_lib#95`). -/
def checkCtorReturnLevels (env : Environment) (targets : Array (Name × ConstantInfo))
    (fuel : Nat := stormExprFuel) : Array String := Id.run do
  let mut vs : Array String := #[]
  let targetDefs : Std.HashMap Name DefinitionVal := targets.foldl (init := {}) fun s (_, ci) =>
    match ci with | .defnInfo dv => s.insert ci.name dv | _ => s
  let targetInds : Std.HashMap Name InductiveVal := targets.foldl (init := {}) fun s (_, ci) =>
    match ci with | .inductInfo iv => s.insert ci.name iv | _ => s
  let targetConsts : Std.HashMap Name Nat := targets.foldl (init := {}) fun s (_, ci) =>
    s.insert ci.name ci.levelParams.length
  let (typeFormerMap, tfExh) := buildTypeFormerMap env targetDefs
  for n in tfExh do
    vs := vs.push (renderIssue "auditFuelExhausted" n ((originOf? env n).getD .anonymous)
      "type-former alias chain exceeded its fuel")
  let (imaxDefs, imExh) := buildImaxDefSet targetDefs fuel
  for n in imExh do
    vs := vs.push (renderIssue "auditFuelExhausted" n ((originOf? env n).getD .anonymous)
      "universe-level pre-scan exhausted its fuel")
  for (m, ci) in targets do
    let lps := ci.levelParams
    if lps.eraseDups.length != lps.length then
      vs := vs.push (renderIssue "v4DuplicateLevelParam" ci.name m s!"duplicate universe parameters {lps}")
    let r := foldSubterms (storedExprs ci) fuel
      (false, false, false, ([] : List Name), (#[] : Array String), ([] : List (Name × List Expr × List (Name × Level))))
      fun (imax0, hasMVar, lvlExh, undeclared, arityBad, zeroAliasApps) e =>
        let (imax0, hasMVar, lvlExh, undeclared) :=
          (exprLevels e).foldl (init := (imax0, hasMVar, lvlExh, undeclared)) fun (imax0, hasMVar, lvlExh, undeclared) l =>
            match inspectLevelDag l lps with
            | none => (imax0, hasMVar, true, undeclared)
            | some (_, im, _, mv, _, und) =>
              let undeclared := und.foldl (init := undeclared) fun u p =>
                if u.contains p then u else p :: u
              (imax0 || im, hasMVar || mv, lvlExh, undeclared)
        let (arityBad, lvlExh, zeroAliasApps) := match e with
          | .const c us =>
            let expected? := targetConsts[c]? <|> (env.find? c).map (·.levelParams.length)
            let arityBad := match expected? with
              | some exp =>
                if us.length != exp then
                  arityBad.push s!"constant {c} instantiated with {us.length} level(s), expected {exp}"
                else arityBad
              | none => arityBad
            match targetDefs[c]? with
            | some dv =>
              if !dv.levelParams.isEmpty && (imaxDefs.contains c || typeFormerMap.getD c false) then
                let (hasZero, zExh) := us.foldl (init := (false, false)) fun (hz, ze) u =>
                  match levelDefZeroFuel u with
                  | some b => (hz || b, ze)
                  | none => (hz, true)
                let zeroAliasApps := if hasZero then (c, [dv.type, dv.value], dv.levelParams.zip us) :: zeroAliasApps else zeroAliasApps
                (arityBad, lvlExh || zExh, zeroAliasApps)
              else (arityBad, lvlExh, zeroAliasApps)
            | none => (arityBad, lvlExh, zeroAliasApps)
          | _ => (arityBad, lvlExh, zeroAliasApps)
        (imax0, hasMVar, lvlExh, undeclared, arityBad, zeroAliasApps)
    match r with
    | none => vs := vs.push (renderIssue "auditFuelExhausted" ci.name m "universe-level walk exhausted its fuel")
    | some (imax0, hasMVar, lvlExh, undeclared, arityBad, zeroAliasApps) =>
      if lvlExh then
        vs := vs.push (renderIssue "auditFuelExhausted" ci.name m "universe-level DAG walk exhausted its fuel")
      if imax0 then
        vs := vs.push (renderIssue "v4UnnormalizedImaxZero" ci.name m "unnormalized `imax` with a syntactically zero argument")
      if hasMVar then
        vs := vs.push (renderIssue "v4UndeclaredLevelParam" ci.name m "universe level metavariable in stored declaration")
      unless undeclared.isEmpty do
        vs := vs.push (renderIssue "v4UndeclaredLevelParam" ci.name m s!"universe parameters {undeclared.reverse} are not declared in {lps}")
      for d in arityBad.toList.eraseDups do
        vs := vs.push (renderIssue "v4UndeclaredLevelParam" ci.name m d)
      unless zeroAliasApps.isEmpty do
        let mut apending : List (Name × List Expr × List (Name × Level)) := zeroAliasApps
        let mut aseen : Std.HashSet (Name × List Level) := {}
        let mut asteps := 0
        let mut aexhausted := false
        let mut abad : Array String := #[]
        while asteps < 4096 do
          asteps := asteps + 1
          match apending with
          | [] => break
          | (aname, aes, aσ) :: rest =>
            apending := rest
            if aseen.contains (aname, aσ.map (·.2)) then continue
            aseen := aseen.insert (aname, aσ.map (·.2))
            let ar := foldSubterms aes fuel (abad, false, ([] : List (Name × List Expr × List (Name × Level))))
              fun (abad, lex, more) x =>
                let (abad, lex) := (exprLevels x).foldl (init := (abad, lex)) fun (abad, lex) l =>
                  match substLevelSyntacticFuel aσ l with
                  | none => (abad, true)
                  | some l' =>
                    match inspectLevelDag l' [] with
                    | none => (abad, true)
                    | some (_, _, lzim, _, _, _) =>
                      if lzim then (abad.push s!"local alias {aname} instantiates to unnormalized level {l'}", lex)
                      else (abad, lex)
                match x with
                | .const c us =>
                  match us.mapM (substLevelSyntacticFuel aσ) with
                  | none => (abad, true, more)
                  | some us' =>
                    match targetDefs[c]? with
                    | some dv =>
                      if !dv.levelParams.isEmpty && (imaxDefs.contains c || typeFormerMap.getD c false) then
                        (abad, lex, (c, [dv.type, dv.value], dv.levelParams.zip us') :: more)
                      else (abad, lex, more)
                    | none => (abad, lex, more)
                | _ => (abad, lex, more)
            match ar with
            | none => aexhausted := true; break
            | some (b, lex, more) =>
              abad := b
              if lex then aexhausted := true; break
              apending := more ++ apending
        if aexhausted || !apending.isEmpty then
          vs := vs.push (renderIssue "auditFuelExhausted" ci.name m "alias level walk exhausted its fuel")
        for d in abad.toList.eraseDups do
          vs := vs.push (renderIssue "v4UnnormalizedImaxZero" ci.name m d)
    let .ctorInfo cv := ci | continue
    let canon : List Level := cv.levelParams.map Level.param
    let all : List Name := match targetInds[cv.induct]? <|> (match env.find? cv.induct with | some (.inductInfo iv) => some iv | _ => none) with
      | some iv => iv.all
      | none => [cv.induct]
    let mut retArgs : List Expr := []
    match peelForalls cv.type (cv.numParams + cv.numFields) with
    | some ret =>
      retArgs := getAppArgsConsumeMData ret
      match ret.getAppFn with
      | .const h us =>
        unless h == cv.induct && us == canon do
          vs := vs.push (renderIssue "v4NonCanonicalCtorReturnLevel" cv.name m s!"constructor returns {h}.{us}, expected exactly {cv.induct}.{canon}")
      | _ => vs := vs.push (renderIssue "v4NonCanonicalCtorReturnLevel" cv.name m "constructor return type is not an application of a constant")
    | none => vs := vs.push (renderIssue "v4NonCanonicalCtorReturnLevel" cv.name m "constructor type has too few binders")
    let mut pending : List (Expr × List (Name × Level)) :=
      ((forallDomains cv.type (cv.numParams + cv.numFields)) ++ retArgs).map (·, [])
    let mut steps := 0
    let mut badRec : Array String := #[]
    let mut exhausted := false
    let mut seenAlias : Std.HashSet (Name × List Level) := {}
    while steps < 4096 do
      steps := steps + 1
      match pending with
      | [] => break
      | (e, σ) :: rest =>
        pending := rest
        let r := foldSubterms [e] fuel (badRec, false, ([] : List (Name × Expr × List (Name × Level))))
          fun (badRec, lex, more) x =>
            match x with
            | .const c us =>
              match us.mapM (substLevelSyntacticFuel σ) with
              | none => (badRec, true, more)
              | some us' =>
                let badRec := if all.contains c && us' != canon then
                    badRec.push s!"recursive occurrence {c}.{us'} in constructor signature, expected {c}.{canon}"
                  else badRec
                match targetDefs[c]? with
                | some dv =>
                  if typeFormerMap.getD c false then
                    (badRec, lex, (c, dv.value, dv.levelParams.zip us') :: more)
                  else (badRec, lex, more)
                | none => (badRec, lex, more)
            | _ => (badRec, lex, more)
        match r with
        | none => exhausted := true; break
        | some (br, lex, more) =>
          badRec := br
          if lex then exhausted := true; break
          for (aliasName, v, σ') in more do
            unless seenAlias.contains (aliasName, σ'.map (·.2)) do
              seenAlias := seenAlias.insert (aliasName, σ'.map (·.2))
              pending := (v, σ') :: pending
    if exhausted || !pending.isEmpty then
      vs := vs.push (renderIssue "auditFuelExhausted" cv.name m "constructor field level walk exhausted its fuel")
    for d in badRec.toList.eraseDups do
      vs := vs.push (renderIssue "v4NonCanonicalCtorReturnLevel" cv.name m d)
  return vs

def stdlibPartExts : List String :=
  ["olean", "olean.server", "olean.private", "ir.sig", "ir"]

/-- Verify that a single standard-library module `m` resolves to the pinned
sysroot: if supplied in `arts`, its parts must be the exact companion set of
`m` in `libDir` and byte-identical to the sysroot files (with `.olean`
present); otherwise `Lean.findOLean m` must resolve to `libDir`. -/
def verifyStdlibModule (libDir : System.FilePath) (arts : NameMap ImportArtifacts)
    (m : Name) : IO Bool := do
  let sameBytes (a b : System.FilePath) : IO Bool := do
    try pure ((← IO.FS.readBinFile a) == (← IO.FS.readBinFile b)) catch _ => pure false
  let sysOlean := Lean.modToFilePath libDir m "olean"
  let sysOleanStr := sysOlean.toString
  if !sysOleanStr.endsWith ".olean" then return false
  let base := (sysOleanStr.dropEnd 6).toString
  let some oleanName := sysOlean.fileName | return false
  if !oleanName.endsWith ".olean" then return false
  let stem := (oleanName.dropEnd 6).toString
  match arts.find? m with
  | some a =>
    let parts := a.toArrays.foldl (· ++ ·) #[]
    if parts.isEmpty || !parts.any (fun p => p.fileName == some oleanName) then
      return false
    let mut suppliedExts : List String := []
    for p in parts do
      match p.fileName with
      | some f =>
        let matched := stdlibPartExts.find? fun ext => f == stem ++ "." ++ ext
        match matched with
        | some ext =>
          if suppliedExts.contains ext then return false
          unless ← sameBytes p ⟨base ++ "." ++ ext⟩ do return false
          suppliedExts := ext :: suppliedExts
        | none => return false
      | none => return false
    for ext in stdlibPartExts do
      let sysP : System.FilePath := ⟨base ++ "." ++ ext⟩
      if (← sysP.pathExists) && !suppliedExts.contains ext then
        return false
    return true
  | none =>
    try
      let rp ← IO.FS.realPath (← Lean.findOLean m)
      pure (rp == (← IO.FS.realPath sysOlean))
    catch _ => pure false

/-- Provenance predicate for the `Bool` and standard-library invariants: every
standard-library module in `loadedMods`, `arts`, or `Init.Prelude` must be
verified against the pinned sysroot (byte-identical companion parts when staged
in `arts`, or resolved directly from `sysroot`). -/
def mkToolchainModPred (sysroot : System.FilePath) (arts : NameMap ImportArtifacts)
    (auditedMods : Array Name) (loadedMods : Array Name := #[`Init.Prelude]) :
    IO (Name → Bool) := do
  let libDir := (← IO.FS.realPath sysroot) / "lib" / "lean"
  let mut toCheck : NameSet := ({} : NameSet).insert `Init.Prelude
  for m in loadedMods do
    if isStdlibMod m then toCheck := toCheck.insert m
  for (m, _) in arts.toList do
    if isStdlibMod m then toCheck := toCheck.insert m
  let mut badStdlib : NameSet := {}
  for m in toCheck do
    unless ← verifyStdlibModule libDir arts m do
      badStdlib := badStdlib.insert m
  return fun m =>
    isStdlibMod m && !auditedMods.contains m && !badStdlib.contains m

/-- All pre-replay guards; fails closed with `stage=pre_replay` before `replay`
is reached. `targets` are the declarations about to be audited/replayed
(`(module, decl)`), `names` every audited declaration and IR helper name
(`(name, module)`). -/
def preReplayGuards (base env : Environment) (targets : Array (Name × ConstantInfo))
    (names : Array (Name × Name)) (isToolchainMod : Name → Bool := isStdlibMod) : IO Unit := do
  let mut stdlibIssues : Array String := #[]
  for (label, e) in [("base", base), ("env", env)] do
    for m in e.header.modules do
      if isStdlibMod m.module && m.module != `Init.Prelude && !isToolchainMod m.module then
        stdlibIssues := stdlibIssues.push (renderIssue "v1StdlibProvenanceSpoofed" m.module m.module
          s!"{label}: standard-library module does not match pinned sysroot")
  let issues := stdlibIssues ++ checkBoolTrueInvariant "base" base isToolchainMod ++
    checkBoolTrueInvariant "env" env isToolchainMod ++ checkBoolShadowNames names ++
    checkNestedInductiveAndProjIntegrity env targets names ++ checkCtorReturnLevels env targets
  unless issues.isEmpty do
    let shown := (issues.extract 0 12).toList
    let more := if issues.size > 12 then s!" (+{issues.size - 12} more)" else ""
    fail s!"stage=pre_replay rejected ({issues.size} violation(s)): {"; ".intercalate shown}{more}"

/-- `(module, decl)` targets and `(name, module)` names of the given modules'
stored inventories. -/
def moduleTargets (env : Environment) (mods : Name → Bool) :
    Array (Name × ConstantInfo) × Array (Name × Name) := Id.run do
  let mut targets := #[]
  let mut names := #[]
  for m in env.header.modules, data in env.header.moduleData do
    if mods m.module then
      for ci in data.constants do
        targets := targets.push (m.module, ci)
        names := names.push (ci.name, m.module)
      for n in data.extraConstNames do
        names := names.push (n, m.module)
  return (targets, names)

/-! ### Authored specification vacuity (`google/zerocopy#4480`)

`collectUserDeclarations` extracts the declarations a source file authors
(tracking `namespace`, `section`, `end`, `mutual`, `in`, `private`, `where` and
`let rec`) from its parsed command AST, without elaborating anything.
`resolveAuthoredSpecDefs` maps them to stored constants of the same module
(private name first), and `inspectAuthoredSpecVacuity` audits every authored
`Prop`-valued definition for binders that do not influence its value after a
bounded, semantics-preserving reduction. Authored declarations are audited by
origin, never skipped by name, so a user declaration spelled like a compiler
auxiliary (`Spoof.noConfusion`, `Spoof.rec`, ...) gets no exemption, while
genuine compiler auxiliaries are never authored and never audited. -/

structure UserDecl where
  module : Name
  name : Name
  kind : String
  isPrivate : Bool
  isOptional : Bool
  deriving Inhabited, BEq

def UserDecl.toJson (d : UserDecl) : Json :=
  Json.mkObj [("module", Lean.toJson d.module.toString), ("name", Lean.toJson d.name.toString),
    ("kind", Lean.toJson d.kind), ("isPrivate", Lean.toJson d.isPrivate),
    ("isOptional", Lean.toJson d.isOptional)]

/-- Declaration kind tag and `declId` of a `Parser.Command.declaration` body. -/
def declKindAndId? (decl : Syntax) : Option (String × Option Syntax) :=
  let k := decl.getKind
  if k == ``Parser.Command.definition then some ("def", some decl[1])
  else if k == ``Parser.Command.abbrev then some ("abbrev", some decl[1])
  else if k == ``Parser.Command.theorem then some ("theorem", some decl[1])
  else if k == ``Parser.Command.opaque then some ("opaque", some decl[1])
  else if k == ``Parser.Command.axiom then some ("axiom", some decl[1])
  else if k == ``Parser.Command.inductive then some ("inductive", some decl[1])
  else if k == ``Parser.Command.classInductive then some ("classInductive", some decl[1])
  else if k == ``Parser.Command.structure then some ("structure", some decl[1])
  else if k == ``Parser.Command.instance then
    some ("instance", if decl[3].getNumArgs > 0 then some decl[3][0] else none)
  else none

def declModifiersPrivate (mods : Syntax) : Bool :=
  mods[2].getArgs.any (·.isOfKind ``Parser.Command.private) || mods[2].isOfKind ``Parser.Command.private

def qualifyDeclName (currNs id : Name) : Name :=
  if id.getRoot == `_root_ then id.replacePrefix `_root_ .anonymous else currNs ++ id

/-- `where` / `let rec` helpers (`Parser.Term.letRecDecl`) under `pfx`; bindings
inside tactic blocks or termination clauses are optional (they may legitimately
stay unelaborated). -/
def collectLetRecDecls (modName : Name) (isPriv : Bool) : Nat → Name → Bool → Syntax → Array UserDecl → Array UserDecl
  | 0, _, _, _, acc => acc
  | fuel + 1, pfx, inTactic, stx, acc =>
    let k := stx.getKind
    let inTactic := inTactic || k == ``Parser.Term.byTactic || k == ``Parser.Term.byTactic' ||
      k == ``Parser.Tactic.tacticSeq || k == ``Parser.Termination.suffix ||
      k == ``Parser.Termination.terminationBy || k == ``Parser.Termination.decreasingBy
    if k == ``Parser.Term.letRecDecl then
      let inner := stx[2][0]
      let isLetId := inner.isOfKind ``Parser.Term.letIdDecl
      if (isLetId || inner.isOfKind ``Parser.Term.letEqnsDecl) && inner[0][0].isIdent then
        let full := pfx ++ inner[0][0].getId
        let acc := acc.push { module := modName, name := full, kind := "letRec", isPrivate := isPriv, isOptional := inTactic }
        let bodyIdx := if isLetId then 4 else 3
        let acc := (inner.getArgs.toList.zip (List.range inner.getNumArgs)).foldl (init := acc)
          fun a (c, i) => collectLetRecDecls modName isPriv fuel (if i ≥ bodyIdx then full else pfx) inTactic c a
        stx.getArgs.toList.drop 3 |>.foldl (fun a c => collectLetRecDecls modName isPriv fuel full inTactic c a) acc
      else stx.getArgs.foldl (fun a c => collectLetRecDecls modName isPriv fuel pfx inTactic c a) acc
    else stx.getArgs.foldl (fun a c => collectLetRecDecls modName isPriv fuel pfx inTactic c a) acc

/-- Authored declarations of one top-level command under namespace `currNs`.
Declarations that cannot be attributed to a name are reported in the second
component. -/
def collectCommandDecls (modName : Name) : Nat → Name → Syntax → Array UserDecl × Array String →
    Array UserDecl × Array String
  | 0, _, _, acc => acc
  | fuel + 1, currNs, stx, (decls, unattributable) =>
    let k := stx.getKind
    if k == ``Parser.Command.declaration then
      match declKindAndId? stx[1] with
      | some (kind, some idStx) =>
        if idStx[0].isIdent then
          let full := qualifyDeclName currNs idStx[0].getId
          let isPriv := declModifiersPrivate stx[0]
          let decls := decls.push { module := modName, name := full, kind, isPrivate := isPriv, isOptional := false }
          let decls := if kind == "def" || kind == "abbrev" || kind == "theorem" || kind == "instance" || kind == "opaque" then
              collectLetRecDecls modName isPriv 100000 full false stx[1] decls
            else decls
          (decls, unattributable)
        else (decls, unattributable.push s!"{kind} without an identifier")
      | some ("instance", none) => (decls, unattributable)
      | some (kind, none) => (decls, unattributable.push s!"{kind} without an identifier")
      | none => (decls, unattributable.push s!"declaration form {stx[1].getKind}")
    else if k == ``Parser.Command.mutual then
      stx[1].getArgs.foldl (fun a c => collectCommandDecls modName fuel currNs c a) (decls, unattributable)
    else if k == ``Parser.Command.in then
      let unattr := if commandKinds.contains stx[0].getKind then unattributable
        else unattributable.push s!"unsupported command-in prefix {stx[0].getKind}"
      let ns := if stx[0].isOfKind ``Parser.Command.namespace then qualifyDeclName currNs stx[0][1].getId else currNs
      collectCommandDecls modName fuel ns stx[2] (decls, unattr)
    else if commandKinds.contains k then (decls, unattributable)
    else (decls, unattributable.push s!"unsupported command form {k}")

/-- Parse `path` (module `moduleName`) with `parserEnv` and collect its authored
declarations, tracking `namespace` / `section` / `end` scopes. -/
def collectUserDeclarations (parserEnv : Environment) (moduleName : Name) (path : System.FilePath) :
    IO (Array UserDecl × Array String) := do
  let text ← IO.FS.readFile path
  let ctx := Parser.mkInputContext text path.toString
  let (_, initial, log) ← Parser.parseHeader ctx
  if log.hasErrors || initial.recovering then fail s!"header parser error in {moduleName}"
  let mut pEnv := parserEnv
  let mut state := initial
  let mut messages := log
  let mut currNs : Name := .anonymous
  -- One entry per pushed scope: the number of namespace components it added.
  let mut scopes : List Nat := []
  let mut decls : Array UserDecl := #[]
  let mut unattributable : Array String := #[]
  for _ in [0:text.utf8ByteSize + 1] do
    let previous := state.pos
    let (stx, next, nextMessages) := Parser.parseCommand ctx {env := pEnv, options := {}} state messages
    state := next
    messages := nextMessages
    if messages.hasErrors || state.recovering then fail s!"command parser error in {moduleName}"
    if stx.isOfKind ``Parser.Command.eoi then
      return (decls, unattributable)
    if state.pos <= previous then throw <| IO.userError "parser made no progress"
    let (d, u) := collectCommandDecls moduleName 4096 currNs stx (decls, unattributable)
    decls := d
    unattributable := u
    if stx.isOfKind ``Parser.Command.namespace then
      let id := stx[1].getId
      for c in id.components do
        currNs := currNs ++ c
        scopes := 1 :: scopes
    else if stx.isOfKind ``Parser.Command.section then
      let n := if stx[2].getNumArgs > 0 then stx[2][0].getId.components.length else 1
      for _ in [0:max n 1] do scopes := 0 :: scopes
    else if stx.isOfKind ``Parser.Command.end then
      let n := if stx[1].getNumArgs > 0 then stx[1][0].getId.components.length else 1
      for _ in [0:max n 1] do
        match scopes with
        | [] => fail s!"unbalanced `end` in {moduleName}"
        | k :: rest =>
          scopes := rest
          for _ in [0:k] do currNs := currNs.getPrefix
    else if stx.isOfKind ``Parser.Command.open || stx.isOfKind ``Parser.Command.openScoped then
      for id in collectIdents stx do
        pEnv := Parser.parserExtension.activateScoped pEnv id
  fail s!"command parser did not terminate in {moduleName}"

/-- Kinds whose authored declarations are specification definitions (aligned
with `google/zerocopy#4480`: lemmas/`theorem`s are proofs, not specs). -/
def authoredSpecKinds : List String := ["def", "abbrev", "letRec", "opaque"]

/-- Map authored specification declarations to stored constants of their own
module, respecting `isPrivate` so a private helper can never shadow an authored
public declaration of the same user name. Unresolved non-optional declarations
are reported. -/
def resolveAuthoredSpecDefs (env : Environment) (decls : Array UserDecl) :
    Array (UserDecl × ConstantInfo) × Array String := Id.run do
  let mut resolved := #[]
  let mut issues := #[]
  for d in decls do
    unless authoredSpecKinds.contains d.kind do continue
    let privName := Name.mkNum (`_private ++ d.module) 0 ++ d.name
    let candidates :=
      if d.isPrivate then [privName]
      else if d.kind == "letRec" then [d.name, privName]
      else [d.name]
    let hit := candidates.findSome? fun c =>
      match env.find? c with
      | some ci => if originOf? env c == some d.module then some ci else none
      | none => none
    match hit with
    | some ci => resolved := resolved.push (d, ci)
    | none =>
      unless d.isOptional do
        issues := issues.push (renderIssue "v6AuthoredSpecUnresolved" d.name d.module
          s!"authored {d.kind} has no stored declaration in its module")
  return (resolved, issues)

/-- Compiler-generated wrappers and recursion combinators the vacuity reducer
never unfolds. -/
def isVacuityOpaqueAux (c : Name) : Bool :=
  c == ``WellFounded.fix || c == ``WellFounded.Nat.fix || c == ``WellFounded.fixF ||
    c == ``Acc.rec ||
    match c with
    | .str _ s =>
      s == "_unary" || s == "_mutual" || s == "_unsafe_rec" || s.startsWith "proof_" ||
        s == "brecOn" || s.startsWith "brecOn_" || s == "binductionOn"
    | _ => false

/-- Heads the reducer simplifies by rule after their arguments, instead of
unfolding. -/
def vacuityRuleHeads : List Name :=
  [``ite, ``dite, ``cond, ``Decidable.decide, ``cast, ``Eq.mpr, ``Eq.mp, ``Eq.ndrec, ``Not]

def natLitToCtorExpr : Expr → Option Expr
  | .lit (.natVal 0) => some (mkConst ``Nat.zero)
  | .lit (.natVal (n + 1)) => some (mkApp (mkConst ``Nat.succ) (mkRawNatLit n))
  | _ => none

/-- Decode a ground `Nat` literal or unary `Nat.zero` / `Nat.succ` chain
(bounded by `fuel`). -/
def natLitVal? : Expr → Nat → Option Nat
  | _, 0 => none
  | e, fuel + 1 => match e.consumeMData with
    | .lit (.natVal n) => some n
    | .const ``Nat.zero _ => some 0
    | .app f a =>
      if f.consumeMData.isConstOf ``Nat.succ then (natLitVal? a fuel).map (· + 1) else none
    | _ => none

def boolLitVal? (e : Expr) : Option Bool :=
  match e.consumeMData with
  | .const ``Bool.true _ => some true
  | .const ``Bool.false _ => some false
  | _ => none

/-- Number of leading `∀` binders of `e` (looking through `mdata`), at most
`fuel`. -/
def countForalls : Expr → Nat → Nat
  | _, 0 => 0
  | e, fuel + 1 => match e.consumeMData with
    | .forallE _ _ b _ => countForalls b fuel + 1
    | _ => 0

/-- Strip exactly `k` lambdas whose body does not use them; `none` otherwise. -/
def stripUnusedLams : Expr → Nat → Nat → Option Expr
  | e, 0, k => if e.hasLooseBVars && (List.range k).any e.hasLooseBVar then none else some (e.lowerLooseBVars k k)
  | e, n + 1, k => match e.consumeMData with
    | .lam _ _ b _ => stripUnusedLams b n k
    | _ => none

def isNegOfExpr (p q : Expr) : Bool :=
  q.isAppOfArity ``Not 1 && q.appArg! == p

/-- One local simplification of an already-reduced node. -/
def vacuityRule (env : Environment) (e : Expr) : Expr := Id.run do
  let tru := mkConst ``True
  let fls := mkConst ``False
  match e with
  | .forallE _ d b _ =>
    if b.isConstOf ``True || d.isConstOf ``False then return tru
    if !b.hasLooseBVar 0 then
      let b' := b.lowerLooseBVars 1 1
      if b' == d then return tru
      if d.isConstOf ``True then return b'
      if d.isAppOfArity ``And 2 && (d.appFn!.appArg! == b' || d.appArg! == b') then return tru
      if b'.isAppOfArity ``Or 2 && (b'.appFn!.appArg! == d || b'.appArg! == d) then return tru
    return e
  | _ => pure ()
  let f := e.getAppFn
  let args := e.getAppArgs
  let .const c _ := f | return e
  let rest (n : Nat) := args.extract n args.size
  if c == ``id && args.size ≥ 2 then return mkAppN args[1]! (rest 2)
  if c == ``Function.const && args.size ≥ 4 then return mkAppN args[2]! (rest 4)
  if c == ``Function.comp && args.size ≥ 6 then
    return mkAppN (mkApp args[3]! (mkApp args[4]! args[5]!)) (rest 6)
  if c == ``flip && args.size ≥ 6 then return mkAppN (mkApp2 args[3]! args[5]! args[4]!) (rest 6)
  if c == ``Decidable.decide && args.size ≥ 2 then
    if args[0]!.isConstOf ``True || args[1]!.consumeMData.isAppOfArity ``Decidable.isTrue 2 then
      return mkAppN (mkConst ``Bool.true) (rest 2)
    if args[0]!.isConstOf ``False || args[1]!.consumeMData.isAppOfArity ``Decidable.isFalse 2 then
      return mkAppN (mkConst ``Bool.false) (rest 2)
  if c == ``Nat.beq && args.size ≥ 2 then
    if let (some a, some b) := (natLitVal? args[0]! 64, natLitVal? args[1]! 64) then
      return mkAppN (mkConst (if a == b then ``Bool.true else ``Bool.false)) (rest 2)
  if c == ``Nat.ble && args.size ≥ 2 then
    if let (some a, some b) := (natLitVal? args[0]! 64, natLitVal? args[1]! 64) then
      return mkAppN (mkConst (if a ≤ b then ``Bool.true else ``Bool.false)) (rest 2)
  if c == ``ite && args.size ≥ 5 then
    if args[1]!.isConstOf ``True || args[2]!.consumeMData.isAppOfArity ``Decidable.isTrue 2 then
      return mkAppN args[3]! (rest 5)
    if args[1]!.isConstOf ``False || args[2]!.consumeMData.isAppOfArity ``Decidable.isFalse 2 then
      return mkAppN args[4]! (rest 5)
    if args[3]! == args[4]! then return mkAppN args[3]! (rest 5)
  if c == ``cond && args.size ≥ 4 then
    if args[1]!.isConstOf ``Bool.true then return mkAppN args[2]! (rest 4)
    if args[1]!.isConstOf ``Bool.false then return mkAppN args[3]! (rest 4)
    if args[2]! == args[3]! then return mkAppN args[2]! (rest 4)
  if c == ``dite && args.size ≥ 5 then
    let inst := args[2]!.consumeMData
    let isT := args[1]!.isConstOf ``True || inst.isAppOfArity ``Decidable.isTrue 2
    let isF := args[1]!.isConstOf ``False || inst.isAppOfArity ``Decidable.isFalse 2
    if isT then
      if let .lam _ _ t _ := args[3]!.consumeMData then
        if !t.hasLooseBVar 0 then return mkAppN (t.lowerLooseBVars 1 1) (rest 5)
      if inst.isAppOfArity ``Decidable.isTrue 2 then
        return mkAppN (mkApp args[3]! inst.appArg!) (rest 5)
      if args[1]!.isConstOf ``True then return mkAppN (mkApp args[3]! (mkConst ``True.intro)) (rest 5)
    if isF then
      if let .lam _ _ el _ := args[4]!.consumeMData then
        if !el.hasLooseBVar 0 then return mkAppN (el.lowerLooseBVars 1 1) (rest 5)
      if inst.isAppOfArity ``Decidable.isFalse 2 then
        return mkAppN (mkApp args[4]! inst.appArg!) (rest 5)
      if args[1]!.isConstOf ``False then
        return mkAppN (mkApp args[4]! (.lam `h (mkConst ``False) (.bvar 0) .default)) (rest 5)
    if let (.lam _ _ t _, .lam _ _ el _) := (args[3]!.consumeMData, args[4]!.consumeMData) then
      if !t.hasLooseBVar 0 && !el.hasLooseBVar 0 && t.lowerLooseBVars 1 1 == el.lowerLooseBVars 1 1 then
        return mkAppN (t.lowerLooseBVars 1 1) (rest 5)
  if (c == ``cast || c == ``Eq.mpr || c == ``Eq.mp) && args.size ≥ 4 then return mkAppN args[3]! (rest 4)
  if c == ``Eq.ndrec && args.size ≥ 6 then return mkAppN args[3]! (rest 6)
  if c == ``Eq.rec && args.size ≥ 6 then return mkAppN args[3]! (rest 6)
  if c == ``Eq && args.size == 3 then
    if args[1]! == args[2]! then return tru
    if let (some a, some b) := (natLitVal? args[1]! 64, natLitVal? args[2]! 64) then
      if a != b then return fls
    if let (some a, some b) := (boolLitVal? args[1]!, boolLitVal? args[2]!) then
      if a != b then return fls
    match args[1]!.consumeMData.getAppFn, args[2]!.consumeMData.getAppFn with
    | .const c1 _, .const c2 _ =>
      if c1 != c2 then
        match env.find? c1, env.find? c2 with
        | some (.ctorInfo v1), some (.ctorInfo v2) =>
          if v1.induct == v2.induct then return fls
        | _, _ => pure ()
    | _, _ => pure ()
  if c == ``Iff && args.size == 2 then
    let (a, b) := (args[0]!, args[1]!)
    if a == b then return tru
    if a.isConstOf ``True then return b
    if b.isConstOf ``True then return a
    if a.isConstOf ``False then return mkApp (mkConst ``Not) b
    if b.isConstOf ``False then return mkApp (mkConst ``Not) a
    if isNegOfExpr a b || isNegOfExpr b a then return fls
  if c == ``Not && args.size == 1 then
    if args[0]!.isConstOf ``True then return fls
    if args[0]!.isConstOf ``False then return tru
  if c == ``And && args.size == 2 then
    let (a, b) := (args[0]!, args[1]!)
    if a.isConstOf ``False || b.isConstOf ``False then return fls
    if isNegOfExpr a b || isNegOfExpr b a then return fls
    if a.isConstOf ``True then return b
    if b.isConstOf ``True || a == b then return a
  if c == ``Or && args.size == 2 then
    let (a, b) := (args[0]!, args[1]!)
    if a.isConstOf ``True || b.isConstOf ``True then return tru
    if isNegOfExpr a b || isNegOfExpr b a then return tru
    if a.isConstOf ``False then return b
    if b.isConstOf ``False || a == b then return a
  if c == ``Exists && args.size == 2 then
    if args[0]!.isConstOf ``False || args[0]!.isConstOf ``Empty || args[0]!.isConstOf ``PEmpty then
      return fls
    if let .lam _ _ b _ := args[1]!.consumeMData then
      if b.isConstOf ``False then return fls
  -- A stuck recursor whose minor premises all ignore their fields and agree.
  if let some (.recInfo rv) := env.find? c then
    let firstMinor := rv.numParams + rv.numMotives
    let majorIdx := firstMinor + rv.numMinors + rv.numIndices
    if args.size > majorIdx && rv.numMinors > 0 then
      let doms := (forallDomains rv.type (firstMinor + rv.numMinors)).drop firstMinor
      let bodies := (List.range rv.numMinors).filterMap fun j =>
        match doms[j]?, args[firstMinor + j]? with
        | some dom, some minor => stripUnusedLams minor (countForalls dom 256) (countForalls dom 256)
        | _, _ => none
      if bodies.length == rv.numMinors then
        if let b :: bs := bodies then
          if bs.all (· == b) then return mkAppN b (rest (majorIdx + 1))
  return e

/-- Recursion depth bound of the reducer: deep enough for long literal lists and
`let` chains in genuine specifications; total work is bounded by
`vacuitySteps`. -/
def vacuityFuel : Nat := 4096

/-- Reducer state: separate definition-unfold budgets for external/library defs
(`libUnfold`) vs. same-module user defs (`localUnfold`), a global step budget
(so work on shared or exponentially branching terms is bounded), and whether
the step/depth budget ran out (callers fail closed). -/
structure VacState where
  libUnfold : Nat
  localUnfold : Nat
  steps : Nat
  exhausted : Bool := false

/-- Spend one reducer step; `false` once the step budget is exhausted. -/
def vacTick : StateM VacState Bool := do
  let st ← get
  if st.steps == 0 then
    set { st with exhausted := true }
    return false
  set { st with steps := st.steps - 1 }
  return true

/-- Weak-head steps: `mdata`, `let`, beta, projections and recursors on
constructors, and non-recursive definition unfolding (bounded by separate
same-module and library unfold budgets). Fails closed on fuel exhaustion. -/
def vacuityHead (env : Environment) (modName : Name) : Nat → Expr → StateM VacState Expr
  | 0, e => do modify fun st => { st with exhausted := true }; pure e
  | fuel + 1, e => do
    unless (← vacTick) do return e
    match e with
    | .mdata _ b => vacuityHead env modName fuel b
    | .letE _ _ v b _ => vacuityHead env modName fuel (b.instantiate1 v)
    | .proj _ i s =>
      let s ← vacuityHead env modName fuel s
      match s.getAppFn with
      | .const c _ =>
        if let some (.ctorInfo cv) := env.find? c then
          if let some a := s.getAppArgs[cv.numParams + i]? then return ← vacuityHead env modName fuel a
        return e
      | _ => return e
    | _ =>
      let f := e.getAppFn
      if e.isApp && f.isLambda then return ← vacuityHead env modName fuel e.headBeta
      if e.isApp then
        if let .mdata _ f' := f then return ← vacuityHead env modName fuel (mkAppN f' e.getAppArgs)
      let .const c ls := f | return e
      let args := e.getAppArgs
      -- Standard transparent combinators cost only reducer steps (never library
      -- unfold budget), so chaining them cannot starve `libUnfold`.
      if c == ``id && args.size ≥ 2 then
        return ← vacuityHead env modName fuel (mkAppN args[1]! (args.extract 2 args.size)).headBeta
      if c == ``Function.const && args.size ≥ 4 then
        return ← vacuityHead env modName fuel (mkAppN args[2]! (args.extract 4 args.size)).headBeta
      if c == ``Function.comp && args.size ≥ 6 then
        return ← vacuityHead env modName fuel
          (mkAppN (mkApp args[3]! (mkApp args[4]! args[5]!)) (args.extract 6 args.size)).headBeta
      if c == ``flip && args.size ≥ 6 then
        return ← vacuityHead env modName fuel
          (mkAppN (mkApp2 args[3]! args[5]! args[4]!) (args.extract 6 args.size)).headBeta
      match env.find? c with
      | some (.recInfo rv) =>
        let majorIdx := rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices
        let some major := args[majorIdx]? | return e
        let major ← vacuityHead env modName fuel major
        let major := (natLitToCtorExpr major).getD major
        let .const mc _ := major.getAppFn | return e
        let some rule := rv.rules.find? (·.ctor == mc) | return e
        let margs := major.getAppArgs
        unless margs.size ≥ rule.nfields do return e
        let rhs := rule.rhs.instantiateLevelParams rv.levelParams ls
        let rhs := mkAppN rhs (args.extract 0 (rv.numParams + rv.numMotives + rv.numMinors))
        let rhs := mkAppN rhs (margs.extract (margs.size - rule.nfields) margs.size)
        vacuityHead env modName fuel (mkAppN rhs (args.extract (majorIdx + 1) args.size)).headBeta
      | some (.defnInfo dv) =>
        if vacuityRuleHeads.contains c || dv.value.getUsedConstants.contains c then
          return e
        if isVacuityOpaqueAux c then
          -- Structural recursion (`T.brecOn` / `T.binductionOn`) stays opaque
          -- unless its major premise is a constructor application (or a small
          -- `Nat` literal), where unfolding just runs the recursion on
          -- concrete data, e.g. `[x].length`.
          let concreteMajor : Bool ← match c with
            | .str p s =>
              if s == "brecOn" || s == "binductionOn" then
                match env.find? (p.str "rec") with
                | some (.recInfo rv) =>
                  match args[rv.numParams + rv.numMotives + rv.numIndices]? with
                  | some major =>
                    let major ← vacuityHead env modName fuel major
                    match major with
                    | .lit (.natVal n) => pure (n ≤ 64)
                    | _ =>
                      match major.getAppFn with
                      | .const mc _ => pure (match env.find? mc with | some (.ctorInfo _) => true | _ => false)
                      | _ => pure false
                  | none => pure false
                | _ => pure false
              else pure false
            | _ => pure false
          unless concreteMajor do return e
        let st ← get
        -- User code (the specification module and any other non-library
        -- module, so helpers cannot be split across modules to starve the
        -- budget) draws on `localUnfold`; library code on `libUnfold`, except
        -- `abbrev`-hinted library definitions, which are transparent aliases
        -- and cost only reducer steps.
        let isLibrary := match originOf? env c with
          | some m => isStdlibMod m || m.getRoot == `Lean
          | none => true
        if !isLibrary then
          if st.localUnfold == 0 then return e
          set { st with localUnfold := st.localUnfold - 1 }
        else if !(dv.hints matches .abbrev) then
          if st.libUnfold == 0 then return e
          set { st with libUnfold := st.libUnfold - 1 }
        vacuityHead env modName fuel (mkAppN (dv.value.instantiateLevelParams dv.levelParams ls) args).headBeta
      | _ => return e

/-- Bounded bottom-up vacuity reducer: head steps, then children, then local
rules. Fails closed on depth or step exhaustion. -/
def vacuityReduce (env : Environment) (modName : Name) : Nat → Expr → StateM VacState Expr
  | 0, e => do modify fun st => { st with exhausted := true }; pure e
  | fuel + 1, e => do
    unless (← vacTick) do return e
    let e ← vacuityHead env modName vacuityFuel e
    if (← get).exhausted then return e
    let e ← match e with
      | .app .. =>
        let args ← e.getAppArgs.mapM (vacuityReduce env modName fuel)
        let f := e.getAppFn
        let f ← if f.isConst then pure f else vacuityReduce env modName fuel f
        pure (mkAppN f args)
      | .lam n t b bi => pure (.lam n (← vacuityReduce env modName fuel t) (← vacuityReduce env modName fuel b) bi)
      | .forallE n t b bi => pure (.forallE n (← vacuityReduce env modName fuel t) (← vacuityReduce env modName fuel b) bi)
      | .proj s i b => pure (.proj s i (← vacuityReduce env modName fuel b))
      | e => pure e
    if (← get).exhausted then return e
    let e1 := vacuityRule env e
    let e2 ← vacuityHead env modName vacuityFuel e1
    if e2 != e1 then pure (vacuityRule env e2) else pure e2

/-- Unfold non-recursive type aliases (`abbrev MyProp := Prop`,
`abbrev MyPred := Nat → Prop`) at the head of a specification type; returns
`none` on fuel exhaustion so callers fail closed. -/
def whnfSpecType (env : Environment) : Nat → Expr → Option Expr
  | 0, _ => none
  | fuel + 1, e =>
    match e.consumeMData with
    | .letE _ _ v b _ => whnfSpecType env fuel (b.instantiate1 v)
    | e' =>
      let f := e'.getAppFn
      if e'.isApp && f.isLambda then whnfSpecType env fuel e'.headBeta
      else match f with
        | .const c ls =>
          match env.find? c with
          | some (.defnInfo dv) =>
            if isVacuityOpaqueAux c || dv.value.getUsedConstants.contains c then some e'
            else whnfSpecType env fuel (mkAppN (dv.value.instantiateLevelParams dv.levelParams ls) e'.getAppArgs).headBeta
          | _ => some e'
        | _ => some e'

/-- Check whether `ty` ends in `Prop` after peeling `∀` binders (checking the
raw constant head before unfolding, so typeclass projections like `LT.lt` /
`LE.le` are recognized as propositions, and recognizing `bvar` binders whose
declared type is `Prop`). -/
def isPropSyntactic (env : Environment) (binders : Array (Name × Expr × BinderInfo))
    (binderIdx : Nat) (ty : Expr) : Bool :=
  -- Number of binders before `Prop` in a type (unfolding aliases), if any.
  let rec propArity : Nat → Nat → Expr → Option Nat
    | 0, _, _ => none
    | n + 1, k, e =>
      match e.consumeMData with
      | .forallE _ _ b _ => propArity n (k + 1) b
      | .sort .zero => some k
      | e' =>
        match whnfSpecType env 16 e' with
        | some (.forallE _ _ b _) => propArity n (k + 1) b
        | some (.sort .zero) => some k
        | _ => none
  let rec peelTy : Nat → Nat → Expr → Bool
    | 0, _, _ => false
    | n + 1, depth, e =>
      match e.consumeMData with
      | .forallE _ _ b _ => peelTy n (depth + 1) b
      | .sort .zero => false
      | e' =>
        match e'.getAppFn with
        | .const c _ =>
          match env.find? c with
          | some ci =>
            -- Only a fully applied `Prop`-valued family is a proposition; a
            -- partial application such as `(f : MyPred 1)` is a predicate
            -- value.
            if (propArity 64 0 ci.type).any (· ≤ e'.getAppNumArgs) then true
            else match whnfSpecType env 16 e' with
              | some e'' => if e'' != e' then peelTy n depth e'' else false
              | none => false
          | none => false
        | .bvar k =>
          if k ≥ depth && binderIdx > (k - depth) then
            let targetIdx := binderIdx - 1 - (k - depth)
            match binders[targetIdx]? with
            | some (_, bt, _) => (propArity 16 0 bt).any (· ≤ e'.getAppNumArgs)
            | none => false
          else false
        | _ =>
          match whnfSpecType env 16 e' with
          | some e'' => if e'' != e' then peelTy n depth e'' else false
          | none => false
  peelTy 64 0 ty

def isUserNamedBinder (n : Name) (bi : BinderInfo) : Bool :=
  !n.isAnonymous && !n.hasMacroScopes && !n.isInaccessibleUserName && !bi.isInstImplicit &&
    (match n with | .str _ s => !s.startsWith "_" | _ => false)

/-- Shared unfold budgets (`libUnfold` for library defs, `localUnfold` for
same-module user defs) and global step budget of the vacuity reducer. -/
def vacuityUnfoldBudget : Nat := 24
def vacuityLocalUnfoldBudget : Nat := 256
def vacuitySteps : Nat := 200000

/-- Vacuity findings for authored `Prop`-valued specification definitions. -/
def inspectAuthoredSpecVacuity (env : Environment) (resolved : Array (UserDecl × ConstantInfo)) :
    Array Json := Id.run do
  let mut findings := #[]
  for (d, ci) in resolved do
    let some value := ci.value? (allowOpaque := true) | continue
    -- Binder telescope of the declared type (unfolding Prop/Pred aliases);
    -- only `Prop`-valued specifications are audited.
    let mut binders : Array (Name × Expr × BinderInfo) := #[]
    let mut tyOpt := whnfSpecType env 32 ci.type
    let mut tyExhausted := tyOpt.isNone
    for _ in [0:256] do
      match tyOpt with
      | none => tyExhausted := true; break
      | some (.forallE n t b bi) =>
        binders := binders.push (n, t, bi)
        tyOpt := whnfSpecType env 32 b
      | some _ => break
    if tyExhausted then
      findings := findings.push (Json.mkObj [("tag", toJson "auditFuelExhausted"),
        ("declaration", toJson ci.name.toString), ("module", toJson d.module.toString),
        ("detail", toJson "specification type alias unfolding exhausted its fuel")])
      continue
    let some ty := tyOpt | continue
    unless ty.isProp do continue
    -- Peel the value's lambdas, taking user binder names when the type
    -- telescope used an anonymous/inaccessible name, and eta-expanding any
    -- point-free remainder.
    let mut body := value
    let mut k := 0
    for i in [0:binders.size] do
      match body.consumeMData with
      | .lam ln _ b _ =>
        let (bn, bt, bi) := binders[i]!
        if !isUserNamedBinder bn bi && isUserNamedBinder ln bi then
          binders := binders.set! i (ln, bt, bi)
        body := b; k := k + 1
      | _ => break
    if k < binders.size then
      let extra := binders.size - k
      body := mkAppN (body.liftLooseBVars 0 extra) ((List.range extra).reverse.map mkBVar).toArray
    let (reduced, vst) :=
      (vacuityReduce env d.module vacuityFuel body).run
        { libUnfold := vacuityUnfoldBudget, localUnfold := vacuityLocalUnfoldBudget, steps := vacuitySteps }
    if vst.exhausted then
      findings := findings.push (Json.mkObj [("tag", toJson "auditFuelExhausted"),
        ("declaration", toJson ci.name.toString), ("module", toJson d.module.toString),
        ("detail", toJson "vacuity reducer exhausted its step or depth budget")])
      continue
    let n := binders.size
    let mut emittedUnused := false
    for i in [0:n] do
      let (bn, bt, bi) := binders[i]!
      unless isUserNamedBinder bn bi do continue
      if isPropSyntactic env binders i bt then continue
      -- Later binder types that mention this binder count as uses.
      let usedInTypes := (List.range n).any fun j =>
        j > i && (binders[j]!.2.1).hasLooseBVar (j - i - 1)
      if usedInTypes then continue
      unless reduced.hasLooseBVar (n - 1 - i) do
        emittedUnused := true
        findings := findings.push (Json.mkObj [("tag", toJson "v6AuthoredSpecUnusedBinder"),
          ("declaration", toJson ci.name.toString), ("module", toJson d.module.toString),
          ("binder", toJson bn.toString),
          ("detail", toJson s!"binder {bn} does not influence the specification after reduction")])
    if !emittedUnused && (reduced.isConstOf ``True || reduced.isConstOf ``False) then
      findings := findings.push (Json.mkObj [("tag", toJson "v6AuthoredSpecTrivial"),
        ("declaration", toJson ci.name.toString), ("module", toJson d.module.toString),
        ("detail", toJson s!"authored specification reduces to {reduced}")])
  return findings

/-- `spec-vacuity-audit`: authored declarations of `sources` (`[[mod, path]]`)
resolved in the compiled `modules` (default: the source modules; resolved
through `artifacts`, which may be empty, and the pinned `sysroot` /
`searchPath`) and audited for vacuity. Fails closed with `stage=spec_vacuity` on
any unresolved authored declaration, unattributable command, or finding. -/
def specVacuityAudit (j : Json) : IO Json := do
  let searchDirs := (← match j.getObjValAs? (Array String) "searchPath" with
    | .ok d => pure d
    | .error _ => pure #[]).toList.map System.FilePath.mk
  initSearchPath (← field (α := String) j "sysroot") searchDirs
  let sources ← field (α := Array (String × String)) j "sources"
  if sources.isEmpty then fail "spec-vacuity-audit requires sources"
  let parserMods ← match j.getObjValAs? (Array String) "parserModules" with
    | .ok arr => pure (arr.map String.toName)
    | .error _ => pure #[]
  let modules ← match j.getObjValAs? (Array String) "modules" with
    | .ok arr => pure (arr.map String.toName)
    | .error _ => pure (sources.map (·.1.toName))
  -- `importEnv` resolves admitted `artifacts` (which may be empty) and the
  -- pinned sysroot; only the parser environment (`Init`, `Std` and
  -- caller-admitted `parserModules`) runs extensions.
  let parserEnv ← importEnv j (#[`Init, `Std] ++ parserMods) true
  let mut decls : Array UserDecl := #[]
  let mut issues : Array String := #[]
  for (modStr, path) in sources do
    let (d, u) ← collectUserDeclarations parserEnv modStr.toName path
    decls := decls ++ d
    for x in u do issues := issues.push (renderIssue "v6UnattributableCommand" modStr.toName modStr.toName x)
  let env ← importEnv j modules
  let (resolved, unresolved) := resolveAuthoredSpecDefs env decls
  issues := issues ++ unresolved
  let findings := inspectAuthoredSpecVacuity env resolved
  for f in findings do
    let get (k : String) := (f.getObjValAs? String k).toOption.getD ""
    issues := issues.push s!"[{get "tag"}] {get "declaration"} ({get "module"}): {get "detail"}"
  unless issues.isEmpty do
    let shown := (issues.extract 0 12).toList
    let more := if issues.size > 12 then s!" (+{issues.size - 12} more)" else ""
    fail s!"stage=spec_vacuity rejected ({issues.size} issue(s)): {"; ".intercalate shown}{more}"
  return Json.mkObj [
    ("userDeclarations", .arr (decls.map UserDecl.toJson)),
    ("authoredSpecDefs", toJson resolved.size),
    ("findings", .arr findings)]

def audit (j : Json) (env : Environment) : IO Json := do
  let trusted ← names j "trusted"
  let foundation ← names j "foundation"
  validateGraph j env (trusted ++ foundation)
  let axiomPolicy ← field (α := Array (String × String)) j "axioms"
  let edgesOf ← mkCachedDeclarationEdges
  let mut locals : Std.HashMap Name ConstantInfo := {}
  let mut allNames : NameSet := {}
  let mut extraNames : NameSet := {}
  let mut inventory := #[]
  for m in env.header.modules, data in env.header.moduleData do
    unless data.constNames == data.constants.map ConstantInfo.name do fail s!"invalid inventory {m.module}"
    unless (trusted ++ foundation).contains m.module || isStdlibMod m.module do
      fail s!"foreign module {m.module}"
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
        unless stored.type == ci.type && stored.value? true == ci.value? true do
          fail s!"stored declaration differs from inventory {ci.name}"
        if (← isCodegenUnsafeRec env m.module ci) then
          extraNames := extraNames.insert ci.name
        else
          if ci.isUnsafe || ci.isPartial then fail s!"unsafe/partial Trusted declaration {ci.name}"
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
  let baseRoots := env.header.modules.filterMap fun m =>
    if foundation.contains m.module || isStdlibMod m.module then some m.module else none
  let base ← importEnv j baseRoots
  let arts ← artifacts j
  let loadedMods := env.header.modules.map (·.module) ++ base.header.modules.map (·.module)
  let isTool ← mkToolchainModPred (← field (α := String) j "sysroot") arts
    (trusted ++ foundation.filter (!isStdlibMod ·)) loadedMods
  let (auditTargets, auditNames) := moduleTargets env fun m =>
    trusted.contains m || (foundation.contains m && !isStdlibMod m)
  preReplayGuards base env auditTargets auditNames isTool
  let _ ← base.toKernelEnv.replay locals
  return Json.mkObj [
    ("graph", graphFor env (trusted ++ foundation)), ("declarations", .arr inventory),
    ("kernelDeclarations", toJson locals.size), ("compilerOnlyNames", toJson extraNames.size),
    ("reachableDeclarations", toJson visited), ("axioms", toJson reachedAxioms),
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
  let axiomPolicy ← field (α := Array (String × String)) j "axioms"
  let strictDownstream := theory ++ examples ++ claimModules
  let allDownstream := strictDownstream ++ testModules
  let allowedAll := foundation ++ trusted ++ allDownstream
  let lookup n := match env.checked.get.find? n with
    | some ci => pure ci | none => fail s!"missing dependency declaration {n}"
  let edgesOf ← mkCachedDeclarationEdges
  let mut replayLocals : Std.HashMap Name ConstantInfo := {}
  let mut claimTheoremsChecked := 0
  let mut claimRoots : Array Name := #[]
  let mut theoryExampleRoots : Array Name := #[]
  let mut localTestAxioms : NameSet := {}
  let mut seenModules : NameSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    unless allowedAll.contains m.module || isStdlibMod m.module do fail s!"foreign module {m.module}"
    if allDownstream.contains m.module then
      seenModules := seenModules.insert m.module
    if trusted.contains m.module || allDownstream.contains m.module then
      let mut testModRoots : List (Name × Name) := []
      let allowedSiblings : Name → Bool :=
        if allDownstream.contains m.module then allDownstream.contains else fun _ => false
      for ci in data.constants do
        checkInventoryOrigin env m.module allowedSiblings ci
        if !(← isCodegenUnsafeRec env m.module ci) then
          if trusted.contains m.module || strictDownstream.contains m.module then
            if ci.isUnsafe || ci.isPartial then fail s!"unsafe/partial declaration {ci.name} in {m.module}"
            if ci.isAxiom then fail s!"strict axiom declaration {ci.name} in {m.module}"
            replayLocals := replayLocals.insert ci.name ci
          else if testModules.contains m.module then
            if ci.isUnsafe || ci.isPartial then fail s!"unsafe/partial test declaration {ci.name} in {m.module}"
            if ci.isAxiom then localTestAxioms := localTestAxioms.insert ci.name
          if claimModules.contains m.module && kind ci == "theorem" then
            checkStatementOrigins lookup (origin env) theory claimModules ci.name ci.type edgesOf
            claimTheoremsChecked := claimTheoremsChecked + 1
            claimRoots := claimRoots.push ci.name
          else if (theory ++ examples).contains m.module then
            theoryExampleRoots := theoryExampleRoots.push ci.name
          else if testModules.contains m.module then
            testModRoots := (ci.name, ci.name) :: testModRoots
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
            checkClaimConeConst n modName
            let depCi ← lookup n
            if depCi.isUnsafe || depCi.isPartial then
              fail s!"{rootName} in {m.module} depends on unsafe/partial declaration {n} from {modName}"
            if depCi.isAxiom then
              if n == `sorryAx then fail s!"{rootName} in {m.module} depends on sorryAx"
              let isFoundational := axiomPolicy.contains (n.toString, modName.toString)
              let isSameFile := modName == m.module
              unless isFoundational || isSameFile do
                fail s!"{rootName} in {m.module} depends on foreign axiom {n} from {modName}"
            let deps := (← edgesOf depCi).toList.map fun d => (rootName, d)
            pending := deps ++ pending
  if !claimRoots.isEmpty then
    let _ ← closure lookup (origin env) (foundation ++ trusted ++ theory ++ claimModules) axiomPolicy claimRoots edgesOf
  if !theoryExampleRoots.isEmpty then
    let _ ← closure lookup (origin env) (foundation ++ trusted ++ theory ++ examples) axiomPolicy theoryExampleRoots edgesOf
  for reqMod in allDownstream do
    unless seenModules.contains reqMod do fail s!"missing required downstream module {reqMod}"
  let baseRoots := env.header.modules.filterMap fun m =>
    if foundation.contains m.module || isStdlibMod m.module then some m.module else none
  let base ← importEnv j baseRoots
  let arts ← artifacts j
  let loadedMods := env.header.modules.map (·.module) ++ base.header.modules.map (·.module)
  let isTool ← mkToolchainModPred (← field (α := String) j "sysroot") arts
    (trusted ++ allDownstream ++ foundation.filter (!isStdlibMod ·)) loadedMods
  let (dsTargets, dsNames) := moduleTargets env fun m =>
    trusted.contains m || allDownstream.contains m || (foundation.contains m && !isStdlibMod m)
  preReplayGuards base env dsTargets dsNames isTool
  let _ ← base.toKernelEnv.replay replayLocals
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
    for (modStr, srcPath) in sources do
      let _ ← inspectSource parserEnv modStr.toName srcPath #[] allowProvisionalNative
  let verifyModules ← names j "verifyModules"
  if verifyModules.isEmpty then fail "verifyModules must not be empty"
  let crateRollupMods ← match j.getObjValAs? (Array String) "crateRollupModules" with
    | .ok arr => pure (arr.map String.toName)
    | .error _ => pure #[]
  let allAuditModules := verifyModules ++ crateRollupMods
  let env ← importModules (allAuditModules.map fun n => { module := n }) {}
    (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private)
  unless env.header.modules.size == env.header.moduleData.size do
    throw <| IO.userError "module/data array alignment failure"
  let env := env.setExporting false
  let isFoundationMod := isStdlibMod
  let isTrustedMod (m : Name) : Bool :=
    m == `Trusted || m.toString.startsWith "Trusted."
  let isTheoryMod (m : Name) : Bool :=
    m == `Anneal || m.toString.startsWith "Anneal."
  let isAssumptionsMod (m : Name) : Bool :=
    m.toString.startsWith "Assumptions."
  let isWorkspaceMod (m : Name) : Bool :=
    let s := m.toString
    s.startsWith "Mir." || s.startsWith "Obligations." ||
    s.startsWith "Specs." || s.startsWith "Assumptions." ||
    s.startsWith "Proof." || s.startsWith "Verify." ||
    m == `CrateVerify || s.startsWith "CrateVerify."
  let lookup n := match env.checked.get.find? n with
    | some ci => pure ci
    | none => fail s!"missing dependency declaration {n}"
  let mut theoryMods : Array Name := #[]
  let mut workspaceMods : Array Name := #[]
  let mut baseMods : Array Name := #[]
  let mut replayLocals : Std.HashMap Name ConstantInfo := {}
  for m in env.header.modules, data in env.header.moduleData do
    unless isFoundationMod m.module || isTrustedMod m.module ||
           isTheoryMod m.module || isWorkspaceMod m.module do
      fail s!"foreign module {m.module}"
    if isTheoryMod m.module then
      theoryMods := theoryMods.push m.module
    if isWorkspaceMod m.module then
      workspaceMods := workspaceMods.push m.module
    else
      baseMods := baseMods.push m.module
    if isWorkspaceMod m.module then
      for ci in data.constants do
        checkInventoryOrigin env m.module isWorkspaceMod ci
        checkClaimConeConst ci.name m.module
        if !(← isCodegenUnsafeRec env m.module ci) then
          if ci.isUnsafe || ci.isPartial then
            fail s!"unsafe/partial declaration {ci.name} in {m.module}"
          if ci.isAxiom then
            if ci.name == `sorryAx then
              fail s!"incomplete proof (sorryAx) in {m.module}"
            else if isNativeDecideAxiom ci.name then
              unless allowProvisionalNative && m.module.toString.startsWith "Proof." do
                fail s!"unapproved native_decide axiom {ci.name} in {m.module} (provisional native evaluation requires --provisional)"
            else unless isAssumptionsMod m.module do
              fail s!"unapproved axiom declaration {ci.name} in {m.module} (axioms are only permitted in Assumptions.*)"
          replayLocals := replayLocals.insert ci.name ci
  let edgesOf ← mkCachedDeclarationEdges
  let mut cleanNonWorkspace : NameSet := {}
  let mut itemReports : Array Json := #[]
  for verifyMod in verifyModules do
    unless verifyMod.toString.startsWith "Verify." do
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
        checkClaimConeConst n modName
        if !isWorkspaceMod modName && !isNativeDecideAxiom n then
          visitedNonWorkspace := visitedNonWorkspace.insert n
        let depCi ← lookup n
        if depCi.isUnsafe || depCi.isPartial then
          fail s!"{thmName} depends on unsafe/partial declaration {n} from {modName}"
        if depCi.isAxiom then
          if n == `sorryAx then
            fail s!"{thmName} depends on sorryAx"
          let isFoundational :=
            isFoundationMod modName &&
            (n == `propext || n == `Quot.sound || n == `Classical.choice)
          if !isFoundational then
            if isNativeDecideAxiom n then
              unless allowProvisionalNative do
                fail s!"{thmName} depends on provisional native_decide axiom {n} from {modName} (provisional native evaluation requires --provisional)"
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
        checkClaimConeConst n modName
        if !isWorkspaceMod modName && !isNativeDecideAxiom n then
          visitedNonWorkspace := visitedNonWorkspace.insert n
        let depCi ← lookup n
        if depCi.isUnsafe || depCi.isPartial then
          fail s!"{thmName} depends on unsafe/partial declaration {n} from {modName}"
        if depCi.isAxiom then
          if n == `sorryAx then
            fail s!"{thmName} depends on sorryAx"
          let isFoundational :=
            isFoundationMod modName &&
            (n == `propext || n == `Quot.sound || n == `Classical.choice)
          if !isFoundational then
            if isNativeDecideAxiom n then
              unless allowProvisionalNative do
                fail s!"{thmName} depends on provisional native_decide axiom {n} from {modName} (provisional native evaluation requires --provisional)"
            else if isAssumptionsMod modName then
              unless allowAssumptions do
                fail s!"{thmName} depends on assumption axiom {n} from {modName} (conditional verification requires allow_assumptions)"
            else
              fail s!"{thmName} depends on unapproved axiom {n} from {modName}"
        pending := (← edgesOf depCi).toList ++ pending
    cleanNonWorkspace := cleanNonWorkspace ++ visitedNonWorkspace
  let baseEnv ← importModules (baseMods.map fun n => { module := n }) {}
    (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private)
  let loadedMods := env.header.modules.map (·.module) ++ baseEnv.header.modules.map (·.module)
  let isTool ← mkToolchainModPred (← field (α := String) j "sysroot") {} workspaceMods loadedMods
  let (vTargets, vNames) := moduleTargets env isWorkspaceMod
  preReplayGuards baseEnv env vTargets vNames isTool
  let _ ← baseEnv.toKernelEnv.replay replayLocals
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
  if mode == "spec-vacuity-audit" then return ← specVacuityAudit j
  initSearchPath (← field (α := String) j "sysroot")
  if mode == "setup" then
    let moduleName := (← field (α := String) j "module").toName
    let imports ← field (α := Array Import) j "imports"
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
      | .ok arr => pure (arr.map String.toName)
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
    let headers ← sources.mapM fun (n, p) =>
      inspectSource parserEnv n.toName p allowedAxiomMods allowProvisionalNative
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
