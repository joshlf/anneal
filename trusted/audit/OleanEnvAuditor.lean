module

import all Init.Util
import Lean.Replay
import Lean.Compiler.IR.CompilerM
import Lean.Compiler.IR.EmitUtil
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.ExportAttr
import Lean.Compiler.InitAttr
import Lean.Compiler.CSimpAttr
import Lean.Compiler.LCNF.PhaseExt
import Lean.Compiler.LCNF.Main
import Lean.Compiler.LCNF.Passes
import Lean.Compiler.LCNF.Simp.ConstantFold
import Lean.Compiler.LCNF.ElimDeadBranches
import Lean.Compiler.LCNF.Util
import all Lean.Compiler.LCNF.Specialize
import all Lean.Compiler.LCNF.ToImpure
import all Lean.Compiler.IR.UnboxResult
import Lean.Compiler.NeverExtractAttr
import Lean.Compiler.InlineAttrs
import all Lean.AuxRecursor
public import Lean.Meta.Basic
import Lean.Meta.InferType
import Lean.Meta.WHNF
import Lean.Meta.ExprDefEq
import Lean.Meta.SynthInstance
import Lean.Meta.Instances
import Lean.Meta.Tactic.Simp.Attr
import Lean.Meta.CasesInfo
import Lean.Meta.Match.MatcherInfo
import Lean.Meta.Constructions.CasesOn
import Lean.Meta.Constructions.SparseCasesOn
import Lean.Util.Path

/-!
Compiled `.olean` / `.olean.private` / `.ir` environment auditor, pinned to Lean 4.34.1.

The auditor is a standalone program (`OleanEnvAuditor <request.json> <result.json>`) that loads
one module set exactly once at `OLeanLevel.private` with `loadExts := false`, `trustLevel := 0`
and no plugins, and then audits what the compiled artifacts actually contain:

* provenance of every loaded module and of every companion artifact part (`.olean`,
  `.olean.server`, `.olean.private`, `.ir.sig`, `.ir`), by canonical path, never by name;
* the complete constant inventory of every non-toolchain module (all of its declarations are
  roots), including the kernel dependency closure through toolchain modules;
* the axiom policy (locked foundational axioms by name *and* toolchain origin, `sorryAx`,
  native-evaluation axioms, file-local test axioms);
* `unsafe` / `partial` declarations and forged `_unsafe_rec` code-generation companions;
* compiler overrides that make compiled code disagree with the kernel: `@[implemented_by]`,
  `@[extern]`, `@[export]`, `@[init]` / `@[builtin_init]`, `@[csimp]`, `@[cpass]`,
  `ConstantFold` folders, and the three `ToLCNF.visitApp` compiler-intrinsic tags (`casesOn`,
  `sparseCasesOn`, `noConfusion`), which are validated structurally and confirmed by the kernel;
* compiled code that exists but was not loaded (signatures or LCNF bodies without IR, opaque IR
  stubs, postponed compilation), IR callee resolution and IR helper ownership;
* statement-origin separation for claim modules, and a full kernel replay of every
  non-toolchain declaration on top of the toolchain-only environment.

Native-evaluation axioms are never accepted by a trust-gating request. When a diagnostic request
sets `allowProvisionalNative`, well-formed native axioms are re-checked by a bounded `Meta.whnf`
cost gate followed by the kernel on both polarities; an axiom that stays provisional is reported
and the verdict is still a policy failure.

Every traversal is total: structural recursion or an explicit fuel bound that fails closed with
`auditFuelExhausted`. This file contains no `partial`, `unsafe`, or `sorry`.
-/

open Lean

namespace OleanEnvAuditor

/-! ## Protocol helpers -/

def fail (message : String) : IO α := throw <| IO.userError s!"policy:{message}"

def operational (message : String) : IO α := throw <| IO.userError message

public structure Violation where
  tag : String
  decl : Name
  module : Name
  detail : String
  deriving Inhabited, BEq

def Violation.render (v : Violation) : String :=
  s!"[{v.tag}] {v.decl} ({v.module}): {v.detail}"

def Violation.toJson (v : Violation) : Json :=
  Json.mkObj [("tag", Lean.toJson v.tag), ("declaration", Lean.toJson v.decl.toString),
    ("module", Lean.toJson v.module.toString), ("detail", Lean.toJson v.detail)]

/-- Mutable audit state shared by all checks. -/
structure AuditState where
  violations : Array Violation := #[]
  seen : Std.HashSet (String × Name) := {}
  reachedAxioms : NameSet := {}
  localAxioms : NameSet := {}
  nativeAxioms : NameSet := {}
  provisionalNative : NameSet := {}
  kernelConfirmedNative : NameSet := {}
  reachable : Nat := 0
  irDecls : Nat := 0
  tagChecks : Nat := 0
  kernelTagConfirmations : Nat := 0
  companions : Nat := 0
  constructiveModulesChecked : Nat := 0
  specStrengthChecksPassed : Nat := 0
  oleanFilesValidated : Nat := 0
  privateNamesAudited : Nat := 0
  moduleConstantsAxiomSwept : Nat := 0
  opaqueTheoremReadinessFlags : Nat := 0

abbrev AuditM := StateRefT AuditState IO

def report (tag : String) (decl : Name) (module : Name) (detail : String) : AuditM Unit := do
  let key := (tag, decl)
  if (← get).seen.contains key then return
  modify fun (s : AuditState) => { s with
    violations := s.violations.push { tag, decl, module, detail }
    seen := s.seen.insert key }

/-! ## Request -/

public inductive SpecClassKind where
  | item
  | statefulItem
  | totalItem
  | modularItem
  deriving BEq, Repr

inductive SpecStrengthCheckKind where
  | claim (thmName : Name)
  | synth (kind : SpecClassKind) (defId : String)
  deriving BEq, Repr

structure SpecStrengthCheckReq where
  target : SpecStrengthCheckKind
  certName : Name
  requiredCategories : Array String
  requireDeterministic : Bool
  requireInputSensitive : Bool
  deriving BEq

structure Request where
  sysroot : System.FilePath
  artifacts : Array (Name × Array System.FilePath × Array System.FilePath)
  foundation : Array Name
  roots : Array Name
  modules : Array Name
  graph : Option Json
  axioms : Array (String × String)
  /-- `axioms` parsed strictly with `parseCanonicalName?` (axiom name, declaring
  module). -/
  axiomPolicy : Array (Name × Name)
  allowClassicalChoice : Bool
  constructiveModules : Array Name
  specStrengthChecks : Array SpecStrengthCheckReq
  localAxiomModules : Array Name
  claimModules : Array Name
  statementForbidden : Array Name
  statementUnfold : Array Name
  sources : Array (Name × System.FilePath)
  allowProvisionalNative : Bool
  toolchainRoots : Array Name
  scope : String
  nativeHeartbeats : Nat
  maxReported : Nat
  approvedBuildRoots : Array System.FilePath
  checkOpaqueTheoremReadiness : Bool

def allowedRequestKeys : List String := [
  "mode", "sysroot", "artifacts", "foundation", "graph", "axioms", "roots", "modules",
  "allowClassicalChoice", "constructiveModules", "specStrengthChecks",
  "localAxiomModules", "claimModules", "statementForbidden", "statementUnfold", "sources",
  "allowProvisionalNative", "toolchainRoots", "scope", "nativeHeartbeats", "maxReportedViolations",
  "approvedBuildRoots", "checkOpaqueTheoremReadiness"]

def allowedSpecCheckKeys : List String := [
  "kind", "claim", "defId", "cert", "requiredCategories", "requireDeterministic", "requireInputSensitive"]

def reqField [FromJson α] (j : Json) (key : String) : IO α :=
  match j.getObjValAs? α key with
  | .ok v => pure v
  | .error e => fail s!"malformed olean-audit request field {key}: {e}"

def optField [FromJson α] (j : Json) (key : String) (default : α) : IO α :=
  match j.getObjVal? key with
  | .error _ => pure default
  | .ok v => match fromJson? v with
    | .ok r => pure r
    | .error e => fail s!"malformed olean-audit request field {key}: {e}"

/-! ## Structured `Name` validation (`ammkrn/nanoda_lib#94`)

Flattened `Name.toString` renderings are not injective: `Name.str .anonymous
"Quot.sound"` and `` `Quot.sound `` render identically under `escape := false`
(and under `escape := true` whenever a `✝`, `_hyg`, or `?`/`#` root disables
escaping), `"«propext»".toName == ``propext`, and `Name.num` components
(`Init.0`) satisfy every `toString.startsWith` prefix test. Every policy and
request name is therefore parsed with `parseCanonicalName?` and every compiled
name is matched component-wise. -/

/-- Characters never admitted inside any name component: control characters,
path separators, the component separator, guillemets, the inaccessible-name
marker `✝`, whitespace, and Unicode invisible / bidirectional-control /
variation-selector / tag code points. -/
def isForbiddenNameChar (c : Char) : Bool :=
  let v := c.val
  v < 0x20 || v == 0x7f || (0x80 ≤ v && v ≤ 0xa0) || v == 0xad || v == 0x34f || v == 0x61c ||
  v == 0x115f || v == 0x1160 || v == 0x1680 || v == 0x17b4 || v == 0x17b5 || v == 0x180e ||
  (0x2000 ≤ v && v ≤ 0x200f) || (0x2028 ≤ v && v ≤ 0x202f) || (0x205f ≤ v && v ≤ 0x206f) ||
  v == 0x3000 || v == 0x3164 || (0xfe00 ≤ v && v ≤ 0xfe0f) || v == 0xfeff || v == 0xffa0 ||
  (0xfff0 ≤ v && v ≤ 0xfffb) || (0xe0000 ≤ v && v ≤ 0xe0fff) || c.isWhitespace ||
  c == '.' || c == '/' || c == '\\' || c == '«' || c == '»' || c == '✝' || c == ' '

/-- Lean-internal name components that a module, option, or user-written
declaration name may never contain (they encode `_root_` escapes, private
prefixes, macro scopes, or codegen companions). -/
def reservedInternalSegments : List String :=
  ["_root_", "_private", "_hyg", "_hygCtx", "_@", "_at_", "_unsafe_rec", "_inaccessible", "_kernel_fresh"]

def isIdentSegmentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || (c.val ≥ 0x80 && !isForbiddenNameChar c)

/-- A plain identifier component: non-empty, not starting with a digit or `'`,
built from identifier characters (plus non-leading `!`/`?` when `allowBangQ`),
and not a reserved internal component. -/
def identSegmentOk (s : String) (allowBangQ : Bool) : Bool :=
  !reservedInternalSegments.contains s &&
  match s.toList with
  | [] => false
  | c :: rest =>
    !c.isDigit && c != '\'' && isIdentSegmentChar c &&
      rest.all fun d => isIdentSegmentChar d || (allowBangQ && (d == '!' || d == '?'))

/-- Name tiers: `.module` (module and import names), `.option` (`set_option`
names), and `.userDecl` (user-written declaration names such as axiom policy
entries). -/
inductive NameTier where
  | module
  | option
  | userDecl
  deriving BEq

/-- Every component is a well-formed identifier `Name.str` (no `Name.num`, no
anonymous name). -/
def nameComponentsWellFormed (tier : NameTier) : Name → Bool
  | .anonymous => false
  | n => go n
where
  go : Name → Bool
    | .anonymous => true
    | .num _ _ => false
    | .str p s => go p && identSegmentOk s (tier == .userDecl)

/-- Strict canonical parse of a dotted request/policy string: split on `.` and
require every component to be well-formed for `tier`. Guillemets, empty
components, `Name.num`, and reserved internal components are rejected, so
`"«propext»"`, `"Quot.«sound»"`, and `"Init.0"` never parse. -/
def parseCanonicalName? (tier : NameTier) (s : String) : Option Name :=
  if s.isEmpty then none
  else
    let n := (s.splitOn ".").foldl (fun acc seg => Name.str acc seg) Name.anonymous
    if nameComponentsWellFormed tier n then some n else none

def validModuleName (n : Name) : Bool :=
  nameComponentsWellFormed .module n

/-- Is `s` the macro-scope delimiter tail component `_hyg` / context marker
`_hygCtx`? -/
def isHygSegment (s : String) : Bool := s == "_hyg" || s == "_hygCtx"

/-- A compiled (elaborator-generated) declaration component: non-empty, no
forbidden characters, and not one of the internal markers handled structurally
by `compiledDeclNameWellFormed`. -/
def compiledSegmentOk (s : String) : Bool :=
  !s.isEmpty && !s.any isForbiddenNameChar && s != "_root_" && s != "_private" &&
    s != "_@" && s != "_at_" && !isHygSegment s

/-- Well-formedness of a macro-scope suffix `_@.<ctx ...>._hyg.<n>+` (components
after `_@`). -/
def macroScopeTailOk (ps : List (String ⊕ Nat)) : Bool :=
  let rev := ps.reverse
  let rec dropNums : List (String ⊕ Nat) → Nat → List (String ⊕ Nat) × Nat
    | .inr _ :: r, k => dropNums r (k + 1)
    | r, k => (r, k)
  let (restRev, nums) := dropNums rev 0
  match restRev with
  | .inl "_hyg" :: ctxRev =>
    nums ≥ 1 && !ctxRev.isEmpty &&
      ctxRev.all fun
        | .inl s => s == "_hygCtx" || (!s.isEmpty && !s.any isForbiddenNameChar && s != "_@" &&
            s != "_hyg" && s != "_root_" && s != "_private")
        | .inr _ => true
  | _ => false

/-- Well-formedness of a compiled declaration name: at most one canonical
`_private.<mod>.0` prefix, user components free of forbidden characters /
`Name.num` / `_root_` / stray `_hyg`, `_unsafe_rec` only as the final component,
an optional single macro-scope suffix `_@.<ctx>._hyg.<n>+`, and no `?`/`#`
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
  let ps := namePartsAcc0 n []
  -- Compiler helper names (`allowInnerUnsafeRec`) may chain full declaration
  -- names, each with its own canonical `_private.<mod>.0` prefix, through
  -- `_at_` specialization separators; every segment must be well formed.
  if allowInnerUnsafeRec then
    (splitAtSpecSep ps).all fun seg => compiledSegmentPartsWellFormed seg true
  else
    compiledSegmentPartsWellFormed ps false
where
  namePartsAcc0 : Name → List (String ⊕ Nat) → List (String ⊕ Nat)
    | .anonymous, acc => acc
    | .str p s, acc => namePartsAcc0 p (.inl s :: acc)
    | .num p k, acc => namePartsAcc0 p (.inr k :: acc)

/-- Build a `Name` from string components without any parsing (used for exact
pinned names that contain a literal `_root_` component). -/
def mkNameOfParts (parts : List String) : Name :=
  parts.foldl Name.str .anonymous

/-- The exact two `Anneal.Scalars` declarations produced by the legacy
`namespace _root_.Trusted.Rustc.V2026_06_01.MirAst.ScalarInt` nested inside
`namespace Anneal.Scalars`. No other embedded `_root_` component is admitted
anywhere. -/
def scalarsRootCarveOut (m n : Name) : Bool :=
  m == mkNameOfParts ["Anneal", "Scalars"] &&
    (n == mkNameOfParts ["Anneal", "Scalars", "_root_", "Trusted", "Rustc", "V2026_06_01", "MirAst",
          "ScalarInt", "toBitVec"] ||
     n == mkNameOfParts ["Anneal", "Scalars", "_root_", "Trusted", "Rustc", "V2026_06_01", "MirAst",
          "ScalarInt", "ofBitVec"])

/-- IR helpers (`_boxed`, `_redArg`, ...) of the two `scalarsRootCarveOut`
declarations: an exact carve-out prefix followed only by plain compiled
components. -/
def scalarsRootHelperCarveOut (m n : Name) : Bool :=
  let rec go : Name → List String → Bool
    | .str p s, acc =>
      (scalarsRootCarveOut m p && !(s :: acc).isEmpty && (s :: acc).all compiledSegmentOk) ||
        go p (s :: acc)
    | _, _ => false
  go n []

/-- Compiled declaration name check with the pinned `Anneal.Scalars` carve-out.
-/
def compiledDeclNameAdmitted (m n : Name) (allowInnerUnsafeRec : Bool := false) : Bool :=
  compiledDeclNameWellFormed n allowInnerUnsafeRec || scalarsRootCarveOut m n ||
    (allowInnerUnsafeRec && scalarsRootHelperCarveOut m n)

/-- Structured JSON component list of a name (`Name.str` as strings, `Name.num`
as numbers). -/
def nameComponentsJson (n : Name) : Json :=
  let rec go : Name → List Json → List Json
    | .anonymous, acc => acc
    | .str p s, acc => go p (Json.str s :: acc)
    | .num p k, acc => go p ((Lean.toJson k) :: acc)
  Json.arr (go n []).toArray

/-- Strictly parse module-name strings (`parseCanonicalName? .module`), failing
closed with `[malformedModuleName]` on any non-canonical entry. -/
def parseModuleNames (xs : Array String) (label : String) : IO (Array Name) :=
  xs.mapM fun s => match parseCanonicalName? .module s with
    | some n => pure n
    | none => fail s!"[malformedModuleName] invalid {label} {s.quote}"

def parseRequest (j : Json) : IO Request := do
  let .ok obj := j.getObj? | fail "olean-audit request must be a JSON object"
  for (k, _) in obj.toArray do
    unless allowedRequestKeys.contains k do fail s!"unknown olean-audit request field {k}"
  let mode ← reqField (α := String) j "mode"
  unless mode == "olean-audit" || mode == "olean-downstream-audit" do
    fail s!"unsupported olean-audit mode {mode}"
  let rawArts ← reqField (α := Array (String × Array (Array String))) j "artifacts"
  let mut arts := #[]
  for (m, parts) in rawArts do
    let some mName := parseCanonicalName? .module m
      | fail s!"[malformedModuleName] invalid artifact module name {m.quote}"
    unless parts.size == 2 do fail s!"artifact entry for {m} must have exactly olean and IR part lists"
    arts := arts.push (mName, parts[0]!.map System.FilePath.mk, parts[1]!.map System.FilePath.mk)
  let roots ← parseModuleNames (← reqField (α := Array String) j "roots") "root module name"
  if roots.isEmpty then fail "olean-audit request has no root modules"
  let modules ← parseModuleNames (← reqField (α := Array String) j "modules") "audited module name"
  if modules.isEmpty then fail "olean-audit request has no audited modules"
  let mut seenMods : NameSet := {}
  for m in modules do
    if seenMods.contains m then fail s!"duplicate audited module {m}"
    seenMods := seenMods.insert m
  let toolchainRoots ← parseModuleNames
    (← optField (α := Array String) j "toolchainRoots" #["Init", "Std"]) "toolchain root"
  if toolchainRoots.isEmpty then fail "olean-audit request has no toolchainRoots"
  let mut seenToolRoots : NameSet := {}
  for r in toolchainRoots do
    unless r == `Init || r == `Std || r == `Lean do
      fail s!"unsupported toolchain root {r}"
    if seenToolRoots.contains r then fail s!"duplicate toolchain root {r}"
    seenToolRoots := seenToolRoots.insert r
  for m in modules do
    if toolchainRoots.contains m.getRoot then
      fail s!"[moduleProvenanceSpoofed] toolchain-named module {m} listed in audited modules"
  let foundation ← parseModuleNames (← optField (α := Array String) j "foundation" #[])
    "foundation module name"
  let claimModules ← parseModuleNames (← optField (α := Array String) j "claimModules" #[])
    "claim module name"
  for cm in claimModules do
    unless seenMods.contains cm do
      fail s!"[missingDeclaration] claim module {cm} is not in the audited module set"
  let localAxiomModules ← parseModuleNames (← optField (α := Array String) j "localAxiomModules" #[])
    "localAxiomModules entry"
  for lm in localAxiomModules do
    unless seenMods.contains lm do
      fail s!"invalid localAxiomModules entry {lm}"
  let statementForbidden ← parseModuleNames
    (← optField (α := Array String) j "statementForbidden" #[]) "statementForbidden entry"
  let statementUnfold ← parseModuleNames
    (← optField (α := Array String) j "statementUnfold" #[]) "statementUnfold entry"
  let rawSources ← optField (α := Array (String × String)) j "sources" #[]
  let mut sources := #[]
  let mut seenSrcMods : NameSet := {}
  for (m, p) in rawSources do
    let some mName := parseCanonicalName? .module m
      | fail s!"[malformedModuleName] invalid source module name {m.quote}"
    if seenSrcMods.contains mName then fail s!"duplicate source entry for module {m}"
    seenSrcMods := seenSrcMods.insert mName
    sources := sources.push (mName, System.FilePath.mk p)
  let graph ← match j.getObjVal? "graph" with
    | .ok g =>
      match g.getObj? with
      | .ok _ => pure (some g)
      | .error _ => fail "malformed olean-audit request field graph: expected JSON object"
    | .error _ => pure none
  let nativeHeartbeats ← optField (α := Nat) j "nativeHeartbeats" 200
  if nativeHeartbeats == 0 then fail "malformed olean-audit request field nativeHeartbeats: must be positive"
  let allowClassicalChoice ← optField (α := Bool) j "allowClassicalChoice" true
  let constructiveModules ← parseModuleNames
    (← optField (α := Array String) j "constructiveModules" #[]) "constructiveModules entry"
  let mut seenConstructive : NameSet := {}
  for cm in constructiveModules do
    unless seenMods.contains cm do
      fail s!"invalid constructiveModules entry {cm}"
    if seenConstructive.contains cm then
      fail s!"duplicate constructiveModules entry {cm}"
    seenConstructive := seenConstructive.insert cm
  let rawSpecChecks ← optField (α := Array Json) j "specStrengthChecks" #[]
  let mut specStrengthChecks : Array SpecStrengthCheckReq := #[]
  for entry in rawSpecChecks do
    let .ok eObj := entry.getObj? | fail "malformed specStrengthChecks entry: expected JSON object"
    for (ek, _) in eObj.toArray do
      unless allowedSpecCheckKeys.contains ek do
        fail s!"unknown specStrengthChecks entry field {ek}"
    let kindStr ← reqField (α := String) entry "kind"
    let certStr ← reqField (α := String) entry "cert"
    let some certName := parseCanonicalName? .userDecl certStr
      | fail s!"[malformedDeclName] invalid specStrengthChecks cert name {certStr.quote}"
    let requiredCategories ← optField (α := Array String) entry "requiredCategories" #[]
    let requireDeterministic ← optField (α := Bool) entry "requireDeterministic" false
    let requireInputSensitive ← optField (α := Bool) entry "requireInputSensitive" false
    let target ← match kindStr with
      | "claim" =>
        if (entry.getObjVal? "defId").isOk then
          fail "specStrengthChecks claim entry must not set defId"
        let claimStr ← reqField (α := String) entry "claim"
        let some thmName := parseCanonicalName? .userDecl claimStr
          | fail s!"[malformedDeclName] invalid specStrengthChecks claim name {claimStr.quote}"
        pure (.claim thmName)
      | "itemSynth" | "statefulItemSynth" | "totalItemSynth" | "modularItemSynth" =>
        if (entry.getObjVal? "claim").isOk then
          fail "specStrengthChecks synth entry must not set claim"
        let defId ← reqField (α := String) entry "defId"
        if defId.isEmpty then fail "specStrengthChecks defId must be non-empty"
        let clsKind := match kindStr with
          | "itemSynth" => SpecClassKind.item
          | "statefulItemSynth" => SpecClassKind.statefulItem
          | "totalItemSynth" => SpecClassKind.totalItem
          | _ => SpecClassKind.modularItem
        pure (.synth clsKind defId)
      | _ => fail s!"unsupported specStrengthChecks kind {kindStr}"
    specStrengthChecks := specStrengthChecks.push {
      target, certName, requiredCategories, requireDeterministic, requireInputSensitive
    }
  let approvedBuildRoots := (← optField (α := Array String) j "approvedBuildRoots" #[]).map System.FilePath.mk
  for br in approvedBuildRoots do
    unless br.isAbsolute do fail s!"invalid approvedBuildRoots entry {br}"
  let checkOpaqueTheoremReadiness ← optField (α := Bool) j "checkOpaqueTheoremReadiness" false
  let rawAxioms ← reqField (α := Array (String × String)) j "axioms"
  let mut axiomPolicy : Array (Name × Name) := #[]
  for (a, am) in rawAxioms do
    let some an := parseCanonicalName? .userDecl a
      | fail s!"[malformedDeclName] malformed olean-audit request field axioms: axiom name {a.quote}"
    let some amn := parseCanonicalName? .module am
      | fail s!"[malformedModuleName] malformed olean-audit request field axioms: module {am.quote}"
    if axiomPolicy.contains (an, amn) then
      fail s!"malformed olean-audit request field axioms: duplicate entry {a} from {am}"
    axiomPolicy := axiomPolicy.push (an, amn)
  return {
    sysroot := ⟨← reqField (α := String) j "sysroot"⟩
    artifacts := arts
    foundation
    roots
    modules
    graph
    axioms := rawAxioms
    axiomPolicy
    allowClassicalChoice
    constructiveModules
    specStrengthChecks
    localAxiomModules
    claimModules
    statementForbidden
    statementUnfold
    sources
    allowProvisionalNative := ← optField (α := Bool) j "allowProvisionalNative" false
    toolchainRoots
    scope := ← optField (α := String) j "scope" "modules"
    nativeHeartbeats
    maxReported := ← optField (α := Nat) j "maxReportedViolations" 12
    approvedBuildRoots
    checkOpaqueTheoremReadiness
  }

/-! ## Module classification and provenance -/

def isToolchainName (roots : Array Name) (m : Name) : Bool :=
  roots.contains m.getRoot

def partNames : Array String := #["olean", "olean.server", "olean.private", "ir.sig", "ir"]

/-- Relative artifact path of a module, defined only for well-formed module
names (every component a plain identifier: no embedded `.`, `/`, `\\`, `..`,
NUL, guillemets, or `Name.num`), so `Init.«a/b»` and `Foo.«..».Bar` can never
collide with or escape another path. -/
def safeModRelPath? (m : Name) : Option String :=
  if validModuleName m then
    let rec segs : Name → List String → List String
      | .str p s, acc => segs p (s :: acc)
      | _, acc => acc
    some ("/".intercalate (segs m []))
  else none

def realPathOrEmpty (p : System.FilePath) : IO System.FilePath := do
  try IO.FS.realPath p catch _ => pure (System.FilePath.mk "")

def pathWithinRoot (root target : System.FilePath) : Bool :=
  let rs := root.toString; let ts := target.toString
  let rn := if rs.endsWith "/" && rs.length > 1 then (rs.dropEnd 1).toString else rs
  ts == rn || ts.startsWith (if rn == "/" then "/" else rn ++ "/")

def readU16LE (b : ByteArray) (o : Nat) : Nat := (b.get! o).toNat ||| ((b.get! (o + 1)).toNat <<< 8)
def readU32LE (b : ByteArray) (o : Nat) : Nat := readU16LE b o ||| (readU16LE b (o + 2) <<< 16)
def readU64LE (b : ByteArray) (o : Nat) : Nat := readU32LE b o ||| (readU32LE b (o + 4) <<< 32)

/-! ## Strict RFC 3629 UTF-8, Canonical `Quot`, and `_kernel_fresh` Guards -/

/-- Strict RFC 3629 UTF-8 validator over `b[start..stop)`.
Rejects embedded NUL (`0x00`), overlong encodings, UTF-16 surrogates (`U+D800..U+DFFF`),
codepoints `> U+10FFFF`, truncated sequences, and stray continuation bytes.
Returns the exact Unicode scalar value count (`m_length`). -/
public def validateUtf8Slice (b : ByteArray) (start stop : Nat) : Except String Nat := do
  if start > stop || stop > b.size then
    throw s!"UTF-8 slice [{start}, {stop}) out of bounds (size={b.size})"
  let mut i := start
  let mut scalars := 0
  for _ in [0 : stop - start + 1] do
    if i >= stop then return scalars
    let b0 := (b.get! i).toNat
    if b0 == 0 then
      throw s!"embedded NUL byte at offset {i}"
    else if b0 <= 0x7F then
      i := i + 1; scalars := scalars + 1
    else if b0 >= 0xC2 && b0 <= 0xDF then
      if i + 1 >= stop then throw s!"truncated 2-byte UTF-8 sequence at offset {i}"
      let b1 := (b.get! (i + 1)).toNat
      unless b1 >= 0x80 && b1 <= 0xBF do
        throw s!"invalid 2-byte UTF-8 continuation byte at offset {i + 1}"
      i := i + 2; scalars := scalars + 1
    else if b0 >= 0xE0 && b0 <= 0xEF then
      if i + 2 >= stop then throw s!"truncated 3-byte UTF-8 sequence at offset {i}"
      let b1 := (b.get! (i + 1)).toNat
      let b2 := (b.get! (i + 2)).toNat
      let b1Ok :=
        if b0 == 0xE0 then b1 >= 0xA0 && b1 <= 0xBF
        else if b0 == 0xED then b1 >= 0x80 && b1 <= 0x9F
        else b1 >= 0x80 && b1 <= 0xBF
      unless b1Ok && b2 >= 0x80 && b2 <= 0xBF do
        throw s!"invalid, overlong, or surrogate 3-byte UTF-8 sequence at offset {i}"
      i := i + 3; scalars := scalars + 1
    else if b0 >= 0xF0 && b0 <= 0xF4 then
      if i + 3 >= stop then throw s!"truncated 4-byte UTF-8 sequence at offset {i}"
      let b1 := (b.get! (i + 1)).toNat
      let b2 := (b.get! (i + 2)).toNat
      let b3 := (b.get! (i + 3)).toNat
      let b1Ok :=
        if b0 == 0xF0 then b1 >= 0x90 && b1 <= 0xBF
        else if b0 == 0xF4 then b1 >= 0x80 && b1 <= 0x8F
        else b1 >= 0x80 && b1 <= 0xBF
      unless b1Ok && b2 >= 0x80 && b2 <= 0xBF && b3 >= 0x80 && b3 <= 0xBF do
        throw s!"invalid, overlong, or out-of-range 4-byte UTF-8 sequence at offset {i}"
      i := i + 4; scalars := scalars + 1
    else
      throw s!"invalid UTF-8 lead or stray continuation byte {b0} at offset {i}"
  throw "UTF-8 validation exhausted fuel"

/-- Crash-safe in-memory strict UTF-8 and `m_length` validator for a `String`
(`String.toUTF8` copies raw bytes without UTF-8 decoding; `String.length` reads `m_length`). -/
public def validateStringUtf8 (s : String) : Except String Unit := do
  let bs := s.toUTF8
  let scalars ← validateUtf8Slice bs 0 bs.size
  unless scalars == s.length do
    throw s!"string m_length ({s.length}) disagrees with UTF-8 scalar count ({scalars})"

/-- Exact canonical types of Lean 4.34.1's four built-in `Init.Prelude` quotient primitives. -/
def canonicalQuotType : QuotKind → Expr
  | .type =>
    -- `{α : Sort u} → (r : α → α → Prop) → Sort u`
    let u := Level.param `u
    .forallE `α (.sort u)
      (.forallE `r
        (.forallE `a (.bvar 0) (.forallE `a (.bvar 1) (.sort .zero) .default) .default)
        (.sort u) .default)
      .implicit
  | .ctor =>
    -- `{α : Sort u} → (r : α → α → Prop) → (a : α) → Quot.{u} α r`
    let u := Level.param `u
    .forallE `α (.sort u)
      (.forallE `r
        (.forallE `a (.bvar 0) (.forallE `a (.bvar 1) (.sort .zero) .default) .default)
        (.forallE `a (.bvar 1)
          (.app (.app (.const ``Quot [u]) (.bvar 2)) (.bvar 1)) .default)
        .default)
      .implicit
  | .lift =>
    -- `{α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β) →
    --   (∀ a b, r a b → f a = f b) → Quot r → β`
    let u := Level.param `u
    let v := Level.param `v
    .forallE `α (.sort u)
      (.forallE `r
        (.forallE `a (.bvar 0) (.forallE `a (.bvar 1) (.sort .zero) .default) .default)
        (.forallE `β (.sort v)
          (.forallE `f (.forallE `a (.bvar 2) (.bvar 1) .default)
            (.forallE `a
              (.forallE `a (.bvar 3)
                (.forallE `b (.bvar 4)
                  (.forallE `a
                    (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
                    (.app (.app (.app (.const ``Eq [v]) (.bvar 4))
                      (.app (.bvar 3) (.bvar 2)))
                      (.app (.bvar 3) (.bvar 1)))
                    .default)
                  .default)
                .default)
              (.forallE `a
                (.app (.app (.const ``Quot [u]) (.bvar 4)) (.bvar 3))
                (.bvar 3) .default)
              .default)
            .default)
          .implicit)
        .implicit)
      .implicit
  | .ind =>
    -- `{α : Sort u} → {r : α → α → Prop} → {β : Quot r → Prop} →
    --   (mk : ∀ a, β (Quot.mk r a)) → ∀ q, β q`
    let u := Level.param `u
    .forallE `α (.sort u)
      (.forallE `r
        (.forallE `a (.bvar 0) (.forallE `a (.bvar 1) (.sort .zero) .default) .default)
        (.forallE `β
          (.forallE `a (.app (.app (.const ``Quot [u]) (.bvar 1)) (.bvar 0))
            (.sort .zero) .default)
          (.forallE `mk
            (.forallE `a (.bvar 2)
              (.app (.bvar 1)
                (.app (.app (.app (.const ``Quot.mk [u]) (.bvar 3)) (.bvar 2)) (.bvar 0)))
              .default)
            (.forallE `q
              (.app (.app (.const ``Quot [u]) (.bvar 3)) (.bvar 2))
              (.app (.bvar 2) (.bvar 0)) .default)
            .default)
          .implicit)
        .implicit)
      .implicit

/-- Whether `qv` exactly matches one of the four canonical `Init.Prelude` quotient primitives
(exact name, `QuotKind`, `levelParams`, closedness, and binder-exact `Expr.equal` type). -/
public def isCanonicalQuotVal (qv : QuotVal) : Bool :=
  let expectedMeta : Option (Name × List Name) := match qv.kind with
    | .type => some (``Quot, [`u])
    | .ctor => some (``Quot.mk, [`u])
    | .lift => some (``Quot.lift, [`u, `v])
    | .ind  => some (``Quot.ind, [`u])
  match expectedMeta with
  | some (expName, expParams) =>
    qv.name == expName && qv.levelParams == expParams &&
    !(qv.type.hasFVar || qv.type.hasMVar || qv.type.hasLooseBVars || qv.type.hasLevelMVar) &&
    Expr.equal qv.type (canonicalQuotType qv.kind)
  | none => false

/-- Whether any hierarchical component of `n` uses the kernel's reserved `_kernel_fresh` prefix
(`leanprover/lean4#16767`). -/
public def hasKernelFreshComponent : Name → Bool
  | .anonymous => false
  | .str p s => s == "_kernel_fresh" || s.startsWith "_kernel_fresh" || hasKernelFreshComponent p
  | .num p _ => hasKernelFreshComponent p

def oleanMagicBytes : ByteArray := "olean".toUTF8
def oleanVerBytes : ByteArray := "4.34.1".toUTF8
def oleanGitBytes : ByteArray := "5045d0056413266e57c625dcd7c365b10e377c52".toUTF8

/-- Extension name of Lean 4.34.1's `exportedAxiomsExt` in serialized `ModuleData.entries`. -/
def exportedAxiomsExtName : Name :=
  ((((((Name.anonymous.str "_private").str "Lean").str "Util").str "CollectAxioms").num 0).str "Lean").str "exportedAxiomsExt"

/-- Extension name of Lean 4.34.1's private `metaExt` (`Lean.Compiler.MetaAttr`)
in serialized `ModuleData.entries`. -/
def metaExtName : Name :=
  ((((((Name.anonymous.str "_private").str "Lean").str "Compiler").str "MetaAttr").num 0).str "Lean").str "metaExt"

/-- One validated compacted-region layer (retaining a zero-copy handle to `bytes` so later layers
in the same pointer-space chain can resolve parent pointers without forward references). -/
public structure OleanLayer where
  baseAddr : Nat
  byteSize : Nat
  rootPtr : Nat
  kids : Array Nat
  seen : ByteArray
  bytes : ByteArray
  isEmptyDelta : Bool := false

/-- Decoded binary metadata extracted pre-`importModules` from a module's `.olean*` and `.ir*`
chains while keeping `loadExts := false`. -/
public structure BinModuleMeta where
  part0ConstNames : NameSet := {}
  allPartConstNames : NameSet := {}
  oleanExtraConstNames : Array (Array Name) := #[]
  irExtraConstNames : Array (Array Name) := #[]
  oleanExportedAxioms : Array (Bool × Std.HashMap Name (Array Name)) := #[]
  irExportedAxioms : Array (Bool × Std.HashMap Name (Array Name)) := #[]
  rawExportAttrDecls : Array (Name × Name) := #[]
  deferredViolations : Array Violation := #[]
  /-- Raw binary `metaExt` tags across every `.olean*`/`.ir*` part. -/
  metaTaggedNames : Array Name := #[]
  /-- Non-empty extension keys `(extName, count)` across all artifact parts. -/
  nonEmptyExtKeys : Array (Name × Nat) := #[]
  /-- Raw binary `Lean.aliasExtension` entries `(alias, target)` across every
  `.olean*`/`.ir*` part: a module-system file imported at `.private` level only
  exposes its final part to `getModuleEntries`, while consumers of its public
  part see that part's aliases. -/
  rawAliasEntries : Array (Name × Name) := #[]
  /-- Raw binary `Lean.Meta.defaultInstanceExtension`
  `(className, instanceName)` entries across every `.olean*`/`.ir*` part. -/
  rawDefaultInstanceEntries : Array (Name × Name) := #[]
  /-- Raw binary `Lean.Meta.instanceExtension` target constant names
  (`globalName?` and `val` constant references) across every `.olean*`/`.ir*`
  part. -/
  rawInstanceTargets : Array Name := #[]
  /-- Raw binary `Lean.Meta.simpExtension` target constant names (`origin`,
  `proof` constant references, `toUnfold`, `toUnfoldThms`) across every
  `.olean*`/`.ir*` part. -/
  rawSimpTargets : Array Name := #[]

/-- Total O(N) reachable object walk over one compacted region (`leanprover/lean4#16737`, V-U3, V-M2).
Validates every reachable object (including `ModuleData.entries`): `m_rc == 0`, strict tag set
(rejecting runtime-only tags `244`, `245`, `247`, `251..255`), strict RFC 3629 UTF-8 + exact
`m_length` + trailing NUL on every tag-`249` `String`, canonical GMP `LeanMPZ` (`m_size != 0`,
non-zero top limb, in-region limbs), and strictly downward/parent pointers (no cycles or forward
pointers into later layers). Returns `(specificTag, detail)` on failure. -/
def walkOleanRegion (b : ByteArray) (base root : Nat) (parents : Array OleanLayer) :
    Except (String × String) ByteArray := do
  let sz := b.size
  let mut seen := ByteArray.mk (Array.replicate ((sz >>> 6) + 2) 0)
  let rIdx := (root - base) >>> 3
  seen := seen.set! (rIdx >>> 3) (1 <<< (rIdx &&& 7)).toUInt8
  let mut stack : Array Nat := #[root]
  for _ in [0:(sz >>> 3) + 1] do
    if stack.isEmpty then return seen
    let o := stack.back! - base; stack := stack.pop
    let (rc, cs, oth, tag) := (readU32LE b o, readU16LE b (o + 4), (b.get! (o + 6)).toNat, (b.get! (o + 7)).toNat)
    let (msz, cap) := if o + 24 <= sz then (readU64LE b (o + 8), readU64LE b (o + 16)) else (1, 0)
    if tag == 249 then
      unless rc == 0 && 1 <= msz && msz <= cap && o + 32 + cap <= sz && b.get! (o + 32 + msz - 1) == 0 do
        throw ("invalidUtf8Literal", s!"invalid object (tag=249) at offset {o}")
      let mlen := readU64LE b (o + 24)
      match validateUtf8Slice b (o + 32) (o + 32 + msz - 1) with
      | .error msg =>
        throw ("invalidUtf8Literal", s!"invalid object (tag=249) at offset {o}: {msg}")
      | .ok scalars =>
        unless scalars == mlen do
          throw ("invalidUtf8Literal", s!"invalid object (tag=249) at offset {o}: m_length={mlen} != UTF-8 scalar count {scalars}")
      continue
    let (endO, n, atO, errTag) :=
      if tag <= 243 && (cs == 0 || cs >= 8 + 8 * oth) then (o + max cs (8 + 8 * oth), oth, o + 8, "malformedOleanRegion")
      else if tag == 246 && msz <= cap then (o + 24 + 8 * cap, msz, o + 24, "malformedOleanRegion")
      else if tag == 248 && oth > 0 && msz <= cap then (o + 24 + oth * cap, 0, o + 24, "malformedOleanRegion")
      else if tag == 250 && o + 24 <= sz && (cs == 0 || cs >= 24) then
        let (al, ms, dp) := (readU32LE b (o + 8), readU32LE b (o + 12), readU64LE b (o + 16))
        let absMs := if ms >= 2147483648 then 4294967296 - ms else ms
        let limbsDisjoint := dp + 8 * al <= base + o || dp >= base + o + 24
        let limbsOk := al < 2147483648 && absMs > 0 && absMs <= al &&
          dp % 8 == 0 && base + 96 <= dp && dp + 8 * al <= base + sz &&
          limbsDisjoint && readU64LE b (dp - base + 8 * (absMs - 1)) != 0
        (if limbsOk then o + max cs 24 else sz + 1, 0, o, "malformedOleanRegion")
      else (sz + 1, 0, o, "malformedOleanRegion")
    unless rc == 0 && endO <= sz do throw (errTag, s!"invalid object (tag={tag}) at offset {o}")
    for j in [0:n] do
      let c := readU64LE b (atO + 8 * j)
      if c % 8 == 0 && base + 96 <= c && c < base + o then -- post-order compaction: acyclic, strictly downward
        let ci := (c - base) >>> 3; let bi := ci >>> 3; let cur := seen.get! bi; let mk := (1 <<< (ci &&& 7)).toUInt8
        if cur &&& mk == 0 then seen := seen.set! bi (cur ||| mk); stack := stack.push c
      else unless c % 2 == 1 || (c % 8 == 0 && parents.any fun pl =>
          pl.baseAddr + 96 <= c && c <= pl.baseAddr + pl.byteSize - 8 &&
          (let pi := (c - pl.baseAddr) >>> 3; (pl.seen.get! (pi >>> 3) &&& (1 <<< (pi &&& 7)).toUInt8) != 0)) do
        throw ("malformedOleanRegion", s!"out-of-region pointer at offset {o}")
  throw ("auditFuelExhausted", "compacted-region object walk exhausted its fuel")

/-- Pre-`importModules` binary `.olean*`/`.ir*` validation (`leanprover/lean4#16737`). -/
def validateOleanBytes (b : ByteArray) (parents disjoint : Array OleanLayer) (deep : Bool := true) :
    Except (String × String) OleanLayer := do
  let sz := b.size
  unless sz >= 96 && b.extract 0 5 == oleanMagicBytes && b.get! 5 == 2 && b.get! 6 <= 1 && b.extract 7 13 == oleanVerBytes && b.extract 40 80 == oleanGitBytes do
    throw ("oleanBinaryInvalid", "invalid .olean header magic/version/flags/githash")
  for idx in [13:40] do unless b.get! idx == 0 do throw ("oleanBinaryInvalid", "non-NUL padding in .olean version field")
  let (baseAddr, rootPtr) := (readU64LE b 80, readU64LE b 88)
  unless baseAddr > 0 && baseAddr % 8 == 0 && baseAddr + sz < 18446744073709551616 do
    throw ("oleanBinaryInvalid", "invalid/overflowing .olean baseAddr")
  for pl in parents ++ disjoint do
    unless baseAddr + sz <= pl.baseAddr || pl.baseAddr + pl.byteSize <= baseAddr do
      throw ("oleanBinaryInvalid", "overlapping compacted-region layer")
  if baseAddr + 96 <= rootPtr && rootPtr <= baseAddr + sz - 8 then
    let off := rootPtr - baseAddr
    let (rc, csSz, mOther, mTag) := (readU32LE b off, readU16LE b (off + 4), (b.get! (off + 6)).toNat, (b.get! (off + 7)).toNat)
    unless rootPtr % 8 == 0 && rc == 0 && mTag == 0 && mOther == 5 && csSz == 56 && off + 56 <= sz do
      throw ("oleanBinaryInvalid", s!"invalid root object header (rc={rc}, tag={mTag}, cs_sz={csSz}, other={mOther})")
    unless (b.get! (off + 48)).toNat <= 1 do
      throw ("malformedOleanRegion", s!"invalid ModuleData.isModule Bool scalar byte at offset {off + 48}")
    let mut kids : Array Nat := #[]
    for k in [0:5] do
      let c := readU64LE b (off + 8 + 8 * k); let own := c % 8 == 0 && baseAddr + 96 <= c && c <= baseAddr + sz - 8
      unless (if own then (b.get! (c - baseAddr + 7)).toNat == 246 else parents.any fun pl => pl.kids[k]? == some c) do
        throw ("oleanBinaryInvalid", s!"invalid or out-of-bounds root child pointer at slot {k}")
      kids := kids.push c
    let seen ← if deep then walkOleanRegion b baseAddr rootPtr parents else pure ByteArray.empty
    return { baseAddr, byteSize := sz, rootPtr, kids, seen, bytes := b, isEmptyDelta := false }
  else unless !parents.isEmpty && sz == 96 && parents.any fun pl => pl.rootPtr == rootPtr do
    throw ("oleanBinaryInvalid", "out-of-region rootPtr is not a valid 96-byte empty delta layer")
  return { baseAddr, byteSize := sz, rootPtr, kids := #[], seen := ByteArray.empty, bytes := b, isEmptyDelta := true }

/-! ## 64-bit Address-Memoized Acyclic Binary DAG Validator (V-Q1, V-M2, V-U3, V-S5, V-N6) -/

/-- Maximum TREE size (counting every path through shared sub-levels) of any admitted `Level`.
`lean_level_eq` (used by `Expr.equal` and `Level.beq`) has no pointer-pair cache, so comparing two
pointer-disjoint copies of a depth-`d` `max l l` DAG costs `2^d`; with honest stored data such DAGs
pass `Level.Data` recomputation, and every structural memo (`StrictExprKey`) would pay that cost on
each lookup, uncharged against fuel. Honest universe levels are tiny (a few dozen nodes at most). -/
public def levelTreeCap : Nat := 1024

/-- Maximum number of hierarchical components of any `Name` admitted from a compacted region
(honest declaration names have a few dozen at most). Bounds per-node `Name` walks in the
pointer-linear scans (`scanExprKernelFresh`, `exprIntegrityScan`) against many heap objects sharing
one pathologically long `Name`. -/
public def nameComponentsCap : Nat := 1024

/-- Maximum number of universe `Level` arguments on a single `Expr.const` (bounding `List Level`
comparison in `Expr.equal`; summed `Level` tree size across all arguments is capped at
`2 * levelTreeCap`). -/
public def constLevelsCap : Nat := 128

/-- Maximum TREE size (counting every path through shared sub-nodes) of any admitted `Syntax`
payload inside `MData.ofSyntax`, AND summed across all `.ofSyntax` entries in one `MData`.
`Lean.Syntax.structEq` (called by `Expr.equal` via `KVMap.eqv` -> `DataValue.beq`) has neither a
pointer-pair cache nor `withPtrEq`, so comparing pointer-disjoint copies of a depth-`d` shared
`Syntax.node` DAG costs `2^d` uncharged against fuel. -/
public def syntaxTreeCap : Nat := 4096

/-- Maximum number of key-value entries in a single `MData` (`KVMap`). `KVMap.eqv` is `O(n^2)`
over its entry list, so bounding entries keeps every `Expr.equal` lookup strictly `O(1)`. -/
public def mdataEntriesCap : Nat := 128

/-- Mutable memoization state shared strictly across already-validated layers of one compacted-region
chain (`.olean*` or `.ir*`), keyed by 64-bit pointer address. -/
structure BinDagState where
  names : Std.HashMap Nat (Name × UInt64) := {}
  nameDepths : Std.HashMap Nat Nat := {}
  levels : Std.HashMap Nat (Level.Data × Array Name) := {}
  levelSizes : Std.HashMap Nat Nat := {}
  exprs : Std.HashMap Nat (Expr.Data × Array Name) := {}
  strings : Std.HashMap Nat String := {}
  syntaxSizes : Std.HashMap Nat Nat := {}
  mdataDone : Std.HashSet Nat := {}
  fuel : Nat := 12000000

abbrev BinM := StateT BinDagState (Except (String × String))

def binConsumeFuel : BinM Unit := do
  let st ← get
  if st.fuel == 0 then throw ("auditFuelExhausted", "binary compacted-region DAG validation exhausted fuel")
  set { st with fuel := st.fuel - 1 }

def binResolvePtr (visParts : Array OleanLayer) (ptr : Nat) : Except (String × String) (ByteArray × Nat × Nat) := do
  if ptr % 2 == 1 then throw ("malformedOleanRegion", s!"expected heap pointer, got scalar {ptr >>> 1}")
  unless ptr % 8 == 0 do throw ("malformedOleanRegion", s!"unaligned pointer {ptr}")
  for pl in visParts do
    if pl.baseAddr + 96 <= ptr && ptr <= pl.baseAddr + pl.byteSize - 8 then
      let off := ptr - pl.baseAddr
      if !pl.seen.isEmpty then
        let pi := off >>> 3
        unless (pl.seen.get! (pi >>> 3) &&& (1 <<< (pi &&& 7)).toUInt8) != 0 do
          throw ("malformedOleanRegion", s!"pointer {ptr} does not target a valid reachable object header")
      return (pl.bytes, pl.baseAddr, off)
  throw ("malformedOleanRegion", s!"pointer {ptr} outside visible compacted-region prefix (possible forward pointer)")

def binReadObjHdr (b : ByteArray) (off : Nat) : Nat × Nat × Nat × Nat :=
  (readU32LE b off, readU16LE b (off + 4), (b.get! (off + 6)).toNat, (b.get! (off + 7)).toNat)

def binFld (b : ByteArray) (off idx : Nat) : Nat :=
  readU64LE b (off + 8 + 8 * idx)

def binMergeNames (a b : Array Name) : Array Name := Id.run do
  if b.isEmpty then return a
  if a.isEmpty then return b
  let mut out := a
  for n in b do
    unless out.contains n do out := out.push n
  return out

/-- Decode a canonical `Nat` (`Lean` scalar `0 .. 2^63 - 1` or positive canonical `LeanMPZ` `>= 2^63`).
Returns `(hashLow64, natValueIfSmallEnough, isAtLeast2Pow64)` without allocating unbounded bignums
for huge limb arrays. -/
def binDecodeNatInfo (visParts : Array OleanLayer) (ptr : Nat) :
    BinM (UInt64 × Option Nat × Bool) := do
  binConsumeFuel
  if ptr % 2 == 1 then
    let v := ptr >>> 1
    return (v.toUInt64, some v, false)
  let (b, base, o) ← MonadExcept.ofExcept (binResolvePtr visParts ptr)
  let (rc, cs, _, tag) := binReadObjHdr b o
  unless rc == 0 && tag == 250 && o + 24 <= b.size && (cs == 0 || cs >= 24) && o + max cs 24 <= b.size do
    throw ("malformedOleanRegion", s!"expected canonical Nat LeanMPZ at offset {o}, got tag={tag}")
  let al := readU32LE b (o + 8)
  let ms := readU32LE b (o + 12)
  let dp := readU64LE b (o + 16)
  unless al < 2147483648 && 0 < ms && ms < 2147483648 && ms <= al &&
      dp % 8 == 0 && base + 96 <= dp && dp + 8 * al <= base + b.size &&
      (dp + 8 * al <= base + o || dp >= base + o + 24) do
    throw ("malformedOleanRegion", s!"non-canonical or negative Nat LeanMPZ (alloc={al}, size={ms}) at offset {o}")
  let topLimb := readU64LE b (dp - base + 8 * (ms - 1))
  unless topLimb != 0 do
    throw ("malformedOleanRegion", s!"non-canonical Nat LeanMPZ with leading zero limb at offset {o}")
  let limb0 := readU64LE b (dp - base)
  if ms == 1 then
    unless limb0 >= 9223372036854775808 do
      throw ("malformedOleanRegion", s!"non-canonical boxed Nat LeanMPZ below 2^63 at offset {o}")
    return (limb0.toUInt64, some limb0, false)
  else
    let exact? := if ms <= 16 then
      Id.run do
        let mut acc := 0
        for k in [0:ms] do
          let idx := ms - 1 - k
          acc := (acc <<< 64) ||| readU64LE b (dp - base + 8 * idx)
        return some acc
      else none
    return (limb0.toUInt64, exact?, true)

/-- Validate a canonical `Int` (`Lean` 32-bit scalar or canonical `LeanMPZ` outside `[-2^31, 2^31 - 1]`). -/
def binValidateInt (visParts : Array OleanLayer) (ptr : Nat) : BinM Unit := do
  binConsumeFuel
  if ptr % 2 == 1 then
    let v := ptr >>> 1
    unless v < 4294967296 do
      throw ("malformedOleanRegion", s!"out-of-range small Int scalar {v}")
    return
  let (b, base, o) ← MonadExcept.ofExcept (binResolvePtr visParts ptr)
  let (rc, cs, _, tag) := binReadObjHdr b o
  unless rc == 0 && tag == 250 && o + 24 <= b.size && (cs == 0 || cs >= 24) && o + max cs 24 <= b.size do
    throw ("malformedOleanRegion", s!"expected canonical Int LeanMPZ at offset {o}, got tag={tag}")
  let al := readU32LE b (o + 8)
  let ms := readU32LE b (o + 12)
  let dp := readU64LE b (o + 16)
  let isNeg := ms >= 2147483648
  let absMs := if isNeg then 4294967296 - ms else ms
  unless al < 2147483648 && absMs > 0 && absMs <= al &&
      dp % 8 == 0 && base + 96 <= dp && dp + 8 * al <= base + b.size &&
      (dp + 8 * al <= base + o || dp >= base + o + 24) do
    throw ("malformedOleanRegion", s!"non-canonical Int LeanMPZ at offset {o}")
  let topLimb := readU64LE b (dp - base + 8 * (absMs - 1))
  unless topLimb != 0 do
    throw ("malformedOleanRegion", s!"non-canonical Int LeanMPZ with leading zero limb at offset {o}")
  if absMs == 1 then
    let limb0 := readU64LE b (dp - base)
    let minBig := if isNeg then 2147483649 else 2147483648
    unless limb0 >= minBig do
      throw ("malformedOleanRegion", s!"non-canonical boxed Int LeanMPZ fitting in small Int at offset {o}")

/-- Decode and validate a compacted-region `String` (tag `249`), memoized by 64-bit address. -/
def binDecodeString (visParts : Array OleanLayer) (ptr : Nat) : BinM String := do
  if let some s := (← get).strings[ptr]? then return s
  binConsumeFuel
  let (b, _, o) ← MonadExcept.ofExcept (binResolvePtr visParts ptr)
  let (rc, _, _, tag) := binReadObjHdr b o
  unless rc == 0 && tag == 249 && o + 32 <= b.size do
    throw ("invalidUtf8Literal", s!"expected LeanString (tag=249) at offset {o}, got tag={tag}")
  let (msz, cap, mlen) := (readU64LE b (o + 8), readU64LE b (o + 16), readU64LE b (o + 24))
  unless 1 <= msz && msz <= cap && o + 32 + cap <= b.size && b.get! (o + 32 + msz - 1) == 0 do
    throw ("invalidUtf8Literal", s!"malformed LeanString header/NUL at offset {o}")
  match validateUtf8Slice b (o + 32) (o + 32 + msz - 1) with
  | .error msg => throw ("invalidUtf8Literal", s!"invalid UTF-8 string at offset {o}: {msg}")
  | .ok scalars =>
    unless scalars == mlen do
      throw ("invalidUtf8Literal", s!"forged String.m_length={mlen} != UTF-8 scalar count {scalars} at offset {o}")
    let some s := String.fromUTF8? (b.extract (o + 32) (o + 32 + msz - 1))
      | throw ("invalidUtf8Literal", s!"String.fromUTF8? rejected validated bytes at offset {o}")
    modify fun st => { st with strings := st.strings.insert ptr s }
    return s

/-- Iterative 64-bit address-memoized `Name` decoder & exact `Name.hash` validator (V-M2, V-U3). -/
def binValidateName (visParts : Array OleanLayer) (rootPtr : Nat) : BinM (Name × UInt64) := do
  if rootPtr % 2 == 1 then
    unless (rootPtr >>> 1) == 0 do
      throw ("malformedOleanRegion", s!"invalid scalar Name {rootPtr >>> 1}")
    return (.anonymous, 1723)
  if let some res := (← get).names[rootPtr]? then return res
  -- Explicit iterative stack: `(ptr, expanded)` with 3-color `visiting` guard.
  let mut stack : Array (Nat × Bool) := #[(rootPtr, false)]
  let mut visiting : Std.HashSet Nat := {}
  for _ in [0 : 1000000] do
    if stack.isEmpty then
      let some res := (← get).names[rootPtr]?
        | throw ("malformedOleanRegion", "internal Name decode miss")
      return res
    binConsumeFuel
    let (ptr, expanded) := stack.back!
    stack := stack.pop
    if ptr % 2 == 1 then
      unless (ptr >>> 1) == 0 do
        throw ("malformedOleanRegion", s!"invalid scalar Name {ptr >>> 1}")
      continue
    if ((← get).names[ptr]?).isSome then
      visiting := visiting.erase ptr
      continue
    let (b, _, o) ← MonadExcept.ofExcept (binResolvePtr visParts ptr)
    let (rc, cs, oth, tag) := binReadObjHdr b o
    unless rc == 0 && (tag == 1 || tag == 2) && oth == 2 && cs == 32 && o + 32 <= b.size do
      throw ("malformedOleanRegion", s!"invalid Name header (tag={tag}, oth={oth}, cs={cs}) at offset {o}")
    let prePtr := binFld b o 0
    if !expanded then
      if visiting.contains ptr then
        throw ("malformedOleanRegion", s!"cyclic Name at offset {o}")
      visiting := visiting.insert ptr
      stack := stack.push (ptr, true)
      if prePtr % 2 == 0 then
        if ((← get).names[prePtr]?).isNone then
          if visiting.contains prePtr then
            throw ("malformedOleanRegion", s!"cyclic Name parent at offset {o}")
          stack := stack.push (prePtr, false)
    else
      visiting := visiting.erase ptr
      let (preName, preHash) ←
        if prePtr % 2 == 1 then
          unless (prePtr >>> 1) == 0 do
            throw ("malformedOleanRegion", s!"invalid scalar Name parent {prePtr >>> 1}")
          pure (Name.anonymous, (1723 : UInt64))
        else
          match (← get).names[prePtr]? with
          | some r => pure r
          | none => throw ("malformedOleanRegion", s!"unresolved Name parent at offset {o}")
      let storedHash : UInt64 := (readU64LE b (o + 24)).toUInt64
      -- Component-count cap (`nameComponentsCap`), memoized per address: per-node `Name` walks
      -- (e.g. `hasKernelFreshComponent` in pointer-linear scans) stay bounded per heap object.
      let stD ← get
      let depth := (if prePtr % 2 == 1 then 0 else stD.nameDepths.getD prePtr nameComponentsCap) + 1
      unless depth <= nameComponentsCap do
        throw ("malformedOleanRegion", s!"Name at offset {o} has more than {nameComponentsCap} components")
      modify fun st => { st with nameDepths := st.nameDepths.insert ptr depth }
      if tag == 1 then
        let s ← binDecodeString visParts (binFld b o 1)
        let expHash := mixHash preHash s.hash
        unless storedHash == expHash do
          throw ("forgedNameHash", s!"forged Name.str hash on {preName.str s} (stored={storedHash}, expected={expHash})")
        modify fun st => { st with names := st.names.insert ptr (preName.str s, expHash) }
      else
        let (low64, exact?, isBig64) ← binDecodeNatInfo visParts (binFld b o 1)
        let numVal ← match exact? with
          | some v => pure v
          | none => throw ("malformedOleanRegion", s!"oversized Name.num component at offset {o}")
        let numHash : UInt64 := if isBig64 then 17 else low64
        let expHash := mixHash preHash numHash
        unless storedHash == expHash do
          throw ("forgedNameHash", s!"forged Name.num hash on {preName.num numVal} (stored={storedHash}, expected={expHash})")
        modify fun st => { st with names := st.names.insert ptr (preName.num numVal, expHash) }
  throw ("auditFuelExhausted", "binary Name validation exhausted fuel")

/-- Iterative 64-bit address-memoized `Level` validator verifying all 64 bits of `Level.Data`
(including hash, `hasMVar`, `hasParam`, `depth`, and zero reserved bits) and collecting `Level.param` names. -/
def binValidateLevel (visParts : Array OleanLayer) (rootPtr : Nat) :
    BinM (Level.Data × Array Name) := do
  if rootPtr % 2 == 1 then
    unless (rootPtr >>> 1) == 0 do
      throw ("malformedOleanRegion", s!"invalid scalar Level {rootPtr >>> 1}")
    return (Level.mkData 2221 0 false false, #[])
  if let some res := (← get).levels[rootPtr]? then return res
  let mut stack : Array (Nat × Bool) := #[(rootPtr, false)]
  let mut visiting : Std.HashSet Nat := {}
  for _ in [0 : 1000000] do
    if stack.isEmpty then
      let some res := (← get).levels[rootPtr]?
        | throw ("malformedOleanRegion", "internal Level decode miss")
      return res
    binConsumeFuel
    let (ptr, expanded) := stack.back!
    stack := stack.pop
    if ptr % 2 == 1 then
      unless (ptr >>> 1) == 0 do
        throw ("malformedOleanRegion", s!"invalid scalar Level {ptr >>> 1}")
      continue
    if ((← get).levels[ptr]?).isSome then
      visiting := visiting.erase ptr
      continue
    let (b, _, o) ← MonadExcept.ofExcept (binResolvePtr visParts ptr)
    let (rc, cs, oth, tag) := binReadObjHdr b o
    unless rc == 0 do
      throw ("malformedOleanRegion", s!"non-zero rc on Level at offset {o}")
    let pushChild (st0 : Array (Nat × Bool)) (cp : Nat) : BinM (Array (Nat × Bool)) := do
      if cp % 2 == 1 then
        unless (cp >>> 1) == 0 do throw ("malformedOleanRegion", s!"invalid scalar Level child {cp >>> 1}")
        return st0
      if ((← get).levels[cp]?).isSome then return st0
      if visiting.contains cp then throw ("malformedOleanRegion", s!"cyclic Level at offset {o}")
      return st0.push (cp, false)
    let getChild (cp : Nat) : BinM (Level.Data × Array Name) := do
      if cp % 2 == 1 then
        unless (cp >>> 1) == 0 do throw ("malformedOleanRegion", s!"invalid scalar Level child {cp >>> 1}")
        return (Level.mkData 2221 0 false false, #[])
      match (← get).levels[cp]? with
      | some r => return r
      | none => throw ("malformedOleanRegion", s!"unresolved Level child at offset {o}")
    if !expanded then
      if visiting.contains ptr then throw ("malformedOleanRegion", s!"cyclic Level at offset {o}")
      visiting := visiting.insert ptr
      stack := stack.push (ptr, true)
      if tag == 1 then
        unless oth == 1 && cs == 24 && o + 24 <= b.size do
          throw ("malformedOleanRegion", s!"invalid Level.succ header at offset {o}")
        stack ← pushChild stack (binFld b o 0)
      else if tag == 2 || tag == 3 then
        unless oth == 2 && cs == 32 && o + 32 <= b.size do
          throw ("malformedOleanRegion", s!"invalid Level.max/imax header at offset {o}")
        stack ← pushChild stack (binFld b o 0)
        stack ← pushChild stack (binFld b o 1)
      else if tag == 4 || tag == 5 then
        unless oth == 1 && cs == 24 && o + 24 <= b.size do
          throw ("malformedOleanRegion", s!"invalid Level.param/mvar header at offset {o}")
      else
        throw ("malformedOleanRegion", s!"invalid Level tag={tag} at offset {o}")
    else
      visiting := visiting.erase ptr
      let (storedU64, expData, params) : (UInt64 × Level.Data × Array Name) ←
        if tag == 1 then
          let (ud, ups) ← getChild (binFld b o 0)
          let depth := ud.depth.toNat + 1
          unless depth < 16777216 do
            throw ("forgedLevelMData", s!"Level.succ depth overflow ({depth}) at offset {o}")
          pure ((readU64LE b (o + 16)).toUInt64,
                Level.mkData (mixHash 2243 ud.hash) depth ud.hasMVar ud.hasParam, ups)
        else if tag == 2 || tag == 3 then
          let (ud, ups) ← getChild (binFld b o 0)
          let (vd, vps) ← getChild (binFld b o 1)
          let depth := max ud.depth.toNat vd.depth.toNat + 1
          unless depth < 16777216 do
            throw ("forgedLevelMData", s!"Level.max/imax depth overflow ({depth}) at offset {o}")
          let seed : UInt64 := if tag == 2 then 2251 else 2267
          pure ((readU64LE b (o + 24)).toUInt64,
                Level.mkData (mixHash seed (mixHash ud.hash vd.hash)) depth
                  (ud.hasMVar || vd.hasMVar) (ud.hasParam || vd.hasParam),
                binMergeNames ups vps)
        else if tag == 4 then
          let (nm, nh) ← binValidateName visParts (binFld b o 0)
          pure ((readU64LE b (o + 16)).toUInt64,
                Level.mkData (mixHash 2239 nh) 0 false true, #[nm])
        else
          -- `Level.mvar` hashes the `LMVarId` wrapper (derived `Hashable`), not the bare `Name`.
          let (nm, _) ← binValidateName visParts (binFld b o 0)
          pure ((readU64LE b (o + 16)).toUInt64,
                Level.mkData (mixHash 2237 (hash ({ name := nm } : LMVarId))) 0 true false, #[])
      let expU64 : UInt64 := expData
      unless storedU64 == expU64 do
        throw ("forgedLevelMData", s!"forged Level.m_data at offset {o} (stored={storedU64}, expected={expU64})")
      -- Tree-size cap (see `levelTreeCap`): `lean_level_eq` is not pointer-pair cached, so every
      -- admitted `Level` must stay small as a TREE for structural comparisons to stay cheap.
      let st0 ← get
      let childSize (cp : Nat) : Nat := if cp % 2 == 1 then 1 else (st0.levelSizes.getD cp levelTreeCap)
      let treeSize :=
        if tag == 1 then 1 + childSize (binFld b o 0)
        else if tag == 2 || tag == 3 then 1 + childSize (binFld b o 0) + childSize (binFld b o 1)
        else 1
      unless treeSize <= levelTreeCap do
        throw ("malformedOleanRegion", s!"Level at offset {o} has tree size {treeSize} > {levelTreeCap} (shared-DAG level blow-up)")
      modify fun st => { st with levels := st.levels.insert ptr (expData, params),
                                 levelSizes := st.levelSizes.insert ptr treeSize }
  throw ("auditFuelExhausted", "binary Level validation exhausted fuel")

/-- Walk a binary `List` iteratively, returning its element pointers (cycle & fuel guarded). -/
def binDecodeListPtrs (visParts : Array OleanLayer) (headPtr : Nat) : BinM (Array Nat) := do
  let mut cur := headPtr
  let mut out : Array Nat := #[]
  let mut seen : Std.HashSet Nat := {}
  for _ in [0 : 1000000] do
    binConsumeFuel
    if cur % 2 == 1 then
      unless (cur >>> 1) == 0 do
        throw ("malformedOleanRegion", s!"invalid scalar List tag {cur >>> 1}")
      return out
    if seen.contains cur then
      throw ("malformedOleanRegion", "cyclic List in compacted region")
    seen := seen.insert cur
    let (b, _, o) ← MonadExcept.ofExcept (binResolvePtr visParts cur)
    let (rc, cs, oth, tag) := binReadObjHdr b o
    unless rc == 0 && tag == 1 && oth == 2 && cs == 24 && o + 24 <= b.size do
      throw ("malformedOleanRegion", s!"invalid List.cons header (tag={tag}, oth={oth}, cs={cs}) at offset {o}")
    out := out.push (binFld b o 0)
    cur := binFld b o 1
  throw ("auditFuelExhausted", "binary List decode exhausted fuel")

/-- Decode a binary `LeanArray` (tag `246`) into its element pointers. -/
def binDecodeArrayPtrs (visParts : Array OleanLayer) (arrPtr : Nat) : BinM (Array Nat) := do
  binConsumeFuel
  let (b, _, o) ← MonadExcept.ofExcept (binResolvePtr visParts arrPtr)
  let (rc, _, _, tag) := binReadObjHdr b o
  unless rc == 0 && tag == 246 && o + 24 <= b.size do
    throw ("malformedOleanRegion", s!"expected LeanArray (tag=246) at offset {o}, got tag={tag}")
  let msz := readU64LE b (o + 8)
  let cap := readU64LE b (o + 16)
  unless msz <= cap && o + 24 + 8 * cap <= b.size do
    throw ("malformedOleanRegion", s!"invalid LeanArray bounds (size={msz}, cap={cap}) at offset {o}")
  let mut out : Array Nat := Array.mkEmpty msz
  for j in [0:msz] do
    out := out.push (readU64LE b (o + 24 + 8 * j))
  return out

def binValidateSubstringRaw (visParts : Array OleanLayer) (ptr : Nat) : BinM Unit := do
  binConsumeFuel
  let (b, _, o) ← MonadExcept.ofExcept (binResolvePtr visParts ptr)
  let (rc, cs, oth, tag) := binReadObjHdr b o
  unless rc == 0 && tag == 0 && oth == 3 && cs == 32 && o + 32 <= b.size do
    throw ("malformedOleanRegion", s!"invalid Substring.Raw header at offset {o}")
  let _ ← binDecodeString visParts (binFld b o 0)
  let _ ← binDecodeNatInfo visParts (binFld b o 1)
  let _ ← binDecodeNatInfo visParts (binFld b o 2)

def binValidateSourceInfo (visParts : Array OleanLayer) (ptr : Nat) : BinM Unit := do
  binConsumeFuel
  if ptr % 2 == 1 then
    unless (ptr >>> 1) == 2 do
      throw ("malformedOleanRegion", s!"invalid scalar SourceInfo tag {ptr >>> 1}")
    return
  let (b, _, o) ← MonadExcept.ofExcept (binResolvePtr visParts ptr)
  let (rc, cs, oth, tag) := binReadObjHdr b o
  unless rc == 0 do throw ("malformedOleanRegion", s!"non-zero rc on SourceInfo at offset {o}")
  if tag == 0 then
    unless oth == 4 && cs == 40 && o + 40 <= b.size do
      throw ("malformedOleanRegion", s!"invalid SourceInfo.original header at offset {o}")
    binValidateSubstringRaw visParts (binFld b o 0)
    let _ ← binDecodeNatInfo visParts (binFld b o 1)
    binValidateSubstringRaw visParts (binFld b o 2)
    let _ ← binDecodeNatInfo visParts (binFld b o 3)
  else if tag == 1 then
    unless oth == 2 && cs >= 25 && o + cs <= b.size do
      throw ("malformedOleanRegion", s!"invalid SourceInfo.synthetic header at offset {o}")
    let _ ← binDecodeNatInfo visParts (binFld b o 0)
    let _ ← binDecodeNatInfo visParts (binFld b o 1)
    unless (b.get! (o + 24)).toNat <= 1 do
      throw ("malformedOleanRegion", s!"invalid SourceInfo.synthetic Bool scalar at offset {o + 24}")
  else
    throw ("malformedOleanRegion", s!"invalid SourceInfo tag={tag} at offset {o}")

/-- Iterative 64-bit address-memoized 3-color acyclic binary `Syntax` validator (`MData.ofSyntax`).
Memoizes each validated node's exact TREE size in `BinDagState.syntaxSizes` and rejects any `Syntax`
whose unfolded tree size exceeds `syntaxTreeCap` pre-`importModules` (blocking `Syntax.structEq`
shared-DAG blow-up inside `Expr.equal`). Returns the validated tree size. -/
def binValidateSyntax (visParts : Array OleanLayer) (rootPtr : Nat) : BinM Nat := do
  if rootPtr % 2 == 1 then
    unless (rootPtr >>> 1) == 0 do
      throw ("malformedOleanRegion", s!"invalid scalar Syntax tag {rootPtr >>> 1}")
    return 1
  if let some sz := (← get).syntaxSizes[rootPtr]? then return sz
  let mut stack : Array (Nat × Bool) := #[(rootPtr, false)]
  let mut visiting : Std.HashSet Nat := {}
  for _ in [0 : 2000000] do
    if stack.isEmpty then
      let some sz := (← get).syntaxSizes[rootPtr]?
        | throw ("malformedOleanRegion", "internal Syntax decode miss")
      return sz
    binConsumeFuel
    let (ptr, donePop) := stack.back!
    stack := stack.pop
    if donePop then
      visiting := visiting.erase ptr
      if ((← get).syntaxSizes[ptr]?).isSome then continue
      let (b, _, o) ← MonadExcept.ofExcept (binResolvePtr visParts ptr)
      let (_, _, _, tag) := binReadObjHdr b o
      let st0 ← get
      let treeSize ←
        if tag == 1 then
          let args ← binDecodeArrayPtrs visParts (binFld b o 2)
          let mut acc := 1
          for a in args do
            let cs := if a % 2 == 1 then 1 else st0.syntaxSizes.getD a syntaxTreeCap
            acc := acc + cs
            if acc > syntaxTreeCap then
              throw ("malformedOleanRegion", s!"Syntax at offset {o} has tree size > {syntaxTreeCap} (shared-DAG syntax blow-up)")
          pure acc
        else pure 1
      unless treeSize <= syntaxTreeCap do
        throw ("malformedOleanRegion", s!"Syntax at offset {o} has tree size {treeSize} > {syntaxTreeCap} (shared-DAG syntax blow-up)")
      modify fun st => { st with syntaxSizes := st.syntaxSizes.insert ptr treeSize }
      continue
    if ptr % 2 == 1 then
      unless (ptr >>> 1) == 0 do
        throw ("malformedOleanRegion", s!"invalid scalar Syntax tag {ptr >>> 1}")
      continue
    if ((← get).syntaxSizes[ptr]?).isSome then continue
    if visiting.contains ptr then
      throw ("malformedOleanRegion", s!"cyclic Syntax DAG at pointer {ptr}")
    visiting := visiting.insert ptr
    stack := stack.push (ptr, true)
    let (b, _, o) ← MonadExcept.ofExcept (binResolvePtr visParts ptr)
    let (rc, cs, oth, tag) := binReadObjHdr b o
    unless rc == 0 do throw ("malformedOleanRegion", s!"non-zero rc on Syntax at offset {o}")
    if tag == 1 then -- .node info kind args
      unless oth == 3 && cs == 32 && o + 32 <= b.size do
        throw ("malformedOleanRegion", s!"invalid Syntax.node header at offset {o}")
      binValidateSourceInfo visParts (binFld b o 0)
      let _ ← binValidateName visParts (binFld b o 1)
      let args ← binDecodeArrayPtrs visParts (binFld b o 2)
      if args.size > syntaxTreeCap then
        throw ("malformedOleanRegion", s!"Syntax.node at offset {o} has {args.size} children > {syntaxTreeCap}")
      for a in args do
        if a % 2 == 1 then
          unless (a >>> 1) == 0 do throw ("malformedOleanRegion", s!"invalid scalar Syntax child {a >>> 1}")
        else if ((← get).syntaxSizes[a]?).isNone then
          if visiting.contains a then throw ("malformedOleanRegion", "cyclic Syntax.node child")
          stack := stack.push (a, false)
    else if tag == 2 then -- .atom info val
      unless oth == 2 && cs == 24 && o + 24 <= b.size do
        throw ("malformedOleanRegion", s!"invalid Syntax.atom header at offset {o}")
      binValidateSourceInfo visParts (binFld b o 0)
      let _ ← binDecodeString visParts (binFld b o 1)
    else if tag == 3 then -- .ident info rawVal val preresolved
      unless oth == 4 && cs == 40 && o + 40 <= b.size do
        throw ("malformedOleanRegion", s!"invalid Syntax.ident header at offset {o}")
      binValidateSourceInfo visParts (binFld b o 0)
      binValidateSubstringRaw visParts (binFld b o 1)
      let _ ← binValidateName visParts (binFld b o 2)
      let prs ← binDecodeListPtrs visParts (binFld b o 3)
      for pp in prs do
        let (pb, _, po) ← MonadExcept.ofExcept (binResolvePtr visParts pp)
        let (prc, pcs, poth, ptag) := binReadObjHdr pb po
        unless prc == 0 do throw ("malformedOleanRegion", s!"non-zero rc on Preresolved at offset {po}")
        if ptag == 0 then
          unless poth == 1 && pcs == 16 && po + 16 <= pb.size do
            throw ("malformedOleanRegion", s!"invalid Preresolved.namespace at offset {po}")
          let _ ← binValidateName visParts (binFld pb po 0)
        else if ptag == 1 then
          unless poth == 2 && pcs == 24 && po + 24 <= pb.size do
            throw ("malformedOleanRegion", s!"invalid Preresolved.decl at offset {po}")
          let _ ← binValidateName visParts (binFld pb po 0)
          let flds ← binDecodeListPtrs visParts (binFld pb po 1)
          for fp in flds do let _ ← binDecodeString visParts fp
        else
          throw ("malformedOleanRegion", s!"invalid Preresolved tag={ptag} at offset {po}")
    else
      throw ("malformedOleanRegion", s!"invalid Syntax tag={tag} at offset {o}")
  throw ("auditFuelExhausted", "binary Syntax validation exhausted fuel")

/-- Validate binary `MData` (`KVMap`, unboxed `List (Name × DataValue)`), memoized by 64-bit
pointer address and enforcing `mdataEntriesCap` and summed `syntaxTreeCap`. -/
def binValidateMData (visParts : Array OleanLayer) (ptr : Nat) : BinM Unit := do
  if ptr % 2 == 1 then
    unless (ptr >>> 1) == 0 do
      throw ("malformedOleanRegion", s!"invalid scalar MData list tag {ptr >>> 1}")
    return
  if (← get).mdataDone.contains ptr then return
  let pairs ← binDecodeListPtrs visParts ptr
  if pairs.size > mdataEntriesCap then
    throw ("malformedOleanRegion", s!"MData has {pairs.size} entries > {mdataEntriesCap}")
  let mut totalStxNodes := 0
  for pp in pairs do
    binConsumeFuel
    let (b, _, o) ← MonadExcept.ofExcept (binResolvePtr visParts pp)
    let (rc, cs, oth, tag) := binReadObjHdr b o
    unless rc == 0 && tag == 0 && oth == 2 && cs == 24 && o + 24 <= b.size do
      throw ("malformedOleanRegion", s!"invalid MData pair header at offset {o}")
    let _ ← binValidateName visParts (binFld b o 0)
    let dvPtr := binFld b o 1
    let (db, _, doff) ← MonadExcept.ofExcept (binResolvePtr visParts dvPtr)
    let (drc, dcs, doth, dtag) := binReadObjHdr db doff
    unless drc == 0 do throw ("malformedOleanRegion", s!"non-zero rc on DataValue at offset {doff}")
    if dtag == 0 then -- .ofString
      unless doth == 1 && dcs == 16 && doff + 16 <= db.size do
        throw ("malformedOleanRegion", s!"invalid DataValue.ofString at offset {doff}")
      let _ ← binDecodeString visParts (binFld db doff 0)
    else if dtag == 1 then -- .ofBool
      unless doth == 0 && dcs >= 9 && doff + dcs <= db.size && (db.get! (doff + 8)).toNat <= 1 do
        throw ("malformedOleanRegion", s!"invalid DataValue.ofBool at offset {doff}")
    else if dtag == 2 then -- .ofName
      unless doth == 1 && dcs == 16 && doff + 16 <= db.size do
        throw ("malformedOleanRegion", s!"invalid DataValue.ofName at offset {doff}")
      let _ ← binValidateName visParts (binFld db doff 0)
    else if dtag == 3 then -- .ofNat
      unless doth == 1 && dcs == 16 && doff + 16 <= db.size do
        throw ("malformedOleanRegion", s!"invalid DataValue.ofNat at offset {doff}")
      let _ ← binDecodeNatInfo visParts (binFld db doff 0)
    else if dtag == 4 then -- .ofInt
      unless doth == 1 && dcs == 16 && doff + 16 <= db.size do
        throw ("malformedOleanRegion", s!"invalid DataValue.ofInt at offset {doff}")
      binValidateInt visParts (binFld db doff 0)
    else if dtag == 5 then -- .ofSyntax
      unless doth == 1 && dcs == 16 && doff + 16 <= db.size do
        throw ("malformedOleanRegion", s!"invalid DataValue.ofSyntax at offset {doff}")
      let stxSz ← binValidateSyntax visParts (binFld db doff 0)
      totalStxNodes := totalStxNodes + stxSz
      if totalStxNodes > syntaxTreeCap then
        throw ("malformedOleanRegion", s!"MData total Syntax tree size {totalStxNodes} > {syntaxTreeCap}")
    else
      throw ("malformedOleanRegion", s!"invalid DataValue tag={dtag} at offset {doff}")
  modify fun st => { st with mdataDone := st.mdataDone.insert ptr }

/-- Iterative 64-bit address-memoized `Expr` validator verifying all 64 bits of `Expr.Data`
(`hash`, `approxDepth`, `hasFVar`, `hasExprMVar`, `hasLevelMVar`, `hasLevelParam`, `looseBVarRange`),
scalar ranges (`BinderInfo <= 3`, `nondep <= 1`), `Name.hash`, `Level.Data`, `Literal.strVal` UTF-8,
and `MData` / `MData.ofSyntax`, while collecting `Level.param` names for scoping verification. -/
def binValidateExpr (visParts : Array OleanLayer) (rootPtr : Nat) :
    BinM (Expr.Data × Array Name) := do
  if let some res := (← get).exprs[rootPtr]? then return res
  let mut stack : Array (Nat × Bool) := #[(rootPtr, false)]
  let mut visiting : Std.HashSet Nat := {}
  for _ in [0 : 4000000] do
    if stack.isEmpty then
      let some res := (← get).exprs[rootPtr]?
        | throw ("malformedOleanRegion", "internal Expr decode miss")
      return res
    binConsumeFuel
    let (ptr, expanded) := stack.back!
    stack := stack.pop
    if ((← get).exprs[ptr]?).isSome then
      visiting := visiting.erase ptr
      continue
    let (b, _, o) ← MonadExcept.ofExcept (binResolvePtr visParts ptr)
    let (rc, cs, oth, tag) := binReadObjHdr b o
    unless rc == 0 do throw ("malformedOleanRegion", s!"non-zero rc on Expr at offset {o}")
    let pushE (st0 : Array (Nat × Bool)) (cp : Nat) : BinM (Array (Nat × Bool)) := do
      if ((← get).exprs[cp]?).isSome then return st0
      if visiting.contains cp then throw ("malformedOleanRegion", s!"cyclic Expr DAG at offset {o}")
      return st0.push (cp, false)
    let getE (cp : Nat) : BinM (Expr.Data × Array Name) := do
      match (← get).exprs[cp]? with
      | some r => return r
      | none => throw ("malformedOleanRegion", s!"unresolved Expr child at offset {o}")
    if !expanded then
      if visiting.contains ptr then throw ("malformedOleanRegion", s!"cyclic Expr at offset {o}")
      visiting := visiting.insert ptr
      stack := stack.push (ptr, true)
      if tag == 5 then -- .app f a
        unless oth == 2 && cs == 32 && o + 32 <= b.size do
          throw ("malformedOleanRegion", s!"invalid Expr.app header at offset {o}")
        stack ← pushE stack (binFld b o 0)
        stack ← pushE stack (binFld b o 1)
      else if tag == 6 || tag == 7 then -- .lam / .forallE
        unless oth == 3 && cs >= 41 && o + cs <= b.size do
          throw ("malformedOleanRegion", s!"invalid Expr.lam/forallE header at offset {o}")
        unless (b.get! (o + 40)).toNat <= 3 do
          throw ("malformedOleanRegion", s!"invalid BinderInfo scalar {(b.get! (o + 40)).toNat} at offset {o + 40}")
        stack ← pushE stack (binFld b o 1)
        stack ← pushE stack (binFld b o 2)
      else if tag == 8 then -- .letE
        unless oth == 4 && cs >= 49 && o + cs <= b.size do
          throw ("malformedOleanRegion", s!"invalid Expr.letE header at offset {o}")
        unless (b.get! (o + 48)).toNat <= 1 do
          throw ("malformedOleanRegion", s!"invalid Expr.letE nondep Bool scalar at offset {o + 48}")
        stack ← pushE stack (binFld b o 1)
        stack ← pushE stack (binFld b o 2)
        stack ← pushE stack (binFld b o 3)
      else if tag == 10 then -- .mdata m e
        unless oth == 2 && cs == 32 && o + 32 <= b.size do
          throw ("malformedOleanRegion", s!"invalid Expr.mdata header at offset {o}")
        stack ← pushE stack (binFld b o 1)
      else if tag == 11 then -- .proj s i e
        unless oth == 3 && cs == 40 && o + 40 <= b.size do
          throw ("malformedOleanRegion", s!"invalid Expr.proj header at offset {o}")
        stack ← pushE stack (binFld b o 2)
      else if tag <= 4 || tag == 9 then
        pure ()
      else
        throw ("malformedOleanRegion", s!"invalid Expr tag={tag} at offset {o}")
    else
      visiting := visiting.erase ptr
      let (storedU64, expData, lps) : (UInt64 × Expr.Data × Array Name) ←
        match tag with
        | 0 => -- .bvar idx
          unless oth == 1 && cs == 24 && o + 24 <= b.size do
            throw ("malformedOleanRegion", s!"invalid Expr.bvar header at offset {o}")
          let (low64, exact?, isBig64) ← binDecodeNatInfo visParts (binFld b o 0)
          let idx ← match exact? with
            | some v =>
              if !isBig64 && v + 1 < 1048576 then
                pure v
              else
                throw ("forgedExprMData", s!"Expr.bvar index {v} exceeds looseBVarRange limit")
            | none => throw ("forgedExprMData", s!"Expr.bvar index exceeds looseBVarRange limit at offset {o}")
          pure ((readU64LE b (o + 16)).toUInt64, Expr.mkData (mixHash 7 low64) (idx + 1), #[])
        | 1 => -- .fvar id (hashes the `FVarId` wrapper via derived `Hashable`, not the bare `Name`)
          unless oth == 1 && cs == 24 && o + 24 <= b.size do
            throw ("malformedOleanRegion", s!"invalid Expr.fvar header at offset {o}")
          let (nm, _) ← binValidateName visParts (binFld b o 0)
          pure ((readU64LE b (o + 16)).toUInt64,
                Expr.mkData (mixHash 13 (hash ({ name := nm } : FVarId))) 0 0 true, #[])
        | 2 => -- .mvar id (hashes the `MVarId` wrapper via derived `Hashable`, not the bare `Name`)
          unless oth == 1 && cs == 24 && o + 24 <= b.size do
            throw ("malformedOleanRegion", s!"invalid Expr.mvar header at offset {o}")
          let (nm, _) ← binValidateName visParts (binFld b o 0)
          pure ((readU64LE b (o + 16)).toUInt64,
                Expr.mkData (mixHash 17 (hash ({ name := nm } : MVarId))) 0 0 false true, #[])
        | 3 => -- .sort lvl
          unless oth == 1 && cs == 24 && o + 24 <= b.size do
            throw ("malformedOleanRegion", s!"invalid Expr.sort header at offset {o}")
          let (ld, ps) ← binValidateLevel visParts (binFld b o 0)
          pure ((readU64LE b (o + 16)).toUInt64,
                Expr.mkData (mixHash 11 ld.hash) 0 0 false false ld.hasMVar ld.hasParam, ps)
        | 4 => -- .const declName us
          unless oth == 2 && cs == 32 && o + 32 <= b.size do
            throw ("malformedOleanRegion", s!"invalid Expr.const header at offset {o}")
          let (_, nh) ← binValidateName visParts (binFld b o 0)
          let lvlPtrs ← binDecodeListPtrs visParts (binFld b o 1)
          if lvlPtrs.size > constLevelsCap then
            throw ("malformedOleanRegion", s!"Expr.const at offset {o} has {lvlPtrs.size} level arguments > {constLevelsCap}")
          let mut lHash : UInt64 := 7
          let mut anyMVar := false
          let mut anyParam := false
          let mut ps : Array Name := #[]
          let mut totalLvlNodes := 0
          for lp in lvlPtrs do
            let (ld, lps1) ← binValidateLevel visParts lp
            let stNow ← get
            let lSz := if lp % 2 == 1 then 1 else stNow.levelSizes.getD lp levelTreeCap
            totalLvlNodes := totalLvlNodes + lSz
            if totalLvlNodes > 2 * levelTreeCap then
              throw ("malformedOleanRegion", s!"Expr.const at offset {o} summed Level tree size {totalLvlNodes} > {2 * levelTreeCap}")
            lHash := mixHash lHash ld.hash
            if ld.hasMVar then anyMVar := true
            if ld.hasParam then anyParam := true; ps := binMergeNames ps lps1
          pure ((readU64LE b (o + 24)).toUInt64,
                Expr.mkData (mixHash 5 (mixHash nh lHash)) 0 0 false false anyMVar anyParam, ps)
        | 5 => -- .app f a
          let (fd, fps) ← getE (binFld b o 0)
          let (ad, aps) ← getE (binFld b o 1)
          pure ((readU64LE b (o + 24)).toUInt64, Expr.mkAppData fd ad, binMergeNames fps aps)
        | 6 | 7 => -- .lam / .forallE
          let _ ← binValidateName visParts (binFld b o 0)
          let (td, tps) ← getE (binFld b o 1)
          let (bd, bps) ← getE (binFld b o 2)
          let d := max td.approxDepth.toUInt32 bd.approxDepth.toUInt32 + 1
          let exp := Expr.mkDataForBinder (mixHash d.toUInt64 (mixHash td.hash bd.hash))
            (max td.looseBVarRange.toNat (bd.looseBVarRange.toNat - 1)) d
            (td.hasFVar || bd.hasFVar) (td.hasExprMVar || bd.hasExprMVar)
            (td.hasLevelMVar || bd.hasLevelMVar) (td.hasLevelParam || bd.hasLevelParam)
          pure ((readU64LE b (o + 32)).toUInt64, exp, binMergeNames tps bps)
        | 8 => -- .letE
          let _ ← binValidateName visParts (binFld b o 0)
          let (td, tps) ← getE (binFld b o 1)
          let (vd, vps) ← getE (binFld b o 2)
          let (bd, bps) ← getE (binFld b o 3)
          let d := max (max td.approxDepth.toUInt32 vd.approxDepth.toUInt32) bd.approxDepth.toUInt32 + 1
          let exp := Expr.mkDataForLet (mixHash d.toUInt64 (mixHash td.hash (mixHash vd.hash bd.hash)))
            (max (max td.looseBVarRange.toNat vd.looseBVarRange.toNat) (bd.looseBVarRange.toNat - 1)) d
            (td.hasFVar || vd.hasFVar || bd.hasFVar)
            (td.hasExprMVar || vd.hasExprMVar || bd.hasExprMVar)
            (td.hasLevelMVar || vd.hasLevelMVar || bd.hasLevelMVar)
            (td.hasLevelParam || vd.hasLevelParam || bd.hasLevelParam)
          pure ((readU64LE b (o + 40)).toUInt64, exp, binMergeNames (binMergeNames tps vps) bps)
        | 9 => -- .lit l
          unless oth == 1 && cs == 24 && o + 24 <= b.size do
            throw ("malformedOleanRegion", s!"invalid Expr.lit header at offset {o}")
          let (lb, _, lo) ← MonadExcept.ofExcept (binResolvePtr visParts (binFld b o 0))
          let (lrc, lcs, loth, ltag) := binReadObjHdr lb lo
          unless lrc == 0 && loth == 1 && lcs == 16 && lo + 16 <= lb.size do
            throw ("malformedOleanRegion", s!"invalid Literal header at offset {lo}")
          let lh : UInt64 ←
            if ltag == 0 then
              let (low64, _, _) ← binDecodeNatInfo visParts (binFld lb lo 0)
              pure low64
            else if ltag == 1 then
              let s ← binDecodeString visParts (binFld lb lo 0)
              pure s.hash
            else
              throw ("malformedOleanRegion", s!"invalid Literal tag={ltag} at offset {lo}")
          pure ((readU64LE b (o + 16)).toUInt64, Expr.mkData (mixHash 3 lh), #[])
        | 10 => -- .mdata m e
          binValidateMData visParts (binFld b o 0)
          let (ed, eps) ← getE (binFld b o 1)
          let d := ed.approxDepth.toUInt32 + 1
          let exp := Expr.mkData (mixHash d.toUInt64 ed.hash) ed.looseBVarRange.toNat d
            ed.hasFVar ed.hasExprMVar ed.hasLevelMVar ed.hasLevelParam
          pure ((readU64LE b (o + 24)).toUInt64, exp, eps)
        | 11 => -- .proj s i e
          let (_, sh) ← binValidateName visParts (binFld b o 0)
          let (low64, _, _) ← binDecodeNatInfo visParts (binFld b o 1)
          let (ed, eps) ← getE (binFld b o 2)
          let d := ed.approxDepth.toUInt32 + 1
          let exp := Expr.mkData (mixHash d.toUInt64 (mixHash sh (mixHash low64 ed.hash)))
            ed.looseBVarRange.toNat d ed.hasFVar ed.hasExprMVar ed.hasLevelMVar ed.hasLevelParam
          pure ((readU64LE b (o + 32)).toUInt64, exp, eps)
        | _ => throw ("malformedOleanRegion", s!"invalid Expr tag={tag} at offset {o}")
      let expU64 : UInt64 := expData
      unless storedU64 == expU64 do
        throw ("forgedExprMData", s!"forged Expr.m_data (tag={tag}) at offset {o} (stored={storedU64}, expected={expU64})")
      modify fun st => { st with exprs := st.exprs.insert ptr (expData, lps) }
  throw ("auditFuelExhausted", "binary Expr validation exhausted fuel")

def binCheckLevelParamsScoped (declName : Name) (lpSet : NameSet) (used : Array Name) : BinM Unit := do
  for u in used do
    unless lpSet.contains u do
      throw ("forgedLevelMData", s!"unbound Level.param {u} in declaration {declName}")

def binValidateNameList (visParts : Array OleanLayer) (listPtr : Nat) : BinM (Array Name) := do
  let ptrs ← binDecodeListPtrs visParts listPtr
  let mut out : Array Name := Array.mkEmpty ptrs.size
  for p in ptrs do
    let (nm, _) ← binValidateName visParts p
    out := out.push nm
  return out

/-- Validate one binary `ConstantVal`, returning `(declName, levelParams, levelParamSet)`. -/
def binValidateConstantVal (visParts : Array OleanLayer) (cvPtr : Nat) :
    BinM (Name × Array Name × NameSet) := do
  binConsumeFuel
  let (b, _, o) ← MonadExcept.ofExcept (binResolvePtr visParts cvPtr)
  let (rc, cs, oth, tag) := binReadObjHdr b o
  unless rc == 0 && tag == 0 && oth == 3 && cs == 32 && o + 32 <= b.size do
    throw ("malformedOleanRegion", s!"invalid ConstantVal header at offset {o}")
  let (declName, _) ← binValidateName visParts (binFld b o 0)
  let lps ← binValidateNameList visParts (binFld b o 1)
  let mut lpSet : NameSet := {}
  for lp in lps do
    if lpSet.contains lp then
      throw ("forgedLevelMData", s!"duplicate level parameter {lp} in {declName}")
    lpSet := lpSet.insert lp
  let (_, usedInType) ← binValidateExpr visParts (binFld b o 2)
  binCheckLevelParamsScoped declName lpSet usedInType
  return (declName, lps, lpSet)

/-- Validate one binary `ConstantInfo` object (all 8 constructors, exact scalar bounds,
`ReducibilityHints.regular` `cs_sz >= 12`, `DefinitionVal.safety <= 2`, `QuotKind <= 3`,
non-toolchain `.quotInfo` ban, canonical `Init.Prelude` `.quotInfo` header check, and
`Level.param` scoping). Returns `ci.name`. -/
def binValidateConstantInfo (visParts : Array OleanLayer) (ciPtr : Nat)
    (allowCanonicalQuot : Bool) : BinM Name := do
  binConsumeFuel
  let (b, _, o) ← MonadExcept.ofExcept (binResolvePtr visParts ciPtr)
  let (rc, cs, oth, tag) := binReadObjHdr b o
  unless rc == 0 && tag <= 7 && oth == 1 && cs == 16 && o + 16 <= b.size do
    throw ("malformedOleanRegion", s!"invalid ConstantInfo header (tag={tag}, oth={oth}, cs={cs}) at offset {o}")
  let (vb, _, vo) ← MonadExcept.ofExcept (binResolvePtr visParts (binFld b o 0))
  let (vrc, vcs, voth, vtag) := binReadObjHdr vb vo
  unless vrc == 0 && vtag == 0 do
    throw ("malformedOleanRegion", s!"invalid ConstantInfo payload header at offset {vo}")
  match tag with
  | 0 => -- AxiomVal
    unless voth == 1 && vcs >= 17 && vo + vcs <= vb.size && (vb.get! (vo + 16)).toNat <= 1 do
      throw ("malformedOleanRegion", s!"invalid AxiomVal header/Bool at offset {vo}")
    let (nm, _, _) ← binValidateConstantVal visParts (binFld vb vo 0)
    return nm
  | 1 => -- DefinitionVal
    unless voth == 4 && vcs >= 41 && vo + vcs <= vb.size do
      throw ("malformedOleanRegion", s!"invalid DefinitionVal header at offset {vo}")
    let safety := (vb.get! (vo + 40)).toNat
    unless safety <= 2 do
      throw ("malformedOleanRegion", s!"out-of-range DefinitionVal.safety={safety} at offset {vo + 40}")
    let (nm, _, lpSet) ← binValidateConstantVal visParts (binFld vb vo 0)
    let (_, usedVal) ← binValidateExpr visParts (binFld vb vo 1)
    binCheckLevelParamsScoped nm lpSet usedVal
    let hintsPtr := binFld vb vo 2
    if hintsPtr % 2 == 1 then
      unless (hintsPtr >>> 1) <= 1 do
        throw ("malformedOleanRegion", s!"invalid scalar ReducibilityHints {hintsPtr >>> 1}")
    else
      let (hb, _, ho) ← MonadExcept.ofExcept (binResolvePtr visParts hintsPtr)
      let (hrc, hcs, hoth, htag) := binReadObjHdr hb ho
      unless hrc == 0 && htag == 2 && hoth == 0 && hcs >= 12 && ho + hcs <= hb.size do
        throw ("malformedOleanRegion", s!"invalid ReducibilityHints.regular header (cs={hcs}) at offset {ho}")
    let _ ← binValidateNameList visParts (binFld vb vo 3)
    return nm
  | 2 => -- TheoremVal
    unless voth == 3 && vcs == 32 && vo + 32 <= vb.size do
      throw ("malformedOleanRegion", s!"invalid TheoremVal header at offset {vo}")
    let (nm, _, lpSet) ← binValidateConstantVal visParts (binFld vb vo 0)
    let (_, usedVal) ← binValidateExpr visParts (binFld vb vo 1)
    binCheckLevelParamsScoped nm lpSet usedVal
    let _ ← binValidateNameList visParts (binFld vb vo 2)
    return nm
  | 3 => -- OpaqueVal
    unless voth == 3 && vcs >= 33 && vo + vcs <= vb.size && (vb.get! (vo + 32)).toNat <= 1 do
      throw ("malformedOleanRegion", s!"invalid OpaqueVal header/Bool at offset {vo}")
    let (nm, _, lpSet) ← binValidateConstantVal visParts (binFld vb vo 0)
    let (_, usedVal) ← binValidateExpr visParts (binFld vb vo 1)
    binCheckLevelParamsScoped nm lpSet usedVal
    let _ ← binValidateNameList visParts (binFld vb vo 2)
    return nm
  | 4 => -- QuotVal
    unless voth == 1 && vcs >= 17 && vo + vcs <= vb.size do
      throw ("malformedOleanRegion", s!"invalid QuotVal header at offset {vo}")
    let qkind := (vb.get! (vo + 16)).toNat
    unless qkind <= 3 do
      throw ("forgedQuotInfo", s!"out-of-range QuotKind={qkind} at offset {vo + 16}")
    let (nm, lps, _) ← binValidateConstantVal visParts (binFld vb vo 0)
    unless allowCanonicalQuot do
      throw ("forgedQuotInfo", s!"non-toolchain .quotInfo declaration {nm} rejected pre-importModules")
    let canonicalOk :=
      (qkind == 0 && nm == ``Quot && lps == #[`u]) ||
      (qkind == 1 && nm == ``Quot.mk && lps == #[`u]) ||
      (qkind == 2 && nm == ``Quot.lift && lps == #[`u, `v]) ||
      (qkind == 3 && nm == ``Quot.ind && lps == #[`u])
    unless canonicalOk do
      throw ("forgedQuotInfo", s!"non-canonical .quotInfo declaration {nm} (kind={qkind}, lparams={lps}) rejected pre-importModules")
    return nm
  | 5 => -- InductiveVal
    unless voth == 6 && vcs >= 59 && vo + vcs <= vb.size &&
        (vb.get! (vo + 56)).toNat <= 1 && (vb.get! (vo + 57)).toNat <= 1 && (vb.get! (vo + 58)).toNat <= 1 do
      throw ("malformedOleanRegion", s!"invalid InductiveVal header/Bool at offset {vo}")
    let (nm, _, _) ← binValidateConstantVal visParts (binFld vb vo 0)
    let _ ← binDecodeNatInfo visParts (binFld vb vo 1)
    let _ ← binDecodeNatInfo visParts (binFld vb vo 2)
    let _ ← binValidateNameList visParts (binFld vb vo 3)
    let _ ← binValidateNameList visParts (binFld vb vo 4)
    let _ ← binDecodeNatInfo visParts (binFld vb vo 5)
    return nm
  | 6 => -- ConstructorVal
    unless voth == 5 && vcs >= 49 && vo + vcs <= vb.size && (vb.get! (vo + 48)).toNat <= 1 do
      throw ("malformedOleanRegion", s!"invalid ConstructorVal header/Bool at offset {vo}")
    let (nm, _, _) ← binValidateConstantVal visParts (binFld vb vo 0)
    let _ ← binValidateName visParts (binFld vb vo 1)
    let _ ← binDecodeNatInfo visParts (binFld vb vo 2)
    let _ ← binDecodeNatInfo visParts (binFld vb vo 3)
    let _ ← binDecodeNatInfo visParts (binFld vb vo 4)
    return nm
  | _ => -- RecursorVal (tag == 7)
    unless voth == 7 && vcs >= 66 && vo + vcs <= vb.size &&
        (vb.get! (vo + 64)).toNat <= 1 && (vb.get! (vo + 65)).toNat <= 1 do
      throw ("malformedOleanRegion", s!"invalid RecursorVal header/Bool at offset {vo}")
    let (nm, _, lpSet) ← binValidateConstantVal visParts (binFld vb vo 0)
    let _ ← binValidateNameList visParts (binFld vb vo 1)
    let _ ← binDecodeNatInfo visParts (binFld vb vo 2)
    let _ ← binDecodeNatInfo visParts (binFld vb vo 3)
    let _ ← binDecodeNatInfo visParts (binFld vb vo 4)
    let _ ← binDecodeNatInfo visParts (binFld vb vo 5)
    let rulePtrs ← binDecodeListPtrs visParts (binFld vb vo 6)
    for rp in rulePtrs do
      let (rb, _, ro) ← MonadExcept.ofExcept (binResolvePtr visParts rp)
      let (rrc, rcs, roth, rtag) := binReadObjHdr rb ro
      unless rrc == 0 && rtag == 0 && roth == 3 && rcs == 32 && ro + 32 <= rb.size do
        throw ("malformedOleanRegion", s!"invalid RecursorRule header at offset {ro}")
      let _ ← binValidateName visParts (binFld rb ro 0)
      let _ ← binDecodeNatInfo visParts (binFld rb ro 1)
      let (_, usedRhs) ← binValidateExpr visParts (binFld rb ro 2)
      binCheckLevelParamsScoped nm lpSet usedRhs
    return nm

/-- Per-part decoded metadata returned by `binValidateModuleDataPart`. -/
structure BinPartMeta where
  constNames : Array Name := #[]
  extraNames : Array Name := #[]
  hasAxExt : Bool := false
  axMap : Std.HashMap Name (Array Name) := {}
  rawExports : Array (Name × Name) := #[]
  deferred : Array Violation := #[]
  rawMeta : Array Name := #[]
  nonEmptyExts : Array (Name × Nat) := #[]
  rawAliases : Array (Name × Name) := #[]
  rawDefaultInstances : Array (Name × Name) := #[]
  rawInstanceTargets : Array Name := #[]
  rawSimpTargets : Array Name := #[]

/-- Collect all `Expr.const` and `Expr.proj` struct names reachable from a
compacted-region `Expr` pointer without checking `Expr.m_data` (preserving
deferred `forgedExprMData` classification on extension payloads). -/
def binCollectExprConsts (visParts : Array OleanLayer) (rootPtr : Nat) :
    BinM (Array Name) := do
  let mut seenPtrs : Std.HashSet Nat := {}
  let mut seenNames : NameSet := {}
  let mut out : Array Name := #[]
  let mut stack : Array Nat := #[rootPtr]
  let mut done := false
  for _ in [0:200000] do
    if stack.isEmpty then done := true; break
    binConsumeFuel
    let ptr := stack.back!
    stack := stack.pop
    if seenPtrs.contains ptr then continue
    seenPtrs := seenPtrs.insert ptr
    let (b, _, o) ← MonadExcept.ofExcept (binResolvePtr visParts ptr)
    let (rc, cs, oth, tag) := binReadObjHdr b o
    unless rc == 0 do
      throw ("malformedOleanRegion", s!"non-zero rc on extension Expr at offset {o}")
    if tag == 4 then
      unless oth == 2 && cs == 32 && o + 32 <= b.size do
        throw ("malformedOleanRegion", s!"invalid extension Expr.const at offset {o}")
      let (dn, _) ← binValidateName visParts (binFld b o 0)
      unless seenNames.contains dn do
        seenNames := seenNames.insert dn
        out := out.push dn
    else if tag == 5 then
      unless oth == 2 && cs == 32 && o + 32 <= b.size do
        throw ("malformedOleanRegion", s!"invalid extension Expr.app at offset {o}")
      stack := stack.push (binFld b o 0)
      stack := stack.push (binFld b o 1)
    else if tag == 6 || tag == 7 then
      unless oth == 3 && cs >= 41 && o + cs <= b.size do
        throw ("malformedOleanRegion", s!"invalid extension Expr.lam/forallE at offset {o}")
      stack := stack.push (binFld b o 1)
      stack := stack.push (binFld b o 2)
    else if tag == 8 then
      unless oth == 4 && cs >= 49 && o + cs <= b.size do
        throw ("malformedOleanRegion", s!"invalid extension Expr.letE at offset {o}")
      stack := stack.push (binFld b o 1)
      stack := stack.push (binFld b o 2)
      stack := stack.push (binFld b o 3)
    else if tag == 10 then
      unless oth == 2 && cs == 32 && o + 32 <= b.size do
        throw ("malformedOleanRegion", s!"invalid extension Expr.mdata at offset {o}")
      stack := stack.push (binFld b o 1)
    else if tag == 11 then
      unless oth == 3 && cs == 40 && o + 40 <= b.size do
        throw ("malformedOleanRegion", s!"invalid extension Expr.proj at offset {o}")
      let (sn, _) ← binValidateName visParts (binFld b o 0)
      unless seenNames.contains sn do
        seenNames := seenNames.insert sn
        out := out.push sn
      stack := stack.push (binFld b o 2)
    else unless tag <= 3 || tag == 9 do
      throw ("malformedOleanRegion", s!"invalid extension Expr tag={tag} at offset {o}")
  unless done do
    throw ("auditFuelExhausted", "extension Expr constant walk exhausted fuel")
  return out

/-- Unwrap `Lean.ScopedEnvExtension.Entry α` (`.global a` or `.scoped ns a`),
validating the namespace name on `.scoped`. -/
def binUnwrapScopedEntry (visParts : Array OleanLayer) (itemPtr : Nat) : BinM Nat := do
  let (ib, _, io) ← MonadExcept.ofExcept (binResolvePtr visParts itemPtr)
  let (irc, ics, ioth, itag) := binReadObjHdr ib io
  if irc == 0 && itag == 0 && ioth == 1 && ics == 16 && io + 16 <= ib.size then
    return binFld ib io 0
  else if irc == 0 && itag == 1 && ioth == 2 && ics == 24 && io + 24 <= ib.size then
    let _ ← binValidateName visParts (binFld ib io 0)
    return binFld ib io 1
  else
    throw ("malformedOleanRegion", s!"malformed ScopedEnvExtension.Entry at offset {io}")

/-- Per-part typed validation of `ModuleData` over `visParts`
(`parents.push curLayer`). -/
def binValidateModuleDataPart (modName : Name) (visParts : Array OleanLayer) (cur : OleanLayer)
    (allowCanonicalQuot : Bool) : BinM BinPartMeta := do
  if cur.isEmptyDelta then
    return {}
  let mut deferred : Array Violation := #[]
  let (rb, _, ro) ← MonadExcept.ofExcept (binResolvePtr visParts cur.rootPtr)
  let (rc, cs, oth, tag) := binReadObjHdr rb ro
  unless rc == 0 && tag == 0 && oth == 5 && cs == 56 && ro + 56 <= rb.size && (rb.get! (ro + 48)).toNat <= 1 do
    throw ("malformedOleanRegion", s!"invalid ModuleData root header at offset {ro}")
  -- Slot 0: imports (`Array Import`) — validate every `Import.module` `Name.hash` and 3 `Bool` bytes.
  let impPtrs ← binDecodeArrayPtrs visParts (binFld rb ro 0)
  for ip in impPtrs do
    let (ib, _, io) ← MonadExcept.ofExcept (binResolvePtr visParts ip)
    let (irc, ics, ioth, itag) := binReadObjHdr ib io
    unless irc == 0 && itag == 0 && ioth == 1 && ics >= 19 && io + ics <= ib.size &&
        (ib.get! (io + 16)).toNat <= 1 && (ib.get! (io + 17)).toNat <= 1 && (ib.get! (io + 18)).toNat <= 1 do
      throw ("malformedOleanRegion", s!"invalid Import header/Bool at offset {io}")
    let _ ← binValidateName visParts (binFld ib io 0)
  -- Slots 1 & 2: `constNames` vs `constants` — length, 1-to-1 name match, uniqueness, full ConstantInfo validation.
  let cnPtrs ← binDecodeArrayPtrs visParts (binFld rb ro 1)
  let ciPtrs ← binDecodeArrayPtrs visParts (binFld rb ro 2)
  unless cnPtrs.size == ciPtrs.size do
    throw ("constNameAliasMismatch", s!"constNames.size ({cnPtrs.size}) != constants.size ({ciPtrs.size})")
  let mut constNames : Array Name := Array.mkEmpty cnPtrs.size
  let mut seenConsts : NameSet := {}
  for h : idx in [0:cnPtrs.size] do
    let (cn, _) ← binValidateName visParts cnPtrs[idx]
    let ciName ← binValidateConstantInfo visParts ciPtrs[idx]! allowCanonicalQuot
    unless cn == ciName do
      throw ("constNameAliasMismatch", s!"constNames[{idx}]={cn} aliases constants[{idx}].name={ciName}")
    if seenConsts.contains cn then
      throw ("constNameAliasMismatch", s!"intra-part duplicate constant {cn}")
    seenConsts := seenConsts.insert cn
    constNames := constNames.push cn
  -- Slot 3: `extraConstNames` — validate `Name.hash` and detect intra-part duplicates.
  let exPtrs ← binDecodeArrayPtrs visParts (binFld rb ro 3)
  let mut extraNames : Array Name := Array.mkEmpty exPtrs.size
  let mut seenExtras : NameSet := {}
  for ep in exPtrs do
    let (en, _) ← binValidateName visParts ep
    if seenExtras.contains en then
      deferred := deferred.push ⟨"forgedIrDecl", en, modName,
        s!"intra-part duplicate extraConstNames entry {en}"⟩
      deferred := deferred.push ⟨"shadowedConstant", en, modName,
        s!"intra-part duplicate extraConstNames entry {en}"⟩
    else
      seenExtras := seenExtras.insert en
    extraNames := extraNames.push en
  -- Slot 4: `entries : Array (Name × Array EnvExtensionEntry)` — validate ext names, decode
  -- `exportedAxiomsExt` (order + uniqueness) and `Lean.exportAttr`.
  let entPtrs ← binDecodeArrayPtrs visParts (binFld rb ro 4)
  let mut hasAxExt := false
  let mut axMap : Std.HashMap Name (Array Name) := {}
  let mut rawExports : Array (Name × Name) := #[]
  let mut seenExtNames : NameSet := {}
  let mut rawMeta : Array Name := #[]
  let mut nonEmptyExts : Array (Name × Nat) := #[]
  let mut rawAliases : Array (Name × Name) := #[]
  let mut rawDefaultInstances : Array (Name × Name) := #[]
  let mut rawInstanceTargets : Array Name := #[]
  let mut rawSimpTargets : Array Name := #[]
  for ep in entPtrs do
    let (pb, _, po) ← MonadExcept.ofExcept (binResolvePtr visParts ep)
    let (prc, pcs, poth, ptag) := binReadObjHdr pb po
    unless prc == 0 && ptag == 0 && poth == 2 && pcs == 24 && po + 24 <= pb.size do
      throw ("malformedOleanRegion", s!"invalid ModuleData.entries pair at offset {po}")
    let (extName, _) ← binValidateName visParts (binFld pb po 0)
    -- `google/zerocopy#4492`: a repeated extension key (e.g. a trailing
    -- `(Lean.aliasExtension, #[])`) overwrites the earlier entry array at
    -- import time and blinds `getModuleEntries`. (`exportedAxiomsExt` repeats
    -- are already reported as `forgedExportedAxioms` below.)
    if seenExtNames.contains extName && extName != exportedAxiomsExtName then
      deferred := deferred.push ⟨"duplicateExtensionEntries", extName, modName,
        s!"duplicate ModuleData.entries extension key {extName} in a single artifact part"⟩
    seenExtNames := seenExtNames.insert extName
    let arrPtr := binFld pb po 1
    let elems ← binDecodeArrayPtrs visParts arrPtr
    if !elems.isEmpty then
      nonEmptyExts := nonEmptyExts.push (extName, elems.size)
    if extName == exportedAxiomsExtName then
      if hasAxExt then
        deferred := deferred.push ⟨"forgedExportedAxioms", modName, modName,
          "duplicate exportedAxiomsExt table in single artifact part"⟩
      hasAxExt := true
      let mut prevName? : Option Name := none
      for itemPtr in elems do
        let (ib, _, io) ← MonadExcept.ofExcept (binResolvePtr visParts itemPtr)
        let (irc, ics, ioth, itag) := binReadObjHdr ib io
        unless irc == 0 && itag == 0 && ioth == 2 && ics == 24 && io + 24 <= ib.size do
          throw ("forgedExportedAxioms", s!"malformed exportedAxiomsExt entry at offset {io}")
        let (dn, _) ← binValidateName visParts (binFld ib io 0)
        if let some prev := prevName? then
          unless Name.quickLt prev dn do
            deferred := deferred.push ⟨"forgedExportedAxioms", dn, modName,
              s!"unsorted or duplicate exportedAxiomsExt entry {dn} after {prev} (binSearch poisoning)"⟩
        prevName? := some dn
        let axPtrs ← binDecodeArrayPtrs visParts (binFld ib io 1)
        let mut axs : Array Name := Array.mkEmpty axPtrs.size
        let mut prevAx? : Option Name := none
        for ap in axPtrs do
          let (axn, _) ← binValidateName visParts ap
          if let some prevAx := prevAx? then
            unless prevAx != axn && Name.lt prevAx axn do
              deferred := deferred.push ⟨"forgedExportedAxioms", dn, modName,
                s!"unsorted or duplicate axiom {axn} after {prevAx} in exportedAxiomsExt entry for {dn}"⟩
          prevAx? := some axn
          axs := axs.push axn
        if axMap.contains dn then
          deferred := deferred.push ⟨"forgedExportedAxioms", dn, modName,
            s!"duplicate exportedAxiomsExt entry for {dn}"⟩
        axMap := axMap.insert dn axs
    else if extName == metaExtName then
      for itemPtr in elems do
        let (mn, _) ← binValidateName visParts itemPtr
        rawMeta := rawMeta.push mn
    else if extName == `Lean.aliasExtension then
      for itemPtr in elems do
        let (ib, _, io) ← MonadExcept.ofExcept (binResolvePtr visParts itemPtr)
        let (irc, ics, ioth, itag) := binReadObjHdr ib io
        if irc == 0 && itag == 0 && ioth == 2 && ics == 24 && io + 24 <= ib.size then
          let (an, _) ← binValidateName visParts (binFld ib io 0)
          let (tn, _) ← binValidateName visParts (binFld ib io 1)
          rawAliases := rawAliases.push (an, tn)
        else
          throw ("malformedOleanRegion", s!"malformed Lean.aliasExtension entry at offset {io}")
    else if extName == `Lean.Meta.defaultInstanceExtension then
      for itemPtr in elems do
        let (ib, _, io) ← MonadExcept.ofExcept (binResolvePtr visParts itemPtr)
        let (irc, ics, ioth, itag) := binReadObjHdr ib io
        if irc == 0 && itag == 0 && ioth == 3 && ics == 32 && io + 32 <= ib.size then
          let (cls, _) ← binValidateName visParts (binFld ib io 0)
          let (inst, _) ← binValidateName visParts (binFld ib io 1)
          let _ ← binDecodeNatInfo visParts (binFld ib io 2)
          rawDefaultInstances := rawDefaultInstances.push (cls, inst)
        else
          throw ("malformedOleanRegion",
            s!"malformed Lean.Meta.defaultInstanceExtension entry at offset {io}")
    else if extName == `Lean.Meta.instanceExtension then
      for itemPtr in elems do
        let entPtr ← binUnwrapScopedEntry visParts itemPtr
        let (eb, _, eo) ← MonadExcept.ofExcept (binResolvePtr visParts entPtr)
        let (erc, ecs, eoth, etag) := binReadObjHdr eb eo
        unless erc == 0 && etag == 0 && eoth == 5 && ecs >= 49 && eo + ecs <= eb.size do
          throw ("malformedOleanRegion",
            s!"malformed Lean.Meta.instanceExtension entry at offset {eo}")
        let valConsts ← binCollectExprConsts visParts (binFld eb eo 1)
        rawInstanceTargets := rawInstanceTargets ++ valConsts
        let gnPtr := binFld eb eo 3
        if gnPtr != 1 then
          let (gb, _, go) ← MonadExcept.ofExcept (binResolvePtr visParts gnPtr)
          let (grc, gcs, goth, gtag) := binReadObjHdr gb go
          unless grc == 0 && gtag == 1 && goth == 1 && gcs == 16 && go + 16 <= gb.size do
            throw ("malformedOleanRegion",
              s!"malformed InstanceEntry.globalName? at offset {go}")
          let (gn, _) ← binValidateName visParts (binFld gb go 0)
          rawInstanceTargets := rawInstanceTargets.push gn
    else if extName == `Lean.Meta.simpExtension then
      for itemPtr in elems do
        let entPtr ← binUnwrapScopedEntry visParts itemPtr
        let (eb, _, eo) ← MonadExcept.ofExcept (binResolvePtr visParts entPtr)
        let (erc, ecs, eoth, etag) := binReadObjHdr eb eo
        unless erc == 0 do
          throw ("malformedOleanRegion", s!"non-zero rc on SimpEntry at offset {eo}")
        if etag == 0 && eoth == 1 && ecs == 16 && eo + 16 <= eb.size then
          let (tb, _, to) ← MonadExcept.ofExcept (binResolvePtr visParts (binFld eb eo 0))
          let (trc, tcs, toth, ttag) := binReadObjHdr tb to
          unless trc == 0 && ttag == 0 && toth == 5 && tcs >= 52 && to + tcs <= tb.size do
            throw ("malformedOleanRegion", s!"malformed SimpTheorem at offset {to}")
          let proofConsts ← binCollectExprConsts visParts (binFld tb to 2)
          rawSimpTargets := rawSimpTargets ++ proofConsts
          let (ob, _, oo) ← MonadExcept.ofExcept (binResolvePtr visParts (binFld tb to 4))
          let (orc, ocs, ooth, otag) := binReadObjHdr ob oo
          unless orc == 0 do
            throw ("malformedOleanRegion", s!"non-zero rc on SimpTheorem.origin at offset {oo}")
          if otag == 0 then
            unless ooth == 1 && ocs >= 18 && oo + ocs <= ob.size do
              throw ("malformedOleanRegion", s!"malformed Origin.decl at offset {oo}")
            let (dn, _) ← binValidateName visParts (binFld ob oo 0)
            rawSimpTargets := rawSimpTargets.push dn
          else unless otag == 1 || otag == 2 || otag == 3 do
            throw ("malformedOleanRegion", s!"malformed SimpTheorem.origin tag={otag} at offset {oo}")
        else if etag == 1 && eoth == 1 && ecs == 16 && eo + 16 <= eb.size then
          let (dn, _) ← binValidateName visParts (binFld eb eo 0)
          rawSimpTargets := rawSimpTargets.push dn
        else if etag == 2 && eoth == 2 && ecs == 24 && eo + 24 <= eb.size then
          let (dn, _) ← binValidateName visParts (binFld eb eo 0)
          rawSimpTargets := rawSimpTargets.push dn
          for tp in ← binDecodeArrayPtrs visParts (binFld eb eo 1) do
            let (tn, _) ← binValidateName visParts tp
            rawSimpTargets := rawSimpTargets.push tn
        else
          throw ("malformedOleanRegion", s!"malformed Lean.Meta.simpExtension entry at offset {eo}")
    else if extName == `Lean.exportAttr then
      for itemPtr in elems do
        let (ib, _, io) ← MonadExcept.ofExcept (binResolvePtr visParts itemPtr)
        let (irc, ics, ioth, itag) := binReadObjHdr ib io
        if irc == 0 && itag == 0 && ioth == 2 && ics == 24 && io + 24 <= ib.size then
          let (dn, _) ← binValidateName visParts (binFld ib io 0)
          let (sym, _) ← binValidateName visParts (binFld ib io 1)
          rawExports := rawExports.push (dn, sym)
        else
          throw ("malformedOleanRegion", s!"malformed Lean.exportAttr entry at offset {io}")
  return {
    constNames, extraNames, hasAxExt, axMap, rawExports, deferred, rawMeta, nonEmptyExts,
    rawAliases, rawDefaultInstances, rawInstanceTargets, rawSimpTargets }

/-- Pure binary validator for an `.olean*` + `.ir*` chain (public entry point for production
auditing and direct unit/adversarial testing without `importModules`). -/
public def validateOleanBinaryChain (modName : Name) (oleanBytes irBytes : Array ByteArray)
    (allowCanonicalQuot : Bool := false) : Except Violation BinModuleMeta := do
  let mut binMeta : BinModuleMeta := {}
  let mut olLayers : Array OleanLayer := #[]
  let mut olDagSt : BinDagState := {}
  for h : idx in [0:oleanBytes.size] do
    let layer ← match validateOleanBytes oleanBytes[idx] olLayers #[] true with
      | .ok l => pure l
      | .error (tag, msg) => throw { tag, decl := modName, module := modName, detail := msg }
    let visParts := olLayers.push layer
    match (binValidateModuleDataPart modName visParts layer allowCanonicalQuot).run olDagSt with
    | .error (tag, msg) => throw { tag, decl := modName, module := modName, detail := msg }
    | .ok (pm, st') =>
      olDagSt := st'
      if idx == 0 then
        binMeta := { binMeta with part0ConstNames := pm.constNames.foldl (·.insert ·) {} }
      binMeta := { binMeta with
        allPartConstNames := pm.constNames.foldl (·.insert ·) binMeta.allPartConstNames
        oleanExtraConstNames := binMeta.oleanExtraConstNames.push pm.extraNames
        oleanExportedAxioms := binMeta.oleanExportedAxioms.push (pm.hasAxExt, pm.axMap)
        rawExportAttrDecls := binMeta.rawExportAttrDecls ++ pm.rawExports
        deferredViolations := binMeta.deferredViolations ++ pm.deferred
        metaTaggedNames := binMeta.metaTaggedNames ++ pm.rawMeta
        nonEmptyExtKeys := binMeta.nonEmptyExtKeys ++ pm.nonEmptyExts
        rawAliasEntries := binMeta.rawAliasEntries ++ pm.rawAliases
        rawDefaultInstanceEntries := binMeta.rawDefaultInstanceEntries ++ pm.rawDefaultInstances
        rawInstanceTargets := binMeta.rawInstanceTargets ++ pm.rawInstanceTargets
        rawSimpTargets := binMeta.rawSimpTargets ++ pm.rawSimpTargets }
    olLayers := visParts
  let mut irLayers : Array OleanLayer := #[]
  let mut irDagSt : BinDagState := {}
  for h : idx in [0:irBytes.size] do
    let layer ← match validateOleanBytes irBytes[idx] irLayers olLayers true with
      | .ok l => pure l
      | .error (tag, msg) => throw { tag, decl := modName, module := modName, detail := msg }
    let visParts := irLayers.push layer
    match (binValidateModuleDataPart modName visParts layer false).run irDagSt with
    | .error (tag, msg) => throw { tag, decl := modName, module := modName, detail := msg }
    | .ok (pm, st') =>
      binMeta := { binMeta with
        metaTaggedNames := binMeta.metaTaggedNames ++ pm.rawMeta
        nonEmptyExtKeys := binMeta.nonEmptyExtKeys ++ pm.nonEmptyExts
        rawAliasEntries := binMeta.rawAliasEntries ++ pm.rawAliases
        rawDefaultInstanceEntries := binMeta.rawDefaultInstanceEntries ++ pm.rawDefaultInstances
        rawInstanceTargets := binMeta.rawInstanceTargets ++ pm.rawInstanceTargets
        rawSimpTargets := binMeta.rawSimpTargets ++ pm.rawSimpTargets }
      unless pm.constNames.isEmpty do
        throw { tag := "forgedIrDecl", decl := modName, module := modName,
                detail := s!"IR artifact part carries {pm.constNames.size} unexpected kernel constant(s)" }
      irDagSt := st'
      binMeta := { binMeta with
        irExtraConstNames := binMeta.irExtraConstNames.push pm.extraNames
        irExportedAxioms := binMeta.irExportedAxioms.push (pm.hasAxExt, pm.axMap)
        rawExportAttrDecls := binMeta.rawExportAttrDecls ++ pm.rawExports
        deferredViolations := binMeta.deferredViolations ++ pm.deferred }
    irLayers := visParts
  return binMeta

def reportBinaryError (m : Name) (p : System.FilePath) (tag msg : String) : AuditM Unit := do
  report "oleanBinaryInvalid" m m s!"{p}: {msg}"
  if tag != "oleanBinaryInvalid" then
    report tag m m s!"{p}: {msg}"
  if tag == "constNameAliasMismatch" then
    report "inventoryMismatch" m m s!"{p}: {msg}"

def validateOleanParts (m : Name) (oleanParts : Array System.FilePath) (disjoint : Array OleanLayer := #[])
    (deep : Bool := true) (typed : Bool := false) (allowCanonicalQuot : Bool := false)
    (isIRGroup : Bool := false) (meta0 : BinModuleMeta := {}) :
    AuditM (Array OleanLayer × BinModuleMeta) := do
  let mut parents : Array OleanLayer := #[]
  let mut dagSt : BinDagState := {}
  let mut binMeta := meta0
  for h : idx in [0:oleanParts.size] do
    let p := oleanParts[idx]
    let some sz ← (show IO (Option Nat) from do try pure (some (← p.metadata).byteSize.toNat) catch _ => pure none)
      | report "oleanBinaryInvalid" m m s!"cannot stat {p}"; return (parents, binMeta)
    unless sz >= 96 && sz <= 256 * 1024 * 1024 do
      report "oleanBinaryInvalid" m m s!"{p} byte size {sz} outside [96, 256 MiB]"; return (parents, binMeta)
    let some bytes ← (show IO (Option ByteArray) from do try pure (some (← IO.FS.readBinFile p)) catch _ => pure none)
      | report "oleanBinaryInvalid" m m s!"cannot read {p}"; return (parents, binMeta)
    match validateOleanBytes bytes parents disjoint deep with
    | .error (tag, e) =>
      reportBinaryError m p tag e
      return (parents, binMeta)
    | .ok layer =>
      let visParts := parents.push layer
      if deep && typed then
        match (binValidateModuleDataPart m visParts layer allowCanonicalQuot).run dagSt with
        | .error (tag, e) =>
          reportBinaryError m p tag e
          return (parents, binMeta)
        | .ok (pm, st') =>
          dagSt := st'
          binMeta := { binMeta with
            metaTaggedNames := binMeta.metaTaggedNames ++ pm.rawMeta
            nonEmptyExtKeys := binMeta.nonEmptyExtKeys ++ pm.nonEmptyExts
            rawAliasEntries := binMeta.rawAliasEntries ++ pm.rawAliases
            rawDefaultInstanceEntries := binMeta.rawDefaultInstanceEntries ++ pm.rawDefaultInstances
            rawInstanceTargets := binMeta.rawInstanceTargets ++ pm.rawInstanceTargets
            rawSimpTargets := binMeta.rawSimpTargets ++ pm.rawSimpTargets }
          if !isIRGroup then
            if idx == 0 then
              binMeta := { binMeta with part0ConstNames := pm.constNames.foldl (·.insert ·) {} }
            binMeta := { binMeta with
              allPartConstNames := pm.constNames.foldl (·.insert ·) binMeta.allPartConstNames
              oleanExtraConstNames := binMeta.oleanExtraConstNames.push pm.extraNames
              oleanExportedAxioms := binMeta.oleanExportedAxioms.push (pm.hasAxExt, pm.axMap)
              rawExportAttrDecls := binMeta.rawExportAttrDecls ++ pm.rawExports
              deferredViolations := binMeta.deferredViolations ++ pm.deferred }
          else
            unless pm.constNames.isEmpty do
              reportBinaryError m p "forgedIrDecl" s!"IR artifact part carries {pm.constNames.size} unexpected kernel constant(s)"
            binMeta := { binMeta with
              irExtraConstNames := binMeta.irExtraConstNames.push pm.extraNames
              irExportedAxioms := binMeta.irExportedAxioms.push (pm.hasAxExt, pm.axMap)
              rawExportAttrDecls := binMeta.rawExportAttrDecls ++ pm.rawExports
              deferredViolations := binMeta.deferredViolations ++ pm.deferred }
      parents := visParts
      modify fun s => { s with oleanFilesValidated := s.oleanFilesValidated + 1 }
  return (parents, binMeta)

/-- Canonical-path check of one artifact part: the path must be absolute, must be a regular file
whose `realPath` is the path itself, and its directory must canonicalize to itself. -/
def checkCanonicalPart (m : Name) (expected : System.FilePath) : AuditM Bool := do
  let pathStr := expected.toString
  unless expected.isAbsolute do
    report "moduleProvenanceSpoofed" m m s!"artifact path is not absolute: {pathStr}"
    return false
  let kind ← (show IO (Option IO.FS.FileType) from do
      try
        let md ← expected.symlinkMetadata
        pure (some md.type)
      catch _ => pure none)
  if kind == some .symlink then
    let real ← realPathOrEmpty expected
    report "moduleProvenanceSpoofed" m m s!"artifact part {pathStr} is a symlink and resolves to {real}"
    return false
  unless kind == some .file do
    report "missingPrivateArtifact" m m s!"missing or non-regular artifact part {pathStr}"
    return false
  let real ← realPathOrEmpty expected
  unless real == expected do
    report "moduleProvenanceSpoofed" m m s!"artifact part {pathStr} resolves to {real}"
    return false
  let some dir := expected.parent
    | report "moduleProvenanceSpoofed" m m s!"artifact part {pathStr} has no directory"; return false
  let realDir ← realPathOrEmpty dir
  unless realDir == dir do
    report "moduleProvenanceSpoofed" m m s!"artifact directory {dir} resolves to {realDir}"
    return false
  return true

/-- Verify the companion parts that `importModules` read for module `m`.
`isModuleFile` is the module-system flag of the loaded data. Module-system files need all three
`.olean` parts and, because their compiled code lives only there, both IR parts; a non-module
file is exactly one `.olean` whose compiled code is stored in the `.olean` itself. -/
def checkModuleParts (m : Name) (base : System.FilePath) (oleanParts irParts : Array System.FilePath)
    (isModuleFile : Bool) : AuditM Nat := do
  let expectedOlean :=
    if isModuleFile then #["olean", "olean.server", "olean.private"] else #["olean"]
  let mut checked := 0
  unless oleanParts.size == expectedOlean.size do
    report "missingPrivateArtifact" m m
      s!"expected olean parts {expectedOlean} for {if isModuleFile then "module" else "non-module"} file, got {oleanParts.size}"
    return checked
  for p in oleanParts, ext in expectedOlean do
    let expected : System.FilePath := ⟨base.toString ++ "." ++ ext⟩
    unless p == expected do
      report "moduleProvenanceSpoofed" m m s!"artifact part {p} is not the canonical {expected}"
      return checked
    if ← checkCanonicalPart m expected then checked := checked + 1
  if isModuleFile then
    unless irParts.size == 2 do
      report "missingPrivateArtifact" m m "module-system file without both .ir.sig and .ir"
      return checked
  else
    unless irParts.isEmpty || irParts.size == 2 do
      report "missingPrivateArtifact" m m "incomplete IR companion parts"
      return checked
  for p in irParts, ext in #["ir.sig", "ir"] do
    let expected : System.FilePath := ⟨base.toString ++ "." ++ ext⟩
    unless p == expected do
      report "moduleProvenanceSpoofed" m m s!"IR part {p} is not the canonical {expected}"
      return checked
    if ← checkCanonicalPart m expected then checked := checked + 1
  return checked

def entryExistsOnDisk (p : System.FilePath) : IO Bool := do
  try
    let _ ← p.symlinkMetadata
    pure true
  catch _ => pure false

/-- Existing-part list for a toolchain module resolved through the pinned library directory. -/
def sysrootParts (libDir : System.FilePath) (m : Name) : IO (Array System.FilePath × Array System.FilePath) := do
  let some rel := safeModRelPath? m
    | fail s!"[unsafeModRelPath] toolchain module {m} has no well-formed artifact path"
  let base := libDir / rel
  let mut olean := #[]
  for ext in #["olean", "olean.server", "olean.private"] do
    let p : System.FilePath := ⟨base.toString ++ "." ++ ext⟩
    if ← entryExistsOnDisk p then olean := olean.push p
  let mut ir := #[]
  for ext in #["ir.sig", "ir"] do
    let p : System.FilePath := ⟨base.toString ++ "." ++ ext⟩
    if ← entryExistsOnDisk p then ir := ir.push p
  return (olean, ir)

def checkNoToolchainShadow (m : Name) (artRoot : System.FilePath) : AuditM Unit := do
  let symType (p : System.FilePath) : IO (Option IO.FS.FileType) := do try pure (some (← p.symlinkMetadata).type) catch _ => pure none
  for r in #["Init", "Std", "Lean"] do
    for ext in partNames do
      let f := artRoot / (r ++ "." ++ ext)
      if ← entryExistsOnDisk f then report "moduleProvenanceSpoofed" m m s!"artifact root shadows toolchain file {f}"
    let sub := artRoot / r
    match ← symType sub with
    | some .symlink => report "moduleProvenanceSpoofed" m m s!"artifact root has symlinked toolchain dir {sub}"
    | some .dir =>
      let mut pending : List System.FilePath := [sub]; let mut done := false
      for _ in [0:4096] do
        match pending with
        | [] => done := true; break
        | d :: rest =>
          pending := rest
          for e in ← (show IO (Array IO.FS.DirEntry) from do try d.readDir catch _ => pure #[]) do
            match ← symType e.path with
            | some .symlink => report "moduleProvenanceSpoofed" m m s!"symlink under shadowed toolchain dir {e.path}"
            | some .dir => pending := e.path :: pending
            | some _ => if partNames.any (fun ext => e.fileName.endsWith ("." ++ ext)) then report "moduleProvenanceSpoofed" m m s!"artifact root shadows toolchain artifact {e.path}"
            | none => pure ()
      unless done do report "auditFuelExhausted" m m s!"shadow scan under {sub} exhausted its fuel"
    | _ => pure ()

/-- Pre-`importModules` artifact checks (shape, canonical paths, binary bounds, typed DAG validation,
shadowing, foundation). Returns `(partsChecked, binMetaMap)` where `binMetaMap` holds the raw
binary `exportedAxiomsExt` claims, `part0ConstNames`, `extraConstNames`, and `exportAttr` records
for each audited artifact module. -/
def preloadArtifactChecks (req : Request) (sysMods : Array Name) :
    AuditM (Nat × Std.HashMap Name BinModuleMeta) := do
  let libDir := req.sysroot / "lib" / "lean"
  for br in req.approvedBuildRoots do
    let notDir ← (show IO Bool from do try pure ((← br.symlinkMetadata).type != .dir) catch _ => pure true)
    if notDir || (← realPathOrEmpty br) != br then
      report "moduleProvenanceSpoofed" .anonymous .anonymous s!"approvedBuildRoots entry {br} is not a canonical directory"
  let mut checked := 0; let mut seen : NameSet := {}; let mut checkedRoots : Std.HashSet String := {}
  let mut binMetaMap : Std.HashMap Name BinModuleMeta := {}
  for (m, olean, ir) in req.artifacts do
    if seen.contains m then report "moduleProvenanceSpoofed" m m "duplicate artifact entry"; continue
    seen := seen.insert m
    let isTool := isToolchainName req.toolchainRoots m
    if isTool && !req.foundation.contains m then report "moduleProvenanceSpoofed" m m "toolchain-named module supplied as an untrusted artifact"; continue
    let some first := olean[0]? | report "missingPrivateArtifact" m m "no .olean part"; continue
    let some rel := safeModRelPath? m
      | report "unsafeModRelPath" m m "artifact module name has no well-formed artifact path"; continue
    let firstStr := first.toString; let relSuffix := "/" ++ rel ++ ".olean"
    unless firstStr.endsWith relSuffix do report "moduleProvenanceSpoofed" m m s!"artifact {firstStr} does not match the module name"; continue
    let base : String := (firstStr.dropEnd 6).toString
    let oleanExts : Array String := if olean.size == 3 then #["olean", "olean.server", "olean.private"] else if olean.size == 1 then #["olean"] else #[]
    if oleanExts.isEmpty then report "missingPrivateArtifact" m m s!"expected .olean or .olean/.olean.server/.olean.private, got {olean.size} parts"; continue
    unless ir.size == 0 || ir.size == 2 do report "missingPrivateArtifact" m m "incomplete IR companion parts (.ir.sig and .ir go together)"; continue
    let mut shapeOk := true
    for p in olean, ext in oleanExts do unless p.toString == base ++ "." ++ ext do shapeOk := false
    for p in ir, ext in #["ir.sig", "ir"] do unless p.toString == base ++ "." ++ ext do shapeOk := false
    unless shapeOk do report "moduleProvenanceSpoofed" m m "artifact parts are not the canonical companions of one base path"; continue
    let mut allCanon := true
    for p in olean ++ ir do if ← checkCanonicalPart m p then checked := checked + 1 else allCanon := false
    for ext in partNames do
      let p : System.FilePath := ⟨base ++ "." ++ ext⟩
      if !(olean ++ ir).contains p && (← entryExistsOnDisk p) then
        report "missingPrivateArtifact" m m s!"companion part {p} exists but was omitted from the artifacts"
    if allCanon then
      -- `.ir.sig`/`.ir` are compacted regions in the same format and must stay disjoint from `.olean*`.
      let allowQuot := isTool && m == `Init.Prelude
      let (olLayers, meta1) ← validateOleanParts m olean #[] true true allowQuot false {}
      let (_, meta2) ← validateOleanParts m ir olLayers true true false true meta1
      binMetaMap := binMetaMap.insert m meta2
      if !isTool then
        let rootStr := (firstStr.dropEnd relSuffix.length).toString
        let artRoot : System.FilePath := ⟨if rootStr.isEmpty then "/" else rootStr⟩
        unless (← realPathOrEmpty artRoot) == artRoot do
          report "moduleProvenanceSpoofed" m m s!"artifact root {artRoot} is not canonical"
        unless checkedRoots.contains artRoot.toString do
          checkedRoots := checkedRoots.insert artRoot.toString; checkNoToolchainShadow m artRoot
        if !req.approvedBuildRoots.isEmpty then
          for p in olean ++ ir do
            unless req.approvedBuildRoots.any (pathWithinRoot · p) do
              report "moduleProvenanceSpoofed" m m s!"artifact part {p} escapes approvedBuildRoots"
    if isTool && allCanon then
      let (sysOlean, sysIR) ← sysrootParts libDir m
      if olean.size != sysOlean.size || ir.size != sysIR.size then
        report "moduleProvenanceSpoofed" m m "foundation artifact part set differs from pinned sysroot"
      else
        for (stagedP, sysP) in (olean.zip sysOlean) ++ (ir.zip sysIR) do
          if ← checkCanonicalPart m sysP then
            let sameBytes ← (show IO Bool from do try pure ((← IO.FS.readBinFile stagedP) == (← IO.FS.readBinFile sysP)) catch _ => pure false)
            unless sameBytes do report "moduleProvenanceSpoofed" m m s!"foundation artifact {stagedP} bytes differ from pinned sysroot {sysP}"
  for sm in sysMods do
    let (sysOlean, sysIR) ← sysrootParts libDir sm
    if sysOlean.isEmpty then report "missingPrivateArtifact" sm sm "sysroot module has no .olean parts"
    else
      let mut okAll := true
      for sp in sysOlean ++ sysIR do unless (← checkCanonicalPart sm sp) && pathWithinRoot libDir sp do okAll := false
      if okAll then
        let (olLayers, _) ← validateOleanParts sm sysOlean #[] false false true false {}
        let _ ← validateOleanParts sm sysIR olLayers false false true true {}
  return (checked, binMetaMap)

/-! ## Environment -/

structure Loaded where
  env : Environment
  req : Request
  libDir : System.FilePath
  artMap : Std.HashMap Name (Array System.FilePath × Array System.FilePath)
  modIdx : Std.HashMap Name Nat
  toolchainProv : Std.HashSet Name
  nonToolchain : Array Name
  /-- `false` when a declaration of an audited module can reach a kernel-native evaluator: the
  audit then performs no kernel or `MetaM` evaluation at all (see `reachesNativeEvaluator`). -/
  dynamicOk : Bool := true

def loadEnvironment (req : Request) (roots : Array Name) : IO Environment := do
  -- The search path is exactly the pinned toolchain library; `LEAN_PATH` is ignored so that an
  -- inherited environment variable cannot add a directory that shadows a toolchain module.
  let libDir := req.sysroot / "lib" / "lean"
  searchPathRef.set [libDir]
  let mut arts : NameMap ImportArtifacts := {}
  for (m, olean, ir) in req.artifacts do
    if (arts.find? m).isSome then fail s!"duplicate artifact module {m}"
    arts := arts.insert m (.ofArrays #[olean, ir])
  let env ← try
      importModules (roots.map fun n => { module := n }) {} (trustLevel := 0) (plugins := #[])
        (loadExts := false) (level := .private) (arts := arts)
    catch e => fail s!"[environmentLoadFailed] importModules failed: {e}"
  unless env.header.modules.size == env.header.moduleData.size do
    fail "[environmentLoadFailed] module/data array alignment failure"
  if env.header.isModule then
    fail "[environmentLoadFailed] refusing an exported-level (module-system) environment"
  return env.setExporting false

/-- Every module the pinned toolchain ships under the admitted toolchain roots, found by a bounded
walk of `<sysroot>/lib/lean/<root>`. -/
def listToolchainModules (libDir : System.FilePath) (roots : Array Name) : IO (Array Name) := do
  let mut result : Array Name := #[]
  let mut pending : List (System.FilePath × Name) := []
  for r in roots do
    let some rs := safeModRelPath? r
      | fail s!"[unsafeModRelPath] invalid toolchain root {r}"
    let rootOlean := libDir / (rs ++ ".olean")
    if ← entryExistsOnDisk rootOlean then
      let md ← rootOlean.symlinkMetadata
      if md.type == .symlink then
        fail s!"[moduleProvenanceSpoofed] symlink inside toolchain library: {rootOlean}"
      if md.type == .file then
        result := result.push r
    let rootDir := libDir / rs
    if ← entryExistsOnDisk rootDir then
      let md ← rootDir.symlinkMetadata
      if md.type == .symlink then
        fail s!"[moduleProvenanceSpoofed] symlink inside toolchain library: {rootDir}"
      if md.type == .dir then
        pending := (rootDir, r) :: pending
  let mut done := false
  for _ in [0:100000] do
    match pending with
    | [] => done := true; break
    | (dir, pre) :: rest =>
      pending := rest
      unless ← dir.isDir do continue
      for entry in ← dir.readDir do
        let md ← entry.path.symlinkMetadata
        if md.type == .symlink then
          fail s!"[moduleProvenanceSpoofed] symlink inside toolchain library: {entry.path}"
        if md.type == .dir then
          unless identSegmentOk entry.fileName false do
            fail s!"[malformedModuleName] toolchain library directory {entry.path} is not a well-formed module component"
          pending := (entry.path, pre.str entry.fileName) :: pending
        else if entry.fileName.endsWith ".olean" then
          let stem := (entry.fileName.dropEnd 6).toString
          unless identSegmentOk stem false do
            fail s!"[malformedModuleName] toolchain library artifact {entry.path} is not a well-formed module component"
          result := result.push (pre.str stem)
  unless done do operational "toolchain module walk exhausted its fuel"
  return result

/-- Names of every constant (and IR-only helper) the pinned toolchain declares under the admitted
toolchain roots, whether or not the audited modules import the declaring module. The code generator
special-cases many of these by name alone (`ConstantFold.builtinFolders`, `builtinRuntimeTypes`,
`ToLCNF.visitApp`, `ExtractClosed`, `SimpleGroundExpr`, `ToImpureType`, ...), so a non-toolchain
module that declares one of them, while not importing the toolchain module that owns it, gets
compiler semantics that its kernel definition does not have. -/
def toolchainNameInventory (req : Request) (mods : Array Name) : IO (Std.HashSet Name) := do
  let libDir := req.sysroot / "lib" / "lean"
  searchPathRef.set [libDir]
  if mods.isEmpty then fail "[environmentLoadFailed] the pinned toolchain ships no modules"
  let env ← try
      importModules (mods.map fun n => { module := n }) {} (trustLevel := 0) (plugins := #[])
        (loadExts := false) (level := .exported)
    catch e => fail s!"[environmentLoadFailed] cannot load the toolchain name inventory: {e}"
  let mut names : Std.HashSet Name := {}
  for data in env.header.moduleData do
    for n in data.constNames do names := names.insert n
    for n in data.extraConstNames do names := names.insert n
  return names

def origin? (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  let m ← env.header.modules[idx.toNat]?
  return m.module

/-! ## Expression edges -/

def literalEdges (e : Expr) (acc : NameSet) : NameSet :=
  let acc := if (e.find? fun | .lit (.natVal _) => true | _ => false).isSome then acc.insert `Nat else acc
  if (e.find? fun | .lit (.strVal _) => true | _ => false).isSome then acc.insert `String else acc

def exprEdges (e : Expr) (acc : NameSet) : NameSet :=
  literalEdges e (e.getUsedConstants.foldl (·.insert ·) acc)

def isClosedExpr (e : Expr) : Bool := !(e.hasFVar || e.hasMVar || e.hasLooseBVars || e.hasLevelMVar)

/-- All constants a stored declaration mentions: type, value (including opaque and theorem
bodies), mutual blocks, constructors, parent inductive, recursor rules, quotient primitives,
literal types. Every `ConstantInfo` constructor is matched explicitly (no wildcard). -/
def declEdges (ci : ConstantInfo) : NameSet := Id.run do
  let mut acc := exprEdges ci.type {}
  if let some v := ci.value? (allowOpaque := true) then acc := exprEdges v acc
  match ci with
  | .axiomInfo _ => pure ()
  | .defnInfo v => acc := v.all.foldl (·.insert ·) acc
  | .thmInfo v => acc := v.all.foldl (·.insert ·) acc
  | .opaqueInfo v => acc := v.all.foldl (·.insert ·) acc
  | .quotInfo qv =>
    acc := exprEdges qv.type acc
    match qv.kind with
    | .type => pure ()
    | .ctor => acc := acc.insert ``Quot
    | .lift => acc := (acc.insert ``Quot).insert ``Eq
    | .ind  => acc := (acc.insert ``Quot).insert ``Quot.mk
  | .inductInfo v => acc := (v.all ++ v.ctors).foldl (·.insert ·) acc
  | .ctorInfo v => acc := acc.insert v.induct
  | .recInfo v =>
    acc := v.all.foldl (·.insert ·) acc
    for r in v.rules do
      acc := exprEdges r.rhs (acc.insert r.ctor)
  return acc

def declIsClosed (ci : ConstantInfo) : Bool :=
  isClosedExpr ci.type && (ci.value? (allowOpaque := true)).all isClosedExpr &&
  (match ci with
   | .recInfo v => v.rules.all (isClosedExpr ·.rhs)
   | .quotInfo qv => isCanonicalQuotVal qv
   | .axiomInfo _ | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .inductInfo _ | .ctorInfo _ => true)

def kindOf (ci : ConstantInfo) : String :=
  match ci with
  | .axiomInfo _ => "axiom" | .defnInfo _ => "definition" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quotient" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

/-! ## In-Memory Defense-in-Depth Validators (`StrictExprKey`, V-M2, V-U3, V-F4) -/

/-- Shallow O(1) discriminator hash for `MData` so distinct metadata nodes do not collide on
`Expr.data.hash` (which ignores `MData`). -/
def mdataShallowHash (m : MData) : UInt64 :=
  m.entries.foldl (init := 29) fun acc (k, dv) =>
    let dvTag : UInt64 := match dv with
      | .ofString s => mixHash 1 (s.length.toUInt64)
      | .ofBool b => if b then 2 else 3
      | .ofName n => mixHash 4 n.hash
      | .ofNat n => mixHash 5 n.toUInt64
      | .ofInt i => mixHash 6 i.natAbs.toUInt64
      | .ofSyntax _ => 7
    mixHash acc (mixHash k.hash dvTag)

@[inline] def withPtrEqP {α : Type u} (a b : α) (f : Unit → { r : Bool // a = b → r = true }) :
    { r : Bool // a = b → r = true } :=
  ⟨withPtrEq a b (fun _ => (f ()).1) (fun h => (f ()).2 h), by
    intro h; simp [withPtrEq, (f ()).2 h]⟩

@[inline] def strictU64Eq (x y : UInt64) : Bool := x == y
theorem strictU64Eq_refl (x : UInt64) : strictU64Eq x x = true := by simp [strictU64Eq]

/-- Deep-metadata-exact `String` equality (`O(1)` on shared heap pointers; verifies `m_length` as
well as UTF-8 bytes on distinct allocations so forged `m_length` cannot alias an honest string). -/
@[inline] def strictStringDeepEq (a b : String) : Bool :=
  withPtrEq a b (fun _ => a == b && a.length == b.length) (by intro h; subst h; simp)

theorem strictStringDeepEq_refl (s : String) : strictStringDeepEq s s = true := by
  simp [strictStringDeepEq, withPtrEq]

/-- Deep-metadata-exact `Name` equality (`O(1)` on shared pointers; checks every cached `Name.hash`
and `String.m_length` on distinct allocations). -/
def strictNameDeepEqP (a b : Name) : { r : Bool // a = b → r = true } :=
  withPtrEqP a b fun _ =>
    if hhash : !strictU64Eq a.hash b.hash then
      ⟨false, by intro h; subst h; rw [strictU64Eq_refl] at hhash; cases hhash⟩
    else match a, b with
      | .anonymous, .anonymous => ⟨true, fun _ => rfl⟩
      | .str p1 s1, .str p2 s2 =>
        if hs : strictStringDeepEq s1 s2 then
          let rp := strictNameDeepEqP p1 p2
          ⟨rp.1, by intro h; cases h; exact rp.2 rfl⟩
        else ⟨false, by intro h; cases h; simp [strictStringDeepEq_refl] at hs⟩
      | .num p1 v1, .num p2 v2 =>
        if hv : v1 == v2 then
          let rp := strictNameDeepEqP p1 p2
          ⟨rp.1, by intro h; cases h; exact rp.2 rfl⟩
        else ⟨false, by intro h; cases h; simp at hv⟩
      | .anonymous, .str _ _ | .anonymous, .num _ _
      | .str _ _, .anonymous | .str _ _, .num _ _
      | .num _ _, .anonymous | .num _ _, .str _ _ =>
        ⟨false, by intro h; cases h⟩
termination_by sizeOf a

@[inline] def strictNameDeepEq (a b : Name) : Bool := (strictNameDeepEqP a b).1

/-- `Expr` memo key whose `BEq` compares the full 64-bit top-level `Expr.Data` AND binder-exact
`Expr.equal` (names, levels, literals, binder infos compared exactly), and whose `Hashable` mixes the
full data with shallow structural discriminators.

Child cached bits that `Expr.equal` ignores (`Expr.Data` upper bits, `Level.Data`, `Name.hash`,
`String.m_length`, `MData.ofSyntax` `SourceInfo`) are verified for every distinct reachable heap
object by the pointer-linear `exprIntegrityScan` pass whenever any memo hit occurs in
`validateExprInMemoryCore` (after the strictly fuel-charged pass succeeds, so fuel cannot be
escaped and non-DAG trees pay zero second-pass overhead). -/
public structure StrictExprKey where
  expr : Expr

instance : BEq StrictExprKey where
  beq a b :=
    let da : UInt64 := a.expr.data
    let db : UInt64 := b.expr.data
    da == db && Expr.equal a.expr b.expr

instance : Hashable StrictExprKey where
  hash k :=
    let d : UInt64 := k.expr.data
    let extra : UInt64 := match k.expr with
      | .bvar _ => 1
      | .fvar fv => mixHash 2 fv.name.hash
      | .mvar mv => mixHash 3 mv.name.hash
      | .sort _ => 4
      | .const c _ => mixHash 5 c.hash
      | .app _ _ => 6
      | .lam bn _ _ bi => mixHash 7 (mixHash bn.hash bi.hash)
      | .forallE bn _ _ bi => mixHash 8 (mixHash bn.hash bi.hash)
      | .letE bn _ _ _ nd => mixHash 9 (mixHash bn.hash (if nd then 11 else 13))
      | .lit _ => 10
      | .mdata m _ => mixHash 11 (mdataShallowHash m)
      | .proj s i _ => mixHash 12 (mixHash s.hash i.toUInt64)
    mixHash d extra

/-- Validate a `Name` in memory against a shared `fuel` budget and `nameComponentsCap`: recompute
exact `Name.hash`, validate strict RFC 3629 UTF-8 on every `.str` component (charging 1 unit per
component plus 1 unit per started 64-byte string block), optionally reject `_kernel_fresh`
components, and return `(recomputedHash, remainingFuel)`. -/
public def validateNameInMemoryCore (n : Name) (checkFresh : Bool := false)
    (fuel : Nat := 65536) : Except Violation (UInt64 × Nat) := do
  let exhausted : Violation := { tag := "auditFuelExhausted", decl := n, module := .anonymous,
                                 detail := "in-memory Name validation exhausted fuel" }
  let mut parts : Array (Name × Bool × String × Nat) := #[]
  let mut cur := n
  let mut rem := fuel
  let mut done := false
  for _ in [0 : min fuel nameComponentsCap + 1] do
    match cur with
    | .anonymous => done := true; break
    | .str p s =>
      if parts.size >= nameComponentsCap then
        throw { tag := "auditFuelExhausted", decl := n, module := .anonymous,
                detail := s!"in-memory Name exceeds {nameComponentsCap} components" }
      let cost := s.utf8ByteSize / 64 + 2
      if cost > rem then throw exhausted
      rem := rem - cost
      parts := parts.push (cur, true, s, 0)
      cur := p
    | .num p v =>
      if parts.size >= nameComponentsCap then
        throw { tag := "auditFuelExhausted", decl := n, module := .anonymous,
                detail := s!"in-memory Name exceeds {nameComponentsCap} components" }
      if rem == 0 then throw exhausted
      rem := rem - 1
      parts := parts.push (cur, false, "", v)
      cur := p
  unless done do throw exhausted
  let mut accHash : UInt64 := 1723
  for k in [0 : parts.size] do
    let (node, isStr, s, v) := parts[parts.size - 1 - k]!
    if isStr then
      if checkFresh && (s == "_kernel_fresh" || s.startsWith "_kernel_fresh") then
        throw { tag := "kernelFreshCollision", decl := n, module := .anonymous,
                detail := s!"forbidden _kernel_fresh name component in {n}" }
      match validateStringUtf8 s with
      | .error msg =>
        throw { tag := "invalidUtf8Literal", decl := n, module := .anonymous,
                detail := s!"invalid UTF-8 in Name.str: {msg}" }
      | .ok () => pure ()
      accHash := mixHash accHash s.hash
    else
      let nh : UInt64 := if v < UInt64.size then v.toUInt64 else 17
      accHash := mixHash accHash nh
    unless node.hash == accHash do
      throw { tag := "forgedNameHash", decl := n, module := .anonymous,
              detail := s!"forged Name.hash (stored={node.hash}, expected={accHash})" }
  return (accHash, rem)

/-- Validate a `Name` in memory (see `validateNameInMemoryCore`). -/
public def validateNameInMemory (n : Name) (checkFresh : Bool := false) : Except Violation UInt64 :=
  (·.1) <$> validateNameInMemoryCore n checkFresh 65536

/-- Internal tracked `Level` validator returning `(root.data, remainingFuel, visitedTreeNodes)` so
`Expr.const` callers can cap the summed `Level` tree size across all universe arguments. -/
def validateLevelInMemoryTracked (root : Level) (allowedParams? : Option NameSet := none)
    (checkFresh : Bool := false) (fuel : Nat := 1000000) (nodeCap : Nat := levelTreeCap) :
    Except Violation (Level.Data × Nat × Nat) := do
  let mut stack : Array (Level × Bool) := #[(root, false)]
  let mut rem := fuel
  let mut treeNodes := 0
  for _ in [0 : fuel + 1] do
    if stack.isEmpty then return (root.data, rem, treeNodes)
    if rem == 0 then
      throw { tag := "auditFuelExhausted", decl := .anonymous, module := .anonymous,
              detail := "in-memory Level validation exhausted fuel" }
    rem := rem - 1
    let (l, expanded) := stack.back!
    stack := stack.pop
    if !expanded then
      treeNodes := treeNodes + 1
      if treeNodes > nodeCap then
        throw { tag := "auditFuelExhausted", decl := .anonymous, module := .anonymous,
                detail := s!"Level tree size exceeds {nodeCap} nodes (shared-DAG level blow-up)" }
      stack := stack.push (l, true)
      match l with
      | .succ u => stack := stack.push (u, false)
      | .max u v | .imax u v => stack := (stack.push (v, false)).push (u, false)
      | _ => pure ()
    else
      let expData : Level.Data ← match l with
        | .zero => pure (Level.mkData 2221 0 false false)
        | .succ u =>
          let depth := u.data.depth.toNat + 1
          unless depth < 16777216 do
            throw { tag := "forgedLevelMData", decl := .anonymous, module := .anonymous,
                    detail := s!"Level.succ depth overflow ({depth})" }
          pure (Level.mkData (mixHash 2243 u.data.hash) depth u.data.hasMVar u.data.hasParam)
        | .max u v =>
          let depth := max u.data.depth.toNat v.data.depth.toNat + 1
          unless depth < 16777216 do
            throw { tag := "forgedLevelMData", decl := .anonymous, module := .anonymous,
                    detail := s!"Level.max depth overflow ({depth})" }
          pure (Level.mkData (mixHash 2251 (mixHash u.data.hash v.data.hash)) depth
                  (u.data.hasMVar || v.data.hasMVar) (u.data.hasParam || v.data.hasParam))
        | .imax u v =>
          let depth := max u.data.depth.toNat v.data.depth.toNat + 1
          unless depth < 16777216 do
            throw { tag := "forgedLevelMData", decl := .anonymous, module := .anonymous,
                    detail := s!"Level.imax depth overflow ({depth})" }
          pure (Level.mkData (mixHash 2267 (mixHash u.data.hash v.data.hash)) depth
                  (u.data.hasMVar || v.data.hasMVar) (u.data.hasParam || v.data.hasParam))
        | .param nm =>
          let (nh, r') ← validateNameInMemoryCore nm checkFresh rem
          rem := r'
          if let some allowed := allowedParams? then
            unless allowed.contains nm do
              throw { tag := "forgedLevelMData", decl := nm, module := .anonymous,
                      detail := s!"unbound Level.param {nm}" }
          pure (Level.mkData (mixHash 2239 nh) 0 false true)
        | .mvar mv =>
          let (_, r') ← validateNameInMemoryCore mv.name checkFresh rem
          rem := r'
          -- `Level.mvar` hashes the `LMVarId` wrapper (derived `Hashable`), not the bare `Name`.
          pure (Level.mkData (mixHash 2237 (hash mv)) 0 true false)
      let storedU64 : UInt64 := l.data
      let expU64 : UInt64 := expData
      unless storedU64 == expU64 do
        throw { tag := "forgedLevelMData", decl := .anonymous, module := .anonymous,
                detail := s!"forged Level.m_data (stored={storedU64}, expected={expU64})" }
  throw { tag := "auditFuelExhausted", decl := .anonymous, module := .anonymous,
          detail := "in-memory Level validation exhausted fuel" }

/-- Validate a `Level` in memory iteratively: verify all 64 bits of `Level.Data`, `Name.hash`,
optional `Level.param` scoping, and optional `_kernel_fresh` guard. Returns the validated data and
the UNUSED remainder of `fuel`, so callers can charge every visited `Level` node and `Name` component
against one global budget instead of re-granting fresh fuel per call. -/
public def validateLevelInMemoryCore (root : Level) (allowedParams? : Option NameSet := none)
    (checkFresh : Bool := false) (fuel : Nat := 1000000) : Except Violation (Level.Data × Nat) := do
  let (d, rem, _) ← validateLevelInMemoryTracked root allowedParams? checkFresh fuel levelTreeCap
  return (d, rem)

/-- Validate a `Level` in memory (see `validateLevelInMemoryCore`). -/
public def validateLevelInMemory (root : Level) (allowedParams? : Option NameSet := none)
    (checkFresh : Bool := false) (fuel : Nat := 1000000) : Except Violation Level.Data :=
  (·.1) <$> validateLevelInMemoryCore root allowedParams? checkFresh fuel

/-- Internal tracked `Syntax` validator returning `(remainingFuel, visitedTreeNodes)` and enforcing
`nodeCap <= syntaxTreeCap` so shared-DAG `Syntax` payloads cannot blow up `Syntax.structEq`. -/
def validateSyntaxInMemoryTracked (stx : Syntax) (fuel : Nat := 200000)
    (nodeCap : Nat := syntaxTreeCap) : Except Violation (Nat × Nat) := do
  let exhausted : Violation := { tag := "auditFuelExhausted", decl := .anonymous, module := .anonymous,
                                 detail := "in-memory Syntax validation exhausted fuel" }
  let checkStr (s : String) (r : Nat) : Except Violation Nat := do
    let cost := s.utf8ByteSize / 64 + 1
    if cost > r then throw exhausted
    match validateStringUtf8 s with
    | .ok () => pure (r - cost)
    | .error msg => throw { tag := "invalidUtf8Literal", decl := .anonymous, module := .anonymous,
                            detail := s!"invalid UTF-8 in MData.ofSyntax: {msg}" }
  let checkInfo (info : SourceInfo) (r : Nat) : Except Violation Nat :=
    match info with
    | .original lead _ trail _ => do checkStr trail.str (← checkStr lead.str r)
    | .synthetic _ _ _ | .none => pure r
  let mut stack : Array Syntax := #[stx]
  let mut rem := fuel
  let mut treeNodes := 0
  for _ in [0 : fuel + 1] do
    if stack.isEmpty then return (rem, treeNodes)
    if rem == 0 then throw exhausted
    rem := rem - 1
    treeNodes := treeNodes + 1
    if treeNodes > nodeCap then
      throw { tag := "auditFuelExhausted", decl := .anonymous, module := .anonymous,
              detail := s!"Syntax tree size exceeds {nodeCap} nodes (shared-DAG syntax blow-up)" }
    let cur := stack.back!
    stack := stack.pop
    match cur with
    | .missing => pure ()
    | .node info kind args =>
      rem ← checkInfo info rem
      let (_, r') ← validateNameInMemoryCore kind false rem
      rem := r'
      if args.size > rem || treeNodes + args.size > nodeCap then
        throw { tag := "auditFuelExhausted", decl := .anonymous, module := .anonymous,
                detail := "in-memory Syntax.node children exceed fuel or syntaxTreeCap" }
      for a in args do stack := stack.push a
    | .atom info val =>
      rem ← checkInfo info rem
      rem ← checkStr val rem
    | .ident info rawVal val preresolved =>
      rem ← checkInfo info rem
      rem ← checkStr rawVal.str rem
      let (_, r') ← validateNameInMemoryCore val false rem
      rem := r'
      for pr in preresolved do
        if rem == 0 then throw exhausted
        rem := rem - 1
        match pr with
        | .namespace ns =>
          let (_, r') ← validateNameInMemoryCore ns false rem
          rem := r'
        | .decl dn flds =>
          let (_, r') ← validateNameInMemoryCore dn false rem
          rem := r'
          for f in flds do rem ← checkStr f rem
  throw exhausted

/-- Linear fuel-charged iterative validator for in-memory `Syntax` (`MData.ofSyntax`).
Enforces `syntaxTreeCap`, avoids `HashMap Syntax` recursive-BEq DoS, and fails closed with
`auditFuelExhausted`. Every node, every `Name` component, AND every validated string byte (`1` unit
per started `64`-byte block) is charged against `fuel`; returns the unused remainder. -/
public def validateSyntaxInMemoryCore (stx : Syntax) (fuel : Nat := 200000) : Except Violation Nat :=
  (·.1) <$> validateSyntaxInMemoryTracked stx fuel syntaxTreeCap

/-- Linear fuel-charged iterative validator for in-memory `Syntax` (see `validateSyntaxInMemoryCore`). -/
public def validateSyntaxInMemory (stx : Syntax) (fuel : Nat := 200000) : Except Violation Unit :=
  (fun _ => ()) <$> validateSyntaxInMemoryCore stx fuel

/-- Validate in-memory `MData` (`KVMap`), including `DataValue.ofString`, `.ofName`, `.ofSyntax`,
enforcing `mdataEntriesCap` and summed `syntaxTreeCap`, charging all entries, names, string bytes,
and `.ofSyntax` payloads against ONE shared `fuel` budget and returning the unused remainder. -/
public def validateMDataInMemoryCore (m : MData) (fuel : Nat := 200000) : Except Violation Nat := do
  let mut rem := fuel
  let mut entryCount := 0
  let mut stxBudget := syntaxTreeCap
  for (k, dv) in m.entries do
    if rem == 0 then
      throw { tag := "auditFuelExhausted", decl := k, module := .anonymous,
              detail := "in-memory MData validation exhausted fuel" }
    rem := rem - 1
    entryCount := entryCount + 1
    if entryCount > mdataEntriesCap then
      throw { tag := "auditFuelExhausted", decl := k, module := .anonymous,
              detail := s!"MData entries exceed {mdataEntriesCap}" }
    let (_, r') ← validateNameInMemoryCore k false rem
    rem := r'
    match dv with
    | .ofString s =>
      let cost := s.utf8ByteSize / 64 + 1
      if cost > rem then
        throw { tag := "auditFuelExhausted", decl := k, module := .anonymous,
                detail := "in-memory MData.ofString validation exhausted fuel" }
      rem := rem - cost
      match validateStringUtf8 s with
      | .ok () => pure ()
      | .error msg => throw { tag := "invalidUtf8Literal", decl := k, module := .anonymous,
                              detail := s!"invalid UTF-8 in MData.ofString: {msg}" }
    | .ofName nm =>
      let (_, r') ← validateNameInMemoryCore nm false rem
      rem := r'
    | .ofSyntax stx =>
      let (r', usedStx) ← validateSyntaxInMemoryTracked stx rem stxBudget
      rem := r'
      stxBudget := stxBudget - usedStx
    | .ofBool _ | .ofNat _ | .ofInt _ => pure ()
  return rem

/-- Fast structural cap check on `MData` (`entries <= mdataEntriesCap` and summed `Syntax` tree
nodes `<= syntaxTreeCap`), charging one global `rem` budget so `StrictExprKey` (`Expr.equal` ->
`KVMap.eqv` -> `Syntax.structEq`) stays strictly bounded in `validateDeclLevelParams` and
`scanExprKernelFresh`. -/
def checkMDataTreeCaps (m : MData) (rem0 : Nat) (decl : Name := .anonymous)
    (modName : Name := .anonymous) : Except Violation Nat := do
  let mut rem := rem0
  let mut entryCount := 0
  let mut stxNodes := 0
  for (_, dv) in m.entries do
    if rem == 0 then
      throw { tag := "auditFuelExhausted", decl, module := modName,
              detail := "MData tree-cap scan exhausted fuel" }
    rem := rem - 1
    entryCount := entryCount + 1
    if entryCount > mdataEntriesCap then
      throw { tag := "auditFuelExhausted", decl, module := modName,
              detail := s!"MData entries exceed {mdataEntriesCap}" }
    if let .ofSyntax stx := dv then
      let mut sstack : Array Syntax := #[stx]
      for _ in [0 : syntaxTreeCap + 2] do
        if sstack.isEmpty then break
        if rem == 0 then
          throw { tag := "auditFuelExhausted", decl, module := modName,
                  detail := "MData.ofSyntax tree-cap scan exhausted fuel" }
        rem := rem - 1
        stxNodes := stxNodes + 1
        if stxNodes > syntaxTreeCap then
          throw { tag := "auditFuelExhausted", decl, module := modName,
                  detail := s!"MData Syntax tree size exceeds {syntaxTreeCap} nodes (shared-DAG syntax blow-up)" }
        let cur := sstack.back!; sstack := sstack.pop
        if let .node _ _ args := cur then
          if stxNodes + args.size > syntaxTreeCap then
            throw { tag := "auditFuelExhausted", decl, module := modName,
                    detail := s!"MData Syntax tree size exceeds {syntaxTreeCap} nodes (shared-DAG syntax blow-up)" }
          for a in args do sstack := sstack.push a
      unless sstack.isEmpty do
        throw { tag := "auditFuelExhausted", decl, module := modName,
                detail := s!"MData Syntax tree size exceeds {syntaxTreeCap} nodes (shared-DAG syntax blow-up)" }
  return rem

/-- Validate in-memory `MData` (see `validateMDataInMemoryCore`). -/
public def validateMDataInMemory (m : MData) (fuel : Nat := 200000) : Except Violation Unit :=
  (fun _ => ()) <$> validateMDataInMemoryCore m fuel

/-- The `Expr.Data` Lean 4.34.1's computed field assigns to `e`, recomputed from `e`'s immediate
fields and its children's STORED `data` (one level only, mirroring `Expr.data` in `Lean/Expr.lean`;
`none` on a `bvar` whose `looseBVarRange` would overflow 20 bits). -/
public def exprLocalDataExpected : Expr → Option Expr.Data
  | .const n lvls => some (Expr.mkData (mixHash 5 <| mixHash (hash n) (hash lvls)) 0 0 false false
      (lvls.any Level.hasMVar) (lvls.any Level.hasParam))
  | .bvar idx => if idx + 1 < 1048576 then some (Expr.mkData (mixHash 7 <| hash idx) (idx + 1)) else none
  | .sort lvl => some (Expr.mkData (mixHash 11 <| hash lvl) 0 0 false false lvl.hasMVar lvl.hasParam)
  | .fvar fvarId => some (Expr.mkData (mixHash 13 <| hash fvarId) 0 0 true)
  | .mvar mvarId => some (Expr.mkData (mixHash 17 <| hash mvarId) 0 0 false true)
  | .mdata _ e =>
    let d := e.data.approxDepth.toUInt32 + 1
    some (Expr.mkData (mixHash d.toUInt64 e.data.hash) e.data.looseBVarRange.toNat d
      e.data.hasFVar e.data.hasExprMVar e.data.hasLevelMVar e.data.hasLevelParam)
  | .proj s i e =>
    let d := e.data.approxDepth.toUInt32 + 1
    some (Expr.mkData (mixHash d.toUInt64 <| mixHash (hash s) <| mixHash (hash i) e.data.hash)
      e.data.looseBVarRange.toNat d e.data.hasFVar e.data.hasExprMVar e.data.hasLevelMVar e.data.hasLevelParam)
  | .app f a => some (Expr.mkAppData f.data a.data)
  | .lam _ t b _ | .forallE _ t b _ =>
    let d := max t.data.approxDepth.toUInt32 b.data.approxDepth.toUInt32 + 1
    some (Expr.mkDataForBinder (mixHash d.toUInt64 <| mixHash t.data.hash b.data.hash)
      (max t.data.looseBVarRange.toNat (b.data.looseBVarRange.toNat - 1)) d
      (t.data.hasFVar || b.data.hasFVar) (t.data.hasExprMVar || b.data.hasExprMVar)
      (t.data.hasLevelMVar || b.data.hasLevelMVar) (t.data.hasLevelParam || b.data.hasLevelParam))
  | .letE _ t v b _ =>
    let d := max (max t.data.approxDepth.toUInt32 v.data.approxDepth.toUInt32) b.data.approxDepth.toUInt32 + 1
    some (Expr.mkDataForLet (mixHash d.toUInt64 <| mixHash t.data.hash <| mixHash v.data.hash b.data.hash)
      (max (max t.data.looseBVarRange.toNat v.data.looseBVarRange.toNat) (b.data.looseBVarRange.toNat - 1)) d
      (t.data.hasFVar || v.data.hasFVar || b.data.hasFVar)
      (t.data.hasExprMVar || v.data.hasExprMVar || b.data.hasExprMVar)
      (t.data.hasLevelMVar || v.data.hasLevelMVar || b.data.hasLevelMVar)
      (t.data.hasLevelParam || v.data.hasLevelParam || b.data.hasLevelParam))
  | .lit l => some (Expr.mkData (mixHash 3 (hash l)))

/-- Per-heap-object integrity of ONE `Expr` node under a single per-node fuel budget `nodeFuel`:
its stored `data` must equal the one-level recomputation from its children's stored `data`
(`exprLocalDataExpected`), and every cached datum it embeds directly must be honest: `Name.hash` +
strict UTF-8 + `m_length` of its `Name`s, full `Level.Data` of its `Level`s, `Literal.strVal` UTF-8
+ `m_length` (byte-charged), and its `MData` / `MData.ofSyntax` (`SourceInfo` included). -/
public def exprNodeIntegrity (e : Expr) (nodeFuel : Nat := 65536) : Except Violation Unit := do
  match exprLocalDataExpected e with
  | none =>
    throw { tag := "forgedExprMData", decl := .anonymous, module := .anonymous,
            detail := "Expr.bvar index exceeds looseBVarRange limit" }
  | some d =>
    let storedU64 : UInt64 := e.data
    let expU64 : UInt64 := d
    unless storedU64 == expU64 do
      throw { tag := "forgedExprMData", decl := .anonymous, module := .anonymous,
              detail := s!"forged Expr.m_data (stored={storedU64}, expected={expU64})" }
  let mut rem := nodeFuel
  match e with
  | .fvar fv => let (_, r') ← validateNameInMemoryCore fv.name false rem; rem := r'
  | .mvar mv => let (_, r') ← validateNameInMemoryCore mv.name false rem; rem := r'
  | .const c lvls =>
    let (_, r0) ← validateNameInMemoryCore c false rem
    rem := r0
    let mut lvlCount := 0
    let mut lvlBudget := 2 * levelTreeCap
    for l in lvls do
      lvlCount := lvlCount + 1
      if lvlCount > constLevelsCap then
        throw { tag := "auditFuelExhausted", decl := c, module := .anonymous,
                detail := s!"Expr.const level arguments exceed {constLevelsCap}" }
      let (_, r', usedNodes) ← validateLevelInMemoryTracked l none false rem (min levelTreeCap lvlBudget)
      rem := r'
      lvlBudget := lvlBudget - usedNodes
  | .sort l => let (_, r') ← validateLevelInMemoryCore l none false rem; rem := r'
  | .lam bn _ _ _ | .forallE bn _ _ _ | .letE bn _ _ _ _ =>
    let (_, r') ← validateNameInMemoryCore bn false rem; rem := r'
  | .proj s _ _ => let (_, r') ← validateNameInMemoryCore s false rem; rem := r'
  | .lit (.strVal s) =>
    let cost := s.utf8ByteSize / 64 + 1
    if cost > rem then
      throw { tag := "auditFuelExhausted", decl := .anonymous, module := .anonymous,
              detail := "Expr integrity scan Literal.strVal exhausted fuel" }
    match validateStringUtf8 s with
    | .ok () => pure ()
    | .error msg =>
      throw { tag := "invalidUtf8Literal", decl := .anonymous, module := .anonymous,
              detail := s!"invalid UTF-8 in Literal.strVal: {msg}" }
  | .mdata m _ => let _ ← validateMDataInMemoryCore m rem
  | .bvar _ | .app .. | .lit (.natVal _) => pure ()

/-- Pointer-linear integrity scan: runs `exprNodeIntegrity` (bounded by `nodeFuel`) on EVERY
distinct heap object reachable from `root` via `Expr.find?` (`lean_find_expr`, which visits each
shared subterm pointer exactly once). By induction from the leaves this establishes that every
cached `Expr.Data`, `Level.Data`, `Name.hash`, `String.m_length`, and `MData.ofSyntax` `SourceInfo`
under `root` is honest, so structural memoization (`StrictExprKey`, polynomial `Expr.equal`) can
never skip a forged pointer-disjoint twin. -/
public def exprIntegrityScan (root : Expr) (nodeFuel : Nat := 65536) : Except Violation Unit :=
  match root.find? (fun e => match exprNodeIntegrity e nodeFuel with | .ok _ => false | .error _ => true) with
  | none => pure ()
  | some bad =>
    match exprNodeIntegrity bad nodeFuel with
    | .error v => throw v
    | .ok _ => throw { tag := "forgedExprMData", decl := .anonymous, module := .anonymous,
                       detail := "Expr integrity scan flagged a node that later re-validated (nondeterminism)" }

/-- Core iterative `StrictExprKey`-memoized in-memory `Expr` validator returning `(root.data, rem)`
so callers (`validateLocalContext`, `validateKernelQuery`) can thread ONE global fuel budget across
multiple expressions. Every node, `Name`, `Level`, `MData`, `Syntax`, and `Literal.strVal` byte
block is charged against `rem` BEFORE any pointer-linear integrity pass runs (preventing uncharged
fuel escapes), and `exprIntegrityScan` is only invoked if a `StrictExprKey` memo hit actually
occurred (zero second-pass overhead on trees while still catching every forged pointer-disjoint twin). -/
public def validateExprInMemoryCore (root : Expr) (allowedParams? : Option NameSet := none)
    (inScopeFVars? : Option FVarIdSet := none) (checkFresh : Bool := true)
    (requireClosed : Bool := false) (fuel : Nat := 2000000) : Except Violation (Expr.Data × Nat) := do
  let mut doneSet : Std.HashSet StrictExprKey := {}
  let mut hadMemoHit := false
  let mut stack : Array (Expr × Bool) := #[(root, false)]
  let mut rem := fuel
  for _ in [0 : fuel + 1] do
    if stack.isEmpty then
      if hadMemoHit then
        let scanNodeFuel := min fuel (max (fuel - rem + 1) 65536)
        exprIntegrityScan root scanNodeFuel
      let d := root.data
      if requireClosed && (d.hasFVar || d.hasExprMVar || d.hasLevelMVar || d.looseBVarRange != 0) then
        throw { tag := "malformedKernelQuery", decl := .anonymous, module := .anonymous,
                detail := "expression is not closed" }
      return (d, rem)
    if rem == 0 then
      throw { tag := "auditFuelExhausted", decl := .anonymous, module := .anonymous,
              detail := "in-memory Expr validation exhausted fuel" }
    rem := rem - 1
    let (e, expanded) := stack.back!
    stack := stack.pop
    let key : StrictExprKey := ⟨e⟩
    if doneSet.contains key then
      hadMemoHit := true
      continue
    if !expanded then
      stack := stack.push (e, true)
      let pushC (st0 : Array (Expr × Bool) × Bool) (c : Expr) : Array (Expr × Bool) × Bool :=
        if doneSet.contains ⟨c⟩ then (st0.1, true) else (st0.1.push (c, false), st0.2)
      let st' := match e with
        | .app f a => pushC (pushC (stack, hadMemoHit) a) f
        | .lam _ t b _ | .forallE _ t b _ => pushC (pushC (stack, hadMemoHit) b) t
        | .letE _ t v b _ => pushC (pushC (pushC (stack, hadMemoHit) b) v) t
        | .mdata _ b | .proj _ _ b => pushC (stack, hadMemoHit) b
        | _ => (stack, hadMemoHit)
      stack := st'.1
      hadMemoHit := st'.2
    else
      -- Charge every nested `Level`, `MData`, `Name`, and `Literal.strVal` step against `rem`.
      let mut lvlData : Array Level.Data := #[]
      let mut checkedNameHash : UInt64 := 0
      match e with
      | .sort lvl =>
        let (ld, r') ← validateLevelInMemoryCore lvl allowedParams? checkFresh rem
        rem := r'
        lvlData := lvlData.push ld
      | .const c lvls =>
        let (nh, r0) ← validateNameInMemoryCore c checkFresh rem
        checkedNameHash := nh
        rem := r0
        let mut lvlCount := 0
        let mut lvlBudget := 2 * levelTreeCap
        for lvl in lvls do
          lvlCount := lvlCount + 1
          if lvlCount > constLevelsCap then
            throw { tag := "auditFuelExhausted", decl := c, module := .anonymous,
                    detail := s!"Expr.const level arguments exceed {constLevelsCap}" }
          let (ld, r', usedNodes) ← validateLevelInMemoryTracked lvl allowedParams? checkFresh rem (min levelTreeCap lvlBudget)
          rem := r'
          lvlBudget := lvlBudget - usedNodes
          lvlData := lvlData.push ld
      | .fvar fv =>
        let (_, r') ← validateNameInMemoryCore fv.name checkFresh rem
        rem := r'
      | .mvar mv =>
        let (_, r') ← validateNameInMemoryCore mv.name checkFresh rem
        rem := r'
      | .lam bn _ _ _ | .forallE bn _ _ _ | .letE bn _ _ _ _ =>
        let (_, r') ← validateNameInMemoryCore bn checkFresh rem
        rem := r'
      | .proj s _ _ =>
        let (sh, r') ← validateNameInMemoryCore s checkFresh rem
        checkedNameHash := sh
        rem := r'
      | .mdata m _ => rem ← validateMDataInMemoryCore m rem
      | .lit (.strVal s) =>
        let cost := s.utf8ByteSize / 64 + 1
        if cost > rem then
          throw { tag := "auditFuelExhausted", decl := .anonymous, module := .anonymous,
                  detail := "in-memory Literal.strVal validation exhausted fuel" }
        rem := rem - cost
      | _ => pure ()
      let expData : Expr.Data ← match e with
        | .bvar idx =>
          unless idx + 1 < 1048576 do
            throw { tag := "forgedExprMData", decl := .anonymous, module := .anonymous,
                    detail := s!"Expr.bvar index {idx} exceeds looseBVarRange limit" }
          pure (Expr.mkData (mixHash 7 (hash idx)) (idx + 1))
        | .fvar fv =>
          if let some inScope := inScopeFVars? then
            unless inScope.contains fv do
              throw { tag := "undeclaredFVar", decl := fv.name, module := .anonymous,
                      detail := s!"undeclared free variable {fv.name} in kernel query" }
          -- Lean hashes the `FVarId` wrapper (derived `Hashable`), not the bare `Name`.
          pure (Expr.mkData (mixHash 13 (hash fv)) 0 0 true)
        | .mvar mv =>
          if requireClosed || inScopeFVars?.isSome then
            throw { tag := "malformedKernelQuery", decl := mv.name, module := .anonymous,
                    detail := s!"metavariable {mv.name} forbidden in kernel query" }
          -- Lean hashes the `MVarId` wrapper (derived `Hashable`), not the bare `Name`.
          pure (Expr.mkData (mixHash 17 (hash mv)) 0 0 false true)
        | .sort _ =>
          let ld := lvlData[0]!
          if (requireClosed || inScopeFVars?.isSome) && ld.hasMVar then
            throw { tag := "malformedKernelQuery", decl := .anonymous, module := .anonymous,
                    detail := "level metavariable forbidden in kernel query" }
          pure (Expr.mkData (mixHash 11 ld.hash) 0 0 false false ld.hasMVar ld.hasParam)
        | .const c _ =>
          let mut lHash : UInt64 := 7
          let mut anyMVar := false
          let mut anyParam := false
          for ld in lvlData do
            lHash := mixHash lHash ld.hash
            if ld.hasMVar then anyMVar := true
            if ld.hasParam then anyParam := true
          if (requireClosed || inScopeFVars?.isSome) && anyMVar then
            throw { tag := "malformedKernelQuery", decl := c, module := .anonymous,
                    detail := "level metavariable in Expr.const forbidden in kernel query" }
          pure (Expr.mkData (mixHash 5 (mixHash checkedNameHash lHash)) 0 0 false false anyMVar anyParam)
        | .app f a =>
          pure (Expr.mkAppData f.data a.data)
        | .lam _ t b _ | .forallE _ t b _ =>
          let d := max t.data.approxDepth.toUInt32 b.data.approxDepth.toUInt32 + 1
          pure (Expr.mkDataForBinder (mixHash d.toUInt64 (mixHash t.data.hash b.data.hash))
            (max t.data.looseBVarRange.toNat (b.data.looseBVarRange.toNat - 1)) d
            (t.data.hasFVar || b.data.hasFVar) (t.data.hasExprMVar || b.data.hasExprMVar)
            (t.data.hasLevelMVar || b.data.hasLevelMVar) (t.data.hasLevelParam || b.data.hasLevelParam))
        | .letE _ t v b _ =>
          let d := max (max t.data.approxDepth.toUInt32 v.data.approxDepth.toUInt32) b.data.approxDepth.toUInt32 + 1
          pure (Expr.mkDataForLet (mixHash d.toUInt64 (mixHash t.data.hash (mixHash v.data.hash b.data.hash)))
            (max (max t.data.looseBVarRange.toNat v.data.looseBVarRange.toNat) (b.data.looseBVarRange.toNat - 1)) d
            (t.data.hasFVar || v.data.hasFVar || b.data.hasFVar)
            (t.data.hasExprMVar || v.data.hasExprMVar || b.data.hasExprMVar)
            (t.data.hasLevelMVar || v.data.hasLevelMVar || b.data.hasLevelMVar)
            (t.data.hasLevelParam || v.data.hasLevelParam || b.data.hasLevelParam))
        | .lit l =>
          match l with
          | .natVal v => pure (Expr.mkData (mixHash 3 (hash v)))
          | .strVal s =>
            match validateStringUtf8 s with
            | .ok () => pure (Expr.mkData (mixHash 3 s.hash))
            | .error msg =>
              throw { tag := "invalidUtf8Literal", decl := .anonymous, module := .anonymous,
                      detail := s!"invalid UTF-8 in Literal.strVal: {msg}" }
        | .mdata _ b =>
          let d := b.data.approxDepth.toUInt32 + 1
          pure (Expr.mkData (mixHash d.toUInt64 b.data.hash) b.data.looseBVarRange.toNat d
            b.data.hasFVar b.data.hasExprMVar b.data.hasLevelMVar b.data.hasLevelParam)
        | .proj _ i b =>
          let d := b.data.approxDepth.toUInt32 + 1
          pure (Expr.mkData (mixHash d.toUInt64 (mixHash checkedNameHash (mixHash (hash i) b.data.hash)))
            b.data.looseBVarRange.toNat d b.data.hasFVar b.data.hasExprMVar
            b.data.hasLevelMVar b.data.hasLevelParam)
      let storedU64 : UInt64 := e.data
      let expU64 : UInt64 := expData
      unless storedU64 == expU64 do
        throw { tag := "forgedExprMData", decl := .anonymous, module := .anonymous,
                detail := s!"forged Expr.m_data (stored={storedU64}, expected={expU64})" }
      doneSet := doneSet.insert key
  throw { tag := "auditFuelExhausted", decl := .anonymous, module := .anonymous,
          detail := "in-memory Expr validation exhausted fuel" }

/-- Iterative `StrictExprKey`-memoized in-memory `Expr` validator (see `validateExprInMemoryCore`). -/
public def validateExprInMemory (root : Expr) (allowedParams? : Option NameSet := none)
    (inScopeFVars? : Option FVarIdSet := none) (checkFresh : Bool := true)
    (requireClosed : Bool := false) (fuel : Nat := 2000000) : Except Violation Expr.Data :=
  (·.1) <$> validateExprInMemoryCore root allowedParams? inScopeFVars? checkFresh requireClosed fuel

/-- Validate a `.quotInfo` declaration against its origin module, canonical 4-primitive schema,
and full in-memory metadata integrity (`Name.hash`, `Level.Data`, `Expr.Data`, UTF-8, closedness). -/
public def validateQuotInfo (m : Name) (isToolchainPrelude : Bool) (qv : QuotVal) : Except Violation Unit := do
  unless isToolchainPrelude && m == `Init.Prelude do
    throw { tag := "forgedQuotInfo", decl := qv.name, module := m,
            detail := s!".quotInfo declaration {qv.name} is forbidden outside pinned Init.Prelude" }
  let _ ← validateNameInMemory qv.name true
  let mut lpSet : NameSet := {}
  for lp in qv.levelParams do
    let _ ← validateNameInMemory lp true
    lpSet := lpSet.insert lp
  let _ ← validateExprInMemory qv.type (some lpSet) (some {}) true true 4096
  unless isCanonicalQuotVal qv do
    throw { tag := "forgedQuotInfo", decl := qv.name, module := m,
            detail := s!".quotInfo declaration {qv.name} does not match canonical Init.Prelude Quot primitive schema" }

/-- In-memory check of `levelParams` uniqueness, `Name.hash`/UTF-8 integrity on `levelParams`, and
`Level.param` scoping for one declaration (defense-in-depth alongside pre-`importModules` binary
validation; never trusts cached `hasLevelParam`/`hasParam` bits and threads a single fuel budget). -/
public def validateDeclLevelParams (ci : ConstantInfo) (m : Name) (fuel : Nat := 1000000) :
    Except Violation Unit := do
  let mut lpSet : NameSet := {}
  let mut rem := fuel
  for lp in ci.levelParams do
    let (_, r') ← validateNameInMemoryCore lp false rem
    rem := r'
    if lpSet.contains lp then
      throw { tag := "forgedLevelMData", decl := ci.name, module := m,
              detail := s!"duplicate level parameter {lp}" }
    lpSet := lpSet.insert lp
  let checkLevel (l : Level) (rem0 : Nat) (nodeCap : Nat := levelTreeCap) : Except Violation (Nat × Nat) := do
    let mut lstack : Array Level := #[l]
    let mut rem := rem0
    let mut treeNodes := 0
    for _ in [0 : rem0 + 1] do
      if lstack.isEmpty then return (rem, treeNodes)
      if rem == 0 then
        throw { tag := "auditFuelExhausted", decl := ci.name, module := m,
                detail := "Level.param scoping check exhausted fuel" }
      rem := rem - 1
      treeNodes := treeNodes + 1
      if treeNodes > nodeCap then
        throw { tag := "auditFuelExhausted", decl := ci.name, module := m,
                detail := s!"Level tree size exceeds {nodeCap} nodes (shared-DAG level blow-up)" }
      let cur := lstack.back!; lstack := lstack.pop
      match cur with
      | .param p =>
        unless lpSet.contains p do
          throw { tag := "forgedLevelMData", decl := ci.name, module := m,
                  detail := s!"unbound Level.param {p} in {ci.name}" }
      | .succ u => lstack := lstack.push u
      | .max u v | .imax u v => lstack := (lstack.push v).push u
      | .zero | .mvar _ => pure ()
    throw { tag := "auditFuelExhausted", decl := ci.name, module := m,
            detail := "Level.param scoping check exhausted fuel" }
  -- Fail closed if no fuel remains to scan expressions, even when `ci.type` has no `Level`/`MData`.
  if rem == 0 then
    throw { tag := "auditFuelExhausted", decl := ci.name, module := m,
            detail := "Level.param scoping check exhausted fuel" }
  -- Per-node check (never recursing into child `Expr`s): its work is bounded by `levelTreeCap`,
  -- `constLevelsCap` (summed `2 * levelTreeCap`), `mdataEntriesCap`, and `syntaxTreeCap`.
  let nodeFuel := rem
  let nodeCheck (cur : Expr) : Except Violation Unit := do
    match cur with
    | .sort u => let _ ← checkLevel u nodeFuel levelTreeCap
    | .const c us =>
      let mut r := nodeFuel
      let mut lvlCount := 0
      let mut lvlBudget := 2 * levelTreeCap
      for u in us do
        lvlCount := lvlCount + 1
        if lvlCount > constLevelsCap then
          throw { tag := "auditFuelExhausted", decl := c, module := m,
                  detail := s!"Expr.const level arguments exceed {constLevelsCap}" }
        let (r', usedNodes) ← checkLevel u r (min levelTreeCap lvlBudget)
        r := r'
        lvlBudget := lvlBudget - usedNodes
    | .mdata md _ => let _ ← checkMDataTreeCaps md nodeFuel ci.name m
    | _ => pure ()
  -- Pointer-linear traversal (`Expr.find?` / `lean_find_expr` visits each distinct heap object
  -- once) instead of a structural `StrictExprKey` memo: a structural memo pays a full
  -- `Expr.equal` on every lookup of a pointer-distinct twin (e.g. `O(|s|)` memcmp per `.lit` twin
  -- sharing one large pointer-disjoint string copy), uncharged against fuel.
  let checkExpr (root : Expr) : Except Violation Unit :=
    match root.find? (fun n => match nodeCheck n with | .ok _ => false | .error _ => true) with
    | none => pure ()
    | some bad =>
      match nodeCheck bad with
      | .error v => throw v
      | .ok _ => throw { tag := "auditFuelExhausted", decl := ci.name, module := m,
                         detail := "Level.param scoping scan flagged a node that later re-validated" }
  checkExpr ci.type
  if let some v := ci.value? (allowOpaque := true) then checkExpr v
  if let .recInfo rv := ci then
    for r in rv.rules do checkExpr r.rhs

/-- Pointer-linear (`Expr.find?`) scan of an `Expr` for any `_kernel_fresh` component in
`fvar`/`mvar`/`const`/`proj`/binder names (`lam`/`forallE`/`letE`) AND `Level.param`/`Level.mvar`
names inside `.sort` and `.const` universe arguments, enforcing `nameComponentsCap`, `levelTreeCap`,
`constLevelsCap`, `mdataEntriesCap`, and `syntaxTreeCap` (each node's work is bounded by those caps;
`fuel` is the per-node walk budget, failing closed when `fuel == 0`).
Returns `some offender` on hit, `none` if clean, or `.error` on fuel exhaustion. -/
public def scanExprKernelFresh (root : Expr) (fuel : Nat := 1000000) :
    Except Violation (Option Name) := do
  if fuel == 0 then
    throw { tag := "auditFuelExhausted", decl := .anonymous, module := .anonymous,
            detail := "kernel-fresh expression scan exhausted fuel" }
  -- Iterative bounded `Name` walk enforcing both `rem0` and `nameComponentsCap`.
  let checkNameFresh (n : Name) (rem0 : Nat) : Except Violation (Option Name × Nat) := do
    let mut cur := n
    let mut rem := rem0
    let mut depth := 0
    for _ in [0 : min rem0 nameComponentsCap + 1] do
      match cur with
      | .anonymous => return (none, rem)
      | .str p s =>
        if depth >= nameComponentsCap then
          throw { tag := "auditFuelExhausted", decl := n, module := .anonymous,
                  detail := s!"kernel-fresh name scan exceeds {nameComponentsCap} components" }
        if rem == 0 then
          throw { tag := "auditFuelExhausted", decl := n, module := .anonymous,
                  detail := "kernel-fresh name scan exhausted fuel" }
        rem := rem - 1
        depth := depth + 1
        if s == "_kernel_fresh" || s.startsWith "_kernel_fresh" then
          return (some n, rem)
        cur := p
      | .num p _ =>
        if depth >= nameComponentsCap then
          throw { tag := "auditFuelExhausted", decl := n, module := .anonymous,
                  detail := s!"kernel-fresh name scan exceeds {nameComponentsCap} components" }
        if rem == 0 then
          throw { tag := "auditFuelExhausted", decl := n, module := .anonymous,
                  detail := "kernel-fresh name scan exhausted fuel" }
        rem := rem - 1
        depth := depth + 1
        cur := p
    throw { tag := "auditFuelExhausted", decl := n, module := .anonymous,
            detail := "kernel-fresh name scan exhausted fuel" }
  let scanLevel (l : Level) (rem0 : Nat) (nodeCap : Nat := levelTreeCap) :
      Except Violation (Option Name × Nat × Nat) := do
    let mut lstack : Array Level := #[l]
    let mut rem := rem0
    let mut treeNodes := 0
    for _ in [0 : rem0 + 1] do
      if lstack.isEmpty then return (none, rem, treeNodes)
      if rem == 0 then
        throw { tag := "auditFuelExhausted", decl := .anonymous, module := .anonymous,
                detail := "kernel-fresh level scan exhausted fuel" }
      rem := rem - 1
      treeNodes := treeNodes + 1
      if treeNodes > nodeCap then
        throw { tag := "auditFuelExhausted", decl := .anonymous, module := .anonymous,
                detail := s!"Level tree size exceeds {nodeCap} nodes (shared-DAG level blow-up)" }
      let cur := lstack.back!; lstack := lstack.pop
      match cur with
      | .param nm =>
        let (hit?, r') ← checkNameFresh nm rem
        rem := r'
        if let some off := hit? then return (some off, rem, treeNodes)
      | .mvar mv =>
        let (hit?, r') ← checkNameFresh mv.name rem
        rem := r'
        if let some off := hit? then return (some off, rem, treeNodes)
      | .succ u => lstack := lstack.push u
      | .max u v | .imax u v => lstack := (lstack.push v).push u
      | .zero => pure ()
    throw { tag := "auditFuelExhausted", decl := .anonymous, module := .anonymous,
            detail := "kernel-fresh level scan exhausted fuel" }
  -- Per-node check (never recursing into child `Expr`s), bounded by the structural caps.
  let nodeFresh (cur : Expr) : Except Violation (Option Name) := do
    match cur with
    | .fvar fv => return (← checkNameFresh fv.name fuel).1
    | .mvar mv => return (← checkNameFresh mv.name fuel).1
    | .sort u =>
      let (hit?, _, _) ← scanLevel u fuel levelTreeCap
      return hit?
    | .const c lvls =>
      let (hitC?, r0) ← checkNameFresh c fuel
      if let some off := hitC? then return some off
      let mut r := r0
      let mut lvlCount := 0
      let mut lvlBudget := 2 * levelTreeCap
      for u in lvls do
        lvlCount := lvlCount + 1
        if lvlCount > constLevelsCap then
          throw { tag := "auditFuelExhausted", decl := c, module := .anonymous,
                  detail := s!"Expr.const level arguments exceed {constLevelsCap}" }
        let (hit?, r', usedNodes) ← scanLevel u r (min levelTreeCap lvlBudget)
        if let some off := hit? then return some off
        r := r'
        lvlBudget := lvlBudget - usedNodes
      return none
    | .proj s _ _ => return (← checkNameFresh s fuel).1
    | .lam bn _ _ _ | .forallE bn _ _ _ | .letE bn _ _ _ _ =>
      return (← checkNameFresh bn fuel).1
    | .mdata md _ =>
      let _ ← checkMDataTreeCaps md fuel
      return none
    | .app .. | .bvar _ | .lit _ => return none
  -- Pointer-linear traversal (`Expr.find?`), never a structural memo (see `validateDeclLevelParams`).
  match root.find? (fun n => match nodeFresh n with | .ok none => false | _ => true) with
  | none => return none
  | some bad => nodeFresh bad

/-! ## Kernel-native evaluators

`Lean.reduceBool c` and `Lean.reduceNat c` are the two terms Lean's kernel (`reduce_native`) and
`Meta.whnf` (`reduceNative?`) reduce by *running the compiled code* of `c`. The IR interpreter finds
that code in the loaded artifacts even under `loadExts := false`, so type checking, replaying or
normalizing any term that can reach one of them executes code of the audited modules inside the
auditor (measured: an instance type `Bool.rec _ _ (Lean.reduceBool flag)` in an audited module wrote
a file from within `OleanEnvAuditor` during the instance scan). An auditor that runs the code it
judges can be made to write its own verdict, so no kernel or `MetaM` evaluation is performed on
anything whose dependency closure reaches a native evaluator. -/

def kernelNativeEvaluators : List Name := [``Lean.reduceBool, ``Lean.reduceNat]

/-- Whether the dependency closure of `roots` (types, values, theorem and opaque bodies, recursor
rules) reaches a kernel-native evaluator. `clean` memoizes constants whose whole closure is known
to be free of them, so repeated queries over one environment stay linear in its size. Fails closed
(`true`) when the fuel runs out. -/
def reachesNativeEvaluator (env : Environment) (roots : Array Name) (clean : NameSet) (fuel : Nat) :
    Bool × NameSet := Id.run do
  let mut visited : NameSet := {}
  let mut pending : List Name := []
  for r in roots do
    unless clean.contains r || visited.contains r do
      visited := visited.insert r
      pending := r :: pending
  for _ in [0:fuel] do
    match pending with
    | [] => return (false, clean ++ visited)
    | n :: rest =>
      pending := rest
      if kernelNativeEvaluators.contains n then return (true, clean)
      let some ci := env.find? n | continue
      for d in declEdges ci do
        unless clean.contains d || visited.contains d do
          visited := visited.insert d
          pending := d :: pending
  if pending.isEmpty then return (false, clean ++ visited)
  return (true, clean)

def envConstantCount (env : Environment) : Nat :=
  env.header.moduleData.foldl (fun a d => a + d.constants.size) 0 + env.constants.map₂.toList.length

/-! ## `LocalContext` & Kernel Query Guard (V-F4, `leanprover/lean4#16767`) -/

/-- Polynomial exact `Expr` comparison for `LocalDecl` agreement: full 64-bit top-level `Expr.Data`
plus binder-exact, pointer-pair-cached `Expr.equal`. Child cached bits are covered separately by
running fuel-bounded `exprIntegrityScan` on BOTH the `decls`-side and the `fvarIdToDecl`-side
expressions AFTER the strictly fuel-charged `validateExprInMemoryCore` pass succeeds. -/
@[inline] def exprTopExactEq (a b : Expr) : Bool :=
  let da : UInt64 := a.data
  let db : UInt64 := b.data
  da == db && Expr.equal a b

def localDeclExactEq : LocalDecl → LocalDecl → Bool
  | .cdecl i1 id1 u1 t1 bi1 k1, .cdecl i2 id2 u2 t2 bi2 k2 =>
    i1 == i2 && strictNameDeepEq id1.name id2.name && strictNameDeepEq u1 u2 &&
    exprTopExactEq t1 t2 && bi1 == bi2 && k1 == k2
  | .ldecl i1 id1 u1 t1 v1 nd1 k1, .ldecl i2 id2 u2 t2 v2 nd2 k2 =>
    i1 == i2 && strictNameDeepEq id1.name id2.name && strictNameDeepEq u1 u2 &&
    exprTopExactEq t1 t2 && exprTopExactEq v1 v2 && nd1 == nd2 && k1 == k2
  | _, _ => false

/-- `exprIntegrityScan` over every expression stored in a `LocalDecl` under `nodeFuel`. -/
def localDeclIntegrityScan (d : LocalDecl) (nodeFuel : Nat := 65536) : Except Violation Unit := do
  exprIntegrityScan d.type nodeFuel
  match d with
  | .ldecl _ _ _ _ v _ _ => exprIntegrityScan v nodeFuel
  | .cdecl .. => pure ()

/-- Core `LocalContext` validator returning `(inScope, remainingFuel)` so `validateKernelQuery`
threads one global fuel budget across the context and all query expressions. -/
public def validateLocalContextCore (lctx : LocalContext) (fuel : Nat := 1000000) :
    Except Violation (FVarIdSet × Nat) := do
  let mut inScope : FVarIdSet := {}
  let mut countInDecls : Nat := 0
  let mut rem := fuel
  let nSlots := lctx.decls.size
  for idx in [0 : nSlots] do
    if rem == 0 then
      throw { tag := "auditFuelExhausted", decl := .anonymous, module := .anonymous,
              detail := "LocalContext validation exhausted fuel" }
    rem := rem - 1
    match lctx.decls.get! idx with
    | none => pure ()
    | some d =>
      let (_, r1) ← validateNameInMemoryCore d.fvarId.name true rem
      let (_, r2) ← validateNameInMemoryCore d.userName true r1
      rem := r2
      unless d.index == idx do
        throw { tag := "malformedLocalContext", decl := d.fvarId.name, module := .anonymous,
                detail := s!"LocalDecl slot index mismatch (slot={idx}, d.index={d.index})" }
      if inScope.contains d.fvarId then
        throw { tag := "malformedLocalContext", decl := d.fvarId.name, module := .anonymous,
                detail := s!"duplicate fvarId {d.fvarId.name} in LocalContext.decls" }
      let some dMap := lctx.fvarIdToDecl.find? d.fvarId
        | throw { tag := "malformedLocalContext", decl := d.fvarId.name, module := .anonymous,
                  detail := s!"LocalDecl {d.fvarId.name} at slot {idx} missing from fvarIdToDecl" }
      let checkLocalExpr (e : Expr) (r0 : Nat) : Except Violation Nat := do
        let (ed, r') ← validateExprInMemoryCore e none (some inScope) true false r0
        if ed.looseBVarRange != 0 || ed.hasExprMVar || ed.hasLevelMVar then
          throw { tag := "malformedLocalContext", decl := d.fvarId.name, module := .anonymous,
                  detail := s!"LocalDecl {d.fvarId.name} expression contains loose bvars or mvars" }
        return r'
      -- Check telescopic scoping FIRST (strictly charging `rem`) before comparing or scanning `dMap`.
      let checkTelescopic (e : Expr) (r0 : Nat) : Except Violation Nat :=
        match checkLocalExpr e r0 with
        | .ok r' => pure r'
        | .error v =>
          if v.tag == "undeclaredFVar" && (lctx.fvarIdToDecl.find? ⟨v.decl⟩).isSome then
            throw { tag := "malformedLocalContext", decl := v.decl, module := .anonymous,
                    detail := s!"telescopic scoping violation: {d.fvarId.name} (slot {idx}) references non-earlier fvar {v.decl}" }
          else throw v
      rem ← checkTelescopic d.type rem
      match d with
      | .ldecl _ _ _ _ val _ _ => rem ← checkTelescopic val rem
      | .cdecl .. => pure ()
      unless localDeclExactEq d dMap do
        throw { tag := "malformedLocalContext", decl := d.fvarId.name, module := .anonymous,
                detail := s!"LocalContext.decls[{idx}] disagrees with fvarIdToDecl[{d.fvarId.name}]" }
      -- The kernel resolves fvars through `fvarIdToDecl`, so its copy must be integrity-checked
      -- under a node budget bounded by the caller's `fuel`.
      let scanNodeFuel := min fuel (max (fuel - rem + 1) 65536)
      localDeclIntegrityScan dMap scanNodeFuel
      inScope := inScope.insert d.fvarId
      countInDecls := countInDecls + 1
  -- Reverse direction: every `(k, d)` in `fvarIdToDecl` must map `k == d.fvarId` to `decls[d.index]`.
  let mapEntries := lctx.fvarIdToDecl.foldl (init := #[]) fun acc k d => acc.push (k, d)
  let revScanNodeFuel := min fuel (max (fuel - rem + 1) 65536)
  for (k, d) in mapEntries do
    if rem == 0 then
      throw { tag := "auditFuelExhausted", decl := k.name, module := .anonymous,
              detail := "LocalContext fvarIdToDecl validation exhausted fuel" }
    rem := rem - 1
    let (_, r1) ← validateNameInMemoryCore k.name true rem
    let (_, r2) ← validateNameInMemoryCore d.fvarId.name true r1
    let (_, r3) ← validateNameInMemoryCore d.userName true r2
    rem := r3
    unless strictNameDeepEq k.name d.fvarId.name do
      throw { tag := "malformedLocalContext", decl := k.name, module := .anonymous,
              detail := s!"aliased fvarIdToDecl key {k.name} != decl.fvarId {d.fvarId.name}" }
    unless d.index < nSlots do
      throw { tag := "malformedLocalContext", decl := k.name, module := .anonymous,
              detail := s!"fvarIdToDecl entry {k.name} index {d.index} out of decls bounds {nSlots}" }
    match lctx.decls.get! d.index with
    | some dSlot =>
      unless localDeclExactEq d dSlot do
        throw { tag := "malformedLocalContext", decl := k.name, module := .anonymous,
                detail := s!"fvarIdToDecl entry {k.name} disagrees with decls[{d.index}]" }
      localDeclIntegrityScan d revScanNodeFuel
    | none =>
      throw { tag := "malformedLocalContext", decl := k.name, module := .anonymous,
              detail := s!"fvarIdToDecl entry {k.name} points to empty slot {d.index}" }
  unless mapEntries.size == countInDecls do
    throw { tag := "malformedLocalContext", decl := .anonymous, module := .anonymous,
            detail := s!"fvarIdToDecl size ({mapEntries.size}) != live decls count ({countInDecls})" }
  -- Check `auxDeclToFullName` entries.
  let auxEntries := lctx.auxDeclToFullName.foldl (init := #[]) fun acc fv nm => acc.push (fv, nm)
  for (fv, nm) in auxEntries do
    if rem == 0 then
      throw { tag := "auditFuelExhausted", decl := fv.name, module := .anonymous,
              detail := "LocalContext auxDeclToFullName validation exhausted fuel" }
    rem := rem - 1
    let (_, r1) ← validateNameInMemoryCore fv.name true rem
    let (_, r2) ← validateNameInMemoryCore nm true r1
    rem := r2
    unless inScope.contains fv do
      throw { tag := "malformedLocalContext", decl := fv.name, module := .anonymous,
              detail := s!"auxDeclToFullName references undeclared fvar {fv.name}" }
  return (inScope, rem)

/-- Validate a `LocalContext` before passing it to any Lean kernel API (`leanprover/lean4#16767`):
1. exact bijection between `decls` slots and `fvarIdToDecl` entries (catching aliased map keys),
2. exact `d.index == slotIndex` alignment and uniqueness of `fvarId`,
3. strict telescopic fvar scoping (each decl's `type`/`value` may reference ONLY strictly earlier fvars),
4. zero `_kernel_fresh` components, valid `Name.hash`, and strict UTF-8 across all entries,
5. verified `Expr.Data`, zero loose bvars, zero expr/level mvars. -/
public def validateLocalContext (lctx : LocalContext) (fuel : Nat := 1000000) :
    Except Violation FVarIdSet :=
  (·.1) <$> validateLocalContextCore lctx fuel

/-- Validate a `LocalContext` and every query `Expr` (and optional `levelParams`) before calling
Lean's kernel (`addDeclCore`, `Kernel.check`, `Kernel.isDefEq`, `Kernel.whnf`), threading one global
fuel budget across `lparams`, `lctx`, and `exprs`. -/
public def validateKernelQuery (lctx : LocalContext) (exprs : Array Expr)
    (lparams : List Name := []) (checkLevelParams : Bool := false) (fuel : Nat := 1000000) :
    Except Violation Unit := do
  let mut lpSet : NameSet := {}
  let mut rem := fuel
  for lp in lparams do
    let (_, r') ← validateNameInMemoryCore lp true rem
    rem := r'
    if lpSet.contains lp then
      throw { tag := "forgedLevelMData", decl := lp, module := .anonymous,
              detail := s!"duplicate level parameter {lp} in kernel query" }
    lpSet := lpSet.insert lp
  let (inScope, rem') ← validateLocalContextCore lctx rem
  rem := rem'
  let allowedLp? : Option NameSet := if checkLevelParams then some lpSet else none
  for e in exprs do
    let (ed, r') ← validateExprInMemoryCore e allowedLp? (some inScope) true false rem
    rem := r'
    if ed.looseBVarRange != 0 || ed.hasExprMVar || ed.hasLevelMVar then
      throw { tag := "malformedKernelQuery", decl := .anonymous, module := .anonymous,
              detail := "kernel query expression contains loose bvars or metavariables" }

/-- Guarded wrapper around `Lean.Kernel.check` enforcing `validateKernelQuery` first. -/
public def safeKernelCheck (env : Environment) (lctx : LocalContext) (e : Expr) :
    Except Violation Expr := do
  validateKernelQuery lctx #[e]
  match Kernel.check env lctx e with
  | .ok ty => return ty
  | .error _ => throw { tag := "malformedKernelQuery", decl := .anonymous, module := .anonymous,
                        detail := "Kernel.check rejected expression" }

/-- Guarded wrapper around `Lean.Kernel.isDefEq` enforcing `validateKernelQuery` first. -/
public def safeKernelIsDefEq (env : Environment) (lctx : LocalContext) (a b : Expr) :
    Except Violation Bool := do
  validateKernelQuery lctx #[a, b]
  match Kernel.isDefEq env lctx a b with
  | .ok r => return r
  | .error _ => throw { tag := "malformedKernelQuery", decl := .anonymous, module := .anonymous,
                        detail := "Kernel.isDefEq rejected expression pair" }

/-- Guarded wrapper around `Lean.Kernel.whnf` enforcing `validateKernelQuery` first. -/
public def safeKernelWhnf (env : Environment) (lctx : LocalContext) (e : Expr) :
    Except Violation Expr := do
  validateKernelQuery lctx #[e]
  match Kernel.whnf env lctx e with
  | .ok r => return r
  | .error _ => throw { tag := "malformedKernelQuery", decl := .anonymous, module := .anonymous,
                        detail := "Kernel.whnf rejected expression" }

/-! ## Kernel helpers -/

/-- Absolute kernel heartbeat threshold for a relative budget, clamped into `[1, USize.size - 1]`
so that it can neither wrap around nor become `0` (= unlimited). -/
def kernelHeartbeatThreshold (budget : Nat) : IO USize := do
  let now ← IO.getNumHeartbeats
  let raw := now + 1000 * (max budget 1)
  let clamped := min (max raw 1) (USize.size - 1)
  return clamped.toUSize

def freshName (env : Environment) (base : Name) : Name := Id.run do
  let mut candidate := base
  for i in [0:1000] do
    if (env.find? candidate).isNone && (env.getModuleIdxFor? candidate).isNone then
      return candidate
    candidate := base.appendIndexAfter i
  return base.str "olean_auditor_fresh_exhausted"

/-- Ask the kernel to type check `theorem _ : type := value` against `env`, routed through
`validateKernelQuery` (`leanprover/lean4#16767`). -/
def kernelAccepts (env : Environment) (lparams : List Name) (type value : Expr) (budget : Nat) :
    IO Bool := do
  unless isClosedExpr type && isClosedExpr value do return false
  match validateKernelQuery {} #[type, value] lparams (checkLevelParams := true) with
  | .error _ => return false
  | .ok () => pure ()
  let name := freshName env `_olean_auditor_kernel_check
  let decl := Declaration.thmDecl { name, levelParams := lparams, type, value }
  let threshold ← kernelHeartbeatThreshold budget
  match env.toKernelEnv.addDeclCore threshold 0 decl none with
  | .ok _ => return true
  | .error _ => return false

/-- Ask the kernel to type check a partial companion body `value : type` against `env`, routed
through `validateKernelQuery` (`leanprover/lean4#16767`). -/
def kernelAcceptsPartial (env : Environment) (lparams : List Name) (type value : Expr) (budget : Nat) :
    IO Bool := do
  unless isClosedExpr type && isClosedExpr value do return false
  match validateKernelQuery {} #[type, value] lparams (checkLevelParams := true) with
  | .error _ => return false
  | .ok () => pure ()
  let name := freshName env `_olean_auditor_companion_check
  let decl := Declaration.mutualDefnDecl [{
    name, levelParams := lparams, type, value, hints := .opaque, safety := .partial
  }]
  let threshold ← kernelHeartbeatThreshold budget
  match env.toKernelEnv.addDeclCore threshold 0 decl none with
  | .ok _ => return true
  | .error _ => return false

def runMeta (env : Environment) (x : MetaM α) (heartbeats : Nat := 200000) : IO α := do
  let opts : Options := ({} : Options)
    |>.set `smartUnfolding false
    |>.set `maxHeartbeats heartbeats
  let ctx : Core.Context := {
    fileName := "<olean-env-auditor>", fileMap := default, options := opts,
    maxHeartbeats := heartbeats * 1000, maxRecDepth := 4096 }
  let st : Core.State := { env }
  let (a, _, _) ← (Meta.withTransparency .all x).toIO ctx st
  return a

/-! ## Compiler-intrinsic tag validators -/

/-- `I.casesOn` must be exactly what `Lean.mkCasesOnImp` produces for `I`. -/
def genuineCasesOn (env : Environment) (n : Name) : Except String Unit := do
  let .str ind "casesOn" := n | throw "auxiliary-recursor tag on a non-casesOn name with casesOn semantics"
  let some (.inductInfo _) := env.find? ind | throw s!"{ind} is not an inductive type"
  unless origin? env ind == origin? env n do throw s!"{n} is not declared in the module of {ind}"
  let some ci := env.find? n | throw "missing declaration"
  match mkCasesOnImp env.toKernelEnv ind with
  | .error _ => throw "mkCasesOnImp failed"
  | .ok (.defnDecl d) =>
    unless d.name == n && d.levelParams == ci.levelParams && d.type == ci.type &&
        some d.value == ci.value? (allowOpaque := true) && ci matches .defnInfo _ do
      throw "declaration differs from the casesOn recursor Lean generates"
  | .ok _ => throw "mkCasesOnImp produced an unexpected declaration"

/-- `(∀ fvars, lhs = rhs, fun fvars => Eq.refl lhs)`: the kernel accepts the pair iff `lhs` and
`rhs` are definitionally equal for all values of `fvars`. -/
def mkEqObligation (fvars : Array Expr) (lhs rhs : Expr) : MetaM (Expr × Expr) := do
  let ty ← Meta.inferType lhs
  let lvl ← Meta.getLevel ty
  let eqTy := mkApp3 (mkConst ``Eq [lvl]) ty lhs rhs
  let thmTy ← Meta.mkForallFVars fvars eqTy
  let pf ← Meta.mkLambdaFVars fvars (mkApp2 (mkConst ``Eq.refl [lvl]) ty lhs)
  return (thmTy, pf)

def isToolchainConst (env : Environment) (toolchainProv : Std.HashSet Name) (c : Name) : Bool :=
  match origin? env c with
  | some m => toolchainProv.contains m
  | none => false

def natLitExact? (e : Expr) : Option Nat :=
  match e.rawNatLit? with
  | some k => some k
  | none =>
    match e with
    | .app (.app (.app (.const ``OfNat.ofNat _) ty) (.lit (.natVal k))) _ =>
      if ty == mkConst ``Nat then some k else none
    | _ => none

/-- Kernel confirmation that a `casesOn`-like declaration computes the way `ToLCNF.visitCases`
compiles it: alternatives have unique constructors with at most one trailing default, every default
hypothesis is a `Prop`, and for every constructor of the inductive type either the declaration
reduces to the selected alternative in the kernel or the kernel certifies that the side condition
reduces to a `Nat` literal disequality `x = y` (`x ≠ y`). Returns the number of kernel-confirmed
equations or an error. -/
def casesLikeSemantics (env : Environment) (toolchainProv : Std.HashSet Name) (n : Name) (budget : Nat) :
    IO (Except String Nat) := do
  let some ci := env.find? n | return .error "missing declaration"
  unless isToolchainConst env toolchainProv ``Eq do
    return .error "Eq does not originate from a verified toolchain module"
  let lparams := ci.levelParams
  let res ← (runMeta env (do
    let some cinfo ← liftM (m := CoreM) (getCasesInfo? n) | return Except.error "not casesOn-like"
    let some (.inductInfo indVal) := (← getEnv).find? cinfo.indName
      | return .error s!"{cinfo.indName} is not an inductive type"
    if let .str _ "elim" := n then
      unless origin? (← getEnv) cinfo.indName == origin? (← getEnv) n &&
          ((← getEnv).find? n.getPrefix matches some (.ctorInfo _)) do
        return .error "constructor eliminator and inductive type live in different modules"
    -- Validate alternative structure before checking semantics: LCNF/IR evaluates case branches
    -- in order, so a `.default` before a `.ctor` short-circuits that constructor, and duplicate
    -- constructors or defaults make the compiled branch ambiguous.
    let mut seenCtors : NameSet := {}
    let mut seenDefault := false
    for info in cinfo.altNumParams do
      match info with
      | .ctor c _ =>
        if seenDefault then
          return .error "constructor alternative appears after default alternative"
        if seenCtors.contains c then
          return .error s!"duplicate alternative for constructor {c}"
        unless indVal.ctors.contains c do
          return .error s!"alternative constructor {c} does not belong to {cinfo.indName}"
        seenCtors := seenCtors.insert c
      | .default _ =>
        if seenDefault then
          return .error "duplicate default alternative"
        seenDefault := true
    let np := indVal.numParams
    let ni := indVal.numIndices
    unless cinfo.discrPos == np + 1 + ni do return .error "unexpected major premise position"
    let hasSide := cinfo.altsRange.lower == cinfo.discrPos + 2
    unless cinfo.altsRange.lower == cinfo.discrPos + (if hasSide then 2 else 1) &&
        cinfo.altsRange.upper == cinfo.arity &&
        cinfo.altsRange.upper - cinfo.altsRange.lower == cinfo.altNumParams.size do
      return .error "unexpected alternatives range in casesInfo"
    let mut obligations : Array (Expr × Expr) := #[]
    for ctor in indVal.ctors do
      let some (.ctorInfo ctorVal) := (← getEnv).find? ctor | return .error s!"missing constructor {ctor}"
      let r ← Meta.forallBoundedTelescope ci.type (some (np + 1)) fun pm rest => do
        unless pm.size == np + 1 do return Except.error "too few binders"
        let ps := pm.extract 0 np
        -- The universe instantiation of the inductive type, read from the major premise type.
        let majorTy ← Meta.forallBoundedTelescope rest (some (ni + 1)) fun ism _ => do
          if ism.size != ni + 1 then return none
          return some (← Meta.inferType ism[ni]!)
        let some majorTy := majorTy | return .error "too few binders before the major premise"
        let .const indName ls := majorTy.getAppFn | return .error "major premise is not an inductive application"
        unless indName == cinfo.indName do return .error "major premise has an unexpected type"
        let ctorTy ← Meta.instantiateForall (ctorVal.type.instantiateLevelParams ctorVal.levelParams ls) ps
        Meta.forallBoundedTelescope ctorTy (some ctorVal.numFields) fun fs ctorRes => do
          unless fs.size == ctorVal.numFields do return .error "constructor arity mismatch"
          let is' := ctorRes.getAppArgs.extract np (np + ni)
          let major := mkAppN (mkConst ctor ls) (ps ++ fs)
          let rest' ← Meta.instantiateForall rest (is'.push major)
          let continueWith (side : Array Expr) (rest'' : Expr) : MetaM (Except String (Option (Expr × Expr))) := do
            Meta.forallTelescope rest'' fun alts _ => do
              unless alts.size == cinfo.altNumParams.size do
                return .error "alternative binder count differs from casesInfo"
              let lhs := mkAppN (mkConst n (lparams.map mkLevelParam)) (pm ++ is' ++ #[major] ++ side ++ alts)
              let mut chosen : Option (Expr × Nat) := none
              let mut dflt : Option (Expr × Nat) := none
              for info in cinfo.altNumParams, alt in alts do
                match info with
                | .ctor c k => if c == ctor && chosen.isNone then chosen := some (alt, k)
                | .default h => if dflt.isNone then dflt := some (alt, h)
              match chosen, dflt with
              | some (alt, k), _ =>
                unless k == fs.size do return .error "alternative arity differs from constructor fields"
                return .ok (some (← mkEqObligation (pm ++ fs ++ side ++ alts) lhs (mkAppN alt fs)))
              | none, some (alt, h) =>
                Meta.forallBoundedTelescope (← Meta.inferType alt) (some h) fun hs _ => do
                  unless hs.size == h do return .error "default alternative arity mismatch"
                  for hv in hs do
                    unless ← Meta.isProp (← Meta.inferType hv) do
                      return .error "default alternative hypothesis is not a Prop"
                  return .ok (some (← mkEqObligation (pm ++ fs ++ side ++ alts ++ hs) lhs (mkAppN alt hs)))
              | none, none =>
                if side.isEmpty then return .error s!"no alternative for constructor {ctor}"
                return .ok none
          if hasSide then
            Meta.forallBoundedTelescope rest' (some 1) fun hs rest'' => do
              unless hs.size == 1 do return .error "missing side condition"
              let rawSideTy ← Meta.inferType hs[0]!
              unless ← Meta.isProp rawSideTy do
                return .error "side condition is not a Prop"
              let r ← continueWith hs rest''
              match r with
              | .ok none =>
                -- Unreachable alternative: require a toolchain `Nat` literal disequality and
                -- confirm directly in the kernel that the side condition reduces to `x = y` (`x ≠ y`).
                unless isToolchainConst (← getEnv) toolchainProv ``Nat do
                  return .error "Nat does not originate from a verified toolchain module"
                let hTy ← Meta.whnf rawSideTy
                match hTy.eq? with
                | some (eqTy, a, b) =>
                  let eqTy ← Meta.whnf eqTy
                  unless eqTy == mkConst ``Nat do
                    return .error "side condition equality is not over Nat"
                  let a ← Meta.whnf a
                  let b ← Meta.whnf b
                  match natLitExact? a, natLitExact? b with
                  | some x, some y =>
                    if x != y then
                      let litEqTy := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Nat)
                        (.lit (.natVal x)) (.lit (.natVal y))
                      let propSort := mkSort Level.zero
                      let checkEq := mkApp3 (mkConst ``Eq [Level.one]) propSort rawSideTy litEqTy
                      let thmTy ← Meta.mkForallFVars (pm ++ fs) checkEq
                      let pf ← Meta.mkLambdaFVars (pm ++ fs)
                        (mkApp2 (mkConst ``Eq.refl [Level.one]) propSort litEqTy)
                      return .ok (some (thmTy, pf))
                    else
                      return .error "side condition does not exclude constructor"
                  | _, _ => return .error "side condition is not a Nat literal disequality"
                | none => return .error "side condition is not an equation"
              | other => return other
          else
            continueWith #[] rest'
      match r with
      | .error e => return .error e
      | .ok none => pure ()
      | .ok (some ob) => obligations := obligations.push ob
    return .ok obligations) (heartbeats := 400000)) <|> pure (.error "meta-level construction failed")
  match res with
  | .error e => return .error e
  | .ok obligations =>
    let mut confirmed := 0
    for (ty, pf) in obligations do
      unless ← kernelAccepts env lparams ty pf budget do
        return .error "kernel refuses a constructor equation of the compiled casesOn semantics"
      confirmed := confirmed + 1
    return .ok confirmed

/-- Kernel confirmation for `noConfusion`-tagged declarations (`ToLCNF.visitNoConfusion`): for
each constructor, equal constructor applications make the declaration reduce to its continuation
applied to the `Prop`-typed field equations; distinct constructors/arguments are excluded by a
toolchain `Eq`/`HEq` hypothesis between the compared arguments. -/
def noConfusionSemantics (env : Environment) (toolchainProv : Std.HashSet Name) (n : Name)
    (info : NoConfusionInfo) (budget : Nat) : IO (Except String Nat) := do
  let some ci := env.find? n | return .error "missing declaration"
  unless isToolchainConst env toolchainProv ``Eq do
    return .error "Eq does not originate from a verified toolchain module"
  let lparams := ci.levelParams
  let us := lparams.map mkLevelParam
  let res ← (runMeta env (do
    match info with
    | .perCtor arity fields =>
      let .str ctorName "noConfusion" := n | return Except.error "per-constructor noConfusion tag on a non-noConfusion name"
      let some (.ctorInfo ctorVal) := (← getEnv).find? ctorName | return .error s!"{ctorName} is not a constructor"
      unless origin? (← getEnv) ctorName == origin? (← getEnv) n do return .error "constructor declared in another module"
      let np := ctorVal.numParams
      let nf := ctorVal.numFields
      unless arity ≥ np + 1 + 2 * nf do return .error "arity smaller than the constructor telescope"
      let neq := arity - (np + 1 + 2 * nf)
      unless neq ≥ 1 do return .error "per-constructor noConfusion has no equation hypothesis"
      -- Verify on distinct field telescopes that the equation binders are Props and include an
      -- Eq/HEq between the two constructor applications.
      let perCtorGuard ← Meta.forallBoundedTelescope ci.type (some (np + 1 + 2 * nf + neq)) fun allEq _ => do
        if allEq.size != np + 1 + 2 * nf + neq then return false
        let ps := allEq.extract 0 np
        let f1 := allEq.extract (np + 1) (np + 1 + nf)
        let f2 := allEq.extract (np + 1 + nf) (np + 1 + 2 * nf)
        let mut found := false
        for i in [np + 1 + 2 * nf : allEq.size] do
          let ty ← Meta.inferType allEq[i]!
          unless ← Meta.isProp ty do return false
          let t ← Meta.whnf ty
          let checkPair (x y : Expr) : Bool :=
            x.isAppOf ctorName && y.isAppOf ctorName &&
            x.getAppArgs == ps ++ f1 && y.getAppArgs == ps ++ f2
          if let some (_, x, y) := t.eq? then
            if checkPair x y then found := true
          if let some (_, x, _, y) := t.heq? then
            if isToolchainConst (← getEnv) toolchainProv ``HEq && checkPair x y then found := true
        return found
      unless perCtorGuard do
        return .error "per-constructor noConfusion lacks a Prop equation hypothesis between the compared constructor applications"
      Meta.forallBoundedTelescope ci.type (some (np + 1 + nf)) fun xs rest => do
        unless xs.size == np + 1 + nf do return .error "too few binders"
        let fs := xs.extract (np + 1) (np + 1 + nf)
        let rest' ← Meta.instantiateForall rest fs
        Meta.forallBoundedTelescope rest' (some (neq + 1)) fun eqk res => do
          unless eqk.size == neq + 1 do return .error "too few equation binders"
          let k := eqk[neq]!
          unless ← Meta.isDefEq res xs[np]! do return .error "result type is not the motive"
          let kTy ← Meta.inferType k
          Meta.forallBoundedTelescope kTy (some fields) fun qs kRes => do
            unless qs.size == fields do return .error "continuation arity differs from the tag"
            for q in qs do
              unless ← Meta.isProp (← Meta.inferType q) do
                return .error "continuation argument is not a Prop"
            unless ← Meta.isDefEq kRes xs[np]! do return .error "continuation does not return the motive"
            let lhs := mkAppN (mkConst n us) (xs ++ fs ++ eqk)
            let rhs := mkAppN k qs
            let ty ← Meta.inferType lhs
            let lvl ← Meta.getLevel ty
            let allFvars := xs ++ eqk ++ qs
            let eqTy := mkApp3 (mkConst ``Eq [lvl]) ty lhs rhs
            let thmTy ← Meta.mkForallFVars allFvars eqTy
            let pf ← Meta.mkLambdaFVars allFvars (mkApp2 (mkConst ``Eq.refl [lvl]) ty lhs)
            return .ok #[(thmTy, pf)]
    | .regular arity lhsPos rhsPos =>
      let .str indName "noConfusion" := n | return Except.error "noConfusion tag on a non-noConfusion name"
      let some (.inductInfo indVal) := (← getEnv).find? indName | return .error s!"{indName} is not an inductive type"
      unless origin? (← getEnv) indName == origin? (← getEnv) n do return .error "inductive type declared in another module"
      let np := indVal.numParams
      let ni := indVal.numIndices
      let w := np + ni + 1
      unless arity == 1 + 3 * w && lhsPos == 1 + np + ni && rhsPos == 1 + 2 * np + 2 * ni + 1 do
        return .error "noConfusion shape information differs from the inductive type"
      -- Distinct constructors are unreachable only if a toolchain equation hypothesis between the
      -- two compared arguments is among the hypotheses.
      let guardOk ← Meta.forallBoundedTelescope ci.type (some arity) fun xs _ => do
        if xs.size != arity then return false
        let a := xs[lhsPos]!
        let b := xs[rhsPos]!
        let mut found := false
        for i in [1 + 2 * w : arity] do
          let ty ← Meta.inferType xs[i]!
          unless ← Meta.isProp ty do return false
          let t ← Meta.whnf ty
          if let some (_, x, y) := t.eq? then
            if x == a && y == b then found := true
          if let some (_, x, _, y) := t.heq? then
            if isToolchainConst (← getEnv) toolchainProv ``HEq && x == a && y == b then found := true
        return found
      unless guardOk do return .error "no equation hypothesis between the compared arguments"
      let mut obligations := #[]
      for ctor in indVal.ctors do
        let some (.ctorInfo ctorVal) := (← getEnv).find? ctor | return .error s!"missing constructor {ctor}"
        let r ← Meta.forallBoundedTelescope ci.type (some 1) fun pP rest => do
          unless pP.size == 1 do return Except.error "missing motive"
          let majorTy ← Meta.forallBoundedTelescope rest (some w) fun xs1 _ => do
            if xs1.size != w then return none
            return some (← Meta.inferType xs1[w - 1]!)
          let some majorTy := majorTy | return .error "too few binders"
          let .const iName ls := majorTy.getAppFn | return .error "compared argument is not an inductive application"
          unless iName == indName do return .error "compared argument has an unexpected type"
          Meta.forallBoundedTelescope rest (some np) fun ps _ => do
            unless ps.size == np do return .error "too few parameters"
            let ctorTy ← Meta.instantiateForall (ctorVal.type.instantiateLevelParams ctorVal.levelParams ls) ps
            Meta.forallBoundedTelescope ctorTy (some ctorVal.numFields) fun fs ctorRes => do
              unless fs.size == ctorVal.numFields do return .error "constructor arity mismatch"
              let is' := ctorRes.getAppArgs.extract np (np + ni)
              let major := mkAppN (mkConst ctor ls) (ps ++ fs)
              let xsVal := ps ++ is' ++ #[major]
              let rest' ← Meta.instantiateForall rest (xsVal ++ xsVal)
              let neq := arity - 1 - 2 * w
              Meta.forallBoundedTelescope rest' (some (neq + 1)) fun eqk res => do
                unless eqk.size == neq + 1 do return .error "too few equation binders"
                let k := eqk[neq]!
                let nonProp ← fs.foldlM (init := 0) fun c f => do
                  return if ← Meta.isProp (← Meta.inferType f) then c else c + 1
                let kTy ← Meta.inferType k
                Meta.forallBoundedTelescope kTy (some nonProp) fun qs kRes => do
                  unless qs.size == nonProp do return .error "continuation arity differs from the non-Prop fields"
                  for q in qs do
                    unless ← Meta.isProp (← Meta.inferType q) do
                      return .error "continuation argument is not a Prop"
                  unless ← Meta.isDefEq kRes pP[0]! do return .error "continuation does not return the motive"
                  unless ← Meta.isDefEq res pP[0]! do return .error "result type is not the motive"
                  let lhs := mkAppN (mkConst n us) (pP ++ xsVal ++ xsVal ++ eqk)
                  let rhs := mkAppN k qs
                  let ty ← Meta.inferType lhs
                  let lvl ← Meta.getLevel ty
                  let allFvars := pP ++ ps ++ fs ++ eqk ++ qs
                  let eqTy := mkApp3 (mkConst ``Eq [lvl]) ty lhs rhs
                  let thmTy ← Meta.mkForallFVars allFvars eqTy
                  let pf ← Meta.mkLambdaFVars allFvars (mkApp2 (mkConst ``Eq.refl [lvl]) ty lhs)
                  return .ok (thmTy, pf)
        match r with
        | .error e => return .error e
        | .ok ob => obligations := obligations.push ob
      return .ok obligations) (heartbeats := 400000)) <|> pure (.error "meta-level construction failed")
  match res with
  | .error e => return .error e
  | .ok obligations =>
    let mut confirmed := 0
    for (ty, pf) in obligations do
      unless ← kernelAccepts env lparams ty pf budget do
        return .error "kernel refuses a constructor equation of the compiled noConfusion semantics"
      confirmed := confirmed + 1
    return .ok confirmed

/-- Names that `sparseCasesOn` tags legitimately: `<Ctor>.elim` constructor eliminators and
`_sparseCasesOn_<i>` auxiliary declarations, both in the module of their inductive type. -/
def sparseCasesOnNameOk (env : Environment) (n : Name) : Bool :=
  match n with
  | .str ctor "elim" =>
    match env.find? ctor with
    | some (.ctorInfo _) => true
    | _ => false
  | .str _ s => s.startsWith "_sparseCasesOn"
  | _ => false

/-! ## Hardcoded compiler-intrinsic names and pipeline fingerprints -/

/-- Constant names whose semantics are hardcoded in Lean 4.34.1's LCNF/IR compiler
(`ConstantFold.builtinFolders`, `builtinRuntimeTypes`, `ToLCNF.visitApp`, `ToMono`, `ExplicitRC`,
`ToImpureType`, `AuxRecursor`, and foundational/native axioms) by name alone without checking
defining-module provenance. No non-toolchain module may declare any of these names. -/
def compilerReservedNames : NameSet := Id.run do
  let mut s : NameSet := {}
  for (k, _) in Compiler.LCNF.Simp.ConstantFold.builtinFolders.toList do
    s := s.insert k
  for k in Compiler.LCNF.builtinRuntimeTypes do
    s := s.insert k
  let extras : Array Name := #[
    ``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind, ``Quot.lcInv,
    ``Eq, ``Eq.refl, ``Eq.rec, ``Eq.recOn, ``Eq.ndrec, ``Eq.ndrec_symm, ``Eq.ndrecOn,
    ``HEq, ``HEq.refl, ``HEq.rec, ``HEq.ndrec,
    ``And, ``And.rec, ``Iff, ``Iff.rec, ``False, ``False.rec, ``Empty, ``Empty.rec,
    ``lcUnreachable, ``lcProof, ``lcCast, ``lcErased, ``lcAny, ``lcVoid,
    ``Decidable, ``Decidable.isTrue, ``Decidable.isFalse, ``Decidable.decide,
    ``Bool, ``Bool.true, ``Bool.false,
    ``Nat.zero, ``Nat.succ, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd,
    ``Nat.mod, ``Nat.div, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor,
    ``Nat.shiftLeft, ``Nat.shiftRight, ``String.ofList,
    ``Int.ofNat, ``Int.negSucc, ``Int.natAbs, ``Int.decLt,
    ``List, ``List.nil, ``List.cons,
    ``Array.mkEmpty, ``Array.push, ``Array.toList,
    ``Array.getInternal, ``Array.getInternalBorrowed,
    ``Array.get!Internal, ``Array.get!InternalBorrowed,
    ``Array.uget, ``Array.ugetBorrowed,
    ``ByteArray.data, ``FloatArray.data, ``String.toByteArray,
    ``Float.toModel, ``Float32.toModel,
    ``Thunk.get, ``Task.pure, ``Task.get,
    ``Char, ``Char.ofNat, ``Char.toNat,
    ``UInt8.toBitVec, ``UInt16.toBitVec, ``UInt32.toBitVec, ``UInt64.toBitVec, ``USize.toBitVec,
    ``OfNat, ``OfNat.ofNat,
    ``sorryAx, ``propext, ``Quot.sound, ``Classical.choice,
    ``Lean.ofReduceBool, ``Lean.ofReduceNat, ``Lean.trustCompiler
  ]
  for k in extras do s := s.insert k
  return s

/-- The three toolchain `unsafe` borrowed-array helpers emitted directly by `LCNF.ExplicitRC`. -/
def compilerBorrowedUnsafeIntrinsics : NameSet :=
  NameSet.empty
    |>.insert ``Array.getInternalBorrowed
    |>.insert ``Array.get!InternalBorrowed
    |>.insert ``Array.ugetBorrowed

/-- Order-sensitive structural fingerprint of a `PassManager` (phase lists, names, occurrences, phases). -/
def passManagerFingerprint (pm : Compiler.LCNF.PassManager) :
    Array (Array (Name × Nat × Nat × Nat)) :=
  let phaseTag : Compiler.LCNF.Phase → Nat
    | .base => 0 | .mono => 1 | .impure => 2
  let fp (ps : Array Compiler.LCNF.Pass) :=
    ps.map fun p => (p.name, p.occurrence, phaseTag p.phase, phaseTag p.phaseOut)
  #[fp pm.basePasses, fp pm.monoPasses, fp pm.monoPassesNoLambda, fp pm.impurePasses]

def builtinFolderKeySet : NameSet :=
  Compiler.LCNF.Simp.ConstantFold.builtinFolders.toList.foldl (fun s (k, _) => s.insert k) {}

/-! ## Native-evaluation axioms -/

def nativeBuiltinAxioms : List Name := [``Lean.ofReduceBool, ``Lean.ofReduceNat, ``Lean.trustCompiler]

def hasNativeComponent (n : Name) : Bool :=
  n.components.any (· == `_native)

/-! ## Source scan -/

def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\'' || c == '!' || c == '?' || c == '.'

/-- Try to skip a Lean `Char` literal starting at index `i` (where `cs[i] == '\''`).
Returns the index immediately past the closing quote, or `none` if no valid char literal starts here. -/
def skipCharLit (cs : Array Char) (i : Nat) : Option Nat := Id.run do
  if i + 2 >= cs.size then return none
  let c1 := cs[i + 1]!
  if c1 == '\n' || c1 == '\'' then return none
  if c1 == '\\' then
    -- Escaped char literal: `'\''`, `'\"'`, `'\\'`, `'\n'`, `'\xNN'`, `'\uNNNN'` (bounded length).
    let mut j := i + 3
    for _ in [0:10] do
      if h : j < cs.size then
        let cj := cs[j]
        if cj == '\'' then return some (j + 1)
        if cj == '\n' then return none
        j := j + 1
      else return none
    return none
  else
    if cs[i + 2]! == '\'' then return some (i + 3) else return none

/-- Try to match a raw string opening `r#*"` starting at index `i` (where `cs[i] == 'r'` and
preceded by a non-identifier boundary). Returns `(numHashes, nextIndex)` if matched. -/
def matchRawStrStart (cs : Array Char) (i : Nat) : Option (Nat × Nat) := Id.run do
  let mut j := i + 1
  let mut hashes := 0
  for _ in [0:cs.size] do
    if h : j < cs.size then
      if cs[j] == '#' then
        hashes := hashes + 1
        j := j + 1
      else break
    else break
  -- `r"..."` (no hashes) is a raw string too: no escapes, so `r"\"` ends at its second quote.
  if h : j < cs.size then
    if cs[j] == '"' then return some (hashes, j + 1)
  return none

/-- Check whether `cs` at index `i` has `"` followed by `hashes` `#` characters. -/
def matchRawStrEnd (cs : Array Char) (i hashes : Nat) : Bool := Id.run do
  if i + hashes >= cs.size then return false
  if cs[i]! != '"' then return false
  for k in [0:hashes] do
    if cs[i + 1 + k]! != '#' then return false
  return true

/-- Strip line (`--`) and nested block (`/- ... -/`) comments from Lean source text, preserving
everything else. Used as a fail-closed fallback when a file declares custom `interpolatedStr` syntax. -/
def stripComments (text : String) : String := Id.run do
  let cs := text.toList.toArray
  let mut out : Array Char := #[]
  let mut i := 0
  let mut depth := 0
  let mut inLine := false
  for _ in [0:cs.size + 1] do
    if h : i < cs.size then
      let c := cs[i]
      let d? := cs[i + 1]?
      if inLine then
        if c == '\n' then inLine := false; out := out.push '\n'
        i := i + 1
      else if depth > 0 then
        if c == '/' && d? == some '-' then depth := depth + 1; i := i + 2
        else if c == '-' && d? == some '/' then depth := depth - 1; i := i + 2
        else i := i + 1
      else
        if c == '-' && d? == some '-' then inLine := true; i := i + 2
        else if c == '/' && d? == some '-' then depth := 1; i := i + 2
        else out := out.push c; i := i + 1
    else break
  return String.ofList out.toList

/-- Identifier tokens of Lean source text outside comments and plain/raw string literals, while
handling single-quoted `Char` literals and descending into `{...}` expressions inside Lean's
interpolated strings (`s!"..."`, `s! "..."`, `m!"..."`, `f!"..."`, `println! "..."`,
`Macro.trace[...] "..."`, and any `<ident>!"..."` macro). Returns `(tokens, balanced)` where
`balanced` is `false` if scanning reached EOF inside an unclosed string, raw string, comment,
guillemet, or interpolation state (fail-closed guard against lexer desynchronization). -/
def scanIdents (text : String) : Array String × Bool := Id.run do
  let cs := text.toList.toArray
  let mut acc : Array String := #[]
  let mut cur : List Char := []
  let mut lastTok : String := ""
  let mut inMacroTrace := false
  let mut i := 0
  let mut depth := 0
  let mut inLine := false
  let mut inStr := false
  let mut inInterpStr := false
  let mut interpStack : List Nat := []
  let mut rawHashes : Option Nat := none
  let mut inGuil := false
  for _ in [0:cs.size + 1] do
    if h : i < cs.size then
      let c := cs[i]
      let d? := cs[i + 1]?
      if inLine then
        if c == '\n' then inLine := false
        i := i + 1
      else if depth > 0 then
        if c == '/' && d? == some '-' then depth := depth + 1; i := i + 2
        else if c == '-' && d? == some '/' then depth := depth - 1; i := i + 2
        else i := i + 1
      else if let some nh := rawHashes then
        if matchRawStrEnd cs i nh then
          rawHashes := none
          lastTok := "\""
          inMacroTrace := false
          i := i + 1 + nh
        else
          i := i + 1
      else if inStr then
        if c == '\\' then i := i + 2
        else if c == '"' then
          inStr := false
          inInterpStr := false
          lastTok := "\""
          inMacroTrace := false
          i := i + 1
        else if inInterpStr && c == '{' then
          inStr := false
          inInterpStr := false
          lastTok := "{"
          inMacroTrace := false
          interpStack := 0 :: interpStack
          i := i + 1
        else
          i := i + 1
      else if inGuil then
        if c == '»' then inGuil := false else cur := c :: cur
        i := i + 1
      else
        -- Check raw string `r#*"..."#*` at token boundary.
        if cur.isEmpty && c == 'r' then
          if let some (nh, nextI) := matchRawStrStart cs i then
            rawHashes := some nh
            i := nextI
            continue
        -- Check `Char` literal `'c'` / `'\...'` at token boundary (never breaks `foo'`).
        if cur.isEmpty && c == '\'' then
          if let some nextI := skipCharLit cs i then
            lastTok := "'"
            inMacroTrace := false
            i := nextI
            continue
        let isCommentStart := (c == '-' && d? == some '-') || (c == '/' && d? == some '-')
        let isStart := isCommentStart || c == '"'
        if isStart || !(isIdentChar c || c == '«') then
          if !cur.isEmpty then
            let tok := String.ofList cur.reverse
            acc := acc.push tok
            lastTok := tok
            if tok == "Macro.trace" then inMacroTrace := true
            else if !inMacroTrace then inMacroTrace := false
            cur := []
        if c == '-' && d? == some '-' then inLine := true; i := i + 2
        else if c == '/' && d? == some '-' then depth := 1; i := i + 2
        else if c == '"' then
          let isInterpOpen :=
            (lastTok.endsWith "!" && lastTok.length > 1) ||
            (lastTok == "]" && inMacroTrace)
          inStr := true
          inInterpStr := isInterpOpen
          inMacroTrace := false
          i := i + 1
        else if c == '«' then inGuil := true; i := i + 1
        else if c == '{' && !interpStack.isEmpty then
          match interpStack with
          | d :: rest => interpStack := (d + 1) :: rest
          | [] => pure ()
          lastTok := "{"
          inMacroTrace := false
          i := i + 1
        else if c == '}' && !interpStack.isEmpty then
          match interpStack with
          | 0 :: rest =>
            interpStack := rest
            inStr := true
            inInterpStr := true
            lastTok := "}"
            inMacroTrace := false
          | (d + 1) :: rest =>
            interpStack := d :: rest
            lastTok := "}"
            inMacroTrace := false
          | [] => pure ()
          i := i + 1
        else
          if isIdentChar c then
            cur := c :: cur
          else if !c.isWhitespace then
            let cs1 := String.singleton c
            if c == '[' then
              inMacroTrace := (lastTok == "Macro.trace")
            else if c != ']' then
              inMacroTrace := false
            lastTok := cs1
          i := i + 1
    else break
  if !cur.isEmpty then acc := acc.push (String.ofList cur.reverse)
  let balanced := !inStr && rawHashes.isNone && depth == 0 && !inGuil && interpStack.isEmpty
  return (acc, balanced)

def forbiddenSourceIdentifier (tok : String) : Bool :=
  (tok.splitOn "_unsafe_rec").length > 1

/-! ## The audit -/

/-- Structural axiom-policy membership: `n` and `m` must be component-wise equal
to a strictly parsed policy entry (never compared through `Name.toString`), and
`n` must itself be a well-formed user declaration name (`ammkrn/nanoda_lib#94`).
-/
def structuredAxiomAllowed (policy : Array (Name × Name)) (n m : Name) : Bool :=
  nameComponentsWellFormed .userDecl n && validModuleName m &&
    policy.any fun (pn, pm) => pn == n && pm == m

def toolchainAllowedAxiom (L : Loaded) (n m : Name)
    (allowClassical : Bool := L.req.allowClassicalChoice) : Bool :=
  L.toolchainProv.contains m && structuredAxiomAllowed L.req.axiomPolicy n m &&
    (allowClassical || n == ``propext || n == ``Quot.sound)

/-- Well-formed native-evaluation axiom: generated name shape and type exactly
`@Eq.{1} Bool e Bool.true` with `Eq`, `Bool`, `Bool.true` from verified toolchain modules and a
closed `e` that is not the literal `Bool.false`. -/
def wellFormedNativeAxiom (L : Loaded) (ci : ConstantInfo) : Option Expr := do
  guard (hasNativeComponent ci.name)
  let .str _ last := ci.name | none
  guard (last.startsWith "ax_")
  guard ci.levelParams.isEmpty
  let ty := ci.type
  guard (ty.isAppOfArity ``Eq 3)
  let .const _ [lvl] := ty.getAppFn | none
  guard (lvl == Level.one)
  let args := ty.getAppArgs
  guard (args[0]! == mkConst ``Bool)
  guard (args[2]! == mkConst ``Bool.true)
  for c in [``Eq, ``Bool, ``Bool.true] do
    let m ← origin? L.env c
    guard (L.toolchainProv.contains m)
  let e := args[1]!
  guard (isClosedExpr e)
  guard (e != mkConst ``Bool.false)
  return e

/-- Bounded `Meta.whnf` cost gate (all transparency, no smart unfolding, fresh caches), then the
kernel on both polarities. -/
def recheckNative (L : Loaded) (n : Name) (e : Expr) : AuditM Unit := do
  unless L.dynamicOk do
    modify fun (s : AuditState) => { s with provisionalNative := s.provisionalNative.insert n }
    return
  let hb := L.req.nativeHeartbeats
  let value ← (show IO (Option Expr) from do
    try
      runMeta L.env (do
        let r ← Meta.withTransparency .all (Meta.whnf e)
        return some r) (heartbeats := hb)
    catch _ => pure none)
  let litTrue := mkConst ``Bool.true
  let litFalse := mkConst ``Bool.false
  match value with
  | some v =>
    if v == litTrue || v == litFalse then
      let mkEqTy (b : Expr) := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) e b
      let refl (b : Expr) := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) b
      if ← kernelAccepts L.env [] (mkEqTy litFalse) (refl litFalse) hb then
        report "unapprovedAxiom" n ((origin? L.env n).getD .anonymous)
          "forged native-evaluation axiom: the kernel proves the opposite polarity"
        return
      if ← kernelAccepts L.env [] (mkEqTy litTrue) (refl litTrue) hb then
        modify fun (s : AuditState) => { s with kernelConfirmedNative := s.kernelConfirmedNative.insert n }
        return
  | none => pure ()
  modify fun (s : AuditState) => { s with provisionalNative := s.provisionalNative.insert n }

def isFoundationalAxiomName (n : Name) : Bool :=
  n == ``propext || n == ``Quot.sound || n == ``Classical.choice

/-- Axiom policy for one reached axiom. `localOk` admits file-local test axioms. -/
def checkAxiom (L : Loaded) (ci : ConstantInfo) (m : Name) (localOk : Name → Bool)
    (allowClassical : Bool := L.req.allowClassicalChoice) : AuditM Unit := do
  let n := ci.name
  if n == ``sorryAx then
    report "sorryAxiomReached" n m "incomplete proof (sorryAx)"
    return
  if toolchainAllowedAxiom L n m allowClassical then
    modify fun (s : AuditState) => { s with reachedAxioms := s.reachedAxioms.insert n }
    return
  if isFoundationalAxiomName n && !L.toolchainProv.contains m then
    report "unapprovedAxiom" n m "non-toolchain re-declaration of foundational axiom"
    return
  if n == ``Classical.choice && !allowClassical then
    report "unapprovedAxiom" n m "Classical.choice is forbidden under constructive policy"
    return
  if nativeBuiltinAxioms.contains n then
    if L.toolchainProv.contains m then
      if L.req.allowProvisionalNative then
        modify fun (s : AuditState) => { s with provisionalNative := s.provisionalNative.insert n }
      else
        report "nativeDecideReached" n m "native evaluation axiom (trust-gating audits reject native evaluation)"
    else
      report "unapprovedAxiom" n m "native-evaluation axiom name declared outside the toolchain"
    return
  if hasNativeComponent n then
    match wellFormedNativeAxiom L ci with
    | some e =>
      modify fun (s : AuditState) => { s with nativeAxioms := s.nativeAxioms.insert n }
      if L.req.allowProvisionalNative then
        recheckNative L n e
      else
        report "nativeDecideReached" n m "native_decide axiom (trust-gating audits reject native evaluation)"
    | none => report "unapprovedAxiom" n m "malformed or spoofed native-evaluation axiom"
    return
  if n.getRoot == `Assumptions && m.getRoot != `Assumptions then
    report "unapprovedAxiom" n m "foreign Assumptions.* axiom declared outside Assumptions.* module"
    return
  if localOk m then
    modify fun (s : AuditState) => { s with localAxioms := s.localAxioms.insert n }
    return
  report "unapprovedAxiom" n m "axiom outside the locked toolchain policy"

/-- Does `c` name a recursion/fixpoint combinator emitted by Lean's equation compiler? -/
def isRecursionCombinator (env : Environment) (c : Name) : Bool :=
  c == ``WellFounded.fix || c == ``WellFounded.Nat.fix || c == ``WellFounded.fixF ||
  c == ``Acc.rec || (`Lean.Order).isPrefixOf c ||
  (match c with
   | .str p s =>
     -- Structural recursion is encoded through the inductive type's `brecOn`/`binductionOn`; a
     -- bare recursor (`T.rec`) in a parent is not something the equation compiler emits.
     (s == "brecOn" || s.startsWith "brecOn_" || s == "binductionOn") &&
       (env.find? p matches some (.inductInfo _))
   | _ => false)

/-- Does `parentCi`'s body (or its same-module `_unary` / `_mutual` helper) use a recursion
combinator, as every equation-compiler parent of a genuine `_unsafe_rec` companion does? -/
def parentUsesRecursionCombinator (env : Environment) (parent : Name) (parentCi : ConstantInfo)
    (recMod : Option Name) : Bool := Id.run do
  let checkCi (ci : ConstantInfo) : Bool :=
    match ci.value? (allowOpaque := true) with
    | some v => v.getUsedConstants.any (isRecursionCombinator env)
    | none => false
  if checkCi parentCi then return true
  for suffix in #["_unary", "_mutual"] do
    let helper := parent.str suffix
    if origin? env helper == recMod then
      if let some hci := env.find? helper then
        if checkCi hci then return true
  return false

/-- Memoized DAG collector of all `Nat`/`String` literals occurring in `e` (total, fuel-bounded;
returns `none` on fuel exhaustion so callers fail closed). -/
def exprLiterals (e : Expr) (acc : Std.HashSet Literal) (seen0 : Std.HashSet Expr)
    (fuel : Nat := 200000) : Option (Std.HashSet Literal × Std.HashSet Expr) := Id.run do
  let mut lits := acc
  let mut seen := seen0
  let mut stack : List Expr := [e]
  let mut done := false
  for _ in [0:fuel] do
    match stack with
    | [] => done := true; break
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
  if done then return some (lits, seen) else return none

/-- Strip leading lambdas from an expression (total, fuel-bounded). -/
def stripLeadingLams (e : Expr) (fuel : Nat := 256) : Expr × Nat :=
  let rec go (cur : Expr) (n : Nat) : Nat → Expr × Nat
    | 0 => (cur, n)
    | k + 1 =>
      match cur with
      | .lam _ _ b _ => go b (n + 1) k
      | _ => (cur, n)
  go e 0 fuel

/-- Is `ci` a genuine equation-compiler code-generation companion `p._unsafe_rec`? -/
def genuineCompanion (L : Loaded) (ci : ConstantInfo) : Except String Unit := do
  let .str parent "_unsafe_rec" := ci.name | throw "not a companion name"
  if (match parent with | .str _ "_unsafe_rec" => true | _ => false) then
    throw "nested _unsafe_rec companion"
  unless ci.isPartial && !ci.isUnsafe do throw "companion is not a safe partial definition"
  let some parentCi := L.env.find? parent | throw s!"companion without parent {parent}"
  unless parentCi matches .defnInfo _ do
    throw s!"companion parent {parent} is not a definition (partial def or forged sibling)"
  if parentCi.isUnsafe || parentCi.isPartial then throw s!"companion parent {parent} is unsafe/partial"
  unless ci.type == parentCi.type && ci.levelParams == parentCi.levelParams do
    throw "companion type/universe parameters differ from its parent"
  unless declIsClosed ci do throw "companion is not a closed declaration"
  -- Mutual-block symmetry: the companion block is exactly the parent block with
  -- every member suffixed by `_unsafe_rec`, and every member's parent is a safe
  -- same-module definition.
  let .defnInfo cv := ci | throw "companion is not a definition"
  let .defnInfo pv := parentCi | throw s!"companion parent {parent} is not a definition"
  unless cv.all.contains ci.name && cv.all == pv.all.map (·.str "_unsafe_rec") do
    throw "companion mutual block is not the parent mutual block suffixed by _unsafe_rec"
  let recMod0 := origin? L.env ci.name
  for comp in cv.all do
    unless origin? L.env comp == recMod0 do
      throw s!"companion mutual block member {comp} has foreign module origin"
  for member in pv.all do
    match L.env.find? member with
    | some (.defnInfo mv) =>
      unless mv.safety == .safe && origin? L.env member == recMod0 && mv.all == pv.all do
        throw s!"companion mutual block member {member} is not a safe same-module definition"
    | _ => throw s!"companion mutual block member {member} is not a definition"
  let recMod := origin? L.env ci.name
  unless recMod.isSome && origin? L.env parent == recMod do
    throw "companion and parent are declared in different modules"
  unless parentUsesRecursionCombinator L.env parent parentCi recMod do
    throw s!"companion parent {parent} does not use a recursion combinator"
  let some body := ci.value? (allowOpaque := true) | throw "companion has no body"
  unless body.getUsedConstants.any (fun c =>
      (match c with | .str _ "_unsafe_rec" => true | _ => false) &&
      origin? L.env c == recMod) do
    throw "companion body is not recursive through a same-module _unsafe_rec"
  -- No foreign `_unsafe_rec`: every companion the body calls belongs to its own
  -- mutual block.
  for c in body.getUsedConstants do
    if (match c with | .str _ "_unsafe_rec" => true | _ => false) && !cv.all.contains c then
      throw s!"companion body calls foreign _unsafe_rec companion {c}"
  -- Every non-companion constant and literal in the companion's body must already occur in the
  -- parent's same-module transitive kernel closure (preventing forged companions on a parent
  -- that merely invokes a recursion combinator with a different RHS).
  let mut visited : NameSet := NameSet.empty.insert parent
  let mut pending : List Name := [parent]
  let mut pConsts : NameSet := NameSet.empty.insert parent
  let mut pLits : Std.HashSet Literal := {}
  let mut litSeen : Std.HashSet Expr := {}
  let mut bfsDone := false
  for _ in [0:16384] do
    match pending with
    | [] => bfsDone := true; break
    | cur :: rest =>
      pending := rest
      if let some xci := L.env.find? cur then
        if let some xv := xci.value? (allowOpaque := true) then
          match exprLiterals xv pLits litSeen with
          | some (l', s') => pLits := l'; litSeen := s'
          | none => throw "companion parent literal scan exhausted its fuel"
          for c in xv.getUsedConstants do
            pConsts := pConsts.insert c
            if !visited.contains c && origin? L.env c == recMod then
              visited := visited.insert c
              pending := c :: pending
  unless bfsDone do throw "companion parent closure scan exhausted its fuel"
  for c in body.getUsedConstants do
    unless pConsts.contains c || (match c with | .str _ "_unsafe_rec" => true | _ => false) do
      throw s!"companion introduces constant {c} absent from parent closure"
  let some (cLits, _) := exprLiterals body {} {}
    | throw "companion body literal scan exhausted its fuel"
  for l in cLits do
    unless pLits.contains l do
      throw s!"companion introduces literal {reprStr l} absent from parent closure"

/-- Bounded transitive reachability check: can `roots` reach `target` in `env` via `declEdges`?
Fails closed (`true`) on fuel exhaustion so circular theorem-over-theorem proofs are rejected. -/
def reachesTargetConst (env : Environment) (roots : NameSet) (target : Name) (fuel : Nat) : Bool := Id.run do
  if roots.contains target then return true
  let mut visited := roots
  let mut pending := roots.toList
  for _ in [0:fuel] do
    match pending with
    | [] => return false
    | cur :: rest =>
      pending := rest
      if cur == target then return true
      let some ci := env.find? cur | continue
      for d in declEdges ci do
        if d == target then return true
        unless visited.contains d do
          visited := visited.insert d
          pending := d :: pending
  return true

/-- A lazily realized reserved theorem (`.eq_def`, `.eq_1`, ...) may be stored by several audited
modules with different proofs of the same statement; the environment keeps one of them. Another
copy is accepted only if it is a theorem with the same statement and universe parameters whose own
proof is non-circular (neither directly nor transitively reaching `n`) and accepted by the kernel;
its proof's dependencies are then audited as additional roots. -/
def reservedTheoremCopyOk (env : Environment) (n : Name) (stored ci : ConstantInfo) : IO Bool := do
  unless isReservedName env n do return false
  let .thmInfo sv := stored | return false
  let .thmInfo cv := ci | return false
  unless sv.type == cv.type && sv.levelParams == cv.levelParams && declIsClosed ci do return false
  -- Refuse direct or transitive circular self-proofs (`n` is already in `env`).
  let valEdges := exprEdges cv.value {}
  if reachesTargetConst env valEdges n (envConstantCount env + 64) then return false
  -- Defense-in-depth (`A1-1`): never hand a duplicate reserved theorem copy reaching a
  -- kernel-native evaluator (`Lean.reduceBool` / `Lean.reduceNat`) to `kernelAccepts`.
  let (nativeReach, _) := reachesNativeEvaluator env (declEdges ci).toArray {} (envConstantCount env + 64)
  if nativeReach then return false
  kernelAccepts env cv.levelParams cv.type cv.value 100000

def shareCommonRoots : NameSet :=
  [`ShareCommon, `MonadShareCommon, `withShareCommon, `shareCommonM,
   `ShareCommonT, `ShareCommonM, `StateFactoryBuilder, `StateFactory].foldl (·.insert ·) {}

def hasShareCommonExternSym (s : String) : Bool :=
  (s.splitOn "lean_sharecommon").length > 1 || (s.splitOn "lean_state_sharecommon").length > 1

def externDataMentionsShareCommon (d : ExternAttrData) : Bool :=
  d.entries.any fun | .standard _ fn | .inline _ fn => hasShareCommonExternSym fn | _ => false

def isShareCommonNamePure (n : Name) : Bool :=
  n == `Init.ShareCommon || (`Init.ShareCommon).isPrefixOf n || shareCommonRoots.contains n.getRoot ||
  n.components.any fun | .str .anonymous s => shareCommonRoots.contains (Name.mkSimple s) || hasShareCommonExternSym s | _ => false

def isShareCommonName (env : Environment) (n : Name) : Bool :=
  origin? env n == some `Init.ShareCommon || isShareCommonNamePure n

def namePartsAcc : Name → List (String ⊕ Nat) → List (String ⊕ Nat)
  | .anonymous, acc => acc | .str p s, acc => namePartsAcc p (.inl s :: acc) | .num p k, acc => namePartsAcc p (.inr k :: acc)

def partsToName (ps : List (String ⊕ Nat)) : Name :=
  ps.foldl (fun acc x => match x with | .inl s => acc.str s | .inr k => acc.num k) .anonymous

def hasPrivateMention (ps : List (String ⊕ Nat)) : Bool :=
  ps.any fun | .inl s => s == "_private" || s.startsWith "_private." || (s.splitOn "._private").length > 1 | .inr _ => false

def parseStrictPrivate (ps : List (String ⊕ Nat)) : Option (Name × Name) := do
  let .inl "_private" :: rest := ps | none
  let rec splitMod (ms : List String) : List (String ⊕ Nat) → Option (List String × List (String ⊕ Nat))
    | .inl s :: xs => splitMod (s :: ms) xs | .inr 0 :: xs => some (ms.reverse, xs) | _ => none
  let (ms, tail) ← splitMod [] rest
  guard (!ms.isEmpty && !tail.isEmpty && !hasPrivateMention tail && tail.all Sum.isLeft)
  let modName := ms.foldl Name.str .anonymous
  guard (validModuleName modName)
  return (modName, partsToName tail)

def parseDecSuffix? (s pfx : String) : Option Nat :=
  if s.startsWith pfx then
    let t := (s.drop pfx.length).toString
    if !t.isEmpty && t.toList.all Char.isDigit then t.toNat? else none
  else none

def isIRAuxSuffix (s : String) : Bool :=
  s == "_redArg" || s == "_cstage1" || s == "_cstage2" || (parseDecSuffix? s "_boxed_const_").isSome

def stripSpecTail? (seg : List (String ⊕ Nat)) : Option (List (String ⊕ Nat) × Nat) := Id.run do
  let mut rev := seg.reverse; let mut specs := 0
  for _ in [0:6] do
    match rev with
    | .inl s :: r =>
      if isIRAuxSuffix s || s == "_boxed" then rev := r
      else if (parseDecSuffix? s "spec_").isSome then specs := specs + 1; rev := r
      else break
    | _ => break
  if rev.isEmpty then none else some (rev.reverse, specs)

def conclIsEqOf (base : Name) (ty : Expr) : Bool := Id.run do
  let mut cur := ty
  for _ in [0:128] do match cur with | .forallE _ _ b _ => cur := b | _ => break
  cur.isAppOfArity ``Eq 3 && cur.getAppArgs[1]!.getAppFn.isConstOf base

def reservedAlwaysRoots : NameSet := [`Init, `Std, `Lean, `ShareCommon, `Classical, `Quot, `sorryAx].foldl (·.insert ·) {}
def reservedDomainRoots : NameSet := [`Trusted, `Assumptions, `Verify, `CrateVerify].foldl (·.insert ·) {}

def privateUserForbidden (m user : Name) (toolchainNames : Std.HashSet Name) : Bool :=
  let r := user.getRoot
  reservedAlwaysRoots.contains r || (reservedDomainRoots.contains r && m.getRoot != r) ||
  compilerReservedNames.contains user || toolchainNames.contains user || isShareCommonNamePure user

def matcherInfo? (env : Environment) (n : Name) : Option Meta.MatcherInfo :=
  match env.getModuleIdxFor? n with
  | some i => (Meta.Match.Extension.extension.getModuleEntries env i).findSome? fun e => if e.name == n then some e.info else none
  | none => Meta.getMatcherInfoCore? env n

def splitterTypeMatches (mi : Meta.MatcherInfo) (mTy sTy : Expr) : Bool := Id.run do
  let mut (mt, st) := (mTy, sTy)
  for i in [0:mi.numParams + 1 + mi.numDiscrs + mi.altInfos.size] do
    match mt, st with
    | .forallE _ md mb _, .forallE _ sd sb _ =>
      if i < mi.numParams + 1 + mi.numDiscrs && md != sd then return false
      mt := mb; st := sb
    | _, _ => return false
  return mt == st

def isVerifiedTrustedMatchRealization (env : Environment) (m n user : Name) (ci? : Option ConstantInfo) (isIRHelper : Bool) : Bool := Id.run do
  if user.getRoot != `Trusted then return false
  let trustedM? : Name → Option (Meta.MatcherInfo × ConstantInfo)
    | mt@(.str _ ms) => if (parseDecSuffix? ms "match_").any (· >= 1) && (origin? env mt).any (·.getRoot == `Trusted) then
        match matcherInfo? env mt, env.find? mt with | some mi, some mci@(.defnInfo _) => some (mi, mci) | _, _ => none else none
    | _ => none
  match ci?, user, n with
  | some (.axiomInfo _), _, _ | some (.opaqueInfo _), _, _ => return false
  | some ci, .str mt "splitter", _ =>
    return (trustedM? mt).any fun (mi, mci) => (ci matches .defnInfo _) && ci.levelParams == mci.levelParams && splitterTypeMatches mi mci.type ci.type
  | some ci, .str mt last, .str privBase _ =>
    if let some k := parseDecSuffix? last "eq_" then
      return (k >= 1 && (ci matches .thmInfo _) && (trustedM? mt).isSome && (k == 1 || (env.find? (privBase.str s!"eq_{k - 1}")).isSome) && conclIsEqOf mt ci.type)
    else if (parseDecSuffix? last "_sparseCasesOn_").isSome then
      match mt with
      | .str mBase "splitter" => return ((ci matches .defnInfo _) && isSparseCasesOn env n && (trustedM? mBase).isSome && origin? env privBase == some m && (env.find? privBase matches some (.defnInfo _)))
      | _ => return false
    else return false
  | none, _, _ =>
    if !isIRHelper || (IR.findEnvDecl env n).isNone || origin? env n != some m then return false
    let mut (curU, curN, stripped) := (user, n, false)
    for _ in [0:4] do
      match curU, curN with
      | .str pu su, .str pn sn => if su == sn && (isIRAuxSuffix su || su == "_boxed") then curU := pu; curN := pn; stripped := true else break
      | _, _ => break
    match curU with
    | .str mt "splitter" => return (stripped && (trustedM? mt).isSome && origin? env curN == some m && (env.find? curN matches some (.defnInfo _)))
    | _ => return false
  | _, _, _ => return false

def irAuxBaseOwned (env : Environment) (n pMod : Name) (allowSelf : Bool) : Bool := Id.run do
  let owned (x : Name) := origin? env x == some pMod && ((env.find? x).isSome || (IR.findEnvDecl env x).isSome)
  if allowSelf && owned n then return true
  let mut cur := n
  for _ in [0:4] do match cur with | .str p s => if isIRAuxSuffix s then cur := p; if owned cur then return true else break | _ => break
  return false

/-- Structural `_private.<mod>.0.<user>` de-mangling, provenance binding, reserved-root guard, and
closed-set foreign realized-auxiliary check. -/
def checkPrivateName (L : Loaded) (toolchainNames : Std.HashSet Name) (m n : Name)
    (ci? : Option ConstantInfo) (isIRHelper : Bool := false) : AuditM Unit := do
  let parts := namePartsAcc n []
  -- Toolchain-owned names (e.g. private constants in specialization keys) are pinned, not audited.
  unless hasPrivateMention parts && !L.toolchainProv.contains m do return
  modify fun s => { s with privateNamesAudited := s.privateNamesAudited + 1 }
  let env := L.env
  if isIRHelper && parts.contains (.inl "_at_") && (IR.findEnvDecl env n).isSome && origin? env n == some m then
    let (cur, acc) := parts.foldl (init := ([], [])) fun (c, a) x => if x == .inl "_at_" then ([], c.reverse :: a) else (x :: c, a)
    match (cur.reverse :: acc).reverse with
    | head :: tails =>
      if !tails.isEmpty && !head.isEmpty then
        let mut ok := true
        let hName := partsToName head
        if hasPrivateMention head then
          match parseStrictPrivate head with
          | some (hMod, hUser) =>
            if !(L.modIdx.contains hMod && !isShareCommonName env hName && (L.toolchainProv.contains hMod || !privateUserForbidden hMod hUser toolchainNames) && irAuxBaseOwned env hName hMod true) then ok := false
          | none => ok := false
        else if !(head.all Sum.isLeft && !isShareCommonName env hName && ((env.find? hName).isSome || (IR.findEnvDecl env hName).isSome)) then ok := false
        let lastIdx := tails.length - 1; let mut totalSpecs := 0
        for h : idx in [0:tails.length] do
          match stripSpecTail? tails[idx] with
          | none => ok := false
          | some (site, sp) =>
            totalSpecs := totalSpecs + sp; if idx == lastIdx && sp == 0 then ok := false
            let sName := partsToName site
            if hasPrivateMention site then
              match parseStrictPrivate site with
              | some (sMod, sUser) => if !L.modIdx.contains sMod || privateUserForbidden sMod sUser toolchainNames || (idx == lastIdx && sMod != m) || !irAuxBaseOwned env sName sMod true then ok := false
              | none => ok := false
            else if !(site.all Sum.isLeft && !isShareCommonName env sName && ((env.find? sName).isSome || (IR.findEnvDecl env sName).isSome || irAuxBaseOwned env sName m true) && (idx != lastIdx || irAuxBaseOwned env sName m true || !privateUserForbidden m sName toolchainNames)) then ok := false
        if ok && totalSpecs == tails.length then return
    | _ => pure ()
    report "privateNamespaceSpoofed" n m "malformed or spoofed _private _at_ specialization name"; return
  let some (pMod, pUser) := parseStrictPrivate parts | report "privateNamespaceSpoofed" n m "malformed _private name shape"; return
  if pMod == m && isVerifiedTrustedMatchRealization env m n pUser ci? isIRHelper then return
  if privateUserForbidden pMod pUser toolchainNames then report "privateNamespaceSpoofed" n m s!"_private user suffix {pUser} spoofs reserved/toolchain namespace"; return
  if pMod == m then return
  unless L.modIdx.contains pMod do report "privateNamespaceSpoofed" n m s!"_private module {pMod} is not a loaded module"; return
  match ci? with
  | some (.axiomInfo _) | some (.opaqueInfo _) => report "privateNamespaceSpoofed" n m s!"foreign _private axiom/opaque claiming module {pMod}"
  | some ci =>
    let ok := match n with
      | .str base last =>
        origin? env base == some pMod &&
        if let some k := parseDecSuffix? last "match_" then k >= 1 && (ci matches .defnInfo _) && (matcherInfo? env n).isSome && (env.find? base).isSome
        else if let some k := parseDecSuffix? last "eq_" then
          k >= 1 && (ci matches .thmInfo _) && (env.find? base matches some (.defnInfo _)) &&
          (k == 1 || (env.find? (base.str s!"eq_{k - 1}")).isSome) && conclIsEqOf base ci.type
        else if last == "eq_def" then (ci matches .thmInfo _) && (env.find? base matches some (.defnInfo _)) && conclIsEqOf base ci.type
        else if let some k := parseDecSuffix? last "proof_" then
          k >= 1 && (ci matches .thmInfo _) && (k == 1 || (env.find? (base.str s!"proof_{k - 1}")).isSome) &&
          (env.find? base).any fun bci => (declEdges bci).contains n
        else if (parseDecSuffix? last "_sparseCasesOn_").isSome then (ci matches .defnInfo _) && isSparseCasesOn env n && (env.find? base).isSome
        else false
      | _ => false
    unless ok do report "privateNamespaceSpoofed" n m s!"foreign _private declaration claiming module {pMod} outside verified realized-aux set"
  | none =>
    unless isIRHelper && (IR.findEnvDecl env n).isSome && origin? env n == some m && irAuxBaseOwned env n pMod false do
      report "privateNamespaceSpoofed" n m s!"foreign _private IR/extension symbol claiming module {pMod}"

def genuineCtorIdxMacroInline (env : Environment) (toolchainProv : Std.HashSet Name) (m n : Name) : Bool := Id.run do
  let .str indName "ctorIdx" := n | return false
  unless origin? env n == some m && origin? env indName == some m && isToolchainConst env toolchainProv ``Nat do return false
  let some (.inductInfo iv) := env.find? indName | return false
  let some (.defnInfo dv) := env.find? n | return false
  unless !iv.isUnsafe && dv.safety == .safe && dv.levelParams == iv.levelParams do return false
  let nb := iv.numParams + iv.numIndices + 1
  let mut ty := dv.type; let mut lastDom : Expr := default
  for _ in [0:nb] do match ty with | .forallE _ d b _ => lastDom := d; ty := b | _ => return false
  unless ty == mkConst ``Nat && lastDom.getAppFn.isConstOf indName do return false
  let (valBody, nLams) := stripLeadingLams dv.value (nb + 1)
  unless nLams == nb && (dv.value.find? fun | .letE .. => true | _ => false).isNone do return false
  -- `mkCtorIdx` sets `@[macro_inline]` only for single-constructor types, whose body is raw `0`.
  unless iv.numCtors == 1 && valBody == .lit (.natVal 0) do return false
  let allowed := (exprEdges iv.type {}).insert indName |>.insert ``Nat
  return (exprEdges dv.value {}).all allowed.contains

def overrideKinds (env : Environment) (toolchainProv : Std.HashSet Name) (n : Name) : Array String := Id.run do
  let mut kinds := #[]
  if (Compiler.getImplementedBy? env n).isSome then kinds := kinds.push "implemented_by"
  if isExtern env n || isExternC env n then kinds := kinds.push "extern"
  if (getExportNameFor? env n).isSome then kinds := kinds.push "export"
  if (getRegularInitFnNameFor? env n).isSome || isIOUnitRegularInitFn env n then kinds := kinds.push "init"
  if (getBuiltinInitFnNameFor? env n).isSome || isIOUnitBuiltinInitFn env n then kinds := kinds.push "builtin_init"
  if Compiler.LCNF.taggedReturnAttr.hasTag env n then kinds := kinds.push "tagged_return"
  if IR.UnboxResult.unboxAttr.hasTag env n then kinds := kinds.push "unbox"
  if neverExtractAttr.hasTag env n then kinds := kinds.push "never_extract"
  if Compiler.hasMacroInlineAttribute env n && !genuineCtorIdxMacroInline env toolchainProv ((origin? env n).getD .anonymous) n then
    kinds := kinds.push "macro_inline"
  return kinds

/-- Validate the compiler-intrinsic tags of one non-toolchain declaration. -/
def checkIntrinsicTags (L : Loaded) (n : Name) (m : Name) (budget : Nat) : AuditM Unit := do
  -- Tag validation type checks terms of the audited module; never on a native-reaching environment.
  unless L.dynamicOk do return
  let env := L.env
  if isAuxRecursor env n then
    modify fun (s : AuditState) => { s with tagChecks := s.tagChecks + 1 }
    match n with
    | .str _ s =>
      if s == "casesOn" then
        match genuineCasesOn env n with
        | .ok () => pure ()
        | .error e => report "compilerOverrideAttribute" n m s!"casesOn_tag: {e}"
      else if s.startsWith "casesOn_" then
        report "compilerOverrideAttribute" n m "casesOn_tag: casesOn_* auxiliary-recursor name"
    -- `isAuxRecursorWithSuffix` only matches a final string component, so the code generator
    -- never treats a name ending in a number (hygienic `match_on_same_ctor` helpers) as casesOn.
    | _ => pure ()
  if isSparseCasesOn env n then
    modify fun (s : AuditState) => { s with tagChecks := s.tagChecks + 1 }
    if !sparseCasesOnNameOk env n then
      report "compilerOverrideAttribute" n m "sparse_casesOn_tag: name is neither <Ctor>.elim nor _sparseCasesOn"
    else
      match ← casesLikeSemantics env L.toolchainProv n budget with
      | .ok k => modify fun (s : AuditState) => { s with kernelTagConfirmations := s.kernelTagConfirmations + k }
      | .error e => report "compilerOverrideAttribute" n m s!"sparse_casesOn_tag: {e}"
  if let some info := noConfusionExt.find? env n then
    modify fun (s : AuditState) => { s with tagChecks := s.tagChecks + 1 }
    match ← noConfusionSemantics env L.toolchainProv n info budget with
    | .ok k => modify fun (s : AuditState) => { s with kernelTagConfirmations := s.kernelTagConfirmations + k }
    | .error e => report "compilerOverrideAttribute" n m s!"noConfusion_tag: {e}"

inductive SimpleRet where | param (idx : Nat) | natLit (v : Nat) | strLit (v : String) | ctor (c : Name) | other deriving BEq

def classifyLCNF (env : Environment) (d : Compiler.LCNF.Decl .pure) : SimpleRet :=
  match d.value with
  | .extern .. => .other
  | .code code =>
    let pIdx (fv : FVarId) := d.params.findIdx? (·.fvarId == fv)
    match code with
    | .return fv => (pIdx fv).map .param |>.getD .other
    | .let ld (.return fv) =>
      if ld.fvarId != fv then .other else match ld.value with
        | .lit (.nat v) => .natLit v | .lit (.str v) => .strLit v
        | .fvar fv2 #[] => (pIdx fv2).map .param |>.getD .other
        | .const c _ _ => if env.find? c matches some (.ctorInfo _) then .ctor c else .other
        | _ => .other
    | _ => .other

def classifyIR : IR.Decl → SimpleRet
  | .extern .. => .other
  | .fdecl _ xs _ body _ =>
    let rec stripRC : Nat → IR.FnBody → IR.FnBody
      | 0, b => b | f + 1, .inc _ _ _ _ r | f + 1, .dec _ _ _ _ r => stripRC f r | _, b => b
    match stripRC 16 body with
    | .ret (.var v) => (xs.findIdx? (·.x == v)).map .param |>.getD .other
    | .vdecl x _ (.lit (.num v)) r => match stripRC 16 r with | .ret (.var y) => if x == y then .natLit v else .other | _ => .other
    | .vdecl x _ (.lit (.str v)) r => match stripRC 16 r with | .ret (.var y) => if x == y then .strLit v else .other | _ => .other
    | _ => .other

def classifyKernel (env : Environment) (ci : ConstantInfo) : SimpleRet :=
  match ci.value? (allowOpaque := true) with
  | none => .other
  | some v =>
    let (body, nLams) := stripLeadingLams v 256
    match body with
    | .bvar i => if i < nLams then .param (nLams - 1 - i) else .other
    | .lit (.natVal k) => .natLit k | .lit (.strVal s) => .strLit s
    | .app (.app (.app (.const ``OfNat.ofNat _) ty) (.lit (.natVal k))) _ => if ty == mkConst ``Nat then .natLit k else .other
    | _ => match body.getAppFn with | .const c _ => if env.find? c matches some (.ctorInfo _) then .ctor c else .other | _ => .other

def simpleRetCompat : SimpleRet → SimpleRet → Bool
  | .other, _ | _, .other | .ctor _, _ | _, .ctor _ => true
  | .natLit x, .natLit y => x == y | .strLit x, .strLit y => x == y | .param _, .param _ => true | _, _ => false

/-- Module-entry scans: every attribute, tag, compiler-pipeline and postponed-compilation entry
stored by a module (both `.olean` and `.ir` tables, plus live extension state), judged by the
module that stores it. -/
def scanModuleEntries (L : Loaded) (toolchainNames : Std.HashSet Name)
    (binMetaMap : Std.HashMap Name BinModuleMeta := {}) :
    AuditM (Std.HashSet (Name × Name × Name) × NameSet) := do
  let env := L.env
  let mut toolchainCSimp : Std.HashSet (Name × Name × Name) := {}
  let mut toolchainImplByTargets : NameSet := {}
  let mut toolchainExports : Std.HashSet (Name × Name) := {}
  let checkExtTarget (m n : Name) : AuditM Unit := do
    checkPrivateName L toolchainNames m n (env.find? n) ((env.find? n).isNone && (IR.findEnvDecl env n).isSome)
    if isShareCommonName env n then report "shareCommonForbidden" n m "Init.ShareCommon referenced in compiler extension"
  for h : i in [0:env.header.modules.size] do
    let m := env.header.modules[i].module
    let isTool := L.toolchainProv.contains m
    unless isTool || L.nonToolchain.contains m do continue
    for e in Compiler.CSimp.ext.ext.getModuleEntries env i ++ Compiler.CSimp.ext.ext.getModuleIREntries env i do
      let ent := match e with | .global a => a | .scoped _ a => a
      if isTool then toolchainCSimp := toolchainCSimp.insert (ent.fromDeclName, ent.toDeclName, ent.thmName)
      else
        checkExtTarget m ent.fromDeclName; checkExtTarget m ent.toDeclName
        report "compilerOverrideAttribute" ent.fromDeclName m s!"csimp: {ent.fromDeclName} ↦ {ent.toDeclName} via {ent.thmName}"
    for installer in Compiler.LCNF.passManagerExt.getModuleEntries env i ++ Compiler.LCNF.passManagerExt.getModuleIREntries env i do
      if !isTool then checkExtTarget m installer
      report "compilerOverrideAttribute" installer m "cpass: compiler pass installer registered"
    for fe in Compiler.LCNF.Simp.ConstantFold.folderExt.getModuleEntries env i ++ Compiler.LCNF.Simp.ConstantFold.folderExt.getModuleIREntries env i do
      if !isTool then checkExtTarget m fe.declName; checkExtTarget m fe.folderDeclName
      report "compilerOverrideAttribute" fe.declName m s!"constant_fold: folder {fe.folderDeclName}"
    if isTool then
      for (_, tgt) in Compiler.implementedByAttr.ext.getModuleEntries env i ++ Compiler.implementedByAttr.ext.getModuleIREntries env i do
        toolchainImplByTargets := toolchainImplByTargets.insert tgt
      for (n, sym) in exportAttr.ext.getModuleEntries env i ++ exportAttr.ext.getModuleIREntries env i do
        toolchainExports := toolchainExports.insert (n, sym)
      continue
    for (n, tgt) in Compiler.implementedByAttr.ext.getModuleEntries env i ++ Compiler.implementedByAttr.ext.getModuleIREntries env i do
      checkExtTarget m n; checkExtTarget m tgt; report "compilerOverrideAttribute" n m "implemented_by"
    for (n, ed) in externAttr.ext.getModuleEntries env i ++ externAttr.ext.getModuleIREntries env i do
      checkExtTarget m n; report "compilerOverrideAttribute" n m "extern"
      if externDataMentionsShareCommon ed then report "shareCommonForbidden" n m "@[extern] targets lean_sharecommon_*"
    for (n, sym) in exportAttr.ext.getModuleEntries env i ++ exportAttr.ext.getModuleIREntries env i do
      checkExtTarget m n
      report "compilerOverrideAttribute" n m "export"
      report "forbiddenExportAttr" n m s!"@[export {sym}] is forbidden in non-toolchain module"
    if let some bm := binMetaMap[m]? then
      for (n, sym) in bm.rawExportAttrDecls do
        checkExtTarget m n
        report "compilerOverrideAttribute" n m "export"
        report "forbiddenExportAttr" n m s!"raw binary @[export {sym}] entry is forbidden in non-toolchain module"
    for (lbl, ext) in #[("init", regularInitAttr.ext), ("builtin_init", builtinInitAttr.ext)] do
      for (n, _) in ext.getModuleEntries env i ++ ext.getModuleIREntries env i do
        checkExtTarget m n; report "compilerOverrideAttribute" n m lbl
    for (lbl, ext) in #[("tagged_return", Compiler.LCNF.taggedReturnAttr.ext), ("unbox", IR.UnboxResult.unboxAttr.ext), ("never_extract", neverExtractAttr.ext)] do
      for n in ext.getModuleEntries env i ++ ext.getModuleIREntries env i do
        checkExtTarget m n; report "compilerOverrideAttribute" n m lbl
    for (n, kind) in Compiler.inlineAttrs.ext.getModuleEntries env i ++ Compiler.inlineAttrs.ext.getModuleIREntries env i do
      checkExtTarget m n
      if kind == .macroInline && !genuineCtorIdxMacroInline env L.toolchainProv m n then
        report "compilerOverrideAttribute" n m "macro_inline: non-toolchain @[macro_inline] outside verified I.ctorIdx shape"
    for entry in Compiler.LCNF.postponedCompileDeclsExt.getModuleEntries env i ++ Compiler.LCNF.postponedCompileDeclsExt.getModuleIREntries env i do
      for n in entry.declNames do checkExtTarget m n; report "environmentLoadFailed" n m "compilation postponed (separate compilation without IR)"
    let sameNoConf : Option NoConfusionInfo → NoConfusionInfo → Bool
      | some (.regular a b c), .regular a' b' c' => a == a' && b == b' && c == c'
      | some (.perCtor a b), .perCtor a' b' => a == a' && b == b' | _, _ => false
    for (lbl, ns) in #[("casesOn_tag", auxRecExt.getModuleEntries env i), ("sparse_casesOn_tag", sparseCasesOnExt.getModuleEntries env i),
        ("noConfusion_tag", (noConfusionExt.getModuleEntries env i).map Prod.fst)] do
      for n in ns do checkExtTarget m n; unless origin? env n == some m do report "compilerOverrideAttribute" n m s!"{lbl}: tag on a foreign declaration"
    for n in auxRecExt.getModuleIREntries env i do checkExtTarget m n; unless origin? env n == some m && isAuxRecursor env n do report "compilerOverrideAttribute" n m "casesOn_tag: IR-only or foreign entry"
    for n in sparseCasesOnExt.getModuleIREntries env i do checkExtTarget m n; unless origin? env n == some m && isSparseCasesOn env n do report "compilerOverrideAttribute" n m "sparse_casesOn_tag: IR-only or foreign entry"
    for (n, info) in noConfusionExt.getModuleIREntries env i do checkExtTarget m n; unless origin? env n == some m && sameNoConf (noConfusionExt.find? env n) info do report "compilerOverrideAttribute" n m "noConfusion_tag: IR-only or mismatched entry"
    let modData := env.header.moduleData[i]!
    let modKernelNames : NameSet := modData.constNames.foldl (·.insert ·) {}
    let modExtraNames : NameSet := modData.extraConstNames.foldl (·.insert ·) {}
    let checkSpecEntry (e : Compiler.LCNF.Specialize.CacheEntry) : AuditM Unit := do
      let dn := e.declName
      checkExtTarget m dn
      -- V-M2/V-F4: validate `specCacheExt` `e.key` in memory (cannot rely on `isClosedExpr`'s cached
      -- `Expr.m_data` because `ModuleData.entries` expressions are not in `ModuleData.constants`).
      if let .error v := validateExprInMemory e.key none (some {}) true true 200000 then
        report v.tag dn m s!"specialize_cache: {v.detail}"
        if v.tag == "malformedKernelQuery" || v.tag == "undeclaredFVar" then
          report "openExpression" dn m "specialize_cache: open expression in specialization key"
        return
      unless isClosedExpr e.key do report "openExpression" dn m "specialize_cache: open expression in specialization key"; return
      if compilerReservedNames.contains dn || toolchainNames.contains dn then
        report "compilerOverrideAttribute" dn m "specialize_cache: entry target spoofs reserved/toolchain name"; return
      for kc in exprEdges e.key {} do
        if isShareCommonName env kc then report "shareCommonForbidden" dn m s!"specialize_cache: key references Init.ShareCommon ({kc})"
        checkPrivateName L toolchainNames ((origin? env kc).getD m) kc (env.find? kc)
      if modKernelNames.contains dn || (env.find? dn).isSome then report "compilerOverrideAttribute" dn m "specialize_cache: entry targets a kernel declaration"; return
      unless modExtraNames.contains dn && origin? env dn == some m do report "compilerOverrideAttribute" dn m "specialize_cache: entry target not owned by module"; return
      let some irDecl := IR.findEnvDecl env dn | report "compilerOverrideAttribute" dn m "specialize_cache: entry target has no compiled IR body"; return
      let some bd := Compiler.LCNF.getDeclCore? env Compiler.LCNF.baseExt dn | report "compilerOverrideAttribute" dn m "specialize_cache: entry target missing base-phase LCNF"; return
      let some md := Compiler.LCNF.getDeclCore? env Compiler.LCNF.monoExt dn | report "compilerOverrideAttribute" dn m "specialize_cache: entry target missing mono-phase LCNF"; return
      let (cb, cm, ciR) := (classifyLCNF env bd, classifyLCNF env md, classifyIR irDecl)
      unless simpleRetCompat cb cm && simpleRetCompat cm ciR && simpleRetCompat cb ciR do
        report "compilerOverrideAttribute" dn m "specialize_cache: base/mono LCNF and IR return values contradict each other"
      match (stripLeadingLams e.key 256).1.getAppFn with
      | .const kfn _ =>
        let dnStr := dn.toString
        unless ((env.find? kfn).isSome || (IR.findEnvDecl env kfn).isSome) && dnStr.startsWith (kfn.toString ++ "._at_.") && (dnStr.splitOn ".spec_").length > 1 do
          report "compilerOverrideAttribute" dn m s!"specialize_cache: target {dn} does not match specialization key head {kfn}"
      | _ => report "compilerOverrideAttribute" dn m "specialize_cache: malformed specialization key"
    for e in Compiler.LCNF.Specialize.specCacheExt.getModuleEntries env i ++ Compiler.LCNF.Specialize.specCacheExt.getModuleIREntries env i do
      checkSpecEntry e
  let csimpStack := Compiler.CSimp.ext.ext.getState env
  for frame in csimpStack.stateStack do
    for (k, ent) in frame.state.map.toList do
      unless k == ent.fromDeclName && toolchainCSimp.contains (k, ent.toDeclName, ent.thmName) do report "compilerOverrideAttribute" k .anonymous "csimp: live csimp entry is not a toolchain triple"
  for e in csimpStack.newEntries do
    let ent := match e with | .global a => a | .scoped _ a => a
    unless toolchainCSimp.contains (ent.fromDeclName, ent.toDeclName, ent.thmName) do report "compilerOverrideAttribute" ent.fromDeclName .anonymous "csimp: live newEntries entry is not a toolchain triple"
  for (_, entries) in csimpStack.scopedEntries.map.toList do
    for ent in entries.toArray do
      unless toolchainCSimp.contains (ent.fromDeclName, ent.toDeclName, ent.thmName) do report "compilerOverrideAttribute" ent.fromDeclName .anonymous "csimp: live scopedEntries entry is not a toolchain triple"
  let (livePasses, livePM) := Compiler.LCNF.passManagerExt.getState env
  unless livePasses.isEmpty do report "compilerOverrideAttribute" `cpass .anonymous "cpass: live compiler pass registration"
  unless passManagerFingerprint livePM == passManagerFingerprint Compiler.LCNF.builtinPassManager do report "compilerOverrideAttribute" `compiler_pipeline .anonymous "compiler_pipeline: live PassManager differs from builtinPassManager"
  let (liveFolders, liveFolderMap) := Compiler.LCNF.Simp.ConstantFold.folderExt.getState env
  unless liveFolders.isEmpty do report "compilerOverrideAttribute" `constant_fold .anonymous "constant_fold: live folder registration"
  let mut liveFolderKeys : NameSet := {}
  for (k, _) in liveFolderMap.toList do
    liveFolderKeys := liveFolderKeys.insert k
    unless builtinFolderKeySet.contains k do report "compilerOverrideAttribute" k .anonymous "constant_fold: live folder key not in builtinFolders"
  unless liveFolderKeys.size == builtinFolderKeySet.size do report "compilerOverrideAttribute" `constant_fold .anonymous "constant_fold: live folder table differs from builtinFolders"
  for (_, dn) in (Compiler.LCNF.Specialize.specCacheExt.getState env).toList do report "compilerOverrideAttribute" dn .anonymous "specialize_cache: live specialization cache entry"
  for (lbl, st) in #[("tagged_return", Compiler.LCNF.taggedReturnAttr.ext.getState env), ("unbox", IR.UnboxResult.unboxAttr.ext.getState env), ("never_extract", neverExtractAttr.ext.getState env)] do
    for n in st do report "compilerOverrideAttribute" n .anonymous s!"{lbl}: live {lbl} entry"
  -- Live `exportAttr` state check (V-S5): reject any non-toolchain or unattributed `@[export]` entry.
  let (liveExpList, liveExpMap) := exportAttr.ext.getState env
  for n in liveExpList do
    let om := (origin? env n).getD .anonymous
    unless L.toolchainProv.contains om && (liveExpMap.find? n).any (fun sym => toolchainExports.contains (n, sym)) do
      report "compilerOverrideAttribute" n om "export"
      report "forbiddenExportAttr" n om "live @[export] entry outside pinned toolchain"
  for (n, sym) in liveExpMap.toList do
    let om := (origin? env n).getD .anonymous
    unless L.toolchainProv.contains om && toolchainExports.contains (n, sym) do
      report "compilerOverrideAttribute" n om "export"
      report "forbiddenExportAttr" n om s!"live @[export {sym}] entry outside pinned toolchain"
  -- Live `externAttr`, `implementedByAttr`, `regularInitAttr`, `builtinInitAttr` state checks.
  for (lbl, liveNames, liveMap) in #[
      ("implemented_by", (Compiler.implementedByAttr.ext.getState env).1, (Compiler.implementedByAttr.ext.getState env).2.toList.map Prod.fst),
      ("init", (regularInitAttr.ext.getState env).1, (regularInitAttr.ext.getState env).2.toList.map Prod.fst),
      ("builtin_init", (builtinInitAttr.ext.getState env).1, (builtinInitAttr.ext.getState env).2.toList.map Prod.fst)] do
    for n in liveNames ++ liveMap do
      let om := (origin? env n).getD .anonymous
      unless L.toolchainProv.contains om do
        report "compilerOverrideAttribute" n om s!"{lbl}: live {lbl} entry outside pinned toolchain"
  let (liveExtNames, liveExtMap) := externAttr.ext.getState env
  for n in liveExtNames do
    let om := (origin? env n).getD .anonymous
    unless L.toolchainProv.contains om do report "compilerOverrideAttribute" n om "extern: live extern entry"
  for (n, ed) in liveExtMap.toList do
    let om := (origin? env n).getD .anonymous
    unless L.toolchainProv.contains om do
      report "compilerOverrideAttribute" n om "extern: live extern entry"
      if externDataMentionsShareCommon ed then report "shareCommonForbidden" n om "live @[extern] targets lean_sharecommon_*"
  for (n, kind) in (Compiler.inlineAttrs.ext.getState env).toList do
    if kind == .macroInline then
      let om := (origin? env n).getD .anonymous
      unless L.toolchainProv.contains om || genuineCtorIdxMacroInline env L.toolchainProv om n do report "compilerOverrideAttribute" n om "macro_inline: live @[macro_inline] outside verified I.ctorIdx shape"
  return (toolchainCSimp, toolchainImplByTargets)

/-- Value-preserving, total, fuel-bounded lattice operations for validating
`ElimDeadBranches.functionSummariesExt` against `monoExt` in linear time (0 `partial`, 0 `unsafe`). -/
abbrev SummaryVal := Compiler.LCNF.UnreachableBranches.Value

def summaryJoin (v1 v2 : SummaryVal) (fuel : Nat) : SummaryVal :=
  match fuel with
  | 0 => .top
  | fuel + 1 =>
    match v1, v2 with
    | .bot, v | v, .bot => v
    | .top, _ | _, .top => .top
    | .ctor c1 a1, .ctor c2 a2 =>
      if c1 == c2 then
        let n := max a1.size a2.size
        let merged := (Array.range n).map fun i => summaryJoin (a1.getD i .top) (a2.getD i .top) fuel
        .ctor c1 merged
      else .choice [.ctor c1 a1, .ctor c2 a2]
    | .choice vs, v | v, .choice vs =>
      let list := match v with | .choice ws => ws | _ => [v]
      if list.any (· == .top) || vs.any (· == .top) then .top
      else
        let addOne (acc : List SummaryVal) (x : SummaryVal) : List SummaryVal :=
          match x with
          | .ctor cx ax =>
            if acc.any fun | .ctor c _ => c == cx | _ => false then
              acc.map fun
                | .ctor c a =>
                  if c == cx then
                    let n := max a.size ax.size
                    .ctor c ((Array.range n).map fun i => summaryJoin (a.getD i .top) (ax.getD i .top) fuel)
                  else .ctor c a
                | o => o
            else x :: acc
          | _ => acc
        .choice (list.foldl addOne vs)

def summaryCtorArgs (v : SummaryVal) (ctor : Name) : Option (Array SummaryVal) :=
  match v with
  | .bot => none
  | .top => some #[]
  | .ctor c args => if c == ctor then some args else none
  | .choice vs =>
    vs.findSome? fun
      | .ctor c args => if c == ctor then some args else none
      | .top => some #[]
      | _ => none

def summaryProj (v : SummaryVal) (idx : Nat) (fuel : Nat) : SummaryVal :=
  match fuel, v with
  | 0, _ => .top
  | _, .bot => .bot
  | _, .top => .top
  | _, .ctor _ args => args.getD idx .top
  | f + 1, .choice vs => vs.foldl (fun acc x => summaryJoin acc (summaryProj x idx f) f) .bot

def summaryTopCtors (v : SummaryVal) (fuel : Nat) : Option NameSet :=
  match fuel, v with
  | 0, _ => none
  | _, .bot => some {}
  | _, .top => none
  | _, .ctor c _ => some (NameSet.empty.insert c)
  | f + 1, .choice vs =>
    vs.foldlM (init := {}) fun acc x => do
      let s ← summaryTopCtors x f
      pure (s.foldl (·.insert ·) acc)

def isExhaustiveCtorSet (env : Environment) (cs : NameSet) : Bool := Id.run do
  let mut indOpt : Option Name := none
  for c in cs do
    match env.find? c with
    | some (.ctorInfo cv) =>
      match indOpt with
      | none => indOpt := some cv.induct
      | some ind => if ind != cv.induct then return false
    | _ => return false
  match indOpt with
  | none => false
  | some ind =>
    match env.find? ind with
    | some (.inductInfo iv) => iv.numCtors >= 1 && iv.ctors.all cs.contains
    | _ => false

def summarySubsumes (env : Environment) (actual claimed : SummaryVal) : Bool :=
  match summaryTopCtors claimed 16 with
  | none => true
  | some allowed =>
    match summaryTopCtors actual 16 with
    | none => isExhaustiveCtorSet env allowed
    | some got => got.all allowed.contains

/-- Linear-time abstract evaluation of a `mono`-phase LCNF `Code .pure` body preserving constructor
field summaries across `.proj` and `.cases` alt parameters: walks the AST at most once (evaluating
join-point continuation `k` first to collect joined `.jmp` arguments, then evaluating `fd.value`
once), returning `none` on fuel exhaustion so callers fail closed. -/
def absEvalMono (env : Environment) (selfName : Name)
    (code : Compiler.LCNF.Code .pure) (vars : Std.HashMap FVarId SummaryVal)
    (jpArgs : Std.HashMap FVarId (Array SummaryVal))
    (fuel : Nat) : Option (SummaryVal × Std.HashMap FVarId (Array SummaryVal)) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let argVal : Compiler.LCNF.Arg .pure → SummaryVal
      | .fvar fv => vars.getD fv .top
      | _ => .top
    match code with
    | .unreach _ => some (.bot, jpArgs)
    | .return fv => some (vars.getD fv .top, jpArgs)
    | .jmp fn args =>
      let cur := jpArgs.getD fn #[]
      let avs := args.map argVal
      let merged := if cur.isEmpty then avs
        else (cur.zip avs).map fun (a, b) => summaryJoin a b 8
      some (.bot, jpArgs.insert fn merged)
    | .fun fd k =>
      absEvalMono env selfName k (vars.insert fd.fvarId .top) jpArgs fuel
    | .jp fd k => do
      let (r2, jpArgs') ← absEvalMono env selfName k vars jpArgs fuel
      let passed := jpArgs'.getD fd.fvarId #[]
      if passed.isEmpty && !fd.params.isEmpty && !jpArgs'.contains fd.fvarId then
        return (r2, jpArgs')
      let mut jpVars := vars
      for h : idx in [0:fd.params.size] do
        let p := fd.params[idx]
        jpVars := jpVars.insert p.fvarId (passed.getD idx .top)
      let (r1, jpArgs'') ← absEvalMono env selfName fd.value jpVars jpArgs' fuel
      pure (summaryJoin r1 r2 8, jpArgs'')
    | .let ld k =>
      let lv : SummaryVal := match ld.value with
        | .lit (.nat n) =>
          if n == 0 then .ctor ``Nat.zero #[] else .ctor ``Nat.succ #[.top]
        | .proj _ idx fv => summaryProj (vars.getD fv .top) idx 8
        | .fvar fv args =>
          if args.isEmpty then vars.getD fv .top else .top
        | .const c _ args =>
          if env.find? c matches some (.ctorInfo _) then
            .ctor c (args.map argVal)
          else if c == selfName then
            .bot
          else
            match Compiler.LCNF.UnreachableBranches.getFunctionSummary? env c with
            | some sv =>
              match Compiler.LCNF.getDeclCore? env Compiler.LCNF.monoExt c with
              | some cd => if args.size == cd.params.size then sv else .top
              | none => .top
            | none => .top
        | _ => .top
      absEvalMono env selfName k (vars.insert ld.fvarId lv) jpArgs fuel
    | .cases cs =>
      let dv := vars.getD cs.discr .top
      cs.alts.foldlM (init := (.bot, jpArgs)) fun (acc, jpa) alt => do
        match alt with
        | .alt ctor ps body =>
          match summaryCtorArgs dv ctor with
          | none => pure (acc, jpa)
          | some argVals =>
            let mut vars' := vars
            for h : idx in [0:ps.size] do
              vars' := vars'.insert ps[idx].fvarId (argVals.getD idx .top)
            let (r, jpa') ← absEvalMono env selfName body vars' jpa fuel
            pure (summaryJoin acc r 8, jpa')
        | .default body =>
          if dv == .bot then pure (acc, jpa)
          else
            let (r, jpa') ← absEvalMono env selfName body vars jpa fuel
            pure (summaryJoin acc r 8, jpa')

/-- Validate a non-`.top` `ElimDeadBranches` summary against the function's `mono` LCNF body. -/
def checkFunctionSummary (env : Environment) (m dn : Name)
    (val : SummaryVal) : AuditM Unit := do
  if val == .top then return
  if let some md := Compiler.LCNF.getDeclCore? env Compiler.LCNF.monoExt dn then
    match md.value with
    | .extern .. => pure ()
    | .code code =>
      let vars0 := md.params.foldl (init := ({} : Std.HashMap FVarId SummaryVal)) fun a p => a.insert p.fvarId .top
      match absEvalMono env dn code vars0 {} 8192 with
      | none =>
        report "auditFuelExhausted" dn m "dead_branch_summary: mono summary validation exhausted its fuel"
      | some (av, _) =>
        unless summarySubsumes env av val do
          report "compilerOverrideAttribute" dn m "dead_branch_summary: function summary contradicts mono LCNF body"

/-- Collect constant callees directly mentioned in an LCNF pure `Code` tree (total bounded walk;
returns `none` on fuel exhaustion so callers fail closed with `auditFuelExhausted`). -/
def collectLCNFCodeConsts (code : Compiler.LCNF.Code .pure) (acc : NameSet) (fuel : Nat) :
    Option NameSet :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match code with
    | .let ld k =>
      let acc := match ld.value with
        | .const c _ _ => acc.insert c
        | .proj tn _ _ => acc.insert tn
        | _ => acc
      collectLCNFCodeConsts k acc fuel
    | .fun fd k | .jp fd k => do
      let acc ← collectLCNFCodeConsts fd.value acc fuel
      collectLCNFCodeConsts k acc fuel
    | .cases cs =>
      cs.alts.foldlM (init := acc.insert cs.typeName) fun a alt =>
        let a := match alt with | .alt cn _ _ => a.insert cn | .default _ => a
        collectLCNFCodeConsts alt.getCode a fuel
    | .jmp .. | .return .. | .unreach .. => some acc

def checkCompiledCallee (L : Loaded) (m n c : Name) (label : String)
    (toolchainImplByTargets : NameSet) (requireKnown : Bool) : AuditM Unit := do
  let env := L.env
  if isShareCommonName env c then report "shareCommonForbidden" c m s!"{label} callee of {n} references Init.ShareCommon"
  if c == n then return
  match origin? env c with
  | none => if requireKnown && (IR.findEnvDecl env c).isNone then report "environmentLoadFailed" c m s!"{label} callee of {n} is unknown"
  | some cm =>
    if let some cci := env.find? c then
      if cci.isUnsafe then
        unless L.toolchainProv.contains cm && (compilerBorrowedUnsafeIntrinsics.contains c || toolchainImplByTargets.contains c) do
          report "unsafeDeclaration" c m s!"{label} callee of {n} invokes unsafe declaration {c} from {cm}"
      else if cci.isPartial then
        unless (match c with | .str _ "_unsafe_rec" => true | _ => false) do
          report "partialOrUnsafeRecDependency" c m s!"{label} callee of {n} invokes partial declaration {c} from {cm}"
      if let .opaqueInfo _ := cci then
        if let some sib := env.find? (c.str "_unsafe_rec") then
          if sib.isPartial || sib.isUnsafe then
            report "partialOrUnsafeRecDependency" c m s!"{label} callee of {n} invokes partial def {c} from {cm}"

def checkLCNFDeclCallees (L : Loaded) (m : Name) (phaseLabel : String)
    (toolchainImplByTargets : NameSet) (d : Compiler.LCNF.Decl .pure) : AuditM Unit := do
  match d.value with
  | .extern ed => if externDataMentionsShareCommon ed then report "shareCommonForbidden" d.name m s!"{phaseLabel} LCNF extern targets lean_sharecommon_*"
  | .code code =>
    let some consts := collectLCNFCodeConsts code {} 16384
      | report "auditFuelExhausted" d.name m s!"{phaseLabel} LCNF callee scan exhausted its fuel"; return
    for c in consts do checkCompiledCallee L m d.name c s!"{phaseLabel} LCNF" toolchainImplByTargets false

def checkIRDeclBody (L : Loaded) (m : Name) (toolchainImplByTargets : NameSet) (d : IR.Decl) : AuditM Unit := do
  match d with
  | .fdecl _ _ _ _ info => if let some dep := info.sorryDep? then report "sorryOrUnproved" d.name m s!"IR declaration records sorry dependency {dep}"
  | .extern _ _ _ ed =>
    if externDataMentionsShareCommon ed then report "shareCommonForbidden" d.name m "IR extern targets lean_sharecommon_*"
    return
  for c in IR.collectUsedDecls L.env [d] do checkCompiledCallee L m d.name c "IR" toolchainImplByTargets true

/-- IR checks for one non-toolchain module. Audits every entry in both module and `.ir` tables
directly (preventing duplicate-entry `binSearch` shadowing in `IR.findEnvDecl`), enforces raw
`.ir` / `.olean` `extraConstNames` ownership, zero-constant orphan `extraConstNames` rejection,
and unannotated `main` prohibition (`V-S5`). -/
def checkModuleIR (L : Loaded) (i : Nat) (m : Name) (data : ModuleData)
    (toolchainImplByTargets : NameSet) (toolchainNames : Std.HashSet Name)
    (binMeta? : Option BinModuleMeta) (seenExtraOwners : Std.HashMap Name Name) :
    AuditM (Std.HashMap Name Name) := do
  let env := L.env
  let mut irNames : NameSet := {}
  let mut seenMod : NameSet := {}
  for d in IR.declMapExt.getModuleEntries env i do
    let n := d.name
    if n == `main then
      report "forbiddenExportAttr" `main m "unannotated `main` IR declaration acts as an implicit exported symbol"
    if hasKernelFreshComponent n then
      report "kernelFreshCollision" n m "IR declaration carries forbidden _kernel_fresh name"
    if seenMod.contains n then
      report "environmentLoadFailed" n m "duplicate IR declaration entry in module table"
      report "forgedIrDecl" n m "duplicate IR declaration entry in module table"
    seenMod := seenMod.insert n
    irNames := irNames.insert n
    if !data.isModule then
      match d with
      | .extern f .. =>
        unless isExtern env f || isExternC env f do
          report "environmentLoadFailed" f m "opaque IR stub in module table without @[extern]"
          report "forgedIrDecl" f m "forged IR.Decl.extern stub without @[extern]"
      | .fdecl .. => pure ()
    checkIRDeclBody L m toolchainImplByTargets d
  let mut seenIR : NameSet := {}
  for d in IR.declMapExt.getModuleIREntries env i do
    let n := d.name
    if n == `main then
      report "forbiddenExportAttr" `main m "unannotated `main` IR declaration acts as an implicit exported symbol"
    if hasKernelFreshComponent n then
      report "kernelFreshCollision" n m "IR declaration carries forbidden _kernel_fresh name"
    if seenIR.contains n then
      report "environmentLoadFailed" n m "duplicate IR declaration entry in IR table"
      report "forgedIrDecl" n m "duplicate IR declaration entry in IR table"
    seenIR := seenIR.insert n
    irNames := irNames.insert n
    match d with
    | .extern f .. =>
      unless isExtern env f || isExternC env f do
        report "environmentLoadFailed" f m "opaque IR stub in IR table without @[extern]"
        report "forgedIrDecl" f m "forged IR.Decl.extern stub in IR table without @[extern]"
    | .fdecl .. => pure ()
    checkIRDeclBody L m toolchainImplByTargets d
  let kernelNames : NameSet := data.constNames.foldl (·.insert ·) {}
  let mut extraNames : NameSet := data.extraConstNames.foldl (·.insert ·) {}
  let mut rawExtras : Array Name := #[]
  if let some bm := binMeta? then
    for partExtras in bm.oleanExtraConstNames ++ bm.irExtraConstNames do
      for en in partExtras do
        rawExtras := rawExtras.push en
        extraNames := extraNames.insert en
  -- Zero-constant modules cannot legitimately own any `extraConstNames` or `IR.Decl`s (V-S5).
  if kernelNames.isEmpty then
    for n in irNames do
      report "forgedIrDecl" n m "orphan IR declaration on zero-constant module"
    for n in data.extraConstNames ++ rawExtras do
      report "forgedIrDecl" n m "orphan extraConstNames entry on zero-constant module"
  for n in irNames do
    unless kernelNames.contains n || extraNames.contains n do
      report "environmentLoadFailed" n m "IR declaration not owned by its module"
      report "forgedIrDecl" n m "foreign IR declaration not owned by its module"
    unless origin? env n == some m do
      report "environmentLoadFailed" n m "IR declaration provenance mismatch"
      report "forgedIrDecl" n m s!"IR declaration attributed to {(origin? env n).getD .anonymous}, not {m}"
      report "shadowedConstant" n m s!"IR declaration ownership conflict with {(origin? env n).getD .anonymous}"
    let some d := IR.findEnvDecl env n
      | report "environmentLoadFailed" n m "IR declaration not resolvable"; continue
    modify fun (s : AuditState) => { s with irDecls := s.irDecls + 1 }
    match d with
    | .extern f .. =>
      unless isExtern env f || isExternC env f do
        report "environmentLoadFailed" f m "opaque IR stub without @[extern] (compiled code not loaded)"
        report "forgedIrDecl" f m "opaque IR stub without @[extern]"
    | .fdecl .. => pure ()
  let mut owners := seenExtraOwners
  let mut checkedThisMod : NameSet := {}
  -- Enforce ownership & hygiene on BOTH header `extraConstNames` and raw binary `.olean*`/`.ir*` `extraConstNames`.
  let mut seenHeaderExtra : NameSet := {}
  for n in data.extraConstNames do
    if seenHeaderExtra.contains n then
      report "forgedIrDecl" n m "duplicate entry in ModuleData.extraConstNames"
      report "shadowedConstant" n m "duplicate entry in ModuleData.extraConstNames"
    seenHeaderExtra := seenHeaderExtra.insert n
  for n in data.extraConstNames ++ rawExtras do
    if checkedThisMod.contains n then continue
    checkedThisMod := checkedThisMod.insert n
    if n == `main then
      report "forbiddenExportAttr" `main m "unannotated `main` in extraConstNames acts as an implicit exported symbol"
    if hasKernelFreshComponent n then
      report "kernelFreshCollision" n m "extraConstNames entry carries forbidden _kernel_fresh name"
    checkPrivateName L toolchainNames m n none (isIRHelper := true)
    if isShareCommonName env n then
      report "shareCommonForbidden" n m "IR helper references Init.ShareCommon"
    if toolchainNames.contains n || compilerReservedNames.contains n then
      report "compilerOverrideAttribute" n m
        "toolchain_name: IR helper reuses a name the pinned toolchain declares"
    unless origin? env n == some m do
      report "environmentLoadFailed" n m "IR helper provenance mismatch"
      report "forgedIrDecl" n m s!"extraConstNames entry {n} attributed to {(origin? env n).getD .anonymous}, not {m}"
      report "shadowedConstant" n m s!"cross-module extraConstNames ownership hijacking for {n}"
    if (env.find? n).isSome && !kernelNames.contains n then
      report "forgedIrDecl" n m s!"extraConstNames entry {n} collides with foreign kernel constant"
      report "shadowedConstant" n m s!"extraConstNames entry {n} collides with foreign kernel constant"
    if let some prevMod := owners[n]? then
      if prevMod != m then
        report "forgedIrDecl" n m s!"extraConstNames entry {n} claimed by both {prevMod} and {m}"
        report "shadowedConstant" n m s!"cross-module duplicate extraConstNames entry {n} ({prevMod} vs {m})"
    else
      owners := owners.insert n m
  -- Compiled code that exists but was not loaded, plus duplicate/provenance checks on LCNF
  -- phase tables and dead-branch summaries, and cross-phase consistency for compiled definitions.
  let checkOwned (label : String) (needIR : Bool) (n : Name) (seen : NameSet) : AuditM NameSet := do
    if seen.contains n then report "environmentLoadFailed" n m s!"duplicate {label} entry"
    unless kernelNames.contains n || extraNames.contains n do report "environmentLoadFailed" n m s!"{label} not owned by its module"
    unless origin? env n == some m do report "environmentLoadFailed" n m s!"{label} provenance mismatch"
    if needIR && (IR.findEnvDecl env n).isNone then report "environmentLoadFailed" n m s!"{label} without IR body"
    return seen.insert n
  let mut seenSig : NameSet := {}; let mut seenSigIR : NameSet := {}
  for sig in Compiler.LCNF.impureSigExt.getModuleEntries env i do seenSig ← checkOwned "impure signature" true sig.name seenSig
  for sig in Compiler.LCNF.impureSigExt.getModuleIREntries env i do seenSigIR ← checkOwned "impure IR signature" true sig.name seenSigIR
  let mut seenBase : NameSet := {}; let mut seenBaseIR : NameSet := {}
  for bd in Compiler.LCNF.baseExt.getModuleEntries env i do
    seenBase ← checkOwned "base-phase LCNF declaration" true bd.name seenBase
    checkLCNFDeclCallees L m "base" toolchainImplByTargets bd
  for bd in Compiler.LCNF.baseExt.getModuleIREntries env i do
    seenBaseIR ← checkOwned "base-phase LCNF IR declaration" true bd.name seenBaseIR
    checkLCNFDeclCallees L m "base-ir" toolchainImplByTargets bd
  let mut seenMono : NameSet := {}; let mut seenMonoIR : NameSet := {}
  for md in Compiler.LCNF.monoExt.getModuleEntries env i do
    seenMono ← checkOwned "mono-phase LCNF declaration" true md.name seenMono
    checkLCNFDeclCallees L m "mono" toolchainImplByTargets md
  for md in Compiler.LCNF.monoExt.getModuleIREntries env i do
    seenMonoIR ← checkOwned "mono-phase LCNF IR declaration" true md.name seenMonoIR
    checkLCNFDeclCallees L m "mono-ir" toolchainImplByTargets md
  let mut seenSumm : NameSet := {}; let mut seenSummIR : NameSet := {}
  for (dn, val) in Compiler.LCNF.UnreachableBranches.functionSummariesExt.getModuleEntries env i do
    seenSumm ← checkOwned "dead-branch function summary" false dn seenSumm
    checkFunctionSummary env m dn val
  for (dn, val) in Compiler.LCNF.UnreachableBranches.functionSummariesExt.getModuleIREntries env i do
    seenSummIR ← checkOwned "dead-branch IR function summary" false dn seenSummIR
    checkFunctionSummary env m dn val
  for ci in data.constants do
    let n := ci.name
    if let some irDecl := IR.findEnvDecl env n then
      if (ci matches .defnInfo _) && !(isExtern env n || isExternC env n) then
        let bd? := Compiler.LCNF.getDeclCore? env Compiler.LCNF.baseExt n
        let md? := Compiler.LCNF.getDeclCore? env Compiler.LCNF.monoExt n
        if !seenBase.contains n && !seenBaseIR.contains n && bd?.isNone then
          report "environmentLoadFailed" n m "IR body for definition without base-phase LCNF declaration"
        if !seenMono.contains n && !seenMonoIR.contains n && md?.isNone then
          report "environmentLoadFailed" n m "IR body for definition without mono-phase LCNF declaration"
        if let (some bd, some md) := (bd?, md?) then
          let ck := classifyKernel env ci
          let cb := classifyLCNF env bd
          let cm := classifyLCNF env md
          let ciR := classifyIR irDecl
          unless simpleRetCompat ck cb && simpleRetCompat ck cm && simpleRetCompat ck ciR &&
              simpleRetCompat cb cm && simpleRetCompat cm ciR && simpleRetCompat cb ciR do
            report "compilerOverrideAttribute" n m "lcnf_ir_mismatch: kernel, base/mono LCNF, and IR return values contradict each other"
      continue
    if (Compiler.LCNF.getSigCore? env Compiler.LCNF.impureSigExt n).isSome then
      report "environmentLoadFailed" n m "compiled signature without IR body"
    if (Compiler.LCNF.getDeclCore? env Compiler.LCNF.baseExt n).isSome then
      report "environmentLoadFailed" n m "base-phase LCNF body without IR body"
    if (Compiler.LCNF.getDeclCore? env Compiler.LCNF.monoExt n).isSome then
      report "environmentLoadFailed" n m "mono-phase LCNF body without IR body"
  return owners

/-- Statement-origin separation: walking a claim theorem's statement (unfolding declarations of
`statementUnfold`) must never reach a module of `statementForbidden`. -/
def checkStatementOrigin (L : Loaded) (thm : Name) (m : Name) (fuel : Nat) : AuditM Unit := do
  let env := L.env
  let some ci := env.find? thm | report "missingDeclaration" thm m "claim theorem not found"; return
  let mut pending : List Name := (exprEdges ci.type {}).toList
  let mut visited : NameSet := pending.foldl (·.insert ·) {}
  let mut done := false
  for _ in [0:fuel] do
    match pending with
    | [] => done := true; break
    | n :: rest =>
      pending := rest
      let some nm := origin? env n
        | report "missingDeclaration" n m s!"statement of {thm} mentions an unknown constant"; continue
      if L.req.statementForbidden.contains nm then
        report "statementOriginLeak" thm m s!"theorem statement of {thm} depends on untrusted theory declaration {n} from {nm}"
      if L.req.statementUnfold.contains nm then
        let some dci := env.find? n
          | report "missingDeclaration" n nm "statement dependency not found"; continue
        for d in declEdges dci do
          unless visited.contains d do
            visited := visited.insert d
            pending := d :: pending
  unless done do report "auditFuelExhausted" thm m "statement-origin walk exhausted its fuel"

/-- Kernel dependency closure from `roots` (visited-at-push, so iterations are bounded by the
number of constants). -/
def closure (L : Loaded) (roots : Array Name) (visited0 : NameSet) (genuine : NameSet)
    (localOk : Name → Bool) (fuel : Nat) (label : Name)
    (allowClassical : Bool := L.req.allowClassicalChoice) : AuditM NameSet := do
  let env := L.env
  let mut visited := visited0
  let mut pending : List Name := []
  for r in roots do
    unless visited.contains r do
      visited := visited.insert r
      pending := r :: pending
  let mut done := false
  for _ in [0:fuel] do
    match pending with
    | [] => done := true; break
    | n :: rest =>
      pending := rest
      modify fun (s : AuditState) => { s with reachable := s.reachable + 1 }
      let some ci := env.find? n
        | report "missingDeclaration" n ((origin? env n).getD .anonymous) "dependency not found"; continue
      let some m := origin? env n
        | report "missingDeclaration" n .anonymous "dependency without module origin"; continue
      if let .quotInfo qv := ci then
        if let .error v := validateQuotInfo m (L.toolchainProv.contains m) qv then
          report v.tag v.decl v.module v.detail
      unless declIsClosed ci do
        report "openExpression" n m "open expression in stored declaration"
      if ci.isUnsafe then
        report "unsafeDeclaration" n m "unsafe declaration reached"
      else if ci.isPartial && !genuine.contains n then
        report "partialOrUnsafeRecDependency" n m "partial declaration reached"
      if let .opaqueInfo _ := ci then
        if let some sib := env.find? (n.str "_unsafe_rec") then
          if sib.isPartial || sib.isUnsafe then
            report "partialOrUnsafeRecDependency" n m "partial def (opaque with _unsafe_rec) reached"
      if ci matches .axiomInfo _ then
        checkAxiom L ci m localOk allowClassical
      for d in declEdges ci do
        unless visited.contains d do
          visited := visited.insert d
          pending := d :: pending
  unless done do report "auditFuelExhausted" label label "dependency closure exhausted its fuel"
  return visited

/-! ## Hardened Spec-Strength & Mutant-Kill Verification Gates -/

public def trustedVerifModName : Name := `Trusted.VerificationResult
public def specLibModName : Name := `Anneal.OleanSpecStrengthAuditor

def claimVerificationResultName : Name := `Trusted.VerificationResult.VerificationResult
def claimStatefulVerificationResultName : Name := `Trusted.VerificationResult.StatefulVerificationResult
def claimTotalVerificationResultName : Name := `Trusted.VerificationResult.TotalVerificationResult
def claimModularVerificationResultName : Name := `Trusted.VerificationResult.ModularVerificationResult

def mirValueName : Name := `Trusted.Rustc.V2026_06_01.MirSemantics.Value
def mirMemoryName : Name := `Trusted.Rustc.V2026_06_01.MirSemantics.Memory

def certSpecStrengthName : Name := `Anneal.OleanSpecStrengthAuditor.SpecStrengthCert
def certMultiMutantName : Name := `Anneal.OleanSpecStrengthAuditor.MultiMutantSpecCert
def certDeterministicName : Name := `Anneal.OleanSpecStrengthAuditor.DeterministicSpecCert
def certInputSensitiveName : Name := `Anneal.OleanSpecStrengthAuditor.InputSensitiveSpecCert

def certModularSpecStrengthName : Name := `Anneal.OleanSpecStrengthAuditor.ModularSpecStrengthCert
def certModularMultiMutantName : Name := `Anneal.OleanSpecStrengthAuditor.ModularMultiMutantSpecCert
def certModularDeterministicName : Name := `Anneal.OleanSpecStrengthAuditor.ModularDeterministicSpecCert
def certModularInputSensitiveName : Name := `Anneal.OleanSpecStrengthAuditor.ModularInputSensitiveSpecCert

def mutantCategoryPrefix : Name := `Anneal.OleanSpecStrengthAuditor.MutantCategory
def directCoversCategoryName : Name := `Anneal.OleanSpecStrengthAuditor.MultiMutantSpecCert.coversCategory
def modularCoversCategoryName : Name := `Anneal.OleanSpecStrengthAuditor.ModularMultiMutantSpecCert.coversCategory

def SpecClassKind.className : SpecClassKind → Name
  | .item => `Trusted.VerificationResult.ItemSpec
  | .statefulItem => `Trusted.VerificationResult.StatefulItemSpec
  | .totalItem => `Trusted.VerificationResult.TotalItemSpec
  | .modularItem => `Trusted.VerificationResult.ModularItemSpec

/-- Replace the active `Core.Context` with clean options and bounded heartbeat/recursion limits. -/
def withCleanCoreContext (cleanOpts : Options) (nowHb hb : Nat) (x : MetaM α) : MetaM α :=
  fun metaCtx metaSt =>
    withReader (m := CoreM) (fun coreCtx => { coreCtx with
      options := cleanOpts
      diag := false
      initHeartbeats := nowHb
      maxHeartbeats := hb * 1000
      currRecDepth := 0
      maxRecDepth := 4096 }) (x metaCtx metaSt)

/-- Execute `x` inside an isolated, kernel-faithful `CoreM` + `MetaM` context:
- clears and restores `Core.State.cache` (`instLevelType` and `instLevelValue`),
- resets `Core.Context` options (`smartUnfolding := false`, clean defaults, bounded heartbeats),
- wraps in `Lean.withoutExporting` so private instances/aliases cannot be hidden by export mode,
- clears and restores `Meta.State.cache` via `Meta.withFreshCache`,
- replaces `Meta.Context` with default `Config` (no `customCanUnfoldPredicate?`, empty `lctx`,
  empty `localInstances`, default `iota`/`beta`/`zeta`/`proj`/`etaStruct`), and
- runs inside `Meta.withNewMCtxDepth` (`allowLevelAssignments := false`). -/
public def withKernelFaithfulMeta (x : MetaM α) (heartbeats : Nat := 400000) : MetaM α := do
  let savedCoreCache := (← getThe Core.State).cache
  modifyThe Core.State fun s => { s with cache := {} }
  try
    let curOpts ← getOptions
    let hb := min (max (maxHeartbeats.get curOpts) heartbeats) 2000000
    let cleanOpts : Options := ({} : Options)
      |>.set `smartUnfolding false
      |>.set `maxHeartbeats hb
      |>.set `maxRecDepth 4096
    let nowHb ← IO.getNumHeartbeats
    withCleanCoreContext cleanOpts nowHb hb do
      Lean.withoutExporting do
        Meta.withFreshCache do
          withReader (fun (_ : Meta.Context) => ({} : Meta.Context)) do
            Meta.withNewMCtxDepth do
              x
  finally
    modifyThe Core.State fun s => { s with cache := savedCoreCache }

/-- Ask Lean's kernel directly to confirm `val : expectedTy` (both closed) under a clamped
heartbeat threshold `[1, USize.size - 1]`, routed through `validateKernelQuery`. -/
def kernelConfirmsHasType (env : Environment) (val expectedTy : Expr) (budget : Nat := 400) :
    IO Bool := do
  unless isClosedExpr val && isClosedExpr expectedTy do return false
  match validateKernelQuery {} #[val, expectedTy] [] (checkLevelParams := true) with
  | .error _ => return false
  | .ok () => pure ()
  let name := freshName env `_olean_auditor_spec_type_check
  let decl := Declaration.defnDecl {
    name, levelParams := [], type := expectedTy, value := val, hints := .opaque, safety := .safe
  }
  let threshold ← kernelHeartbeatThreshold budget
  match env.toKernelEnv.addDeclCore threshold 0 decl none with
  | .ok _ => return true
  | .error _ => return false

/-- Ask Lean's kernel directly to confirm `e = Bool.true` via `Eq.refl Bool.true`. -/
def kernelConfirmsBoolTrue (env : Environment) (e : Expr) (budget : Nat := 400) : IO Bool := do
  unless isClosedExpr e do return false
  let ty := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) e (mkConst ``Bool.true)
  let pf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  kernelAccepts env [] ty pf budget

/-- Result of one global-linear-budget pure head normalization step sequence. -/
public structure HeadNormResult (fuel : Nat) where
  expr : Expr
  certainWhnf : Bool
  rem : { r : Nat // r ≤ fuel }

def natLitToCtor? : Expr → Option Expr
  | .lit (.natVal 0) => some (mkConst ``Nat.zero)
  | .lit (.natVal (n + 1)) => some (mkApp (mkConst ``Nat.succ) (.lit (.natVal n)))
  | _ => none

/-- `"abc"` as the kernel sees it under a projection or a recursor: `String.ofList ['a', 'b', 'c']`. -/
def strLitToOfList? : Expr → Option Expr
  | .lit (.strVal s) => some (mkApp (mkConst ``String.ofList) (toExpr s.toList))
  | _ => none

/-- `Nat` functions the kernel evaluates natively (GMP) when their arguments are literals. -/
def kernelNatAcceleratedOps : List Name :=
  [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.gcd, ``Nat.beq, ``Nat.ble,
   ``Nat.bitwise, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight,
   ``Nat.pow, ``Nat.log2]

def isCtorOrLitHead (env : Environment) (e : Expr) : Bool :=
  match e.getAppFn with
  | .lit _ => true
  | .const c _ =>
    match env.find? c with
    | some (.ctorInfo _) => true
    | _ => false
  | _ => false

def isStructureLikeInduct (env : Environment) (indName : Name) : Option (InductiveVal × ConstructorVal) := do
  let .inductInfo iv ← env.find? indName | none
  guard (iv.ctors.length == 1 && iv.numIndices == 0 && !iv.isRec && !iv.isReflexive && !iv.isUnsafe)
  let ctorName ← iv.ctors.head?
  let .ctorInfo cv ← env.find? ctorName | none
  return (iv, cv)

/-- Total, global-linear-budget pure kernel-faithful weak-head normalizer (`0 partial`, `0 unsafe`).
Threads a single remaining-step budget `{ r : Nat // r ≤ fuel }` across every sub-reduction so
worst-case work is strictly `O(fuel)` even on exponentially branching types (`A4-7`).
Marks `.opaqueInfo` native evaluators `Lean.reduceBool` and `Lean.reduceNat` as undecided
(`certainWhnf := false`) so pure scanning fails closed (`A4-5a`), while stuck variables,
constructors, and stuck recursors on variables return `certainWhnf := true` (`0` false candidates). -/
public def headNormalizeBudget (env : Environment) (e : Expr) (fuel : Nat) (unfoldThm : Bool := true) : HeadNormResult fuel :=
  match fuel with
  | 0 => { expr := e, certainWhnf := false, rem := ⟨0, Nat.le_refl 0⟩ }
  | fuel' + 1 =>
    let liftRes {k : Nat} (hk : k ≤ fuel') (r : HeadNormResult k) : HeadNormResult (fuel' + 1) :=
      { expr := r.expr
        certainWhnf := r.certainWhnf
        rem := ⟨r.rem.1, Nat.le_trans r.rem.2 (Nat.le_trans hk (Nat.le_succ _))⟩ }
    let liftRem {k : Nat} (hk : k ≤ fuel') (r : { x : Nat // x ≤ k }) : { x : Nat // x ≤ fuel' + 1 } :=
      ⟨r.1, Nat.le_trans r.2 (Nat.le_trans hk (Nat.le_succ _))⟩
    match e with
    | .mdata _ b => liftRes (Nat.le_refl _) (headNormalizeBudget env b fuel' unfoldThm)
    | .letE _ _ v b _ => liftRes (Nat.le_refl _) (headNormalizeBudget env (b.instantiate1 v) fuel' unfoldThm)
    | _ =>
      let fn := e.getAppFn
      let args := e.getAppArgs
      match fn with
      | .mdata _ inner =>
        liftRes (Nat.le_refl _) (headNormalizeBudget env (mkAppN inner args) fuel' unfoldThm)
      | .letE _ _ v b _ =>
        liftRes (Nat.le_refl _) (headNormalizeBudget env (mkAppN (b.instantiate1 v) args) fuel' unfoldThm)
      | .lam _ _ body _ =>
        if hEmpty : args.isEmpty then
          { expr := e, certainWhnf := true, rem := ⟨fuel', Nat.le_succ _⟩ }
        else
          let next := mkAppN (body.instantiate1 args[0]!) (args.extract 1 args.size)
          liftRes (Nat.le_refl _) (headNormalizeBudget env next fuel' unfoldThm)
      | .proj structName idx s =>
        let sRes := headNormalizeBudget env s fuel' unfoldThm
        match env.find? structName with
        | some (.inductInfo iv) =>
          match iv.ctors with
          | [ctorName] =>
            match env.find? ctorName with
            | some (.ctorInfo cv) =>
              if sRes.expr.isAppOf ctorName then
                let sArgs := sRes.expr.getAppArgs
                let fieldIdx := cv.numParams + idx
                if hF : fieldIdx < sArgs.size then
                  have : sRes.rem.1 < fuel' + 1 := Nat.lt_succ_of_le sRes.rem.2
                  liftRes sRes.rem.2 (headNormalizeBudget env (mkAppN sArgs[fieldIdx] args) sRes.rem.1 unfoldThm)
                else
                  { expr := mkAppN (.proj structName idx sRes.expr) args
                    certainWhnf := false
                    rem := liftRem (Nat.le_refl _) sRes.rem }
              else
                match strLitToOfList? sRes.expr with
                | some ofList =>
                  -- The kernel converts a string literal under a projection to `String.ofList [..]`
                  -- and keeps reducing; a literal is never a certain stuck structure value.
                  have : sRes.rem.1 < fuel' + 1 := Nat.lt_succ_of_le sRes.rem.2
                  liftRes sRes.rem.2
                    (headNormalizeBudget env (mkAppN (.proj structName idx ofList) args) sRes.rem.1 unfoldThm)
                | none =>
                  { expr := mkAppN (.proj structName idx sRes.expr) args
                    certainWhnf := sRes.certainWhnf
                    rem := liftRem (Nat.le_refl _) sRes.rem }
            | _ =>
              { expr := e, certainWhnf := false, rem := liftRem (Nat.le_refl _) sRes.rem }
          | _ =>
            { expr := e, certainWhnf := false, rem := liftRem (Nat.le_refl _) sRes.rem }
        | _ =>
          { expr := e, certainWhnf := false, rem := liftRem (Nat.le_refl _) sRes.rem }
      | .const c us =>
        if c == ``Lean.reduceBool || c == ``Lean.reduceNat then
          { expr := e, certainWhnf := false, rem := ⟨fuel', Nat.le_succ _⟩ }
        else
          match env.find? c with
          | none => { expr := e, certainWhnf := false, rem := ⟨fuel', Nat.le_succ _⟩ }
          | some (.defnInfo dv) =>
            if dv.levelParams.length == us.length then
              let body := dv.value.instantiateLevelParams dv.levelParams us
              let r := liftRes (Nat.le_refl _) (headNormalizeBudget env (mkAppN body args) fuel' unfoldThm)
              -- The kernel evaluates these `Nat` functions on literals with GMP and never looks at
              -- their bodies, so a body that is stuck (on an axiom inside a well-foundedness proof,
              -- say) proves nothing about the kernel: only a constructor or literal result is certain.
              if kernelNatAcceleratedOps.contains c && !isCtorOrLitHead env r.expr then
                { r with certainWhnf := false }
              else r
            else
              { expr := e, certainWhnf := false, rem := ⟨fuel', Nat.le_succ _⟩ }
          | some (.thmInfo tv) =>
            -- Lean's kernel δ-unfolds theorems exactly like definitions (`is_delta` tests
            -- `has_value`), while `Meta.whnf` never does (`getUnfoldableConst?` answers `none` for
            -- `.thm` at every transparency): a recursor whose major premise is a theorem (`Acc.rec`,
            -- any subsingleton eliminator) reduces in the kernel and is stuck in `MetaM`.
            if !unfoldThm then { expr := e, certainWhnf := true, rem := ⟨fuel', Nat.le_succ _⟩ }
            else if tv.levelParams.length == us.length then
              let body := tv.value.instantiateLevelParams tv.levelParams us
              liftRes (Nat.le_refl _) (headNormalizeBudget env (mkAppN body args) fuel' unfoldThm)
            else
              { expr := e, certainWhnf := false, rem := ⟨fuel', Nat.le_succ _⟩ }
          | some (.recInfo rv) =>
            let majorIdx := rv.getMajorIdx
            if hMaj : majorIdx < args.size then
              let pmmEnd := rv.numParams + rv.numMotives + rv.numMinors
              let pmm := args.extract 0 pmmEnd
              let extra := args.extract (majorIdx + 1) args.size
              if rv.k then
                match rv.rules with
                | [r] =>
                  if r.nfields == 0 && rv.levelParams.length == us.length then
                    let next := mkAppN (r.rhs.instantiateLevelParams rv.levelParams us) (pmm ++ extra)
                    liftRes (Nat.le_refl _) (headNormalizeBudget env next fuel' unfoldThm)
                  else
                    { expr := e, certainWhnf := false, rem := ⟨fuel', Nat.le_succ _⟩ }
                | _ =>
                  { expr := e, certainWhnf := false, rem := ⟨fuel', Nat.le_succ _⟩ }
              else
                let majRes := headNormalizeBudget env args[majorIdx] fuel' unfoldThm
                let majExpr := (natLitToCtor? majRes.expr).getD majRes.expr
                let majFn := majExpr.getAppFn
                let majArgs := majExpr.getAppArgs
                let rule? := match majFn with
                  | .const ctorName _ => rv.rules.find? (fun (r : RecursorRule) => r.ctor == ctorName)
                  | _ => none
                match rule? with
                | some r =>
                  if r.nfields ≤ majArgs.size && rv.levelParams.length == us.length then
                    let fields := majArgs.extract (majArgs.size - r.nfields) majArgs.size
                    let next := mkAppN (r.rhs.instantiateLevelParams rv.levelParams us) (pmm ++ fields ++ extra)
                    have : majRes.rem.1 < fuel' + 1 := Nat.lt_succ_of_le majRes.rem.2
                    liftRes majRes.rem.2 (headNormalizeBudget env next majRes.rem.1 unfoldThm)
                  else
                    { expr := e, certainWhnf := false, rem := liftRem (Nat.le_refl _) majRes.rem }
                | none =>
                  match strLitToOfList? majRes.expr with
                  | some ofList =>
                    -- The kernel turns a string literal major premise into `String.ofList [..]`
                    -- before applying recursor rules (`A1-4`).
                    let nextArgs := args.set! majorIdx ofList
                    have : majRes.rem.1 < fuel' + 1 := Nat.lt_succ_of_le majRes.rem.2
                    liftRes majRes.rem.2 (headNormalizeBudget env (mkAppN fn nextArgs) majRes.rem.1 unfoldThm)
                  | none =>
                    let etaNext? : Option Expr := do
                      guard (rv.levelParams.length == us.length)
                      let [r] := rv.rules | none
                      let .ctorInfo cv ← env.find? r.ctor | none
                      let (iv, _) ← isStructureLikeInduct env cv.induct
                      let fields := (Array.range r.nfields).map fun idx => Expr.proj iv.name idx majExpr
                      return mkAppN (r.rhs.instantiateLevelParams rv.levelParams us) (pmm ++ fields ++ extra)
                    match etaNext? with
                    | some next =>
                      have : majRes.rem.1 < fuel' + 1 := Nat.lt_succ_of_le majRes.rem.2
                      liftRes majRes.rem.2 (headNormalizeBudget env next majRes.rem.1 unfoldThm)
                    | none =>
                      { expr := e, certainWhnf := majRes.certainWhnf, rem := liftRem (Nat.le_refl _) majRes.rem }
            else
              { expr := e, certainWhnf := true, rem := ⟨fuel', Nat.le_succ _⟩ }
          | some (.quotInfo qv) =>
            match qv.kind with
            | .lift =>
              if hMaj : 5 < args.size then
                let qRes := headNormalizeBudget env args[5] fuel' unfoldThm
                if qRes.expr.isAppOf ``Quot.mk && qRes.expr.getAppArgs.size ≥ 3 then
                  let a := qRes.expr.getAppArgs[2]!
                  let f := args[3]!
                  let extra := args.extract 6 args.size
                  have : qRes.rem.1 < fuel' + 1 := Nat.lt_succ_of_le qRes.rem.2
                  liftRes qRes.rem.2 (headNormalizeBudget env (mkAppN f (#[a] ++ extra)) qRes.rem.1 unfoldThm)
                else
                  { expr := e, certainWhnf := qRes.certainWhnf, rem := liftRem (Nat.le_refl _) qRes.rem }
              else
                { expr := e, certainWhnf := true, rem := ⟨fuel', Nat.le_succ _⟩ }
            | .ind =>
              if hMaj : 4 < args.size then
                let qRes := headNormalizeBudget env args[4] fuel' unfoldThm
                if qRes.expr.isAppOf ``Quot.mk && qRes.expr.getAppArgs.size ≥ 3 then
                  let a := qRes.expr.getAppArgs[2]!
                  let f := args[3]!
                  let extra := args.extract 5 args.size
                  have : qRes.rem.1 < fuel' + 1 := Nat.lt_succ_of_le qRes.rem.2
                  liftRes qRes.rem.2 (headNormalizeBudget env (mkAppN f (#[a] ++ extra)) qRes.rem.1 unfoldThm)
                else
                  { expr := e, certainWhnf := qRes.certainWhnf, rem := liftRem (Nat.le_refl _) qRes.rem }
              else
                { expr := e, certainWhnf := true, rem := ⟨fuel', Nat.le_succ _⟩ }
            | .type | .ctor =>
              { expr := e, certainWhnf := true, rem := ⟨fuel', Nat.le_succ _⟩ }
          | some (.inductInfo _) | some (.ctorInfo _) | some (.axiomInfo _) | some (.opaqueInfo _) =>
            { expr := e, certainWhnf := true, rem := ⟨fuel', Nat.le_succ _⟩ }
      | .mvar _ =>
        { expr := e, certainWhnf := false, rem := ⟨fuel', Nat.le_succ _⟩ }
      | _ =>
        { expr := e, certainWhnf := true, rem := ⟨fuel', Nat.le_succ _⟩ }
termination_by fuel

public inductive SpecClassMatch where
  | matched
  | notMatched
  | undecided
  deriving BEq, Repr

/-- Whether an expression still mentions any constant that can transitively reach `specClass`. -/
def exprCanReachSpecClass (specClass : Name) (reach? : Option NameSet) (e : Expr) : Bool :=
  match reach? with
  | some reach => e.getUsedConstants.any reach.contains
  | none => e.getUsedConstants.contains specClass

/-- Pure, total, global-linear-budget conclusion matcher for `specClass targetDefId`.
Shares the single global budget `fuel` across `forallE` stripping, head normalization, and
`defId` argument normalization. When the head is a stuck eliminator (`recInfo`/`quotInfo`),
projection, or bound/free variable whose term can still reach `specClass`, instantiating a binder
could reduce it to `specClass targetDefId`, so this returns `.undecided` (`A1-3`). -/
def specClassConclusionMatchBudget (env : Environment) (specClass : Name) (targetDefId : String)
    (e : Expr) (fuel : Nat) (reach? : Option NameSet := none) (varHeadIsCandidate : Bool := false) :
    SpecClassMatch :=
  match fuel with
  | 0 => .undecided
  | fuel' + 1 =>
    let res := headNormalizeBudget env e (fuel' + 1)
    match res.expr with
    | .forallE _ _ body _ =>
      if _ : res.rem.1 < fuel' + 1 then
        specClassConclusionMatchBudget env specClass targetDefId body res.rem.1 reach? varHeadIsCandidate
      else
        specClassConclusionMatchBudget env specClass targetDefId body fuel' reach? varHeadIsCandidate
    | e' =>
      if !res.certainWhnf then .undecided
      else
        match e'.getAppFn with
        | .const c _ =>
          if c == specClass then
            let args := e'.getAppArgs
            if args.size == 1 then
              let argRes := headNormalizeBudget env args[0]! res.rem.1
              match argRes.expr with
              | .lit (.strVal s) => if s == targetDefId then .matched else .notMatched
              | _ => .undecided
            else .undecided
          else
            let isElim := match env.find? c with
              | some (.recInfo _) | some (.quotInfo _) => true
              | _ => false
            if isElim && (varHeadIsCandidate || exprCanReachSpecClass specClass reach? e') then
              .undecided
            else
              .notMatched
        | .bvar _ | .fvar _ =>
          -- A variable conclusion (`{T : Type 1} → [h : Holder T] → T`) unifies with every goal:
          -- for a *registered instance* that is a candidate whatever constants it mentions.
          if varHeadIsCandidate || exprCanReachSpecClass specClass reach? e' then .undecided else .notMatched
        | .proj _ _ _ =>
          -- A stuck projection conclusion (`[c : Carrier] → c.ty`) can equally instantiate to any
          -- `specClass targetDefId` when registered via a forged `Meta.instanceExtension` entry (`A2-1a`).
          if varHeadIsCandidate || exprCanReachSpecClass specClass reach? e' then .undecided else .notMatched
        | _ => .notMatched
termination_by fuel

public def specClassConclusionMatch (env : Environment) (specClass : Name) (targetDefId : String)
    (ty : Expr) (fuel : Nat := 256) : SpecClassMatch :=
  specClassConclusionMatchBudget env specClass targetDefId ty fuel none

/-- Module-reachability filter: indices of imported modules that transitively depend on `targetMod`. -/
def reachingModuleIndices (env : Environment) (targetMod : Name) : Array Nat := Id.run do
  let n := env.header.modules.size
  let mut reach : Std.HashSet Name := ({} : Std.HashSet Name).insert targetMod
  let mut changed := true
  for _ in [0:n + 1] do
    if !changed then break
    changed := false
    for h : i in [0:n] do
      let m := env.header.modules[i].module
      if !reach.contains m then
        let data := env.header.moduleData[i]!
        if data.imports.any (fun imp => reach.contains imp.module) then
          reach := reach.insert m
          changed := true
  let mut idxs : Array Nat := #[]
  for h : i in [0:n] do
    if reach.contains env.header.modules[i].module then
      idxs := idxs.push i
  return idxs

/-- Reverse-BFS over all constants in modules that import `specClass`'s defining module (plus live
local constants in `env.constants.map₂`) to find the sound over-approximation of constants whose
transitive `declEdges` can ever mention `specClass`. Returns `none` on fuel exhaustion so callers
fail closed and inspect every eligible declaration. -/
def constsReachingSpecClass (env : Environment) (specClass : Name) (modIdxs : Array Nat) :
    Option NameSet := Id.run do
  let mut rev : Std.HashMap Name (Array Name) := {}
  let mut total := 0
  let addEdges (ci : ConstantInfo) (r : Std.HashMap Name (Array Name)) :
      Std.HashMap Name (Array Name) :=
    (declEdges ci).foldl (init := r) fun acc dep =>
      acc.insert dep ((acc.getD dep #[]).push ci.name)
  for i in modIdxs do
    for ci in env.header.moduleData[i]!.constants do
      total := total + 1
      rev := addEdges ci rev
  for (_, ci) in env.constants.map₂.toList do
    total := total + 1
    rev := addEdges ci rev
  let mut reach : NameSet := NameSet.empty.insert specClass
  let mut pending : List Name := [specClass]
  let mut done := false
  for _ in [0:total + 64] do
    match pending with
    | [] => done := true; break
    | cur :: rest =>
      pending := rest
      for parent in rev.getD cur #[] do
        unless reach.contains parent do
          reach := reach.insert parent
          pending := parent :: pending
  if done then return some reach else return none

/-- Collect candidate declarations (`.defnInfo`, `.opaqueInfo`, `.axiomInfo`) in modules that can
reach `specClass` (plus live local constants in `env.constants.map₂`), along with the reverse-BFS
`reach?` set, excluding only Lean's compiler-generated `<SpecClass>.mk._flat_ctor` constructor
wrapper in `specClass`'s own defining module and declarations whose type's transitive constant
closure cannot mention `specClass`. -/
def candidateDeclsForSpecClassWithReach (env : Environment) (specClass : Name) :
    Array (Name × ConstantInfo) × Option NameSet := Id.run do
  let specOrigin := origin? env specClass
  let flatCtorName := (specClass.str "mk").str "_flat_ctor"
  let modIdxs := match specOrigin with
    | some targetMod => reachingModuleIndices env targetMod
    | none => #[]
  let reach? := constsReachingSpecClass env specClass modIdxs
  let isEligible (ci : ConstantInfo) : Bool :=
    match ci with
    | .defnInfo _ | .opaqueInfo _ | .axiomInfo _ =>
      if ci.name == flatCtorName && origin? env ci.name == specOrigin then
        false
      else
        match reach? with
        | none => true
        | some reach => ci.type.getUsedConstants.any reach.contains
    | _ => false
  let mut out : Array (Name × ConstantInfo) := #[]
  for i in modIdxs do
    let data := env.header.moduleData[i]!
    for ci in data.constants do
      if isEligible ci then
        out := out.push (ci.name, ci)
  for (n, ci) in env.constants.map₂.toList do
    if isEligible ci then
      out := out.push (n, ci)
  return (out, reach?)

/-- Pure global-linear-budget uniqueness scan for `(specClass, targetDefId)`. -/
public def specInstanceCandidates (env : Environment) (specClass : Name) (targetDefId : String)
    (fuel : Nat := 256) : Array Name := Id.run do
  let (decls, reach?) := candidateDeclsForSpecClassWithReach env specClass
  let mut cands : Array Name := #[]
  let mut seen : NameSet := {}
  for (n, ci) in decls do
    if seen.contains n then continue
    match specClassConclusionMatchBudget env specClass targetDefId ci.type fuel reach? with
    | .matched | .undecided =>
      seen := seen.insert n
      cands := cands.push n
    | .notMatched => pure ()
  return cands.qsort (fun a b => a.toString < b.toString)

/-- `MetaM` uniqueness scan for `(specClass, targetDefId)` running inside `withKernelFaithfulMeta`
with `Meta.withTransparency .all`.

`Meta.whnf` is strictly weaker than the kernel in two measured ways: it never δ-unfolds theorems
(`getUnfoldableConst?` answers `none` for `.thm` at every transparency, so `Acc.rec … thm` is stuck
where the kernel reduces it), and it leaves the result of `Lean.reduceNat` unnormalized (`A4-5b`).
A "not the specification class" answer is therefore believed only when the kernel-faithful pure
normalizer (`specClassConclusionMatchBudget`) is certain of it as well, whatever head `Meta.whnf`
stopped at (including dependent stuck eliminators/projections/variables reaching `specClass`,
`A1-3`). A type whose dependency closure reaches a kernel-native evaluator is never normalized at
all (that would run audited code inside the auditor): it is a candidate. -/
public def specInstanceCandidatesMeta (specClass : Name) (targetDefId : String) (fuel : Nat := 256) :
    MetaM (Array Name) :=
  withKernelFaithfulMeta do
    let env ← getEnv
    let (decls, reach?) := candidateDeclsForSpecClassWithReach env specClass
    let nativeFuel := envConstantCount env + 64
    let (specNative, clean0) := reachesNativeEvaluator env #[specClass] {} nativeFuel
    let specIsProp ← if specNative then pure true else try
        Meta.withTransparency .all (Meta.isProp (mkApp (mkConst specClass []) (mkStrLit targetDefId)))
      catch _ => pure true
    let mut cands : Array Name := #[]
    let mut seen : NameSet := {}
    let mut clean : NameSet := clean0
    for (n, ci) in decls do
      if seen.contains n then continue
      let (native, clean') := reachesNativeEvaluator env ci.type.getUsedConstants clean nativeFuel
      clean := clean'
      let isCand ← if native then pure true else try
          Meta.withTransparency .all do
            if !specIsProp then
              if ← Meta.isProp ci.type then
                return false
            Meta.forallTelescopeReducing ci.type fun _ body => do
              let body ← Meta.whnf body
              let fn := body.getAppFn
              let args := body.getAppArgs
              if fn.isConstOf specClass then
                if args.size == 1 then
                  let arg ← Meta.whnf args[0]!
                  match arg with
                  | .lit (.strVal s) => return s == targetDefId
                  | _ => return true
                else
                  return true
              else
                match specClassConclusionMatchBudget env specClass targetDefId ci.type fuel reach? with
                | .matched | .undecided => return true
                | .notMatched => return false
        catch _ =>
          pure true
      if isCand then
        seen := seen.insert n
        cands := cands.push n
    return cands.qsort (fun a b => a.toString < b.toString)

public inductive ExpectedSpec where
  | direct (req ens : Expr)
  | modular (envAssumed pre post : Expr)

public structure SpecAuditCtx where
  toolchainProv : Std.HashSet Name
  allowedAxioms : Array (String × String)
  trustedOriginMod : Name := trustedVerifModName
  specLibOriginMod : Name := specLibModName
  allowLocalDecls : Bool := false
  useSynthInstance : Bool := false
  budget : Nat := 400

def SpecAuditCtx.forLoaded (L : Loaded) (budget : Nat := 400) : SpecAuditCtx where
  toolchainProv := L.toolchainProv
  allowedAxioms := L.req.axioms
  allowLocalDecls := false
  useSynthInstance := false
  budget := budget

public def SpecAuditCtx.forLiveMeta (env : Environment) (budget : Nat := 400) : SpecAuditCtx := Id.run do
  let mut toolProv : Std.HashSet Name := {}
  for m in env.header.modules do
    if m.module.getRoot == `Init || m.module.getRoot == `Std || m.module.getRoot == `Lean then
      toolProv := toolProv.insert m.module
  return {
    toolchainProv := toolProv
    allowedAxioms := #[("propext", "Init.Core"), ("Quot.sound", "Init.Prelude"), ("Classical.choice", "Init.Prelude")]
    allowLocalDecls := true
    useSynthInstance := true
    budget := budget
  }

def effectiveOrigin? (env : Environment) (ctx : SpecAuditCtx) (n : Name) : Option Name :=
  match origin? env n with
  | some m => some m
  | none => if ctx.allowLocalDecls && (env.find? n).isSome then some env.header.mainModule else none

/-- Build a set of non-toolchain `@[csimp]` target names (both module entries and live state)
for single-declaration closure checks in spec-strength gates. -/
def nonToolchainCSimpTargets (env : Environment) (toolchainProv : Std.HashSet Name) : NameSet := Id.run do
  let mut toolTriples : Std.HashSet (Name × Name × Name) := {}
  let mut bad : NameSet := {}
  for h : i in [0:env.header.modules.size] do
    let m := env.header.modules[i].module
    let isTool := toolchainProv.contains m
    for e in Compiler.CSimp.ext.ext.getModuleEntries env i ++ Compiler.CSimp.ext.ext.getModuleIREntries env i do
      let ent := match e with | .global a => a | .scoped _ a => a
      if isTool then
        toolTriples := toolTriples.insert (ent.fromDeclName, ent.toDeclName, ent.thmName)
      else
        bad := bad.insert ent.fromDeclName
  let st := Compiler.CSimp.ext.ext.getState env
  for frame in st.stateStack do
    for (k, ent) in frame.state.map.toList do
      unless k == ent.fromDeclName && toolTriples.contains (k, ent.toDeclName, ent.thmName) do
        bad := bad.insert k
  for e in st.newEntries do
    let ent := match e with | .global a => a | .scoped _ a => a
    unless toolTriples.contains (ent.fromDeclName, ent.toDeclName, ent.thmName) do
      bad := bad.insert ent.fromDeclName
  for (_, entries) in st.scopedEntries.map.toList do
    for ent in entries.toArray do
      unless toolTriples.contains (ent.fromDeclName, ent.toDeclName, ent.thmName) do
        bad := bad.insert ent.fromDeclName
  return bad

/-- Standalone bounded kernel-dependency audit of `roots` returning a fresh `Array Violation`
(never reusing an outer `seen` set so audit-before-coverage `A1-4` is never masked), plus a
whole-module + live `env.constants.map₂` unreferenced-axiom sweep (`leanprover/lean4#16781`). -/
public def auditDeclsForSpec (env : Environment) (ctx : SpecAuditCtx) (roots : Array Name)
    (constructive : Bool) : Array Violation :=
  (StateT.run (m := Id) (s := (#[], ({} : Std.HashSet (String × Name)))) do
    let addV (tag : String) (decl mod : Name) (detail : String) : StateM (Array Violation × Std.HashSet (String × Name)) Unit :=
      modify fun (vs, sv) => if sv.contains (tag, decl) then (vs, sv) else (vs.push { tag, decl, module := mod, detail }, sv.insert (tag, decl))
    let checkSpecAx (ci : ConstantInfo) (m : Name) : StateM (Array Violation × Std.HashSet (String × Name)) Unit := do
      let (n, isTool) := (ci.name, ctx.toolchainProv.contains m)
      if n == ``sorryAx then addV "sorryAxiomReached" n m "incomplete proof (sorryAx)"
      else if isTool && structuredAxiomAllowed (ctx.allowedAxioms.filterMap fun (a, am) =>
          match parseCanonicalName? .userDecl a, parseCanonicalName? .module am with
          | some an, some amn => some (an, amn)
          | _, _ => none) n m && (!constructive || n == ``propext || n == ``Quot.sound) then pure ()
      else if isFoundationalAxiomName n && !isTool then addV "unapprovedAxiom" n m "non-toolchain re-declaration of foundational axiom"
      else if n == ``Classical.choice && constructive then addV "unapprovedAxiom" n m "Classical.choice is forbidden under constructive policy"
      else if nativeBuiltinAxioms.contains n then addV (if isTool then "nativeDecideReached" else "unapprovedAxiom") n m "native evaluation axiom"
      else if hasNativeComponent n then
        let wf := match n with
          | .str _ l => l.startsWith "ax_" && ci.levelParams.isEmpty && ci.type.isAppOfArity ``Eq 3 &&
            (match ci.type.getAppFn with | .const _ [lv] => lv == Level.one | _ => false) && ci.type.getAppArgs[0]! == mkConst ``Bool &&
            ci.type.getAppArgs[2]! == mkConst ``Bool.true && ci.type.getAppArgs[1]! != mkConst ``Bool.false && isClosedExpr ci.type.getAppArgs[1]! &&
            ([``Eq, ``Bool, ``Bool.true].all fun c => (origin? env c).any (ctx.toolchainProv.contains ·))
          | _ => false
        addV (if wf then "nativeDecideReached" else "unapprovedAxiom") n m "native_decide axiom"
      else addV "unapprovedAxiom" n m "axiom outside locked policy"
    let badCSimp := nonToolchainCSimpTargets env ctx.toolchainProv
    let fuel := env.header.moduleData.foldl (fun a d => a + d.constants.size) 0 + env.constants.map₂.toList.length + 64
    let mut (visited, pending, rootMods, done) : NameSet × List Name × NameSet × Bool := ({}, [], {}, false)
    for r in roots do
      if let some m := effectiveOrigin? env ctx r then if !ctx.toolchainProv.contains m then rootMods := rootMods.insert m
      unless visited.contains r do visited := visited.insert r; pending := r :: pending
    for _ in [0:fuel] do
      match pending with
      | [] => done := true; break
      | n :: rest =>
        pending := rest
        let some ci := env.find? n | addV "missingDeclaration" n ((effectiveOrigin? env ctx n).getD .anonymous) "dependency not found"; continue
        let some m := effectiveOrigin? env ctx n | addV "missingDeclaration" n .anonymous "dependency without module origin"; continue
        let isTool := ctx.toolchainProv.contains m; if !isTool then rootMods := rootMods.insert m
        if let .quotInfo qv := ci then
          if let .error v := validateQuotInfo m isTool qv then addV v.tag v.decl v.module v.detail
        unless declIsClosed ci do addV "openExpression" n m "open expression in stored declaration"
        if ci.isUnsafe then addV "unsafeDeclaration" n m "unsafe declaration reached"
        else if ci.isPartial then addV "partialOrUnsafeRecDependency" n m "partial declaration reached"
        if kernelNativeEvaluators.contains n then addV "nativeDecideReached" n m "kernel-native evaluator (Lean.reduceBool / Lean.reduceNat) reached"
        if isShareCommonName env n then addV "shareCommonForbidden" n m "Init.ShareCommon reached"
        if let .opaqueInfo _ := ci then if (env.find? (n.str "_unsafe_rec")).any fun s => s.isPartial || s.isUnsafe then addV "partialOrUnsafeRecDependency" n m "partial def (opaque with _unsafe_rec) reached"
        if !isTool then
          for k in overrideKinds env ctx.toolchainProv n do
            addV "compilerOverrideAttribute" n m k
            if k == "export" then addV "forbiddenExportAttr" n m "@[export] attribute forbidden"
          if n == `main then addV "forbiddenExportAttr" n m "unannotated `main` forbidden"
          if hasKernelFreshComponent n then addV "kernelFreshCollision" n m "declaration carries forbidden _kernel_fresh name"
        if badCSimp.contains n then addV "compilerOverrideAttribute" n m "csimp_target"
        if ci matches .axiomInfo _ then checkSpecAx ci m
        for d in declEdges ci do unless visited.contains d do visited := visited.insert d; pending := d :: pending
    unless done do addV "auditFuelExhausted" (roots.getD 0 .anonymous) .anonymous "spec-strength dependency closure exhausted its fuel"
    let mut mIdx : Std.HashMap Name Nat := {}
    for h : i in [0:env.header.modules.size] do mIdx := mIdx.insert env.header.modules[i].module i
    let mut impPending := rootMods.toList
    for _ in [0:env.header.modules.size + 1] do
      match impPending with
      | [] => break
      | rm :: rest =>
        impPending := rest
        if let some ri := mIdx[rm]? then
          for imp in env.header.moduleData[ri]!.imports do
            if !ctx.toolchainProv.contains imp.module && !rootMods.contains imp.module then rootMods := rootMods.insert imp.module; impPending := imp.module :: impPending
    for h : i in [0:env.header.modules.size] do
      let m := env.header.modules[i].module
      if rootMods.contains m then for ci in env.header.moduleData[i]!.constants do if ci matches .axiomInfo _ then checkSpecAx ci m
    for (n, ci) in env.constants.map₂.toList do if ci matches .axiomInfo _ then checkSpecAx ci ((effectiveOrigin? env ctx n).getD env.header.mainModule)).2.1

def parseMutantCategoryExpr? (cat : String) : Option Expr :=
  match cat with
  | "wrongReturn" => some (mkConst (mutantCategoryPrefix.str "wrongReturn"))
  | "wrapOverflow" => some (mkConst (mutantCategoryPrefix.str "wrapOverflow"))
  | "truncatedLength" => some (mkConst (mutantCategoryPrefix.str "truncatedLength"))
  | "swappedByteOrder" => some (mkConst (mutantCategoryPrefix.str "swappedByteOrder"))
  | "offByOneScalar" => some (mkConst (mutantCategoryPrefix.str "offByOneScalar"))
  | "wrongBranchTag" => some (mkConst (mutantCategoryPrefix.str "wrongBranchTag"))
  | "unpreservedFrame" => some (mkConst (mutantCategoryPrefix.str "unpreservedFrame"))
  | _ =>
    if cat.startsWith "custom:" then
      some (mkApp (mkConst (mutantCategoryPrefix.str "custom")) (mkStrLit (cat.drop 7).toString))
    else
      none

def mkUncurryPre (rawPre : Expr) : Expr :=
  let valTy := mkConst mirValueName
  let memTy := mkConst mirMemoryName
  let listValTy := mkApp (mkConst ``List [Level.zero]) valTy
  let inTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) listValTy memTy
  Expr.lam `p inTy
    (mkApp2 rawPre (Expr.proj ``Prod 0 (.bvar 0)) (Expr.proj ``Prod 1 (.bvar 0)))
    .default

def mkUncurryPost (rawPost : Expr) : Expr :=
  let valTy := mkConst mirValueName
  let memTy := mkConst mirMemoryName
  let listValTy := mkApp (mkConst ``List [Level.zero]) valTy
  let inTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) listValTy memTy
  let outTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) valTy memTy
  Expr.lam `p inTy
    (Expr.lam `q outTy
      (mkApp4 rawPost
        (Expr.proj ``Prod 0 (.bvar 1)) (Expr.proj ``Prod 1 (.bvar 1))
        (Expr.proj ``Prod 0 (.bvar 0)) (Expr.proj ``Prod 1 (.bvar 0)))
      .default)
    .default

def directCertHeads : Array Name := #[
  certSpecStrengthName, certMultiMutantName, certDeterministicName, certInputSensitiveName]

def modularCertHeads : Array Name := #[
  certModularSpecStrengthName, certModularMultiMutantName,
  certModularDeterministicName, certModularInputSensitiveName]

def typeLevelOf? (ty : Expr) : MetaM (Option Level) := do
  let lvl ← Meta.getLevel ty
  match lvl.normalize with
  | .succ u => return some u
  | _ => return none

/-- Direct cert-bound spec-strength gate (`R6`, `R8`, `A1-4`, `A3-3a/b/d`, `B4-5`, `W6`):
1. Resolves caller-assigned mvars (`instantiateMVars`) and requires all expected expressions to be
   closed (`isClosedExpr`, rejecting unassigned mvars/fvars/loose bvars as `specStrengthCertInvalidType`).
2. Audits `certName` under **constructive** policy (`[propext, Quot.sound]`, zero `Classical.choice`,
   zero `sorryAx`, zero overrides/unsafe/partial) **BEFORE** evaluating `coversCategory` (`A1-4`).
3. Checks certificate head provenance (`Anneal.OleanSpecStrengthAuditor`), required tier flags, and
   confirms `certName : boundTy` directly in Lean's kernel (`kernelConfirmsHasType`, `A3-3a/d`).
4. For each `cat ∈ requiredCategories`, checks `coversCategory cert cat` under `withKernelFaithfulMeta`
   and confirms `coversCategory cert cat = Bool.true` directly in Lean's kernel (`A3-3b`). -/
def auditSpecStrengthCertCore (ctx : SpecAuditCtx) (certName : Name) (expected : ExpectedSpec)
    (requiredCategories : Array String := #[])
    (requireDeterministic : Bool := false)
    (requireInputSensitive : Bool := false) : MetaM (Array Violation) := do
  -- Substitute caller-assigned metavariables BEFORE entering `withNewMCtxDepth` (`W6`), then
  -- verify strict closedness (`B4-5`).
  let expectedInst ← match expected with
    | .direct req ens =>
      pure (ExpectedSpec.direct (← instantiateMVars req) (← instantiateMVars ens))
    | .modular envA pre post =>
      pure (ExpectedSpec.modular (← instantiateMVars envA) (← instantiateMVars pre) (← instantiateMVars post))
  withKernelFaithfulMeta (heartbeats := max (ctx.budget * 1000) 400000) do
    let env ← getEnv
    let certMod := (effectiveOrigin? env ctx certName).getD .anonymous
    let singleV (tag : String) (detail : String) : Array Violation :=
      #[{ tag, decl := certName, module := certMod, detail }]
    -- Step 1: closedness & native-evaluator pre-pass on expected specification expressions (`B4-5`, `A1-2a`).
    let expectedClosed := match expectedInst with
      | .direct req ens => isClosedExpr req && isClosedExpr ens
      | .modular envA pre post => isClosedExpr envA && isClosedExpr pre && isClosedExpr post
    unless expectedClosed do
      return singleV "specStrengthCertInvalidType"
        "expected specification expression is not closed (contains fvar, mvar, level mvar, or loose bvar)"
    let expectedConsts : Array Name := match expectedInst with
      | .direct req ens => req.getUsedConstants ++ ens.getUsedConstants
      | .modular envA pre post => envA.getUsedConstants ++ pre.getUsedConstants ++ post.getUsedConstants
    let (expNative, _) := reachesNativeEvaluator env expectedConsts {} (envConstantCount env + 64)
    if expNative then
      return singleV "nativeDecideReached"
        "kernel-native evaluator (Lean.reduceBool / Lean.reduceNat) reachable from expected specification expression"
    -- Step 2: existence & constructive audit BEFORE coverage (`A1-4`).
    let some certCi := env.find? certName
      | return singleV "specStrengthCertMissing" s!"spec-strength certificate {certName} not found"
    let certViolations := auditDeclsForSpec env ctx #[certName] (constructive := true)
    if !certViolations.isEmpty then
      return certViolations
    unless certCi.levelParams.isEmpty do
      return singleV "specStrengthCertInvalidType"
        s!"spec-strength certificate {certName} must be monomorphic (got universe params {certCi.levelParams})"
    -- Step 3: verify head type provenance and confirm binding in Lean's kernel (`A3-3a/d`).
    let certTy ← try Meta.withTransparency .all (Meta.whnf certCi.type) catch _ => pure certCi.type
    let .const headName _ := certTy.getAppFn
      | return singleV "specStrengthCertInvalidType"
          s!"certificate {certName} type does not reduce to a recognized certificate head"
    unless origin? env headName == some ctx.specLibOriginMod do
      return singleV "specStrengthCertInvalidType"
        s!"certificate head {headName} does not originate from {ctx.specLibOriginMod}"
    match expectedInst with
    | .direct req ens =>
      unless directCertHeads.contains headName do
        return singleV "specStrengthCertInvalidType"
          s!"expected direct certificate head, got {headName}"
      if requireDeterministic && headName != certDeterministicName then
        return singleV "specStrengthCertInvalidType"
          s!"deterministic certificate required, got {headName}"
      if requireInputSensitive && headName != certInputSensitiveName then
        return singleV "specStrengthCertInvalidType"
          s!"input-sensitive certificate required, got {headName}"
      if !requiredCategories.isEmpty && headName != certMultiMutantName then
        return singleV "specStrengthCoverageGap"
          s!"required mutant categories {requiredCategories} need MultiMutantSpecCert, got {headName}"
      let αβ? ← try
          Meta.withTransparency .all do
            let reqTy ← Meta.whnf (← Meta.inferType req)
            let ensTy ← Meta.whnf (← Meta.inferType ens)
            match reqTy, ensTy with
            | .forallE _ α _ _, .forallE _ _ ensCod _ =>
              let ensCod' ← Meta.whnf ensCod
              match ensCod' with
              | .forallE _ β _ _ =>
                let α ← instantiateMVars α
                let β ← instantiateMVars β
                if !isClosedExpr α || !isClosedExpr β then return none
                let some u ← typeLevelOf? α | return none
                let some v ← typeLevelOf? β | return none
                return some (α, β, u, v)
              | _ => return none
            | _, _ => return none
        catch _ => pure none
      let some (α, β, u, v) := αβ?
        | return singleV "specStrengthCertInvalidType"
            "cannot infer closed domain/codomain types from expected (req, ens)"
      let boundTy := mkApp4 (mkConst headName [u, v]) α β req ens
      let metaOk ← try Meta.withTransparency .all (Meta.isDefEq certTy boundTy) catch _ => pure false
      unless metaOk do
        return singleV "specStrengthCertInvalidType"
          s!"certificate {certName} does not match expected specification"
      let kernOk ← liftM (m := IO) (kernelConfirmsHasType env (mkConst certName []) boundTy ctx.budget)
      unless kernOk do
        return singleV "specStrengthCertInvalidType"
          s!"kernel rejected certificate binding for {certName}"
      -- Step 4: verify required mutant categories in Lean's kernel (`R8`, `A3-3b`).
      if !requiredCategories.isEmpty then
        unless origin? env directCoversCategoryName == some ctx.specLibOriginMod &&
            [``Eq, ``Bool, ``Bool.true].all (fun c => (origin? env c).any (ctx.toolchainProv.contains ·)) do
          return singleV "specStrengthCoverageGap" "coversCategory or Bool/Eq provenance check failed"
        let mut missing : Array String := #[]
        for catStr in requiredCategories do
          match parseMutantCategoryExpr? catStr with
          | none => missing := missing.push catStr
          | some catExpr =>
            let covExpr := mkApp6 (mkConst directCoversCategoryName [u, v]) α β req ens (mkConst certName []) catExpr
            let metaTrue ← try
                let v ← Meta.withTransparency .all (Meta.whnf covExpr)
                pure (v == mkConst ``Bool.true)
              catch _ => pure false
            let kernTrue ← if metaTrue then
                liftM (m := IO) (kernelConfirmsBoolTrue env covExpr ctx.budget)
              else pure false
            unless kernTrue do
              missing := missing.push catStr
        if !missing.isEmpty then
          return singleV "specStrengthCoverageGap"
            s!"certificate {certName} missing required mutant categories: {missing}"
      return #[]
    | .modular envA pre post =>
      unless modularCertHeads.contains headName do
        return singleV "specStrengthCertInvalidType"
          s!"expected modular certificate head, got {headName}"
      if requireDeterministic && headName != certModularDeterministicName then
        return singleV "specStrengthCertInvalidType"
          s!"modular deterministic certificate required, got {headName}"
      if requireInputSensitive && headName != certModularInputSensitiveName then
        return singleV "specStrengthCertInvalidType"
          s!"modular input-sensitive certificate required, got {headName}"
      if !requiredCategories.isEmpty && headName != certModularMultiMutantName then
        return singleV "specStrengthCoverageGap"
          s!"required mutant categories {requiredCategories} need ModularMultiMutantSpecCert, got {headName}"
      let boundTy := mkApp3 (mkConst headName []) envA pre post
      let metaOk ← try Meta.withTransparency .all (Meta.isDefEq certTy boundTy) catch _ => pure false
      unless metaOk do
        return singleV "specStrengthCertInvalidType"
          s!"modular certificate {certName} does not match expected (envAssumed, pre, post)"
      let kernOk ← liftM (m := IO) (kernelConfirmsHasType env (mkConst certName []) boundTy ctx.budget)
      unless kernOk do
        return singleV "specStrengthCertInvalidType"
          s!"kernel rejected modular certificate binding for {certName}"
      if !requiredCategories.isEmpty then
        unless origin? env modularCoversCategoryName == some ctx.specLibOriginMod &&
            [``Eq, ``Bool, ``Bool.true].all (fun c => (origin? env c).any (ctx.toolchainProv.contains ·)) do
          return singleV "specStrengthCoverageGap" "modular coversCategory or Bool/Eq provenance check failed"
        let mut missing : Array String := #[]
        for catStr in requiredCategories do
          match parseMutantCategoryExpr? catStr with
          | none => missing := missing.push catStr
          | some catExpr =>
            let covExpr := mkApp5 (mkConst modularCoversCategoryName []) envA pre post (mkConst certName []) catExpr
            let metaTrue ← try
                let v ← Meta.withTransparency .all (Meta.whnf covExpr)
                pure (v == mkConst ``Bool.true)
              catch _ => pure false
            let kernTrue ← if metaTrue then
                liftM (m := IO) (kernelConfirmsBoolTrue env covExpr ctx.budget)
              else pure false
            unless kernTrue do
              missing := missing.push catStr
        if !missing.isEmpty then
          return singleV "specStrengthCoverageGap"
            s!"modular certificate {certName} missing required mutant categories: {missing}"
      return #[]

/-- Live `MetaM` convenience wrapper for `auditSpecStrengthCertCore`. -/
public def auditSpecStrengthCert (certName : Name) (expected : ExpectedSpec)
    (requiredCategories : Array String := #[])
    (requireDeterministic : Bool := false)
    (requireInputSensitive : Bool := false)
    (budget : Nat := 400) : MetaM (Array Violation) := do
  let ctx := SpecAuditCtx.forLiveMeta (← getEnv) budget
  auditSpecStrengthCertCore ctx certName expected requiredCategories requireDeterministic requireInputSensitive

/-- Claim-bound spec-strength gate (`R11`, `A1-6`, `A2-4b`, `A3-3a/e`):
requires `thmName` to be a `.thmInfo` (`requireClaimTheorem := true`), audits `thmName` under
strict standard policy, extracts `(envAssumed,) pre, post` from `VerificationResult` /
`StatefulVerificationResult` / `TotalVerificationResult` / `ModularVerificationResult`
(provenance-verified + kernel-confirmed via `kernelConfirmsHasType`), and validates `certName`
against the exact extracted contract under constructive policy. -/
def auditClaimSpecStrengthCore (ctx : SpecAuditCtx) (thmName certName : Name)
    (requiredCategories : Array String := #[])
    (requireDeterministic : Bool := false)
    (requireInputSensitive : Bool := false) : MetaM (Array Violation) :=
  withKernelFaithfulMeta (heartbeats := max (ctx.budget * 1000) 400000) do
    let env ← getEnv
    let thmMod := (effectiveOrigin? env ctx thmName).getD .anonymous
    let singleV (tag : String) (detail : String) : Array Violation :=
      #[{ tag, decl := thmName, module := thmMod, detail }]
    let some thmCi := env.find? thmName
      | return singleV "missingDeclaration" s!"claim declaration {thmName} not found"
    unless thmCi matches .thmInfo _ do
      return singleV "specStrengthCertInvalidType"
        s!"claim {thmName} must be a theorem (.thmInfo), got {kindOf thmCi}"
    -- Audit the claim theorem BEFORE structural/levelParam checks (`A1-2b`, mirroring `B1-6`),
    -- so a universe-polymorphic `sorry`/axiom/native claim is never masked as `specStrengthCertInvalidType`.
    let thmViolations := auditDeclsForSpec env ctx #[thmName] (constructive := false)
    if !thmViolations.isEmpty then
      return thmViolations
    unless thmCi.levelParams.isEmpty do
      return singleV "specStrengthCertInvalidType"
        s!"claim theorem {thmName} must be monomorphic"
    let thmTy ← try Meta.withTransparency .all (Meta.whnf thmCi.type) catch _ => pure thmCi.type
    let .const headName [] := thmTy.getAppFn
      | return singleV "specStrengthCertInvalidType"
          s!"claim {thmName} type does not reduce to a recognized VerificationResult head"
    let args := thmTy.getAppArgs
    unless args.size == 1 do
      return singleV "specStrengthCertInvalidType"
        s!"claim {thmName} head {headName} expected 1 argument, got {args.size}"
    unless origin? env headName == some ctx.trustedOriginMod do
      return singleV "specStrengthCertInvalidType"
        s!"claim head {headName} does not originate from {ctx.trustedOriginMod}"
    let c ← instantiateMVars args[0]!
    unless isClosedExpr c do
      return singleV "specStrengthCertInvalidType"
        s!"extracted claim argument of {thmName} is not closed"
    -- Kernel confirmation that `thmName` genuinely has type `headName c` (`A3-3e`).
    let claimKernOk ← liftM (m := IO)
      (kernelConfirmsHasType env (mkConst thmName []) (mkApp (mkConst headName []) c) ctx.budget)
    unless claimKernOk do
      return singleV "specStrengthCertInvalidType"
        s!"kernel rejected claim type {headName} for {thmName}"
    let expected? : Option ExpectedSpec :=
      if headName == claimVerificationResultName then
        let pre := mkApp (mkConst `Trusted.VerificationResult.Claim.pre) c
        let post := mkApp (mkConst `Trusted.VerificationResult.Claim.post) c
        some (.direct pre post)
      else if headName == claimStatefulVerificationResultName then
        let rawPre := mkApp (mkConst `Trusted.VerificationResult.StatefulClaim.pre) c
        let rawPost := mkApp (mkConst `Trusted.VerificationResult.StatefulClaim.post) c
        some (.direct (mkUncurryPre rawPre) (mkUncurryPost rawPost))
      else if headName == claimTotalVerificationResultName then
        let rawPre := mkApp (mkConst `Trusted.VerificationResult.TotalClaim.pre) c
        let rawPost := mkApp (mkConst `Trusted.VerificationResult.TotalClaim.post) c
        some (.direct (mkUncurryPre rawPre) (mkUncurryPost rawPost))
      else if headName == claimModularVerificationResultName then
        let envA := mkApp (mkConst `Trusted.VerificationResult.ModularClaim.envAssumed) c
        let pre := mkApp (mkConst `Trusted.VerificationResult.ModularClaim.pre) c
        let post := mkApp (mkConst `Trusted.VerificationResult.ModularClaim.post) c
        some (.modular envA pre post)
      else
        none
    let some expected := expected?
      | return singleV "specStrengthCertInvalidType"
          s!"unsupported claim head {headName} on {thmName}"
    auditSpecStrengthCertCore ctx certName expected requiredCategories requireDeterministic requireInputSensitive

/-- Live `MetaM` convenience wrapper for `auditClaimSpecStrengthCore`. -/
public def auditClaimSpecStrength (thmName certName : Name)
    (requiredCategories : Array String := #[])
    (requireDeterministic : Bool := false)
    (requireInputSensitive : Bool := false)
    (budget : Nat := 400) : MetaM (Array Violation) := do
  let ctx := SpecAuditCtx.forLiveMeta (← getEnv) budget
  auditClaimSpecStrengthCore ctx thmName certName requiredCategories requireDeterministic requireInputSensitive

/-- Whether a `Meta.DiscrTree` key path stored in a `Meta.instanceExtension` entry could match
a typeclass lookup for `specClass targetDefId` (`A2-1`). -/
def keysCanMatchSpecClass (keys : Array Meta.DiscrTree.Key) (specClass : Name)
    (targetDefId : String) : Bool :=
  match keys.toList with
  | [] => true
  | .star :: _ | .other :: _ => true
  | .const c _ :: rest =>
    if c != specClass then false
    else
      match rest with
      | .lit (.strVal s) :: _ => s == targetDefId
      | _ => true
  | _ => false

/-- Total fold over all values stored in a `Meta.DiscrTree`. -/
def discrTreeFold {α σ : Type} (f : σ → α → σ) (init : σ) (d : Meta.DiscrTree α) : σ :=
  let rec goTrie (acc : σ) (t : Meta.DiscrTree.Trie α) : σ :=
    match t with
    | .node vs children =>
      let acc := vs.foldl f acc
      children.attach.foldl (fun a ⟨(_, child), hmem⟩ =>
        have : sizeOf child < 1 + sizeOf vs + sizeOf children := by
          have h1 := Array.sizeOf_lt_of_mem hmem
          simp only [Prod.mk.sizeOf_spec] at h1
          omega
        goTrie a child) acc
  termination_by sizeOf t
  d.root.foldl (fun acc _ trie => goTrie acc trie) init

/-- Check whether `declName` is registered as an active, exported `.global` zero-argument
`@[instance]` keyed for `specClass targetDefId` (`A1-6`, `A2-2`, `A2-7`, `A3-1`).
In a `module` file, `Meta.instanceExtension`'s `exportEntry?` withholds any entry with
`isPrivateName declName` from `.olean` (`exported := none`), so `module` importers cannot
synthesize it; reject unexported private instances in `module` files here as well. -/
def isGlobalInstanceRegistered (env : Environment) (declName specClass : Name)
    (targetDefId : String) (allowLocalDecls : Bool := false) : Bool := Id.run do
  let target := mkConst declName []
  let expectedKeys : Array Meta.DiscrTree.Key := #[.const specClass 1, .lit (.strVal targetDefId)]
  let matchesEntry (ent : Meta.InstanceEntry) : Bool :=
    ent.attrKind == .global && ent.val == target && ent.globalName? == some declName &&
      ent.synthOrder.isEmpty && ent.keys == expectedKeys
  if allowLocalDecls then
    if (Meta.instanceExtension.getState env).erased.contains declName then
      return false
    if !(env.header.isModule && isPrivateName declName) then
      for e in (Meta.instanceExtension.ext.getState env).newEntries do
        match e with
        | .global ent => if matchesEntry ent then return true
        | .scoped _ _ => pure ()
  for i in [0:env.header.modules.size] do
    if env.header.moduleData[i]!.isModule && isPrivateName declName then
      continue
    for e in Meta.instanceExtension.ext.getModuleEntries env i do
      match e with
      | .global ent => if matchesEntry ent then return true
      | .scoped _ _ => pure ()
  return false

/-- Collect non-toolchain (or `specClass`-key-matching) `Meta.InstanceEntry` records across
serialized non-toolchain modules plus live `newEntries`, `scopedEntries`, and `stateStack`
(capturing `.local` forged instances in live `MetaM`, `A2-3`). -/
def collectRelevantInstanceEntries (env : Environment) (toolchainProv : Std.HashSet Name)
    (specClass : Name) (targetDefId : String) : Array Meta.InstanceEntry := Id.run do
  let mut entries : Array Meta.InstanceEntry := #[]
  for h : i in [0:env.header.modules.size] do
    if toolchainProv.contains env.header.modules[i].module then continue
    for e in Meta.instanceExtension.ext.getModuleEntries env i do
      entries := entries.push (match e with | .global a => a | .scoped _ a => a)
  let st := Meta.instanceExtension.ext.getState env
  let isToolchainVal (ent : Meta.InstanceEntry) : Bool :=
    match ent.val with
    | .const n _ => (origin? env n).any toolchainProv.contains
    | _ => false
  for e in st.newEntries do
    entries := entries.push (match e with | .global a => a | .scoped _ a => a)
  for (_, es) in st.scopedEntries.map.toList do
    for ent in es.toArray do
      if keysCanMatchSpecClass ent.keys specClass targetDefId || !isToolchainVal ent then
        entries := entries.push ent
  for frame in st.stateStack do
    entries := discrTreeFold (init := entries) (fun acc ent =>
      if keysCanMatchSpecClass ent.keys specClass targetDefId || !isToolchainVal ent then
        acc.push ent
      else acc) frame.state.discrTree
  return entries

/-- Collect non-toolchain `Meta.DefaultInstanceEntry` records from serialized non-toolchain modules
and live `defaultInstanceExtension` state (`A2-6`, `A3-2`). -/
def collectRelevantDefaultInstances (env : Environment) (toolchainProv : Std.HashSet Name) :
    Array Name := Id.run do
  let mut toolDefInsts : Std.HashSet (Name × Name) := {}
  let mut out : Array Name := #[]
  for h : i in [0:env.header.modules.size] do
    let m := env.header.modules[i].module
    let isTool := toolchainProv.contains m
    for d in Meta.defaultInstanceExtension.getModuleEntries env i do
      if isTool then
        toolDefInsts := toolDefInsts.insert (d.className, d.instanceName)
      else if !out.contains d.instanceName then
        out := out.push d.instanceName
  let liveMap := (Meta.defaultInstanceExtension.getState env).defaultInstances
  for (clsName, defs) in liveMap.toList do
    for (instName, _) in defs do
      unless toolDefInsts.contains (clsName, instName) do
        if !out.contains instName then
          out := out.push instName
  return out

/-- Registered-instance scan (`B2-1`, `A2-1`, `A2-3`, `A2-6`). Type class resolution retrieves an
instance through the discrimination-tree `keys` stored in its `Meta.instanceExtension` entry (or via
`Meta.defaultInstanceExtension`) and then unifies the goal with the *declared type of the entry's
constant*; the keys need not describe that type. A metaprogram can store an entry directly
(`instanceExtension.add`), bypassing `addInstance`'s "return type is a class" check, so an entry
whose constant concludes in a variable (`T`), stuck projection (`c.ty`), or stuck eliminator
(`Bool.rec _ s.a s.b s.tag`) keyed like `ItemSpec d` makes resolution of `ItemSpec d` return a weak
specification no declaration-type scan sees. Every relevant registered entry (global, scoped, local
in `stateStack`, or default instance) is therefore a candidate if either its `keys` can match
`specClass targetDefId` or the pure normalizer is not certain its conclusion is unrelated (with
variable, projection, and eliminator conclusions always candidates); an entry whose value is not a
constant, or names a missing constant, is a candidate as well. -/
public def instanceEntryCandidates (env : Environment) (toolchainProv : Std.HashSet Name)
    (specClass : Name) (targetDefId : String) (fuel : Nat := 256) : Array Name := Id.run do
  let entries := collectRelevantInstanceEntries env toolchainProv specClass targetDefId
  let mut out : Array Name := #[]
  for ent in entries do
    let label := match ent.val with
      | .const n _ => n
      | _ => (ent.globalName?.getD `_forged_instance_entry).str "_non_constant_instance_value"
    let isCand :=
      keysCanMatchSpecClass ent.keys specClass targetDefId ||
      match ent.val with
      | .const n _ =>
        match env.find? n with
        | some ci =>
          match specClassConclusionMatchBudget env specClass targetDefId ci.type fuel none
              (varHeadIsCandidate := true) with
          | .notMatched => false
          | _ => true
        | none => true
      | _ => true
    if isCand && !out.contains label then
      out := out.push label
  for instName in collectRelevantDefaultInstances env toolchainProv do
    let isCand := match env.find? instName with
      | some ci =>
        match specClassConclusionMatchBudget env specClass targetDefId ci.type fuel none
            (varHeadIsCandidate := true) with
        | .notMatched => false
        | _ => true
      | none => true
    if isCand && !out.contains instName then
      out := out.push instName
  return out

/-- Whether any relevant registered `Meta.instanceExtension` or `Meta.defaultInstanceExtension`
entry transitively reaches a kernel-native evaluator (`A2-5`), checked before calling
`Meta.synthInstance?` in live `MetaM`. -/
def instanceEntriesReachNative (env : Environment) (toolchainProv : Std.HashSet Name)
    (specClass : Name) (targetDefId : String) : Bool := Id.run do
  let mut roots : Array Name := #[]
  let mut seen : NameSet := {}
  for ent in collectRelevantInstanceEntries env toolchainProv specClass targetDefId do
    for c in ent.val.getUsedConstants do
      unless seen.contains c do
        seen := seen.insert c
        roots := roots.push c
  for instName in collectRelevantDefaultInstances env toolchainProv do
    unless seen.contains instName do
      seen := seen.insert instName
      roots := roots.push instName
  (reachesNativeEvaluator env roots {} (envConstantCount env + 64)).1

/-- Unique-instance synthesis spec-strength gate (`R7`, `A1-2`, `S3a/b`, `B4-3/4/6`, `A3-3c`,
`A4-3`, `A4-5`, `A4-7`):
requires a globally unique candidate for `(specClass, defId)` across BOTH pure linear-budget
`specInstanceCandidates` and kernel-faithful `specInstanceCandidatesMeta`, requires the resolved
instance to be that bare zero-argument constant (rejecting instance chains `S3a/b`) and registered
as a global typeclass `@[instance]` (`A1-6`), confirms `soleCand : specClass defId` in Lean's
kernel, and audits `certName` against its contract. -/
def auditItemSpecStrengthBySynthCore (ctx : SpecAuditCtx) (kind : SpecClassKind)
    (defId : String) (certName : Name)
    (requiredCategories : Array String := #[])
    (requireDeterministic : Bool := false)
    (requireInputSensitive : Bool := false) : MetaM (Array Violation) :=
  withKernelFaithfulMeta (heartbeats := max (ctx.budget * 1000) 400000) do
    let env ← getEnv
    let specClass := kind.className
    let certMod := (effectiveOrigin? env ctx certName).getD .anonymous
    let singleV (tag : String) (decl : Name) (detail : String) : Array Violation :=
      #[{ tag, decl, module := certMod, detail }]
    unless origin? env specClass == some ctx.trustedOriginMod do
      return singleV "specStrengthCertInvalidType" specClass
        s!"spec class {specClass} does not originate from {ctx.trustedOriginMod}"
    let pureCands := specInstanceCandidates env specClass defId 256
    let metaCands ← specInstanceCandidatesMeta specClass defId 256
    let entryCands := instanceEntryCandidates env ctx.toolchainProv specClass defId 256
    let mut unionSet : NameSet := {}
    let mut allCands : Array Name := #[]
    for c in pureCands ++ metaCands ++ entryCands do
      unless unionSet.contains c do
        unionSet := unionSet.insert c
        allCands := allCands.push c
    allCands := allCands.qsort (fun a b => a.toString < b.toString)
    if allCands.isEmpty then
      return singleV "specStrengthCertMissing" certName
        s!"no {specClass} instance candidate found for {defId}"
    if allCands.size > 1 then
      return singleV "specInstanceAmbiguous" certName
        s!"multiple {specClass} instance candidates for {defId}: {allCands}"
    let soleCand := allCands[0]!
    -- The specification instance is audited (standard policy) before anything unfolds it: an
    -- instance built from `sorryAx`, an unapproved axiom, or a kernel-native evaluator is rejected
    -- here, never normalized or type checked.
    let instViolations := auditDeclsForSpec env ctx #[soleCand] (constructive := false)
    if !instViolations.isEmpty then
      return instViolations
    let expectedInstTy := mkApp (mkConst specClass []) (mkStrLit defId)
    -- Always confirm in Lean's kernel that the bare constant `soleCand` has type `specClass defId`
    -- (rejects parameterized instance-chain functions `S3a/b` as `specInstanceAmbiguous` before
    -- checking global `@[instance]` registration).
    let instKernOk ← liftM (m := IO)
      (kernelConfirmsHasType env (mkConst soleCand []) expectedInstTy ctx.budget)
    unless instKernOk do
      return singleV "specInstanceAmbiguous" soleCand
        s!"unique candidate {soleCand} is not a bare zero-argument constant of type {specClass} \"{defId}\""
    if ctx.useSynthInstance then
      if instanceEntriesReachNative env ctx.toolchainProv specClass defId then
        return singleV "nativeDecideReached" soleCand
          "kernel-native evaluator (Lean.reduceBool / Lean.reduceNat) reachable from a registered instance entry"
      let synth? ← try Meta.synthInstance? expectedInstTy catch _ => pure none
      match synth? with
      | none =>
        return singleV "specStrengthCertMissing" soleCand
          s!"typeclass synthesis failed for {specClass} \"{defId}\" (sole candidate {soleCand})"
      | some instExpr =>
        let instExpr ← instantiateMVars instExpr
        unless isClosedExpr instExpr do
          return singleV "specInstanceAmbiguous" soleCand
            s!"synthesized instance for {specClass} \"{defId}\" is not closed"
        match instExpr with
        | .const synthName [] =>
          unless synthName == soleCand do
            return singleV "specInstanceAmbiguous" synthName
              s!"synthesized instance {synthName} differs from unique candidate {soleCand}"
        | _ =>
          return singleV "specInstanceAmbiguous" soleCand
            s!"synthesized instance for {specClass} \"{defId}\" is not a bare zero-argument constant (instance chain rejected)"
    else
      -- Confirm `soleCand` is actually registered as an active `.global` zero-argument `@[instance]`
      -- keyed for `specClass defId` so a plain non-instance `def`, forged wrong-key entry, or
      -- erased instance cannot pass `itemSynth` (`A1-6`, `A2-2`, `A2-7`).
      unless isGlobalInstanceRegistered env soleCand specClass defId ctx.allowLocalDecls do
        return singleV "specStrengthCertMissing" soleCand
          s!"sole candidate {soleCand} for {specClass} \"{defId}\" is not registered as a global @[instance] keyed for {specClass} \"{defId}\""
    let instConst := mkConst soleCand []
    let defLit := mkStrLit defId
    let expected : ExpectedSpec := match kind with
      | .item =>
        let pre := mkApp2 (mkConst `Trusted.VerificationResult.ItemSpec.pre) defLit instConst
        let post := mkApp2 (mkConst `Trusted.VerificationResult.ItemSpec.post) defLit instConst
        .direct pre post
      | .statefulItem =>
        let rawPre := mkApp2 (mkConst `Trusted.VerificationResult.StatefulItemSpec.pre) defLit instConst
        let rawPost := mkApp2 (mkConst `Trusted.VerificationResult.StatefulItemSpec.post) defLit instConst
        .direct (mkUncurryPre rawPre) (mkUncurryPost rawPost)
      | .totalItem =>
        let rawPre := mkApp2 (mkConst `Trusted.VerificationResult.TotalItemSpec.pre) defLit instConst
        let rawPost := mkApp2 (mkConst `Trusted.VerificationResult.TotalItemSpec.post) defLit instConst
        .direct (mkUncurryPre rawPre) (mkUncurryPost rawPost)
      | .modularItem =>
        let envA := mkApp2 (mkConst `Trusted.VerificationResult.ModularItemSpec.envAssumed) defLit instConst
        let pre := mkApp2 (mkConst `Trusted.VerificationResult.ModularItemSpec.pre) defLit instConst
        let post := mkApp2 (mkConst `Trusted.VerificationResult.ModularItemSpec.post) defLit instConst
        .modular envA pre post
    auditSpecStrengthCertCore ctx certName expected requiredCategories requireDeterministic requireInputSensitive

/-- Live `MetaM` convenience wrapper for `auditItemSpecStrengthBySynthCore`. -/
public def auditItemSpecStrengthBySynth (kind : SpecClassKind) (defId : String) (certName : Name)
    (requiredCategories : Array String := #[])
    (requireDeterministic : Bool := false)
    (requireInputSensitive : Bool := false)
    (useSynthInstance : Bool := true)
    (budget : Nat := 400) : MetaM (Array Violation) := do
  let ctx := { SpecAuditCtx.forLiveMeta (← getEnv) budget with useSynthInstance }
  auditItemSpecStrengthBySynthCore ctx kind defId certName requiredCategories requireDeterministic requireInputSensitive

def graphFor (env : Environment) (tracked : Array Name) : Json :=
  Json.mkObj <| (env.header.modules.zip env.header.moduleData).toList.filterMap fun (m, d) =>
    if tracked.contains m.module then some (m.module.toString, Lean.toJson d.imports) else none

def failWithViolations (req : Request) (violations : Array Violation) : IO α := do
  let k := max req.maxReported 1
  let shown := (violations.extract 0 k).toList.map Violation.render
  let more := if violations.size > k then s!" (+{violations.size - k} more)" else ""
  let tags := (violations.foldl (fun (acc : Std.HashMap String Nat) v => acc.insert v.tag (acc.getD v.tag 0 + 1)) {}).toList
  let tagSummary := ",".intercalate ((tags.toArray.qsort (fun a b => a.1 < b.1)).toList.map fun (t, c) => s!"{t}={c}")
  fail s!"olean-audit rejected ({violations.size} violation(s); {tagSummary}): {"; ".intercalate shown}{more}"

/-- Non-blocking `leanprover/lean4#14896` readiness check (theorem in major-premise/`.proj` scrutinee, including wrappers and `let`-bindings). -/
def exprUsesOpaqueTheorem (env : Environment) (e : Expr) (fuel : Nat := 100000) : Bool := Id.run do
  let scrutineeHasThm (x : Expr) (bm : Nat) : Bool :=
    match (headNormalizeBudget env x 64 false).expr.getAppFn with
    | .const c _ => (env.find? c matches some (.thmInfo _)) | .bvar i => (bm >>> i) &&& 1 == 1 | _ => false
  let mut (seen, stack) : Std.HashSet (Expr × Nat) × List (Expr × Nat) := ({}, [(e, 0)])
  for _ in [0:fuel] do
    match stack with
    | [] => return false
    | (x, bm) :: rest =>
      stack := rest
      if seen.contains (x, bm) then continue
      seen := seen.insert (x, bm)
      match x with
      | .proj _ _ s => if scrutineeHasThm s bm then return true else stack := (s, bm) :: stack
      | .app f a =>
        let zs := if match x.getAppFn with | .const c _ => (env.find? c matches some (.defnInfo _)) | .lam .. | .letE .. | .mdata .. | .proj .. => true | _ => false then [x, (headNormalizeBudget env x 64 false).expr] else [x]
        for z in zs do match z.getAppFn with
          | .proj _ _ s => if scrutineeHasThm s bm then return true
          | .const c _ => let args := z.getAppArgs; let mi := match env.find? c with | some (.recInfo rv) => rv.getMajorIdx | some (.quotInfo qv) => (match qv.kind with | .lift => 5 | .ind => 4 | _ => args.size) | _ => args.size; if h : mi < args.size then if scrutineeHasThm args[mi] bm then return true
          | _ => pure ()
        stack := (f, bm) :: (a, bm) :: stack
      | .lam _ t b _ | .forallE _ t b _ => stack := (t, bm) :: (b, bm <<< 1) :: stack
      | .letE _ t v b _ => stack := (t, bm) :: (v, bm) :: (b, (bm <<< 1) ||| (if scrutineeHasThm v bm then 1 else 0)) :: stack
      | .mdata _ b => stack := (b, bm) :: stack | _ => pure ()
  return false

/-! ## Independent Tarjan-SCC Axiom Closures, `exportedAxiomsExt` Integrity, & `lean4#16831` Parity (V-N6) -/

def nameSetEq (a b : NameSet) : Bool :=
  a.size == b.size && a.all b.contains

def nameSetSubset (a b : NameSet) : Bool :=
  a.all b.contains

def axiomClosureEdges (env : Environment) (n : Name) : Array Name := Id.run do
  let some ci := env.find? n | return #[]
  let mut s : NameSet := {}
  match ci with
  | .axiomInfo v => s := exprEdges v.type s
  | .defnInfo v => s := exprEdges v.value (exprEdges v.type s)
  | .thmInfo v => s := exprEdges v.value (exprEdges v.type s)
  | .opaqueInfo v => s := exprEdges v.value (exprEdges v.type s)
  | .quotInfo _ => pure ()
  | .inductInfo v =>
    s := exprEdges v.type s
    for c in v.ctors do s := s.insert c
  | .ctorInfo v =>
    s := (exprEdges v.type s).insert v.induct
  | .recInfo v =>
    s := exprEdges v.type s
    for r in v.rules do s := exprEdges r.rhs s
  return s.toArray

/-- Exact direct edge set traversed by Lean 4.34.1 `Lean.CollectAxioms.collect` (used to verify
one-step local consistency of `exportedAxiomsExt` entries while rejecting any fabricated or dropped
axiom). -/
def collectAxiomsEdges (ci : ConstantInfo) : Array Name := Id.run do
  let mut s : NameSet := exprEdges ci.type {}
  match ci with
  | .defnInfo v => s := exprEdges v.value s
  | .thmInfo v => s := exprEdges v.value s
  | .opaqueInfo v => s := exprEdges v.value s
  | .inductInfo v => for c in v.ctors do s := s.insert c
  | .axiomInfo _ | .quotInfo _ | .ctorInfo _ | .recInfo _ => pure ()
  return s.toArray

/-- Iterative Tarjan SCC computation of exact transitive axiom closures over all constants
reachable from `roots` (covering `.type`, `.value?`, `.recInfo.rules.rhs`, `.inductInfo.ctors`,
`.ctorInfo.induct`). Returns `(axiomMap, inCycleSet, sccMembers)` where `inCycleSet` holds every
constant belonging to a non-trivial SCC (size `>= 2` or self-loop) and `sccMembers` maps every
cycle member to its full SCC member list. Total and fuel-bounded (0 recursion). -/
def independentAxiomClosuresDetailed (env : Environment) (roots : Array Name)
    (fuel : Nat := 20000000) :
    Except Violation (Std.HashMap Name NameSet × Std.HashSet Name × Std.HashMap Name (Array Name)) := do
  let mut nameToId : Std.HashMap Name Nat := {}
  let mut idToName : Array Name := #[]
  let mut edgesArr : Array (Array Name) := #[]
  let mut disc : Array Nat := #[]
  let mut low : Array Nat := #[]
  let mut onStack : Array Bool := #[]
  let mut sccId : Array Nat := #[]
  let mut sccAxioms : Array NameSet := #[]
  let mut tarjanStack : Array Nat := #[]
  let mut inCycle : Std.HashSet Name := {}
  let mut sccMembers : Std.HashMap Name (Array Name) := {}
  let mut nextDisc : Nat := 1
  let mut rem := fuel
  for r in roots do
    if let some rid := nameToId[r]? then
      if disc[rid]! > 0 then continue
    let rid := idToName.size
    nameToId := nameToId.insert r rid
    idToName := idToName.push r
    edgesArr := edgesArr.push (axiomClosureEdges env r)
    disc := disc.push nextDisc
    low := low.push nextDisc
    nextDisc := nextDisc + 1
    onStack := onStack.push true
    sccId := sccId.push 0
    tarjanStack := tarjanStack.push rid
    let mut dfsStack : Array (Nat × Nat) := #[(rid, 0)]
    let mut loopDone := false
    for _ in [0 : rem + 1] do
      if dfsStack.isEmpty then loopDone := true; break
      if rem == 0 then
        throw { tag := "auditFuelExhausted", decl := r, module := .anonymous,
                detail := "Tarjan SCC independent axiom closure exhausted fuel" }
      rem := rem - 1
      let (u, ei) := dfsStack.back!
      dfsStack := dfsStack.pop
      let es := edgesArr[u]!
      if h : ei < es.size then
        dfsStack := dfsStack.push (u, ei + 1)
        let vName := es[ei]
        match nameToId[vName]? with
        | none =>
          let vid := idToName.size
          nameToId := nameToId.insert vName vid
          idToName := idToName.push vName
          edgesArr := edgesArr.push (axiomClosureEdges env vName)
          disc := disc.push nextDisc
          low := low.push nextDisc
          nextDisc := nextDisc + 1
          onStack := onStack.push true
          sccId := sccId.push 0
          tarjanStack := tarjanStack.push vid
          dfsStack := dfsStack.push (vid, 0)
        | some vid =>
          if onStack[vid]! then
            low := low.set! u (min low[u]! disc[vid]!)
      else
        if !dfsStack.isEmpty then
          let (p, _) := dfsStack.back!
          low := low.set! p (min low[p]! low[u]!)
        if low[u]! == disc[u]! then
          let myScc := sccAxioms.size + 1
          let mut comp : Array Nat := #[]
          let mut popped := false
          for _ in [0 : tarjanStack.size + 1] do
            if tarjanStack.isEmpty then break
            let w := tarjanStack.back!
            tarjanStack := tarjanStack.pop
            onStack := onStack.set! w false
            sccId := sccId.set! w myScc
            comp := comp.push w
            if w == u then popped := true; break
          unless popped do
            throw { tag := "auditFuelExhausted", decl := r, module := .anonymous,
                    detail := "Tarjan SCC stack pop invariant failed" }
          let hasSelfLoop := comp.size == 1 && edgesArr[u]!.contains idToName[u]!
          let isNonTrivial := comp.size >= 2 || hasSelfLoop
          let compNames : Array Name := if isNonTrivial then comp.map (idToName[·]!) else #[]
          let mut axSet : NameSet := {}
          for w in comp do
            let wName := idToName[w]!
            if isNonTrivial then
              inCycle := inCycle.insert wName
              sccMembers := sccMembers.insert wName compNames
            if env.find? wName matches some (.axiomInfo _) then
              axSet := axSet.insert wName
            for depName in edgesArr[w]! do
              if let some depId := nameToId[depName]? then
                let depScc := sccId[depId]!
                if depScc > 0 && depScc != myScc then
                  axSet := axSet ++ sccAxioms[depScc - 1]!
          sccAxioms := sccAxioms.push axSet
    unless loopDone do
      throw { tag := "auditFuelExhausted", decl := r, module := .anonymous,
              detail := "Tarjan SCC independent axiom closure exhausted fuel" }
  let mut axiomMap : Std.HashMap Name NameSet := {}
  for h : idx in [0 : idToName.size] do
    let sid := sccId[idx]!
    if sid > 0 then
      axiomMap := axiomMap.insert idToName[idx] sccAxioms[sid - 1]!
  return (axiomMap, inCycle, sccMembers)

/-- Iterative Tarjan SCC computation of exact transitive axiom closures over all constants
reachable from `roots` (covering `.type`, `.value?`, `.recInfo.rules.rhs`, `.inductInfo.ctors`,
`.ctorInfo.induct`). Returns `(axiomMap, inCycleSet)` where `inCycleSet` holds every constant
belonging to a non-trivial SCC (size `>= 2` or self-loop). Total and fuel-bounded (0 recursion). -/
public def independentAxiomClosures (env : Environment) (roots : Array Name)
    (fuel : Nat := 20000000) : Except Violation (Std.HashMap Name NameSet × Std.HashSet Name) := do
  let (axiomMap, inCycle, _) ← independentAxiomClosuresDetailed env roots fuel
  return (axiomMap, inCycle)

/-- Lower bound on axioms directly reachable from a constructor's `type` when skipping back-edges
to its inductive family (`iv.all`). Accounts for Lean 4.34.1 `CollectAxioms.lean`'s `#[]` back-edge
sentinel on inductive/constructor cycles (e.g., `Anneal.MirLiftCore.LiftTerminator.goto`) without
allowing any constructor to omit axioms introduced directly by its own field types. -/
public def ctorDirectAxioms (env : Environment) (cv : ConstructorVal)
    (axiomMap : Std.HashMap Name NameSet) : NameSet := Id.run do
  let skipSet : NameSet := match env.find? cv.induct with
    | some (.inductInfo iv) => (iv.all ++ iv.ctors).foldl (·.insert ·) (NameSet.empty.insert cv.induct)
    | _ => NameSet.empty.insert cv.induct
  let mut acc : NameSet := {}
  for d in exprEdges cv.type {} do
    unless skipSet.contains d do
      if let some ds := axiomMap[d]? then
        acc := acc ++ ds
  return acc

def looksLikeOldCodegenName (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "_cstage" || s.startsWith "_spec_" || s.startsWith "_elambda"
  | _ => false

/-- Non-module async-realized helper names (`realizeConst` under `-DElab.async=true`) that Lean
4.34.1 `exportedAxiomsExt` (`asyncMode := .mainOnly`) omits because `exportedEnv.find?` misses
nested async realizations. On non-module `.olean`s, all bodies remain intact in part 0 so
`CollectAxioms` walks omitted declarations directly; on `module` files (`data.isModule = true`)
this predicate is NEVER consulted because part 0 erases private/non-exposed bodies. -/
def isAsyncRealizedNonModuleAux (dn : Name) : Bool :=
  isPrivateName dn || looksLikeOldCodegenName dn ||
    match dn with
    | .str _ s =>
      s == "induct" || s == "induct_unfolding" || s == "fun_cases" || s == "fun_cases_unfolding" ||
      s == "splitter" || s == "eq_def" || s == "eq_unfold" || s == "brecOn" || s == "below" ||
      s == "ibelow" || s == "binductionOn" || s == "casesOn" || s == "recOn" ||
      s == "noConfusion" || s == "noConfusionType" || s == "ctorIdx" || s == "ctorElim" ||
      s == "elim" || s == "congr_simp" || s == "_sunfold" ||
      s.startsWith "eq_" || s.startsWith "_sparseCasesOn_"
    | _ => false

/-- Whether `ci` is a declaration kind that can legally participate in a Lean 4.34.1 kernel
recursion/inductive cycle (`CollectAxioms.lean` `#[]` back-edge sentinel). Safe definitions,
theorems, axioms, opaques, and quot primitives can never take cycle slack. -/
def isLegalCycleKind : ConstantInfo → Bool
  | .ctorInfo _ | .inductInfo _ => true
  | .defnInfo dv => dv.safety != .safe
  | _ => false

/-- Cross-check per-part decoded binary `exportedAxiomsExt` tables of module `m` against
`independentAxiomClosures`, enforcing:
1. zero foreign `declName` entries in `exportedAxiomsExt`,
2. uniform agreement across `.olean`/`.olean.server`/`.olean.private`/`.ir*` parts,
3. part-0 completeness (strictly every non-codegen part-0 constant on `module` files; whole-table
   presence and every non-realized / axiom constant on non-module files; and every constant claimed
   in a later part),
4. exact match with `independentAxiomClosures` / one-step local `CollectAxioms` consistency (never
   allowing forged/fabricated axioms, confining `#[]` back-edge sentinel slack strictly to legal
   cycle members within `[directNonScc, full]`), and
5. SCC DFS-root completeness (at least one member of every non-trivial SCC owned by `m` must carry
   the full external axiom union of the SCC). -/
public def checkExportedAxiomsIntegrity (env : Environment) (m : Name) (data : ModuleData)
    (binMeta : BinModuleMeta) (axiomMap : Std.HashMap Name NameSet)
    (inCycle : Std.HashSet Name) (allClaimed : Std.HashMap Name NameSet := {})
    (sccMembers : Std.HashMap Name (Array Name) := {}) : Array Violation := Id.run do
  let mut vs : Array Violation := binMeta.deferredViolations
  let mut modConstMap : Std.HashMap Name ConstantInfo := {}
  for ci in data.constants do modConstMap := modConstMap.insert ci.name ci
  let mut mergedClaims : Std.HashMap Name NameSet := {}
  let allParts := binMeta.oleanExportedAxioms ++ binMeta.irExportedAxioms
  for (hasExt, partMap) in allParts do
    if !hasExt then continue
    for (dn, axs) in partMap.toList do
      unless binMeta.allPartConstNames.contains dn || modConstMap.contains dn do
        vs := vs.push ⟨"forgedExportedAxioms", dn, m,
          s!"exportedAxiomsExt contains foreign declaration {dn} not owned by {m}"⟩
        continue
      let claimed : NameSet := axs.foldl (·.insert ·) {}
      if let some prev := mergedClaims[dn]? then
        unless nameSetEq prev claimed do
          vs := vs.push ⟨"forgedExportedAxioms", dn, m,
            s!"conflicting exportedAxiomsExt entries for {dn} across module parts"⟩
      else
        mergedClaims := mergedClaims.insert dn claimed
  let effectiveClaimed : Std.HashMap Name NameSet :=
    mergedClaims.toList.foldl (fun acc (k, v) => if acc.contains k then acc else acc.insert k v) allClaimed
  let recorded (u : Name) : NameSet :=
    match effectiveClaimed[u]? with
    | some s => s
    | none => axiomMap.getD u {}
  let getCi (dn : Name) : Option ConstantInfo :=
    if origin? env dn == some m then env.find? dn else modConstMap[dn]? <|> env.find? dn
  let expectedFor (dn : Name) : NameSet :=
    if origin? env dn == some m then
      axiomMap.getD dn {}
    else
      match modConstMap[dn]? with
      | some ci => Id.run do
        let mut acc : NameSet := if ci matches .axiomInfo _ then NameSet.empty.insert dn else {}
        for d in declEdges ci do
          acc := acc ++ axiomMap.getD d {}
        return acc
      | none => axiomMap.getD dn {}
  let directNonSccAxioms (dn : Name) (ci : ConstantInfo) (sccSet : NameSet) : NameSet := Id.run do
    let mut acc : NameSet := if ci matches .axiomInfo _ then NameSet.empty.insert dn else {}
    for u in collectAxiomsEdges ci do
      unless sccSet.contains u do
        acc := acc ++ recorded u
    return acc
  let stepExpectedFor (dn : Name) (ci : ConstantInfo) : NameSet := Id.run do
    let mut acc : NameSet := if ci matches .axiomInfo _ then NameSet.empty.insert dn else {}
    for u in collectAxiomsEdges ci do
      acc := acc ++ recorded u
    return acc
  let claimMatches (dn : Name) (claimed : NameSet) (expSet : NameSet) : Bool :=
    if !nameSetSubset claimed expSet then false
    else if nameSetEq claimed expSet then true
    else
      match getCi dn with
      | none => false
      | some ci =>
        if inCycle.contains dn then
          if !isLegalCycleKind ci then false
          else
            let sccArr := sccMembers.getD dn #[dn]
            let sccSet : NameSet :=
              if sccArr.size >= 2 then sccArr.foldl (·.insert ·) {}
              else match ci with
                | .ctorInfo cv =>
                  match env.find? cv.induct with
                  | some (.inductInfo iv) => (iv.all ++ iv.ctors).foldl (·.insert ·) (NameSet.empty.insert cv.induct)
                  | _ => NameSet.empty.insert cv.induct
                | .inductInfo iv => (iv.all ++ iv.ctors).foldl (·.insert ·) {}
                | _ => NameSet.empty.insert dn
            nameSetSubset (directNonSccAxioms dn ci sccSet) claimed
        else
          -- Non-cycle declaration: `CollectAxioms.lean` never hits a back-edge sentinel on `dn`
          -- itself, so `claimed` must match the exact one-step union of its direct dependencies'
          -- recorded axiom sets (accounting for a direct cycle dependency whose own cached entry
          -- hit the `#[]` sentinel, while catching any forged/dropped entry immediately).
          nameSetEq claimed (stepExpectedFor dn ci)
  -- Part-0 completeness: reject wholesale `exportedAxiomsExt` deletion on any non-empty module,
  -- reject any missing non-codegen part-0 constant on `module` files, and reject any missing
  -- later-part / axiom / non-realized constant on non-module files.
  let (hasPart0Ext, part0Map) := binMeta.oleanExportedAxioms.getD 0 (false, {})
  if !hasPart0Ext && !binMeta.part0ConstNames.isEmpty then
    vs := vs.push ⟨"forgedExportedAxioms", m, m,
      s!"part-0 exportedAxiomsExt table is missing on non-empty module {m}"⟩
  for dn in binMeta.part0ConstNames do
    let expSet := expectedFor dn
    match part0Map[dn]? with
    | none =>
      let isAx := (getCi dn) matches some (.axiomInfo _)
      let mustExist :=
        mergedClaims.contains dn || isAx ||
        (if data.isModule then !looksLikeOldCodegenName dn
         else !isAsyncRealizedNonModuleAux dn)
      if mustExist && hasPart0Ext then
        vs := vs.push ⟨"forgedExportedAxioms", dn, m,
          s!"part-0 exportedAxiomsExt omits exported declaration {dn} (expected axioms: {(expSet.toArray.map Name.toString).qsort (· < ·)})"⟩
    | some claimedArr =>
      let claimed : NameSet := claimedArr.foldl (·.insert ·) {}
      unless claimMatches dn claimed expSet do
        vs := vs.push ⟨"forgedExportedAxioms", dn, m,
          s!"part-0 exportedAxiomsExt mismatch for {dn}: claimed={(claimed.toArray.map Name.toString).qsort (· < ·)}, expected={(expSet.toArray.map Name.toString).qsort (· < ·)}"⟩
  -- Cross-check every remaining claimed declaration in any part.
  for (dn, claimed) in mergedClaims.toList do
    let expSet := expectedFor dn
    unless claimMatches dn claimed expSet do
      vs := vs.push ⟨"forgedExportedAxioms", dn, m,
        s!"exportedAxiomsExt mismatch for {dn}: claimed={(claimed.toArray.map Name.toString).qsort (· < ·)}, expected={(expSet.toArray.map Name.toString).qsort (· < ·)}"⟩
  -- SCC DFS-root completeness: for every non-trivial SCC owned by `m` whose members all appear in
  -- `mergedClaims`, at least one member (the first visited by `CollectAxioms.collect`) must carry
  -- the complete union of axioms entering the SCC from outside.
  let mut checkedSccReps : NameSet := {}
  for (dn, _) in mergedClaims.toList do
    if !inCycle.contains dn then continue
    let some sccArr := sccMembers[dn]? | continue
    if sccArr.size < 2 then continue
    let rep := sccArr[0]!
    if checkedSccReps.contains rep then continue
    checkedSccReps := checkedSccReps.insert rep
    let allInMod := sccArr.all (fun w => origin? env w == some m && mergedClaims.contains w)
    if !allInMod then continue
    let sccSet : NameSet := sccArr.foldl (·.insert ·) {}
    let mut sccFull : NameSet := {}
    for w in sccArr do
      if let some ci := getCi w then
        sccFull := sccFull ++ directNonSccAxioms w ci sccSet
    let hasFullRoot := sccArr.any (fun w => nameSetEq (mergedClaims.getD w {}) sccFull)
    unless hasFullRoot do
      vs := vs.push ⟨"forgedExportedAxioms", rep, m,
        s!"non-trivial SCC rooted at {rep} has no exportedAxiomsExt member carrying full SCC axioms {(sccFull.toArray.map Name.toString).qsort (· < ·)}"⟩
  return vs

/-- Demand-driven `primitiveTargets` filter for second-kernel checkers (`leanprover/lean4#16831`):
keeps ONLY primitive targets actually present in the theorem's reachable kernel dependency closure
(preventing unreachable `Nat.xor` from injecting spurious `propext`), preserving order and
deduplicating. -/
public def filterPrimitiveTargets (primitiveTargets : Array Name) (reachableConsts : NameSet) :
    Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut out : Array Name := #[]
  for t in primitiveTargets do
    if reachableConsts.contains t && !seen.contains t then
      seen := seen.insert t
      out := out.push t
  return out

/-- Axiom regime classification for `Anneal.NatBitwise` theorems (`leanprover/lean4#16831`). -/
public inductive NatBitwiseAxiomRegime where
  | axiomFree
  | propextOnly
  | propextAndQuotSound
  | unexpected
  deriving BEq, Repr

/-- Classify a declaration's axiom set into `[]`, `[propext]`, `[propext, Quot.sound]`, or
`unexpected`. -/
public def classifyNatBitwiseAxioms (axioms : Array Name) : NatBitwiseAxiomRegime :=
  let s : NameSet := axioms.foldl (·.insert ·) {}
  if s.isEmpty then .axiomFree
  else if s.size == 1 && s.contains ``propext then .propextOnly
  else if s.size == 2 && s.contains ``propext && s.contains ``Quot.sound then .propextAndQuotSound
  else .unexpected

/-- Pure `leanprover/lean4#16831` `Nat.xor` `[propext]` second-kernel parity check: rejects any
external/second-kernel axiom mismatch (emitting `nanodaNatXorPropextMismatch` whenever `propext`
is injected via an unreachable `Nat.xor` primitive target or disagrees across kernels). -/
public def checkNatXorPropextParity (declName : Name) (kernelAxioms externalAxioms : Array Name)
    (reachableConsts : NameSet) (primitiveTargets : Array Name := #[]) :
    Except Violation NatBitwiseAxiomRegime := do
  let kSet : NameSet := kernelAxioms.foldl (·.insert ·) {}
  let eSet : NameSet := externalAxioms.foldl (·.insert ·) {}
  if eSet.contains ``propext && !kSet.contains ``propext && !reachableConsts.contains ``Nat.xor then
    let viaTarget := if primitiveTargets.contains ``Nat.xor then " via unreachable Nat.xor primitive target" else " without reachable Nat.xor"
    throw { tag := "nanodaNatXorPropextMismatch", decl := declName, module := .anonymous,
            detail := s!"second kernel injected propext{viaTarget} for {declName}" }
  unless nameSetEq kSet eSet do
    let propextDiff := eSet.contains ``propext != kSet.contains ``propext
    let tag := if propextDiff then "nanodaNatXorPropextMismatch" else "forgedExportedAxioms"
    throw { tag, decl := declName, module := .anonymous,
            detail := s!"second-kernel axiom parity mismatch for {declName}: kernel={(kSet.toArray.map Name.toString).qsort (· < ·)}, external={(eSet.toArray.map Name.toString).qsort (· < ·)}" }
  return classifyNatBitwiseAxioms kernelAxioms

/-! ## Compiled module surface (`google/zerocopy#4492`, `google/zerocopy#4703`)

`ModuleData.entries` is consumed key-by-key at import time, so a repeated key
(for example a trailing `(Lean.aliasExtension, #[])`) silently replaces the
earlier entry array and blinds every `getModuleEntries`-based check. Audited
modules may only carry entries for the corpus-calibrated extensions below
(compiler-override extensions are admitted here only because their every entry
is already reported by `scanModuleEntries`), every `metaExt` tag must mark a
local `autoParam` tactic helper, and alias / `simp` / `instance` targets and
direct imports are audited structurally. -/

def privateExtName (modParts : List String) (rest : List String) : Name :=
  rest.foldl Name.str ((mkNameOfParts ("_private" :: modParts)).num 0)

/-- Extensions whose non-empty `ModuleData.entries` an audited module may carry.
-/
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
    `symbolFrequency,
    -- Compiler-override extensions: every entry is independently reported by
    -- `scanModuleEntries`.
    Compiler.CSimp.ext.ext.name, Compiler.LCNF.passManagerExt.name,
    Compiler.LCNF.Simp.ConstantFold.folderExt.name, Compiler.implementedByAttr.ext.name,
    externAttr.ext.name, exportAttr.ext.name, regularInitAttr.ext.name, builtinInitAttr.ext.name,
    Compiler.LCNF.taggedReturnAttr.ext.name, IR.UnboxResult.unboxAttr.ext.name,
    neverExtractAttr.ext.name, Compiler.LCNF.postponedCompileDeclsExt.name]
  let priv : List Name := [
    privateExtName ["Lean", "AuxRecursor"] ["Lean", "sparseCasesOnExt"],
    privateExtName ["Lean", "Compiler", "LCNF", "MonoTypes"] ["Lean", "Compiler", "LCNF", "trivialStructureInfoExt"],
    privateExtName ["Lean", "Compiler", "LCNF", "Specialize"] ["Lean", "Compiler", "LCNF", "Specialize", "specCacheExt"],
    privateExtName ["Lean", "Compiler", "LCNF", "ToImpureType"] ["Lean", "Compiler", "LCNF", "ctorLayoutExt"],
    privateExtName ["Lean", "Compiler", "LCNF", "ToImpureType"] ["Lean", "Compiler", "LCNF", "impureTrivialStructureInfoExt"],
    privateExtName ["Lean", "Compiler", "LCNF", "ToImpureType"] ["Lean", "Compiler", "LCNF", "impureTypeExt"],
    metaExtName,
    privateExtName ["Lean", "Compiler", "ModPkgExt"] ["Lean", "modPkgExt"],
    privateExtName ["Lean", "DocString", "Extension"] ["Lean", "moduleDocExt"],
    privateExtName ["Lean", "ExtraModUses"] ["Lean", "extraModUses"],
    privateExtName ["Lean", "Meta", "Constructions", "SparseCasesOn"] ["Lean", "Meta", "sparseCasesOnInfoExt"],
    privateExtName ["Lean", "Meta", "MethodSpecs"] ["Lean", "methodSpecsAttr"],
    privateExtName ["Lean", "Namespace"] ["Lean", "namespacesExt"],
    privateExtName ["Lean", "OriginalConstKind"] ["Lean", "privateConstKindsExt"],
    privateExtName ["Lean", "Structure"] ["Lean", "structureExt"],
    exportedAxiomsExtName]
  (plain ++ priv).foldl (·.insert ·) {}

/-- Pure `Init.*` helper namespaces under the `Lean` root (loop / order /
decision-procedure certificates) that compiled alias, `simp`, and `instance`
targets may name. -/
def isAllowedLeanHelperTarget (n : Name) : Bool :=
  [`Lean.opaqueId, `Lean.injEq_helper, `Lean.Arrow, `Lean.arrow_congr, `Lean.arrow_congr_left,
   `Lean.arrow_congr_right, `Lean.arrow_true, `Lean.arrow_true_congr, `Lean.true_arrow,
   `Lean.true_arrow_congr, `Lean.true_arrow_congr_left, `Lean.true_arrow_congr_right,
   `Lean.false_arrow, `Lean.false_arrow_congr, `Lean.instForInLoopUnitOfMonad,
   `Lean.instGetElemRArrayNatTrue].contains n ||
    [`Lean.Loop, `Lean.Order, `Lean.Grind, `Lean.Omega, `Lean.RArray, `Lean.Data.AC, `Lean.Sym].any
      fun pre => pre == n || pre.isPrefixOf n

/-- Strip leading `_root_` and canonical `_private.<mod>.<idx>` prefixes to a
bounded fixpoint (pure/total). -/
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
  partsToName (go 16 (namePartsAcc n []))

/-- Debug, pointer-identity / reference-count inspection (`Init.Util`),
dynamic-library loading, file-embedding, unchecked-cast, `autoParam`/`optParam`,
and runtime panic identifiers that no audited compiled surface (constant body,
alias, `simp`, `instance`, or `autoParam` preresolution) may target. -/
def forbiddenPureIdentifiers : List Name := [
  `dbgTrace, `dbgTraceVal, `dbgTraceIfShared, `dbgStackTrace, `dbgStackTraceIf, `dbgSleep,
  `lean_dbg_trace, `lean_dbg_trace_if_shared, `lean_dbg_stack_trace, `lean_dbg_sleep,
  `withPtrAddr, `withPtrEq, `withPtrEqDecEq, `ptrAddrUnsafe, `withPtrAddrUnsafe, `withPtrEqUnsafe,
  `ptrEq, `ptrEqList, `isExclusiveUnsafe, `lean_ptr_addr, `lean_is_exclusive_obj,
  `loadDynlib, `loadPlugin, `Lean.loadDynlib, `Lean.loadPlugin, `lean_load_dynlib,
  `lean_load_plugin, `lean_dynlib_load, `lean_dynlib_get, `lean_dynlib_symbol_run_as_init,
  `unsafeCast, `unsafeBaseIO, `unsafeEIO, `unsafeIO, `lcProof, `lcUnreachable,
  `includeStr, `autoParam, `optParam]

/-- Runtime panic primitives (`google/zerocopy#4703`). -/
def forbiddenRepoPanicIdentifiers : List Name := [
  `panic, `panicCore, `panicWithPos, `panicWithPosWithDecl, `outOfBounds,
  `mkPanicMessage, `mkPanicMessageWithDecl, `String.Pos.sliceOrPanic, `String.Slice.Pos.sliceOrPanic]

/-- Panic primitives, `sliceOrPanic` helpers, and `'!'`-containing helpers. -/
def isForbiddenRepoPanicRef (n : Name) : Bool :=
  let u := stripRootAndPrivate n
  forbiddenRepoPanicIdentifiers.contains u ||
    u.components.any fun
      | .str .anonymous seg => seg.contains '!' || seg == "sliceOrPanic"
      | _ => false

/-- Effectful / metaprogramming roots no compiled surface target may live under.
-/
def forbiddenTargetRoots : List Name := [`Lake, `IO, `BaseIO, `EIO, `EST, `ST, `Task, `System]

def isForbiddenCompiledTarget (n : Name) : Bool :=
  let u := stripRootAndPrivate n
  let r := u.getRoot
  forbiddenTargetRoots.contains r || (r == `Lean && !isAllowedLeanHelperTarget u) ||
    forbiddenPureIdentifiers.contains u || isForbiddenRepoPanicRef u ||
    [`Init.Meta, `Init.System, `Std.Internal, `Std.Async, `Std.Http].any
      (fun pre => pre == u || pre.isPrefixOf u)

/-- Target-root namespaces reserved for verification targets and the audit
tooling itself; `Proof` is admitted only inside `Proof.*` modules and `Specs`
only inside `Specs.*` modules (`google/zerocopy#4703`). Strips leading `_root_`
and `_private.<mod>.0` so `private def Expected.foo` cannot squat reserved
roots. -/
def reservedRepoTargetDeclRoots : List Name :=
  [`Expected, `Captured, `Proof, `IncorrectnessCheck, `IncorrectnessExpected, `Spec, `Specs,
   `SpecPreflight, `TrustedBoundary]

def reservedRootSquat (m n : Name) : Bool :=
  let r := (stripRootAndPrivate n).getRoot
  reservedRepoTargetDeclRoots.contains r &&
    !((r == `Proof && m.getRoot == `Proof) || (r == `Specs && m.getRoot == `Specs))

/-- Directly forbidden imports of compiled audited modules (`Init.Meta*`,
umbrella `Std`, `Std.Internal*`, `Std.Async*`, `Std.Http*`, `Lake*`), preserving
`Std.Do` and `Std.Data.*`. `Lean*` modules are admitted only through an explicit
`toolchainRoots` entry (otherwise they are already `foreignModule`s), and
`Init.System*` (which declares `IO` itself) is enforced by `TrustedBoundary`
source preflight and compiled audits rather than here. -/
def isForbiddenImport (m : Name) : Bool :=
  m.getRoot == `Lake ||
    [`Init.Meta, `Std.Internal, `Std.Async, `Std.Http].any
      (fun pre => pre == m || pre.isPrefixOf m) ||
    m == `Std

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

/-- Forbidden syntax kinds inside decoded `autoParam` tactic trees. -/
def forbiddenAutoSyntaxKinds : List Name := [
  `Lean.Parser.Term.unsafe, `Lean.byElab, `Lean.Parser.Tactic.runTac,
  `Lean.Parser.Tactic.nativeDecide, `Lean.Parser.Tactic.bvDecide, `Lean.Parser.Tactic.bvDecide',
  `Lean.Parser.Tactic.bvNormalize, `Lean.Parser.Tactic.bvCheck,
  `Lean.Parser.Term.open, `Lean.Parser.Tactic.open,
  `Lean.Parser.Term.set_option, `Lean.Parser.Tactic.set_option,
  `Lean.Parser.Term.defaultOrOfNonempty, `Lean.Parser.Term.valueOf, `Lean.Parser.Term.letMVar,
  `Lean.Parser.Term.waitIfTypeMVar, `Lean.Parser.Term.waitIfTypeContainsMVar,
  `Lean.Parser.Term.waitIfContainsMVar, `Lean.Parser.Term.waitForExpectedType,
  `Lean.Parser.Term.clear, `Lean.Parser.Term.noErrorIfUnused, `Lean.Parser.Term.typeOf,
  `Lean.Parser.Term.ensureTypeOf, `Lean.Parser.Term.ensureExpectedType,
  `Lean.Parser.Term.noImplicitLambda, `Lean.Parser.Term.structInstDefault,
  `Lean.Parser.Term.forInMacro, `Lean.Parser.Term.forInMacro', `Lean.Parser.Term.declName,
  `Lean.Parser.Term.withDeclName, `Lean.Parser.Term.includeStr, `Lean.Parser.Term.dbgTrace,
  `Lean.Parser.Term.doDbgTrace, `Lean.Parser.Tactic.dbgTrace, `Lean.Parser.Term.panic,
  `Lean.Parser.Term.unreachable, `Lean.Parser.Term.assert, `Lean.Parser.Term.doIdbg]

/-- Is `ci` a partial definition in disguise (an `opaque` whose `_unsafe_rec`
sibling is `partial`/`unsafe`), or itself `unsafe` / `partial` / a codegen
companion? -/
def isUnsafeOrPartialTarget (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  ci.isUnsafe || ci.isPartial ||
    (match n with | .str _ "_unsafe_rec" => true | _ => false) ||
    (ci matches .opaqueInfo _ &&
      (match env.find? (n.str "_unsafe_rec") with
       | some sib => sib.isPartial || sib.isUnsafe
       | none => false))

def isUnsafeOrPartialName (env : Environment) (n : Name) : Bool :=
  (match n with | .str _ "_unsafe_rec" => true | _ => false) ||
    match env.find? n with
    | some ci => isUnsafeOrPartialTarget env n ci
    | none => false

/-- Extract the module name from a canonical leading `_private.<mod>.0` prefix
(pure/total). -/
def privatePrefixModule? (n : Name) : Option Name :=
  match namePartsAcc n [] with
  | .inl "_private" :: rest =>
    let rec go (ms : List String) : List (String ⊕ Nat) → Option Name
      | .inl s :: xs => go (s :: ms) xs
      | .inr 0 :: _ => if ms.isEmpty then none else some (mkNameOfParts ms.reverse)
      | _ => none
    go [] rest
  | _ => none

/-- Strip every leading `_root_` component (fuel-bounded by component count). -/
def stripLeadingRoot (n : Name) : Name :=
  let rec go : List (String ⊕ Nat) → List (String ⊕ Nat)
    | .inl "_root_" :: rest => go rest
    | ps => ps
  partsToName (go (namePartsAcc n []))

def stripTrailingNums : Name → Name
  | .num p _ => stripTrailingNums p
  | n => n

/-- Check whether an identifier or `Syntax.Preresolved` target `(cand, fields)`
inside a decoded `autoParam` tactic is safe: well-formed compiled name (no
embedded dots/slashes/invisibles/`Name.num`, allowing trailing numeric tuple
projections such as `h.1` only on raw `.ident` names), no malformed
`_root_`/`_private`/macro scopes, no forbidden private-origin module, no
forbidden/unsafe target, and no forbidden/unsafe field projection
`cand ++ f1 ++ ...`. -/
def preresolvedTargetOk (env : Environment) (cand : Name) (fields : List String)
    (allowMacroScopes : Bool := false) : Bool :=
  let c0 := stripLeadingRoot cand
  let cCheck := if allowMacroScopes then stripTrailingNums c0 else c0
  let u := stripRootAndPrivate c0
  let privModBad :=
    if c0.getRoot == `_private then
      match privatePrefixModule? c0 with
      | some pm =>
        isForbiddenImport pm || pm.getRoot == `Lean || pm.getRoot == `Lake ||
          pm == `Init.System || (`Init.System).isPrefixOf pm ||
          forbiddenTargetRoots.contains pm.getRoot
      | none => true
    else false
  let embeddedRoot := u.components.any (· == `_root_)
  let fieldsOk :=
    let rec go (cur : Name) : List String → Bool
      | [] => true
      | f :: fs =>
        let next := cur.str f
        compiledSegmentOk f && !f.contains '!' && f != "sliceOrPanic" && f != "_unsafe_rec" &&
          !isForbiddenCompiledTarget next && !isUnsafeOrPartialName env next &&
          go next fs
    go u fields && go cand fields
  !c0.isAnonymous && compiledDeclNameWellFormed cCheck &&
    (allowMacroScopes || !c0.hasMacroScopes) && !embeddedRoot && !privModBad &&
    !u.isAnonymous && !isForbiddenCompiledTarget u && !isUnsafeOrPartialName env cand &&
    !isUnsafeOrPartialName env u && fieldsOk

/-- Validate every node, identifier, and `Syntax.Preresolved` target (including
field projections and private-module origins) inside a decoded `autoParam`
tactic tree (pure/total). -/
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
      !isCmdKind && !isNativeDecideNode && !forbiddenAutoSyntaxKinds.contains k &&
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

/-- Does `e` mention `Lean.Syntax` / `Lean.TSyntax` outside `autoParam` tactic
arguments? -/
def hasAutoSyntaxType (e : Expr) : Bool :=
  e.getUsedConstants.any fun n =>
    let u := stripRootAndPrivate n
    u == `Lean.Syntax || (`Lean.Syntax).isPrefixOf u ||
      u == `Lean.TSyntax || (`Lean.TSyntax).isPrefixOf u

/-- Audit the compiled surface of one non-toolchain module `m` (index `i`). -/
def checkCompiledModuleSurface (L : Loaded) (i : Nat) (m : Name) (data : ModuleData)
    (bm? : Option BinModuleMeta) : AuditM Unit := do
  let env := L.env
  for imp in data.imports do
    unless validModuleName imp.module do
      report "malformedModuleName" imp.module m s!"direct import {imp.module} is malformed"
    if isForbiddenImport imp.module then
      report "forbiddenImport" imp.module m s!"direct import of {imp.module} is forbidden"
  let mut seenExt : NameSet := {}
  let mut reportedForbExt : NameSet := {}
  for (extName, ents) in data.entries do
    if seenExt.contains extName && extName != exportedAxiomsExtName then
      report "duplicateExtensionEntries" extName m
        s!"duplicate ModuleData.entries extension key {extName}"
    seenExt := seenExt.insert extName
    if !ents.isEmpty && !allowedCompiledExtensions.contains extName then
      reportedForbExt := reportedForbExt.insert extName
      report "forbiddenCompiledExtension" extName m
        s!"{ents.size} entr(ies) for extension {extName} outside the allowed compiled-extension set"
  -- Check non-empty extension keys across ALL binary artifact parts
  -- (`.olean`, `.olean.server`, `.olean.private`, `.ir.sig`, `.ir`).
  if let some bm := bm? then
    for (extName, cnt) in bm.nonEmptyExtKeys do
      if cnt > 0 && !allowedCompiledExtensions.contains extName &&
          !reportedForbExt.contains extName then
        reportedForbExt := reportedForbExt.insert extName
        report "forbiddenCompiledExtension" extName m
          s!"{cnt} entr(ies) for extension {extName} in artifact part outside the allowed compiled-extension set"
  -- Authenticate every local `Lean.Syntax`-typed `autoParam` tactic helper and
  -- reject any unauthenticated `Lean.Syntax` constant or forged `metaExt` tag.
  let mut validatedAutos : NameSet := {}
  for ci in data.constants do
    if hasAutoSyntaxType ci.type then
      let authOk := origin? env ci.name == some m && isAutoParamHelperName ci.name &&
        (match ci with
         | .defnInfo dv =>
           dv.type == mkConst ``Lean.Syntax && dv.safety == .safe &&
             (match decodePureAutoSyntax? 4096 dv.value with
              | some stx => validateAutoSyntax env 4096 stx
              | none => false)
         | _ => false)
      if authOk then
        validatedAutos := validatedAutos.insert ci.name
      else
        report "autoParamInjection" ci.name m
          s!"unauthenticated Lean.Syntax constant {ci.name} (forged or disallowed autoParam tactic)"
  if let some bm := bm? then
    for t in bm.metaTaggedNames do
      unless validatedAutos.contains t do
        report "forbiddenCompiledExtension" t m
          s!"metaExt tag on {t} is not an authenticated local autoParam tactic helper"
  -- Audit compiled constant bodies and types for `autoParam` shape, forbidden
  -- namespaces, and forbidden `Init.Util` / debug / cast / panic helpers
  -- (admitting `List.get!Internal` strictly inside erased `.thmInfo` proofs).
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
  let isForbiddenNs (u : Name) : Bool :=
    let r := u.getRoot
    forbiddenTargetRoots.contains r || (r == `Lean && !isAllowedLeanHelperTarget u) ||
      [`Init.Meta, `Init.System, `Std.Internal, `Std.Async, `Std.Http].any
        (fun pre => pre == u || pre.isPrefixOf u)
  for ci in data.constants do
    if validatedAutos.contains ci.name then continue
    let checkConstRef (c : Name) (inThmProof : Bool) : AuditM Unit := do
      if c == ``optParam then return
      let cu := stripRootAndPrivate c
      if ci.name != `main && isForbiddenNs cu then
        report "forbiddenNamespaceRef" ci.name m
          s!"declaration {ci.name} references forbidden namespace constant {c}"
      let fromTool := match origin? env c with
        | some om => L.toolchainProv.contains om
        | none => false
      if fromTool && c != ``autoParam &&
          (forbiddenPureIdentifiers.contains cu || isForbiddenRepoPanicRef cu) &&
          !(inThmProof && c == ``List.get!Internal) then
        report (if isForbiddenRepoPanicRef cu then "forbiddenPanicRef" else "forbiddenPureOrUtilIdent")
          ci.name m s!"declaration {ci.name} references forbidden toolchain helper {c}"
    let checkExprRefs (e : Expr) (inThmProof : Bool) : AuditM Unit := do
      let used := e.getUsedConstants
      let hasAuto := used.any fun n =>
        n == ``autoParam || validatedAutos.contains n || isAutoParamHelperName n
      if !hasAuto then
        for c in used do checkConstRef c inThmProof
        return
      let mut seen : Std.HashSet Expr := {}
      let mut stack : List Expr := [e]
      let mut done := false
      for _ in [0:500000] do
        match stack with
        | [] => done := true; break
        | x :: rest =>
          stack := rest
          if seen.contains x then continue
          seen := seen.insert x
          match x with
          | .app (.app (.const ``autoParam [_]) dom) (.const tacName []) =>
            unless isAllowedAutoTac tacName do
              report "autoParamInjection" ci.name m
                s!"disallowed autoParam tactic {tacName} in {ci.name}"
            stack := dom :: stack
          | .const n _ =>
            if n == ``autoParam then
              report "autoParamInjection" ci.name m
                s!"malformed autoParam application in {ci.name}"
            else if validatedAutos.contains n || isAutoParamHelperName n then
              report "autoParamInjection" ci.name m
                s!"direct reference to autoParam helper {n} in {ci.name}"
            else
              checkConstRef n inThmProof
          | .app a b | .forallE _ a b _ | .lam _ a b _ => stack := a :: b :: stack
          | .letE _ t v b _ => stack := t :: v :: b :: stack
          | .mdata _ b => stack := b :: stack
          | .proj s _ b => checkConstRef s inThmProof; stack := b :: stack
          | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => pure ()
      unless done do
        report "autoParamInjection" ci.name m
          s!"compiled expression audit fuel exhausted on {ci.name}"
    checkExprRefs ci.type false
    if let some v := ci.value? (allowOpaque := true) then
      checkExprRefs v (ci matches .thmInfo _)
    if let .recInfo rv := ci then
      for r in rv.rules do checkExprRefs r.rhs false
  -- `export` aliases across loaded tables and every binary artifact part.
  let isTrustedMod := m.getRoot == `Trusted
  let binAliases := match bm? with | some bm => bm.rawAliasEntries | none => #[]
  let mut seenAliases : Std.HashSet (Name × Name) := {}
  for (a, t) in aliasExtension.getModuleEntries env i ++ aliasExtension.getModuleIREntries env i ++
      binAliases do
    if seenAliases.contains (a, t) then continue
    seenAliases := seenAliases.insert (a, t)
    if !compiledDeclNameAdmitted m a then
      report "forbiddenExport" a m s!"malformed export alias name {a}"
    let au := stripRootAndPrivate a
    let ar := au.getRoot
    if (!isTrustedMod && ar == `Trusted) || ar == `Init || ar == `Std || ar == `Lean ||
        reservedRootSquat m a then
      report "forbiddenExport" a m s!"export alias {a} squats reserved root {ar}"
    match env.find? t with
    | none => report "forbiddenExport" a m s!"export alias {a} targets unknown constant {t}"
    | some tci =>
      if isUnsafeOrPartialTarget env t tci then
        report "forbiddenExport" a m s!"export alias {a} targets unsafe/partial constant {t}"
      if isForbiddenCompiledTarget t || isForbiddenCompiledTarget a then
        report "forbiddenExport" a m s!"export alias {a} targets forbidden constant {t}"
  -- `simp`, `instance`, and `default_instance` targets across loaded tables
  -- and every binary artifact part (skipping `kernelNativeEvaluators` already
  -- reported as `nativeDecideReached`).
  let checkAttrTarget (lbl : String) (t : Name) : AuditM Unit := do
    if kernelNativeEvaluators.contains t then return
    match env.find? t with
    | none => report "forbiddenAttributeTarget" t m s!"{lbl} entry targets unknown constant {t}"
    | some tci =>
      if isUnsafeOrPartialTarget env t tci then
        report "forbiddenAttributeTarget" t m s!"{lbl} entry targets unsafe/partial constant {t}"
      if isForbiddenCompiledTarget t then
        report "forbiddenAttributeTarget" t m s!"{lbl} entry targets forbidden constant {t}"
  let mut simpTargets : Array Name := #[]
  let mut seenSimp : NameSet := {}
  for e in Meta.simpExtension.ext.getModuleEntries env i ++ Meta.simpExtension.ext.getModuleIREntries env i do
    let ent : Meta.SimpEntry := match e with
      | ScopedEnvExtension.Entry.global a => a
      | ScopedEnvExtension.Entry.scoped _ a => a
    match ent with
    | .thm thm =>
      match thm.origin with
      | .decl d .. =>
        unless seenSimp.contains d do seenSimp := seenSimp.insert d; simpTargets := simpTargets.push d
      | _ => pure ()
      for c in thm.proof.getUsedConstants do
        unless seenSimp.contains c do seenSimp := seenSimp.insert c; simpTargets := simpTargets.push c
    | .toUnfold d =>
      unless seenSimp.contains d do seenSimp := seenSimp.insert d; simpTargets := simpTargets.push d
    | .toUnfoldThms d thms =>
      unless seenSimp.contains d do seenSimp := seenSimp.insert d; simpTargets := simpTargets.push d
      for th in thms do
        unless seenSimp.contains th do seenSimp := seenSimp.insert th; simpTargets := simpTargets.push th
  if let some bm := bm? then
    for t in bm.rawSimpTargets do
      unless seenSimp.contains t do seenSimp := seenSimp.insert t; simpTargets := simpTargets.push t
  for t in simpTargets do checkAttrTarget "simp" t
  let mut instTargets : Array Name := #[]
  let mut seenInst : NameSet := {}
  for e in Meta.instanceExtension.ext.getModuleEntries env i ++ Meta.instanceExtension.ext.getModuleIREntries env i do
    let ent := match e with | .global a => a | .scoped _ a => a
    if let some g := ent.globalName? then
      unless seenInst.contains g do seenInst := seenInst.insert g; instTargets := instTargets.push g
    for c in ent.val.getUsedConstants do
      unless seenInst.contains c do seenInst := seenInst.insert c; instTargets := instTargets.push c
  if let some bm := bm? then
    for t in bm.rawInstanceTargets do
      unless seenInst.contains t do seenInst := seenInst.insert t; instTargets := instTargets.push t
  for t in instTargets do checkAttrTarget "instance" t
  let mut defInstPairs : Array (Name × Name) := #[]
  let mut seenDefInst : Std.HashSet (Name × Name) := {}
  for d in Meta.defaultInstanceExtension.getModuleEntries env i ++ Meta.defaultInstanceExtension.getModuleIREntries env i do
    unless seenDefInst.contains (d.className, d.instanceName) do
      seenDefInst := seenDefInst.insert (d.className, d.instanceName)
      defInstPairs := defInstPairs.push (d.className, d.instanceName)
  if let some bm := bm? then
    for p in bm.rawDefaultInstanceEntries do
      unless seenDefInst.contains p do
        seenDefInst := seenDefInst.insert p
        defInstPairs := defInstPairs.push p
  for (cls, inst) in defInstPairs do
    -- Entries carrying `_kernel_fresh` are already rejected by the dedicated
    -- `kernelFreshCollision` sweep; audit all other default-instance targets.
    unless hasKernelFreshComponent inst || hasKernelFreshComponent cls do
      checkAttrTarget "default_instance" inst

/-- Exact kernel equality between a replay candidate and the constant the kernel
stored for it. -/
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

/-- Replay candidates must be safe, non-partial, non-`.quotInfo` declarations
(`Lean.Kernel.Environment.replay` silently skips `unsafe` / `partial`
constants). -/
def replaySafeCandidate (ci : ConstantInfo) : Bool :=
  !ci.isUnsafe && !ci.isPartial && !(ci matches .quotInfo _)

/-- Provenance, inventory, policy and replay checks over one loaded environment. -/
def auditCore (req : Request) (env : Environment) (libDir : System.FilePath)
    (artMap : Std.HashMap Name (Array System.FilePath × Array System.FilePath))
    (modIdx : Std.HashMap Name Nat) (preloaded : Nat) (toolchainNames : Std.HashSet Name)
    (binMetaMap : Std.HashMap Name BinModuleMeta := {}) :
    AuditM (Loaded × Nat × Nat × Bool × Nat) := do
  -- Provenance of every loaded module, including `Lean.findOLean` root containment for toolchain modules.
  let mut toolchainProv : Std.HashSet Name := {}
  let mut nonToolchain : Array Name := #[]
  let mut partsChecked := preloaded
  for h : idx in [0:env.header.modules.size] do
    let mod := env.header.modules[idx].module
    let data := env.header.moduleData[idx]!
    let tool := isToolchainName req.toolchainRoots mod
    let some rel := safeModRelPath? mod
      | report "malformedModuleName" mod mod "loaded module name is not a well-formed module name"; report "unsafeModRelPath" mod mod "loaded module name has no well-formed artifact path"; continue
    let base := (libDir / rel)
    if tool then
      let found? ← (show IO (Option System.FilePath) from do try pure (some (← Lean.findOLean mod)) catch _ => pure none)
      match found? with
      | some found =>
        let expectedOlean : System.FilePath := ⟨base.toString ++ ".olean"⟩
        unless found == expectedOlean && pathWithinRoot libDir found && (← checkCanonicalPart mod found) do
          report "moduleProvenanceSpoofed" mod mod s!"Lean.findOLean resolved {mod} to {found} outside {libDir}"
      | none => report "moduleProvenanceSpoofed" mod mod s!"Lean.findOLean failed for toolchain module {mod}"
    match artMap[mod]? with
    | some (olean, ir) =>
      -- Shape, names and canonical paths were verified before loading; what needs the loaded
      -- data is the module-system flag: a `module` file keeps private data in `.olean.private`
      -- and its compiled code only in `.ir`.
      if data.isModule && (olean.size != 3 || ir.size != 2) then
        report "missingPrivateArtifact" mod mod "module-system file without all of .olean.server, .olean.private, .ir.sig and .ir"
      if tool then toolchainProv := toolchainProv.insert mod
      else
        unless req.modules.contains mod do
          report "foreignModule" mod mod "module outside the admitted module set"
        nonToolchain := nonToolchain.push mod
    | none =>
      if !tool then
        report "foreignModule" mod mod "non-toolchain module resolved outside the admitted artifacts"
        continue
      let (olean, ir) ← sysrootParts libDir mod
      partsChecked := partsChecked + (← checkModuleParts mod base olean ir data.isModule)
      toolchainProv := toolchainProv.insert mod
  for m in req.modules do
    unless modIdx.contains m do
      report "missingDeclaration" m m "admitted module missing from the loaded environment"
  if nonToolchain.isEmpty then
    report "noAuditTargets" .anonymous .anonymous "no non-toolchain modules to audit"
  -- Kernel-native evaluators: decide once, before anything is type checked or normalized,
  -- whether in-process kernel / `MetaM` evaluation is safe on this environment. Seed directly
  -- from `declEdges ci` of EVERY stored declaration in every non-toolchain module (not only
  -- `env.find? ci.name`), so shadowed duplicate reserved-theorem copies cannot bypass `B1-4` (`A1-1`).
  let mut nativeRoots : Array Name := #[]
  let mut nativeRootSet : NameSet := {}
  for m in nonToolchain do
    if let some i := modIdx[m]? then
      for ci in env.header.moduleData[i]!.constants do
        unless nativeRootSet.contains ci.name do
          nativeRootSet := nativeRootSet.insert ci.name
          nativeRoots := nativeRoots.push ci.name
        for d in declEdges ci do
          unless nativeRootSet.contains d do
            nativeRootSet := nativeRootSet.insert d
            nativeRoots := nativeRoots.push d
      -- Also seed from registered instance entries (`ent.val`, both module and IR tables) and
      -- default instances (`A2-5`) so a forged `Meta.instanceExtension` entry carrying
      -- `Lean.reduceBool`/`Lean.reduceNat` or forged `Expr.m_data`/`_kernel_fresh` is caught
      -- before any kernel or `MetaM` evaluation runs.
      for e in Meta.instanceExtension.ext.getModuleEntries env i ++ Meta.instanceExtension.ext.getModuleIREntries env i do
        let ent := match e with | .global a => a | .scoped _ a => a
        if let .error v := validateExprInMemory ent.val none (some {}) true true 200000 then
          report v.tag m m s!"Meta.instanceExtension entry failed validation: {v.detail}"
        for d in ent.val.getUsedConstants do
          unless nativeRootSet.contains d do
            nativeRootSet := nativeRootSet.insert d
            nativeRoots := nativeRoots.push d
      for e in Meta.simpExtension.ext.getModuleEntries env i ++ Meta.simpExtension.ext.getModuleIREntries env i do
        let ent : Meta.SimpEntry := match e with
          | ScopedEnvExtension.Entry.global a => a
          | ScopedEnvExtension.Entry.scoped _ a => a
        match ent with
        | .thm thm =>
          if let .error v := validateExprInMemory thm.proof none (some {}) true true 200000 then
            report v.tag m m s!"Meta.simpExtension proof failed validation: {v.detail}"
          for d in thm.proof.getUsedConstants do
            unless nativeRootSet.contains d do
              nativeRootSet := nativeRootSet.insert d
              nativeRoots := nativeRoots.push d
        | _ => pure ()
      let mut seenDefInstFresh : Std.HashSet (Name × Name) := {}
      for d in Meta.defaultInstanceExtension.getModuleEntries env i ++ Meta.defaultInstanceExtension.getModuleIREntries env i do
        seenDefInstFresh := seenDefInstFresh.insert (d.className, d.instanceName)
        if hasKernelFreshComponent d.instanceName || hasKernelFreshComponent d.className then
          report "kernelFreshCollision" d.instanceName m "Meta.defaultInstanceExtension carries forbidden _kernel_fresh name"
        unless nativeRootSet.contains d.instanceName do
          nativeRootSet := nativeRootSet.insert d.instanceName
          nativeRoots := nativeRoots.push d.instanceName
      if let some bm := binMetaMap[m]? then
        for d in bm.rawInstanceTargets ++ bm.rawSimpTargets do
          unless nativeRootSet.contains d do
            nativeRootSet := nativeRootSet.insert d
            nativeRoots := nativeRoots.push d
        for (cls, inst) in bm.rawDefaultInstanceEntries do
          unless seenDefInstFresh.contains (cls, inst) do
            seenDefInstFresh := seenDefInstFresh.insert (cls, inst)
            if hasKernelFreshComponent inst || hasKernelFreshComponent cls then
              report "kernelFreshCollision" inst m "Meta.defaultInstanceExtension carries forbidden _kernel_fresh name"
          unless nativeRootSet.contains inst do
            nativeRootSet := nativeRootSet.insert inst
            nativeRoots := nativeRoots.push inst
  let (nativeReach, _) := reachesNativeEvaluator env nativeRoots {} (envConstantCount env + 64)
  if nativeReach then
    report "nativeDecideReached" ``Lean.reduceBool ((origin? env ``Lean.reduceBool).getD .anonymous)
      "kernel-native evaluator (Lean.reduceBool / Lean.reduceNat) reachable from an audited declaration: evaluating it would run audited code inside the auditor, so no kernel or MetaM evaluation is performed"
  let L : Loaded := {
    env, req, libDir, artMap, modIdx, toolchainProv, nonToolchain, dynamicOk := !nativeReach }
  -- Admitted import DAG.
  if let some expected := req.graph then
    let tracked := env.header.modules.filterMap fun (m : EffectiveImport) =>
      match expected.getObjVal? m.module.toString with
      | .ok _ => some m.module
      | .error _ => none
    for m in nonToolchain do
      unless tracked.contains m do
        report "graphMismatch" m m "module missing from the admitted import DAG"
    for f in req.foundation do
      if modIdx.contains f && !tracked.contains f then
        report "graphMismatch" f f "loaded foundation module missing from the admitted import DAG"
    for m in tracked do
      let some i := modIdx[m]? | continue
      let actual := Lean.toJson env.header.moduleData[i]!.imports
      let same := match expected.getObjVal? m.toString with
        | .ok e => e == actual
        | .error _ => false
      unless same do
        report "graphMismatch" m m "compiled imports differ from the admitted import DAG"
  let (_toolchainCSimp, toolchainImplByTargets) ← scanModuleEntries L toolchainNames binMetaMap
  -- Inventory consistency, companions, overrides, tags, ShareCommon ban, _private audit, axiom sweep, and IR.
  let mut genuine : NameSet := {}
  let mut strictRoots : Array Name := #[]
  let mut localRoots : Std.HashMap Name (Array Name) := {}
  let mut companionRoots : Array (Name × Name) := #[]
  let mut replayLocals : Std.HashMap Name ConstantInfo := {}
  let mut allNames : NameSet := {}
  let mut extraEdges : Array (Name × NameSet) := #[]
  let mut seenExtraOwners : Std.HashMap Name Name := {}
  let mut tarjanRoots : Array Name := #[]
  let mut tarjanRootSet : NameSet := {}
  let mut audited := 0
  let budget := 400
  for m in nonToolchain do
    let some i := modIdx[m]? | continue
    let data := env.header.moduleData[i]!
    for imp in data.imports do
      if imp.module == `Init.ShareCommon || (`Init.ShareCommon).isPrefixOf imp.module then
        report "shareCommonForbidden" imp.module m "direct import of Init.ShareCommon is forbidden"
    -- V-Q1: strict `constNames`/`constants` 1-to-1 alignment and intra-module uniqueness.
    if data.constNames.size != data.constants.size then
      report "constNameAliasMismatch" m m s!"constNames.size ({data.constNames.size}) != constants.size ({data.constants.size})"
      report "inventoryMismatch" m m "constNames differ from stored constants"
    else
      let mut modSeenNames : NameSet := {}
      for h : ciIdx in [0 : data.constNames.size] do
        let cn := data.constNames[ciIdx]
        let ciName := data.constants[ciIdx]!.name
        unless cn == ciName do
          report "constNameAliasMismatch" ciName m s!"constNames[{ciIdx}]={cn} aliases constants[{ciIdx}].name={ciName}"
          report "inventoryMismatch" m m "constNames differ from stored constants"
        if modSeenNames.contains cn then
          report "constNameAliasMismatch" cn m s!"intra-module duplicate constant {cn}"
          report "inventoryMismatch" cn m s!"intra-module duplicate constant {cn}"
        modSeenNames := modSeenNames.insert cn
    for ci in data.constants do
      let n := ci.name
      unless tarjanRootSet.contains n do
        tarjanRootSet := tarjanRootSet.insert n
        tarjanRoots := tarjanRoots.push n
      -- V-Q1: reject ANY `.quotInfo` declaration outside pinned `Init.Prelude` BEFORE `replayLocals`.
      if let .quotInfo _ := ci then
        report "forgedQuotInfo" n m "non-toolchain .quotInfo declaration is forbidden"
      -- V-S5: unannotated `main` acts as an implicit exported symbol.
      if n == `main then
        report "forbiddenExportAttr" `main m "unannotated `main` declaration acts as an implicit exported symbol"
      -- V-M2 (in-memory defense-in-depth): levelParams uniqueness & Level.param scoping.
      if let .error v := validateDeclLevelParams ci m then
        report v.tag v.decl v.module v.detail
      -- V-F4 (`lean4#16767`): ban `_kernel_fresh` in decl name, levelParams, and all Exprs.
      if hasKernelFreshComponent n then
        report "kernelFreshCollision" n m "declaration name carries forbidden _kernel_fresh component"
      for lp in ci.levelParams do
        if hasKernelFreshComponent lp then
          report "kernelFreshCollision" n m s!"level parameter {lp} carries forbidden _kernel_fresh component"
      let checkFreshExpr (e : Expr) : AuditM Unit := do
        match scanExprKernelFresh e with
        | .ok none => pure ()
        | .ok (some off) =>
          report "kernelFreshCollision" n m s!"expression carries forbidden _kernel_fresh name {off}"
        | .error v => report v.tag n m v.detail
      checkFreshExpr ci.type
      if let some v := ci.value? (allowOpaque := true) then checkFreshExpr v
      if let .recInfo rv := ci then
        for r in rv.rules do checkFreshExpr r.rhs
      if isShareCommonName env n || (declEdges ci).any (isShareCommonName env) then
        report "shareCommonForbidden" n m "declaration references Init.ShareCommon"
      if ci matches .axiomInfo _ then
        modify fun s => { s with moduleConstantsAxiomSwept := s.moduleConstantsAxiomSwept + 1 }
        if origin? env n != some m then
          report "unapprovedAxiom" n m s!"masked top-level axiom re-declaration (origin={(origin? env n).getD .anonymous})"
        else
          checkAxiom L ci m (fun om => om == m && req.localAxiomModules.contains m)
      let some om := origin? env n | report "inventoryMismatch" n m "declaration without origin"; continue
      checkPrivateName L toolchainNames om n (some ci)
      if om != m then
        -- A lazily realized reserved declaration (`.eq_1`, `.congr_simp`, ...) may be stored by
        -- several audited modules; it is audited once, in the module the environment attributes
        -- it to, and every other copy must be identical to the stored declaration.
        for d in declEdges ci do
          unless tarjanRootSet.contains d do
            tarjanRootSet := tarjanRootSet.insert d
            tarjanRoots := tarjanRoots.push d
        unless req.modules.contains om && nonToolchain.contains om && isReservedName env n do
          report "inventoryMismatch" n m s!"declaration attributed to {om}"
        match env.checked.get.find? n with
        | some stored =>
          unless kernelConstExactEq stored ci || (ci matches .quotInfo _) do
            if ← (if L.dynamicOk then reservedTheoremCopyOk env n stored ci else pure false) then
              extraEdges := extraEdges.push (m, declEdges ci)
            else
              report "inventoryMismatch" n m "reserved declaration copy differs from the stored declaration"
        | none => report "inventoryMismatch" n m "declaration missing from the kernel environment"
        continue
      audited := audited + 1
      if allNames.contains n then report "inventoryMismatch" n m "duplicate declaration"
      allNames := allNames.insert n
      if compilerReservedNames.contains n then
        report "compilerOverrideAttribute" n m
          "compiler_intrinsic_name: non-toolchain declaration shadows compiler-builtin constant"
      if toolchainNames.contains n || n.getRoot == `Init || n.getRoot == `Std || n.getRoot == `Lean then
        report "compilerOverrideAttribute" n m
          "toolchain_name: non-toolchain declaration reuses a name or namespace reserved by the pinned toolchain"
      match env.checked.get.find? n with
      | none => report "inventoryMismatch" n m "declaration missing from the kernel environment"
      | some stored =>
        unless kernelConstExactEq stored ci || (ci matches .quotInfo _) do
          -- When two audited modules realize the same reserved theorem,
          -- `importModules` keeps the first in `const2ModIdx` (`om == m`) and
          -- overwrites `env.checked.get` with the later module's `stored`.
          -- Verify BOTH `ci` and `stored` (non-circular + kernel-accepted) and
          -- audit both proofs' dependencies so a forged later copy can never
          -- hide behind an honest earlier copy.
          let bothOk ←
            if L.dynamicOk then
              if (← reservedTheoremCopyOk env n stored ci) then
                reservedTheoremCopyOk env n ci stored
              else pure false
            else pure false
          if bothOk then
            extraEdges := extraEdges.push (m, declEdges ci ++ declEdges stored)
          else
            report "inventoryMismatch" n m "kernel environment differs from the module inventory"
      if !declIsClosed ci then report "openExpression" n m "open expression in stored declaration"
      if ci.hasValue true && (ci.value? true).isNone then
        report "inventoryMismatch" n m "missing stored body"
      let mut isCompanion := false
      match n with
      | .str _ "_unsafe_rec" =>
        match genuineCompanion L ci with
        | .ok () =>
          let bodyOk ← match ci.value? (allowOpaque := true) with
            | some v =>
              if L.dynamicOk then kernelAcceptsPartial env ci.levelParams ci.type v budget else pure false
            | none => pure false
          if bodyOk then
            genuine := genuine.insert n
            isCompanion := true
            modify fun (s : AuditState) => { s with companions := s.companions + 1 }
          else
            report "compilerOverrideAttribute" n m "unsafe_rec_sibling: kernel rejected partial companion body"
        | .error e => report "compilerOverrideAttribute" n m s!"unsafe_rec_sibling: {e}"
      | _ =>
        if forbiddenSourceIdentifier n.toString then
          report "sourceForbiddenIdentifier" n m "non-companion declaration name mentions _unsafe_rec"
      if ci.isUnsafe then report "unsafeDeclaration" n m "unsafe declaration"
      else if ci.isPartial && !isCompanion then
        report "partialOrUnsafeRecDependency" n m "partial declaration"
      if let .opaqueInfo _ := ci then
        if let some sib := env.find? (n.str "_unsafe_rec") then
          if sib.isPartial || sib.isUnsafe then
            report "partialOrUnsafeRecDependency" n m "partial def (opaque with _unsafe_rec)"
      for k in overrideKinds env L.toolchainProv n do
        report "compilerOverrideAttribute" n m k
        if k == "export" then
          report "forbiddenExportAttr" n m "@[export] attribute forbidden on non-toolchain declaration"
      checkIntrinsicTags L n m budget
      if req.checkOpaqueTheoremReadiness then
        let rhsFlag := match ci with | .recInfo rv => rv.rules.any (exprUsesOpaqueTheorem env ·.rhs) | _ => false
        if exprUsesOpaqueTheorem env ci.type || (ci.value? true).any (exprUsesOpaqueTheorem env) || rhsFlag then
          modify fun s => { s with opaqueTheoremReadinessFlags := s.opaqueTheoremReadinessFlags + 1 }
      if isCompanion then
        companionRoots := companionRoots.push (m, n)
      else if req.localAxiomModules.contains m then
        localRoots := localRoots.insert m ((localRoots.getD m #[]).push n)
      else
        strictRoots := strictRoots.push n
      -- V3: `Lean.Kernel.Environment.replay` silently skips `unsafe` /
      -- `partial` constants, so they (and `.quotInfo`) never enter
      -- `replayLocals`; each is already reported above.
      unless isCompanion || !replaySafeCandidate ci do replayLocals := replayLocals.insert n ci
    seenExtraOwners ← checkModuleIR L i m data toolchainImplByTargets toolchainNames binMetaMap[m]? seenExtraOwners
  -- V-N6: independent Tarjan-SCC axiom closure cross-check against raw binary `exportedAxiomsExt`.
  match independentAxiomClosuresDetailed env tarjanRoots with
  | .error v => report v.tag v.decl v.module v.detail
  | .ok (axiomMap, inCycle, sccMembers) =>
    let mut allClaimed : Std.HashMap Name NameSet := {}
    for m in nonToolchain do
      if let some bm := binMetaMap[m]? then
        for (hasExt, partMap) in bm.oleanExportedAxioms ++ bm.irExportedAxioms do
          if !hasExt then continue
          for (dn, axs) in partMap.toList do
            if origin? env dn == some m && !allClaimed.contains dn then
              allClaimed := allClaimed.insert dn (axs.foldl (·.insert ·) {})
    for m in nonToolchain do
      let some i := modIdx[m]? | continue
      if let some bm := binMetaMap[m]? then
        for v in checkExportedAxiomsIntegrity env m env.header.moduleData[i]! bm axiomMap inCycle
            allClaimed sccMembers do
          report v.tag v.decl v.module v.detail
  -- Stage-2 (`env.constants.map₂`) + full kernel constant sweep (Vector 1, 2, 4, V-Q1, V-F4).
  for (n, ci) in env.constants.map₂.toList do
    let om := (origin? env n).getD env.header.mainModule
    if let .quotInfo _ := ci then
      report "forgedQuotInfo" n om "stage-2 .quotInfo declaration is forbidden"
    if n == `main then
      report "forbiddenExportAttr" `main om "stage-2 unannotated `main` is forbidden"
    if hasKernelFreshComponent n then
      report "kernelFreshCollision" n om "stage-2 constant carries forbidden _kernel_fresh component"
    for lp in ci.levelParams do
      if hasKernelFreshComponent lp then
        report "kernelFreshCollision" n om s!"stage-2 level parameter {lp} carries forbidden _kernel_fresh component"
    let checkStage2Fresh (e : Expr) : AuditM Unit := do
      match scanExprKernelFresh e with
      | .ok none => pure ()
      | .ok (some off) => report "kernelFreshCollision" n om s!"stage-2 expression carries forbidden _kernel_fresh name {off}"
      | .error v => report v.tag n om v.detail
    checkStage2Fresh ci.type
    if let some v := ci.value? (allowOpaque := true) then checkStage2Fresh v
    if let .recInfo rv := ci then
      for r in rv.rules do checkStage2Fresh r.rhs
    checkPrivateName L toolchainNames om n (some ci)
    if isShareCommonName env n || (declEdges ci).any (isShareCommonName env) then
      report "shareCommonForbidden" n om "stage-2 constant references Init.ShareCommon"
    if ci matches .axiomInfo _ then
      modify fun s => { s with moduleConstantsAxiomSwept := s.moduleConstantsAxiomSwept + 1 }
      report "unapprovedAxiom" n om "unreferenced/live stage-2 axiom in env.constants.map₂"
  for (n, ci) in env.checked.get.constants do
    if let .quotInfo qv := ci then
      let om := (origin? env n).getD .anonymous
      if let .error v := validateQuotInfo om (toolchainProv.contains om) qv then
        report v.tag v.decl v.module v.detail
    if ci matches .axiomInfo _ then
      match origin? env n with
      | none => report "unapprovedAxiom" n .anonymous "unattributed kernel axiom"
      | some om =>
        unless toolchainProv.contains om do
          modify fun s => { s with moduleConstantsAxiomSwept := s.moduleConstantsAxiomSwept + 1 }
          checkAxiom L ci om (fun m' => m' == om && req.localAxiomModules.contains om)
    if let some om := origin? env n then
      if nonToolchain.contains om && !allNames.contains n then
        report "inventoryMismatch" n om "uninventoried kernel constant"
  -- Closures: strict roots first, then each file-local-axiom test module separately.
  let totalConsts := env.header.moduleData.foldl (fun a d => a + d.constants.size + d.extraConstNames.size) 0
  let fuel := totalConsts + allNames.size + 16
  -- Reserved theorem copies whose proofs differ from the stored one: their proofs are audited too.
  for (m, edges) in extraEdges do
    if req.localAxiomModules.contains m then
      localRoots := localRoots.insert m ((localRoots.getD m #[]) ++ edges.toArray)
    else
      strictRoots := strictRoots ++ edges.toArray
  -- Kernel closures never admit a code-generation companion: the kernel forbids safe declarations
  -- from mentioning `partial` ones, so a companion reached from a kernel root is a forgery.
  let strictVisited ← closure L strictRoots {} {} (fun _ => false) fuel `strict
  let mut localVisited : Std.HashMap Name NameSet := {}
  for (m, rs) in localRoots.toList do
    let v ← closure L rs strictVisited {} (fun om => om == m) fuel m
    localVisited := localVisited.insert m v
  -- Companion bodies are compiled code only; their dependencies are audited under the policy of
  -- the module that stores them, admitting (other) genuine companions.
  for (m, c) in companionRoots do
    if req.localAxiomModules.contains m then
      let _ ← closure L #[c] (localVisited.getD m strictVisited) genuine (fun om => om == m) fuel m
    else
      let _ ← closure L #[c] strictVisited genuine (fun _ => false) fuel `companions
  -- Constructive module policy: every declaration (and genuine companion) in `constructiveModules`
  -- is audited freshly from `visited0 := {}` with `allowClassical := false` (`[propext, Quot.sound]`).
  for cm in req.constructiveModules do
    let some i := modIdx[cm]?
      | report "missingDeclaration" cm cm "constructive module missing from the loaded environment"; continue
    let mut cRoots : Array Name := #[]
    let mut cCompRoots : Array Name := #[]
    for ci in env.header.moduleData[i]!.constants do
      if origin? env ci.name == some cm then
        if genuine.contains ci.name then
          cCompRoots := cCompRoots.push ci.name
        else
          cRoots := cRoots.push ci.name
      else
        -- A duplicate reserved theorem copy stored by a constructive module (`A2-4`) must also
        -- have its own stored proof dependencies audited under `allowClassical := false`.
        for d in declEdges ci do
          cRoots := cRoots.push d
    for (em, edges) in extraEdges do
      if em == cm then
        cRoots := cRoots ++ edges.toArray
    let _ ← closure L cRoots {} {} (fun _ => false) fuel cm (allowClassical := false)
    for c in cCompRoots do
      let _ ← closure L #[c] {} genuine (fun _ => false) fuel cm (allowClassical := false)
    modify fun (s : AuditState) => { s with constructiveModulesChecked := s.constructiveModulesChecked + 1 }
  -- Hardened spec-strength & mutant-kill verification gates.
  -- (Skipped on a native-reaching environment: the gates normalize and type check audited terms.)
  if !req.specStrengthChecks.isEmpty && L.dynamicOk then
    let specCtx := SpecAuditCtx.forLoaded L budget
    for sc in req.specStrengthChecks do
      let vs ← (show IO (Array Violation) from do
        try
          runMeta env (do
            match sc.target with
            | .claim thmName =>
              auditClaimSpecStrengthCore specCtx thmName sc.certName
                sc.requiredCategories sc.requireDeterministic sc.requireInputSensitive
            | .synth clsKind defId =>
              auditItemSpecStrengthBySynthCore specCtx clsKind defId sc.certName
                sc.requiredCategories sc.requireDeterministic sc.requireInputSensitive) (heartbeats := 600000)
        catch e =>
          pure #[{ tag := "specStrengthCertInvalidType", decl := sc.certName, module := .anonymous,
                   detail := s!"spec-strength gate error: {e}" }])
      if vs.isEmpty then
        modify fun (s : AuditState) => { s with specStrengthChecksPassed := s.specStrengthChecksPassed + 1 }
      else
        for v in vs do
          report v.tag v.decl v.module v.detail
  -- Statement origins of claim theorems (and Prop-typed defs/opaques in claim modules).
  for m in req.claimModules do
    let some i := modIdx[m]?
      | report "missingDeclaration" m m "claim module missing from the loaded environment"; continue
    for ci in env.header.moduleData[i]!.constants do
      match ci with
      | .thmInfo _ =>
        checkStatementOrigin L ci.name m fuel
      | .defnInfo _ | .opaqueInfo _ =>
        let isPropTy ← if L.dynamicOk then (show IO Bool from do
            try runMeta env (Meta.isProp ci.type) (heartbeats := 50000) catch _ => pure true)
          else pure true
        if isPropTy then
          checkStatementOrigin L ci.name m fuel
      | _ => pure ()
  -- Source-level rule: no user identifier may mention `_unsafe_rec`.
  for (m, path) in req.sources do
    let okPath ← checkCanonicalPart m path
    unless okPath do continue
    let text? ← (show IO (Option String) from do
      try pure (some (← IO.FS.readFile path)) catch _ => pure none)
    let some text := text?
      | report "environmentLoadFailed" m m s!"cannot read source {path}"; continue
    let (toks, balanced) := scanIdents text
    unless balanced do
      report "sourceForbiddenIdentifier" m m "source scan ended with unclosed string, comment, guillemet, or interpolation state"
    for tok in toks do
      if forbiddenSourceIdentifier tok then
        report "sourceForbiddenIdentifier" tok.toName m "user identifiers must not mention _unsafe_rec"
    -- Second, independent layer that guesses nothing about strings: `_unsafe_rec` anywhere outside
    -- comments (string literals included) is rejected. Deciding which `"` opens an interpolated
    -- string needs Lean's parser (`panic! "{"` is a plain string, `s! "{"` is not), so the
    -- string-aware token scan can be desynchronized; this string-unaware pass cannot. A string
    -- containing `--` or `/-` only makes it treat more text as a comment, and that text is
    -- still covered by the token scan, so an identifier is missed only if both layers miss it.
    if forbiddenSourceIdentifier (stripComments text) then
      report "sourceForbiddenIdentifier" m m "_unsafe_rec appears outside comments"
  -- V2/V4: structured names and the compiled module surface of every audited
  -- module (reported after every pre-existing check so their diagnostics keep
  -- their established order).
  for m in nonToolchain do
    let some i := modIdx[m]? | continue
    let data := env.header.moduleData[i]!
    checkCompiledModuleSurface L i m data binMetaMap[m]?
    for ci in data.constants do
      unless compiledDeclNameAdmitted m ci.name do
        report "malformedDeclName" ci.name m s!"malformed compiled declaration name {repr ci.name}"
      if reservedRootSquat m ci.name then
        report "reservedRootSquat" ci.name m
          s!"declaration {ci.name} squats reserved target root {(stripRootAndPrivate ci.name).getRoot}"
    for n in data.extraConstNames do
      unless compiledDeclNameAdmitted m n (allowInnerUnsafeRec := true) do
        report "malformedDeclName" n m s!"malformed compiled helper name {repr n}"
  -- Kernel replay of every non-toolchain declaration on the toolchain-only environment.
  let baseRoots := env.header.modules.filterMap fun (m : EffectiveImport) =>
    if toolchainProv.contains m.module then some m.module else none
  let mut replayed := false
  if (← get).violations.isEmpty then
    let base ← loadEnvironment req baseRoots
    -- V3 pre-replay gate: no `unsafe` / `partial` / `.quotInfo` candidate and
    -- no re-submission of a base constant (a duplicate theorem is otherwise
    -- silently ignored by `replay`).
    for (n, ci) in replayLocals.toList do
      unless replaySafeCandidate ci do
        report (if ci.isPartial then "partialReplayCandidate" else "unsafeReplayCandidate") n
          ((origin? env n).getD .anonymous) "unsafe/partial/quotient declaration reached the replay set"
      if base.contains n then
        report "replayShadowsBase" n ((origin? env n).getD .anonymous)
          "replay candidate re-submits a constant of the toolchain base environment"
    if (← get).violations.isEmpty then
      match ← (EIO.toBaseIO (base.toKernelEnv.replay replayLocals)) with
      | .ok kenv =>
        -- V3 post-replay completeness: every candidate is in the replayed
        -- kernel environment with exact kernel equality (type, value, universe
        -- parameters, safety, hints, mutual metadata, `numNested`, constructors
        -- and recursor rules).
        let mut complete := true
        for (n, ci) in replayLocals.toList do
          let ok := match kenv.find? n with
            | some kci => kernelConstExactEq ci kci
            | none => false
          unless ok do
            complete := false
            report "replayIncomplete" n ((origin? env n).getD .anonymous)
              "replayed kernel environment lacks or differs from the replay candidate"
        replayed := complete
      | .error e => report "kernelReplayFailed" .anonymous .anonymous s!"kernel replay failed: {e}"
  return (L, partsChecked, audited, replayed, replayLocals.size)

/-- Load, check provenance, and audit. -/
def audit (req : Request) : IO Json := do
  let startUs ← IO.monoNanosNow
  let realSys ← (IO.FS.realPath req.sysroot) <|> fail s!"cannot resolve sysroot {req.sysroot}"
  unless realSys == req.sysroot do fail s!"[moduleProvenanceSpoofed] sysroot is not canonical: {req.sysroot}"
  let libDir := req.sysroot / "lib" / "lean"
  let realLib ← realPathOrEmpty libDir
  unless realLib == libDir && pathWithinRoot realSys realLib do
    fail s!"[moduleProvenanceSpoofed] toolchain libDir is not canonical within sysroot: {libDir}"
  let sysMods ← listToolchainModules libDir req.toolchainRoots
  let ((preloaded, binMetaMap), preSt) ← (preloadArtifactChecks req sysMods).run {}
  if !preSt.violations.isEmpty then failWithViolations req preSt.violations
  let toolchainNames ← toolchainNameInventory req sysMods
  let env ← loadEnvironment req req.roots
  let importUs ← IO.monoNanosNow
  let mut artMap : Std.HashMap Name (Array System.FilePath × Array System.FilePath) := {}
  for (m, o, i) in req.artifacts do artMap := artMap.insert m (o, i)
  let mut modIdx : Std.HashMap Name Nat := {}
  for h : i in [0:env.header.modules.size] do
    modIdx := modIdx.insert env.header.modules[i].module i
  let (result, st) ← (auditCore req env libDir artMap modIdx preloaded toolchainNames binMetaMap).run
    { oleanFilesValidated := preSt.oleanFilesValidated }
  let (L, partsChecked, audited, replayed, replayedCount) := result
  let endUs ← IO.monoNanosNow
  if !st.violations.isEmpty then failWithViolations req st.violations
  let sortNames (s : NameSet) : Array String := (s.toArray.map Name.toString).qsort (· < ·)
  if !st.provisionalNative.isEmpty then
    fail s!"olean-audit [provisionalNative] native-evaluation axioms stay provisional and never pass: {sortNames st.provisionalNative}"
  unless replayed do fail "[kernelReplayFailed] kernel replay did not run"
  return Json.mkObj [
    ("auditor", Lean.toJson "OleanEnvAuditor"),
    ("schema", Lean.toJson (1 : Nat)),
    ("scope", Lean.toJson req.scope),
    ("modules", Lean.toJson ((L.nonToolchain.map Name.toString).qsort (· < ·))),
    ("loadedModules", Lean.toJson env.header.modules.size),
    ("artifactPartsChecked", Lean.toJson partsChecked),
    ("oleanFilesValidated", Lean.toJson st.oleanFilesValidated),
    ("privateNamesAudited", Lean.toJson st.privateNamesAudited),
    ("moduleConstantsAxiomSwept", Lean.toJson st.moduleConstantsAxiomSwept),
    ("opaqueTheoremReadinessFlags", Lean.toJson st.opaqueTheoremReadinessFlags),
    ("auditedDeclarations", Lean.toJson audited),
    ("reachableDeclarations", Lean.toJson st.reachable),
    ("codegenCompanions", Lean.toJson st.companions),
    ("irDeclarationsChecked", Lean.toJson st.irDecls),
    ("intrinsicTagsChecked", Lean.toJson st.tagChecks),
    ("kernelTagConfirmations", Lean.toJson st.kernelTagConfirmations),
    ("constructiveModulesChecked", Lean.toJson st.constructiveModulesChecked),
    ("specStrengthChecksPassed", Lean.toJson st.specStrengthChecksPassed),
    ("axioms", Lean.toJson (sortNames st.reachedAxioms)),
    ("axiomComponents", Json.arr <|
      ((st.reachedAxioms.toArray.map fun n => (n.toString, n)).qsort (fun a b => a.1 < b.1)).map
        fun (_, n) => Json.mkObj [
          ("axiom", nameComponentsJson n),
          ("module", nameComponentsJson ((origin? env n).getD .anonymous))]),
    ("localTestAxioms", Lean.toJson st.localAxioms.size),
    ("kernelConfirmedNativeAxioms", Lean.toJson (sortNames st.kernelConfirmedNative)),
    ("provisionalNativeAxioms", Lean.toJson (sortNames st.provisionalNative)),
    ("replayedDeclarations", Lean.toJson replayedCount),
    ("replay", Lean.toJson true),
    ("importMicros", Lean.toJson ((importUs - startUs) / 1000)),
    ("elapsedMicros", Lean.toJson ((endUs - startUs) / 1000))]

def run (j : Json) : IO Json := do
  let req ← parseRequest j
  audit req

end OleanEnvAuditor

public def main (args : List String) : IO UInt32 := do
  match args with
  | [request, output] =>
    try
      let j ← IO.ofExcept <| Json.parse (← IO.FS.readFile request)
      let result ← OleanEnvAuditor.run j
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
    IO.eprintln "usage: OleanEnvAuditor <request.json> <result.json>"
    return 2
