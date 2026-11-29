-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Lean
import Trusted
import Anneal

/-!
# Reference validators: dotted names, replay skips, and root squatting

Pure, total reference validators (no `unsafe` or `partial` declarations, no
incomplete proofs, no native evaluation) for four orthogonal weaknesses of the
audit boundary, each paired with live Lean 4.34.1 reproductions:

1. **V1 — dotted-name axiom spoofing and flattened `Name` collisions.**
   `Name.toString`, `ToJson Name` and `String.toName` are not injective:
   `Name.str .anonymous "Quot.sound"` flattens to `Quot.sound` under
   `escape := false`, shares its escaped rendering `«Quot.sound»` with a third
   name, and guillemet stripping in `String.toName` collapses forged spellings
   into canonical policy names. `nameToStructuredComponents` (kernel-checked
   injective), `parseCanonicalName?`, `nameMatchesStructuredAxiom` and
   `structuredAxiomAllowed` match the axiom policy component by component under
   both classical and constructive policies.
2. **V2 — separator, `Name.num`, empty-segment, guillemet and control-character
   injection.** String prefix / substring tests on rendered names
   (`startsWith "Assumptions."`, `splitOn "._native."`, the `/`-joined module
   path) are fooled by numeric components, by components that embed a separator,
   and by names whose rendering is never escaped. `nameComponentsWellFormed`
   (module / option / user / compiled tiers), `hasRootComponent`,
   `isStdlibModStructured`, `isAssumptionsModStructured`,
   `isProofModStructured`, `isAllowedOptionStructured`,
   `isNativeDecideStructured` and `safeModRelPath?` are the structured
   replacements.
3. **V3 — silent `unsafe` / `partial` skips in
   `Lean.Kernel.Environment.replay`.** `preReplaySafeFilter` is a hard
   pre-replay gate and `strictReplayWithPostCheck` adds a completeness
   post-check, so a silently skipped constant is a reported violation.
4. **V4 — `export` alias laundering, `autoParam` / `optParam` injection,
   term-macro and library injection, pointer-inspection and panic escapes, and
   reserved target-root squatting.** `stripRootAndPrivatePrefixes`,
   `hasMalformedRootOrPrivate`, `isReservedTargetRoot`,
   `isForbiddenPureOrUtilIdent`, `isForbiddenRepoPanicRef`,
   `isForbiddenTermKind`, `validateExportCommand`, `validateSourceSyntaxV4`
   (Lean's real `Parser.parseHeader` / `Parser.parseCommand`) and
   `validateCompiledModuleV4` (compiled `.olean` contents).

Every traversal is structurally recursive or explicitly fuel-bounded and fails
closed. The `#guard` / `#guard_msgs` suite at the end pins the live behavior and
runs the validators over the real compiled `Trusted` / `Anneal` modules and real
sources of this checkout.
-/


namespace Anneal.DottedNameAxiomAndReplayProto

open Lean

/-! ## Section 1: Shared diagnostics -/

/-- One fail-closed finding of the reference validators. -/
structure Violation where
  tag : String
  decl : Name
  detail : String
  deriving Inhabited, BEq

def Violation.render (v : Violation) : String :=
  s!"[{v.tag}] {v.detail}"

/-- Sorted, de-duplicated violation tags (deterministic `#guard_msgs` output).
-/
def violationTags (vs : Array Violation) : List String :=
  let tags := vs.foldl
    (fun (acc : List String) v => if acc.contains v.tag then acc else v.tag :: acc) []
  (tags.toArray.qsort (· < ·)).toList

/-! ## Section 2 (V1): structured `Name` components and structured axiom policy
-/

/-- One component of a `Lean.Name`, kept apart by constructor so that a string
component can never be confused with a numeric component or with a separator. -/
inductive NameComponent where
  | str (s : String)
  | num (n : Nat)
  deriving DecidableEq, Repr, Inhabited, Hashable

def nameToStructuredComponentsRev : Name → List NameComponent
  | .anonymous => []
  | .str p s => .str s :: nameToStructuredComponentsRev p
  | .num p n => .num n :: nameToStructuredComponentsRev p

/-- Root-first structured components of `n`. Unlike `Name.toString`, this map is
injective. -/
def nameToStructuredComponents (n : Name) : List NameComponent :=
  (nameToStructuredComponentsRev n).reverse

def structuredComponentsRevToName : List NameComponent → Name
  | [] => .anonymous
  | .str s :: rest => .str (structuredComponentsRevToName rest) s
  | .num k :: rest => .num (structuredComponentsRevToName rest) k

def structuredComponentsToName (cs : List NameComponent) : Name :=
  structuredComponentsRevToName cs.reverse

theorem structuredComponentsRevToName_rev (n : Name) :
    structuredComponentsRevToName (nameToStructuredComponentsRev n) = n := by
  induction n with
  | anonymous => rfl
  | str p s ih => simp [nameToStructuredComponentsRev, structuredComponentsRevToName, ih]
  | num p k ih => simp [nameToStructuredComponentsRev, structuredComponentsRevToName, ih]

theorem structuredComponentsToName_roundTrip (n : Name) :
    structuredComponentsToName (nameToStructuredComponents n) = n := by
  simp [structuredComponentsToName, nameToStructuredComponents, structuredComponentsRevToName_rev]

/-- Kernel-checked injectivity: two names with the same structured components
are the same name. No flattened rendering (`Name.toString` with or without
escaping, `ToJson Name`) has this property. -/
theorem nameToStructuredComponents_injective (a b : Name)
    (h : nameToStructuredComponents a = nameToStructuredComponents b) : a = b := by
  have := congrArg structuredComponentsToName h
  simpa [structuredComponentsToName_roundTrip] using this

/-- ASCII identifier start admitted in canonical policy names and module names.
-/
def isStrictIdStart (c : Char) : Bool := c.isAlpha || c == '_'

/-- ASCII identifier continuation admitted in canonical policy names and module
names. -/
def isStrictIdRest (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\''

/-- Compiler / namespace-escape sentinel segments that may never appear in a
canonical policy name, module name, option name, or user-level declaration
identifier. -/
def reservedInternalSegments : List String := [
  "_root_", "_private", "_@", "_hyg", "_hygCtx", "_unsafe_rec"]

/-- A strict segment: non-empty ASCII identifier with no separator, escape,
control character, or internal compiler/escape marker (`_root_`, `_private`,
`_@`, `_hyg`, `_hygCtx`, `_unsafe_rec`). -/
def isStrictSegment (s : String) : Bool :=
  !reservedInternalSegments.contains s &&
    (match s.toList with
     | [] => false
     | c :: cs => isStrictIdStart c && cs.all isStrictIdRest)

/-- Parse a canonical dotted name: every `.`-separated segment must be a strict
ASCII identifier. Guillemets, empty segments, whitespace, numeric segments and
control characters are rejected rather than normalized, so (unlike
`String.toName`) no forged spelling collapses into a canonical name. -/
def parseCanonicalName? (s : String) : Option Name :=
  let segs := s.splitOn "."
  if segs.all isStrictSegment then
    some (segs.foldl (fun n seg => Name.str n seg) Name.anonymous)
  else none

/-- Does `n` consist of exactly the string components `comps` (component by
component)? -/
def nameMatchesStructuredAxiom (n : Name) (comps : List String) : Bool :=
  nameToStructuredComponents n == comps.map NameComponent.str

/-- One entry of the structured axiom policy (`axiomComponents` /
`moduleComponents`). -/
structure StructuredAxiomEntry where
  axiomComponents : List String
  moduleComponents : List String
  deriving DecidableEq, Repr, Inhabited

def StructuredAxiomEntry.wellFormed (e : StructuredAxiomEntry) : Bool :=
  !e.axiomComponents.isEmpty && e.axiomComponents.all isStrictSegment &&
  !e.moduleComponents.isEmpty && e.moduleComponents.all isStrictSegment

/-- Lift one flat `(axiom, module)` policy pair into structured form, failing
closed on any non-canonical spelling. -/
def StructuredAxiomEntry.ofFlat? (axiomName moduleName : String) : Option StructuredAxiomEntry := do
  let a ← parseCanonicalName? axiomName
  let m ← parseCanonicalName? moduleName
  let strs (n : Name) : List String := (nameToStructuredComponents n).filterMap fun
    | .str s => some s
    | .num _ => none
  pure { axiomComponents := strs a, moduleComponents := strs m }

/-- The locked foundational policy of `trusted/lean/foundation-lock.json`, in
structured form. -/
def canonicalFoundationPolicy : List StructuredAxiomEntry := [
  { axiomComponents := ["Classical", "choice"], moduleComponents := ["Init", "Prelude"] },
  { axiomComponents := ["Quot", "sound"], moduleComponents := ["Init", "Prelude"] },
  { axiomComponents := ["propext"], moduleComponents := ["Init", "Core"] }]

/-- Axioms that stay admitted under the constructive policy
(`allowClassical = false`). -/
def constructiveAxiomComponents : List (List String) := [["propext"], ["Quot", "sound"]]

/-- Structured axiom admission: the declaration name and its origin module must
both match one policy entry component by component; `allowClassical = false`
keeps only `propext`/`Quot.sound`. -/
def structuredAxiomAllowed (policy : List StructuredAxiomEntry) (allowClassical : Bool)
    (n m : Name) : Bool :=
  policy.any fun e =>
    e.wellFormed && nameMatchesStructuredAxiom n e.axiomComponents &&
    nameMatchesStructuredAxiom m e.moduleComponents &&
    (allowClassical || constructiveAxiomComponents.contains e.axiomComponents)

/-- Injective JSON encoding of a name: string components are JSON strings,
numeric components are JSON numbers (`["Quot","sound"]` vs `["Quot.sound"]` vs
`["Assumptions",0]`). -/
def nameToComponentsJson (n : Name) : Json :=
  Json.arr ((nameToStructuredComponents n).map fun
    | .str s => Json.str s
    | .num k => Json.num (JsonNumber.fromNat k)).toArray

def StructuredAxiomEntry.toJson (e : StructuredAxiomEntry) : Json :=
  Json.mkObj [
    ("axiomComponents", Json.arr (e.axiomComponents.map Json.str).toArray),
    ("moduleComponents", Json.arr (e.moduleComponents.map Json.str).toArray)]

def jsonStrictStringList? (j : Json) : Option (List String) :=
  match j with
  | .arr xs => xs.toList.mapM fun
    | .str s => some s
    | _ => none
  | _ => none

/-- Strict decoder: exactly the two structured fields, arrays of strict string
segments. -/
def StructuredAxiomEntry.fromJson? (j : Json) : Except String StructuredAxiomEntry := do
  let .obj kvs := j | throw "structured axiom entry must be a JSON object"
  let keys := (kvs.toArray.map (·.1)).qsort (· < ·)
  unless keys == #["axiomComponents", "moduleComponents"] do
    throw "structured axiom entry must have exactly axiomComponents and moduleComponents"
  let some a := (j.getObjVal? "axiomComponents").toOption.bind jsonStrictStringList?
    | throw "axiomComponents must be an array of strings"
  let some m := (j.getObjVal? "moduleComponents").toOption.bind jsonStrictStringList?
    | throw "moduleComponents must be an array of strings"
  let e : StructuredAxiomEntry := { axiomComponents := a, moduleComponents := m }
  unless e.wellFormed do throw "structured axiom entry has a non-canonical component"
  return e

/-- Flat-string oracles reproducing the BEFORE behavior. -/
def flatEscapedKey (n : Name) : String := n.toString

def flatUnescapedKey (n : Name) : String := n.toString (escape := false)

/-- `TrustedBoundary.closure` / `OleanEnvAuditor.toolchainAllowedAxiom` shape:
escaped strings. -/
def flatEscapedAxiomAllowed (policy : List (String × String)) (n m : Name) : Bool :=
  policy.contains (flatEscapedKey n, flatEscapedKey m)

/-- Unescaped external-checker shape (flattened dotted strings). -/
def flatUnescapedAxiomAllowed (policy : List (String × String)) (n m : Name) : Bool :=
  policy.contains (flatUnescapedKey n, flatUnescapedKey m)

def flatFoundationPolicy : List (String × String) := [
  ("Classical.choice", "Init.Prelude"), ("Quot.sound", "Init.Prelude"), ("propext", "Init.Core")]

/-! ## Section 3 (V2): component well-formedness tiers and structured
classifiers -/

/-- Characters that may never occur inside one name component: separators of the
flattened renderings (`.`, `/`, `\`), identifier escapes, the inaccessible-name
marker `✝` (it switches escaping off for the whole rendered name), control and
whitespace characters, and Unicode look-alikes of the dot / slash plus
zero-width and bidirectional controls. -/
def isForbiddenSegmentChar (c : Char) : Bool :=
  let v := c.val
  if v < 0x80 then
    -- ASCII fast path: separators and control / whitespace characters.
    v ≤ 0x20 || v == 0x7f || c == '.' || c == '/' || c == '\\'
  else
    c == '«' || c == '»' || c == '✝' || v ≤ 0x9f || c.isWhitespace ||
    v == 0xa0 || v == 0xad || v == 0x034f || v == 0x061c ||
    v == 0x115f || v == 0x1160 || v == 0x1680 ||
    (0x180b ≤ v && v ≤ 0x180e) ||
    (0x2000 ≤ v && v ≤ 0x200f) || (0x2028 ≤ v && v ≤ 0x202f) || (0x205f ≤ v && v ≤ 0x206f) ||
    v == 0x2800 || v == 0x3000 || v == 0x3164 ||
    (0xfe00 ≤ v && v ≤ 0xfe0f) || v == 0xfeff || v == 0xffa0 ||
    (0xe0000 ≤ v && v ≤ 0xe01ef) ||
    -- dot look-alikes
    v == 0x2024 || v == 0x2025 || v == 0x2026 || v == 0x3002 || v == 0xfe52 || v == 0xff0e ||
    v == 0xff61 || v == 0x0701 || v == 0x0702 || v == 0xa60e || v == 0x10a50 ||
    -- slash / backslash look-alikes
    v == 0x2044 || v == 0x2215 || v == 0x29f8 || v == 0xff0f || v == 0x2216 || v == 0x29f5 ||
    v == 0xff3c || v == 0xfe68

/-- Component content admitted in compiled declaration names. Leading `?` / `#`
(pseudo-syntax roots that switch escaping off for the entire rendered name) are
rejected alongside separators, escapes, `✝`, controls, and look-alikes. -/
def segmentContentOk (s : String) : Bool :=
  !s.isEmpty && !s.startsWith "?" && !s.startsWith "#" && !(s.toList.any isForbiddenSegmentChar)

/-- Component content admitted in source-level user identifiers. -/
def isUserIdentSegment (s : String) : Bool :=
  !reservedInternalSegments.contains s &&
    (match s.toList with
     | [] => false
     | c :: cs => segmentContentOk s && isIdFirst c && cs.all isIdRest)

/-- Validation tier of a name. -/
inductive NameTier where
  /-- Module names: strict ASCII identifier components only. -/
  | module
  /-- `set_option` names: strict ASCII identifier components only. -/
  | option
  /-- Source-level declaration identifiers: Lean identifier components, never
  numeric. -/
  | userDecl
  /-- Names stored in compiled `.olean` files: additionally admits the two
  compiler-generated numeric shapes (private-name index and macro-scope suffix).
  -/
  | compiledDecl
  deriving DecidableEq, Repr

def allStrComponents (p : String → Bool) (cs : List NameComponent) : Bool :=
  cs.all fun
    | .str s => p s
    | .num _ => false

/-- Strip one well-formed `_private.<module…>.0` prefix (`none` when the prefix
is malformed, `some cs` unchanged when there is no private prefix). Lean only
ever emits index `0`. -/
def stripPrivatePrefix? (cs : List NameComponent) : Option (List NameComponent) :=
  match cs with
  | .str "_private" :: rest =>
    let mods := rest.takeWhile fun
      | .str _ => true
      | .num _ => false
    match rest.drop mods.length with
    | .num 0 :: user =>
      if !mods.isEmpty && allStrComponents isStrictSegment mods then some user else none
    | _ => none
  | _ => some cs

/-- The macro-scope suffix `_@.<module…>[.<pos>._hygCtx]._hyg.<scope>+`:
a non-empty strict-module prefix (optionally followed by a single numeric
position and `_hygCtx`), then `_hyg`, then one or more numeric scopes. -/
def macroScopeSuffixOk (suffix : List NameComponent) : Bool :=
  let rev := suffix.reverse
  let scopes := rev.takeWhile fun
    | .num _ => true
    | .str _ => false
  let afterScopes := rev.drop scopes.length
  !scopes.isEmpty &&
    (match afterScopes with
     | .str "_hyg" :: beforeHygRev =>
       let modRev := match beforeHygRev with
         | .str "_hygCtx" :: .num _ :: rest => rest
         | rest => rest
       let mods := modRev.reverse
       !mods.isEmpty && allStrComponents isStrictSegment mods
     | _ => false)

/-- Compiled-declaration rule: content-clean string components (no stray
`_hyg` / `_hygCtx` outside a well-formed `_@` macro-scope suffix); numeric
components only as the private-name index or inside the macro-scope suffix. -/
def compiledComponentsOk (cs : List NameComponent) : Bool :=
  match stripPrivatePrefix? cs with
  | none => false
  | some user =>
    let pre := user.takeWhile fun c => c != NameComponent.str "_@"
    let rest := user.drop pre.length
    let strayHyg := pre.any fun
      | .str s => s == "_hyg" || s == "_hygCtx"
      | .num _ => false
    !user.isEmpty && !strayHyg && allStrComponents segmentContentOk pre &&
      (match rest with
       | [] => true
       | _ :: suffix => !pre.isEmpty && macroScopeSuffixOk suffix)

/-- Component-wise well-formedness of `n` at `tier`. Anonymous names are never
well formed. -/
def nameComponentsWellFormed (tier : NameTier) (n : Name) : Bool :=
  let cs := nameToStructuredComponents n
  !cs.isEmpty &&
    (match tier with
     | .module => allStrComponents isStrictSegment cs
     | .option => allStrComponents isStrictSegment cs
     | .userDecl => allStrComponents isUserIdentSegment cs
     | .compiledDecl => compiledComponentsOk cs)

/-- Is the first component of `n` exactly the string component `root`? -/
def hasRootComponent (root : String) (n : Name) : Bool :=
  match nameToStructuredComponents n with
  | .str r :: _ => r == root
  | _ => false

def componentCount (n : Name) : Nat := (nameToStructuredComponents n).length

/-- Structured replacement of `TrustedBoundary.isStdlibMod`. -/
def isStdlibModStructured (m : Name) : Bool :=
  nameComponentsWellFormed .module m && (hasRootComponent "Init" m || hasRootComponent "Std" m)

/-- Structured replacement of `moduleName.toString.startsWith "Assumptions."`.
-/
def isAssumptionsModStructured (m : Name) : Bool :=
  nameComponentsWellFormed .module m && hasRootComponent "Assumptions" m && componentCount m ≥ 2

/-- Structured replacement of `moduleName.toString.startsWith "Proof."`. -/
def isProofModStructured (m : Name) : Bool :=
  nameComponentsWellFormed .module m && hasRootComponent "Proof" m && componentCount m ≥ 2

/-- Structured replacement of `TrustedBoundary.isAllowedOptionName`. -/
def isAllowedOptionStructured (opt : Name) : Bool :=
  nameComponentsWellFormed .option opt &&
    (nameMatchesStructuredAxiom opt ["maxHeartbeats"] ||
     nameMatchesStructuredAxiom opt ["maxRecDepth"] ||
     ((hasRootComponent "pp" opt || hasRootComponent "linter" opt) && componentCount opt ≥ 2))

/-- Theory modules may additionally set the two elaboration options the
repository uses (`Elab.async`, `autoImplicit`). Options that switch off kernel
checking or change compilation (`debug.skipKernelTC`, `bootstrap.*`,
`compiler.*`, `allowUnsafeReducibility`, …) stay forbidden. -/
def theoryExtraOptions : List Name := [`Elab.async, `autoImplicit]

def isAllowedTheoryOption (opt : Name) : Bool :=
  nameComponentsWellFormed .option opt &&
    (isAllowedOptionStructured opt || theoryExtraOptions.contains opt)

/-- Structured replacement of `TrustedBoundary.isNativeDecideAxiom`: the two
built-in axioms (ignoring leading `_root_` / `_private` layers), or any name
with an interior `_native` component (never a substring inside one component,
and never failing open when another component is numeric or malformed). -/
def isNativeDecideStructured (n : Name) : Bool :=
  let cs := nameToStructuredComponents n
  let rec stripRp : Nat → List NameComponent → List NameComponent
    | 0, xs => xs
    | k + 1, xs =>
      let xs' := xs.dropWhile (· == NameComponent.str "_root_")
      let xs'' := match xs' with
        | .str "_private" :: rest =>
          let mods := rest.takeWhile fun | .str _ => true | .num _ => false
          match rest.drop mods.length with
          | .num _ :: user => user
          | _ => xs'
        | _ => xs'
      if xs''.length < xs.length then stripRp k xs'' else xs''
  let u := structuredComponentsToName (stripRp (cs.length + 1) cs)
  u == `Lean.ofReduceBool || u == `Lean.ofReduceNat ||
    (match cs with
     | [] => false
     | _ :: tail => tail.dropLast.contains (NameComponent.str "_native"))

/-- Structured replacement of `forbiddenSourceIdentifier` on declaration names:
a component that is exactly `_unsafe_rec` (never a substring of a flattened
rendering). -/
def hasUnsafeRecComponent (n : Name) : Bool :=
  (nameToStructuredComponents n).contains (NameComponent.str "_unsafe_rec")

/-- Total, injective replacement of `OleanEnvAuditor.modRelPath`: only strict
module names map to a relative path, so `/`, `\`, `..`, embedded dots, NUL and
numeric components can never reach the file system. -/
def safeModRelPath? (m : Name) : Option String :=
  if nameComponentsWellFormed .module m then
    some ("/".intercalate ((nameToStructuredComponents m).filterMap fun
      | .str s => some s
      | .num _ => none))
  else none

end Anneal.DottedNameAxiomAndReplayProto
/-! ## Section 4 (V3): pre-replay safety filter and strict replay with
completeness post-check -/

namespace Anneal.DottedNameAxiomAndReplayProto

open Lean

/-- `some p` when `n` is `p._unsafe_rec`. -/
def companionParent? : Name → Option Name
  | .str p "_unsafe_rec" => some p
  | _ => none

def constantKindTag : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- Equality of the kernel-relevant payload of two stored declarations (kind,
universe parameters, type, body, safety, and the inductive / constructor /
recursor structure). -/
def constantInfoKernelEq (a b : ConstantInfo) : Bool :=
  match a, b with
  | .axiomInfo x, .axiomInfo y =>
    x.name == y.name && x.levelParams == y.levelParams && x.type == y.type &&
      x.isUnsafe == y.isUnsafe
  | .defnInfo x, .defnInfo y =>
    x.name == y.name && x.levelParams == y.levelParams && x.type == y.type &&
      x.value == y.value && x.hints == y.hints && x.safety == y.safety && x.all == y.all
  | .thmInfo x, .thmInfo y =>
    x.name == y.name && x.levelParams == y.levelParams && x.type == y.type &&
      x.value == y.value && x.all == y.all
  | .opaqueInfo x, .opaqueInfo y =>
    x.name == y.name && x.levelParams == y.levelParams && x.type == y.type &&
      x.value == y.value && x.isUnsafe == y.isUnsafe && x.all == y.all
  | .quotInfo x, .quotInfo y =>
    x.name == y.name && x.levelParams == y.levelParams && x.type == y.type &&
      (match x.kind, y.kind with
       | .type, .type | .ctor, .ctor | .lift, .lift | .ind, .ind => true
       | _, _ => false)
  | .inductInfo x, .inductInfo y =>
    x.name == y.name && x.levelParams == y.levelParams && x.type == y.type &&
      x.numParams == y.numParams && x.numIndices == y.numIndices && x.all == y.all &&
      x.ctors == y.ctors && x.numNested == y.numNested && x.isRec == y.isRec &&
      x.isUnsafe == y.isUnsafe && x.isReflexive == y.isReflexive
  | .ctorInfo x, .ctorInfo y => x == y
  | .recInfo x, .recInfo y => x == y
  | _, _ => false

def declUsedConstants (ci : ConstantInfo) : NameSet :=
  match ci with
  | .recInfo rv =>
    rv.rules.foldl (fun s r => s ++ r.rhs.getUsedConstantsAsSet) ci.getUsedConstantsAsSet
  | _ => ci.getUsedConstantsAsSet

/-- Does every constant of a companion `body` (mapping every referenced sibling
companion `q._unsafe_rec` to its parent `q`, except `parent` itself and members
of `parent`'s own mutual block `mutualSiblings`) already occur in the kernel
closure of `parent` through the candidate declarations? A companion is the
parent's own source body with its recursive calls redirected, so it can never
mention a constant or unrelated companion outside its parent's mutual block /
kernel closure. The search is bounded and fails closed. -/
def companionBodyCovered (find? : Name → Option ConstantInfo) (parent : Name)
    (mutualSiblings : List Name) (body : Expr) (fuel : Nat) : Bool := Id.run do
  let mut needed : NameSet := {}
  for c in body.getUsedConstants do
    match companionParent? c with
    | some p =>
      unless p == parent || mutualSiblings.contains p do needed := needed.insert p
    | none => unless c == parent do needed := needed.insert c
  if needed.isEmpty then return true
  let mut visited : NameSet := NameSet.empty.insert parent
  let mut pending : List Name := [parent]
  for _ in [0:fuel] do
    match pending with
    | [] => break
    | cur :: rest =>
      pending := rest
      let some ci := find? cur | continue
      for d in declUsedConstants ci do
        needed := needed.erase d
        unless visited.contains d do
          visited := visited.insert d
          pending := d :: pending
      if needed.isEmpty then return true
  return needed.isEmpty

/-- Shape of a genuine equation-compiler code-generation companion
`p._unsafe_rec` (the provenance-independent part of the production
`genuineCompanion` check): a safe-`partial` definition whose parent is a safe,
total *definition* with the same type and universe parameters, whose body is
closed, recurses only through same-candidate-set `_unsafe_rec` companions of
safe definitions, and mentions no constant or unrelated sibling outside the
parent's mutual block / kernel closure. The companion of a real `partial def`
has an `opaque` parent and is therefore never genuine. -/
def genuineCompanionShape (find? : Name → Option ConstantInfo) (ci : ConstantInfo) :
    Except String Unit := do
  let some parent := companionParent? ci.name | throw "not a companion name"
  if (companionParent? parent).isSome then throw "nested _unsafe_rec companion"
  let .defnInfo v := ci | throw "companion is not a definition"
  unless v.safety == .partial do throw "companion is not a safe partial definition"
  if v.value.hasLooseBVars || v.value.hasFVar || v.value.hasMVar then
    throw "companion body is an open expression"
  let some parentCi := find? parent | throw "companion without parent"
  let .defnInfo pv := parentCi
    | throw "companion parent is not a definition (partial def or forged sibling)"
  unless pv.safety == .safe do throw "companion parent is unsafe/partial"
  unless v.type == pv.type && v.levelParams == pv.levelParams do
    throw "companion type/universe parameters differ from its parent"
  let used := v.value.getUsedConstants
  let mut hasRecCall := false
  for c in used do
    if let some p := companionParent? c then
      hasRecCall := true
      let some sibCi := find? c
        | throw s!"companion references unknown or foreign companion {c}"
      let .defnInfo sv := sibCi
        | throw s!"companion references non-definition companion {c}"
      unless sv.safety == .partial do
        throw s!"companion references non-partial companion {c}"
      let some sibParentCi := find? p
        | throw s!"companion references companion {c} without a candidate parent"
      let .defnInfo spv := sibParentCi
        | throw s!"companion references companion {c} whose parent is not a definition"
      unless spv.safety == .safe do
        throw s!"companion references companion {c} whose parent is unsafe/partial"
  unless hasRecCall do
    throw "companion body is not recursive through a candidate _unsafe_rec companion"
  -- Verify `pv.all` is either empty or a genuine symmetric mutual block of
  -- safe definitions, so a forged `pv.all` cannot smuggle unrelated siblings.
  let validMutual :=
    pv.all.isEmpty ||
      (pv.all.contains parent &&
        pv.all.all fun m =>
          match find? m with
          | some (.defnInfo mv) => mv.safety == .safe && mv.all == pv.all
          | _ => false)
  unless validMutual do
    throw "companion parent mutual block `all` is inconsistent or forged"
  unless companionBodyCovered find? parent pv.all v.value 8192 do
    throw "companion body mentions a constant outside its parent's kernel closure"

/-- Outcome of the hard pre-replay gate. -/
structure PreReplayResult where
  /-- Exactly the declarations that are sent to the kernel. -/
  replayLocals : Std.HashMap Name ConstantInfo := {}
  /-- Verified genuine code-generation companions, tracked apart and never
  replayed. -/
  companions : Array Name := #[]
  /-- Full `ConstantInfo` of each verified companion, kept for post-replay
  kernel type-checking of the companion body. -/
  companionDecls : Array ConstantInfo := #[]
  /-- Later copies of a replayed theorem with the same statement and a different
  proof. -/
  theoremCopies : Array ConstantInfo := #[]
  violations : Array Violation := #[]

def PreReplayResult.reject (r : PreReplayResult) (tag : String) (n : Name) (detail : String) :
    PreReplayResult :=
  { r with violations := r.violations.push { tag, decl := n, detail := s!"{n}: {detail}" } }

/-- Inductive-family closure of one candidate: every member that
`Kernel.Environment.replay` dereferences with `newConstants[n]!` must be present
with the right kind. -/
def inductiveClosureError? (find? : Name → Option ConstantInfo) (ci : ConstantInfo) :
    Option String :=
  match ci with
  | .inductInfo v =>
    if v.all.isEmpty || !v.all.contains v.name then
      some "inductive mutual block is empty or does not contain the inductive itself"
    else if !v.all.all (fun a => match find? a with | some (.inductInfo _) => true | _ => false) then
      some "mutual block member missing from the replay candidates"
    else if !v.ctors.all (fun c => match find? c with
        | some (.ctorInfo cv) => cv.induct == v.name
        | _ => false) then
      some "constructor missing from the replay candidates or owned by another inductive"
    else none
  | .ctorInfo v =>
    match find? v.induct with
    | some (.inductInfo iv) =>
      if iv.ctors.contains v.name then none else some "constructor not listed by its inductive"
    | _ => some "constructor without its inductive among the replay candidates"
  | .recInfo v =>
    if v.all.isEmpty then
      some "recursor has an empty mutual block"
    else if v.all.all (fun a => match find? a with | some (.inductInfo _) => true | _ => false) then none
    else some "recursor without its inductive among the replay candidates"
  | _ => none

/-- Hard pre-replay gate. `Lean.Kernel.Environment.replay` silently skips every
`unsafe` and `partial` constant, so nothing of that kind may enter
`replayLocals`:

* any `ci.isUnsafe || ci.isPartial` candidate is rejected, except a verified
  genuine code-generation companion, which is tracked separately and never
  replayed;
* an `opaque` constant with a partial/unsafe `_unsafe_rec` sibling (a real
  `partial def`) is rejected;
* conflicting duplicates, candidates shadowing a base-environment constant
  (replay silently accepts an unchecked duplicate theorem), and dangling
  inductive-family members are rejected. -/
def preReplaySafeFilter (baseFind? : Name → Option ConstantInfo) (cands : Array ConstantInfo) :
    PreReplayResult := Id.run do
  let mut byName : Std.HashMap Name ConstantInfo := {}
  let mut r : PreReplayResult := {}
  let mut unique : Array ConstantInfo := #[]
  for ci in cands do
    match byName[ci.name]? with
    | some first =>
      -- A lazily realized reserved declaration may be stored by several
      -- modules. An identical copy is the same declaration; a theorem copy with
      -- the same statement but another proof is tracked so that its proof is
      -- kernel-checked too; anything else is a conflict.
      unless constantInfoKernelEq first ci do
        match first, ci with
        | .thmInfo a, .thmInfo b =>
          if a.levelParams == b.levelParams && a.type == b.type then
            r := { r with theoremCopies := r.theoremCopies.push ci }
          else
            r := r.reject "duplicateReplayCandidate" ci.name "conflicting duplicate theorem"
        | _, _ =>
          r := r.reject "duplicateReplayCandidate" ci.name "conflicting duplicate declaration"
    | none =>
      byName := byName.insert ci.name ci
      unique := unique.push ci
  let localFind? (n : Name) : Option ConstantInfo := byName[n]?
  for ci in unique do
    let n := ci.name
    if (baseFind? n).isSome then
      r := r.reject "replayShadowsBase" n "candidate shadows a base-environment constant"
      continue
    if let some err := inductiveClosureError? localFind? ci then
      r := r.reject "danglingInductiveMember" n err
      continue
    match companionParent? n with
    | some _ =>
      match genuineCompanionShape localFind? ci with
      | .ok () =>
        r := { r with companions := r.companions.push n,
                      companionDecls := r.companionDecls.push ci }
      | .error e => r := r.reject "forgedUnsafeRecCompanion" n e
    | none =>
      if ci.isUnsafe then
        r := r.reject "unsafeReplayCandidate" n s!"unsafe {constantKindTag ci}"
      else if ci.isPartial then
        r := r.reject "partialReplayCandidate" n s!"partial {constantKindTag ci}"
      else
        let partialSibling :=
          match ci with
          | .opaqueInfo _ =>
            match localFind? (n.str "_unsafe_rec") <|> baseFind? (n.str "_unsafe_rec") with
            | some sib => sib.isPartial || sib.isUnsafe
            | none => false
          | _ => false
        if partialSibling then
          r := r.reject "partialDefOpaque" n "opaque with a partial/unsafe _unsafe_rec sibling"
        else
          r := { r with replayLocals := r.replayLocals.insert n ci }
  return r

/-- What a caller of the bare `Lean.Kernel.Environment.replay` observes
(BEFORE). -/
structure NaiveReplayObservation where
  accepted : Bool
  /-- Candidates absent from the replayed environment although `replay` returned
  `.ok`. -/
  silentlyDropped : List Name
  /-- Candidates present in the replayed environment with a different kernel
  payload (the stored declaration was never compared with what the kernel
  generated or already had). -/
  silentlyMismatched : List Name
  error : String

def sortedNames (ns : List Name) : List Name :=
  (ns.toArray.qsort (fun a b => a.toString < b.toString)).toList

def naiveReplayObservation (base : Kernel.Environment) (cands : Array ConstantInfo) :
    IO NaiveReplayObservation := do
  let locals := cands.foldl (fun (m : Std.HashMap Name ConstantInfo) c => m.insert c.name c) {}
  match ← (base.replay locals).toBaseIO with
  | .ok env' =>
    let dropped := (cands.toList.map (·.name)).filter fun n => (env'.find? n).isNone
    let mismatched := cands.toList.filterMap fun c =>
      match env'.find? c.name with
      | some stored => if constantInfoKernelEq c stored then none else some c.name
      | none => none
    return { accepted := true, silentlyDropped := sortedNames dropped,
             silentlyMismatched := sortedNames mismatched, error := "" }
  | .error e =>
    return { accepted := false, silentlyDropped := [], silentlyMismatched := [],
             error := toString e }

/-- Model of the production insertion rule
(`unless isCompanion do replayLocals := … insert`): every non-companion
candidate, including `unsafe`/`partial` ones, enters `replayLocals`. -/
def productionStyleReplayLocals (cands : Array ConstantInfo) (isCompanion : Name → Bool) :
    Std.HashMap Name ConstantInfo :=
  cands.foldl (fun (m : Std.HashMap Name ConstantInfo) c =>
    if isCompanion c.name then m else m.insert c.name c) {}

structure StrictReplayReport where
  ok : Bool
  /-- Declarations sent to the kernel and verified present and identical
  afterwards. -/
  replayed : Nat
  companions : Nat
  violations : Array Violation

def StrictReplayReport.tags (r : StrictReplayReport) : List String := violationTags r.violations

/-- Strict replay: hard pre-replay gate, kernel replay of exactly
`replayLocals`, then a completeness post-check that every replayed name is
present in the replayed kernel environment with an identical kernel payload, and
that no companion entered it. A silent skip is therefore a reported violation
instead of a success. -/
def strictReplayWithPostCheck (base : Kernel.Environment) (cands : Array ConstantInfo) :
    IO StrictReplayReport := do
  let pre := preReplaySafeFilter (fun n => base.find? n) cands
  unless pre.violations.isEmpty do
    return { ok := false, replayed := 0, companions := pre.companions.size,
             violations := pre.violations }
  match ← (base.replay pre.replayLocals).toBaseIO with
  | .error e =>
    return { ok := false, replayed := 0, companions := pre.companions.size,
             violations := #[{ tag := "kernelReplayFailed", decl := .anonymous,
                               detail := toString e }] }
  | .ok env' =>
    let mut vs : Array Violation := #[]
    for (n, ci) in pre.replayLocals.toList do
      match env'.find? n with
      | none =>
        vs := vs.push { tag := "replaySilentlyDropped", decl := n,
                        detail := s!"{n}: absent from the replayed kernel environment" }
      | some stored =>
        unless constantInfoKernelEq ci stored do
          vs := vs.push { tag := "replayedConstantDiffers", decl := n,
                          detail := s!"{n}: replayed declaration differs from the candidate" }
    for c in pre.companions do
      if (env'.find? c).isSome then
        vs := vs.push { tag := "companionEnteredKernel", decl := c,
                        detail := s!"{c}: companion present in the replayed environment" }
    -- Kernel-check every genuine companion body in a scratch copy of `env'`
    -- where companion signatures are assumed as safe axioms, rejecting
    -- ill-typed bodies and undeclared universe parameters.
    if !pre.companionDecls.isEmpty then
      let mut scratch := env'
      let mut sigOk := true
      for comp in pre.companionDecls do
        match scratch.addDecl {} (.axiomDecl {
          name := comp.name
          levelParams := comp.levelParams
          type := comp.type
          isUnsafe := false
        }) with
        | .ok s' => scratch := s'
        | .error _ =>
          sigOk := false
          vs := vs.push { tag := "forgedUnsafeRecCompanion", decl := comp.name,
                          detail := s!"{comp.name}: kernel rejected companion signature" }
      if sigOk then
        let mut compIdx : Nat := 0
        for comp in pre.companionDecls do
          let bodyOk : Bool :=
            match comp with
            | .defnInfo cv =>
              let fresh? : Option Name := Id.run do
                for k in [0:pre.companionDecls.size + 64] do
                  let cand := Name.str comp.name s!"_proto_comp_check_{compIdx}_{k}"
                  if (scratch.find? cand).isNone then return some cand
                return none
              match fresh? with
              | some freshName =>
                (scratch.addDecl {} (.defnDecl {
                  name := freshName
                  levelParams := cv.levelParams
                  type := cv.type
                  value := cv.value
                  hints := .opaque
                  safety := .safe
                })).isOk
              | none => false
            | _ => false
          compIdx := compIdx + 1
          unless bodyOk do
            vs := vs.push {
              tag := "forgedUnsafeRecCompanion", decl := comp.name,
              detail := s!"{comp.name}: kernel rejected companion body or universe params" }
    let mut copyIdx : Nat := 0
    for copy in pre.theoremCopies do
      let checked : Bool :=
        match copy with
        | .thmInfo tv =>
          -- Pick a fresh name and check the full `Declaration.thmDecl`
          -- through the real Lean kernel (`addDecl`), enforcing `levelParams`,
          -- closedness, `isProp`, and proof typing (unlike bare `Kernel.check`,
          -- which skips `levelParams` validation).
          let fresh? : Option Name := Id.run do
            for k in [0:pre.theoremCopies.size + 64] do
              let cand := Name.str copy.name s!"_proto_copy_check_{copyIdx}_{k}"
              if (env'.find? cand).isNone then return some cand
            return none
          match fresh? with
          | some freshName =>
            (env'.addDecl {} (.thmDecl {
              name := freshName
              levelParams := tv.levelParams
              type := tv.type
              value := tv.value
            })).isOk
          | none => false
        | _ => false
      copyIdx := copyIdx + 1
      unless checked do
        vs := vs.push { tag := "theoremCopyProofRejected", decl := copy.name,
                        detail := s!"{copy.name}: kernel rejected the proof of a theorem copy" }
    return { ok := vs.isEmpty, replayed := pre.replayLocals.size,
             companions := pre.companions.size, violations := vs }

end Anneal.DottedNameAxiomAndReplayProto
/-! ## Section 5 (V4): `_root_` / `_private` normalization, reserved roots,
forbidden references -/

namespace Anneal.DottedNameAxiomAndReplayProto

open Lean

def rootNameComponent : NameComponent := .str "_root_"

def privateNameComponent : NameComponent := .str "_private"

def dropLeadingRootComponents (cs : List NameComponent) : List NameComponent :=
  cs.dropWhile (· == rootNameComponent)

/-- Drop one leading `_private.<module…>.<idx>` prefix (any index, any module
spelling). -/
def dropOnePrivateComponents (cs : List NameComponent) : List NameComponent :=
  match cs with
  | .str "_private" :: rest =>
    let mods := rest.takeWhile fun
      | .str _ => true
      | .num _ => false
    match rest.drop mods.length with
    | .num _ :: user => user
    | _ => cs
  | _ => cs

/-- Iterate root / private stripping to a fixpoint. Every productive step
shortens the list, so `length + 1` units of fuel always reach the fixpoint. -/
def stripRootAndPrivateComponents : Nat → List NameComponent → List NameComponent
  | 0, cs => cs
  | fuel + 1, cs =>
    let s := dropOnePrivateComponents (dropLeadingRootComponents cs)
    if s.length < cs.length then stripRootAndPrivateComponents fuel s else s

/-- The user-level name of `n`: all leading `_root_` components and
`_private.<module>.<idx>` prefixes removed, in any interleaving and at any
depth. -/
def stripRootAndPrivatePrefixes (n : Name) : Name :=
  let cs := nameToStructuredComponents n
  structuredComponentsToName (stripRootAndPrivateComponents (cs.length + 1) cs)

/-- A normalized name is malformed when it is empty or still carries a `_root_`
or `_private` component (an embedded `_root_`, or a `_private` header without
its numeric index). -/
def hasMalformedRootOrPrivate (u : Name) : Bool :=
  let cs := nameToStructuredComponents u
  cs.isEmpty || cs.contains rootNameComponent || cs.contains privateNameComponent

/-- Target verification / refutation roots that repository and foreign-role
modules may not declare, open, or alias under. -/
def reservedTargetRoots : List String :=
  ["Proof", "IncorrectnessCheck", "IncorrectnessExpected", "Spec", "Specs", "Expected",
   "Captured", "SpecPreflight", "TrustedBoundary"]

/-- Reserved roots that a module of the same root may itself declare under. -/
def ownableTargetRoots : List String := ["Proof", "Spec", "Specs"]

/-- Roots owned by the pinned toolchain. -/
def toolchainDeclRoots : List String := ["Lean", "Init", "Std", "Lake"]

def normalizedRoot? (n : Name) : Option String :=
  match nameToStructuredComponents (stripRootAndPrivatePrefixes n) with
  | .str r :: _ => some r
  | _ => none

/-- Does the user-level name of `n` live under a reserved target root? -/
def isReservedTargetRoot (n : Name) : Bool :=
  match normalizedRoot? n with
  | some r => reservedTargetRoots.contains r
  | none => false

/-- Audit role of a module, decided structurally from its root component. -/
inductive ModuleRole where
  | trusted
  | theory
  | target
  deriving DecidableEq, Repr

def moduleRootString (m : Name) : String :=
  match nameToStructuredComponents m with
  | .str r :: _ => r
  | _ => ""

def moduleRoleOf (m : Name) : ModuleRole :=
  if hasRootComponent "Trusted" m then .trusted
  else if hasRootComponent "Anneal" m then .theory
  else .target

structure V4Policy where
  moduleName : Name
  role : ModuleRole

def V4Policy.ofModule (m : Name) : V4Policy := { moduleName := m, role := moduleRoleOf m }

/-- Why may this module not declare (or enter a namespace called) `full`?
Repository theory modules extend `Trusted` namespaces with dot-notation helpers,
so only target-role modules are barred from the `Trusted` root; `realizedHelper`
marks a lazily realized reserved declaration (`f.eq_1`, `f.match_1.splitter`, …)
of an existing `Trusted` declaration, which Lean stores in whichever module
first needs it. -/
def declaredNameViolation? (pol : V4Policy) (full : Name) (realizedHelper : Bool := false) :
    Option (String × String) :=
  let u := stripRootAndPrivatePrefixes full
  if hasMalformedRootOrPrivate u then
    some ("malformedRootOrPrivate", s!"malformed _root_/_private name {full}")
  else
    match nameToStructuredComponents u with
    | .str r :: _ =>
      if toolchainDeclRoots.contains r then
        some ("reservedRootSquat", s!"{u} squats the toolchain root {r}")
      else if reservedTargetRoots.contains r then
        if ownableTargetRoots.contains r && moduleRootString pol.moduleName == r then none
        else some ("reservedRootSquat", s!"{u} squats the reserved target root {r}")
      else if r == "Trusted" && pol.role == .target && !realizedHelper then
        some ("reservedRootSquat", s!"{u} is declared under Trusted by a target-role module")
      else none
    | _ => some ("malformedRootOrPrivate", s!"{full} has a numeric root component")

/-- Pure-signature debug, pointer-identity / reference-count inspection,
dynamic-library loading, file-embedding, and unsafe/kernel-escape identifiers
(`Init.Util`, `Init.Prelude`, and friends). -/
def forbiddenPureOrUtilIdents : List Name := [
  `dbgTrace, `dbgTraceVal, `dbgTraceIfShared, `dbgStackTrace, `dbgStackTraceIf, `dbgSleep,
  `lean_dbg_trace, `lean_dbg_trace_if_shared, `lean_dbg_stack_trace, `lean_dbg_sleep,
  `withPtrAddr, `withPtrEq, `withPtrEqDecEq, `ptrAddrUnsafe, `withPtrAddrUnsafe,
  `withPtrEqUnsafe, `ptrEq, `ptrEqList, `isExclusiveUnsafe, `lean_ptr_addr,
  `lean_is_exclusive_obj, `loadDynlib, `loadPlugin, `lean_load_dynlib, `lean_load_plugin,
  `lean_dynlib_load, `lean_dynlib_get, `lean_dynlib_symbol_run_as_init, `includeStr,
  `unsafeCast, `lcProof, `lcUnreachable, Name.str .anonymous ("sor" ++ "ryAx"),
  `Lean.ofReduceBool, `Lean.ofReduceNat]

/-- Does `n` (ignoring `_root_` / `_private` prefixes) name a forbidden pure /
`Init.Util` identifier? -/
def isForbiddenPureOrUtilIdent (n : Name) : Bool :=
  forbiddenPureOrUtilIdents.contains (stripRootAndPrivatePrefixes n)

/-- Does `n` (ignoring `_root_` / `_private` prefixes) name `autoParam` or
`optParam`? -/
def isAutoOrOptParamIdent (n : Name) : Bool :=
  let u := stripRootAndPrivatePrefixes n
  u == `autoParam || u == `optParam

def forbiddenRepoPanicIdentifiers : List Name := [
  `panic, `panicCore, `panicWithPos, `panicWithPosWithDecl, `outOfBounds, `mkPanicMessage,
  `mkPanicMessageWithDecl, `String.Pos.sliceOrPanic, `String.Slice.Pos.sliceOrPanic]

/-- Any string component containing `!` (`head!`, `get!`, `getElem!`,
`get!Internal`, …). -/
def hasBangComponent (n : Name) : Bool :=
  (nameToStructuredComponents n).any fun
    | .str s => s.toList.contains '!'
    | .num _ => false

/-- Does `n` (ignoring `_root_` / `_private` prefixes) name a runtime panic
primitive, a `sliceOrPanic` helper, or a `!`-suffixed panicking helper? -/
def isForbiddenRepoPanicRef (n : Name) : Bool :=
  let u := stripRootAndPrivatePrefixes n
  forbiddenRepoPanicIdentifiers.contains u || hasBangComponent u ||
    (nameToStructuredComponents u).contains (NameComponent.str "sliceOrPanic")

/-- Identifiers admitted in a record-field, projection, dotted-constructor, or
constructor / field declaration slot, where they can never resolve to the
root-level primitive. -/
def fieldOrCtorSlotAdmitted : List Name := [`panic, `outOfBounds]

/-- Pure `Init.*`-declared `Lean.*` loop / order declarations that repository
proofs may name in surface syntax. -/
def allowedRepoSurfaceLeanDecls : List Name := [
  `Lean.Loop, `Lean.Loop.mk, `Lean.Loop.forIn_eq_of_monadTail, `Lean.Order.MonadTail,
  `Lean.Order.instCCPOPi, `Lean.Order.FlatOrder.instCCPO, `Lean.Order.FlatOrder.rel.refl]

/-- The pure order-theory namespace of `Init.Internal.Order`
(`Lean.Order.PartialOrder`, `Lean.Order.monotone`, …), which the repository
theory names in instance binders. -/
def allowedTheorySurfaceLeanPrefixes : List Name := [`Lean.Order]

def isAllowedSurfaceLean (u : Name) : Bool :=
  allowedRepoSurfaceLeanDecls.contains u ||
    allowedTheorySurfaceLeanPrefixes.any fun p => p.isPrefixOf u && p != u

/-- Root namespaces exposing I/O, system, task/concurrency, dynamic-library, or
build-system APIs that pure repository and target modules may never reference.
-/
def forbiddenEffectfulRoots : List String := [
  "Lake", "IO", "BaseIO", "EIO", "EST", "ST", "Task", "System", "Dynlib"]

/-- Namespace-level check on normalized components: `Lean` (outside the allowed
surface declarations when `allowSurfaceLean`), effectful roots (`Lake`, `IO`,
`BaseIO`, `EIO`, `EST`, `ST`, `Task`, `System`, `Dynlib`), `Init.System` /
`Init.Meta`, `Std.Async` / `Std.Http` / `Std.Internal`, and `Internal.UV`. -/
def forbiddenNamespaceComponents (allowSurfaceLean : Bool) (u : Name) (cs : List NameComponent) :
    Bool :=
  match cs with
  | .str r :: rest =>
    forbiddenEffectfulRoots.contains r ||
    (r == "Lean" && !(allowSurfaceLean && isAllowedSurfaceLean u)) ||
    (r == "Init" &&
      (match rest with
       | .str s :: _ => s == "System" || s == "Meta"
       | _ => false)) ||
    (r == "Std" &&
      (match rest with
       | .str s :: _ => s == "Async" || s == "Http" || s == "Internal"
       | _ => false)) ||
    (r == "Internal" &&
      (match rest with
       | .str s :: _ => s == "UV"
       | _ => false))
  | _ => false

/-- Namespace-level forbidden reference (see `forbiddenNamespaceComponents`). -/
def isForbiddenNamespaceRef (allowSurfaceLean : Bool) (n : Name) : Bool :=
  let u := stripRootAndPrivatePrefixes n
  forbiddenNamespaceComponents allowSurfaceLean u (nameToStructuredComponents u)

/-- Term, `do`, tactic, command, and attribute syntax kinds with elaboration-
or run-time side effects (file embedding, debug tracing, panics, internal `%`
elaborator macros, reflection, incomplete-proof escapes, unsafe/partial/meta
modifiers, FFI attributes). -/
def forbiddenTermKinds : List Name := [
  `Lean.includeStr, `Lean.byElab,
  `Lean.Parser.Term.defaultOrOfNonempty, `Lean.Parser.Term.valueOf,
  `Lean.Parser.Term.letMVar, `Lean.Parser.Term.waitIfTypeMVar,
  `Lean.Parser.Term.waitIfTypeContainsMVar, `Lean.Parser.Term.waitIfContainsMVar,
  `Lean.Parser.Term.waitForExpectedType, `Lean.Parser.Term.clear,
  `Lean.Parser.Term.noErrorIfUnused, `Lean.Parser.Term.typeOf,
  `Lean.Parser.Term.ensureTypeOf, `Lean.Parser.Term.ensureExpectedType,
  `Lean.Parser.Term.noImplicitLambda, `Lean.Parser.Term.structInstDefault,
  `Lean.Parser.Term.forInMacro, `Lean.Parser.Term.forInMacro',
  `Lean.Parser.Term.declName, `Lean.Parser.Term.withDeclName,
  `Lean.Parser.Term.matchExpr, `Lean.Parser.Term.letExpr,
  `Lean.Parser.Term.doMatchExpr, `Lean.Parser.Term.doLetExpr,
  `Lean.Parser.Term.doLetMetaExpr,
  `Lean.Parser.Term.dbgTrace, `Lean.Parser.Term.idbg,
  `Lean.Parser.Term.doDbgTrace, `Lean.Parser.Term.doIdbg,
  `Lean.Parser.Tactic.dbgTrace, `termPrintln!__,
  `Lean.Parser.Term.panic, `Lean.Parser.Term.unreachable,
  `Lean.Parser.Term.assert, `Lean.Parser.Term.debugAssert,
  `Lean.Parser.Term.doAssert, `Lean.Parser.Term.doAssertion,
  `Lean.Parser.Term.doDebugAssert,
  `«term__[_]_!»,
  Name.str `Lean.Parser.Term ("sor" ++ "ry"),
  `Lean.Parser.Tactic.tacticSorry, `Lean.Parser.Tactic.tacticAdmit,
  `Lean.Parser.Term.unsafe, `Lean.Parser.Tactic.runTac, `Lean.Parser.Tactic.nativeDecide,
  `Lean.Parser.Command.unsafe, `Lean.Parser.Command.partial, `Lean.Parser.Command.meta,
  `Lean.Parser.Attr.extern, `Lean.Parser.Attr.export,
  -- Commands that run arbitrary code while the file is elaborated.
  `Lean.Parser.Command.eval, `Lean.Parser.Command.evalBang, `Lean.runCmd, `Lean.runElab,
  `Lean.runMeta, `Lean.Parser.Command.initialize, `Lean.Parser.Command.elab,
  `Lean.Parser.Command.elab_rules, `Lean.Parser.Command.exit,
  -- Syntax-extension, macro, simproc, option/attribute registration, and
  -- external-solver tactics (`bv_decide`).
  `Lean.Parser.Command.macro, `Lean.Parser.Command.macro_rules,
  `Lean.Parser.Command.syntax, `Lean.Parser.Command.syntaxCat, `Lean.Parser.Attr.macro,
  `Lean.Parser.«command__Simproc__[_]_(_):=_»,
  `Lean.Parser.«command__Dsimproc__[_]_(_):=_»,
  `Lean.Parser.«command_Simproc_decl_(_):=_»,
  `Lean.Parser.«command_Dsimproc_decl_(_):=_»,
  `Lean.Parser.«command__Builtin_simproc__[_]_(_):=_»,
  `Lean.Parser.«command__Builtin_dsimproc__[_]_(_):=_»,
  `Lean.Meta.Simp._root_.Lean.Parser.Command.registerSimpAttr,
  `Lean.Option.registerOption,
  `Lean.Linter.«command_Register_linter_set_:=_»,
  `Lean.Elab.ConfigEval.declareCommandConfig,
  `Lean.Parser.Tactic.bvDecide]

/-- Simple attribute names that override compiled execution, install
elaborator / macro / simproc / pretty-printer hooks, or invoke FFI /
initialization outside kernel checking. -/
def forbiddenSimpleAttrNames : List Name := [
  `implemented_by, `extern, `init, `builtin_init, `csimp, `cpass, `export,
  `term_elab, `command_elab, `tactic, `macro, `simproc, `dsimproc,
  `builtin_simproc, `builtin_dsimproc, `builtin_term_elab,
  `builtin_command_elab, `builtin_tactic, `builtin_macro,
  `delab, `app_unexpander, `formatter, `parenthesizer, `widget_module]

/-- Pure deriving classes admitted in `deriving` clauses (mirroring
`TrustedBoundary.allowedDerivingClasses`); arbitrary deriving handlers run
`CommandElabM` code and `TypeName` uses unsafe dynamic type tags. -/
def allowedDerivingClasses : List Name := [
  `DecidableEq, `BEq, `Repr, `Inhabited, `Ord, `Hashable, `ToString, `Nonempty]

/-- Kinds additionally forbidden in target-role (workspace) modules: a
`:= by tac` binder injects an `autoParam` tactic that elaborates in every
caller. -/
def forbiddenTargetOnlyKinds : List Name := [`Lean.Parser.Term.binderTactic]

/-- Evaluation / reduction commands forbidden in target and trusted modules
(admitted in theory modules where unit-test files use `#guard`). -/
def forbiddenNonTheoryKinds : List Name := [
  `Lean.Parser.Command.guardCmd, `Lean.reduceCmd]

def isForbiddenTermKind (role : ModuleRole) (k : SyntaxNodeKind) : Bool :=
  forbiddenTermKinds.contains k ||
    (role == .target && forbiddenTargetOnlyKinds.contains k) ||
    (role != .theory && forbiddenNonTheoryKinds.contains k)

/-- Imported modules exposing metaprogramming, I/O, async, or umbrella surfaces.
-/
def isForbiddenImport (m : Name) : Bool :=
  match nameToStructuredComponents m with
  | [.str "Std"] => true
  | .str "Lean" :: _ => true
  | .str "Lake" :: _ => true
  | .str "Init" :: .str "System" :: _ => true
  | .str "Init" :: .str "Meta" :: _ => true
  | .str "Std" :: .str "Internal" :: _ => true
  | .str "Std" :: .str "Async" :: _ => true
  | .str "Std" :: .str "Http" :: _ => true
  | _ => false

/-! ### Source-level validator (`validateSourceSyntaxV4`) -/

/-- Lexical scope tracked across commands. `header` is `none` for the file root,
`some ""` for an anonymous `section`, and `some seg` for one component of a
named `namespace` or `section`; `isNamespace` distinguishes `namespace` frames
from `section` frames so a multi-segment `end` cannot cross their boundary. -/
structure V4Scope where
  currNamespace : Name := .anonymous
  /-- Enclosing or opened namespaces under a root that can make a relative
  identifier resolve into a forbidden namespace (`Std`, `Lean`, `Lake`). Only
  these are tracked: an identifier resolved under any other namespace keeps that
  namespace's benign root, so it can never become a forbidden reference, and the
  tracked list stays linear in the number of `open` commands. -/
  sensitiveNamespaces : List Name := []
  /-- Every namespace opened in this scope (any root), and every
  `open ns (x)` / `open ns renaming x → y` alias, used only to resolve
  `attribute [...]` targets, which are checked against the environment. -/
  openedNamespaces : List Name := []
  openedAliases : List (Name × Name) := []
  header : Option String := none
  isNamespace : Bool := false
  deriving Inhabited

inductive IdentSlot where
  | reference
  | fieldOrCtor
  deriving DecidableEq

/-- A tagged rejection. -/
abbrev V4Result := Except (String × String)

def v4Fail (tag detail : String) : V4Result α := throw (tag, detail)

/-- Structural validity of a source identifier: string components only, clean
content, `_root_` only as leading components, never `_private`. -/
def sourceIdentViolation? (id : Name) : Option String :=
  let cs := nameToStructuredComponents id
  let user := dropLeadingRootComponents cs
  if cs.isEmpty then some "anonymous identifier"
  else if user.isEmpty then some "bare _root_ identifier"
  else if !allStrComponents segmentContentOk user then
    some "identifier component is numeric, empty, or contains a separator/escape/control character"
  else if user.contains rootNameComponent then some "embedded _root_ component"
  else if user.contains privateNameComponent then some "_private component in a source identifier"
  else none

/-- All non-anonymous prefixes of `n`, longest first. -/
def namespacePrefixes : Name → List Name
  | .anonymous => []
  | n@(.str p _) => n :: namespacePrefixes p
  | n@(.num p _) => n :: namespacePrefixes p

def isSensitiveNamespace (ns : Name) : Bool :=
  match nameToStructuredComponents ns with
  | .str r :: _ =>
    r == "Std" || r == "Lean" || r == "Init" || r == "Internal" ||
      forbiddenEffectfulRoots.contains r
  | _ => false

/-- Every namespace or constant an identifier may resolve to: itself, and itself
under each enclosing namespace prefix and each sensitive namespace in scope
(`_root_`-qualified identifiers are absolute). -/
def candidateNames (scope : V4Scope) (id : Name) : List Name :=
  let cs := nameToStructuredComponents id
  let user := dropLeadingRootComponents cs
  let u := structuredComponentsToName user
  if user.length < cs.length then [u]
  else u :: ((namespacePrefixes scope.currNamespace ++ scope.sensitiveNamespaces).map (· ++ u))

/-- Reference checks on an already normalized user-level name `u` with
components `cs`. -/
def normalizedRefViolation? (allowSurfaceLean : Bool) (slot : IdentSlot) (u : Name)
    (cs : List NameComponent) : Option (String × String) :=
  if forbiddenPureOrUtilIdents.contains u then
    some ("forbiddenPureOrUtilIdent", s!"forbidden pure/Init.Util identifier {u}")
  else if u == `autoParam || u == `optParam then
    some ("autoParamInjection", s!"explicit {u} reference")
  else if (forbiddenRepoPanicIdentifiers.contains u ||
      cs.any (fun
        | .str s => s.contains '!' || s == "sliceOrPanic"
        | .num _ => false)) &&
      !(slot == .fieldOrCtor && fieldOrCtorSlotAdmitted.contains u) then
    some ("forbiddenPanicRef", s!"runtime panic primitive or '!' helper {u}")
  else if forbiddenNamespaceComponents allowSurfaceLean u cs then
    some ("forbiddenNamespaceRef", s!"reference into a forbidden namespace: {u}")
  else none

def referenceViolation? (pol : V4Policy) (slot : IdentSlot) (c : Name) : Option (String × String) :=
  let u := stripRootAndPrivatePrefixes c
  normalizedRefViolation? (pol.role == .theory) slot u (nameToStructuredComponents u)

/-- One source identifier in reference position: structural validity, then the
reference checks on the identifier itself and (for non-field references) on its
resolution under every sensitive enclosing / opened namespace. -/
def checkIdentRef (pol : V4Policy) (scope : V4Scope) (slot : IdentSlot) (id : Name) :
    V4Result Unit := do
  if let some e := sourceIdentViolation? id then v4Fail "malformedIdentifier" s!"{e}: {id}"
  let cs := nameToStructuredComponents id
  let user := dropLeadingRootComponents cs
  let u := if user.length < cs.length then structuredComponentsToName user else id
  let allowLean := pol.role == .theory
  if let some (tag, detail) := normalizedRefViolation? allowLean slot u user then v4Fail tag detail
  unless user.length < cs.length || slot == .fieldOrCtor do
    for ns in scope.sensitiveNamespaces do
      let full := ns ++ u
      if forbiddenNamespaceComponents allowLean full (nameToStructuredComponents ns ++ user) then
        v4Fail "forbiddenNamespaceRef" s!"reference into a forbidden namespace: {full}"

/-- The name declared by a `let rec` / `where` declaration (`letRecDecl` →
`letDecl` → `letIdDecl` / `letEqnsDecl` → identifier), found by a fuel-bounded
descent along declaration children. -/
def letRecDeclIdent? : Nat → Syntax → Option Name
  | 0, _ => none
  | fuel + 1, stx =>
    match stx with
    | .ident _ _ v _ => some v
    | .node _ k args =>
      if k == `Lean.Parser.Term.letRecDecl then
        args.toList.findSome? fun c =>
          if c.getKind == `Lean.Parser.Term.letDecl then letRecDeclIdent? fuel c else none
      else if k == `Lean.Parser.Term.letDecl || k == `Lean.Parser.Term.letIdDecl ||
          k == `Lean.Parser.Term.letEqnsDecl || k == `Lean.Parser.Term.letId ||
          k == nullKind then
        args.toList.findSome? (letRecDeclIdent? fuel)
      else none
    | _ => none

/-- A declared name: structurally valid, not a panicking `!` helper, and not
squatting a root. -/
def checkDeclaredIdent (pol : V4Policy) (scope : V4Scope) (id : Name) : V4Result Unit := do
  if let some e := sourceIdentViolation? id then v4Fail "malformedIdentifier" s!"{e}: {id}"
  let cs := nameToStructuredComponents id
  let user := dropLeadingRootComponents cs
  let u := structuredComponentsToName user
  let full := if user.length < cs.length then u else scope.currNamespace ++ u
  if hasBangComponent full then v4Fail "forbiddenPanicRef" s!"declaration of a '!' helper {full}"
  if isForbiddenPureOrUtilIdent full || isAutoOrOptParamIdent full ||
      forbiddenRepoPanicIdentifiers.contains full then
    v4Fail "forbiddenPureOrUtilIdent" s!"declaration shadows a forbidden root identifier {full}"
  if let some (tag, detail) := declaredNameViolation? pol full then v4Fail tag detail

def syntaxIdents (stx : Syntax) : List Name :=
  stx.getArgs.toList.filterMap fun
    | .ident _ _ v _ => some v
    | _ => none

/-- Parsed parts of an `open` declaration body. -/
structure OpenDeclParts where
  namespaces : List Name := []
  fromItems : List Name := []
  toItems : List Name := []
  hiddenItems : List Name := []

/-- Namespace identifiers, opened / renamed item identifiers, alias targets,
and hidden identifiers of an `open` declaration body. -/
def openDeclParts (body : Syntax) : OpenDeclParts :=
  let k := body.getKind
  if k == `Lean.Parser.Command.openSimple then { namespaces := syntaxIdents body[0] }
  else if k == `Lean.Parser.Command.openScoped then { namespaces := syntaxIdents body[1] }
  else if k == `Lean.Parser.Command.openOnly then
    { namespaces := [body[0].getId], fromItems := syntaxIdents body[2] }
  else if k == `Lean.Parser.Command.openHiding then
    { namespaces := [body[0].getId], hiddenItems := syntaxIdents body[2] }
  else if k == `Lean.Parser.Command.openRenaming then
    let items := body[2].getArgs.toList.filter fun item =>
      item.getKind == `Lean.Parser.Command.openRenamingItem && item.getArgs.size ≥ 3
    { namespaces := [body[0].getId]
      fromItems := items.map fun item => item[0].getId
      toItems := items.map fun item => item[2].getId }
  else {}

def openNamespaceViolation? (pol : V4Policy) (c : Name) : Option (String × String) :=
  if isForbiddenNamespaceRef false c then
    some ("forbiddenNamespaceRef", s!"open of a forbidden namespace {c}")
  else
    match normalizedRoot? c with
    | some r =>
      if reservedTargetRoots.contains r && moduleRootString pol.moduleName != r then
        some ("reservedRootSquat", s!"open of the reserved target root {r} ({c})")
      else none
    | none => some ("malformedIdentifier", s!"open of a malformed namespace {c}")

/-- Validate an `open` declaration body (shared by command-level `open`,
term-level `open ... in`, and tactic-level `open ... in`): every namespace
candidate, every opened / renamed source item, every `renaming ... → toId`
target alias, and every `hiding` identifier is validated. -/
def validateOpenDeclBody (pol : V4Policy) (scope : V4Scope) (body : Syntax) : V4Result Unit := do
  let known := [`Lean.Parser.Command.openSimple, `Lean.Parser.Command.openScoped,
    `Lean.Parser.Command.openOnly, `Lean.Parser.Command.openHiding,
    `Lean.Parser.Command.openRenaming]
  unless known.contains body.getKind do
    v4Fail "unsupportedOpenShape" s!"unsupported open form {body.getKind}"
  let parts := openDeclParts body
  if parts.namespaces.isEmpty then v4Fail "unsupportedOpenShape" "open without a namespace"
  for ns in parts.namespaces do
    if let some e := sourceIdentViolation? ns then v4Fail "malformedIdentifier" s!"{e}: {ns}"
    for c in candidateNames scope ns do
      if let some (tag, detail) := openNamespaceViolation? pol c then v4Fail tag detail
      for item in parts.fromItems do
        if let some e := sourceIdentViolation? item then
          v4Fail "malformedIdentifier" s!"{e}: {item}"
        if let some (tag, detail) := referenceViolation? pol .reference (c ++ item) then
          v4Fail tag detail
        if let some (tag, detail) := referenceViolation? pol .reference item then
          v4Fail tag detail
  for toId in parts.toItems do
    if let some e := sourceIdentViolation? toId then
      v4Fail "malformedIdentifier" s!"{e}: {toId}"
    let cs := nameToStructuredComponents toId
    let user := dropLeadingRootComponents cs
    let u := structuredComponentsToName user
    if hasBangComponent u || isForbiddenRepoPanicRef u then
      v4Fail "forbiddenPanicRef" s!"open renaming target is a panic/'!' identifier {toId}"
    if isForbiddenPureOrUtilIdent u || isAutoOrOptParamIdent u then
      v4Fail "forbiddenPureOrUtilIdent" s!"open renaming target shadows a forbidden identifier {toId}"
    if isForbiddenNamespaceRef false u then
      v4Fail "forbiddenNamespaceRef" s!"open renaming target enters a forbidden namespace {toId}"
    let full := if user.length < cs.length then u else scope.currNamespace ++ u
    if let some (tag, detail) := declaredNameViolation? pol full then
      v4Fail tag s!"open renaming target: {detail}"
  for hid in parts.hiddenItems do
    if let some e := sourceIdentViolation? hid then
      v4Fail "malformedIdentifier" s!"{e}: {hid}"

/-- Command-level `open` in all its forms. -/
def validateOpenCommand (pol : V4Policy) (scope : V4Scope) (stx : Syntax) : V4Result Unit := do
  unless stx.getArgs.size == 2 do v4Fail "unsupportedOpenShape" "unsupported open shape"
  validateOpenDeclBody pol scope stx[1]

/-- Why may this module not create the export alias `aliasName` for a
declaration of `targetNs`? -/
def aliasNameViolation? (pol : V4Policy) (aliasName : Name) (targetRootsTrusted : Bool) :
    Option String :=
  let u := stripRootAndPrivatePrefixes aliasName
  if hasMalformedRootOrPrivate u then some s!"malformed alias name {aliasName}"
  else
    match nameToStructuredComponents u with
    | .str r :: _ =>
      if toolchainDeclRoots.contains r then some s!"alias {u} under the toolchain root {r}"
      else if reservedTargetRoots.contains r then
        some s!"alias {u} under the reserved target root {r}"
      else if r == "Trusted" && !(pol.role == .trusted && targetRootsTrusted) then
        some s!"alias {u} under Trusted for a non-Trusted module or non-Trusted target"
      else none
    | _ => some s!"alias {aliasName} has a numeric root component"

/-- `export ns (id …)`: the source namespace, every resolved `ns ++ id` target
(including unsafe / partial / unapproved-axiom lookup in `envFind?`), and every
created `currNs ++ id` alias are validated; aliases can never land under a
reserved or toolchain root. -/
def validateExportCommand (pol : V4Policy) (scope : V4Scope) (stx : Syntax)
    (envFind? : Name → Option ConstantInfo := fun _ => none) : V4Result Unit := do
  unless stx.getArgs.size == 5 && stx[1].isIdent do
    v4Fail "forbiddenExport" "unsupported export shape"
  let nsId := stx[1].getId
  if let some e := sourceIdentViolation? nsId then v4Fail "forbiddenExport" s!"{e}: {nsId}"
  unless stx[3].getArgs.all Syntax.isIdent do v4Fail "forbiddenExport" "non-identifier export item"
  let items := syntaxIdents stx[3]
  if items.isEmpty then v4Fail "forbiddenExport" "empty export item list"
  for item in items do
    if let some e := sourceIdentViolation? item then v4Fail "forbiddenExport" s!"{e}: {item}"
    if isForbiddenPureOrUtilIdent item || isForbiddenRepoPanicRef item ||
        isAutoOrOptParamIdent item then
      v4Fail "forbiddenExport" s!"disallowed export item {item}"
  let candidates := candidateNames scope nsId
  for ns in candidates do
    if isForbiddenNamespaceRef false ns then
      v4Fail "forbiddenExport" s!"export from the forbidden namespace {ns}"
    for item in items do
      let full := ns ++ item
      if isForbiddenPureOrUtilIdent full || isForbiddenRepoPanicRef full ||
          isAutoOrOptParamIdent full || isForbiddenNamespaceRef false full then
        v4Fail "forbiddenExport" s!"disallowed export target {full}"
      if let some ci := envFind? full then
        if ci.isUnsafe || ci.isPartial then
          v4Fail "forbiddenExport" s!"export of unsafe/partial constant {full}"
        if ci matches .opaqueInfo _ then
          if let some sib := envFind? (full.str "_unsafe_rec") then
            if sib.isPartial || sib.isUnsafe then
              v4Fail "forbiddenExport" s!"export of partial-def opaque {full}"
  let targetsTrusted := candidates.all fun ns => normalizedRoot? ns == some "Trusted"
  for item in items do
    let aliasName := scope.currNamespace ++ item
    if let some e := aliasNameViolation? pol aliasName targetsTrusted then
      v4Fail "forbiddenExport" e
    if isForbiddenPureOrUtilIdent aliasName || isForbiddenRepoPanicRef aliasName ||
        isAutoOrOptParamIdent aliasName || isForbiddenNamespaceRef false aliasName then
      v4Fail "forbiddenExport" s!"disallowed export alias {aliasName}"

/-- Scope after an `open` declaration body: only `openSimple` and `openHiding`
bring arbitrary relative identifiers from a sensitive namespace into scope;
`openOnly`, `openRenaming`, and `openScoped` do not open the whole namespace.
-/
def scopeAfterOpenBody (scope : V4Scope) (body : Syntax) : V4Scope :=
  let k := body.getKind
  let parts := openDeclParts body
  let nsCands := parts.namespaces.flatMap (candidateNames scope)
  let addNew (acc : List Name) (n : Name) := if acc.contains n then acc else n :: acc
  -- A4: record every opened namespace and alias for `attribute` target lookup.
  let scope :=
    if k == `Lean.Parser.Command.openSimple || k == `Lean.Parser.Command.openHiding then
      { scope with openedNamespaces := nsCands.foldl addNew scope.openedNamespaces }
    else if k == `Lean.Parser.Command.openOnly then
      { scope with openedAliases := scope.openedAliases ++
          nsCands.flatMap fun ns => parts.fromItems.map fun x => (x, ns ++ x) }
    else if k == `Lean.Parser.Command.openRenaming then
      { scope with openedAliases := scope.openedAliases ++
          nsCands.flatMap fun ns =>
            (parts.fromItems.zip parts.toItems).map fun (x, y) => (y, ns ++ x) }
    else scope
  if k == `Lean.Parser.Command.openSimple || k == `Lean.Parser.Command.openHiding then
    let added := nsCands.filter isSensitiveNamespace
    let fresh := added.foldl addNew scope.sensitiveNamespaces
    { scope with sensitiveNamespaces := fresh }
  else scope

/-- Every constant an `attribute [...]` target may resolve to: the plain
candidates, plus resolution under every opened namespace and through every
`open ns (x)` / `renaming` alias. -/
def attributeTargetCandidates (scope : V4Scope) (tgt : Name) : List Name :=
  let cs := nameToStructuredComponents tgt
  let user := dropLeadingRootComponents cs
  let u := structuredComponentsToName user
  if user.length < cs.length then [u]
  else
    candidateNames scope tgt ++ scope.openedNamespaces.map (· ++ u) ++
      scope.openedAliases.filterMap fun (a, full) => if a == u then some full else none

def scopeAfterOpen (scope : V4Scope) (stx : Syntax) : V4Scope :=
  scopeAfterOpenBody scope stx[1]

/-- Optional header identifier of a `section` command (`args[2][0]`). -/
def sectionHeaderIdent? (stx : Syntax) : Option Name :=
  if stx.getArgs.size ≥ 3 && !stx[2].getArgs.isEmpty && stx[2][0].isIdent then
    some stx[2][0].getId
  else none

/-- Optional header identifier of an `end` command (`args[1][0]`). -/
def endHeaderIdent? (stx : Syntax) : Option Name :=
  if stx.getArgs.size ≥ 2 && !stx[1].getArgs.isEmpty && stx[1][0].isIdent then
    some stx[1][0].getId
  else none

/-- Check whether an `end` command matches the active scope stack headers.
Unbalanced or mismatched `end` commands fail closed so they cannot wipe an
enclosing `open` or `namespace` frame. -/
def endScopeViolation? (scopes : List V4Scope) (stx : Syntax) : Option String :=
  if stx.getKind != `Lean.Parser.Command.end then none
  else
    match endHeaderIdent? stx with
    | none =>
      match scopes.head? with
      | some s =>
        if s.header == some "" && scopes.length > 1 then none
        else some "unbalanced bare `end` without an active anonymous section"
      | none => some "unbalanced bare `end` with empty scope stack"
    | some id =>
      let comps := (nameToStructuredComponents id).map fun
        | .str s => s
        | .num n => toString n
      let n := comps.length
      if n == 0 || scopes.length ≤ n then
        some s!"`end {id}` closes more scopes than are open"
      else
        let popped := scopes.take n
        let active := popped.map (·.header)
        let expected := comps.reverse.map some
        let sameKind := match popped with
          | [] => false
          | first :: rest => rest.all (·.isNamespace == first.isNamespace)
        if active == expected && sameKind then none
        else some s!"mismatched `end {id}` against active scope headers"

/-- Scope stack after one command (`namespace` pushes one named frame per
component, `section` pushes one frame per header component or one anonymous
frame, `end` pops only when headers match so mismatched `end` cannot wipe
enclosing `open`/`namespace` frames, `open` extends the innermost scope). -/
def applyScopeCommand (scopes : List V4Scope) (stx : Syntax) : List V4Scope :=
  let cur := scopes.headD {}
  let k := stx.getKind
  if k == `Lean.Parser.Command.namespace then
    let comps := nameToStructuredComponents stx[1].getId
    comps.foldl (fun (acc : List V4Scope) c =>
      let top := acc.headD {}
      let ns := structuredComponentsToName (nameToStructuredComponents top.currNamespace ++ [c])
      let sens := if isSensitiveNamespace ns && !top.sensitiveNamespaces.contains ns
        then ns :: top.sensitiveNamespaces else top.sensitiveNamespaces
      let hdr := match c with | .str s => some s | .num n => some (toString n)
      { top with currNamespace := ns, sensitiveNamespaces := sens,
                 header := hdr, isNamespace := true } :: acc)
      scopes
  else if k == `Lean.Parser.Command.section then
    match sectionHeaderIdent? stx with
    | some id =>
      let comps := nameToStructuredComponents id
      comps.foldl (fun (acc : List V4Scope) c =>
        let top := acc.headD cur
        let hdr := match c with | .str s => some s | .num n => some (toString n)
        { top with header := hdr, isNamespace := false } :: acc)
        scopes
    | none => { cur with header := some "", isNamespace := false } :: scopes
  else if k == `Lean.Parser.Command.end then
    if (endScopeViolation? scopes stx).isSome then scopes
    else
      let n := match endHeaderIdent? stx with
        | some id => Nat.max 1 (nameToStructuredComponents id).length
        | none => 1
      let rest := scopes.drop n
      if rest.isEmpty then [{}] else rest
  else if k == `Lean.Parser.Command.open then
    scopeAfterOpen cur stx :: scopes.drop 1
  else scopes

def structBinderKinds : List Name := [
  `Lean.Parser.Command.structSimpleBinder, `Lean.Parser.Command.structExplicitBinder,
  `Lean.Parser.Command.structImplicitBinder, `Lean.Parser.Command.structInstBinder]

def setOptionKinds : List Name := [
  `Lean.Parser.Command.set_option, `Lean.Parser.Term.set_option, `Lean.Parser.Tactic.set_option]

/-- Fuel-bounded scan of a `decide` tactic syntax tree for a `native`
configuration flag (`decide +native`). Fails closed on fuel exhaustion. -/
def syntaxMentionsNative : Nat → Syntax → Bool
  | 0, _ => true
  | fuel + 1, stx =>
    match stx with
    | .atom _ v => v == "native"
    | .ident _ _ val _ => val == `native || stripRootAndPrivatePrefixes val == `native
    | .node _ _ args => args.any (syntaxMentionsNative fuel)
    | .missing => true

/-- Is `stx` a genuine parser hygiene marker (`hygieneInfo` with one identifier
child carrying empty `preresolved`, either anonymous or a well-formed `_@`
macro-scope marker)? Any forged `hygieneInfo` wrapper carrying non-ident
children or pre-resolved names fails closed. -/
def isGenuineHygieneInfo (args : Array Syntax) : Bool :=
  args.size == 1 &&
    (match args[0]! with
     | .ident _ _ val pre =>
       pre.isEmpty &&
         (val == .anonymous ||
           (match nameToStructuredComponents val with
            | .str "_@" :: suffix => macroScopeSuffixOk suffix
            | _ => false))
     | _ => false)

/-- Does a `notation` / `mixfix` command carry a `local` attribute modifier
(`Term.attrKind` wrapping `Lean.Parser.Term.local` / `"local"`)? -/
def syntaxHasLocalAttrKind : Nat → Syntax → Bool
  | 0, _ => false
  | fuel + 1, stx =>
    match stx with
    | .atom _ v => v == "local"
    | .node _ k args =>
      if k == `Lean.Parser.Term.local then true
      else if k == `Lean.Parser.Term.attrKind || k == nullKind then
        args.any (syntaxHasLocalAttrKind fuel)
      else false
    | _ => false

/-- Fuel-bounded structural inspection of one command (or one decoded
`autoParam` tactic). The fuel bounds nesting depth and fails closed. -/
def inspectSyntaxV4 (pol : V4Policy) : Nat → V4Scope → IdentSlot → Syntax →
    (envFind? : Name → Option ConstantInfo := fun _ => none) → V4Result Unit
  | 0, _, _, _, _ => v4Fail "inspectionFuelExhausted" "syntax nesting exceeds the inspection fuel"
  | fuel + 1, scope, slot, stx, envFind? =>
    match stx with
    | .missing => v4Fail "missingSyntax" "unexpected missing syntax node"
    | .atom _ _ => pure ()
    | .ident _ _ val _ => checkIdentRef pol scope slot val
    | .node _ k args => do
      if k == `hygieneInfo then
        unless isGenuineHygieneInfo args do
          v4Fail "forbiddenTermKind" "malformed or forged hygieneInfo syntax node"
        return
      if isForbiddenTermKind pol.role k then
        if forbiddenTargetOnlyKinds.contains k then
          v4Fail "autoParamInjection" s!"autoParam tactic binder {k} in a target-role module"
        else v4Fail "forbiddenTermKind" s!"disallowed syntax {k}"
      if k == `Lean.Parser.Command.notation || k == `Lean.Parser.Command.mixfix then
        let isLocalTheory := pol.role == .theory &&
          args.any fun c => c.getKind == `Lean.Parser.Term.attrKind && syntaxHasLocalAttrKind 4 c
        unless isLocalTheory do
          v4Fail "forbiddenTermKind" s!"disallowed persistent notation/mixfix syntax {k}"
        for child in args do
          inspectSyntaxV4 pol fuel scope .reference child envFind?
      else if k == `Lean.Parser.Tactic.decide then
        if syntaxMentionsNative fuel stx then
          v4Fail "forbiddenTermKind" "native decide configuration (+native) is disallowed"
        for child in args do
          inspectSyntaxV4 pol fuel scope .reference child envFind?
      else if k == `Lean.Parser.Attr.simple then
        if args.size ≥ 1 && args[0]!.isIdent then
          let attrName := stripRootAndPrivatePrefixes args[0]!.getId
          if forbiddenSimpleAttrNames.contains attrName then
            v4Fail "forbiddenTermKind" s!"disallowed compiler/FFI attribute {attrName}"
        for child in args.toList.drop 1 do
          inspectSyntaxV4 pol fuel scope .reference child envFind?
      else if k == `Lean.Parser.Command.attribute then
        for child in args do
          inspectSyntaxV4 pol fuel scope .reference child envFind?
        if args.size ≥ 5 then
          for tgt in syntaxIdents args[4]! do
            for cand in attributeTargetCandidates scope tgt do
              if let some ci := envFind? cand then
                if ci.isUnsafe || ci.isPartial then
                  v4Fail "forbiddenTermKind" s!"attribute targets unsafe/partial constant {cand}"
                if ci matches .opaqueInfo _ then
                  if let some sib := envFind? (cand.str "_unsafe_rec") then
                    if sib.isPartial || sib.isUnsafe then
                      v4Fail "forbiddenTermKind"
                        s!"attribute targets partial-def opaque {cand}"
      else if k == `Lean.Parser.Command.eraseAttr then
        if args.size ≥ 2 && args[1]!.isIdent then
          let attrName := stripRootAndPrivatePrefixes args[1]!.getId
          if forbiddenSimpleAttrNames.contains attrName then
            v4Fail "forbiddenTermKind" s!"disallowed erasure of compiler/FFI attribute {attrName}"
        for child in args.toList.drop 2 do
          inspectSyntaxV4 pol fuel scope .reference child envFind?
      else if k == `Lean.Parser.Command.derivingClass then
        unless args.size ≥ 2 && args[1]!.isIdent do
          v4Fail "forbiddenTermKind" "unsupported deriving class syntax"
        let clsId := args[1]!.getId
        if let some e := sourceIdentViolation? clsId then
          v4Fail "malformedIdentifier" s!"{e}: {clsId}"
        let cls := stripRootAndPrivatePrefixes clsId
        unless allowedDerivingClasses.contains cls do
          v4Fail "forbiddenTermKind" s!"disallowed deriving class {cls}"
        for child in args.toList.drop 2 do
          inspectSyntaxV4 pol fuel scope .reference child envFind?
      else if k == `Lean.Parser.Command.export then
        validateExportCommand pol scope stx envFind?
      else if k == `Lean.Parser.Command.open then
        validateOpenCommand pol scope stx
      else if (k == `Lean.Parser.Term.open || k == `Lean.Parser.Tactic.open) && args.size == 4 then
        validateOpenDeclBody pol scope args[1]!
        let inner := scopeAfterOpenBody scope args[1]!
        inspectSyntaxV4 pol fuel inner .reference args[3]! envFind?
      else if k == `Lean.Parser.Command.namespace then
        let id := stx[1].getId
        if let some e := sourceIdentViolation? id then v4Fail "malformedIdentifier" s!"{e}: {id}"
        -- `namespace` does not interpret `_root_`, even at top level: it puts
        -- a literal `_root_` component in every declaration inside the block.
        if (nameToStructuredComponents id).contains rootNameComponent then
          v4Fail "malformedRootOrPrivate" s!"_root_ prefix in namespace header {id}"
        if let some (tag, detail) := declaredNameViolation? pol (scope.currNamespace ++ id) then
          v4Fail tag s!"namespace: {detail}"
      else if k == `Lean.Parser.Command.section then
        if let some id := sectionHeaderIdent? stx then
          if let some e := sourceIdentViolation? id then v4Fail "malformedIdentifier" s!"{e}: {id}"
        if args.size ≥ 1 then
          inspectSyntaxV4 pol fuel scope .reference args[0]! envFind?
      else if k == `Lean.Parser.Command.end then
        if let some id := endHeaderIdent? stx then
          if let some e := sourceIdentViolation? id then v4Fail "malformedIdentifier" s!"{e}: {id}"
      else if k == `Lean.Parser.Command.mutual then
        unless args.size == 3 do
          v4Fail "forbiddenTermKind" "unsupported mutual-block shape"
        let mut mutScopes : List V4Scope := [{ scope with header := none }]
        for child in args[1]!.getArgs do
          if let some err := endScopeViolation? mutScopes child then
            v4Fail "malformedScope" err
          inspectSyntaxV4 pol fuel (mutScopes.headD scope) .reference child envFind?
          mutScopes := applyScopeCommand mutScopes child
      else if k == `Lean.Parser.Command.in && args.size == 3 then
        inspectSyntaxV4 pol fuel scope .reference args[0]! envFind?
        let inner :=
          if args[0]!.getKind == `Lean.Parser.Command.open then scopeAfterOpen scope args[0]!
          else scope
        inspectSyntaxV4 pol fuel inner .reference args[2]! envFind?
      else if k == `Lean.Parser.Term.letRecDecl then
        -- `let rec` / `where` auxiliaries (including match-equation forms
        -- `letEqnsDecl`) are declarations too: a `_root_`-qualified name
        -- escapes the enclosing declaration. Fail closed if no identifier is
        -- extracted.
        match letRecDeclIdent? 12 stx with
        | some id => checkDeclaredIdent pol scope id
        | none => v4Fail "malformedIdentifier" "let rec / where declaration without an identifier"
        for child in args do
          inspectSyntaxV4 pol fuel scope .reference child envFind?
      else if k == `Lean.Parser.Command.declId then
        if stx[0].isIdent then checkDeclaredIdent pol scope stx[0].getId
        else v4Fail "malformedIdentifier" "declaration without an identifier"
        for child in args.toList.drop 1 do
          inspectSyntaxV4 pol fuel scope .reference child envFind?
      else if k == `Lean.Parser.Command.ctor || k == `Lean.Parser.Command.structCtor ||
          structBinderKinds.contains k then
        for child in args do
          let declSlot := child.isIdent || (child.getKind == nullKind &&
            !child.getArgs.isEmpty && child.getArgs.all Syntax.isIdent)
          if declSlot then
            for id in (if child.isIdent then [child.getId] else syntaxIdents child) do
              if let some e := sourceIdentViolation? id then
                v4Fail "malformedIdentifier" s!"{e}: {id}"
              if (nameToStructuredComponents id).contains rootNameComponent then
                v4Fail "malformedRootOrPrivate" s!"_root_ prefix in constructor/field name {id}"
              if hasBangComponent id then
                v4Fail "forbiddenPanicRef" s!"declaration of a '!' helper {id}"
          else
            inspectSyntaxV4 pol fuel scope .reference child envFind?
      else if k == `Lean.Parser.Term.structInstLVal then
        for child in args do
          inspectSyntaxV4 pol fuel scope .fieldOrCtor child envFind?
      else if k == `Lean.Parser.Term.proj && args.size == 3 then
        inspectSyntaxV4 pol fuel scope .reference args[0]! envFind?
        inspectSyntaxV4 pol fuel scope .fieldOrCtor args[2]! envFind?
      else if k == `Lean.Parser.Term.dotIdent && args.size == 2 then
        inspectSyntaxV4 pol fuel scope .fieldOrCtor args[1]! envFind?
      else if k == `Lean.Parser.Tactic.inductionAltLHS && args.size ≥ 2 then
        -- `| ctorTag binders*`: the tag names a constructor of the scrutinee's
        -- type.
        inspectSyntaxV4 pol fuel scope .fieldOrCtor args[1]! envFind?
        for child in args.toList.drop 2 do
          inspectSyntaxV4 pol fuel scope .reference child envFind?
      else if setOptionKinds.contains k then
        let opt := stx[1].getId
        let optOk :=
          if pol.role == .theory then isAllowedTheoryOption opt
          else isAllowedOptionStructured opt
        unless optOk do v4Fail "forbiddenOption" s!"unsupported set_option {opt}"
        for child in args.toList.drop 2 do
          inspectSyntaxV4 pol fuel scope .reference child envFind?
      else
        for child in args do
          inspectSyntaxV4 pol fuel scope
            (if k == nullKind || k == groupKind || k == `Lean.Parser.Term.structInstLVal then slot
             else .reference)
            child envFind?

structure V4SourceReport where
  ok : Bool
  parsed : Bool
  commands : Nat
  violations : Array Violation

def V4SourceReport.tags (r : V4SourceReport) : List String := violationTags r.violations

/-- Reference source validator for V4a–V4e. The source is parsed with Lean's
real `Parser.parseHeader` / `Parser.parseCommand` (activating scoped syntax on
`open`, as the production inspector does); every command is then inspected
structurally under the tracked lexical scope. -/
def validateSourceSyntaxV4 (env : Environment) (moduleName : Name) (text : String) :
    IO V4SourceReport := do
  let pol := V4Policy.ofModule moduleName
  let ctx := Parser.mkInputContext text "<source>"
  let (header, state0, log0) ← Parser.parseHeader ctx
  let mut vs : Array Violation := #[]
  let fail (tag detail : String) : Violation := { tag, decl := moduleName, detail }
  if log0.hasErrors || state0.recovering then
    return { ok := false, parsed := false, commands := 0,
             violations := #[fail "sourceParseError" "header parser error"] }
  if Elab.HeaderSyntax.isModule header then
    vs := vs.push (fail "forbiddenImport" "module-system headers are unsupported")
  for imp in Elab.HeaderSyntax.imports header do
    unless nameComponentsWellFormed .module imp.module do
      vs := vs.push (fail "malformedIdentifier" s!"malformed import name {imp.module}")
    if isForbiddenImport imp.module then
      vs := vs.push (fail "forbiddenImport" s!"forbidden import {imp.module}")
  let mut pEnv := env
  let mut state := state0
  let mut messages := log0
  let mut scopes : List V4Scope := [{}]
  let mut commands := 0
  let mut parsed := true
  let mut finished := false
  let depthFuel := text.utf8ByteSize + 256
  for _ in [0:text.utf8ByteSize + 2] do
    let previous := state.pos
    let (stx, next, nextMessages) :=
      Parser.parseCommand ctx { env := pEnv, options := {} } state messages
    state := next
    messages := nextMessages
    if messages.hasErrors || state.recovering then
      vs := vs.push (fail "sourceParseError" s!"command parser error after {commands} commands")
      parsed := false
      break
    if stx.isOfKind ``Parser.Command.eoi then
      finished := true
      break
    if state.pos ≤ previous then
      vs := vs.push (fail "sourceParseError" "parser made no progress")
      parsed := false
      break
    commands := commands + 1
    if let some err := endScopeViolation? scopes stx then
      vs := vs.push (fail "malformedScope" err)
    match inspectSyntaxV4 pol depthFuel (scopes.headD {}) .reference stx (fun n => env.find? n) with
    | .ok () => pure ()
    | .error (tag, detail) => vs := vs.push (fail tag detail)
    scopes := applyScopeCommand scopes stx
    if stx.isOfKind ``Parser.Command.open then
      for id in (openDeclParts stx[1]).namespaces do
        pEnv := Parser.parserExtension.activateScoped pEnv id
  unless finished || !parsed do
    vs := vs.push (fail "sourceParseError" "command loop exhausted its fuel")
    parsed := false
  return { ok := vs.isEmpty, parsed, commands, violations := vs }

end Anneal.DottedNameAxiomAndReplayProto
/-! ### Compiled-module validator (V4 on `.olean` contents) -/

namespace Anneal.DottedNameAxiomAndReplayProto

open Lean

def isDigitsAfterPrefix (pre s : String) : Bool :=
  pre.toList.isPrefixOf s.toList &&
    (match s.toList.drop pre.length with
     | [] => false
     | digits => digits.all Char.isDigit)

/-- `_auto_<N>(_M)*` suffix grammar emitted by `declareTacticSyntax`. -/
def isAutoDigitsSuffix (s : String) : Bool :=
  ("_auto_").toList.isPrefixOf s.toList &&
    (let tail := String.ofList (s.toList.drop 6)
     let parts := tail.splitOn "_"
     !parts.isEmpty && parts.all fun p => !p.isEmpty && p.toList.all Char.isDigit)

/-- `_auto_<digits>(_digits)*` / `_autoParam` helper names emitted for
`:= by tac` binders. -/
def isAutoParamAuxName (n : Name) : Bool :=
  match stripRootAndPrivatePrefixes n with
  | .str _ s =>
    s == "_autoParam" || isAutoDigitsSuffix s
  | _ => false

/-- Component grammar of lazily realized equation / congruence theorems (must
always be `.thmInfo`, never an arbitrary `.defnInfo` / `.axiomInfo`). -/
def isRealizedThmOnlySuffix (s : String) : Bool :=
  s == "eq_def" || s == "eq_unfold" || s == "congr_simp" || s == "else_eq" ||
    isDigitsAfterPrefix "eq_" s || isDigitsAfterPrefix "congr_eq_" s

/-- Component grammar of lazily realized equation / matcher / sparse-cases
helpers. -/
def isRealizedHelperSuffix (s : String) : Bool :=
  isRealizedThmOnlySuffix s || s == "splitter" ||
    isDigitsAfterPrefix "match_" s || isDigitsAfterPrefix "_sparseCasesOn_" s

/-- Is `n` a lazily realized helper of a declaration that `ownsParent` accepts?
Some non-empty run of trailing helper components must hang off an owned parent
declaration. -/
def isRealizedHelperOf (ownsParent : Name → Bool) (n : Name) : Bool :=
  let cs := nameToStructuredComponents (stripRootAndPrivatePrefixes n)
  let run := cs.reverse.takeWhile fun
    | .str s => isRealizedHelperSuffix s
    | .num _ => false
  (List.range run.length).any fun k =>
    let parent := cs.take (cs.length - (k + 1))
    !parent.isEmpty && ownsParent (structuredComponentsToName parent)

/-- Constant-kind-checked realized helper check: equation / congruence /
`else_eq` helpers must be `.thmInfo`, and matcher / splitter helpers must be
`.defnInfo` or `.thmInfo` (closing arbitrary `def` squatting of
`Trusted.<real>.eq_1` by target-role modules). -/
def isRealizedHelperDeclOf (ownsParent : Name → Bool) (ci : ConstantInfo) : Bool :=
  isRealizedHelperOf ownsParent ci.name &&
    (match stripRootAndPrivatePrefixes ci.name with
     | .str _ last =>
       if isRealizedThmOnlySuffix last then (ci matches .thmInfo _)
       else (ci matches .thmInfo _) || (ci matches .defnInfo _)
     | _ => false)

/-- Pure `Init.*`-declared `Lean.*` proof / loop / arithmetic helpers that
compiled repository declarations may reference. -/
def allowedCompiledLeanHelperExact : List Name := [
  `Lean.injEq_helper, `Lean.Arrow, `Lean.arrow_congr, `Lean.arrow_congr_left,
  `Lean.arrow_congr_right, `Lean.arrow_true, `Lean.arrow_true_congr, `Lean.true_arrow,
  `Lean.true_arrow_congr, `Lean.true_arrow_congr_left, `Lean.true_arrow_congr_right,
  `Lean.false_arrow, `Lean.false_arrow_congr, `Lean.instForInLoopUnitOfMonad,
  `Lean.instGetElemRArrayNatTrue, `Lean.opaqueId]

def allowedCompiledLeanHelperPrefixes : List Name := [
  `Lean.Loop, `Lean.Order, `Lean.Grind, `Lean.Omega, `Lean.RArray, `Lean.Data.AC, `Lean.Sym]

def isAllowedCompiledLeanHelper (u : Name) : Bool :=
  !isAutoParamAuxName u &&
    (allowedCompiledLeanHelperExact.contains u ||
      allowedCompiledLeanHelperPrefixes.any fun p => p == u || p.isPrefixOf u)

/-- Why may a compiled repository declaration not reference constant `c`?
`List.get!Internal` is admitted only inside an erased theorem proof value.
`leanHelperOk` authenticates `Lean.*` constants (verifying `Init.*` origin,
safety, and type purity when an environment is available). -/
def compiledRefViolation? (inThmValue : Bool) (c : Name)
    (leanHelperOk : Name → Bool := isAllowedCompiledLeanHelper) : Option (String × String) :=
  let u := stripRootAndPrivatePrefixes c
  if hasMalformedRootOrPrivate u then
    some ("malformedRootOrPrivate", s!"malformed _root_/_private reference {c}")
  else if isForbiddenPureOrUtilIdent u then
    some ("forbiddenPureOrUtilIdent", s!"forbidden pure/Init.Util constant {u}")
  else if isForbiddenRepoPanicRef u && !(inThmValue && u == `List.get!Internal) then
    some ("forbiddenPanicRef", s!"runtime panic primitive or '!' helper {u}")
  else if normalizedRoot? u == some "Lean" then
    if leanHelperOk c then none
    else some ("forbiddenNamespaceRef", s!"reference to non-helper Lean constant {u}")
  else if isForbiddenNamespaceRef true u then
    some ("forbiddenNamespaceRef", s!"reference into a forbidden namespace: {u}")
  else none

def decodeStringLit? : Expr → Option String
  | .lit (.strVal s) => some s
  | _ => none

/-- Decode a closed `Nat` literal, either raw `.lit (.natVal n)` or the
`OfNat.ofNat.{0} Nat (nat_lit n) (instOfNatNat (nat_lit n))` term emitted by
`ToExpr Nat` inside `autoParam` `Name.num` components. -/
def decodePureAutoNat? : Expr → Option Nat
  | .lit (.natVal n) => some n
  | e =>
    let args := e.getAppArgs
    if e.getAppFn.isConstOf ``OfNat.ofNat && args.size == 3 &&
        args[0]!.isConstOf ``Nat then
      match args[1]! with
      | .lit (.natVal n) => some n
      | _ => none
    else none

def nameMkStrArities : List (Name × Nat) := [
  (``Lean.Name.mkStr1, 1), (``Lean.Name.mkStr2, 2), (``Lean.Name.mkStr3, 3),
  (``Lean.Name.mkStr4, 4), (``Lean.Name.mkStr5, 5), (``Lean.Name.mkStr6, 6),
  (``Lean.Name.mkStr7, 7), (``Lean.Name.mkStr8, 8)]

/-- Decode a closed literal `Lean.Name` (string and `Nat` components). -/
def decodeNameLit? : Nat → Expr → Option Name
  | 0, _ => none
  | fuel + 1, e =>
    let args := e.getAppArgs
    match e.getAppFn with
    | .const c _ =>
      if c == ``Lean.Name.anonymous && args.isEmpty then some .anonymous
      else if (c == ``Lean.Name.mkStr || c == ``Lean.Name.str) && args.size == 2 then do
        let p ← decodeNameLit? fuel args[0]!
        let s ← decodeStringLit? args[1]!
        pure (.str p s)
      else if (c == ``Lean.Name.mkNum || c == ``Lean.Name.num) && args.size == 2 then do
        let p ← decodeNameLit? fuel args[0]!
        let k ← decodePureAutoNat? args[1]!
        pure (.num p k)
      else
        match nameMkStrArities.lookup c with
        | some k =>
          if args.size == k then
            (args.toList.mapM decodeStringLit?).map fun ss =>
              ss.foldl (fun n s => Name.str n s) Name.anonymous
          else none
        | none => none
    | _ => none

def decodeArrayLit? : Nat → Expr → Option (List Expr)
  | 0, _ => none
  | fuel + 1, e =>
    let args := e.getAppArgs
    match e.getAppFn with
    | .const c _ =>
      if c == ``Array.empty && args.size == 1 then some []
      else if c == ``Array.push && args.size == 3 then
        (decodeArrayLit? fuel args[1]!).map fun xs => xs ++ [args[2]!]
      else none
    | _ => none

def decodeListLit? : Nat → Expr → Option (List Expr)
  | 0, _ => none
  | fuel + 1, e =>
    let args := e.getAppArgs
    match e.getAppFn with
    | .const c _ =>
      if c == ``List.nil && args.size == 1 then some []
      else if c == ``List.cons && args.size == 3 then
        (decodeListLit? fuel args[2]!).map fun xs => args[1]! :: xs
      else none
    | _ => none

def isSourceInfoNone (e : Expr) : Bool := e.isConstOf ``Lean.SourceInfo.none

def decodePreresolved? (e : Expr) : Option Syntax.Preresolved :=
  let args := e.getAppArgs
  match e.getAppFn with
  | .const c _ =>
    if c == ``Lean.Syntax.Preresolved.namespace && args.size == 1 then
      (decodeNameLit? 64 args[0]!).map Syntax.Preresolved.namespace
    else if c == ``Lean.Syntax.Preresolved.decl && args.size == 2 then do
      let n ← decodeNameLit? 64 args[0]!
      let fields ← decodeListLit? 4096 args[1]!
      let fs ← fields.mapM decodeStringLit?
      pure (Syntax.Preresolved.decl n fs)
    else none
  | _ => none

/-- Decode the value of an `autoParam` tactic constant into the literal `Syntax`
it denotes. Only closed constructor applications over literals decode; anything
computed fails closed. -/
def decodePureAutoSyntax? : Nat → Expr → Option Syntax
  | 0, _ => none
  | fuel + 1, e =>
    let args := e.getAppArgs
    match e.getAppFn with
    | .const c _ =>
      if c == ``Lean.Syntax.node && args.size == 3 then do
        guard (isSourceInfoNone args[0]!)
        let kind ← decodeNameLit? 64 args[1]!
        let children ← decodeArrayLit? fuel args[2]!
        let kids ← children.mapM (decodePureAutoSyntax? fuel)
        pure (Syntax.node SourceInfo.none kind kids.toArray)
      else if c == ``Lean.mkAtom && args.size == 1 then
        (decodeStringLit? args[0]!).map fun s => Syntax.atom SourceInfo.none s
      else if c == ``Lean.Syntax.atom && args.size == 2 then do
        guard (isSourceInfoNone args[0]!)
        let s ← decodeStringLit? args[1]!
        pure (Syntax.atom SourceInfo.none s)
      else if c == ``Lean.Syntax.ident && args.size == 4 then do
        guard (isSourceInfoNone args[0]!)
        guard (args[1]!.isAppOfArity ``String.toRawSubstring 1)
        let raw ← decodeStringLit? args[1]!.appArg!
        let n ← decodeNameLit? 64 args[2]!
        let pre ← decodeListLit? fuel args[3]!
        let pre ← pre.mapM decodePreresolved?
        pure (Syntax.ident SourceInfo.none raw.toRawSubstring n pre)
      else none
    | _ => none

/-- Pairs `(identVal, preresolved)` inside a decoded tactic; returns `none`
(failing closed) if nesting exceeds `fuel`. -/
def preresolvedTargets? : Nat → Syntax → Option (List (Name × Syntax.Preresolved))
  | 0, _ => none
  | fuel + 1, stx =>
    match stx with
    | .ident _ _ val pre => some (pre.map fun p => (val, p))
    | .node _ _ args => do
      let lists ← args.toList.mapM (preresolvedTargets? fuel)
      pure (lists.foldl (· ++ ·) [])
    | _ => some []

/-- Validate one pre-resolved target name inside a decoded `autoParam` tactic:
reject embedded `_root_`, macro-scope markers, malformed `_private` prefixes,
`_private.<Mod>.0` referencing a forbidden module/namespace, `autoParam` /
`optParam`, and forbidden pure / panic / namespace targets. -/
def preresolvedTargetViolation? (n : Name)
    (leanHelperOk : Name → Bool := isAllowedCompiledLeanHelper) : Option (String × String) :=
  let cs := nameToStructuredComponents n
  let c0 := dropLeadingRootComponents cs
  if c0.isEmpty || c0.contains rootNameComponent ||
      c0.contains (.str "_@") || c0.contains (.str "_hyg") then
    some ("malformedRootOrPrivate", s!"malformed or macro-scoped preresolved name {n}")
  else
    let privErr? : Option (String × String) :=
      match c0 with
      | .str "_private" :: rest =>
        let mods := rest.takeWhile fun | .str _ => true | .num _ => false
        match rest.drop mods.length with
        | .num 0 :: user =>
          if mods.isEmpty || !allStrComponents isStrictSegment mods || user.isEmpty then
            some ("malformedRootOrPrivate", s!"malformed _private preresolved target {n}")
          else
            let modName := structuredComponentsToName mods
            let inner := dropLeadingRootComponents user
            if inner.isEmpty || inner.contains rootNameComponent ||
                inner.contains privateNameComponent then
              some ("malformedRootOrPrivate", s!"nested/malformed _private preresolved target {n}")
            else if isForbiddenImport modName || isForbiddenNamespaceRef false modName then
              some ("forbiddenNamespaceRef",
                s!"preresolved _private target from forbidden module {modName}")
            else none
        | _ => some ("malformedRootOrPrivate", s!"malformed _private preresolved target {n}")
      | _ =>
        if c0.contains privateNameComponent then
          some ("malformedRootOrPrivate", s!"embedded _private in preresolved target {n}")
        else none
    match privErr? with
    | some err => some err
    | none =>
      let u := stripRootAndPrivatePrefixes n
      if isAutoOrOptParamIdent u then
        some ("autoParamInjection", s!"autoParam tactic pre-resolves {u}")
      else
        compiledRefViolation? false n leanHelperOk

/-- Validate one `(identVal, Preresolved)` pair inside a decoded `autoParam`
tactic: checks the target name itself, the combined `ns ++ identVal` resolution
for `.namespace ns`, and every field segment (plus the combined `decl ++ fields`
path) for `.decl n fields`. -/
def preresolvedEntryViolation? (pol : V4Policy) (val : Name) (p : Syntax.Preresolved)
    (leanHelperOk : Name → Bool := isAllowedCompiledLeanHelper) : Option (String × String) :=
  match p with
  | .namespace ns =>
    match preresolvedTargetViolation? ns leanHelperOk with
    | some err => some err
    | none =>
      if val == .anonymous then none
      else
        let combined := ns ++ stripRootAndPrivatePrefixes val
        match preresolvedTargetViolation? combined leanHelperOk with
        | some err => some err
        | none =>
          if isForbiddenNamespaceRef (pol.role == .theory) combined then
            some ("forbiddenNamespaceRef", s!"preresolved namespace resolves to {combined}")
          else none
  | .decl n fields =>
    match preresolvedTargetViolation? n leanHelperOk with
    | some err => some err
    | none =>
      let fieldErr? := fields.findSome? fun f =>
        if !segmentContentOk f || reservedInternalSegments.contains f then
          some ("malformedIdentifier", s!"malformed preresolved field segment {f}")
        else if f.contains '!' || f == "sliceOrPanic" then
          some ("forbiddenPanicRef", s!"preresolved field {f} is a panic/'!' projection")
        else none
      match fieldErr? with
      | some err => some err
      | none =>
        if fields.isEmpty then none
        else
          let combined := fields.foldl Name.str (stripRootAndPrivatePrefixes n)
          if isForbiddenPureOrUtilIdent combined || isAutoOrOptParamIdent combined ||
              isForbiddenNamespaceRef (pol.role == .theory) combined then
            some ("forbiddenNamespaceRef", s!"preresolved field projection resolves to {combined}")
          else none

/-- Authenticate one `Lean.Syntax`-typed constant as a literal `autoParam`
tactic: canonical helper name (component-wise well formed and not squatting a
reserved/toolchain root or shadowing a forbidden identifier), safe closed
definition of type `Lean.Syntax`, literal syntax, and a tactic block that
passes the source validator (including its pre-resolved identifiers and
projection fields). -/
def authenticateAutoSyntaxConstant (pol : V4Policy) (ci : ConstantInfo)
    (leanHelperOk : Name → Bool := isAllowedCompiledLeanHelper) : Except String Unit := do
  unless isAutoParamAuxName ci.name do
    throw "Lean.Syntax-typed declaration is not an autoParam helper"
  unless nameComponentsWellFormed .compiledDecl ci.name do
    throw "autoParam helper name is not component-wise well formed"
  if let some (tag, detail) := declaredNameViolation? pol ci.name false then
    throw s!"autoParam helper name rejected [{tag}]: {detail}"
  let user := stripRootAndPrivatePrefixes ci.name
  if hasBangComponent user || isForbiddenPureOrUtilIdent user || isAutoOrOptParamIdent user ||
      forbiddenRepoPanicIdentifiers.contains user then
    throw "autoParam helper name shadows a forbidden identifier"
  let .defnInfo v := ci | throw "autoParam helper is not a definition"
  unless v.safety == .safe && v.levelParams.isEmpty && v.type == .const ``Lean.Syntax [] do
    throw "autoParam helper is not a closed safe definition of type Lean.Syntax"
  let some stx := decodePureAutoSyntax? 4096 v.value | throw "non-literal autoParam tactic"
  match inspectSyntaxV4 pol 4096 {} .reference stx with
  | .error (tag, detail) => throw s!"autoParam tactic rejected [{tag}]: {detail}"
  | .ok () => pure ()
  let some preTargets := preresolvedTargets? 4096 stx
    | throw "autoParam tactic preresolved scan exhausted fuel"
  for (val, p) in preTargets do
    if let some (tag, detail) := preresolvedEntryViolation? pol val p leanHelperOk then
      throw s!"autoParam tactic pre-resolves a forbidden target [{tag}]: {detail}"

/-- Only `_root_` / `_private`-rooted names change under normalization. -/
def userNameOf (c : Name) : Name :=
  match c.getRoot with
  | .str _ r => if r == "_root_" || r == "_private" then stripRootAndPrivatePrefixes c else c
  | _ => stripRootAndPrivatePrefixes c

def mentionsSyntaxType (e : Expr) : Bool :=
  e.getUsedConstants.any fun c =>
    let u := userNameOf c
    u == `Lean.Syntax || (`Lean.Syntax).isPrefixOf u || u == `Lean.TSyntax ||
      (`Lean.TSyntax).isPrefixOf u

/-- Remove every well-formed `autoParam dom tac` application whose tactic
constant is authenticated, so that any remaining `autoParam` reference is a
malformed or unauthenticated use. -/
def stripAuthenticatedAutoParams (isAuth : Name → Bool) : Nat → Expr → Expr
  | 0, e => e
  | fuel + 1, e =>
    e.replace fun sub =>
      match sub with
      | .app (.app (.const ``autoParam [_]) dom) (.const tac []) =>
        if isAuth tac then some (stripAuthenticatedAutoParams isAuth fuel dom) else none
      | _ => none

def constantExprs (ci : ConstantInfo) : List (Expr × Bool) :=
  let value := match ci.value? (allowOpaque := true) with
    | some v => [(v, ci matches .thmInfo _)]
    | none => []
  let rules := match ci with
    | .recInfo rv => rv.rules.map fun r => (r.rhs, false)
    | _ => []
  (ci.type, false) :: value ++ rules

/-- V4 checks of one compiled declaration that is not itself an authenticated
tactic helper. `okRefs` caches referenced constants already known to be
admissible in every context, so each distinct reference is normalized and
classified once per module. -/
def validateCompiledConstantV4 (pol : V4Policy) (isAuthAuto : Name → Bool) (ci : ConstantInfo)
    (okRefs : NameSet) (realizedHelper : Bool := false)
    (leanHelperOk : Name → Bool := isAllowedCompiledLeanHelper) : Array Violation × NameSet := Id.run do
  let n := ci.name
  let mut vs : Array Violation := #[]
  let mut ok := okRefs
  let push (vs : Array Violation) (tag detail : String) : Array Violation :=
    vs.push { tag, decl := n, detail := s!"{n}: {detail}" }
  unless nameComponentsWellFormed .compiledDecl n do
    vs := push vs "malformedDeclName" "declaration name is not component-wise well formed"
  if let some (tag, detail) := declaredNameViolation? pol n realizedHelper then
    vs := push vs tag detail
  let user := stripRootAndPrivatePrefixes n
  if hasBangComponent user || isForbiddenPureOrUtilIdent user || isAutoOrOptParamIdent user ||
      forbiddenRepoPanicIdentifiers.contains user then
    vs := push vs "forbiddenPureOrUtilIdent" "declaration shadows a forbidden identifier"
  if mentionsSyntaxType ci.type && !isAuthAuto n then
    vs := push vs "rogueSyntaxDeclaration"
      "Lean.Syntax-typed declaration outside an authenticated autoParam helper"
  for (e, inThm) in constantExprs ci do
    let used := e.getUsedConstants
    let stripped :=
      if used.contains ``autoParam then stripAuthenticatedAutoParams isAuthAuto 64 e else e
    let used := if used.contains ``autoParam then stripped.getUsedConstants else used
    for c in used do
      if ok.contains c then continue
      let u := userNameOf c
      if u == `autoParam then
        vs := push vs "autoParamInjection" "malformed or unauthenticated autoParam application"
      else if isAuthAuto c || isAutoParamAuxName c then
        vs := push vs "autoParamInjection" s!"direct reference to the autoParam tactic {c}"
      else
        match compiledRefViolation? inThm c leanHelperOk with
        | some (tag, detail) => vs := push vs tag detail
        | none =>
          if (compiledRefViolation? false c leanHelperOk).isNone then ok := ok.insert c
  return (vs, ok)

/-- V4 check of one `export` alias recorded in the compiled module. When an
environment is available, `aliasTargetViolation?` additionally rejects missing,
`unsafe`, `partial`, partial-def `opaque`, or unapproved-axiom targets. -/
def validateCompiledAliasV4 (pol : V4Policy) (aliasName target : Name)
    (leanHelperOk : Name → Bool := isAllowedCompiledLeanHelper)
    (aliasTargetViolation? : Name → Option String := fun _ => none) : Array Violation :=
  let targetTrusted := normalizedRoot? target == some "Trusted"
  let mk (tag detail : String) : Violation :=
    { tag, decl := aliasName, detail := s!"alias {aliasName} → {target}: {detail}" }
  let nameV := match aliasNameViolation? pol aliasName targetTrusted with
    | some e => #[mk "forbiddenExport" e]
    | none => #[]
  let user := stripRootAndPrivatePrefixes aliasName
  let shadowV :=
    if isForbiddenPureOrUtilIdent user || isForbiddenRepoPanicRef user ||
        isAutoOrOptParamIdent user then
      #[mk "forbiddenExport" "alias shadows a forbidden identifier"]
    else #[]
  let targetV :=
    if isAutoOrOptParamIdent target then #[mk "forbiddenExport" "alias of autoParam/optParam"]
    else match compiledRefViolation? false target leanHelperOk with
      | some (_, detail) => #[mk "forbiddenExport" detail]
      | none =>
        match aliasTargetViolation? target with
        | some detail => #[mk "forbiddenExport" detail]
        | none => #[]
  nameV ++ shadowV ++ targetV

structure V4CompiledReport where
  ok : Bool
  declarations : Nat
  autoTactics : Nat
  aliases : Nat
  violations : Array Violation

def V4CompiledReport.tags (r : V4CompiledReport) : List String := violationTags r.violations

/-- Is `ci` a candidate `autoParam` tactic helper (by name or by type)? -/
def isAutoCandidate (ci : ConstantInfo) : Bool :=
  isAutoParamAuxName ci.name || mentionsSyntaxType ci.type

/-- The authenticated `autoParam` tactic helpers of one module, and the
rejections. Target-role modules may not carry any. -/
def moduleAuthenticatedAutos (moduleName : Name) (consts : Array ConstantInfo)
    (leanHelperOk : Name → Bool := isAllowedCompiledLeanHelper) :
    NameSet × Array Violation := Id.run do
  let pol := V4Policy.ofModule moduleName
  let mut auth : NameSet := {}
  let mut vs : Array Violation := #[]
  for ci in consts do
    if isAutoCandidate ci then
      if pol.role == .target then
        vs := vs.push { tag := "autoParamInjection", decl := ci.name,
                        detail := s!"{ci.name}: autoParam tactic helper in a target-role module" }
      else
        match authenticateAutoSyntaxConstant pol ci leanHelperOk with
        | .ok () => auth := auth.insert ci.name
        | .error e =>
          vs := vs.push { tag := "rogueSyntaxDeclaration", decl := ci.name,
                          detail := s!"{ci.name}: {e}" }
  return (auth, vs)

/-- Reference compiled-module validator for V4a–V4e (plus the V2 name tier):
authenticated `autoParam` helpers, per-declaration name / reference checks, and
`export` alias checks. `externalAuto` authenticates tactic helpers owned by
other audited or stdlib modules; `isRealizedHelper` marks lazily realized
reserved declarations of existing `Trusted` declarations; `leanHelperOk`
verifies `Lean.*` helper provenance and type purity when an environment is
available. -/
def validateCompiledModuleV4 (moduleName : Name) (consts : Array ConstantInfo)
    (aliases : Array (Name × Name)) (externalAuto : Name → Bool := fun _ => false)
    (isRealizedHelper : ConstantInfo → Bool := fun _ => false)
    (leanHelperOk : Name → Bool := isAllowedCompiledLeanHelper)
    (aliasTargetViolation? : Name → Option String := fun _ => none) : V4CompiledReport := Id.run do
  let pol := V4Policy.ofModule moduleName
  let mut vs : Array Violation := #[]
  unless nameComponentsWellFormed .module moduleName do
    vs := vs.push { tag := "malformedModuleName", decl := moduleName,
                    detail := s!"module name {moduleName} is not a strict module name" }
  let (auth, autoVs) := moduleAuthenticatedAutos moduleName consts leanHelperOk
  vs := vs ++ autoVs
  let isAuth (n : Name) : Bool := auth.contains n || (pol.role != .target && externalAuto n)
  let mut okRefs : NameSet := {}
  for ci in consts do
    unless auth.contains ci.name do
      let (cvs, ok) := validateCompiledConstantV4 pol isAuth ci okRefs
        (isRealizedHelper ci) leanHelperOk
      vs := vs ++ cvs
      okRefs := ok
  for (a, t) in aliases do
    vs := vs ++ validateCompiledAliasV4 pol a t leanHelperOk aliasTargetViolation?
  return { ok := vs.isEmpty, declarations := consts.size, autoTactics := auth.size,
           aliases := aliases.size, violations := vs }

end Anneal.DottedNameAxiomAndReplayProto
/-! ## Section 6: Whole-module audits (shared by the `#guard_msgs` scans and the
request driver) -/

namespace Anneal.DottedNameAxiomAndReplayProto

open Lean

/-- Load modules at private level without extensions, as the production auditors
do. -/
def loadModules (roots : Array Name) (arts : NameMap ImportArtifacts := {}) : IO Environment :=
  importModules (roots.map fun n => { module := n }) {} (trustLevel := 0) (plugins := #[])
    (loadExts := false) (level := .private) (arts := arts)

def isToolchainModule (m : Name) : Bool :=
  nameComponentsWellFormed .module m &&
    (hasRootComponent "Init" m || hasRootComponent "Std" m || hasRootComponent "Lean" m)

def originModule? (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).bind fun idx => env.header.moduleNames[idx.toNat]?

/-- Every axiom reachable from `roots` (through the whole loaded environment),
with its origin module; `false` when the bounded traversal ran out of fuel. -/
def reachableAxioms (env : Environment) (roots : Array Name) : Array (Name × Name) × Bool :=
  Id.run do
    let fuel := env.header.moduleData.foldl (fun a d => a + d.constants.size) 0 + roots.size + 64
    let mut visited : NameSet := {}
    let mut pending : List Name := []
    for r in roots do
      unless visited.contains r do
        visited := visited.insert r
        pending := r :: pending
    let mut axioms : Array (Name × Name) := #[]
    let mut done := false
    for _ in [0:fuel] do
      match pending with
      | [] =>
        done := true
        break
      | n :: rest =>
        pending := rest
        let some ci := env.find? n | continue
        if ci matches .axiomInfo _ then
          axioms := axioms.push (n, (originModule? env n).getD .anonymous)
        for d in declUsedConstants ci do
          unless visited.contains d do
            visited := visited.insert d
            pending := d :: pending
    return (axioms.qsort (fun a b => a.1.toString < b.1.toString), done)

structure CompiledAuditReport where
  modules : Nat := 0
  declarations : Nat := 0
  companions : Nat := 0
  replayed : Nat := 0
  autoTactics : Nat := 0
  aliases : Nat := 0
  axioms : Array (Name × Name) := #[]
  violations : Array Violation := #[]

def CompiledAuditReport.ok (r : CompiledAuditReport) : Bool := r.violations.isEmpty

def CompiledAuditReport.reject (r : CompiledAuditReport) (tag : String) (decl : Name)
    (detail : String) : CompiledAuditReport :=
  { r with violations := r.violations.push { tag, decl, detail } }

def CompiledAuditReport.tags (r : CompiledAuditReport) : List String := violationTags r.violations

/-- Build a private extension name `_private.<modComps>.0.<tailComps>`. -/
def mkPrivateExtName (modComps tailComps : List String) : Name :=
  let head := Name.num (modComps.foldl Name.str (.str .anonymous "_private")) 0
  tailComps.foldl Name.str head

/-- Persistent extension recording `meta` declarations (`autoParam` tactics).
Admitted only in non-target modules, bounded by the authenticated `autoParam`
tactic count of the module (`arr.size ≤ rep.autoTactics`). -/
def metaExtName : Name :=
  mkPrivateExtName ["Lean", "Compiler", "MetaAttr"] ["Lean", "metaExt"]

/-- Fail-closed allowlist of persistent `.olean` extensions observed in benign
`Trusted` / `Anneal` modules. Any non-empty extension outside this allowlist
(init, extern, implemented_by, csimp, macro, elab, simproc, simprocDeclExt,
attributeExtension, parserExtension, delabAttribute, appUnexpanderAttribute,
forged extensions) is rejected structurally without relying on a denylist. -/
def allowedCompiledExtensions : List Name := [
  `Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt,
  `Lean.Compiler.LCNF.baseExt,
  `Lean.Compiler.LCNF.impureSigExt,
  `Lean.Compiler.LCNF.monoExt,
  `Lean.Compiler.LCNF.monoTypeExt,
  `Lean.Compiler.LCNF.specExtension,
  `Lean.Compiler.inlineAttrs,
  `Lean.Elab.PartialFixpoint.eqnInfoExt,
  `Lean.Elab.Structural.eqnInfoExt,
  `Lean.Elab.Term.elabAsElim,
  `Lean.Elab.WF.eqnInfoExt,
  `Lean.IR.declMapExt,
  `Lean.Meta.Ext.extExtension,
  `Lean.Meta.Grind.grindExt,
  `Lean.Meta.Match.Extension.extension,
  `Lean.Meta.Monotonicity.monotoneExt,
  `Lean.Meta.completionBlackListExt,
  `Lean.Meta.congrKindsExt,
  `Lean.Meta.instanceExtension,
  `Lean.Meta.matcherLikeExt,
  `Lean.Meta.simpExtension,
  `Lean.aliasExtension,
  `Lean.auxRecExt,
  `Lean.backwardDefeqAttr,
  `Lean.classExtension,
  `Lean.declRangeExt,
  `Lean.defeqAttr,
  `Lean.deprecatedModuleExt,
  `Lean.docStringExt,
  `Lean.matchPatternAttr,
  `Lean.noConfusionExt,
  `Lean.noncomputableExt,
  `Lean.projectionFnInfoExt,
  `Lean.protectedExt,
  mkPrivateExtName ["Lean", "AuxRecursor"] ["Lean", "sparseCasesOnExt"],
  mkPrivateExtName ["Lean", "Compiler", "LCNF", "MonoTypes"]
    ["Lean", "Compiler", "LCNF", "trivialStructureInfoExt"],
  mkPrivateExtName ["Lean", "Compiler", "LCNF", "Specialize"]
    ["Lean", "Compiler", "LCNF", "Specialize", "specCacheExt"],
  mkPrivateExtName ["Lean", "Compiler", "LCNF", "ToImpureType"]
    ["Lean", "Compiler", "LCNF", "ctorLayoutExt"],
  mkPrivateExtName ["Lean", "Compiler", "LCNF", "ToImpureType"]
    ["Lean", "Compiler", "LCNF", "impureTrivialStructureInfoExt"],
  mkPrivateExtName ["Lean", "Compiler", "LCNF", "ToImpureType"]
    ["Lean", "Compiler", "LCNF", "impureTypeExt"],
  mkPrivateExtName ["Lean", "Compiler", "ModPkgExt"] ["Lean", "modPkgExt"],
  mkPrivateExtName ["Lean", "DocString", "Extension"] ["Lean", "moduleDocExt"],
  mkPrivateExtName ["Lean", "ExtraModUses"] ["Lean", "extraModUses"],
  mkPrivateExtName ["Lean", "Meta", "Constructions", "SparseCasesOn"]
    ["Lean", "Meta", "sparseCasesOnInfoExt"],
  mkPrivateExtName ["Lean", "Meta", "MethodSpecs"] ["Lean", "methodSpecsAttr"],
  mkPrivateExtName ["Lean", "Namespace"] ["Lean", "namespacesExt"],
  mkPrivateExtName ["Lean", "Structure"] ["Lean", "structureExt"],
  mkPrivateExtName ["Lean", "Util", "CollectAxioms"] ["Lean", "exportedAxiomsExt"],
  `recExt,
  `reducibilityCore,
  `sineQueNon,
  `symbolFrequency]

/-- Run the V1–V4 reference validators over the compiled contents of `targets`
inside `env`. With `strictReplay`, every non-toolchain module of `env` must be a
target and all target declarations are kernel-replayed on the toolchain-only
base with the completeness post-check. -/
def auditCompiledModules (env : Environment) (targets : Array Name) (allowClassical : Bool)
    (strictReplay : Bool) : IO CompiledAuditReport := do
  let mut r : CompiledAuditReport := {}
  let mut idxs : Array (Name × Nat) := #[]
  for t in targets do
    match env.getModuleIdx? t with
    | some idx => idxs := idxs.push (t, idx.toNat)
    | none =>
      r := r.reject "missingModule" t s!"module {t} is not loaded"
  let targetSet : NameSet := targets.foldl (fun s t => s.insert t) {}
  -- V2 / V4: module, import, constant-table, extra-const, and extension checks.
  let mut cands : Array ConstantInfo := #[]
  let mut aliasTargets : Array Name := #[]
  let mut metaEntryCounts : Std.HashMap Name Nat := {}
  for (t, i) in idxs do
    let data := env.header.moduleData[i]!
    unless nameComponentsWellFormed .module t do
      r := r.reject "malformedModuleName" t s!"module name {t}"
    for imp in data.imports do
      unless nameComponentsWellFormed .module imp.module do
        r := r.reject "malformedModuleName" t
          s!"{t} imports the malformed module name {imp.module}"
      if isForbiddenImport imp.module then
        r := r.reject "forbiddenImport" t s!"{t} directly imports forbidden module {imp.module}"
    if data.constNames.size != data.constants.size then
      r := r.reject "malformedOleanTable" t
        s!"{t}: constNames.size ({data.constNames.size}) != constants.size ({data.constants.size})"
    else
      for k in [0:data.constants.size] do
        if data.constNames[k]! != data.constants[k]!.name then
          r := r.reject "malformedOleanTable" data.constants[k]!.name
            s!"{t}: constNames[{k}] ({data.constNames[k]!}) != constants[{k}].name"
    for ec in data.extraConstNames do
      unless nameComponentsWellFormed .compiledDecl ec do
        r := r.reject "malformedDeclName" ec
          s!"{ec}: extraConstNames entry is not component-wise well formed"
    let mut seenLocalConsts : NameSet := {}
    for ci in data.constants do
      if seenLocalConsts.contains ci.name then
        r := r.reject "malformedOleanTable" ci.name
          s!"{t}: duplicate constant {ci.name} in ModuleData.constants"
      else
        seenLocalConsts := seenLocalConsts.insert ci.name
      unless nameComponentsWellFormed .compiledDecl ci.name do
        r := r.reject "malformedDeclName" ci.name
          s!"{ci.name}: declaration name is not component-wise well formed"
    -- Scan raw `ModuleData.entries` fail-closed: reject duplicate extension
    -- keys (which silently shadow `getModuleEntries` in Lean 4.34.1) and any
    -- non-empty extension outside `allowedCompiledExtensions` (tracking
    -- `metaExt` separately against the authenticated `autoParam` count).
    let mut seenExts : NameSet := {}
    for (extName, arr) in data.entries do
      if seenExts.contains extName then
        r := r.reject "duplicateExtensionEntries" t
          s!"{t}: duplicate ModuleData.entries key {extName}"
      else
        seenExts := seenExts.insert extName
      if !arr.isEmpty then
        if extName == metaExtName then
          metaEntryCounts := metaEntryCounts.insert t (metaEntryCounts.getD t 0 + arr.size)
        else unless allowedCompiledExtensions.contains extName do
          r := r.reject "forbiddenCompiledExtension" t
            s!"{t}: non-empty unlisted extension {extName} ({arr.size} entries)"
    for (_, tgt) in aliasExtension.getModuleEntries env i do
      aliasTargets := aliasTargets.push tgt
    for ent in Meta.instanceExtension.ext.getModuleEntries env i do
      let ie := match ent with | .global a => a | .scoped _ a => a
      aliasTargets := aliasTargets ++ ie.val.getUsedConstants
      if let some gn := ie.globalName? then aliasTargets := aliasTargets.push gn
    for ent in Meta.simpExtension.ext.getModuleEntries env i do
      let se := match ent with | .global a => a | .scoped _ a => a
      match se with
      | .thm th => aliasTargets := aliasTargets ++ th.proof.getUsedConstants
      | .toUnfold n => aliasTargets := aliasTargets.push n
      | .toUnfoldThms n thms => aliasTargets := aliasTargets.push n ++ thms
    cands := cands ++ data.constants
  r := { r with modules := idxs.size, declarations := cands.size }
  -- V1: structured axiom policy over the reachable axioms (including alias
  -- targets and duplicate theorem copies).
  let copyRoots := (preReplaySafeFilter (fun _ => none) cands).theoremCopies.foldl
    (fun (acc : Array Name) c => acc ++ (declUsedConstants c).toArray) #[]
  let (axioms, closed) := reachableAxioms env (cands.map (·.name) ++ copyRoots ++ aliasTargets)
  unless closed do
    r := r.reject "auditFuelExhausted" .anonymous "axiom closure ran out of fuel"
  for (a, m) in axioms do
    unless structuredAxiomAllowed canonicalFoundationPolicy allowClassical a m do
      r := r.reject "unapprovedAxiom" a
        (s!"axiom {(nameToComponentsJson a).compress} from " ++
          s!"{(nameToComponentsJson m).compress} is outside the structured policy")
  r := { r with axioms }
  -- V3: hard pre-replay gate (and strict replay on request).
  let baseFind? (n : Name) : Option ConstantInfo :=
    match originModule? env n with
    | some m => if targetSet.contains m then none else env.find? n
    | none => none
  let pre := preReplaySafeFilter baseFind? cands
  r := { r with companions := pre.companions.size, violations := r.violations ++ pre.violations }
  if strictReplay && pre.violations.isEmpty then
    let foreign := env.header.moduleNames.filter fun m =>
      !targetSet.contains m && !isToolchainModule m
    if !foreign.isEmpty then
      r := r.reject "strictReplayNeedsClosedTargets" .anonymous
        s!"non-toolchain modules outside the target set: {foreign}"
    else
      let baseRoots := env.header.moduleNames.filter isToolchainModule
      let base ← loadModules baseRoots
      let rep ← strictReplayWithPostCheck base.toKernelEnv cands
      r := { r with replayed := rep.replayed, violations := r.violations ++ rep.violations }
  -- V4: authenticated autoParam helpers, references, reserved roots, export
  -- aliases. `leanHelperOk` checks `Init.*` provenance, safety, and type purity
  -- so non-`Init` `Lean.Sym.*` / `Lean.Grind.*` metaprogramming constants or
  -- `IO` order instances cannot ride the prefix allowlist.
  let leanHelperOk (n : Name) : Bool :=
    let u := stripRootAndPrivatePrefixes n
    if hasMalformedRootOrPrivate u || !isAllowedCompiledLeanHelper u then false
    else
      match originModule? env n, env.find? n with
      | some om, some ci =>
        nameComponentsWellFormed .module om && hasRootComponent "Init" om &&
          !ci.isUnsafe && (!(ci matches .opaqueInfo _) || u == `Lean.opaqueId) &&
          !(ci.type.getUsedConstants.any fun c =>
            let cu := stripRootAndPrivatePrefixes c
            hasMalformedRootOrPrivate cu ||
              (match normalizedRoot? cu with
               | some r =>
                 forbiddenEffectfulRoots.contains r ||
                   (r == "Lean" && !isAllowedCompiledLeanHelper cu)
               | none => true))
      | _, _ => false
  let mut auth : NameSet := {}
  for (t, i) in idxs do
    let (a, _) := moduleAuthenticatedAutos t env.header.moduleData[i]!.constants leanHelperOk
    auth := a.foldl (fun s n => s.insert n) auth
  let externalAuto (n : Name) : Bool :=
    auth.contains n ||
      (isAutoParamAuxName n &&
        (match originModule? env n, env.find? n with
         | some m, some (.defnInfo dv) =>
           isStdlibModStructured m && !isForbiddenImport m &&
             dv.safety == .safe && dv.levelParams.isEmpty &&
             dv.type == .const ``Lean.Syntax []
         | _, _ => false))
  let realizedTrustedHelper (ci : ConstantInfo) : Bool :=
    isRealizedHelperDeclOf (fun p =>
      match originModule? env p with
      | some m => moduleRoleOf m == .trusted
      | none => false) ci
  let aliasTargetViolation? (target : Name) : Option String :=
    match env.find? target with
    | none => some "alias target is absent from the loaded environment"
    | some ci =>
      if ci.isUnsafe || ci.isPartial then
        some s!"alias target {target} is unsafe/partial"
      else if ci matches .opaqueInfo _ then
        match env.find? (target.str "_unsafe_rec") with
        | some sib =>
          if sib.isPartial || sib.isUnsafe then
            some s!"alias target {target} is a partial-def opaque"
          else none
        | none => none
      else if ci matches .axiomInfo _ then
        let om := (originModule? env target).getD .anonymous
        if structuredAxiomAllowed canonicalFoundationPolicy allowClassical target om then none
        else some s!"alias target {target} is an unapproved axiom"
      else none
  for (t, i) in idxs do
    let data := env.header.moduleData[i]!
    let aliases := aliasExtension.getModuleEntries env i
    let rep := validateCompiledModuleV4 t data.constants aliases externalAuto
      realizedTrustedHelper leanHelperOk aliasTargetViolation?
    -- Validate every `instanceExtension` and `simpExtension` target constant:
    -- V2 well-formedness, forbidden pure/panic/namespace refs, and env safety
    -- (closing `attribute [simp] withPtrAddr` / `Array.mapMUnsafe` escapes).
    let checkExtTarget (extLabel : String) (inThm : Bool) (n : Name) (rAcc : CompiledAuditReport) :
        CompiledAuditReport :=
      if !nameComponentsWellFormed .compiledDecl n then
        rAcc.reject "forbiddenCompiledExtension" n
          s!"{t}: {extLabel} references malformed name {n}"
      else if let some (_, detail) := compiledRefViolation? inThm n leanHelperOk then
        rAcc.reject "forbiddenCompiledExtension" n
          s!"{t}: {extLabel} references forbidden constant {n} ({detail})"
      else if let some detail := aliasTargetViolation? n then
        rAcc.reject "forbiddenCompiledExtension" n
          s!"{t}: {extLabel} references unsafe/unapproved constant {n} ({detail})"
      else rAcc
    for ent in Meta.instanceExtension.ext.getModuleEntries env i do
      let ie := match ent with | .global a => a | .scoped _ a => a
      for n in ie.val.getUsedConstants do
        r := checkExtTarget "instanceExtension" false n r
      if let some gn := ie.globalName? then
        r := checkExtTarget "instanceExtension" false gn r
    for ent in Meta.simpExtension.ext.getModuleEntries env i do
      let se := match ent with | .global a => a | .scoped _ a => a
      match se with
      | .thm th =>
        for n in th.proof.getUsedConstants do
          r := checkExtTarget "simpExtension" true n r
      | .toUnfold n =>
        r := checkExtTarget "simpExtension" false n r
      | .toUnfoldThms n thms =>
        r := checkExtTarget "simpExtension" false n r
        for tn in thms do
          r := checkExtTarget "simpExtension" true tn r
    let metaCnt := metaEntryCounts.getD t 0
    -- Exact `metaExt` invariant (deduplicated by `NameSet` and using
    -- `leanHelperOk` so duplicate `data.constants` entries cannot inflate
    -- `taggedAuth.size` to hide a foreign `metaExt` tag).
    let (localAuth, _) := moduleAuthenticatedAutos t data.constants leanHelperOk
    let mut taggedLocalSet : NameSet := {}
    let mut taggedAuthSet : NameSet := {}
    for ci in data.constants do
      if isMarkedMeta env ci.name then
        taggedLocalSet := taggedLocalSet.insert ci.name
        if localAuth.contains ci.name then
          taggedAuthSet := taggedAuthSet.insert ci.name
    let taggedLocalCnt := taggedLocalSet.size
    let taggedAuthCnt := taggedAuthSet.size
    if metaCnt > 0 && (moduleRoleOf t == .target || metaCnt > rep.autoTactics ||
        metaCnt != taggedAuthCnt || taggedLocalCnt != taggedAuthCnt) then
      r := r.reject "forbiddenCompiledExtension" t
        (s!"{t}: disallowed metaExt entries ({metaCnt} entries, " ++
          s!"{taggedAuthCnt} tag local authenticated autoParam helpers, " ++
          s!"{taggedLocalCnt} tag local declarations)")
    r := { r with autoTactics := r.autoTactics + rep.autoTactics,
                  aliases := r.aliases + rep.aliases,
                  violations := r.violations ++ rep.violations.filter fun v =>
                    v.tag != "malformedDeclName" && v.tag != "malformedModuleName" }
  return r

end Anneal.DottedNameAxiomAndReplayProto
/-! ## Section 7: Request driver (used by the Python BEFORE/AFTER harness) -/

namespace Anneal.DottedNameAxiomAndReplayProto

open Lean

/-- Decode a name from a request: a JSON string must be a strict canonical
dotted name; a JSON array carries explicit components (strings and natural
numbers) so that the harness can describe forged shapes that no canonical string
denotes. -/
def nameOfJson? (j : Json) : Option Name :=
  match j with
  | .str s => parseCanonicalName? s
  | .arr xs =>
    (xs.toList.mapM fun (x : Json) =>
      match x with
      | Json.str s => some (NameComponent.str s)
      | Json.num n =>
        if n.exponent == 0 && n.mantissa ≥ 0 then some (NameComponent.num n.mantissa.toNat)
        else none
      | _ => none).map structuredComponentsToName
  | _ => none

def violationsJson (vs : Array Violation) : Json :=
  Json.arr (vs.map fun v => Json.mkObj [
    ("tag", Json.str v.tag), ("declaration", nameToComponentsJson v.decl),
    ("detail", Json.str v.detail)])

def tagCountsJson (vs : Array Violation) : Json :=
  let counts := vs.foldl
    (fun (m : Std.HashMap String Nat) v => m.insert v.tag (m.getD v.tag 0 + 1)) {}
  Json.mkObj ((counts.toArray.qsort (fun a b => a.1 < b.1)).toList.map fun (t, c) =>
    (t, Json.num (JsonNumber.fromNat c)))

def tagsJson (tags : List String) : Json := Json.arr (tags.map Json.str).toArray

/-- One reached axiom, with its structured verdict next to the flat-string
oracles. -/
def axiomVerdictJson (allowClassical : Bool) (a m : Name) : Json :=
  Json.mkObj [
    ("axiomComponents", nameToComponentsJson a),
    ("moduleComponents", nameToComponentsJson m),
    ("flatEscaped", Json.str (flatEscapedKey a)),
    ("flatUnescaped", Json.str (flatUnescapedKey a)),
    ("structuredAllowed",
      Json.bool (structuredAxiomAllowed canonicalFoundationPolicy allowClassical a m)),
    ("flatEscapedPairAllowed", Json.bool (flatEscapedAxiomAllowed flatFoundationPolicy a m)),
    ("flatUnescapedPairAllowed", Json.bool (flatUnescapedAxiomAllowed flatFoundationPolicy a m)),
    ("flatUnescapedNameOnlyAllowed",
      Json.bool (flatFoundationPolicy.any fun (n, _) => n == flatUnescapedKey a))]

def errorResponse (tag detail : String) : Json :=
  Json.mkObj [("ok", Json.bool false), ("tags", tagsJson [tag]),
    ("violations", violationsJson #[{ tag, decl := .anonymous, detail }])]

/-- `audit-olean`: load compiled artifacts and run the V1–V4 compiled-module
validators. -/
def opAuditOlean (j : Json) : IO Json := do
  let modsJ := (j.getObjValAs? (Array Json) "modules").toOption.getD #[]
  let artsJ := (j.getObjValAs? (Array (Json × String)) "artifacts").toOption.getD #[]
  let allowClassical := (j.getObjValAs? Bool "allowClassical").toOption.getD true
  let strictReplay := (j.getObjValAs? Bool "strictReplay").toOption.getD true
  let some mods := modsJ.toList.mapM nameOfJson?
    | return errorResponse "malformedRequestName" "module name is not a canonical or component name"
  let mut arts : NameMap ImportArtifacts := {}
  for (nj, path) in artsJ do
    let some n := nameOfJson? nj
      | return errorResponse "malformedRequestName"
          "artifact name is not a canonical or component name"
    arts := arts.insert n (.ofArrays #[#[System.FilePath.mk path], #[]])
  let env ← try
      loadModules mods.toArray arts
    catch e =>
      return errorResponse "environmentLoadFailed" (toString e)
  let r ← auditCompiledModules env mods.toArray allowClassical strictReplay
  return Json.mkObj [
    ("ok", Json.bool r.ok), ("tags", tagsJson r.tags),
    ("modules", Json.num (JsonNumber.fromNat r.modules)),
    ("declarations", Json.num (JsonNumber.fromNat r.declarations)),
    ("companions", Json.num (JsonNumber.fromNat r.companions)),
    ("replayed", Json.num (JsonNumber.fromNat r.replayed)),
    ("autoTactics", Json.num (JsonNumber.fromNat r.autoTactics)),
    ("aliases", Json.num (JsonNumber.fromNat r.aliases)),
    ("axioms", Json.arr (r.axioms.map fun (a, m) => axiomVerdictJson allowClassical a m)),
    ("tagCounts", tagCountsJson r.violations),
    ("violations", violationsJson r.violations)]

/-- `audit-source`: run `validateSourceSyntaxV4` on one source file. -/
def opAuditSource (env : Environment) (j : Json) : IO Json := do
  let some moduleName := (j.getObjVal? "module").toOption.bind nameOfJson?
    | return errorResponse "malformedRequestName" "module name is not a canonical or component name"
  let some path := (j.getObjValAs? String "path").toOption
    | return errorResponse "malformedRequest" "missing path"
  let text ← IO.FS.readFile path
  let r ← validateSourceSyntaxV4 env moduleName text
  return Json.mkObj [
    ("ok", Json.bool r.ok), ("parsed", Json.bool r.parsed),
    ("commands", Json.num (JsonNumber.fromNat r.commands)),
    ("tags", tagsJson r.tags), ("tagCounts", tagCountsJson r.violations),
    ("violations", violationsJson r.violations)]

def falseConst : Expr := mkConst ``False

def natConst : Expr := mkConst ``Nat

def natZeroConst : Expr := mkConst ``Nat.zero

def mkDefn (n : Name) (type value : Expr) (safety : DefinitionSafety) : ConstantInfo :=
  .defnInfo { name := n, levelParams := [], type, value, hints := .opaque, safety }

def mkAxiom (n : Name) (type : Expr) (isUnsafe : Bool := false) : ConstantInfo :=
  .axiomInfo { name := n, levelParams := [], type, isUnsafe }

def mkOpaque (n : Name) (type value : Expr) (isUnsafe : Bool) : ConstantInfo :=
  .opaqueInfo { name := n, levelParams := [], type, value, isUnsafe }

def mkThm (n : Name) (type value : Expr) : ConstantInfo :=
  .thmInfo { name := n, levelParams := [], type, value }

def syntaxConst : Expr := mkConst ``Lean.Syntax

def mkNameLit (comps : List String) : Expr :=
  comps.foldl (fun acc s => mkApp2 (mkConst ``Lean.Name.mkStr) acc (mkStrLit s))
    (mkConst ``Lean.Name.anonymous)

def mkPrivateNameLit (modComps : List String) (idx : Nat) (userComps : List String) : Expr :=
  let base := mkApp2 (mkConst ``Lean.Name.mkNum)
    (mkNameLit ("_private" :: modComps)) (.lit (.natVal idx))
  userComps.foldl (fun acc s => mkApp2 (mkConst ``Lean.Name.mkStr) acc (mkStrLit s)) base

def mkArrayLit (xs : List Expr) : Expr :=
  xs.foldl (fun acc x => mkApp3 (mkConst ``Array.push [.zero]) syntaxConst acc x)
    (mkApp (mkConst ``Array.empty [.zero]) syntaxConst)

def mkNodeLit (kind : List String) (children : List Expr) : Expr :=
  mkApp3 (mkConst ``Lean.Syntax.node) (mkConst ``Lean.SourceInfo.none) (mkNameLit kind)
    (mkArrayLit children)

def mkAtomLit (s : String) : Expr := mkApp (mkConst ``Lean.mkAtom) (mkStrLit s)

def mkIdentLit (comps : List String) : Expr :=
  mkApp4 (mkConst ``Lean.Syntax.ident) (mkConst ``Lean.SourceInfo.none)
    (mkApp (mkConst ``String.toRawSubstring) (mkStrLit (".".intercalate comps)))
    (mkNameLit comps) (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Lean.Syntax.Preresolved))

def mkPreresolvedIdentLit (comps : List String) (pre : Expr) : Expr :=
  mkApp4 (mkConst ``Lean.Syntax.ident) (mkConst ``Lean.SourceInfo.none)
    (mkApp (mkConst ``String.toRawSubstring) (mkStrLit (".".intercalate comps)))
    (mkNameLit comps)
    (mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Lean.Syntax.Preresolved) pre
      (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Lean.Syntax.Preresolved)))

def mkPreresolvedDecl (target : Expr) : Expr :=
  mkApp2 (mkConst ``Lean.Syntax.Preresolved.decl) target
    (mkApp (mkConst ``List.nil [.zero]) (mkConst ``String))

def mkPreresolvedNamespace (ns : Expr) : Expr :=
  mkApp (mkConst ``Lean.Syntax.Preresolved.namespace) ns

def mkStringListLit (xs : List String) : Expr :=
  xs.foldr (fun s acc => mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``String) (mkStrLit s) acc)
    (mkApp (mkConst ``List.nil [.zero]) (mkConst ``String))

def mkPreresolvedDeclFields (target : Expr) (fields : List String) : Expr :=
  mkApp2 (mkConst ``Lean.Syntax.Preresolved.decl) target (mkStringListLit fields)

/-- A literal `by <tactic>` block. -/
def mkTacticBlock (tactic : Expr) : Expr :=
  mkNodeLit ["Lean", "Parser", "Tactic", "tacticSeq"] [tactic]

def omegaTactic : Expr := mkNodeLit ["Lean", "Parser", "Tactic", "omega"] [mkAtomLit "omega"]

def autoName (owner : Name) : Name := .str owner "_auto_1"

def mkAuto (owner : Name) (value : Expr) : ConstantInfo :=
  .defnInfo { name := autoName owner, levelParams := [], type := syntaxConst, value,
              hints := .opaque, safety := .safe }

/-- A one-constructor inductive `ind : Type` whose stored constructor carries
`ctorType`. -/
def mkInductWithCtor (ind ctor : Name) (ctorType : Expr) (ctorUnsafe : Bool) (numFields : Nat) :
    List ConstantInfo := [
  .inductInfo { name := ind, levelParams := [], type := .sort (.succ .zero), numParams := 0,
                numIndices := 0, all := [ind], ctors := [ctor], numNested := 0, isRec := false,
                isUnsafe := false, isReflexive := false },
  .ctorInfo { name := ctor, levelParams := [], type := ctorType, induct := ind, cidx := 0,
              numParams := 0, numFields, isUnsafe := ctorUnsafe }]

/-- A safe inductive + safe constructor paired with a forged `isUnsafe := true`
recursor whose type and reduction rule carry `False` (`replay` silently skips
checking the unsafe recursor and returns `.ok`). -/
def mkInductWithForgedUnsafeRec (ind ctor recN : Name) : List ConstantInfo := [
  .inductInfo { name := ind, levelParams := [], type := .sort (.succ .zero), numParams := 0,
                numIndices := 0, all := [ind], ctors := [ctor], numNested := 0, isRec := false,
                isUnsafe := false, isReflexive := false },
  .ctorInfo { name := ctor, levelParams := [], type := mkConst ind, induct := ind, cidx := 0,
              numParams := 0, numFields := 0, isUnsafe := false },
  .recInfo { name := recN, levelParams := [`u], type := falseConst, all := [ind],
             numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1,
             rules := [{ ctor := ctor, nfields := 0, rhs := falseConst }],
             k := false, isUnsafe := true }]

/-- Forged module contents that no Lean elaborator would emit (tampered `.olean`
payloads). -/
def forgedModules : List (Name × List ConstantInfo) := [
  (`V1ForgedGuillemetAxioms, [
    mkAxiom (.str .anonymous "Quot.sound") falseConst,
    mkAxiom (.str .anonymous "«Quot.sound»") falseConst,
    mkThm `v1ForgedUsesDotted falseConst (mkConst (.str .anonymous "Quot.sound"))]),
  (`V2ForgedNumericNames, [
    mkDefn (.num (.str .anonymous "Assumptions") 0) natConst natZeroConst .safe,
    mkDefn (.num (.str .anonymous "Proof") 0) natConst natZeroConst .safe,
    mkDefn (.str .anonymous "") natConst natZeroConst .safe,
    mkDefn (.str .anonymous "Init.Evil✝") natConst natZeroConst .safe,
    mkDefn (.str (.str .anonymous "Foo") "..") natConst natZeroConst .safe,
    mkDefn (.str .anonymous "nul\x00byte") natConst natZeroConst .safe]),
  (`V3ForgedIllTypedUnsafe, [
    mkDefn `forgedUnsafe falseConst natZeroConst .unsafe,
    mkDefn `forgedHonest natConst natZeroConst .safe]),
  (`V3ForgedIllTypedPartial, [
    mkDefn `forgedPartial falseConst (mkConst `forgedPartial) .partial]),
  (`V3ForgedCompanion, [
    mkDefn `forgedParent natConst natZeroConst .safe,
    mkDefn (.str `forgedParent "_unsafe_rec") falseConst
      (mkConst (.str `forgedParent "_unsafe_rec")) .partial]),
  (`V3ForgedForeignCompanion, [
    mkDefn `forgedNonRec (.forallE `n natConst natConst .default)
      (.lam `n natConst (.bvar 0) .default) .safe,
    mkDefn (.str `forgedNonRec "_unsafe_rec") (.forallE `n natConst natConst .default)
      (.lam `n natConst (mkApp (mkConst (.str `evilForeign "_unsafe_rec")) (.bvar 0)) .default)
      .partial]),
  (`V3ForgedIllTypedCompanion, [
    mkDefn `forgedIllParent (.forallE `n natConst natConst .default)
      (.lam `n natConst (.bvar 0) .default) .safe,
    mkDefn (.str `forgedIllParent "_unsafe_rec") (.forallE `n natConst natConst .default)
      (mkApp (mkConst (.str `forgedIllParent "_unsafe_rec")) (mkStrLit "ILL_TYPED")) .partial]),
  (`V3ForgedUnsafeCtor,
    mkInductWithCtor `ForgedT `ForgedT.mk (.forallE `n natConst (mkConst `ForgedT) .default)
      true 0),
  (`V3ForgedUnsafeRec,
    mkInductWithForgedUnsafeRec `ForgedRecT `ForgedRecT.mk `ForgedRecT.rec),
  (`V3ForgedUnsafeAxiomOpaque, [
    mkAxiom `forgedUnsafeAxiom falseConst true,
    mkOpaque `forgedUnsafeOpaque falseConst natZeroConst true]),
  (`V4ForgedRootPrivateNames, [
    mkDefn (.str (.str (.str .anonymous "_root_") "Proof") "viaLiteralRoot") natConst natZeroConst
      .safe,
    mkDefn (.str (.str (.num (.str (.str (.str (.num (.str (.str .anonymous "_private")
      "V4ForgedRootPrivateNames") 0) "_root_") "_private") "Other") 7) "Expected") "multiLayer")
      natConst natZeroConst .safe,
    mkDefn (.str (.str (.str .anonymous "_private") "Spec") "noIndex") natConst natZeroConst .safe,
    mkDefn (.str (.str (.str .anonymous "Workspace") "_root_") "embedded") natConst natZeroConst
      .safe]),
  (`Anneal.V4ForgedAutoSquat, [
    mkAuto `Proof.squat (mkTacticBlock omegaTactic),
    mkAuto `Lean.Elab.squat (mkTacticBlock omegaTactic)]),
  (`Anneal.V4ForgedAutoPreresolved, [
    mkAuto `Anneal.V4ForgedAutoPreresolved.f
      (mkTacticBlock (mkNodeLit ["Lean", "Parser", "Tactic", "exact"]
        [mkAtomLit "exact", mkPreresolvedIdentLit ["x"] (mkPreresolvedDecl (mkNameLit ["autoParam"]))])),
    mkAuto `Anneal.V4ForgedAutoPreresolved.g
      (mkTacticBlock (mkNodeLit ["Lean", "Parser", "Tactic", "exact"]
        [mkAtomLit "exact",
         mkPreresolvedIdentLit ["y"]
           (mkPreresolvedDecl (mkPrivateNameLit ["Lean", "Elab"] 0 ["benign"]))]))]),
  (`Anneal.V4ForgedAutoSmuggle, [
    mkAuto `Anneal.V4ForgedAutoSmuggle.hyg
      (mkNodeLit ["hygieneInfo"]
        [mkNodeLit ["Lean", "Parser", "Tactic", "nativeDecide"]
          [mkAtomLit ("native" ++ "_decide")]]),
    mkAuto `Anneal.V4ForgedAutoSmuggle.preNs
      (mkTacticBlock (mkNodeLit ["Lean", "Parser", "Tactic", "exact"]
        [mkAtomLit "exact",
         mkPreresolvedIdentLit ["Async", "block"] (mkPreresolvedNamespace (mkNameLit ["Std"]))])),
    mkAuto `Anneal.V4ForgedAutoSmuggle.preField
      (mkTacticBlock (mkNodeLit ["Lean", "Parser", "Tactic", "exact"]
        [mkAtomLit "exact",
         mkPreresolvedIdentLit ["x"]
           (mkPreresolvedDeclFields (mkNameLit ["Nat"]) ["head!"])]))])]

/-- `forge`: write the forged `.olean` payloads into `dir`. Also writes
`V4ForgedBadImportAndTable` (forged direct `Init.System.FilePath` import +
malformed `extraConstNames` entry) and, when `shadowAliasFrom`
(`[modName, oleanPath]`) is supplied, `V4ForgedShadowedAlias` (the alias
entries of `modName` shadowed by a trailing empty `(Lean.aliasExtension, #[])`
pair). -/
def opForge (j : Json) : IO Json := do
  let some dir := (j.getObjValAs? String "dir").toOption
    | return errorResponse "malformedRequest" "missing dir"
  let mut out : Array Json := #[]
  for (modName, consts) in forgedModules do
    let rel := modName.components.foldl (fun p c => p / c.toString) (System.FilePath.mk dir)
    let path := rel.withExtension "olean"
    if let some parent := path.parent then
      IO.FS.createDirAll parent
    let data : ModuleData := {
      isModule := false
      imports := #[
        { module := `Init.Core, importAll := false, isExported := true, isMeta := false }]
      constNames := (consts.map (·.name)).toArray
      constants := consts.toArray
      extraConstNames := #[]
      entries := #[] }
    saveModuleData path modName data
    out := out.push (Json.mkObj [("module", Json.str modName.toString),
      ("path", Json.str path.toString),
      ("declarations", Json.arr (consts.map fun c => nameToComponentsJson c.name).toArray)])
  -- Forged direct `Init.System.FilePath` import + malformed `extraConstNames`
  -- entry.
  let badImpMod := `V4ForgedBadImportAndTable
  let badImpPath := (System.FilePath.mk dir / "V4ForgedBadImportAndTable").withExtension "olean"
  let badImpConsts := #[mkDefn `V4ForgedBadImportAndTable.ok natConst natZeroConst .safe]
  let badImpData : ModuleData := {
    isModule := false
    imports := #[
      { module := `Init.Core, importAll := false, isExported := true, isMeta := false },
      { module := `Init.System.FilePath, importAll := false, isExported := true, isMeta := false }]
    constNames := #[`V4ForgedBadImportAndTable.ok]
    constants := badImpConsts
    extraConstNames := #[Name.str .anonymous "Init.Evil"]
    entries := #[] }
  saveModuleData badImpPath badImpMod badImpData
  out := out.push (Json.mkObj [("module", Json.str badImpMod.toString),
    ("path", Json.str badImpPath.toString),
    ("declarations", Json.arr #[nameToComponentsJson `V4ForgedBadImportAndTable.ok])])
  -- Optionally forge `V4ForgedShadowedAlias`: copy `entries` from a compiled
  -- alias module and append `(Lean.aliasExtension, #[])` to shadow
  -- `aliasExtension.getModuleEntries`.
  if let .ok pair := j.getObjValAs? (String × String) "shadowAliasFrom" then
    let some srcMod := parseCanonicalName? pair.1
      | return errorResponse "malformedRequestName" "bad shadowAliasFrom module"
    let arts : NameMap ImportArtifacts :=
      ({} : NameMap ImportArtifacts).insert srcMod (.ofArrays #[#[System.FilePath.mk pair.2], #[]])
    let srcEnv ← loadModules #[srcMod] arts
    if let some idx := srcEnv.getModuleIdx? srcMod then
      let srcData := srcEnv.header.moduleData[idx.toNat]!
      let shadowMod := `V4ForgedShadowedAlias
      let shadowPath := (System.FilePath.mk dir / "V4ForgedShadowedAlias").withExtension "olean"
      let shadowData : ModuleData := {
        isModule := false
        imports := #[
          { module := `Init.Core, importAll := false, isExported := true, isMeta := false }]
        constNames := #[`V4ForgedShadowedAlias.benign]
        constants := #[mkDefn `V4ForgedShadowedAlias.benign natConst natZeroConst .safe]
        extraConstNames := #[]
        entries := (srcData.entries.filter fun (en, _) => en == aliasExtension.name).push
          (aliasExtension.name, #[]) }
      saveModuleData shadowPath shadowMod shadowData
      out := out.push (Json.mkObj [("module", Json.str shadowMod.toString),
        ("path", Json.str shadowPath.toString),
        ("declarations", Json.arr #[nameToComponentsJson `V4ForgedShadowedAlias.benign])])
  -- Optionally forge `V4ForgedSmuggledExtensions`: copy the persistent
  -- `simprocDeclExt` entries of a compiled donor module (which needs
  -- `import Lean`) into a module that imports only `Init.Core`, so no
  -- forbidden import gives it away.
  if let .ok pair := j.getObjValAs? (String × String) "smuggleExtensionsFrom" then
    let some srcMod := parseCanonicalName? pair.1
      | return errorResponse "malformedRequestName" "bad smuggleExtensionsFrom module"
    let arts : NameMap ImportArtifacts :=
      ({} : NameMap ImportArtifacts).insert srcMod (.ofArrays #[#[System.FilePath.mk pair.2], #[]])
    let srcEnv ← loadModules #[srcMod] arts
    if let some idx := srcEnv.getModuleIdx? srcMod then
      let srcData := srcEnv.header.moduleData[idx.toNat]!
      let smuggled := srcData.entries.filter fun (en, arr) =>
        en == `Lean.Meta.Simp.simprocDeclExt && !arr.isEmpty
      let modName := `V4ForgedSmuggledExtensions
      let path := (System.FilePath.mk dir / "V4ForgedSmuggledExtensions").withExtension "olean"
      let data : ModuleData := {
        isModule := false
        imports := #[
          { module := `Init.Core, importAll := false, isExported := true, isMeta := false }]
        constNames := #[`V4ForgedSmuggledExtensions.benign]
        constants := #[mkDefn `V4ForgedSmuggledExtensions.benign natConst natZeroConst .safe]
        extraConstNames := #[]
        entries := smuggled }
      saveModuleData path modName data
      out := out.push (Json.mkObj [("module", Json.str modName.toString),
        ("path", Json.str path.toString),
        ("smuggledExtensions", Json.num (JsonNumber.fromNat smuggled.size)),
        ("declarations", Json.arr #[nameToComponentsJson `V4ForgedSmuggledExtensions.benign])])
      -- Also forge `V4ForgedUnlistedExtension`: copy `delabAttribute` (unlisted
      -- in any denylist) and `metaExt` (forbidden in target-role modules) from
      -- the donor module into a module importing only `Init.Core`.
      let unlisted := srcData.entries.filter fun (en, arr) =>
        (en == `Lean.PrettyPrinter.Delaborator.delabAttribute || en == metaExtName) &&
          !arr.isEmpty
      let unMod := `V4ForgedUnlistedExtension
      let unPath := (System.FilePath.mk dir / "V4ForgedUnlistedExtension").withExtension "olean"
      let unData : ModuleData := {
        isModule := false
        imports := #[
          { module := `Init.Core, importAll := false, isExported := true, isMeta := false }]
        constNames := #[`V4ForgedUnlistedExtension.benign]
        constants := #[mkDefn `V4ForgedUnlistedExtension.benign natConst natZeroConst .safe]
        extraConstNames := #[]
        entries := unlisted }
      saveModuleData unPath unMod unData
      out := out.push (Json.mkObj [("module", Json.str unMod.toString),
        ("path", Json.str unPath.toString),
        ("unlistedExtensions", Json.num (JsonNumber.fromNat unlisted.size)),
        ("declarations", Json.arr #[nameToComponentsJson `V4ForgedUnlistedExtension.benign])])
      -- A3: forge `Anneal.V4ForgedMetaTagSmuggle`, a theory-role copy of a
      -- compiled module with authenticated `autoParam` helpers whose own
      -- `metaExt` entries are replaced by the donor's (which tag a foreign
      -- declaration). The entry count stays within the helper count.
      if let .ok host := j.getObjValAs? (String × String) "metaTagHost" then
        let some hostMod := parseCanonicalName? host.1
          | return errorResponse "malformedRequestName" "bad metaTagHost module"
        let hostArts : NameMap ImportArtifacts :=
          ({} : NameMap ImportArtifacts).insert hostMod
            (.ofArrays #[#[System.FilePath.mk host.2], #[]])
        let hostEnv ← loadModules #[hostMod] hostArts
        if let some hIdx := hostEnv.getModuleIdx? hostMod then
          let hostData := hostEnv.header.moduleData[hIdx.toNat]!
          let donorMeta := srcData.entries.filter fun (en, arr) =>
            en == metaExtName && !arr.isEmpty
          let mtMod := `Anneal.V4ForgedMetaTagSmuggle
          let mtPath := (System.FilePath.mk dir / "Anneal" / "V4ForgedMetaTagSmuggle").withExtension
            "olean"
          IO.FS.createDirAll (System.FilePath.mk dir / "Anneal")
          let mtData : ModuleData := {
            hostData with
            entries := (hostData.entries.filter fun (en, _) => en != metaExtName) ++ donorMeta }
          saveModuleData mtPath mtMod mtData
          out := out.push (Json.mkObj [("module", Json.str mtMod.toString),
            ("path", Json.str mtPath.toString),
            ("declarations", Json.arr (hostData.constNames.map nameToComponentsJson))])
  return Json.mkObj [("ok", Json.bool true), ("modules", Json.arr out)]

/-- `name-probe`: renderings and structured verdicts of explicitly forged names.
-/
def opNameProbe (j : Json) : IO Json := do
  let namesJ := (j.getObjValAs? (Array Json) "names").toOption.getD #[]
  let mut out : Array Json := #[]
  for nj in namesJ do
    let some n := nameOfJson? nj
      | out := out.push (Json.mkObj [("decoded", Json.bool false)])
    let tier (t : NameTier) : Json := Json.bool (nameComponentsWellFormed t n)
    out := out.push (Json.mkObj [
      ("decoded", Json.bool true),
      ("components", nameToComponentsJson n),
      ("escaped", Json.str (n.toString)),
      ("unescaped", Json.str (n.toString (escape := false))),
      ("toJson", toJson n),
      ("toNameRoundTrip", Json.bool (n.toString.toName == n)),
      ("moduleTier", tier .module), ("optionTier", tier .option),
      ("userDeclTier", tier .userDecl), ("compiledDeclTier", tier .compiledDecl),
      ("isStdlibModStructured", Json.bool (isStdlibModStructured n)),
      ("isAssumptionsModStructured", Json.bool (isAssumptionsModStructured n)),
      ("isProofModStructured", Json.bool (isProofModStructured n)),
      ("isAllowedOptionStructured", Json.bool (isAllowedOptionStructured n)),
      ("isNativeDecideStructured", Json.bool (isNativeDecideStructured n)),
      ("isReservedTargetRoot", Json.bool (isReservedTargetRoot n)),
      ("normalized", nameToComponentsJson (stripRootAndPrivatePrefixes n)),
      ("safeModRelPath", match safeModRelPath? n with
        | some p => Json.str p
        | none => Json.null)])
  return Json.mkObj [("ok", Json.bool true), ("names", Json.arr out)]

/-! ### V3 in-memory replay witnesses (shared by the `#guard_msgs` suite and the
driver) -/

def natToNat : Expr := .forallE `n natConst natConst .default

/-- `fun n => f n` for a constant `f : Nat → Nat`. -/
def etaCall (f : Name) : Expr := .lam `n natConst (mkApp (mkConst f) (.bvar 0)) .default

/-- Labelled candidate sets for `Lean.Kernel.Environment.replay`. -/
def v3Witnesses : List (String × List ConstantInfo) := [
  ("safe-def-control", [mkDefn `v3GoodDef natConst natZeroConst .safe]),
  ("safe-ill-typed-def-control", [mkDefn `v3IllTypedSafe falseConst natZeroConst .safe]),
  ("unsafe-ill-typed-def", [mkDefn `v3BadUnsafe falseConst natZeroConst .unsafe]),
  ("partial-ill-typed-def", [mkDefn `v3BadPartial falseConst (mkConst `v3BadPartial) .partial]),
  ("unsafe-axiom", [mkAxiom `v3BadAxiom falseConst true]),
  ("unsafe-opaque", [mkOpaque `v3BadOpaque falseConst natZeroConst true]),
  ("unsafe-inductive-family", [
    .inductInfo { name := `V3BadInd, levelParams := [], type := .sort (.succ .zero),
                  numParams := 0, numIndices := 0, all := [`V3BadInd], ctors := [`V3BadInd.mk],
                  numNested := 0, isRec := false, isUnsafe := true, isReflexive := false },
    .ctorInfo { name := `V3BadInd.mk, levelParams := [], type := mkConst `V3BadInd,
                induct := `V3BadInd, cidx := 0, numParams := 0, numFields := 0,
                isUnsafe := true }]),
  ("safe-inductive-with-forged-unsafe-ctor",
    mkInductWithCtor `V3ForgedT `V3ForgedT.mk
      (.forallE `n natConst (mkConst `V3ForgedT) .default) true 0),
  ("safe-inductive-with-forged-unsafe-rec",
    mkInductWithForgedUnsafeRec `V3ForgedRec `V3ForgedRec.mk `V3ForgedRec.rec),
  ("safe-theorem-using-skipped-unsafe", [
    mkDefn `v3SkippedUnsafe falseConst natZeroConst .unsafe,
    mkThm `v3UsesSkipped falseConst (mkConst `v3SkippedUnsafe)]),
  ("real-partial-def-shape", [
    mkOpaque `v3PartialDef natConst natZeroConst false,
    mkDefn (.str `v3PartialDef "_unsafe_rec") natConst
      (mkConst (.str `v3PartialDef "_unsafe_rec")) .partial]),
  ("genuine-companion-control", [
    mkDefn `v3Total natToNat (.lam `n natConst (.bvar 0) .default) .safe,
    mkDefn (.str `v3Total "_unsafe_rec") natToNat (etaCall (.str `v3Total "_unsafe_rec"))
      .partial]),
  ("forged-companion-type-mismatch", [
    mkDefn `v3Parent natConst natZeroConst .safe,
    mkDefn (.str `v3Parent "_unsafe_rec") falseConst (mkConst (.str `v3Parent "_unsafe_rec"))
      .partial]),
  ("forged-companion-of-unsafe-parent", [
    mkDefn `v3UnsafeParent natToNat (.lam `n natConst (.bvar 0) .default) .unsafe,
    mkDefn (.str `v3UnsafeParent "_unsafe_rec") natToNat
      (etaCall (.str `v3UnsafeParent "_unsafe_rec")) .partial]),
  ("forged-companion-foreign-unsafe-rec", [
    mkDefn `v3ForeignParent natToNat (.lam `n natConst (.bvar 0) .default) .safe,
    mkDefn (.str `v3ForeignParent "_unsafe_rec") natToNat
      (etaCall (.str `evilForeign "_unsafe_rec")) .partial]),
  ("forged-companion-open-expr", [
    mkDefn `v3OpenParent natToNat (.lam `n natConst (.bvar 0) .default) .safe,
    mkDefn (.str `v3OpenParent "_unsafe_rec") natToNat
      (.lam `n natConst (mkApp (mkConst (.str `v3OpenParent "_unsafe_rec")) (.bvar 9)) .default)
      .partial]),
  ("forged-companion-ill-typed", [
    mkDefn `v3IllParent natToNat (.lam `n natConst (.bvar 0) .default) .safe,
    mkDefn (.str `v3IllParent "_unsafe_rec") natToNat
      (mkApp (mkConst (.str `v3IllParent "_unsafe_rec")) (mkStrLit "ILL_TYPED")) .partial]),
  ("forged-companion-undeclared-level", [
    mkDefn `v3UnivParent natToNat (.lam `n natConst (.bvar 0) .default) .safe,
    mkDefn (.str `v3UnivParent "_unsafe_rec") natToNat
      (.lam `n natConst
        (mkApp (mkConst (.str `v3UnivParent "_unsafe_rec") [.param `bogus_u]) (.bvar 0)) .default)
      .partial]),
  ("theorem-copy-undeclared-level-param", [
    mkThm `v3DupLevelThm (mkConst ``True) (mkConst ``True.intro),
    mkThm `v3DupLevelThm (mkConst ``True)
      (mkApp
        (.lam `u (mkConst ``PUnit [Level.succ (.param `bogus)]) (mkConst ``True.intro) .default)
        (mkConst ``PUnit.unit [Level.succ (.param `bogus)]))])]

/-- A theorem that already exists in the base environment, re-submitted with a
bogus proof: `replay` returns without sending it to the kernel. -/
def v3DuplicateTheoremWitness (base : Kernel.Environment) : List ConstantInfo :=
  match base.find? ``Nat.add_comm with
  | some ci => [mkThm ``Nat.add_comm ci.type natZeroConst]
  | none => []

/-- An inductive that lists a constructor absent from the candidates (`replay`
dereferences it with `newConstants[n]!`); only the gate is exercised on this
shape. -/
def v3DanglingInductiveWitness : List ConstantInfo := [
  .inductInfo { name := `V3Dangling, levelParams := [], type := .sort (.succ .zero),
                numParams := 0, numIndices := 0, all := [`V3Dangling],
                ctors := [`V3Dangling.missing], numNested := 0, isRec := false,
                isUnsafe := false, isReflexive := false }]

def replayRowText (label : String) (naive : NaiveReplayObservation) (strict : StrictReplayReport) :
    String :=
  s!"{label}: BEFORE accepted={naive.accepted} silentlyDropped={naive.silentlyDropped} " ++
    s!"silentlyMismatched={naive.silentlyMismatched} | AFTER ok={strict.ok} " ++
    s!"replayed={strict.replayed} companions={strict.companions} tags={strict.tags}"

/-- Run every witness through the bare `replay` (BEFORE) and the strict replay
(AFTER). -/
def replayRows (base : Kernel.Environment) :
    IO (Array (String × NaiveReplayObservation × StrictReplayReport)) := do
  let mut rows := #[]
  for (label, cs) in v3Witnesses ++ [("duplicate-base-theorem-bogus-proof",
      v3DuplicateTheoremWitness base)] do
    let naive ← naiveReplayObservation base cs.toArray
    let strict ← strictReplayWithPostCheck base cs.toArray
    rows := rows.push (label, naive, strict)
  return rows

/-- `replay-probe`: the V3 BEFORE / AFTER matrix as JSON. -/
def opReplayProbe (env : Environment) : IO Json := do
  let rows ← replayRows env.toKernelEnv
  let namesJson (ns : List Name) : Json := Json.arr (ns.map nameToComponentsJson).toArray
  return Json.mkObj [("ok", Json.bool true), ("rows", Json.arr (rows.map fun (label, n, s) =>
    Json.mkObj [
      ("label", Json.str label),
      ("replayAccepted", Json.bool n.accepted),
      ("silentlyDropped", namesJson n.silentlyDropped),
      ("silentlyMismatched", namesJson n.silentlyMismatched),
      ("strictOk", Json.bool s.ok),
      ("strictReplayed", Json.num (JsonNumber.fromNat s.replayed)),
      ("strictTags", tagsJson s.tags)]))]

/-! ### Source corpus scan -/

/-- All `.lean` files below `root`, sorted, found by a bounded directory walk.
-/
def leanFilesUnder (root : System.FilePath) : IO (Array System.FilePath) := do
  let mut out : Array System.FilePath := #[]
  let mut pending : List System.FilePath := [root]
  for _ in [0:100000] do
    match pending with
    | [] => break
    | d :: rest =>
      pending := rest
      for e in ← d.readDir do
        if ← e.path.isDir then pending := e.path :: pending
        else if e.fileName.endsWith ".lean" then out := out.push e.path
  return out.qsort (fun a b => a.toString < b.toString)

/-- Module name of a source file below a library source root (`trusted/lean`,
`theory`). -/
def moduleNameOfPath (srcRoot : System.FilePath) (p : System.FilePath) : Name :=
  let rel := p.toString.toList.drop (srcRoot.toString.length + 1)
  let rel := String.ofList (rel.take (rel.length - 5))
  (rel.splitOn "/").foldl (fun n s => Name.str n s) Name.anonymous

structure SourceScanSummary where
  files : Nat := 0
  clean : Nat := 0
  commands : Nat := 0
  /-- `(module, sorted violation tags)` of every file that is not clean. -/
  flagged : Array (Name × List String) := #[]

/-- Run `validateSourceSyntaxV4` over the given source files. -/
def scanSources (env : Environment) (srcRoot : System.FilePath) (files : Array System.FilePath) :
    IO SourceScanSummary := do
  let mut s : SourceScanSummary := {}
  for f in files do
    let text ← IO.FS.readFile f
    let m := moduleNameOfPath srcRoot f
    let r ← validateSourceSyntaxV4 env m text
    s := { s with files := s.files + 1, commands := s.commands + r.commands }
    if r.ok then s := { s with clean := s.clean + 1 }
    else s := { s with flagged := s.flagged.push (m, r.tags) }
  return s

def SourceScanSummary.toJson (s : SourceScanSummary) : Json :=
  Json.mkObj [
    ("files", Json.num (JsonNumber.fromNat s.files)),
    ("clean", Json.num (JsonNumber.fromNat s.clean)),
    ("commands", Json.num (JsonNumber.fromNat s.commands)),
    ("flagged", Json.arr (s.flagged.map fun (m, tags) =>
      Json.mkObj [("module", Json.str m.toString), ("tags", tagsJson tags)]))]

/-- `corpus-audit`: the live false-positive audit over real compiled modules and
real sources, with elapsed milliseconds. -/
def opCorpusAudit (env : Environment) (j : Json) : IO Json := do
  let rootsJ := (j.getObjValAs? (Array Json) "roots").toOption.getD #[]
  let some roots := rootsJ.toList.mapM nameOfJson?
    | return errorResponse "malformedRequestName" "root module name is not canonical"
  let strictReplay := (j.getObjValAs? Bool "strictReplay").toOption.getD false
  let sourceDirs := (j.getObjValAs? (Array (String × String)) "sourceDirs").toOption.getD #[]
  let t0 ← IO.monoMsNow
  let loaded ← loadModules roots.toArray
  let targets := loaded.header.moduleNames.filter fun m => !isToolchainModule m
  let r ← auditCompiledModules loaded targets true strictReplay
  let t1 ← IO.monoMsNow
  let mut sources : Array Json := #[]
  for (srcRoot, sub) in sourceDirs do
    let s0 ← IO.monoMsNow
    let files ← leanFilesUnder (System.FilePath.mk srcRoot / sub)
    let summary ← scanSources env srcRoot files
    let s1 ← IO.monoMsNow
    sources := sources.push (summary.toJson.setObjVal! "dir" (Json.str s!"{srcRoot}/{sub}")
      |>.setObjVal! "elapsedMs" (Json.num (JsonNumber.fromNat (s1 - s0))))
  return Json.mkObj [
    ("ok", Json.bool true),
    ("compiled", Json.mkObj [
      ("modules", Json.num (JsonNumber.fromNat r.modules)),
      ("declarations", Json.num (JsonNumber.fromNat r.declarations)),
      ("companions", Json.num (JsonNumber.fromNat r.companions)),
      ("replayed", Json.num (JsonNumber.fromNat r.replayed)),
      ("autoTactics", Json.num (JsonNumber.fromNat r.autoTactics)),
      ("aliases", Json.num (JsonNumber.fromNat r.aliases)),
      ("axioms", Json.arr (r.axioms.map fun (a, m) => axiomVerdictJson true a m)),
      ("tagCounts", tagCountsJson r.violations),
      ("violations", violationsJson r.violations),
      ("elapsedMs", Json.num (JsonNumber.fromNat (t1 - t0)))]),
    ("sources", Json.arr sources)]

/-- Dispatch one request object. -/
def runOneRequest (env : Environment) (j : Json) : IO Json := do
  match (j.getObjValAs? String "op").toOption with
  | some "audit-olean" => opAuditOlean j
  | some "audit-source" => opAuditSource env j
  | some "forge" => opForge j
  | some "name-probe" => opNameProbe j
  | some "replay-probe" => opReplayProbe env
  | some "corpus-audit" => opCorpusAudit env j
  | _ => return errorResponse "malformedRequest" "unknown op"

/-- Driver entry point: read the JSON request list named by
`DOTTED_NAME_PROTO_REQUEST`, run every request against the elaborator's own
environment (the parser tables of the pinned toolchain and of the imported
repository modules), and write `<request>.response.json`. -/
def runRequests : CoreM Unit := do
  let some reqPath ← IO.getEnv "DOTTED_NAME_PROTO_REQUEST"
    | throwError "DOTTED_NAME_PROTO_REQUEST is not set"
  let .ok j := Json.parse (← IO.FS.readFile reqPath)
    | throwError "request file is not JSON"
  let .arr reqs := j | throwError "request file must hold a JSON array"
  let env ← getEnv
  let mut out : Array Json := #[]
  for r in reqs do
    let resp ← try
        runOneRequest env r
      catch e =>
        pure (errorResponse "requestFailed" (← e.toMessageData.toString))
    out := out.push resp
  IO.FS.writeFile (reqPath ++ ".response.json") (Json.arr out).compress

end Anneal.DottedNameAxiomAndReplayProto
/-! ## Section 8: Live Lean 4.34.1 behavior pins and reference-validator
regressions -/

namespace Anneal.DottedNameAxiomAndReplayProto.Tests

open Lean Anneal.DottedNameAxiomAndReplayProto

/-! ### V1: flattened renderings collide, structured components do not -/

def dottedQuotSound : Name := .str .anonymous "Quot.sound"

def dottedClassicalChoice : Name := .str .anonymous "Classical.choice"

def dottedInitPrelude : Name := .str .anonymous "Init.Prelude"

def guillemetQuotSound : Name := .str .anonymous "«Quot.sound»"

/-- Kernel-checked: the dotted one-component name is not the canonical
two-component name. -/
theorem dottedQuotSound_ne_canonical :
    Name.str .anonymous "Quot.sound" ≠ Name.str (Name.str .anonymous "Quot") "sound" := by
  intro h
  injection h with hp _
  cases hp

/-- Kernel-checked: the structured components of the two names differ. -/
theorem dottedQuotSound_components_ne :
    nameToStructuredComponents (Name.str .anonymous "Quot.sound") ≠
      nameToStructuredComponents (Name.str (Name.str .anonymous "Quot") "sound") :=
  fun h => dottedQuotSound_ne_canonical (nameToStructuredComponents_injective _ _ h)

-- The forged names are distinct `Name` trees with distinct hashes.
#guard dottedQuotSound != `Quot.sound
#guard dottedClassicalChoice != `Classical.choice
#guard dottedInitPrelude != `Init.Prelude
#guard dottedQuotSound != guillemetQuotSound
-- BEFORE, `escape := false` (`modRelPath`, `listToolchainModules`, unescaped
-- external checkers): the forged name flattens to exactly the canonical string.
#guard dottedQuotSound.toString (escape := false) == "Quot.sound"
#guard dottedQuotSound.toString (escape := false) == (`Quot.sound).toString (escape := false)
#guard dottedClassicalChoice.toString (escape := false) == "Classical.choice"
#guard dottedInitPrelude.toString (escape := false) == "Init.Prelude"
#guard dottedInitPrelude.toString (escape := false) == (`Init.Prelude).toString (escape := false)
-- BEFORE, default `escape := true`: the forged name is escaped, but that
-- rendering collides with a third, distinct name, both as `Name.toString` and
-- as `ToJson Name`.
#guard dottedQuotSound.toString == "«Quot.sound»"
#guard guillemetQuotSound.toString == "«Quot.sound»"
#guard (toJson dottedQuotSound).compress == (toJson guillemetQuotSound).compress
#guard (toJson dottedQuotSound).compress == "\"«Quot.sound»\""
-- BEFORE, `String.toName` is not injective: guillemet stripping collapses
-- forged spellings into canonical policy names, and a numeric segment becomes a
-- `Name.num` component.
#guard "«propext»".toName == `propext
#guard "Quot.«sound»".toName == `Quot.sound
#guard (Name.str .anonymous "«propext»") != `propext
#guard (Name.str .anonymous "«propext»").toString.toName == `propext
#guard (Name.str (.str .anonymous "Quot") "«sound»") != `Quot.sound
#guard (Name.str (.str .anonymous "Quot") "«sound»").toString.toName == `Quot.sound
#guard "«Quot.sound»".toName == dottedQuotSound
#guard "Init.0".toName == Name.num (.str .anonymous "Init") 0
#guard "Assumptions.0".toName == Name.num (.str .anonymous "Assumptions") 0
#guard "Init..Prelude".toName == Name.anonymous
#guard " Init.Prelude".toName == Name.anonymous
-- BEFORE, escaping is switched off for the whole name by an inaccessible-name
-- marker, a macro scope marker, or a pseudo-syntax root, so `escape := true` is
-- not a defense for prefix checks.
#guard (Name.str .anonymous "Init.Evil✝").toString == "Init.Evil✝"
#guard (Name.str (.str .anonymous "Assumptions.Spoof") "_hyg").toString == "Assumptions.Spoof._hyg"
#guard (Name.str (.str .anonymous "?Init") "x.y").toString == "?Init.x.y"
-- AFTER: structured matching.
#guard nameMatchesStructuredAxiom `Quot.sound ["Quot", "sound"]
#guard !nameMatchesStructuredAxiom dottedQuotSound ["Quot", "sound"]
#guard !nameMatchesStructuredAxiom guillemetQuotSound ["Quot", "sound"]
#guard !nameMatchesStructuredAxiom (.str (.str .anonymous "Quot") "«sound»") ["Quot", "sound"]
#guard !nameMatchesStructuredAxiom (.num (.str .anonymous "Quot") 0) ["Quot", "0"]
#guard structuredAxiomAllowed canonicalFoundationPolicy true `Quot.sound `Init.Prelude
#guard structuredAxiomAllowed canonicalFoundationPolicy true `Classical.choice `Init.Prelude
#guard structuredAxiomAllowed canonicalFoundationPolicy true `propext `Init.Core
#guard structuredAxiomAllowed canonicalFoundationPolicy false `Quot.sound `Init.Prelude
#guard structuredAxiomAllowed canonicalFoundationPolicy false `propext `Init.Core
#guard !structuredAxiomAllowed canonicalFoundationPolicy false `Classical.choice `Init.Prelude
#guard !structuredAxiomAllowed canonicalFoundationPolicy true dottedQuotSound `Init.Prelude
#guard !structuredAxiomAllowed canonicalFoundationPolicy false dottedQuotSound `Init.Prelude
#guard !structuredAxiomAllowed canonicalFoundationPolicy true dottedQuotSound dottedInitPrelude
#guard !structuredAxiomAllowed canonicalFoundationPolicy true `Quot.sound dottedInitPrelude
#guard !structuredAxiomAllowed canonicalFoundationPolicy true dottedClassicalChoice `Init.Prelude
#guard !structuredAxiomAllowed canonicalFoundationPolicy false dottedClassicalChoice `Init.Prelude
#guard !structuredAxiomAllowed canonicalFoundationPolicy true `Quot.sound `Init.Core
#guard !structuredAxiomAllowed canonicalFoundationPolicy true `sorryAx `Init.Prelude
-- BEFORE oracles on the same inputs: the unescaped flat check accepts the
-- forged pair, the escaped flat check rejects it but cannot tell the two
-- distinct forged names apart.
#guard flatUnescapedAxiomAllowed flatFoundationPolicy dottedQuotSound `Init.Prelude
#guard flatUnescapedAxiomAllowed flatFoundationPolicy dottedQuotSound dottedInitPrelude
#guard flatUnescapedAxiomAllowed flatFoundationPolicy dottedClassicalChoice dottedInitPrelude
#guard !flatEscapedAxiomAllowed flatFoundationPolicy dottedQuotSound `Init.Prelude
#guard flatEscapedAxiomAllowed flatFoundationPolicy `Quot.sound `Init.Prelude
#guard flatEscapedKey dottedQuotSound == flatEscapedKey guillemetQuotSound
#guard flatEscapedAxiomAllowed [("«Quot.sound»", "M")] dottedQuotSound `M
#guard flatEscapedAxiomAllowed [("«Quot.sound»", "M")] guillemetQuotSound `M
-- AFTER: strict canonical parsing never normalizes.
#guard parseCanonicalName? "Quot.sound" == some `Quot.sound
#guard parseCanonicalName? "propext" == some `propext
#guard parseCanonicalName? "Init.Prelude" == some `Init.Prelude
#guard parseCanonicalName? "«Quot.sound»" == none
#guard parseCanonicalName? "Quot.«sound»" == none
#guard parseCanonicalName? "«propext»" == none
#guard parseCanonicalName? "Init.0" == none
#guard parseCanonicalName? "" == none
#guard parseCanonicalName? "Init..Prelude" == none
#guard parseCanonicalName? " Init.Prelude" == none
#guard parseCanonicalName? "Init.Prelude " == none
#guard parseCanonicalName? "Init/Prelude" == none
#guard parseCanonicalName? "Init.Evil✝" == none
#guard parseCanonicalName? "Init\x00.Prelude" == none
#guard (StructuredAxiomEntry.ofFlat? "Quot.sound" "Init.Prelude") ==
  some { axiomComponents := ["Quot", "sound"], moduleComponents := ["Init", "Prelude"] }
#guard (StructuredAxiomEntry.ofFlat? "«Quot.sound»" "Init.Prelude").isNone
#guard (flatFoundationPolicy.filterMap fun (a, m) => StructuredAxiomEntry.ofFlat? a m) ==
  canonicalFoundationPolicy
-- AFTER: the structured JSON encoding is injective on the colliding names.
#guard (nameToComponentsJson `Quot.sound).compress == "[\"Quot\",\"sound\"]"
#guard (nameToComponentsJson dottedQuotSound).compress == "[\"Quot.sound\"]"
#guard (nameToComponentsJson guillemetQuotSound).compress == "[\"«Quot.sound»\"]"
#guard (nameToComponentsJson (.num (.str .anonymous "Assumptions") 0)).compress ==
  "[\"Assumptions\",0]"
#guard (nameToComponentsJson (.str (.str .anonymous "Assumptions") "0")).compress ==
  "[\"Assumptions\",\"0\"]"
#guard canonicalFoundationPolicy.all fun e =>
  (StructuredAxiomEntry.fromJson? e.toJson).toOption == some e
#guard (StructuredAxiomEntry.fromJson? (Json.mkObj [
  ("axiomComponents", Json.arr #[Json.str "Quot.sound"]),
  ("moduleComponents", Json.arr #[Json.str "Init", Json.str "Prelude"])])).toOption.isNone
#guard (StructuredAxiomEntry.fromJson? (Json.mkObj [
  ("axiomComponents", Json.arr #[Json.str "Quot", Json.num 0]),
  ("moduleComponents", Json.arr #[Json.str "Init", Json.str "Prelude"])])).toOption.isNone
#guard (StructuredAxiomEntry.fromJson? (Json.mkObj [
  ("axiomComponents", Json.arr #[Json.str "Quot", Json.str "sound"]),
  ("moduleComponents", Json.arr #[Json.str "Init", Json.str "Prelude"]),
  ("extra", Json.null)])).toOption.isNone

def renderingRow (n : Name) : String :=
  s!"{(nameToComponentsJson n).compress}: escaped={n.toString} " ++
    s!"unescaped={n.toString (escape := false)} json={(toJson n).compress} " ++
    s!"roundTrip={n.toString.toName == n}"

/--
info: ["Quot","sound"]: escaped=Quot.sound unescaped=Quot.sound
json="Quot.sound" roundTrip=true
["Quot.sound"]: escaped=«Quot.sound» unescaped=Quot.sound json="«Quot.sound»"
roundTrip=true
["«Quot.sound»"]: escaped=«Quot.sound» unescaped=«Quot.sound»
json="«Quot.sound»" roundTrip=false
["Classical.choice"]: escaped=«Classical.choice» unescaped=Classical.choice
json="«Classical.choice»" roundTrip=true
["Init.Prelude"]: escaped=«Init.Prelude» unescaped=Init.Prelude
json="«Init.Prelude»" roundTrip=true
["«propext»"]: escaped=«propext» unescaped=«propext» json="«propext»"
roundTrip=false
["Quot","«sound»"]: escaped=Quot.«sound» unescaped=Quot.«sound»
json="Quot.«sound»" roundTrip=false
["Init",0]: escaped=Init.0 unescaped=Init.0 json="Init.0" roundTrip=true
["Init","0"]: escaped=Init.«0» unescaped=Init.0 json="Init.«0»" roundTrip=true
["Init.Evil✝"]: escaped=Init.Evil✝ unescaped=Init.Evil✝ json="Init.Evil✝"
roundTrip=false
["Assumptions.Spoof","_hyg"]: escaped=Assumptions.Spoof._hyg
unescaped=Assumptions.Spoof._hyg json="Assumptions.Spoof._hyg" roundTrip=false
[""]: escaped=«» unescaped= json="«»" roundTrip=true
-/
#guard_msgs in
#eval do
  for n in [`Quot.sound, dottedQuotSound, guillemetQuotSound, dottedClassicalChoice,
      dottedInitPrelude, Name.str .anonymous "«propext»",
      Name.str (.str .anonymous "Quot") "«sound»", Name.num (.str .anonymous "Init") 0,
      Name.str (.str .anonymous "Init") "0", Name.str .anonymous "Init.Evil✝",
      Name.str (.str .anonymous "Assumptions.Spoof") "_hyg", Name.str .anonymous ""] do
    IO.println (renderingRow n)

/-! ### V2: prefix / substring / path confusion, and the structured replacements
-/

def numAssumptions : Name := .num (.str .anonymous "Assumptions") 0

def numProof : Name := .num (.str .anonymous "Proof") 0

def numInit : Name := .num (.str .anonymous "Init") 0

def numPp : Name := .num (.str .anonymous "pp") 0

/-- The exact expression of the production `modRelPath`. -/
def flatModRelPath (m : Name) : String :=
  "/".intercalate (m.components.map (·.toString (escape := false)))

-- BEFORE: `Name.num` components and unescaped renderings satisfy the production
-- string tests.
#guard numAssumptions.toString == "Assumptions.0"
#guard numAssumptions.toString.startsWith "Assumptions."
#guard numProof.toString.startsWith "Proof."
#guard numInit.toString.startsWith "Init."
#guard numPp.toString.startsWith "pp."
#guard !(Name.str .anonymous "Assumptions.Spoof").toString.startsWith "Assumptions."
#guard ((Name.str .anonymous "Assumptions.Spoof").toString (escape := false)).startsWith
  "Assumptions."
#guard (Name.str .anonymous "Assumptions.Spoof✝").toString.startsWith "Assumptions."
#guard (Name.str .anonymous "Proof.Fake✝").toString.startsWith "Proof."
#guard (Name.str .anonymous "Init.Evil✝").toString.startsWith "Init."
#guard (Name.str .anonymous "pp.evil✝").toString.startsWith "pp."
#guard ((Name.str .anonymous "foo._native.bar").toString.splitOn "._native.").length > 1
#guard ((Name.str .anonymous "foo._unsafe_rec").toString.splitOn "_unsafe_rec").length > 1
#guard flatModRelPath (.str (.str .anonymous "Init") "a/b") == "Init/a/b"
#guard flatModRelPath (.str (.str .anonymous "Init") "a/b") == flatModRelPath `Init.a.b
#guard flatModRelPath (.str (.str (.str .anonymous "Foo") "..") "Bar") == "Foo/../Bar"
#guard flatModRelPath (.str (.str .anonymous "Foo") "../Bar") == "Foo/../Bar"
#guard flatModRelPath dottedInitPrelude == "Init.Prelude"
#guard flatModRelPath (.str .anonymous "foo\\bar") == "foo\\bar"
#guard flatModRelPath (.str .anonymous "../evil") == "../evil"
#guard flatModRelPath (.str .anonymous "/etc/passwd") == "/etc/passwd"
#guard flatModRelPath numInit == "Init/0"
#guard flatModRelPath numInit == flatModRelPath (.str (.str .anonymous "Init") "0")
-- AFTER: component tiers.
#guard nameComponentsWellFormed .module `Init.Prelude
#guard nameComponentsWellFormed .module `Trusted.Rustc.V2026_06_01.MirSemantics
#guard !nameComponentsWellFormed .module Name.anonymous
#guard !nameComponentsWellFormed .module dottedInitPrelude
#guard !nameComponentsWellFormed .module numInit
#guard !nameComponentsWellFormed .module (.str (.str .anonymous "Init") "a/b")
#guard !nameComponentsWellFormed .module (.str (.str (.str .anonymous "Foo") "..") "Bar")
#guard !nameComponentsWellFormed .module (.str (.str .anonymous "Foo") ".")
#guard !nameComponentsWellFormed .module (.str .anonymous "foo\\bar")
#guard !nameComponentsWellFormed .module (.str .anonymous "nul\x00byte")
#guard !nameComponentsWellFormed .module (.str .anonymous "")
#guard !nameComponentsWellFormed .module (.str (.str .anonymous "Foo") "")
#guard !nameComponentsWellFormed .module (.str .anonymous "«Init»")
#guard !nameComponentsWellFormed .module (.str .anonymous "Init.Evil✝")
#guard !nameComponentsWellFormed .module (.str .anonymous "Init\u2024Prelude")
#guard !nameComponentsWellFormed .module (.str .anonymous "Init\u200b")
#guard !nameComponentsWellFormed .module (.str .anonymous "Init ")
#guard !nameComponentsWellFormed .module (.str .anonymous "0Init")
#guard !nameComponentsWellFormed .module `_root_.Init.Prelude
#guard !nameComponentsWellFormed .module `_private.Init
#guard !nameComponentsWellFormed .option `_root_.pp.all
#guard safeModRelPath? `_root_.Init.Prelude == none
#guard parseCanonicalName? "_root_.Quot.sound" == none
#guard parseCanonicalName? "_private.Quot.sound" == none
#guard nameComponentsWellFormed .option `pp.all
#guard !nameComponentsWellFormed .option numPp
#guard nameComponentsWellFormed .userDecl `Trusted.Sequence.set?
#guard nameComponentsWellFormed .userDecl `Anneal.π
#guard !nameComponentsWellFormed .userDecl dottedQuotSound
#guard !nameComponentsWellFormed .userDecl numAssumptions
#guard !nameComponentsWellFormed .userDecl (.str .anonymous "has space")
#guard !nameComponentsWellFormed .userDecl (.str .anonymous "a/b")
-- Compiled tier: private-name index and macro-scope suffix are the only numeric
-- positions.
#guard nameComponentsWellFormed .compiledDecl
  (.str (.str (.num (.str (.str (.str .anonymous "_private") "Trusted") "CoInd") 0) "Trusted") "x")
#guard nameComponentsWellFormed .compiledDecl
  (.num (.str (.str (.num (.str (.str (.str (.str .anonymous "T") "het") "_@") "Anneal") 7)
    "_hygCtx") "_hyg") 3)
#guard nameComponentsWellFormed .compiledDecl `Trusted.Sequence.set?
#guard !nameComponentsWellFormed .compiledDecl numAssumptions
#guard !nameComponentsWellFormed .compiledDecl numProof
#guard !nameComponentsWellFormed .compiledDecl dottedQuotSound
#guard !nameComponentsWellFormed .compiledDecl (.str .anonymous "")
#guard !nameComponentsWellFormed .compiledDecl (.str .anonymous "foo._native.bar")
#guard !nameComponentsWellFormed .compiledDecl (.str .anonymous "Init.Evil✝")
#guard !nameComponentsWellFormed .compiledDecl (.str (.str .anonymous "Assumptions.Spoof") "_hyg")
#guard !nameComponentsWellFormed .compiledDecl
  (.str (.num (.str .anonymous "_private") 0) "noModule")
#guard !nameComponentsWellFormed .compiledDecl
  (.str (.num (.str (.str .anonymous "_private") "M") 7) "nonZeroIndex")
#guard !nameComponentsWellFormed .compiledDecl (.str .anonymous "x✝")
#guard !nameComponentsWellFormed .compiledDecl
  (.str (.str (.str .anonymous "_private") "Spec") "noIndex")
#guard !nameComponentsWellFormed .compiledDecl
  (.num (.str (.str .anonymous "x") "_hyg") 1)
#guard !nameComponentsWellFormed .compiledDecl
  (.str (.num (.str (.str .anonymous "x") "_@") 1) "noHygMarker")
#guard !nameComponentsWellFormed .compiledDecl (.str (.str .anonymous "Foo") "_hyg")
#guard !nameComponentsWellFormed .compiledDecl (.str (.str .anonymous "Foo") "_hygCtx")
-- B1 regressions: pseudo-syntax `?`/`#` roots, malformed macro-scope suffixes,
-- and additional Unicode invisible / variation-selector / filler characters.
#guard !nameComponentsWellFormed .compiledDecl (.str .anonymous "?Init")
#guard !nameComponentsWellFormed .compiledDecl (.str .anonymous "#Init")
#guard !nameComponentsWellFormed .compiledDecl (.num (.str (.str (.str .anonymous "x") "_@") "_hyg") 0)
#guard !nameComponentsWellFormed .compiledDecl
  (.num (.str (.num (.num (.str (.str .anonymous "x") "_@") 1) 2) "_hyg") 3)
#guard !nameComponentsWellFormed .compiledDecl (.str .anonymous "Init\u061c")
#guard !nameComponentsWellFormed .compiledDecl (.str .anonymous "Init\u3164")
#guard !nameComponentsWellFormed .compiledDecl (.str .anonymous "Init\ufe0f")
-- AFTER: structured classifiers.
#guard hasRootComponent "Init" `Init.Prelude
#guard !hasRootComponent "Init" dottedInitPrelude
#guard !hasRootComponent "Init" (.str .anonymous "Init.Evil✝")
#guard isStdlibModStructured `Init
#guard isStdlibModStructured `Init.Prelude
#guard isStdlibModStructured `Std.Data.HashMap
#guard !isStdlibModStructured numInit
#guard !isStdlibModStructured (.str .anonymous "Init.Evil")
#guard !isStdlibModStructured (.str .anonymous "Init.Evil✝")
#guard !isStdlibModStructured (.str (.str .anonymous "Init.Evil") "_hyg")
#guard !isStdlibModStructured `Initial.Module
#guard isAssumptionsModStructured `Assumptions.Demo
#guard !isAssumptionsModStructured `Assumptions
#guard !isAssumptionsModStructured numAssumptions
#guard !isAssumptionsModStructured (.str .anonymous "Assumptions.Spoof")
#guard !isAssumptionsModStructured (.str .anonymous "Assumptions.Spoof✝")
#guard !isAssumptionsModStructured `AssumptionsX.Demo
#guard isProofModStructured `Proof.Demo.foo
#guard !isProofModStructured numProof
#guard !isProofModStructured (.str .anonymous "Proof.Fake")
#guard !isProofModStructured (.str .anonymous "Proof.Fake✝")
#guard isAllowedOptionStructured `maxHeartbeats
#guard isAllowedOptionStructured `maxRecDepth
#guard isAllowedOptionStructured `pp.all
#guard isAllowedOptionStructured `linter.unusedVariables
#guard !isAllowedOptionStructured `pp
#guard !isAllowedOptionStructured numPp
#guard !isAllowedOptionStructured (.str .anonymous "pp.evil")
#guard !isAllowedOptionStructured (.str .anonymous "pp.evil✝")
#guard !isAllowedOptionStructured (.str (.str .anonymous "linter.x") "_hyg")
#guard !isAllowedOptionStructured `autoImplicit
#guard isNativeDecideStructured `Lean.ofReduceBool
#guard isNativeDecideStructured `Lean.ofReduceNat
#guard isNativeDecideStructured `_root_.Lean.ofReduceBool
#guard isNativeDecideStructured
  ((Name.num (.str (.str .anonymous "_private") "M") 0) ++ `Lean.ofReduceNat)
#guard isNativeDecideStructured `foo._native.bar
#guard isNativeDecideStructured (.num (.str (.str .anonymous "Foo") "_native") 0)
#guard isNativeDecideStructured (.str (.str (.str .anonymous "Foo.Bar") "_native") "dec")
#guard !isNativeDecideStructured (.str .anonymous "foo._native.bar")
#guard !isNativeDecideStructured (.str (.str .anonymous "foo") "x._native.y")
#guard !isNativeDecideStructured `_native.bar
#guard !isNativeDecideStructured `foo._native
#guard hasUnsafeRecComponent `foo._unsafe_rec
#guard !hasUnsafeRecComponent (.str .anonymous "foo._unsafe_rec")
#guard safeModRelPath? `Init.Prelude == some "Init/Prelude"
#guard safeModRelPath? `Init.a.b == some "Init/a/b"
#guard safeModRelPath? (.str (.str .anonymous "Init") "a/b") == none
#guard safeModRelPath? (.str (.str (.str .anonymous "Foo") "..") "Bar") == none
#guard safeModRelPath? (.str (.str .anonymous "Foo") "../Bar") == none
#guard safeModRelPath? dottedInitPrelude == none
#guard safeModRelPath? (.str .anonymous "foo\\bar") == none
#guard safeModRelPath? (.str .anonymous "nul\x00byte") == none
#guard safeModRelPath? (.str .anonymous "../evil") == none
#guard safeModRelPath? (.str .anonymous "/etc/passwd") == none
#guard safeModRelPath? numInit == none
#guard safeModRelPath? Name.anonymous == none

end Anneal.DottedNameAxiomAndReplayProto.Tests
namespace Anneal.DottedNameAxiomAndReplayProto.Tests

open Lean Anneal.DottedNameAxiomAndReplayProto

/-! ### V3: `Lean.Kernel.Environment.replay` silently skips `unsafe` / `partial`
constants -/

/-! Live Lean 4.34.1 matrix. BEFORE is the bare `Lean.Kernel.Environment.replay`
on the current kernel environment: `accepted=true` with a non-empty
`silentlyDropped` is a constant that replay never sent to the kernel and that is
absent afterwards; `silentlyMismatched` is a stored declaration that differs
from what the kernel holds. AFTER is `strictReplayWithPostCheck`. -/

/--
info: safe-def-control: BEFORE accepted=true silentlyDropped=[]
silentlyMismatched=[] | AFTER ok=true replayed=1 companions=0 tags=[]
safe-ill-typed-def-control: BEFORE accepted=false silentlyDropped=[]
silentlyMismatched=[] | AFTER ok=false replayed=0 companions=0
tags=[kernelReplayFailed]
unsafe-ill-typed-def: BEFORE accepted=true silentlyDropped=[v3BadUnsafe]
silentlyMismatched=[] | AFTER ok=false replayed=0 companions=0
tags=[unsafeReplayCandidate]
partial-ill-typed-def: BEFORE accepted=true silentlyDropped=[v3BadPartial]
silentlyMismatched=[] | AFTER ok=false replayed=0 companions=0
tags=[partialReplayCandidate]
unsafe-axiom: BEFORE accepted=true silentlyDropped=[v3BadAxiom]
silentlyMismatched=[] | AFTER ok=false replayed=0 companions=0
tags=[unsafeReplayCandidate]
unsafe-opaque: BEFORE accepted=true silentlyDropped=[v3BadOpaque]
silentlyMismatched=[] | AFTER ok=false replayed=0 companions=0
tags=[unsafeReplayCandidate]
unsafe-inductive-family: BEFORE accepted=true silentlyDropped=[V3BadInd,
V3BadInd.mk] silentlyMismatched=[] | AFTER ok=false replayed=0 companions=0
tags=[unsafeReplayCandidate]
safe-inductive-with-forged-unsafe-ctor: BEFORE accepted=true silentlyDropped=[]
silentlyMismatched=[V3ForgedT.mk] | AFTER ok=false replayed=0 companions=0
tags=[unsafeReplayCandidate]
safe-inductive-with-forged-unsafe-rec: BEFORE accepted=true silentlyDropped=[]
silentlyMismatched=[V3ForgedRec.rec] | AFTER ok=false replayed=0 companions=0
tags=[unsafeReplayCandidate]
safe-theorem-using-skipped-unsafe: BEFORE accepted=false silentlyDropped=[]
silentlyMismatched=[] | AFTER ok=false replayed=0 companions=0
tags=[unsafeReplayCandidate]
real-partial-def-shape: BEFORE accepted=true
silentlyDropped=[v3PartialDef._unsafe_rec] silentlyMismatched=[] | AFTER
ok=false replayed=0 companions=0 tags=[forgedUnsafeRecCompanion,
partialDefOpaque]
genuine-companion-control: BEFORE accepted=true
silentlyDropped=[v3Total._unsafe_rec] silentlyMismatched=[] | AFTER ok=true
replayed=1 companions=1 tags=[]
forged-companion-type-mismatch: BEFORE accepted=true
silentlyDropped=[v3Parent._unsafe_rec] silentlyMismatched=[] | AFTER ok=false
replayed=0 companions=0 tags=[forgedUnsafeRecCompanion]
forged-companion-of-unsafe-parent: BEFORE accepted=true
silentlyDropped=[v3UnsafeParent, v3UnsafeParent._unsafe_rec]
silentlyMismatched=[] | AFTER ok=false replayed=0 companions=0
tags=[forgedUnsafeRecCompanion, unsafeReplayCandidate]
forged-companion-foreign-unsafe-rec: BEFORE accepted=true
silentlyDropped=[v3ForeignParent._unsafe_rec] silentlyMismatched=[] | AFTER
ok=false replayed=0 companions=0 tags=[forgedUnsafeRecCompanion]
forged-companion-open-expr: BEFORE accepted=true
silentlyDropped=[v3OpenParent._unsafe_rec] silentlyMismatched=[] | AFTER
ok=false replayed=0 companions=0 tags=[forgedUnsafeRecCompanion]
forged-companion-ill-typed: BEFORE accepted=true
silentlyDropped=[v3IllParent._unsafe_rec] silentlyMismatched=[] | AFTER ok=false
replayed=1 companions=1 tags=[forgedUnsafeRecCompanion]
forged-companion-undeclared-level: BEFORE accepted=true
silentlyDropped=[v3UnivParent._unsafe_rec] silentlyMismatched=[] | AFTER
ok=false replayed=1 companions=1 tags=[forgedUnsafeRecCompanion]
theorem-copy-undeclared-level-param: BEFORE accepted=false silentlyDropped=[]
silentlyMismatched=[] | AFTER ok=false replayed=1 companions=0
tags=[theoremCopyProofRejected]
duplicate-base-theorem-bogus-proof: BEFORE accepted=true silentlyDropped=[]
silentlyMismatched=[Nat.add_comm] | AFTER ok=false replayed=0 companions=0
tags=[replayShadowsBase]
-/
#guard_msgs in
#eval show CoreM Unit from do
  for (label, naive, strict) in ← replayRows (← getEnv).toKernelEnv do
    IO.println (replayRowText label naive strict)

-- The pre-replay gate alone (no kernel involved) on the same shapes.
#guard (preReplaySafeFilter (fun _ => none)
  #[mkDefn `u falseConst natZeroConst .unsafe]).replayLocals.isEmpty
#guard violationTags (preReplaySafeFilter (fun _ => none)
  #[mkDefn `u falseConst natZeroConst .unsafe]).violations == ["unsafeReplayCandidate"]
#guard violationTags (preReplaySafeFilter (fun _ => none)
  #[mkDefn `p falseConst (mkConst `p) .partial]).violations == ["partialReplayCandidate"]
#guard violationTags (preReplaySafeFilter (fun _ => none)
  #[mkAxiom `a falseConst true]).violations == ["unsafeReplayCandidate"]
#guard violationTags (preReplaySafeFilter (fun _ => none)
  #[mkOpaque `o falseConst natZeroConst true]).violations == ["unsafeReplayCandidate"]
#guard violationTags (preReplaySafeFilter (fun _ => none)
  v3DanglingInductiveWitness.toArray).violations == ["danglingInductiveMember"]
#guard violationTags (preReplaySafeFilter (fun _ => none)
  #[mkDefn `d natConst natZeroConst .safe, mkDefn `d falseConst natZeroConst .safe]).violations ==
    ["duplicateReplayCandidate"]
#guard (preReplaySafeFilter (fun _ => none) #[
  mkDefn `d natConst natZeroConst .safe, mkDefn `d natConst natZeroConst .safe]).violations.isEmpty
#guard violationTags (preReplaySafeFilter
  (fun n => if n == `b then some (mkAxiom `b falseConst) else none)
  #[mkDefn `b natConst natZeroConst .safe]).violations == ["replayShadowsBase"]
-- A partial/unsafe `_unsafe_rec` sibling in the *base* also marks an `opaque`
-- as a partial def.
#guard violationTags (preReplaySafeFilter
  (fun n => if n == (Name.str `o "_unsafe_rec") then
      some (mkDefn (.str `o "_unsafe_rec") natConst natZeroConst .partial) else none)
  #[mkOpaque `o natConst natZeroConst false]).violations == ["partialDefOpaque"]
-- A genuine companion is tracked apart and never enters `replayLocals`.
#guard
  let r := preReplaySafeFilter (fun _ => none) #[
    mkDefn `t natToNat (.lam `n natConst (.bvar 0) .default) .safe,
    mkDefn (.str `t "_unsafe_rec") natToNat (etaCall (.str `t "_unsafe_rec")) .partial]
  r.violations.isEmpty && r.companions == #[Name.str `t "_unsafe_rec"] &&
    r.replayLocals.size == 1 && r.replayLocals.contains `t
-- Companion forgeries: non-recursive body, body outside the parent's closure,
-- theorem parent, unsafe companion, nested name.
#guard violationTags (preReplaySafeFilter (fun _ => none) #[
  mkDefn `t natToNat (.lam `n natConst (.bvar 0) .default) .safe,
  mkDefn (.str `t "_unsafe_rec") natToNat (.lam `n natConst (.bvar 0) .default)
    .partial]).violations == ["forgedUnsafeRecCompanion"]
#guard violationTags (preReplaySafeFilter (fun _ => none) #[
  mkDefn `t natToNat (.lam `n natConst (.bvar 0) .default) .safe,
  mkDefn (.str `t "_unsafe_rec") natToNat
    (.lam `n natConst (mkApp (mkConst `foreignHelper)
      (mkApp (mkConst (.str `t "_unsafe_rec")) (.bvar 0))) .default) .partial]).violations ==
    ["forgedUnsafeRecCompanion"]
#guard violationTags (preReplaySafeFilter (fun _ => none) #[
  mkThm `t natToNat (.lam `n natConst (.bvar 0) .default),
  mkDefn (.str `t "_unsafe_rec") natToNat (etaCall (.str `t "_unsafe_rec")) .partial]).violations ==
    ["forgedUnsafeRecCompanion"]
#guard violationTags (preReplaySafeFilter (fun _ => none) #[
  mkDefn `t natToNat (.lam `n natConst (.bvar 0) .default) .safe,
  mkDefn (.str `t "_unsafe_rec") natToNat (etaCall (.str `t "_unsafe_rec")) .unsafe]).violations ==
    ["forgedUnsafeRecCompanion"]
#guard violationTags (preReplaySafeFilter (fun _ => none) #[
  mkDefn (.str (.str `t "_unsafe_rec") "_unsafe_rec") natToNat
    (etaCall (.str (.str `t "_unsafe_rec") "_unsafe_rec")) .partial]).violations ==
    ["forgedUnsafeRecCompanion"]
-- B1 V3 regressions: empty `all` on inductive / recursor, `numNested` tamper.
#guard violationTags (preReplaySafeFilter (fun _ => none) #[
  .inductInfo { name := `EmptyAllInd, levelParams := [], type := .sort (.succ .zero),
                numParams := 0, numIndices := 0, all := [], ctors := [], numNested := 0,
                isRec := false, isUnsafe := false, isReflexive := false }]).violations ==
    ["danglingInductiveMember"]
#guard violationTags (preReplaySafeFilter (fun _ => none) #[
  .recInfo { name := `EmptyAllRec, levelParams := [], type := natConst, all := [],
             numParams := 0, numIndices := 0, numMotives := 0, numMinors := 0,
             rules := [], k := false, isUnsafe := false }]).violations ==
    ["danglingInductiveMember"]
#guard !constantInfoKernelEq
  (.inductInfo { name := `NestedT, levelParams := [], type := .sort (.succ .zero),
                 numParams := 0, numIndices := 0, all := [`NestedT], ctors := [], numNested := 1,
                 isRec := false, isUnsafe := false, isReflexive := false })
  (.inductInfo { name := `NestedT, levelParams := [], type := .sort (.succ .zero),
                 numParams := 0, numIndices := 0, all := [`NestedT], ctors := [], numNested := 0,
                 isRec := false, isUnsafe := false, isReflexive := false })
#guard !constantInfoKernelEq
  (.defnInfo { name := `HintT, levelParams := [], type := natConst, value := natZeroConst,
               hints := .opaque, safety := .safe })
  (.defnInfo { name := `HintT, levelParams := [], type := natConst, value := natZeroConst,
               hints := .abbrev, safety := .safe })
-- B3 V3 regression: forged asymmetric `pv.all` cannot smuggle an unrelated
-- companion into `mutualSiblings`.
#guard violationTags (preReplaySafeFilter (fun _ => none) #[
  .defnInfo { name := `asymA, levelParams := [], type := natToNat,
              value := .lam `n natConst (.bvar 0) .default, hints := .opaque,
              safety := .safe, all := [`asymA, `asymB] },
  .defnInfo { name := `asymB, levelParams := [], type := natToNat,
              value := .lam `n natConst (.bvar 0) .default, hints := .opaque,
              safety := .safe, all := [`asymB] },
  mkDefn (.str `asymA "_unsafe_rec") natToNat (etaCall (.str `asymB "_unsafe_rec")) .partial,
  mkDefn (.str `asymB "_unsafe_rec") natToNat (etaCall (.str `asymB "_unsafe_rec"))
    .partial]).violations == ["forgedUnsafeRecCompanion"]

/-! The production insertion rule
(`unless isCompanion do replayLocals := … insert`) puts `unsafe` / `partial`
non-companions into `replayLocals`; `replay` then reports success while skipping
them, so `replayLocals.size` overstates what the kernel checked. -/

/--
info: production-style replayLocals.size=4 replay=ok kernelChecked=1
strict gate: replayLocals.size=1 tags=[partialReplayCandidate,
unsafeReplayCandidate]
-/
#guard_msgs in
#eval show CoreM Unit from do
  let base := (← getEnv).toKernelEnv
  let cands : Array ConstantInfo := #[
    mkDefn `v3ModelGood natConst natZeroConst .safe,
    mkDefn `v3ModelUnsafe falseConst natZeroConst .unsafe,
    mkDefn `v3ModelPartial falseConst (mkConst `v3ModelPartial) .partial,
    mkAxiom `v3ModelUnsafeAxiom falseConst true]
  let locals := productionStyleReplayLocals cands (fun n => (companionParent? n).isSome)
  let pre := preReplaySafeFilter (fun n => base.find? n) cands
  match ← (base.replay locals).toBaseIO with
  | .ok env' =>
    let present := (locals.toList.filter fun (n, _) => (env'.find? n).isSome).length
    IO.println
      s!"production-style replayLocals.size={locals.size} replay=ok kernelChecked={present}"
    IO.println (s!"strict gate: replayLocals.size={pre.replayLocals.size} " ++
      s!"tags={violationTags pre.violations}")
  | .error e => IO.println s!"replay error: {e}"

/-! ### V4: normalization, reserved roots, forbidden references -/

def privateLayer (modName : String) (idx : Nat) (rest : Name) : Name :=
  (Name.num (.str (.str .anonymous "_private") modName) idx) ++ rest

-- `_root_` / `_private` stripping reaches a fixpoint through any interleaving.
#guard stripRootAndPrivatePrefixes `_root_.Proof.x == `Proof.x
#guard stripRootAndPrivatePrefixes `_root_._root_._root_.Proof.x == `Proof.x
#guard stripRootAndPrivatePrefixes (privateLayer "M" 0 `Proof.x) == `Proof.x
#guard stripRootAndPrivatePrefixes (privateLayer "M" 7 `Proof.x) == `Proof.x
#guard stripRootAndPrivatePrefixes
  (privateLayer "M" 0 (`_root_ ++ privateLayer "N" 3 `Expected.y)) == `Expected.y
#guard stripRootAndPrivatePrefixes (`_root_ ++ privateLayer "A" 0 (privateLayer "B" 1 `Spec.z)) ==
  `Spec.z
#guard stripRootAndPrivatePrefixes (Name.num (.str .anonymous "_private") 0 ++ `Proof.x) == `Proof.x
#guard stripRootAndPrivatePrefixes `Anneal.Foo.bar == `Anneal.Foo.bar
#guard stripRootAndPrivatePrefixes `_root_ == Name.anonymous
#guard stripRootAndPrivatePrefixes (stripRootAndPrivatePrefixes
  (privateLayer "M" 0 (`_root_ ++ privateLayer "N" 3 `Expected.y))) == `Expected.y
#guard hasMalformedRootOrPrivate Name.anonymous
#guard hasMalformedRootOrPrivate (stripRootAndPrivatePrefixes `_root_)
#guard hasMalformedRootOrPrivate (stripRootAndPrivatePrefixes `_private.Spec.noIndex)
#guard hasMalformedRootOrPrivate (stripRootAndPrivatePrefixes `Workspace._root_.Proof.x)
#guard hasMalformedRootOrPrivate (stripRootAndPrivatePrefixes `Workspace._private.M.x)
#guard !hasMalformedRootOrPrivate (stripRootAndPrivatePrefixes (privateLayer "M" 0 `Proof.x))
#guard reservedTargetRoots.all fun r => isReservedTargetRoot (Name.str (.str .anonymous r) "x")
#guard isReservedTargetRoot `_root_.Proof.x
#guard isReservedTargetRoot (privateLayer "M" 0 `Expected.y)
#guard isReservedTargetRoot (privateLayer "M" 0 (`_root_ ++ privateLayer "N" 3 `Captured.y))
#guard !isReservedTargetRoot `Anneal.Proof.x
#guard !isReservedTargetRoot `Proofs.x
#guard !isReservedTargetRoot (Name.str .anonymous "Proof.x")
-- Declared-name rule per module role.
#guard (declaredNameViolation? (V4Policy.ofModule `Workspace.M) `Proof.x).isSome
#guard (declaredNameViolation? (V4Policy.ofModule `Proof.M) `Proof.x).isNone
#guard (declaredNameViolation? (V4Policy.ofModule `Proof.M) `Expected.x).isSome
#guard (declaredNameViolation? (V4Policy.ofModule `Expected.M) `Expected.x).isSome
#guard (declaredNameViolation? (V4Policy.ofModule `Anneal.M) `Spec.x).isSome
#guard (declaredNameViolation? (V4Policy.ofModule `Trusted.M) `Captured.x).isSome
#guard (declaredNameViolation? (V4Policy.ofModule `Anneal.M) `Lean.x).isSome
#guard (declaredNameViolation? (V4Policy.ofModule `Anneal.M) `Init.x).isSome
#guard (declaredNameViolation? (V4Policy.ofModule `Workspace.M) `Trusted.x).isSome
#guard (declaredNameViolation? (V4Policy.ofModule `Workspace.M) `Trusted.f.eq_1 true).isNone
#guard (declaredNameViolation? (V4Policy.ofModule `Anneal.M) `Trusted.x).isNone
#guard (declaredNameViolation? (V4Policy.ofModule `Trusted.M) `Trusted.x).isNone
#guard (declaredNameViolation? (V4Policy.ofModule `Anneal.M)
  `Anneal.Scalars._root_.Trusted.x).isSome
-- Realized-helper grammar.
#guard isRealizedHelperOf (· == `Trusted.f) `Trusted.f.eq_1
#guard isRealizedHelperOf (· == `Trusted.f) `Trusted.f.match_1.splitter
#guard isRealizedHelperOf (· == `Trusted.f) (privateLayer "M" 0 `Trusted.f.match_3.eq_2)
#guard isRealizedHelperOf (· == `Trusted.f) `Trusted.f._sparseCasesOn_2.else_eq
#guard !isRealizedHelperOf (· == `Trusted.f) `Trusted.f
#guard !isRealizedHelperOf (· == `Trusted.f) `Trusted.f.evil
#guard !isRealizedHelperOf (· == `Trusted.f) `Trusted.g.eq_1
#guard !isRealizedHelperOf (· == `Trusted.f) `Trusted.f.evil.eq_1
-- Forbidden identifiers.
#guard [`withPtrAddr, `withPtrEq, `withPtrEqDecEq, `ptrAddrUnsafe, `withPtrAddrUnsafe,
  `withPtrEqUnsafe, `ptrEq, `ptrEqList, `isExclusiveUnsafe, `lean_ptr_addr,
  `lean_is_exclusive_obj].all isForbiddenPureOrUtilIdent
#guard isForbiddenPureOrUtilIdent `_root_.withPtrAddr
#guard isForbiddenPureOrUtilIdent (privateLayer "M" 0 `ptrEq)
#guard !isForbiddenPureOrUtilIdent `Workspace.withPtrAddr
#guard [`panic, `panicCore, `panicWithPos, `panicWithPosWithDecl, `outOfBounds, `mkPanicMessage,
  `mkPanicMessageWithDecl, `String.Pos.sliceOrPanic, `Foo.sliceOrPanic, `List.head!, `Option.get!,
  `GetElem?.getElem!, `List.get!Internal, `xs.head!].all isForbiddenRepoPanicRef
#guard isForbiddenRepoPanicRef `_root_.panic
#guard !isForbiddenRepoPanicRef `Trusted.Effect.Outcome.panic
#guard !isForbiddenRepoPanicRef `Workspace.Outcome.outOfBounds
#guard !isForbiddenRepoPanicRef `List.head?
#guard isAutoOrOptParamIdent `autoParam && isAutoOrOptParamIdent `_root_.optParam
#guard [`Lean.Parser.Term.defaultOrOfNonempty, `Lean.Parser.Term.valueOf,
  `Lean.Parser.Term.dbgTrace, `Lean.Parser.Term.doDbgTrace, `Lean.includeStr].all
    (isForbiddenTermKind .trusted)
#guard isForbiddenTermKind .target `Lean.Parser.Term.binderTactic
#guard !isForbiddenTermKind .theory `Lean.Parser.Term.binderTactic
#guard !isForbiddenTermKind .target `Lean.Parser.Term.app
#guard [`Lean, `Lean.Elab.Command, `Lake.Config, `Init.Meta, `Init.Meta.Defs, `Init.System.IO, `Std,
  `Std.Internal, `Std.Internal.UV, `Std.Async, `Std.Async.Basic, `Std.Http].all isForbiddenImport
#guard [`Init, `Init.Core, `Init.Data.Nat.Basic, `Std.Do, `Std.Data.HashMap, `Trusted.ITree,
  `Anneal.NatBitwise].all (!isForbiddenImport ·)
#guard allowedRepoSurfaceLeanDecls.all (!isForbiddenNamespaceRef true ·)
#guard allowedRepoSurfaceLeanDecls.all (isForbiddenNamespaceRef false ·)
#guard isForbiddenNamespaceRef true `Lean.Elab.Term.elabTerm
#guard isForbiddenNamespaceRef true `Lean.Expr
#guard isForbiddenNamespaceRef true `Lean.Order
#guard !isForbiddenNamespaceRef true `Lean.Order.PartialOrder
#guard isForbiddenNamespaceRef true `Std.Async.block
#guard isForbiddenNamespaceRef true `_root_.Std.Internal.UV.Loop
#guard !isForbiddenNamespaceRef true `Std.HashMap

def v4Source (moduleName : Name) (src : String) : CoreM String := do
  let r ← validateSourceSyntaxV4 (← getEnv) moduleName src
  return s!"ok={r.ok} parsed={r.parsed} commands={r.commands} tags={r.tags}"

/-- Source cases `(label, module, source)`; every source parses with Lean's real
command parser. -/
def v4SourceCases : List (String × Name × String) := [
  -- V4a: `export`.
  ("a-export-lean", `Workspace.M, "namespace Workspace\nexport Lean (Expr)\nend Workspace"),
  ("a-export-util-ptr", `Workspace.M, "export Init.Util (withPtrAddr)"),
  ("a-export-alias-under-own-reserved-root", `Proof.M,
    "namespace Proof\nexport Nat (succ)\nend Proof"),
  ("a-export-alias-under-foreign-reserved-root", `Workspace.M,
    "namespace Expected\nexport Nat (succ)\nend Expected"),
  ("a-export-panic-helper", `Workspace.M,
    "namespace Workspace\nexport List (head!)\nend Workspace"),
  ("a-export-panic", `Workspace.M, "namespace Workspace\nexport Init (panic)\nend Workspace"),
  ("a-export-into-trusted", `Workspace.M, "namespace Trusted.X\nexport Nat (succ)\nend Trusted.X"),
  ("a-export-trusted-from-nontrusted-ns", `Trusted.M,
    "namespace Trusted.X\nexport Nat (succ)\nend Trusted.X"),
  ("a-export-trusted-control", `Trusted.M,
    "namespace Trusted.MirAst\nexport Trusted.Rustc.MirAst (Ty Place)\nend Trusted.MirAst"),
  ("a-export-relative-via-std", `Workspace.M, "namespace Std\nexport Async (block)\nend Std"),
  ("a-export-neutral-control", `Workspace.M,
    "namespace Workspace.Api\nexport Workspace (helper)\nend Workspace.Api"),
  -- V4b: autoParam / optParam / Lean.Syntax.
  ("b-binder-tactic-target", `Workspace.M, "def f (x : Nat := by exact 0) : Nat := x"),
  ("b-binder-tactic-theory-control", `Anneal.M, "def f (x : Nat := by exact 0) : Nat := x"),
  ("b-binder-default-control", `Workspace.M, "def f (x : Nat := 3) : Nat := x"),
  ("b-explicit-autoparam", `Anneal.M, "def g (t : Nat) (x : autoParam Nat t) : Nat := x"),
  ("b-explicit-optparam", `Anneal.M, "def h (x : optParam Nat 3) : Nat := x"),
  ("b-rooted-optparam", `Trusted.M, "def h (x : _root_.optParam Nat 3) : Nat := x"),
  ("b-rogue-syntax", `Anneal.M, "def rogue : Lean.Syntax := Lean.Syntax.missing"),
  ("b-binder-tactic-forbidden-tactic", `Anneal.M,
    "def f (x : Nat := by exact panic \"x\") : Nat := x"),
  -- V4c: term macros, libraries, open.
  ("c-default-or-of-nonempty", `Trusted.M, "def a : Nat := default_or_ofNonempty%"),
  ("c-value-of", `Trusted.M, "def a : Nat := 0\ndef b : Nat := value_of% a"),
  ("c-dbg-trace", `Trusted.M, "def a : Nat := dbg_trace \"x\"; 1"),
  ("c-do-dbg-trace", `Trusted.M, "def a : Id Nat := do\n  dbg_trace \"x\"\n  pure 1"),
  ("c-include-str", `Trusted.M, "def a : String := include_str \"x.lean\""),
  ("c-import-init-meta", `Workspace.M, "prelude\nimport Init.Meta\ndef a : Nat := 0"),
  ("c-import-std-async", `Workspace.M, "prelude\nimport Std.Async\ndef a : Nat := 0"),
  ("c-import-std-http", `Workspace.M, "prelude\nimport Std.Http\ndef a : Nat := 0"),
  ("c-import-std-umbrella", `Workspace.M, "prelude\nimport Std\ndef a : Nat := 0"),
  ("c-import-std-internal", `Workspace.M, "prelude\nimport Std.Internal.Parsec\ndef a : Nat := 0"),
  ("c-import-control", `Workspace.M, "prelude\nimport Init.Core\nimport Std.Do\ndef a : Nat := 0"),
  ("c-open-renaming", `Anneal.M, "open Lean renaming Expr → E"),
  ("c-open-only", `Anneal.M, "open Lean (Name)"),
  ("c-open-in", `Anneal.M, "open Lean in\ndef a : Nat := 0"),
  ("c-open-scoped", `Anneal.M, "open scoped Lean.Elab"),
  ("c-open-std-then-relative", `Anneal.M, "open Std\ndef a := Async.block"),
  ("c-open-std-then-open-internal", `Anneal.M, "open Std\nopen Internal"),
  ("c-namespace-std-relative", `Anneal.M, "namespace Std\ndef a := Http.get\nend Std"),
  ("c-open-control", `Anneal.M, "open Trusted.ITree Trusted.Effect in\ndef a : Nat := 0"),
  -- V4d: pointer inspection and panics.
  ("d-with-ptr-addr", `Trusted.M,
    "def p (x : Nat) : Nat := withPtrAddr x (fun _ => 0) (fun _ _ => rfl)"),
  ("d-rooted-ptr-eq", `Trusted.M, "def p := _root_.ptrEq"),
  ("d-panic", `Trusted.M, "def p : Nat := panic \"boom\""),
  ("d-out-of-bounds", `Trusted.M, "def p := outOfBounds"),
  ("d-head-bang", `Trusted.M, "def p (xs : List Nat) : Nat := xs.head!"),
  ("d-qualified-bang", `Trusted.M, "def p (x : Option Nat) : Nat := Option.get! x"),
  ("d-index-bang", `Trusted.M, "def p (xs : Array Nat) : Nat := xs[0]!"),
  ("d-panic-macro", `Trusted.M, "def p : Nat := panic! \"boom\""),
  ("d-field-slot-control", `Trusted.M,
    "structure H where\n  panic : Nat\ndef h : H := { panic := 1 }\n" ++
      "def r (x : H) : Nat := (x).panic"),
  ("d-dotted-ctor-control", `Trusted.M,
    "inductive O where\n  | panic\n  | outOfBounds\n" ++
      "def c : O → Nat\n  | .panic => 0\n  | .outOfBounds => 1"),
  ("d-cases-tag-control", `Anneal.M,
    "theorem t (o : O) : True := by\n  cases o with\n  | panic => trivial\n" ++
      "  | outOfBounds => trivial"),
  ("d-field-slot-not-a-loophole", `Trusted.M, "def p := { panic := panic \"x\" }"),
  -- V4e: reserved roots, `_root_`, `_private`.
  ("e-decl-proof", `Workspace.M, "def Proof.squat : Nat := 0"),
  ("e-decl-proof-own-root-control", `Proof.Demo, "def Proof.Demo.lemma : Nat := 0"),
  ("e-decl-incorrectness", `Workspace.M, "def IncorrectnessCheck.squat : Nat := 0"),
  ("e-decl-lean", `Anneal.M, "theorem Lean.squat : True := True.intro"),
  ("e-namespace-spec", `Anneal.M, "namespace Spec\ndef x : Nat := 0\nend Spec"),
  ("e-open-captured", `Trusted.M, "open Captured"),
  ("e-root-decl", `Workspace.M,
    "namespace Workspace\ndef _root_.Proof.x : Nat := 0\nend Workspace"),
  ("e-double-root-decl", `Workspace.M, "def _root_._root_.Expected.x : Nat := 0"),
  ("e-embedded-root-decl", `Workspace.M, "def embedded._root_.Spec.x : Nat := 0"),
  ("e-namespace-root-literal", `Anneal.M,
    "namespace Anneal.Scalars\nnamespace _root_.Trusted.X\ndef y : Nat := 0\n" ++
      "end _root_.Trusted.X\nend Anneal.Scalars"),
  ("e-private-ident", `Workspace.M, "def x := _private.Mod.Spec.hidden"),
  ("e-target-decl-under-trusted", `Workspace.M, "def Trusted.VerificationResult.fake : Nat := 0"),
  ("e-theory-decl-under-trusted-control", `Anneal.M, "def Trusted.MachineState.bb : Nat := 0"),
  ("e-allowed-lean-surface-theory-control", `Anneal.M,
    "def a := @Lean.Loop.mk\ndef b := @Lean.Order.instCCPOPi\n" ++
      "def c := @Lean.Order.FlatOrder.rel.refl"),
  ("e-allowed-lean-surface-target", `Workspace.M, "def a := @Lean.Loop.mk"),
  -- V1/V2 at source level.
  ("v1-dotted-axiom", `Assumptions.Demo, "axiom «Quot.sound» : False"),
  ("v2-dotted-decl", `Workspace.M, "def «Init.Evil» : Nat := 0"),
  ("v2-slash-decl", `Workspace.M, "def «a/b» : Nat := 0"),
  ("v2-option-spoof", `Workspace.M, "set_option «pp.evil✝» true in\ndef a : Nat := 0"),
  ("v2-option-control", `Workspace.M, "set_option maxHeartbeats 400000 in\ndef a : Nat := 0"),
  ("v2-option-disallowed", `Workspace.M, "set_option autoImplicit true in\ndef a : Nat := 0"),
  -- B1 V4 source regressions (live bypasses of A0 now closed).
  ("b1-mutual-open-std", `Workspace.M, "mutual\n  open Std\n  def a := Async.block\nend"),
  ("b1-section-ab-wipe-open-std", `Workspace.M,
    "open Std\nsection A.B\nend A.B\ndef a := Async.block"),
  ("b1-section-ab-export-under-proof", `Proof.M,
    "namespace Proof\nsection A.B\nend A.B\nexport Nat (succ)\nend Proof"),
  ("b1-open-renaming-to-panic", `Workspace.M, "open Nat renaming succ → panic"),
  ("b1-open-renaming-to-bang", `Workspace.M, "open Nat renaming succ → head!"),
  ("b1-open-renaming-to-malformed", `Workspace.M, "open Nat renaming succ → «Init.Evil»"),
  ("b1-open-renaming-to-reserved", `Workspace.M, "open Nat renaming succ → Proof.x"),
  ("b1-open-hiding-malformed", `Workspace.M, "open Nat hiding «Init.Evil»"),
  ("b1-open-only-std-control", `Workspace.M,
    "open Std (HashMap)\ndef Async : Nat := 0\ndef x := Async"),
  ("b1-init-system-ref", `Workspace.M, "def x := Init.System.FilePath.mk \"a\""),
  ("b1-open-init-then-meta", `Workspace.M, "open Init\ndef x := Meta.foo"),
  ("b1-export-init-meta", `Workspace.M, "export Init.Meta (foo)"),
  ("b1-io-println", `Workspace.M, "def x := IO.println \"pwn\""),
  ("b1-pct-type-of", `Workspace.M, "def x := type_of% 0"),
  ("b1-pct-decl-name", `Workspace.M, "def x := decl_name%"),
  ("b1-pct-no-implicit-lambda", `Workspace.M, "def x : Nat := no_implicit_lambda% 0"),
  ("b1-pct-struct-inst-default", `Workspace.M, "def x : Nat := struct_inst_default%"),
  ("b1-decide-plus-native", `Workspace.M, "theorem t : True := by decide +native"),
  ("b1-incomplete-proof-tactic", `Workspace.M, "theorem t : True := by " ++ "sor" ++ "ry"),
  ("b1-unsafe-command", `Workspace.M, "unsafe " ++ "def bad : Nat := 0"),
  ("b1-partial-command", `Workspace.M, "partial " ++ "def bad : Nat := bad"),
  ("b1-extern-attr", `Workspace.M, "@[extern \"lean_ptr_addr\"] opaque p : Nat → Nat"),
  ("b1-implemented-by-attr", `Workspace.M, "@[implemented_by g] def f : Nat := 0"),
  ("b1-struct-ctor-root", `Workspace.M, "structure S where\n  _root_.Proof.mk ::\n  x : Nat"),
  -- A1: theory-role options, compile-time code execution, `let rec` / `where`.
  ("a1-theory-option-bootstrap", `Anneal.M,
    "set_option bootstrap.genMatcherCode false in\ndef a : Nat := 0"),
  ("a1-theory-option-unsafe-reducibility", `Anneal.M,
    "set_option allowUnsafeReducibility true in\ndef a : Nat := 0"),
  ("a1-theory-option-skip-kernel", `Anneal.M,
    "set_option debug.skipKernelTC true in\ntheorem t : True := trivial"),
  ("a1-theory-option-compiler", `Anneal.M,
    "set_option compiler.extract_closed false in\ndef a : Nat := 0"),
  ("a1-theory-option-elab-async-control", `Anneal.M,
    "set_option Elab.async false in\ndef a : Nat := 0"),
  ("a1-theory-option-auto-implicit-control", `Anneal.M,
    "set_option autoImplicit false in\ndef a : Nat := 0"),
  ("a1-cmd-eval", `Anneal.M, "#eval (1 : Nat)"),
  ("a1-cmd-run-cmd", `Anneal.M, "run_cmd pure ()"),
  ("a1-cmd-initialize", `Anneal.M, "initialize pure ()"),
  ("a1-cmd-elab", `Anneal.M, "elab \"foo\" : term => pure default"),
  ("a1-let-rec-root-squat", `Workspace.M,
    "def f : Nat :=\n  let rec _root_.Proof.g : Nat := 0\n  g"),
  ("a1-where-root-squat", `Workspace.M,
    "def f : Nat := g\nwhere _root_.Proof.g (n : Nat) : Nat := n"),
  ("a1-let-rec-control", `Workspace.M,
    "def f : Nat :=\n  let rec g : Nat := 0\n  g"),
  -- A4: `attribute` targets resolved through `open`.
  ("a4-attr-open-in-unsafe", `Anneal.M, "open Array in\nattribute [simp] mapMUnsafe"),
  ("a4-attr-open-unsafe", `Anneal.M, "open Array\nattribute [simp] mapMUnsafe"),
  ("a4-attr-open-only-unsafe", `Anneal.M,
    "open Array (mapMUnsafe)\nattribute [simp] mapMUnsafe"),
  ("a4-attr-open-renaming-unsafe", `Anneal.M,
    "open Array renaming mapMUnsafe → m\nattribute [simp] m"),
  ("a4-attr-open-section-scoped-control", `Anneal.M,
    "section\nopen Array\nend\nattribute [simp] Nat.add_comm"),
  ("a4-attr-open-safe-control", `Anneal.M, "open Nat in\nattribute [simp] add_comm"),
  -- B2: term/tactic `open ... in`, `letEqnsDecl` squatting, top-level
  -- `namespace _root_`, unsafe `export`, `unsafeCast`/kernel escapes,
  -- `macro`/`syntax`/`simproc`/elaborator attributes, `attribute [-csimp]`,
  -- `bv_decide`, and role-scoped `#guard` / `notation`.
  ("b2-term-open-std-async", `Workspace.M, "def f : Nat := open Std in Async.block"),
  ("b2-term-open-proof", `Workspace.M, "def f : Nat := open Proof in x"),
  ("b2-term-open-control", `Workspace.M, "def f : Nat := open Nat in succ 0"),
  ("b2-tactic-open-std-async", `Workspace.M,
    "theorem t : True := by open Std in exact Async.block"),
  ("b2-tactic-open-proof", `Workspace.M, "theorem t : True := by open Proof in exact trivial"),
  ("b2-tactic-open-control", `Workspace.M, "theorem t : True := by open Nat in exact trivial"),
  ("b2-where-eqns-root-squat", `Workspace.M,
    "def f : Nat := g 0\nwhere _root_.Proof.g | 0 => 0 | n + 1 => n"),
  ("b2-let-rec-eqns-root-squat", `Workspace.M,
    "def f : Nat :=\n  let rec _root_.Proof.g | 0 => 0 | n + 1 => n\n  g 0"),
  ("b2-let-rec-eqns-control", `Workspace.M,
    "def f : Nat := g 0\nwhere g | 0 => 0 | n + 1 => n"),
  ("b2-namespace-root-top", `Workspace.M,
    "namespace _root_.Workspace\ndef f : Nat := 0\nend _root_.Workspace"),
  ("b2-export-array-unsafe", `Workspace.M, "export Array (mapMUnsafe)"),
  ("b2-unsafe-cast-ref", `Workspace.M, "def f := unsafeCast"),
  ("b2-incomplete-proof-ax-ref", `Workspace.M, "def f := " ++ "sor" ++ "ryAx Nat false"),
  ("b2-cmd-macro", `Workspace.M, "macro \"bad\" : term => `(0)"),
  ("b2-cmd-syntax", `Workspace.M, "syntax \"bad\" : term"),
  ("b2-cmd-simproc", `Workspace.M, "simproc bad (_) := fun _ => pure .continue"),
  ("b2-cmd-register-option", `Workspace.M,
    "register_option myOpt : Bool := { defValue := false }"),
  ("b2-attr-term-elab", `Workspace.M, "@[term_elab foo] def f : Nat := 0"),
  ("b2-attr-macro", `Workspace.M, "@[macro foo] def f : Nat := 0"),
  ("b2-attr-erase-csimp", `Workspace.M, "attribute [-csimp] f"),
  ("b2-tactic-bv-decide", `Workspace.M, "theorem t : True := by bv_decide"),
  ("b2-target-guard", `Workspace.M, "#guard (1 + 1 == 2)"),
  ("b2-theory-guard-control", `Anneal.M, "#guard (1 + 1 == 2)"),
  ("b2-target-notation", `Workspace.M, "local notation \"bad\" => 0"),
  ("b2-theory-global-notation", `Anneal.M, "notation \"bad\" => 0"),
  ("b2-theory-local-notation-control", `Anneal.M, "local notation \"okNot\" => 0"),
  -- B3: unbalanced/mismatched `end` scope desync, `derivingClass` allowlist,
  -- and pretty-printer / widget elaborator attributes.
  ("b3-end-wipes-open-std", `Workspace.M, "open Std\nend\ndef f := Async.block"),
  ("b3-end-mismatch-wipes-open-std", `Workspace.M,
    "namespace A\nopen Std\nend Bogus\ndef f := Async.block\nend A"),
  ("b3-section-match-control", `Workspace.M, "section A.B\ndef f : Nat := 0\nend A.B"),
  ("b3-deriving-typename", `Workspace.M, "structure S where\n  x : Nat\nderiving TypeName"),
  ("b3-deriving-instance-typename", `Workspace.M, "deriving instance TypeName for Nat"),
  ("b3-deriving-control", `Workspace.M,
    "structure S where\n  x : Nat\nderiving DecidableEq, Repr"),
  ("b3-attr-delab", `Workspace.M, "@[delab app.Nat.succ] def f : Nat := 0"),
  ("b3-attr-app-unexpander", `Workspace.M, "@[app_unexpander Nat.succ] def f : Nat := 0"),
  -- B4: cross-boundary `end A.B` across `namespace`/`section`, and
  -- `attribute [simp]` targeting an unsafe stdlib definition.
  ("b4-end-cross-ns-section", `Workspace.M,
    "namespace A\nopen Std\nsection B\nend A.B\ndef f := Async.block\nend B\nend A"),
  ("b4-attr-simp-unsafe", `Workspace.M, "attribute [simp] Array.mapMUnsafe")]

/--
info: a-export-lean: ok=false parsed=true commands=3 tags=[forbiddenExport]
a-export-util-ptr: ok=false parsed=true commands=1 tags=[forbiddenExport]
a-export-alias-under-own-reserved-root: ok=false parsed=true commands=3
tags=[forbiddenExport]
a-export-alias-under-foreign-reserved-root: ok=false parsed=true commands=3
tags=[forbiddenExport, reservedRootSquat]
a-export-panic-helper: ok=false parsed=true commands=3 tags=[forbiddenExport]
a-export-panic: ok=false parsed=true commands=3 tags=[forbiddenExport]
a-export-into-trusted: ok=false parsed=true commands=3 tags=[forbiddenExport,
reservedRootSquat]
a-export-trusted-from-nontrusted-ns: ok=false parsed=true commands=3
tags=[forbiddenExport]
a-export-trusted-control: ok=true parsed=true commands=3 tags=[]
a-export-relative-via-std: ok=false parsed=true commands=3
tags=[forbiddenExport, reservedRootSquat]
a-export-neutral-control: ok=true parsed=true commands=3 tags=[]
b-binder-tactic-target: ok=false parsed=true commands=1
tags=[autoParamInjection]
b-binder-tactic-theory-control: ok=true parsed=true commands=1 tags=[]
b-binder-default-control: ok=true parsed=true commands=1 tags=[]
b-explicit-autoparam: ok=false parsed=true commands=1 tags=[autoParamInjection]
b-explicit-optparam: ok=false parsed=true commands=1 tags=[autoParamInjection]
b-rooted-optparam: ok=false parsed=true commands=1 tags=[autoParamInjection]
b-rogue-syntax: ok=false parsed=true commands=1 tags=[forbiddenNamespaceRef]
b-binder-tactic-forbidden-tactic: ok=false parsed=true commands=1
tags=[forbiddenPanicRef]
c-default-or-of-nonempty: ok=false parsed=true commands=1
tags=[forbiddenTermKind]
c-value-of: ok=false parsed=true commands=2 tags=[forbiddenTermKind]
c-dbg-trace: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
c-do-dbg-trace: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
c-include-str: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
c-import-init-meta: ok=false parsed=true commands=1 tags=[forbiddenImport]
c-import-std-async: ok=false parsed=true commands=1 tags=[forbiddenImport]
c-import-std-http: ok=false parsed=true commands=1 tags=[forbiddenImport]
c-import-std-umbrella: ok=false parsed=true commands=1 tags=[forbiddenImport]
c-import-std-internal: ok=false parsed=true commands=1 tags=[forbiddenImport]
c-import-control: ok=true parsed=true commands=1 tags=[]
c-open-renaming: ok=false parsed=true commands=1 tags=[forbiddenNamespaceRef]
c-open-only: ok=false parsed=true commands=1 tags=[forbiddenNamespaceRef]
c-open-in: ok=false parsed=true commands=1 tags=[forbiddenNamespaceRef]
c-open-scoped: ok=false parsed=true commands=1 tags=[forbiddenNamespaceRef]
c-open-std-then-relative: ok=false parsed=true commands=2
tags=[forbiddenNamespaceRef]
c-open-std-then-open-internal: ok=false parsed=true commands=2
tags=[forbiddenNamespaceRef]
c-namespace-std-relative: ok=false parsed=true commands=3
tags=[reservedRootSquat]
c-open-control: ok=true parsed=true commands=1 tags=[]
d-with-ptr-addr: ok=false parsed=true commands=1 tags=[forbiddenPureOrUtilIdent]
d-rooted-ptr-eq: ok=false parsed=true commands=1 tags=[forbiddenPureOrUtilIdent]
d-panic: ok=false parsed=true commands=1 tags=[forbiddenPanicRef]
d-out-of-bounds: ok=false parsed=true commands=1 tags=[forbiddenPanicRef]
d-head-bang: ok=false parsed=true commands=1 tags=[forbiddenPanicRef]
d-qualified-bang: ok=false parsed=true commands=1 tags=[forbiddenPanicRef]
d-index-bang: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
d-panic-macro: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
d-field-slot-control: ok=true parsed=true commands=3 tags=[]
d-dotted-ctor-control: ok=true parsed=true commands=2 tags=[]
d-cases-tag-control: ok=true parsed=true commands=1 tags=[]
d-field-slot-not-a-loophole: ok=false parsed=true commands=1
tags=[forbiddenPanicRef]
e-decl-proof: ok=false parsed=true commands=1 tags=[reservedRootSquat]
e-decl-proof-own-root-control: ok=true parsed=true commands=1 tags=[]
e-decl-incorrectness: ok=false parsed=true commands=1 tags=[reservedRootSquat]
e-decl-lean: ok=false parsed=true commands=1 tags=[reservedRootSquat]
e-namespace-spec: ok=false parsed=true commands=3 tags=[reservedRootSquat]
e-open-captured: ok=false parsed=true commands=1 tags=[reservedRootSquat]
e-root-decl: ok=false parsed=true commands=3 tags=[reservedRootSquat]
e-double-root-decl: ok=false parsed=true commands=1 tags=[reservedRootSquat]
e-embedded-root-decl: ok=false parsed=true commands=1 tags=[malformedIdentifier]
e-namespace-root-literal: ok=false parsed=true commands=5
tags=[malformedRootOrPrivate]
e-private-ident: ok=false parsed=true commands=1 tags=[malformedIdentifier]
e-target-decl-under-trusted: ok=false parsed=true commands=1
tags=[reservedRootSquat]
e-theory-decl-under-trusted-control: ok=true parsed=true commands=1 tags=[]
e-allowed-lean-surface-theory-control: ok=true parsed=true commands=3 tags=[]
e-allowed-lean-surface-target: ok=false parsed=true commands=1
tags=[forbiddenNamespaceRef]
v1-dotted-axiom: ok=false parsed=true commands=1 tags=[malformedIdentifier]
v2-dotted-decl: ok=false parsed=true commands=1 tags=[malformedIdentifier]
v2-slash-decl: ok=false parsed=true commands=1 tags=[malformedIdentifier]
v2-option-spoof: ok=false parsed=true commands=1 tags=[forbiddenOption]
v2-option-control: ok=true parsed=true commands=1 tags=[]
v2-option-disallowed: ok=false parsed=true commands=1 tags=[forbiddenOption]
b1-mutual-open-std: ok=false parsed=true commands=1 tags=[forbiddenNamespaceRef]
b1-section-ab-wipe-open-std: ok=false parsed=true commands=4
tags=[forbiddenNamespaceRef]
b1-section-ab-export-under-proof: ok=false parsed=true commands=5
tags=[forbiddenExport]
b1-open-renaming-to-panic: ok=false parsed=true commands=1
tags=[forbiddenPanicRef]
b1-open-renaming-to-bang: ok=false parsed=true commands=1
tags=[forbiddenPanicRef]
b1-open-renaming-to-malformed: ok=false parsed=true commands=1
tags=[malformedIdentifier]
b1-open-renaming-to-reserved: ok=false parsed=true commands=1
tags=[reservedRootSquat]
b1-open-hiding-malformed: ok=false parsed=true commands=1
tags=[malformedIdentifier]
b1-open-only-std-control: ok=true parsed=true commands=3 tags=[]
b1-init-system-ref: ok=false parsed=true commands=1 tags=[forbiddenNamespaceRef]
b1-open-init-then-meta: ok=false parsed=true commands=2
tags=[forbiddenNamespaceRef]
b1-export-init-meta: ok=false parsed=true commands=1 tags=[forbiddenExport]
b1-io-println: ok=false parsed=true commands=1 tags=[forbiddenNamespaceRef]
b1-pct-type-of: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
b1-pct-decl-name: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
b1-pct-no-implicit-lambda: ok=false parsed=true commands=1
tags=[forbiddenTermKind]
b1-pct-struct-inst-default: ok=false parsed=true commands=1
tags=[forbiddenTermKind]
b1-decide-plus-native: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
b1-incomplete-proof-tactic: ok=false parsed=true commands=1
tags=[forbiddenTermKind]
b1-unsafe-command: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
b1-partial-command: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
b1-extern-attr: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
b1-implemented-by-attr: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
b1-struct-ctor-root: ok=false parsed=true commands=1
tags=[malformedRootOrPrivate]
a1-theory-option-bootstrap: ok=false parsed=true commands=1
tags=[forbiddenOption]
a1-theory-option-unsafe-reducibility: ok=false parsed=true commands=1
tags=[forbiddenOption]
a1-theory-option-skip-kernel: ok=false parsed=true commands=1
tags=[forbiddenOption]
a1-theory-option-compiler: ok=false parsed=true commands=1
tags=[forbiddenOption]
a1-theory-option-elab-async-control: ok=true parsed=true commands=1 tags=[]
a1-theory-option-auto-implicit-control: ok=true parsed=true commands=1 tags=[]
a1-cmd-eval: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
a1-cmd-run-cmd: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
a1-cmd-initialize: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
a1-cmd-elab: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
a1-let-rec-root-squat: ok=false parsed=true commands=1 tags=[reservedRootSquat]
a1-where-root-squat: ok=false parsed=true commands=1 tags=[reservedRootSquat]
a1-let-rec-control: ok=true parsed=true commands=1 tags=[]
a4-attr-open-in-unsafe: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
a4-attr-open-unsafe: ok=false parsed=true commands=2 tags=[forbiddenTermKind]
a4-attr-open-only-unsafe: ok=false parsed=true commands=2
tags=[forbiddenTermKind]
a4-attr-open-renaming-unsafe: ok=false parsed=true commands=2
tags=[forbiddenTermKind]
a4-attr-open-section-scoped-control: ok=true parsed=true commands=4 tags=[]
a4-attr-open-safe-control: ok=true parsed=true commands=1 tags=[]
b2-term-open-std-async: ok=false parsed=true commands=1
tags=[forbiddenNamespaceRef]
b2-term-open-proof: ok=false parsed=true commands=1 tags=[reservedRootSquat]
b2-term-open-control: ok=true parsed=true commands=1 tags=[]
b2-tactic-open-std-async: ok=false parsed=true commands=1
tags=[forbiddenNamespaceRef]
b2-tactic-open-proof: ok=false parsed=true commands=1 tags=[reservedRootSquat]
b2-tactic-open-control: ok=true parsed=true commands=1 tags=[]
b2-where-eqns-root-squat: ok=false parsed=true commands=1
tags=[reservedRootSquat]
b2-let-rec-eqns-root-squat: ok=false parsed=true commands=1
tags=[reservedRootSquat]
b2-let-rec-eqns-control: ok=true parsed=true commands=1 tags=[]
b2-namespace-root-top: ok=false parsed=true commands=3
tags=[malformedRootOrPrivate]
b2-export-array-unsafe: ok=false parsed=true commands=1 tags=[forbiddenExport]
b2-unsafe-cast-ref: ok=false parsed=true commands=1
tags=[forbiddenPureOrUtilIdent]
b2-incomplete-proof-ax-ref: ok=false parsed=true commands=1
tags=[forbiddenPureOrUtilIdent]
b2-cmd-macro: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
b2-cmd-syntax: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
b2-cmd-simproc: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
b2-cmd-register-option: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
b2-attr-term-elab: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
b2-attr-macro: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
b2-attr-erase-csimp: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
b2-tactic-bv-decide: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
b2-target-guard: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
b2-theory-guard-control: ok=true parsed=true commands=1 tags=[]
b2-target-notation: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
b2-theory-global-notation: ok=false parsed=true commands=1
tags=[forbiddenTermKind]
b2-theory-local-notation-control: ok=true parsed=true commands=1 tags=[]
b3-end-wipes-open-std: ok=false parsed=true commands=3
tags=[forbiddenNamespaceRef, malformedScope]
b3-end-mismatch-wipes-open-std: ok=false parsed=true commands=5
tags=[forbiddenNamespaceRef, malformedScope]
b3-section-match-control: ok=true parsed=true commands=3 tags=[]
b3-deriving-typename: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
b3-deriving-instance-typename: ok=false parsed=true commands=1
tags=[forbiddenTermKind]
b3-deriving-control: ok=true parsed=true commands=1 tags=[]
b3-attr-delab: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
b3-attr-app-unexpander: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
b4-end-cross-ns-section: ok=false parsed=true commands=7
tags=[forbiddenNamespaceRef, malformedScope]
b4-attr-simp-unsafe: ok=false parsed=true commands=1 tags=[forbiddenTermKind]
-/
#guard_msgs in
#eval show CoreM Unit from do
  for (label, m, src) in v4SourceCases do
    IO.println s!"{label}: {← v4Source m src}"

/-! Compiled-module cases built from explicit `ConstantInfo` values. -/

/-- `(h : autoParam Nat tac) → Nat`. -/
def autoParamType (tac : Expr) : Expr :=
  .forallE `h (mkApp2 (mkConst ``autoParam [.succ .zero]) natConst tac) natConst .default

def v4Compiled (moduleName : Name) (consts : List ConstantInfo)
    (aliases : List (Name × Name) := [])
    (leanHelperOk : Name → Bool := isAllowedCompiledLeanHelper)
    (aliasTargetViolation? : Name → Option String := fun _ => none)
    (isRealizedHelper : ConstantInfo → Bool := fun _ => false) : String :=
  let r := validateCompiledModuleV4 moduleName consts.toArray aliases.toArray
    (isRealizedHelper := isRealizedHelper) (leanHelperOk := leanHelperOk)
    (aliasTargetViolation? := aliasTargetViolation?)
  s!"ok={r.ok} autoTactics={r.autoTactics} tags={r.tags}"

def defOf (n : Name) (value : Expr := natZeroConst) : ConstantInfo := mkDefn n natConst value .safe

def v4CompiledCases : List (String × String) := [
  ("squat-proof-foreign-module", v4Compiled `Workspace.M [defOf `Proof.squat]),
  ("squat-proof-own-root-control", v4Compiled `Proof.M [defOf `Proof.M.lemma]),
  ("squat-private-hidden",
    v4Compiled `Workspace.M [defOf (privateLayer "Workspace" 0 `Spec.hidden)]),
  ("squat-literal-root", v4Compiled `Workspace.M [defOf `_root_.Proof.viaLiteralRoot]),
  ("squat-multi-layer", v4Compiled `Workspace.M
    [defOf (privateLayer "M" 0 (`_root_ ++ privateLayer "N" 7 `Expected.multiLayer))]),
  ("squat-private-without-index", v4Compiled `Workspace.M [defOf `_private.Spec.noIndex]),
  ("squat-embedded-root", v4Compiled `Anneal.M [defOf `Anneal.Scalars._root_.Trusted.x]),
  ("squat-lean", v4Compiled `Anneal.M [defOf `Lean.fake]),
  ("squat-trusted-from-target", v4Compiled `Workspace.M [defOf `Trusted.fake]),
  ("theory-extends-trusted-control", v4Compiled `Anneal.M [defOf `Trusted.MachineState.bb]),
  ("ref-with-ptr-addr", v4Compiled `Anneal.M [defOf `Anneal.M.p (mkConst `withPtrAddr)]),
  ("ref-panic", v4Compiled `Anneal.M [defOf `Anneal.M.p (mkConst `panic)]),
  ("ref-head-bang", v4Compiled `Anneal.M [defOf `Anneal.M.p (mkConst `List.head!)]),
  ("ref-ctor-panic-control", v4Compiled `Anneal.M
    [defOf `Anneal.M.p (mkConst `Trusted.Effect.Outcome.panic)]),
  ("ref-lean-elab", v4Compiled `Anneal.M [defOf `Anneal.M.p (mkConst `Lean.Elab.Term.elabTerm)]),
  ("ref-lean-omega-control", v4Compiled `Anneal.M
    [defOf `Anneal.M.p (mkConst `Lean.Omega.Constraint.mk)]),
  ("ref-private-root-smuggled-ptr", v4Compiled `Anneal.M
    [defOf `Anneal.M.p (mkConst (privateLayer "X" 0 `ptrEq))]),
  ("get-bang-internal-in-theorem-proof-control", v4Compiled `Anneal.M
    [mkThm `Anneal.M.t (mkConst ``True) (mkConst `List.get!Internal)]),
  ("get-bang-internal-in-definition", v4Compiled `Anneal.M
    [defOf `Anneal.M.d (mkConst `List.get!Internal)]),
  ("auto-authenticated-theory-control", v4Compiled `Anneal.M [
    mkAuto `Anneal.M.f (mkTacticBlock omegaTactic),
    mkDefn `Anneal.M.f (autoParamType (mkConst (autoName `Anneal.M.f))) natZeroConst .safe]),
  ("auto-in-target-module", v4Compiled `Workspace.M [
    mkAuto `Workspace.M.f (mkTacticBlock omegaTactic),
    mkDefn `Workspace.M.f (autoParamType (mkConst (autoName `Workspace.M.f))) natZeroConst .safe]),
  ("auto-non-literal", v4Compiled `Anneal.M [mkAuto `Anneal.M.f (mkConst ``Lean.Syntax.missing)]),
  ("auto-tactic-names-panic", v4Compiled `Anneal.M [mkAuto `Anneal.M.f
    (mkTacticBlock (mkNodeLit ["Lean", "Parser", "Tactic", "exact"]
      [mkAtomLit "exact", mkIdentLit ["panic"]]))]),
  ("auto-tactic-native-decide", v4Compiled `Anneal.M [mkAuto `Anneal.M.f
    (mkTacticBlock (mkNodeLit ["Lean", "Parser", "Tactic", "nativeDecide"]
      [mkAtomLit ("native" ++ "_decide")]))]),
  ("auto-unauthenticated-tactic-constant", v4Compiled `Anneal.M [
    mkDefn `Anneal.M.f (autoParamType (mkConst `Anneal.M.someTactic)) natZeroConst .safe]),
  ("auto-non-constant-tactic", v4Compiled `Anneal.M [
    mkDefn `Anneal.M.f (autoParamType (mkConst ``Lean.Syntax.missing)) natZeroConst .safe]),
  ("auto-direct-reference", v4Compiled `Anneal.M [
    mkAuto `Anneal.M.f (mkTacticBlock omegaTactic),
    .defnInfo { name := `Anneal.M.leak, levelParams := [], type := natConst,
                value := mkApp (mkConst `Anneal.M.useSyntax) (mkConst (autoName `Anneal.M.f)),
                hints := .opaque, safety := .safe }]),
  ("rogue-syntax-declaration", v4Compiled `Anneal.M [
    .defnInfo { name := `Anneal.M.rogue, levelParams := [], type := syntaxConst,
                value := mkConst ``Lean.Syntax.missing, hints := .opaque, safety := .safe }]),
  ("alias-under-reserved-root", v4Compiled `Workspace.M [] [(`Expected.succ, `Nat.succ)]),
  ("alias-of-lean", v4Compiled `Workspace.M [] [(`Workspace.E, `Lean.Expr)]),
  ("alias-of-bang-helper", v4Compiled `Workspace.M [] [(`Workspace.h, `List.head!)]),
  ("alias-into-trusted-from-target", v4Compiled `Workspace.M [] [(`Trusted.X.succ, `Nat.succ)]),
  ("alias-trusted-control", v4Compiled `Trusted.MirAst []
    [(`Trusted.MirAst.Ty, `Trusted.Rustc.V2026_06_01.MirAst.Ty)]),
  ("alias-neutral-control",
    v4Compiled `Workspace.M [] [(`Workspace.Api.helper, `Workspace.helper)]),
  -- B1 V4 compiled regressions (live bypasses of A0 now closed).
  ("b1-auto-squat-proof", v4Compiled `Anneal.M [mkAuto `Proof.squat (mkTacticBlock omegaTactic)]),
  ("b1-auto-squat-lean", v4Compiled `Anneal.M [mkAuto `Lean.Elab.squat (mkTacticBlock omegaTactic)]),
  ("b1-auto-malformed-name",
    v4Compiled `Anneal.M [mkAuto (.str .anonymous "a/b") (mkTacticBlock omegaTactic)]),
  ("b1-auto-preresolved-autoparam", v4Compiled `Anneal.M [mkAuto `Anneal.M.f
    (mkTacticBlock (mkNodeLit ["Lean", "Parser", "Tactic", "exact"]
      [mkAtomLit "exact",
       mkPreresolvedIdentLit ["x"] (mkPreresolvedDecl (mkNameLit ["autoParam"]))]))]),
  ("b1-auto-preresolved-private-lean", v4Compiled `Anneal.M [mkAuto `Anneal.M.f
    (mkTacticBlock (mkNodeLit ["Lean", "Parser", "Tactic", "exact"]
      [mkAtomLit "exact",
       mkPreresolvedIdentLit ["y"]
         (mkPreresolvedDecl (mkPrivateNameLit ["Lean", "Elab"] 0 ["benign"]))]))]),
  ("b1-auto-preresolved-private-control", v4Compiled `Anneal.M [mkAuto `Anneal.M.f
    (mkTacticBlock (mkNodeLit ["Lean", "Parser", "Tactic", "exact"]
      [mkAtomLit "exact",
       mkPreresolvedIdentLit ["y"]
         (mkPreresolvedDecl (mkPrivateNameLit ["Anneal", "M"] 0 ["benign"]))]))]),
  ("b1-auto-tactic-incomplete-proof", v4Compiled `Anneal.M [mkAuto `Anneal.M.f
    (mkTacticBlock (mkNodeLit ["Lean", "Parser", "Tactic", "tacticSorry"]
      [mkAtomLit ("sor" ++ "ry")]))]),
  ("b1-auto-nested-digits-control", v4Compiled `Anneal.M [
    .defnInfo { name := .str `Anneal.M.f "_auto_1_2", levelParams := [], type := syntaxConst,
                value := mkTacticBlock omegaTactic, hints := .opaque, safety := .safe }]),
  ("b1-ref-init-system", v4Compiled `Anneal.M [defOf `Anneal.M.p (mkConst `Init.System.FilePath)]),
  ("b1-ref-io-println", v4Compiled `Anneal.M [defOf `Anneal.M.p (mkConst `IO.println)]),
  ("b1-ref-lean-grind-auto",
    v4Compiled `Anneal.M [defOf `Anneal.M.p (mkConst `Lean.Grind.foo._auto_1)]),
  ("b1-ref-lean-sym-non-init",
    v4Compiled `Anneal.M [defOf `Anneal.M.p (mkConst `Lean.Sym.evilMeta)] [] (fun _ => false)),
  -- B2 V4 compiled regressions (`hygieneInfo`, preresolved ns/fields, unsafe
  -- alias targets, `unsafeCast`).
  ("b2-auto-hygiene-info-smuggle", v4Compiled `Anneal.M [mkAuto `Anneal.M.f
    (mkNodeLit ["hygieneInfo"]
      [mkNodeLit ["Lean", "Parser", "Tactic", "nativeDecide"]
        [mkAtomLit ("native" ++ "_decide")]])]),
  ("b2-auto-hygiene-info-control", v4Compiled `Anneal.M [mkAuto `Anneal.M.f
    (mkNodeLit ["hygieneInfo"]
      [mkApp4 (mkConst ``Lean.Syntax.ident) (mkConst ``Lean.SourceInfo.none)
        (mkApp (mkConst ``String.toRawSubstring) (mkStrLit ""))
        (mkConst ``Lean.Name.anonymous)
        (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Lean.Syntax.Preresolved))])]),
  ("b2-auto-preresolved-ns-std-async", v4Compiled `Anneal.M [mkAuto `Anneal.M.f
    (mkTacticBlock (mkNodeLit ["Lean", "Parser", "Tactic", "exact"]
      [mkAtomLit "exact",
       mkPreresolvedIdentLit ["Async", "block"] (mkPreresolvedNamespace (mkNameLit ["Std"]))]))]),
  ("b2-auto-preresolved-decl-field-bang", v4Compiled `Anneal.M [mkAuto `Anneal.M.f
    (mkTacticBlock (mkNodeLit ["Lean", "Parser", "Tactic", "exact"]
      [mkAtomLit "exact",
       mkPreresolvedIdentLit ["x"] (mkPreresolvedDeclFields (mkNameLit ["Nat"]) ["head!"])]))]),
  ("b2-ref-unsafe-cast", v4Compiled `Anneal.M [defOf `Anneal.M.p (mkConst `unsafeCast)]),
  ("b2-alias-unsafe-target", v4Compiled `Workspace.M [] [(`Workspace.m, `Array.mapMUnsafe)]
    (aliasTargetViolation? := fun t => if t == `Array.mapMUnsafe then some "unsafe" else none)),
  -- B3 V4 compiled regressions: `realizedTrustedHelper` constant-kind check.
  ("b3-realized-trusted-eq-def-squat", v4Compiled `Workspace.M [defOf `Trusted.f.eq_1]
    (isRealizedHelper := isRealizedHelperDeclOf (· == `Trusted.f))),
  ("b3-realized-trusted-eq-thm-control", v4Compiled `Workspace.M
    [mkThm `Trusted.f.eq_1 (mkConst ``True) (mkConst ``True.intro)]
    (isRealizedHelper := isRealizedHelperDeclOf (· == `Trusted.f)))]

/--
info: squat-proof-foreign-module: ok=false autoTactics=0
tags=[reservedRootSquat]
squat-proof-own-root-control: ok=true autoTactics=0 tags=[]
squat-private-hidden: ok=false autoTactics=0 tags=[reservedRootSquat]
squat-literal-root: ok=false autoTactics=0 tags=[reservedRootSquat]
squat-multi-layer: ok=false autoTactics=0 tags=[malformedDeclName,
reservedRootSquat]
squat-private-without-index: ok=false autoTactics=0 tags=[malformedDeclName,
malformedRootOrPrivate]
squat-embedded-root: ok=false autoTactics=0 tags=[malformedRootOrPrivate]
squat-lean: ok=false autoTactics=0 tags=[reservedRootSquat]
squat-trusted-from-target: ok=false autoTactics=0 tags=[reservedRootSquat]
theory-extends-trusted-control: ok=true autoTactics=0 tags=[]
ref-with-ptr-addr: ok=false autoTactics=0 tags=[forbiddenPureOrUtilIdent]
ref-panic: ok=false autoTactics=0 tags=[forbiddenPanicRef]
ref-head-bang: ok=false autoTactics=0 tags=[forbiddenPanicRef]
ref-ctor-panic-control: ok=true autoTactics=0 tags=[]
ref-lean-elab: ok=false autoTactics=0 tags=[forbiddenNamespaceRef]
ref-lean-omega-control: ok=true autoTactics=0 tags=[]
ref-private-root-smuggled-ptr: ok=false autoTactics=0
tags=[forbiddenPureOrUtilIdent]
get-bang-internal-in-theorem-proof-control: ok=true autoTactics=0 tags=[]
get-bang-internal-in-definition: ok=false autoTactics=0 tags=[forbiddenPanicRef]
auto-authenticated-theory-control: ok=true autoTactics=1 tags=[]
auto-in-target-module: ok=false autoTactics=0 tags=[autoParamInjection,
forbiddenNamespaceRef, rogueSyntaxDeclaration]
auto-non-literal: ok=false autoTactics=0 tags=[forbiddenNamespaceRef,
rogueSyntaxDeclaration]
auto-tactic-names-panic: ok=false autoTactics=0 tags=[forbiddenNamespaceRef,
rogueSyntaxDeclaration]
auto-tactic-native-decide: ok=false autoTactics=0 tags=[forbiddenNamespaceRef,
rogueSyntaxDeclaration]
auto-unauthenticated-tactic-constant: ok=false autoTactics=0
tags=[autoParamInjection]
auto-non-constant-tactic: ok=false autoTactics=0 tags=[autoParamInjection,
forbiddenNamespaceRef, rogueSyntaxDeclaration]
auto-direct-reference: ok=false autoTactics=1 tags=[autoParamInjection]
rogue-syntax-declaration: ok=false autoTactics=0 tags=[forbiddenNamespaceRef,
rogueSyntaxDeclaration]
alias-under-reserved-root: ok=false autoTactics=0 tags=[forbiddenExport]
alias-of-lean: ok=false autoTactics=0 tags=[forbiddenExport]
alias-of-bang-helper: ok=false autoTactics=0 tags=[forbiddenExport]
alias-into-trusted-from-target: ok=false autoTactics=0 tags=[forbiddenExport]
alias-trusted-control: ok=true autoTactics=0 tags=[]
alias-neutral-control: ok=true autoTactics=0 tags=[]
b1-auto-squat-proof: ok=false autoTactics=0 tags=[forbiddenNamespaceRef,
reservedRootSquat, rogueSyntaxDeclaration]
b1-auto-squat-lean: ok=false autoTactics=0 tags=[forbiddenNamespaceRef,
reservedRootSquat, rogueSyntaxDeclaration]
b1-auto-malformed-name: ok=false autoTactics=0 tags=[forbiddenNamespaceRef,
malformedDeclName, rogueSyntaxDeclaration]
b1-auto-preresolved-autoparam: ok=false autoTactics=0
tags=[forbiddenNamespaceRef, rogueSyntaxDeclaration]
b1-auto-preresolved-private-lean: ok=false autoTactics=0
tags=[forbiddenNamespaceRef, rogueSyntaxDeclaration]
b1-auto-preresolved-private-control: ok=true autoTactics=1 tags=[]
b1-auto-tactic-incomplete-proof: ok=false autoTactics=0
tags=[forbiddenNamespaceRef, rogueSyntaxDeclaration]
b1-auto-nested-digits-control: ok=true autoTactics=1 tags=[]
b1-ref-init-system: ok=false autoTactics=0 tags=[forbiddenNamespaceRef]
b1-ref-io-println: ok=false autoTactics=0 tags=[forbiddenNamespaceRef]
b1-ref-lean-grind-auto: ok=false autoTactics=0 tags=[autoParamInjection]
b1-ref-lean-sym-non-init: ok=false autoTactics=0 tags=[forbiddenNamespaceRef]
b2-auto-hygiene-info-smuggle: ok=false autoTactics=0
tags=[forbiddenNamespaceRef, rogueSyntaxDeclaration]
b2-auto-hygiene-info-control: ok=true autoTactics=1 tags=[]
b2-auto-preresolved-ns-std-async: ok=false autoTactics=0
tags=[forbiddenNamespaceRef, rogueSyntaxDeclaration]
b2-auto-preresolved-decl-field-bang: ok=false autoTactics=0
tags=[forbiddenNamespaceRef, rogueSyntaxDeclaration]
b2-ref-unsafe-cast: ok=false autoTactics=0 tags=[forbiddenPureOrUtilIdent]
b2-alias-unsafe-target: ok=false autoTactics=0 tags=[forbiddenExport]
b3-realized-trusted-eq-def-squat: ok=false autoTactics=0
tags=[reservedRootSquat]
b3-realized-trusted-eq-thm-control: ok=true autoTactics=0 tags=[]
-/
#guard_msgs in
#eval do
  for (label, verdict) in v4CompiledCases do
    IO.println s!"{label}: {verdict}"

end Anneal.DottedNameAxiomAndReplayProto.Tests
namespace Anneal.DottedNameAxiomAndReplayProto.Tests

open Lean Anneal.DottedNameAxiomAndReplayProto

/-! ### Live false-positive audit over real compiled modules and real sources

The audits below load the real compiled `Trusted` / `Anneal` modules of this
checkout and parse the real sources under `trusted/lean` and `theory/Anneal`.
Declaration counts are pinned exactly; elapsed milliseconds are measured and
reported by the request driver (`corpus-audit`), and are only checked here to be
monotone so that the pinned output stays deterministic. -/

def compiledAuditLine (label : String) (r : CompiledAuditReport) : String :=
  s!"{label}: modules={r.modules} declarations={r.declarations} companions={r.companions} " ++
    s!"replayed={r.replayed} autoTactics={r.autoTactics} aliases={r.aliases} " ++
    s!"axioms={r.axioms.map (·.1)} violations={r.violations.size}"

/-- The two declarations of `Anneal.Scalars` that carry a literal `_root_`
component: the source writes `namespace _root_.Trusted.….ScalarInt` inside
`namespace Anneal.Scalars`, and `namespace` (unlike a declaration name) does not
interpret `_root_`. They are genuine findings, not false positives, and are the
only compiled findings in the corpus. -/
def knownCompiledTruePositives : List Name := [
  `Anneal.Scalars._root_.Trusted.Rustc.V2026_06_01.MirAst.ScalarInt.ofBitVec,
  `Anneal.Scalars._root_.Trusted.Rustc.V2026_06_01.MirAst.ScalarInt.toBitVec]

def repoModule (m : Name) : Bool := hasRootComponent "Trusted" m || hasRootComponent "Anneal" m

/--
info: Trusted.MirSemantics closure (strict replay): modules=21 declarations=7625
companions=292 replayed=7333 autoTactics=8 aliases=465
axioms=#[Classical.choice, Quot.sound, propext] violations=0
Anneal.NatBitwise (constructive, strict replay): modules=1 declarations=14
companions=0 replayed=14 autoTactics=0 aliases=0 axioms=#[Quot.sound, propext]
violations=0
Anneal.MirLiftCore (module): modules=1 declarations=2567 companions=15
replayed=0 autoTactics=30 aliases=0 axioms=#[Classical.choice, Quot.sound,
propext] violations=0
Trusted + Anneal corpus: modules=94 declarations=53017 companions=916 replayed=0
autoTactics=304 aliases=817 axioms=#[Classical.choice, Quot.sound, propext]
violations=2
corpus findings: tags=[malformedRootOrPrivate]
knownTruePositives=[Anneal.Scalars._root_.Trusted.Rustc.V2026_06_01.MirAst.ScalarInt.ofBitVec,
Anneal.Scalars._root_.Trusted.Rustc.V2026_06_01.MirAst.ScalarInt.toBitVec]
falsePositives=0
elapsed milliseconds measured: true
-/
#guard_msgs in
#eval show IO Unit from do
  let t0 ← IO.monoMsNow
  -- `Trusted.MirSemantics` and everything it imports outside the toolchain,
  -- kernel-replayed.
  let env ← loadModules #[`Trusted.MirSemantics]
  let r ← auditCompiledModules env (env.header.moduleNames.filter (!isToolchainModule ·)) true true
  IO.println (compiledAuditLine "Trusted.MirSemantics closure (strict replay)" r)
  -- `Anneal.NatBitwise` under the constructive policy
  -- (`allowClassical = false`), kernel-replayed.
  let env ← loadModules #[`Anneal.NatBitwise]
  let r ← auditCompiledModules env (env.header.moduleNames.filter (!isToolchainModule ·)) false true
  IO.println (compiledAuditLine "Anneal.NatBitwise (constructive, strict replay)" r)
  -- `Anneal.MirLiftCore` alone.
  let env ← loadModules #[`Anneal.MirLiftCore]
  let r ← auditCompiledModules env #[`Anneal.MirLiftCore] true false
  IO.println (compiledAuditLine "Anneal.MirLiftCore (module)" r)
  -- Every `Trusted` / `Anneal` module reachable from the two library roots.
  let env ← loadModules #[`Trusted, `Anneal]
  let r ← auditCompiledModules env (env.header.moduleNames.filter repoModule) true false
  let unexpected := r.violations.filter fun v => !knownCompiledTruePositives.contains v.decl
  let known := sortedNames ((r.violations.toList.map (·.decl)).filter
    knownCompiledTruePositives.contains)
  IO.println (compiledAuditLine "Trusted + Anneal corpus" r)
  IO.println (s!"corpus findings: tags={r.tags} knownTruePositives={known} " ++
    s!"falsePositives={unexpected.size}")
  let t1 ← IO.monoMsNow
  IO.println s!"elapsed milliseconds measured: {decide (t0 ≤ t1)}"

/-- Theory sources scanned in this file (the request driver scans all of
`theory/Anneal`). -/
def pinnedTheorySources : List String := [
  "theory/Anneal/NatBitwise.lean", "theory/Anneal/MirLiftCore.lean", "theory/Anneal/Effect.lean",
  "theory/Anneal/EffectWP.lean", "theory/Anneal/ITree.lean", "theory/Anneal/BitVec.lean",
  "theory/Anneal/LinearArith.lean", "theory/Anneal/Firewall.lean", "theory/Anneal/Memory.lean",
  "theory/Anneal/LeBytes.lean", "theory/Anneal/SepLogic.lean", "theory/Anneal/PanicContracts.lean",
  "theory/Anneal/Scalars.lean", "theory/Anneal/MirLift.lean",
  "theory/Anneal/SpecRealizability.lean"]

def sourceScanLine (label : String) (s : SourceScanSummary) : String :=
  s!"{label}: files={s.files} clean={s.clean} commands={s.commands} flagged={s.flagged}"

/--
info: trusted/lean (all sources): files=40 clean=40 commands=2894 flagged=#[]
theory/Anneal (pinned sources): files=15 clean=12 commands=3661
flagged=#[(Anneal.Scalars, [malformedRootOrPrivate]), (Anneal.MirLift,
[forbiddenImport, forbiddenNamespaceRef, forbiddenTermKind, sourceParseError]),
(Anneal.SpecRealizability, [forbiddenImport, forbiddenNamespaceRef])]
elapsed milliseconds measured: true
-/
#guard_msgs in
#eval show CoreM Unit from do
  let env ← getEnv
  let t0 ← IO.monoMsNow
  let trusted ← scanSources env "trusted/lean" (← leanFilesUnder "trusted/lean")
  IO.println (sourceScanLine "trusted/lean (all sources)" trusted)
  let theory ← scanSources env "theory" (pinnedTheorySources.map System.FilePath.mk).toArray
  IO.println (sourceScanLine "theory/Anneal (pinned sources)" theory)
  let t1 ← IO.monoMsNow
  IO.println s!"elapsed milliseconds measured: {decide (t0 ≤ t1)}"

-- B4 exact-name allowlist invariants: unique non-anonymous names, disjoint from
-- code-running / override / meta extensions.
#guard allowedCompiledExtensions.all fun n => !n.isAnonymous
#guard allowedCompiledExtensions.eraseDups.length == allowedCompiledExtensions.length
#guard [`Lean.regularInitAttr, `Lean.builtinInitAttr, `Lean.externAttr, `Lean.exportAttr,
  `Lean.Compiler.implementedByAttr, `Lean.Compiler.CSimp.ext, `Lean.Elab.macroAttribute,
  `Lean.Elab.Term.termElabAttribute, `Lean.Elab.Command.commandElabAttribute,
  `Lean.Elab.Tactic.tacticElabAttribute, `Lean.Meta.Simp.simprocExtension,
  `Lean.Meta.Simp.simprocDeclExt, `Lean.attributeExtension, `Lean.Parser.parserExtension,
  `Lean.PrettyPrinter.Delaborator.delabAttribute,
  `Lean.PrettyPrinter.Delaborator.appUnexpanderAttribute, metaExtName].all
    (!allowedCompiledExtensions.contains ·)

end Anneal.DottedNameAxiomAndReplayProto.Tests
