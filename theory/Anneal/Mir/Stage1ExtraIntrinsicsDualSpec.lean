/-
Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms.
-/

import Anneal.DualCorrespondenceBundle
import Anneal.Mir.DropBinderAndSubtypeBundle
import MiniRustSpec.Stage1ExtraIntrinsicsMR

/-!
# Episode 1 Dual-Authority Bundle: All 15 `Stage1ExtraIntrinsic` Ops,
# `rust#164472` `three_way_compare` Repeatability / Total-Order, `verus#3633`
# Raw-Pointer Copy Drop-Inertia, and `slice::from_raw_parts(_mut)` Wide-Pointer
# Closure (`Anneal.Mir.Stage1ExtraIntrinsicsDualSpec`)

Packages `MiniRustSpec.Stage1ExtraIntrinsicsMR` (root Lake) and
`LeanMiriSpec.Stage1ExtraIntrinsicsLM` (`examples/` Lake, reached solely through
the parameterized `S1LmAuthority` interface) as genuine
`Anneal.DualCorrespondenceBundle.DualCorrespondenceBundle` witnesses over
unmodified `Trusted.Rustc.V2026_06_01.MirSemantics`:

* **Authority 0 (Anneal Trusted MIR)**: `trustedVerdict` is
  `MiniRustSpec.Stage1ExtraIntrinsicsMR.mrS1TrustedObserve`, directly executing
  unmodified `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn` on every frozen
  `CapturedMir` fixture (`0..59`, `120` mode cells).
* **Authority 1 (MiniRust `d821c6e3`)**: `mrVerdict` is
  `MiniRustSpec.Stage1ExtraIntrinsicsMR.mrS1Observe` (`bootProgramM` /
  `runToStopM` over `BasicMemory` `Mach` and `TreeBorrowsMemory` `MachTB`, plus
  `evalUnOpM` and `checkPtrM`).
* **Authority 2 (LeanMiri)**: any `S1LmAuthority` whose 120-cell certificate
  `lmTableCheckOf A = true` holds; instantiated in Episode 2's cross-root test
  bridge directly over `LeanMiriSpec.Stage1ExtraIntrinsicsLM.lmS1Observe`.

**Exact 3-way classification** of the 60 cases × 2 modes (`s1ClassOf`):
* `threeWay` (`0..35`, `37..40`, `43..46`, `49..59`; 55 cases × 2 modes = 110
  cells): Trusted = MiniRust = LeanMiri with genuine normal returns or `.ub`
  (never `.unsupported`). Only case `51` (`verus#3633` write through copied
  `*mut Guarded` under live `FnEntry`-protected `&Guarded`) flips from
  `okScalar 88` (`basic`) to `.ub` (`treeBorrows`) — carried as a non-vacuous
  `ModeSensitivityWitness` on both the unified and `D4` bundles!
* `honestUnsupported` (`36`, `41`, `42`, `47`, `48`; 5 cases × 2 modes = 10
  cells): `const_eval_select` opaque callee (`36`, emitting `extCall`),
  `size_of_val`/`align_of_val` on `extern type` (`41`, `47`) and `dyn Trait`
  (`42`, `48`) — ALL THREE authorities honestly fail closed (`.unsupported`),
  never masking fuel exhaustion.
* `outOfRange` (`idx ≥ 60`): all three authorities fail closed (`.unsupported`).

**100% Constructive purity (`[propext, Quot.sound]`)**: EVERY single declaration
in this module — codecs, corpus combinators, 5 bundle witnesses (unified +
`D1`–`D4`), lifted domain theorems, driver identities, verbatim copy locks
(`s1Runner_copy_lock`, `s1Combine_copy_lock`), fuel audit, and capstones —
depends strictly on `[propext, Quot.sound]` with ZERO `Classical.choice`
allowlist entries (verified by the trailing exhaustive `run_cmd` audit).

**Strict import isolation**: direct imports are ONLY
`Anneal.DualCorrespondenceBundle`, `Anneal.Mir.DropBinderAndSubtypeBundle`, and
`MiniRustSpec.Stage1ExtraIntrinsicsMR`; ZERO `Miri.*` or `LeanMiriSpec.*`
modules even transitively.
-/

namespace Anneal.Mir.Stage1ExtraIntrinsicsDualSpec

set_option Elab.async false

open Anneal.DualCorrespondenceBundle
open Anneal.Mir.DropBinderAndSubtypeBundle
open MiniRustSpec.Stage1ExtraIntrinsicsMR

/-! ## §1. Observable Return-Value Domain and Constructive `CodecLaws` -/

/-- Normal-return observations shared by all three authorities (UB and
unsupported are carried by `Corpus.Verdict`). -/
inductive S1Obs : Type where
  /-- A scalar result. -/
  | scalar (val : Nat)
  /-- An ordered pair of scalar results. -/
  | pair (first : Nat) (second : Nat)
  /-- A `slice::from_raw_parts(_mut)` 4-tuple `(len, size_of_val, align_of_val, elemVal)`. -/
  | slice (len : Nat) (sizeBytes : Nat) (alignBytes : Nat) (elemVal : Nat)
  deriving DecidableEq, Repr

/-- Tagged 5-tuple wire representation `(tag, a, b, c, d)`. -/
abbrev S1ObsRep : Type := Nat × Nat × Nat × Nat × Nat

/-- Canonical encoding: unused payload slots are fixed to `0`. -/
def s1Encode : S1Obs → S1ObsRep
  | .scalar v => (0, v, 0, 0, 0)
  | .pair x y => (1, x, y, 0, 0)
  | .slice l sz al el => (2, l, sz, al, el)

/-- Decoding rejects unknown tags and non-zero padding in unused slots. -/
def s1Decode : S1ObsRep → Option S1Obs
  | (0, v, 0, 0, 0) => some (.scalar v)
  | (1, x, y, 0, 0) => some (.pair x y)
  | (2, l, sz, al, el) => some (.slice l sz al el)
  | _ => none

/-- Structural validity of a wire 5-tuple (independent of `s1Decode`). -/
def s1ValidRep : S1ObsRep → Prop
  | (0, _, 0, 0, 0) => True
  | (1, _, _, 0, 0) => True
  | (2, _, _, _, _) => True
  | _ => False

theorem s1Encode_decode_of_valid (b : S1ObsRep) (a : S1Obs)
    (hv : s1ValidRep b) (hd : s1Decode b = some a) : s1Encode a = b := by
  rcases b with ⟨t, x, y, z, w⟩
  match t, x, y, z, w with
  | 0, _, 0, 0, 0 => cases hd; rfl
  | 0, _, _ + 1, _, _ => exact False.elim hv
  | 0, _, 0, _ + 1, _ => exact False.elim hv
  | 0, _, 0, 0, _ + 1 => exact False.elim hv
  | 1, _, _, 0, 0 => cases hd; rfl
  | 1, _, _, _ + 1, _ => exact False.elim hv
  | 1, _, _, 0, _ + 1 => exact False.elim hv
  | 2, _, _, _, _ => cases hd; rfl
  | _ + 3, _, _, _, _ => exact False.elim hv

/-- Constructive `CodecLaws S1Obs S1ObsRep` (`[propext, Quot.sound]` only). -/
def s1Codec : CodecLaws S1Obs S1ObsRep where
  encode := s1Encode
  decode := s1Decode
  ValidRep := s1ValidRep
  decode_encode := fun a => by cases a <;> rfl
  encode_valid := fun a => by cases a <;> exact True.intro
  encode_decode_of_valid := s1Encode_decode_of_valid

/-- `ValidRep` is tight: every valid wire 5-tuple decodes. -/
theorem s1Codec_tight : s1Codec.TightValidRep := by
  intro b hv
  rcases b with ⟨t, x, y, z, w⟩
  match t, x, y, z, w with
  | 0, x, 0, 0, 0 => exact ⟨.scalar x, rfl⟩
  | 0, _, _ + 1, _, _ => exact False.elim hv
  | 0, _, 0, _ + 1, _ => exact False.elim hv
  | 0, _, 0, 0, _ + 1 => exact False.elim hv
  | 1, x, y, 0, 0 => exact ⟨.pair x y, rfl⟩
  | 1, _, _, _ + 1, _ => exact False.elim hv
  | 1, _, _, 0, _ + 1 => exact False.elim hv
  | 2, x, y, z, w => exact ⟨.slice x y z w, rfl⟩
  | _ + 3, _, _, _, _ => exact False.elim hv

/-- Encoding is injective. -/
theorem s1Codec_encode_injective {a₁ a₂ : S1Obs}
    (h : s1Encode a₁ = s1Encode a₂) : a₁ = a₂ :=
  s1Codec.encode_injective h

/-- Decoding is injective on valid representations. -/
theorem s1Codec_decode_injective_on_valid {b₁ b₂ : S1ObsRep} {a : S1Obs}
    (hv₁ : s1ValidRep b₁) (hv₂ : s1ValidRep b₂)
    (h₁ : s1Decode b₁ = some a) (h₂ : s1Decode b₂ = some a) : b₁ = b₂ :=
  (s1Encode_decode_of_valid b₁ a hv₁ h₁).symm.trans
    (s1Encode_decode_of_valid b₂ a hv₂ h₂)

/-- `s1ValidRep` is EXACTLY the decodable set. -/
theorem s1ValidRep_iff_decode_isSome (b : S1ObsRep) :
    s1ValidRep b ↔ (s1Decode b).isSome = true := by
  rcases b with ⟨t, x, y, z, w⟩
  match t, x, y, z, w with
  | 0, _, 0, 0, 0 => exact ⟨fun _ => rfl, fun _ => True.intro⟩
  | 0, _, _ + 1, _, _ => exact ⟨False.elim, fun h => Bool.noConfusion h⟩
  | 0, _, 0, _ + 1, _ => exact ⟨False.elim, fun h => Bool.noConfusion h⟩
  | 0, _, 0, 0, _ + 1 => exact ⟨False.elim, fun h => Bool.noConfusion h⟩
  | 1, _, _, 0, 0 => exact ⟨fun _ => rfl, fun _ => True.intro⟩
  | 1, _, _, _ + 1, _ => exact ⟨False.elim, fun h => Bool.noConfusion h⟩
  | 1, _, _, 0, _ + 1 => exact ⟨False.elim, fun h => Bool.noConfusion h⟩
  | 2, _, _, _, _ => exact ⟨fun _ => rfl, fun _ => True.intro⟩
  | _ + 3, _, _, _, _ => exact ⟨False.elim, fun h => Bool.noConfusion h⟩

/-- Malformed wire 5-tuples (non-zero padding or unknown tags) are rejected by both `s1Decode`
and `s1ValidRep`. -/
theorem s1Codec_rejects_malformed :
    s1Decode (0, 7, 1, 0, 0) = none ∧ s1Decode (0, 7, 0, 1, 0) = none ∧
    s1Decode (0, 7, 0, 0, 1) = none ∧ s1Decode (1, 2, 3, 1, 0) = none ∧
    s1Decode (1, 2, 3, 0, 1) = none ∧ s1Decode (3, 0, 0, 0, 0) = none ∧
    s1Decode (99, 1, 2, 3, 4) = none ∧
    ¬ s1ValidRep (0, 7, 1, 0, 0) ∧ ¬ s1ValidRep (0, 7, 0, 1, 0) ∧
    ¬ s1ValidRep (0, 7, 0, 0, 1) ∧ ¬ s1ValidRep (1, 2, 3, 1, 0) ∧
    ¬ s1ValidRep (1, 2, 3, 0, 1) ∧ ¬ s1ValidRep (3, 0, 0, 0, 0) ∧
    ¬ s1ValidRep (99, 1, 2, 3, 4) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id, id, id, id, id, id⟩

/-! ## §2. Modes, Cases, Sub-Domains, and the Exact 3-Way Classification Predicate -/

/-- Anneal-side execution mode. -/
inductive S1Mode : Type where
  | basic
  | treeBorrows
  deriving DecidableEq, Repr

def S1Mode.toTb : S1Mode → Bool
  | .basic => false
  | .treeBorrows => true

def S1Mode.ofTb : Bool → S1Mode
  | false => .basic
  | true => .treeBorrows

theorem S1Mode.of_toTb (m : S1Mode) : S1Mode.ofTb m.toTb = m := by
  cases m <;> rfl

theorem S1Mode.to_ofTb (b : Bool) : (S1Mode.ofTb b).toTb = b := by
  cases b <;> rfl

def allTbModes : List Bool := [false, true]

theorem allTbModes_complete (b : Bool) : b ∈ allTbModes := by
  cases b
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)

/-- The 60 canonical cases (`0..59`). -/
abbrev S1Case : Type := Fin 60

def allS1Cases : List S1Case := List.finRange 60

theorem allS1Cases_complete (i : S1Case) : i ∈ allS1Cases :=
  List.mem_finRange i

theorem unit_mem_singleton (u : Unit) : u ∈ [()] := by
  cases u; exact List.Mem.head _

/-- The four sub-domains of the frozen 60-case matrix. -/
inductive S1Domain : Type where
  /-- `0..23`: all 10 modular & UB-checked arithmetic and shift intrinsics. -/
  | d1
  /-- `24..30`: `three_way_compare` (`u32`, `i8`, `char`) & `rust#164472` repeatability contrast. -/
  | d2
  /-- `31..48`: `ub_checks`, `const_eval_select`, `size_of_val`, `align_of_val`. -/
  | d3
  /-- `49..59`: `verus#3633` raw-pointer copy drop-inertia & `slice::from_raw_parts(_mut)`. -/
  | d4
  deriving DecidableEq, Repr

def s1DomainOf (idx : Nat) : S1Domain :=
  if idx < 24 then .d1
  else if idx < 31 then .d2
  else if idx < 49 then .d3
  else .d4

/-- Exact cross-authority classification of a case index. -/
inductive S1Class : Type where
  /-- Genuine 3-way agreement (`returns` or `undefinedBehavior`, never `unsupported`): 55 cases. -/
  | threeWay
  /-- Honest fail-closed `.unsupported` boundary across ALL THREE authorities (`36`, `41`, `42`,
  `47`, `48`: opaque `const_eval_select` callee, extern type, `dyn Trait`): 5 cases. -/
  | honestUnsupported
  /-- Out-of-range fail-closed `.unsupported` everywhere (`idx ≥ 60`). -/
  | outOfRange
  deriving DecidableEq, Repr

def s1ClassOf (idx : Nat) : S1Class :=
  if idx = 36 || idx = 41 || idx = 42 || idx = 47 || idx = 48 then .honestUnsupported
  else if idx < 60 then .threeWay
  else .outOfRange

/-! ## §3. Verdicts of the Real Authorities and Their Frozen Tables -/

/-- Structural translation of an Episode 1 observation into a `Corpus.Verdict`.
`specPanic` maps to `none`, keeping `s1VerdictOf` strictly injective on every non-`none` verdict. -/
def s1VerdictOf : MrS1Obs → Option (Corpus.Verdict S1Obs)
  | .okScalar v => some (.returns (.scalar v))
  | .okPair x y => some (.returns (.pair x y))
  | .okSlice l sz al el => some (.returns (.slice l sz al el))
  | .ub => some .undefinedBehavior
  | .unsupported => some .unsupported
  | .specPanic => none

/-- Authority 0: unmodified Trusted `stepMirFn` (via `mrS1TrustedObserve`). -/
def trustedVerdict (tb : Bool) (idx : Nat) : Option (Corpus.Verdict S1Obs) :=
  s1VerdictOf (mrS1TrustedObserve tb idx)

/-- Authority 1: unmodified MiniRust `d821c6e3` (via `mrS1Observe`). -/
def mrVerdict (tb : Bool) (idx : Nat) : Option (Corpus.Verdict S1Obs) :=
  s1VerdictOf (mrS1Observe tb idx)

def trustedTable (tb : Bool) : List MrS1Obs :=
  if tb then mrS1TrustedExpectedTb else mrS1TrustedExpectedBasic

def mrTable (tb : Bool) : List MrS1Obs :=
  if tb then mrS1ExpectedTb else mrS1ExpectedBasic

/-- Frozen LeanMiri table for `tb = false` (identical to `lmS1ExpectedBasic`, transcribed into
`MrS1Obs` so this module never imports `LeanMiriSpec.*`; locked by `Eq.refl` in Episode 2). -/
def s1LmExpectedBasic : List MrS1Obs := mrS1TrustedExpectedBasic

/-- Frozen LeanMiri table for `tb = true` (only case `51` flips to `.ub`). -/
def s1LmExpectedTb : List MrS1Obs := mrS1TrustedExpectedTb

def lmTable (tb : Bool) : List MrS1Obs :=
  if tb then s1LmExpectedTb else s1LmExpectedBasic

/-- Cell lookup into a frozen table. -/
def cellOf (l : List MrS1Obs) (idx : Nat) : Option (Corpus.Verdict S1Obs) :=
  s1VerdictOf (l.getD idx .unsupported)

theorem range_map_getD {f : Nat → MrS1Obs} {n idx : Nat} (hi : idx < n) :
    ((List.range n).map f).getD idx .unsupported = f idx := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

theorem trustedTable_eq (tb : Bool) :
    (List.range mrS1CaseCount).map (mrS1TrustedObserve tb) = trustedTable tb := by
  cases tb
  · exact mrS1TrustedObserve_table.1
  · exact mrS1TrustedObserve_table.2

theorem mrTable_eq (tb : Bool) :
    (List.range mrS1CaseCount).map (mrS1Observe tb) = mrTable tb := by
  cases tb
  · exact mrS1Observe_table.1
  · exact mrS1Observe_table.2

theorem trustedVerdict_cell (tb : Bool) (idx : Nat) (hi : idx < mrS1CaseCount) :
    trustedVerdict tb idx = cellOf (trustedTable tb) idx := by
  unfold trustedVerdict cellOf
  rw [← trustedTable_eq tb, range_map_getD hi]

theorem mrVerdict_cell (tb : Bool) (idx : Nat) (hi : idx < mrS1CaseCount) :
    mrVerdict tb idx = cellOf (mrTable tb) idx := by
  unfold mrVerdict cellOf
  rw [← mrTable_eq tb, range_map_getD hi]

theorem trustedVerdict_out_of_range (tb : Bool) (idx : Nat) (h : mrS1CaseCount ≤ idx) :
    trustedVerdict tb idx = some .unsupported := by
  unfold trustedVerdict
  rw [mrS1TrustedObserve_out_of_range tb idx h]
  rfl

theorem mrVerdict_out_of_range (tb : Bool) (idx : Nat) (h : mrS1CaseCount ≤ idx) :
    mrVerdict tb idx = some .unsupported := by
  unfold mrVerdict
  rw [mrS1Observe_out_of_range tb idx h]
  rfl

/-! ## §4. Parameterized LeanMiri Authority Interface (`S1LmAuthority`) -/

/-- A LeanMiri observation authority presented through its own observation type: Episode 2's
cross-root bridge instantiates `Obs := LeanMiriSpec.Stage1ExtraIntrinsicsLM.LmS1Obs`,
`observe := lmS1Observe`, and `toVerdict` by `LmS1Obs.rec`. -/
structure S1LmAuthority : Type 1 where
  Obs : Type
  observe : Bool → Nat → Obs
  toVerdict : Obs → Option (Corpus.Verdict S1Obs)

def S1LmAuthority.verdict (A : S1LmAuthority) (tb : Bool) (idx : Nat) :
    Option (Corpus.Verdict S1Obs) :=
  A.toVerdict (A.observe tb idx)

/-- 120-cell validity certificate: every in-range verdict of `A` equals the frozen LeanMiri table. -/
def lmTableCheckOf (A : S1LmAuthority) : Bool :=
  allTbModes.all fun tb => (List.range mrS1CaseCount).all fun idx =>
    decide (A.verdict tb idx = cellOf (lmTable tb) idx)

/-- Fail-closed obligation of a LeanMiri authority outside the canonical range (`idx ≥ 60`). -/
def S1LmFailClosed (A : S1LmAuthority) : Prop :=
  ∀ tb idx, mrS1CaseCount ≤ idx → A.verdict tb idx = some .unsupported

theorem lmTableCheckOf_sound (A : S1LmAuthority) (hA : lmTableCheckOf A = true)
    (tb : Bool) (idx : Nat) (hi : idx < mrS1CaseCount) :
    A.verdict tb idx = cellOf (lmTable tb) idx := by
  have h₁ := List.all_eq_true.mp hA tb (allTbModes_complete tb)
  exact of_decide_eq_true (List.all_eq_true.mp h₁ idx (List.mem_range.mpr hi))

theorem lmTableCheckOf_of_eq {A B : S1LmAuthority} (h : A = B)
    (hB : lmTableCheckOf B = true) : lmTableCheckOf A = true :=
  h ▸ hB

theorem cert_transport {A B : S1LmAuthority} (h : A = B)
    (p : S1LmAuthority → Bool) (hB : p B = true) : p A = true :=
  h ▸ hB

/-! ## §5. The Anneal Corpus Model and the MiniRust / LeanMiri Sides -/

def s1AnnealEval (m : S1Mode) (i : S1Case) (_q : Unit) (_c : Unit) :
    Option (Corpus.Verdict S1Obs) :=
  trustedVerdict m.toTb i.val

def s1ExpectedAnnealEval (m : S1Mode) (i : S1Case) (_q : Unit) (_c : Unit) :
    Option (Corpus.Verdict S1Obs) :=
  cellOf (trustedTable m.toTb) i.val

theorem s1AnnealEval_funext : s1AnnealEval = s1ExpectedAnnealEval :=
  funext fun m => funext fun i => funext fun _ => funext fun _ =>
    trustedVerdict_cell m.toTb i.val i.isLt

def s1ModelOf
    (evalA : S1Mode → S1Case → Unit → Unit → Option (Corpus.Verdict S1Obs)) :
    Corpus.Model S1Mode S1Case Unit Unit S1Obs S1ObsRep where
  evalA := evalA
  codec := s1Codec
  progs := allS1Cases
  queries := [()]
  choices := [()]
  progs_complete := allS1Cases_complete
  queries_complete := unit_mem_singleton
  choices_complete := unit_mem_singleton

/-- The Anneal corpus model evaluated directly by real Trusted `stepMirFn`. -/
def s1Model : Corpus.Model S1Mode S1Case Unit Unit S1Obs S1ObsRep :=
  s1ModelOf s1AnnealEval

def domainSel : Option S1Domain → S1Case → Bool
  | none, _ => true
  | some d, i => s1DomainOf i.val == d

/-- Support gate: all 55 genuine `.threeWay` cases of the selected sub-domain (excluding the 5
honest fail-closed `.unsupported` boundaries `36, 41, 42, 47, 48`). -/
def mrGate (sel : Option S1Domain) (i : S1Case) : Bool :=
  s1ClassOf i.val == .threeWay && domainSel sel i

def lmGate (sel : Option S1Domain) (i : S1Case) : Bool :=
  s1ClassOf i.val == .threeWay && domainSel sel i

def wModeOf : Option S1Domain → Bool
  | _ => false

/-- Positive normal-return witness case of each selection (`0` unified/`D1`, `24` `D2`, `31` `D3`,
`49` `D4`). -/
def okCaseOf : Option S1Domain → S1Case
  | none => 0
  | some .d1 => 0
  | some .d2 => 24
  | some .d3 => 31
  | some .d4 => 49

/-- Genuine `.undefined` UB fault witness case of each selection (`4` unified/`D1`, `30` `D2`,
`32` `D3`, `56` `D4` — never `.unsupported`). -/
def faultCaseOf : Option S1Domain → S1Case
  | none => 4
  | some .d1 => 4
  | some .d2 => 30
  | some .d3 => 32
  | some .d4 => 56

/-- Unique Tree Borrows mode-sensitivity flip witness (Case `51`: `verus#3633` write through
copied `*mut Guarded` under live `FnEntry`-protected `&Guarded` — `okScalar 88` in `basic`, `.ub`
in `treeBorrows`), carried on BOTH the unified and `D4` selections! -/
def flipOf : Option S1Domain → Option (Bool × Bool × S1Case × Unit × Unit)
  | none => some (false, true, 51, (), ())
  | some .d4 => some (false, true, 51, (), ())
  | some _ => none

def sideOf (sel : Option S1Domain) (gate : Option S1Domain → S1Case → Bool)
    (verdictR : Bool → S1Case → Option (Corpus.Verdict S1Obs)) :
    Corpus.Side S1Mode Bool S1Case Unit Unit S1Obs S1ObsRep where
  toAnneal := S1Mode.ofTb
  gate := fun _ i _ => gate sel i
  verdictR := fun tb i _ _ => verdictR tb i
  rep := s1Encode
  modes := allTbModes
  modes_complete := allTbModes_complete
  wMode := wModeOf sel
  okProg := okCaseOf sel
  okQuery := ()
  okChoice := ()
  faultProg := faultCaseOf sel
  faultQuery := ()
  faultChoice := ()
  flip := flipOf sel

def mrVerdictFn (tb : Bool) (i : S1Case) : Option (Corpus.Verdict S1Obs) :=
  mrVerdict tb i.val

def mrExpectedFn (tb : Bool) (i : S1Case) : Option (Corpus.Verdict S1Obs) :=
  cellOf (mrTable tb) i.val

theorem mrVerdictFn_funext : mrVerdictFn = mrExpectedFn :=
  funext fun tb => funext fun i => mrVerdict_cell tb i.val i.isLt

def mrSide (sel : Option S1Domain) :
    Corpus.Side S1Mode Bool S1Case Unit Unit S1Obs S1ObsRep :=
  sideOf sel mrGate mrVerdictFn

theorem mrSide_check (sel : Option S1Domain) : (mrSide sel).check s1Model = true := by
  show (sideOf sel mrGate mrVerdictFn).check (s1ModelOf s1AnnealEval) = true
  rw [s1AnnealEval_funext, mrVerdictFn_funext]
  cases sel with
  | none => decide +kernel
  | some d => cases d <;> decide +kernel

def lmVerdictFn (A : S1LmAuthority) (tb : Bool) (i : S1Case) :
    Option (Corpus.Verdict S1Obs) :=
  A.verdict tb i.val

def lmExpectedFn (tb : Bool) (i : S1Case) : Option (Corpus.Verdict S1Obs) :=
  cellOf (lmTable tb) i.val

theorem lmVerdictFn_funext (A : S1LmAuthority) (hA : lmTableCheckOf A = true) :
    lmVerdictFn A = lmExpectedFn :=
  funext fun tb => funext fun i => lmTableCheckOf_sound A hA tb i.val i.isLt

def lmSideOf (sel : Option S1Domain) (A : S1LmAuthority) :
    Corpus.Side S1Mode Bool S1Case Unit Unit S1Obs S1ObsRep :=
  sideOf sel lmGate (lmVerdictFn A)

def lmCheckOf (sel : Option S1Domain) (A : S1LmAuthority) : Bool :=
  (lmSideOf sel A).check s1Model

theorem lmCheckOf_of_table (sel : Option S1Domain) (A : S1LmAuthority)
    (hA : lmTableCheckOf A = true) : lmCheckOf sel A = true := by
  show (sideOf sel lmGate (lmVerdictFn A)).check (s1ModelOf s1AnnealEval) = true
  rw [s1AnnealEval_funext, lmVerdictFn_funext A hA]
  cases sel with
  | none => decide +kernel
  | some d => cases d <;> decide +kernel

/-! ## §6. Genuine `DualCorrespondenceBundle` Witnesses (Unified + `D1`–`D4`) -/

abbrev S1Bundle : Type :=
  DualCorrespondenceBundle S1Mode S1Case Unit S1Obs Unit S1ObsRep
    Bool Unit S1Obs Unit Bool Unit S1Obs Unit

def bundleOfSel (sel : Option S1Domain) (A : S1LmAuthority)
    (hLM : lmCheckOf sel A = true) : S1Bundle :=
  Corpus.bundle s1Model (mrSide sel) (lmSideOf sel A) (mrSide_check sel) hLM

/-- **Unified bundle**: covers all 55 `.threeWay` cases × 2 modes (`110` cells), carrying the
unique Tree Borrows `ModeSensitivityWitness` on Case `51`. -/
def bundleOf (A : S1LmAuthority) (hA : lmTableCheckOf A = true) : S1Bundle :=
  bundleOfSel none A (lmCheckOf_of_table none A hA)

/-- **Per-domain bundle** for `D1`, `D2`, `D3`, `D4`. -/
def domainBundleOf (d : S1Domain) (A : S1LmAuthority)
    (hA : lmTableCheckOf A = true) : S1Bundle :=
  bundleOfSel (some d) A (lmCheckOf_of_table (some d) A hA)

theorem mrGate_of_threeWay (sel : Option S1Domain) (i : S1Case)
    (h : s1ClassOf i.val = .threeWay) (hd : domainSel sel i = true) :
    mrGate sel i = true := by
  unfold mrGate; rw [h, hd]; rfl

theorem lmGate_of_threeWay (sel : Option S1Domain) (i : S1Case)
    (h : s1ClassOf i.val = .threeWay) (hd : domainSel sel i = true) :
    lmGate sel i = true := by
  unfold lmGate; rw [h, hd]; rfl

theorem threeWayNormalAgreement (A : S1LmAuthority)
    (hA : lmTableCheckOf A = true) (mMR mLM : Bool) (i : S1Case)
    (hMode : S1Mode.ofTb mMR = S1Mode.ofTb mLM)
    (hCls : s1ClassOf i.val = .threeWay) (vMR vLM : S1Obs)
    (hRMR : (bundleOf A hA).mrRel.ExecR mMR i () () (.normal vMR))
    (hRLM : (bundleOf A hA).lmRel.ExecR mLM i () () (.normal vLM)) :
    s1Encode vMR = s1Encode vLM ∧
      ∃ a : S1Obs, s1Decode (s1Encode vMR) = some a ∧
        (bundleOf A hA).ExecAnneal (S1Mode.ofTb mMR) i () (.normal a) := by
  have hDet : ∀ out out',
      (bundleOf A hA).ExecAnneal ((bundleOf A hA).toAnnealMR mMR) i () out →
      (bundleOf A hA).ExecAnneal ((bundleOf A hA).toAnnealMR mMR) i () out' →
      out = out' := by
    rintro out out' ⟨⟨⟩, h1⟩ ⟨⟨⟩, h2⟩
    exact Option.some.inj (h1.symm.trans h2)
  exact (bundleOf A hA).threeWayNormalAgreement_rep hMode
    (mrGate_of_threeWay none i hCls rfl) (lmGate_of_threeWay none i hCls rfl)
    hDet hRMR hRLM

theorem crossAuthorityFaultEquiv (A : S1LmAuthority)
    (hA : lmTableCheckOf A = true) (mMR mLM : Bool) (i : S1Case)
    (hMode : S1Mode.ofTb mMR = S1Mode.ofTb mLM)
    (hCls : s1ClassOf i.val = .threeWay) (k : CorrFaultKind) :
    (∃ c, (bundleOf A hA).mrRel.ExecR mMR i () c (.fault k)) ↔
      (∃ c, (bundleOf A hA).lmRel.ExecR mLM i () c (.fault k)) :=
  (bundleOf A hA).crossAuthorityFaultEquiv hMode
    (mrGate_of_threeWay none i hCls rfl) (lmGate_of_threeWay none i hCls rfl) k

theorem exactBehaviorEq_both (A : S1LmAuthority)
    (hA : lmTableCheckOf A = true) (mMR mLM : Bool) (i : S1Case)
    (hCls : s1ClassOf i.val = .threeWay) :
    ExactBehaviorEq (bundleOf A hA).mrRel mMR i () ∧
    ExactBehaviorEq (bundleOf A hA).lmRel mLM i () :=
  ⟨(bundleOf A hA).mrSim.exactBehaviorEq_of_reverseTotal
      ((mrSide none).reverseTotal s1Model
        (Bool.and_eq_true _ _ ▸ mrSide_check none).1)
      (mrGate_of_threeWay none i hCls rfl),
   (bundleOf A hA).lmSim.exactBehaviorEq_of_reverseTotal
      ((lmSideOf none A).reverseTotal s1Model
        (Bool.and_eq_true _ _ ▸ lmCheckOf_of_table none A hA).1)
      (lmGate_of_threeWay none i hCls rfl)⟩

theorem projectPositive (A : S1LmAuthority) (hA : lmTableCheckOf A = true) :
    type_of% (bundleOf A hA).projectPositive :=
  (bundleOf A hA).projectPositive

theorem projectFault (A : S1LmAuthority) (hA : lmTableCheckOf A = true) :
    type_of% (bundleOf A hA).projectFault :=
  (bundleOf A hA).projectFault

/-- Non-vacuous Tree Borrows mode-sensitivity witnesses (Case `51`: `basic` vs `treeBorrows`)
carried directly by `bundleOf` and `domainBundleOf .d4` on BOTH authorities, while `D1`, `D2`,
and `D3` carry `none`. -/
theorem modeSensitivity_present (A : S1LmAuthority)
    (hA : lmTableCheckOf A = true) :
    (∃ w, (bundleOf A hA).mrFlip.modeSensitivity? = some w ∧
      w.m₁ = false ∧ w.m₂ = true ∧ w.p = 51) ∧
    (∃ w, (bundleOf A hA).lmFlip.modeSensitivity? = some w ∧
      w.m₁ = false ∧ w.m₂ = true ∧ w.p = 51) ∧
    (∃ w, (domainBundleOf .d4 A hA).mrFlip.modeSensitivity? = some w ∧
      w.m₁ = false ∧ w.m₂ = true ∧ w.p = 51) ∧
    (∃ w, (domainBundleOf .d4 A hA).lmFlip.modeSensitivity? = some w ∧
      w.m₁ = false ∧ w.m₂ = true ∧ w.p = 51) ∧
    (domainBundleOf .d1 A hA).mrFlip.modeSensitivity? = none ∧
    (domainBundleOf .d1 A hA).lmFlip.modeSensitivity? = none ∧
    (domainBundleOf .d2 A hA).mrFlip.modeSensitivity? = none ∧
    (domainBundleOf .d2 A hA).lmFlip.modeSensitivity? = none ∧
    (domainBundleOf .d3 A hA).mrFlip.modeSensitivity? = none ∧
    (domainBundleOf .d3 A hA).lmFlip.modeSensitivity? = none := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- Exact support-gate encoding of the 5 honest fail-closed `.unsupported` boundaries
(`36`, `41`, `42`, `47`, `48`, all inside `D3`): excluded from the `.threeWay` bundle gate, while
every other case in `0..59` has `ExactBehaviorEq` on BOTH authorities. -/
theorem bundle_gate_honestUnsupported (A : S1LmAuthority)
    (hA : lmTableCheckOf A = true) :
    (∀ i : S1Case, s1ClassOf i.val = .honestUnsupported →
      mrGate none i = false ∧ lmGate none i = false) ∧
    (∀ i : S1Case, s1ClassOf i.val = .threeWay →
      mrGate none i = true ∧ lmGate none i = true ∧
      (∀ mMR mLM : Bool,
        ExactBehaviorEq (bundleOf A hA).mrRel mMR i () ∧
        ExactBehaviorEq (bundleOf A hA).lmRel mLM i ())) := by
  refine ⟨fun i hU => ?_, fun i hT => ?_⟩
  · unfold mrGate lmGate; rw [hU]; exact ⟨rfl, rfl⟩
  · exact ⟨mrGate_of_threeWay none i hT rfl, lmGate_of_threeWay none i hT rfl,
      fun mMR mLM => exactBehaviorEq_both A hA mMR mLM i hT⟩

theorem unified_bundle_witness_kinds (A : S1LmAuthority)
    (hA : lmTableCheckOf A = true) :
    let B := bundleOf A hA
    B.mrPositive.p = 0 ∧ B.lmPositive.p = 0 ∧
    B.mrFault.p = 4 ∧ B.lmFault.p = 4 ∧
    B.mrFault.kind = .undefined ∧ B.lmFault.kind = .undefined ∧
    B.mrFlip.kind = .undefined ∧ B.lmFlip.kind = .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every per-domain bundle (`D1`–`D4`) carries genuine correspondence and fault-equivalence
claims plus non-vacuous flip-direction guards (positive and genuine `.undefined` UB fault
witnesses) on BOTH authorities. -/
theorem domain_bundle_claims (d : S1Domain) (A : S1LmAuthority)
    (hA : lmTableCheckOf A = true) :
    let B := domainBundleOf d A hA
    CorrespondenceClaim B.mrRel ∧ FaultEquivClaim B.mrRel ∧
    CorrespondenceClaim B.lmRel ∧ FaultEquivClaim B.lmRel ∧
    B.mrPositive.p = okCaseOf (some d) ∧ B.lmPositive.p = okCaseOf (some d) ∧
    B.mrFault.p = faultCaseOf (some d) ∧ B.lmFault.p = faultCaseOf (some d) ∧
    B.mrFault.kind = .undefined ∧ B.lmFault.kind = .undefined ∧
    B.mrFlip.pOk = okCaseOf (some d) ∧ B.mrFlip.pFault = faultCaseOf (some d) ∧
    B.mrFlip.kind = .undefined ∧
    B.lmFlip.pOk = okCaseOf (some d) ∧ B.lmFlip.pFault = faultCaseOf (some d) ∧
    B.lmFlip.kind = .undefined ∧
    (∃ a r, B.mrRel.ExecA B.mrFlip.m B.mrFlip.pOk B.mrFlip.qOk B.mrFlip.cOk (.normal a) ∧
            B.mrRel.ExecR B.mrFlip.m B.mrFlip.pOk B.mrFlip.qOk B.mrFlip.cOk (.normal r) ∧
            B.mrRel.RetRel a r) ∧
    B.mrRel.ExecA B.mrFlip.m B.mrFlip.pFault B.mrFlip.qFault B.mrFlip.cFault (.fault B.mrFlip.kind) ∧
    B.mrRel.ExecR B.mrFlip.m B.mrFlip.pFault B.mrFlip.qFault B.mrFlip.cFault (.fault B.mrFlip.kind) ∧
    (∃ a r, B.lmRel.ExecA B.lmFlip.m B.lmFlip.pOk B.lmFlip.qOk B.lmFlip.cOk (.normal a) ∧
            B.lmRel.ExecR B.lmFlip.m B.lmFlip.pOk B.lmFlip.qOk B.lmFlip.cOk (.normal r) ∧
            B.lmRel.RetRel a r) ∧
    B.lmRel.ExecA B.lmFlip.m B.lmFlip.pFault B.lmFlip.qFault B.lmFlip.cFault (.fault B.lmFlip.kind) ∧
    B.lmRel.ExecR B.lmFlip.m B.lmFlip.pFault B.lmFlip.qFault B.lmFlip.cFault (.fault B.lmFlip.kind) := by
  have hKind : ∀ d' : S1Domain,
      Corpus.faultKindOf
        (trustedVerdict (S1Mode.ofTb (wModeOf (some d'))).toTb
          (faultCaseOf (some d')).val) = .undefined := by
    intro d'
    rw [trustedVerdict_cell _ _ (faultCaseOf (some d')).isLt]
    cases d' <;> rfl
  have hk : ∀ d' : S1Domain,
      (domainBundleOf d' A hA).mrFault.kind = .undefined ∧
      (domainBundleOf d' A hA).lmFault.kind = .undefined ∧
      (domainBundleOf d' A hA).mrFlip.kind = .undefined ∧
      (domainBundleOf d' A hA).lmFlip.kind = .undefined :=
    fun d' => ⟨hKind d', hKind d', hKind d', hKind d'⟩
  exact ⟨(domainBundleOf d A hA).mrSim.correspondenceClaim,
   (domainBundleOf d A hA).mrSim.faultEquivClaim,
   (domainBundleOf d A hA).lmSim.correspondenceClaim,
   (domainBundleOf d A hA).lmSim.faultEquivClaim,
   rfl, rfl, rfl, rfl,
   (hk d).1, (hk d).2.1,
   rfl, rfl, (hk d).2.2.1,
   rfl, rfl, (hk d).2.2.2,
   (domainBundleOf d A hA).mrFlip.okAgree,
   (domainBundleOf d A hA).mrFlip.faultA,
   (domainBundleOf d A hA).mrFlip.faultR,
   (domainBundleOf d A hA).lmFlip.okAgree,
   (domainBundleOf d A hA).lmFlip.faultA,
   (domainBundleOf d A hA).lmFlip.faultR⟩

/-! ## §7. Exact 120-Cell Classification, All-`Nat` Observer Theorem, Mode Sensitivity & Driver Identities -/

/-- **Exact 3-way classification `↔`** across all 120 in-range cells:
1. Trusted = MiniRust = LeanMiri on ALL 120 cells;
2. Non-unsupported genuine verdict iff `s1ClassOf idx = .threeWay`;
3. `some .unsupported` across all three authorities iff `s1ClassOf idx = .honestUnsupported`. -/
theorem dual_exact_three_way_classification (A : S1LmAuthority)
    (hA : lmTableCheckOf A = true) (tb : Bool) (idx : Nat)
    (hi : idx < mrS1CaseCount) :
    (trustedVerdict tb idx = mrVerdict tb idx ∧ mrVerdict tb idx = A.verdict tb idx) ∧
    (trustedVerdict tb idx ≠ some .unsupported ↔ s1ClassOf idx = .threeWay) ∧
    (trustedVerdict tb idx = some .unsupported ↔ s1ClassOf idx = .honestUnsupported) := by
  rw [trustedVerdict_cell tb idx hi, mrVerdict_cell tb idx hi,
    lmTableCheckOf_sound A hA tb idx hi]
  revert hi
  revert idx
  cases tb <;> decide +kernel

/-- **Zero `specPanic` / `none` cells across all 120 in-range cells** on all three authorities. -/
theorem dual_no_specPanic_all_cells (A : S1LmAuthority)
    (hA : lmTableCheckOf A = true) (tb : Bool) (idx : Nat)
    (hi : idx < mrS1CaseCount) :
    trustedVerdict tb idx ≠ none ∧ mrVerdict tb idx ≠ none ∧
    A.verdict tb idx ≠ none ∧ s1ClassOf idx ≠ .outOfRange := by
  rw [trustedVerdict_cell tb idx hi, mrVerdict_cell tb idx hi,
    lmTableCheckOf_sound A hA tb idx hi]
  revert hi
  revert idx
  cases tb <;> decide +kernel

/-- `s1VerdictOf` is strictly injective on every non-`none` verdict. -/
theorem s1VerdictOf_injective {x y : MrS1Obs}
    (h : s1VerdictOf x = s1VerdictOf y) (hne : s1VerdictOf x ≠ none) : x = y := by
  cases x <;> cases y <;> simp [s1VerdictOf] at h hne ⊢
  all_goals exact h

/-- Out-of-range (`idx ≥ 60`) fail-closed agreement across all three authorities. -/
theorem dual_fail_closed_out_of_range (A : S1LmAuthority)
    (hFC : S1LmFailClosed A) (tb : Bool) (idx : Nat) (h : mrS1CaseCount ≤ idx) :
    trustedVerdict tb idx = some .unsupported ∧
    mrVerdict tb idx = some .unsupported ∧
    A.verdict tb idx = some .unsupported ∧
    s1ClassOf idx = .outOfRange := by
  have hCls : s1ClassOf idx = .outOfRange := by
    unfold mrS1CaseCount at h
    unfold s1ClassOf
    have h1 : (idx = 36 || idx = 41 || idx = 42 || idx = 47 || idx = 48) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩
    have h2 : ¬(idx < 60) := by omega
    simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
  exact ⟨trustedVerdict_out_of_range tb idx h, mrVerdict_out_of_range tb idx h, hFC tb idx h, hCls⟩

/-- **Exact all-`Nat` raw-observer theorem** (for EVERY `idx : Nat` and any constructor-preserving
translation `f : A.Obs → MrS1Obs`): Trusted = MiniRust = LeanMiri unconditionally on ALL `Nat`! -/
theorem observer_level_exact_all_nat (A : S1LmAuthority)
    (hA : lmTableCheckOf A = true) (hFC : S1LmFailClosed A)
    (f : A.Obs → MrS1Obs) (hf : ∀ o, s1VerdictOf (f o) = A.toVerdict o)
    (tb : Bool) (idx : Nat) :
    mrS1TrustedObserve tb idx = mrS1Observe tb idx ∧
    mrS1Observe tb idx = f (A.observe tb idx) := by
  have h1 : mrS1TrustedObserve tb idx = mrS1Observe tb idx := (mrS1_trusted_agreement tb idx).symm
  refine ⟨h1, ?_⟩
  rcases Nat.lt_or_ge idx mrS1CaseCount with hi | hge
  · have hEq := (dual_exact_three_way_classification A hA tb idx hi).1.2
    have hNe := (dual_no_specPanic_all_cells A hA tb idx hi).2.1
    unfold mrVerdict at hEq hNe
    unfold S1LmAuthority.verdict at hEq
    rw [← hf] at hEq
    exact s1VerdictOf_injective hEq hNe
  · have hMr := mrVerdict_out_of_range tb idx hge
    have hLm := hFC tb idx hge
    unfold mrVerdict at hMr
    unfold S1LmAuthority.verdict at hLm
    rw [← hf] at hLm
    have hEq : s1VerdictOf (mrS1Observe tb idx) = s1VerdictOf (f (A.observe tb idx)) :=
      hMr.trans hLm.symm
    have hNe : s1VerdictOf (mrS1Observe tb idx) ≠ none := by rw [hMr]; exact Option.some_ne_none _
    exact s1VerdictOf_injective hEq hNe

/-- **Exact Tree Borrows mode-sensitivity `↔` across all three authorities**: ONLY Case `51`
(`verus#3633` write through copied `*mut Guarded` under live `FnEntry`-protected `&Guarded`)
flips between `basic` (`okScalar 88`) and `treeBorrows` (`.ub`)! -/
theorem dual_mode_sensitivity_exact (A : S1LmAuthority)
    (hA : lmTableCheckOf A = true) (idx : Nat) (hi : idx < mrS1CaseCount) :
    (trustedVerdict false idx ≠ trustedVerdict true idx ↔ s1CaseModeSensitive idx = true) ∧
    (mrVerdict false idx ≠ mrVerdict true idx ↔ s1CaseModeSensitive idx = true) ∧
    (A.verdict false idx ≠ A.verdict true idx ↔ s1CaseModeSensitive idx = true) ∧
    trustedVerdict false 51 = some (.returns (.scalar 88)) ∧
    trustedVerdict true 51 = some .undefinedBehavior ∧
    mrVerdict false 51 = some (.returns (.scalar 88)) ∧
    mrVerdict true 51 = some .undefinedBehavior ∧
    A.verdict false 51 = some (.returns (.scalar 88)) ∧
    A.verdict true 51 = some .undefinedBehavior := by
  have h51 : (51 : Nat) < mrS1CaseCount := by decide
  have hAll :
      (trustedVerdict false idx ≠ trustedVerdict true idx ↔ s1CaseModeSensitive idx = true) ∧
      (mrVerdict false idx ≠ mrVerdict true idx ↔ s1CaseModeSensitive idx = true) ∧
      (A.verdict false idx ≠ A.verdict true idx ↔ s1CaseModeSensitive idx = true) := by
    rw [trustedVerdict_cell false idx hi, trustedVerdict_cell true idx hi,
      mrVerdict_cell false idx hi, mrVerdict_cell true idx hi,
      lmTableCheckOf_sound A hA false idx hi, lmTableCheckOf_sound A hA true idx hi]
    revert hi; revert idx; decide +kernel
  refine ⟨hAll.1, hAll.2.1, hAll.2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [trustedVerdict_cell false 51 h51]; rfl
  · rw [trustedVerdict_cell true 51 h51]; rfl
  · rw [mrVerdict_cell false 51 h51]; rfl
  · rw [mrVerdict_cell true 51 h51]; rfl
  · rw [lmTableCheckOf_sound A hA false 51 h51]; rfl
  · rw [lmTableCheckOf_sound A hA true 51 h51]; rfl

/-- **Dual-level `D2` closure (`three_way_compare` total-order, `char` validity & `rust#164472`
repeatability contrast, 100% constructive)**:
1. lifts universal integer and `char` correspondence (`mr_evalThreeWayCompare_int_correspondence`,
   `mr_evalThreeWayCompare_char_correspondence`), universal reflexivity / trichotomy / antisymmetry
   / `Less`-`Equal`-`Greater` transitivity across EVERY integer width and signedness AND over ALL
   `char`s, universal MiniRust `char` validity (`mr_charTy_decode_iff`), and universal pure
   repeatability / memory preservation (`mr_threeWayCompare_pure_repeatability`);
2. closes ALL 7 `D2` cells (`24..30`: `u32`, signed `i8` catching unsigned-misinterpretation,
   `char` ASCII + non-ASCII `'λ'`, pure `three_way_compare` repeatability `(255, 255)` vs stateful
   `&mut u32` `Ord`-like callee `(255, 1)`, and malformed-arity UB) across ALL THREE authorities
   in BOTH `basic` and `treeBorrows` modes! -/
theorem dual_threeWayCompare_total_order_and_repeatability (A : S1LmAuthority)
    (hA : lmTableCheckOf A = true) :
    type_of% @mr_evalThreeWayCompare_int_correspondence ∧
    type_of% @mr_evalThreeWayCompare_char_correspondence ∧
    type_of% @mr_threeWayCompare_total_order_laws ∧
    type_of% @mr_threeWayCompare_gt_transitive ∧
    type_of% @mr_threeWayCompare_char_total_order_laws ∧
    type_of% @mr_charTy_decode_iff ∧
    type_of% @mr_threeWayCompare_pure_repeatability ∧
    (∀ tb : Bool,
      -- Case `24`: `u32` `3 < 10`, `7 == 7`
      (trustedVerdict tb 24 = some (.returns (.pair 255 0)) ∧
       mrVerdict tb 24 = some (.returns (.pair 255 0)) ∧
       A.verdict tb 24 = some (.returns (.pair 255 0))) ∧
      -- Case `25`: `u32` `10 > 3`, signed `i8` `-1 < 1`
      (trustedVerdict tb 25 = some (.returns (.pair 1 255)) ∧
       mrVerdict tb 25 = some (.returns (.pair 1 255)) ∧
       A.verdict tb 25 = some (.returns (.pair 1 255))) ∧
      -- Case `26`: `char` `'A' < 'λ'`, `'λ' > 'A'`
      (trustedVerdict tb 26 = some (.returns (.pair 255 1)) ∧
       mrVerdict tb 26 = some (.returns (.pair 255 1)) ∧
       A.verdict tb 26 = some (.returns (.pair 255 1))) ∧
      -- Case `27`: `char` `'A' == 'A'`, signed `i8` `1 > -1`
      (trustedVerdict tb 27 = some (.returns (.pair 0 1)) ∧
       mrVerdict tb 27 = some (.returns (.pair 0 1)) ∧
       A.verdict tb 27 = some (.returns (.pair 0 1))) ∧
      -- Case `28`: `rust#164472` pure `three_way_compare` repeatable `(Less, Less)`
      (trustedVerdict tb 28 = some (.returns (.pair 255 255)) ∧
       mrVerdict tb 28 = some (.returns (.pair 255 255)) ∧
       A.verdict tb 28 = some (.returns (.pair 255 255))) ∧
      -- Case `29`: `rust#164472` stateful `&mut u32` `Ord`-like callee `(Less, Greater)`
      (trustedVerdict tb 29 = some (.returns (.pair 255 1)) ∧
       mrVerdict tb 29 = some (.returns (.pair 255 1)) ∧
       A.verdict tb 29 = some (.returns (.pair 255 1))) ∧
      -- Case `30`: malformed-arity `three_way_compare` UB
      (trustedVerdict tb 30 = some .undefinedBehavior ∧
       mrVerdict tb 30 = some .undefinedBehavior ∧
       A.verdict tb 30 = some .undefinedBehavior)) := by
  refine ⟨@mr_evalThreeWayCompare_int_correspondence, @mr_evalThreeWayCompare_char_correspondence,
    @mr_threeWayCompare_total_order_laws, @mr_threeWayCompare_gt_transitive,
    @mr_threeWayCompare_char_total_order_laws, @mr_charTy_decode_iff,
    @mr_threeWayCompare_pure_repeatability, fun tb => ?_⟩
  have hAt : ∀ idx (v : Option (Corpus.Verdict S1Obs)), idx < mrS1CaseCount →
      cellOf (trustedTable tb) idx = v → cellOf (mrTable tb) idx = v → cellOf (lmTable tb) idx = v →
      trustedVerdict tb idx = v ∧ mrVerdict tb idx = v ∧ A.verdict tb idx = v := by
    intro idx v hi hT hM hL
    rw [trustedVerdict_cell tb idx hi, mrVerdict_cell tb idx hi, lmTableCheckOf_sound A hA tb idx hi]
    exact ⟨hT, hM, hL⟩
  cases tb with
  | false =>
    exact ⟨hAt 24 _ (by decide) rfl rfl rfl, hAt 25 _ (by decide) rfl rfl rfl,
           hAt 26 _ (by decide) rfl rfl rfl, hAt 27 _ (by decide) rfl rfl rfl,
           hAt 28 _ (by decide) rfl rfl rfl, hAt 29 _ (by decide) rfl rfl rfl,
           hAt 30 _ (by decide) rfl rfl rfl⟩
  | true =>
    exact ⟨hAt 24 _ (by decide) rfl rfl rfl, hAt 25 _ (by decide) rfl rfl rfl,
           hAt 26 _ (by decide) rfl rfl rfl, hAt 27 _ (by decide) rfl rfl rfl,
           hAt 28 _ (by decide) rfl rfl rfl, hAt 29 _ (by decide) rfl rfl rfl,
           hAt 30 _ (by decide) rfl rfl rfl⟩

/-- **Dual-level `D3` closure (`ub_checks`, `const_eval_select`, `size_of_val`, `align_of_val`,
100% constructive)**:
1. lifts universal `ub_checks`, `const_eval_select`, dynamic slice layout, and thin/slice layout
   correspondence laws;
2. closes ALL 18 `D3` cells (`31..48`: 13 `.threeWay` + 5 `.honestUnsupported` boundaries
   `[36, 41, 42, 47, 48]`) across ALL THREE authorities in BOTH `basic` and `treeBorrows` modes! -/
theorem dual_d3_runtime_mode_and_layout_closure (A : S1LmAuthority)
    (hA : lmTableCheckOf A = true) :
    type_of% @mr_ubChecks_universal ∧
    type_of% @mr_constEvalSelect_universal ∧
    type_of% @mr_evalSliceSizeOfVal_correspondence ∧
    type_of% mr_typeLayout_thin_and_slice ∧
    (∀ tb : Bool,
      -- `ub_checks` (`31`, `32`) & `const_eval_select` (`33..36`)
      (trustedVerdict tb 31 = some (.returns (.scalar 1)) ∧
       mrVerdict tb 31 = some (.returns (.scalar 1)) ∧
       A.verdict tb 31 = some (.returns (.scalar 1))) ∧
      (trustedVerdict tb 32 = some .undefinedBehavior ∧
       mrVerdict tb 32 = some .undefinedBehavior ∧
       A.verdict tb 32 = some .undefinedBehavior) ∧
      (trustedVerdict tb 33 = some (.returns (.scalar 42)) ∧
       mrVerdict tb 33 = some (.returns (.scalar 42)) ∧
       A.verdict tb 33 = some (.returns (.scalar 42))) ∧
      (trustedVerdict tb 34 = some (.returns (.scalar 4)) ∧
       mrVerdict tb 34 = some (.returns (.scalar 4)) ∧
       A.verdict tb 34 = some (.returns (.scalar 4))) ∧
      (trustedVerdict tb 35 = some .undefinedBehavior ∧
       mrVerdict tb 35 = some .undefinedBehavior ∧
       A.verdict tb 35 = some .undefinedBehavior) ∧
      (trustedVerdict tb 36 = some .unsupported ∧
       mrVerdict tb 36 = some .unsupported ∧
       A.verdict tb 36 = some .unsupported) ∧
      -- `size_of_val` (`37..42`)
      (trustedVerdict tb 37 = some (.returns (.pair 4 0)) ∧
       mrVerdict tb 37 = some (.returns (.pair 4 0)) ∧
       A.verdict tb 37 = some (.returns (.pair 4 0))) ∧
      (trustedVerdict tb 38 = some (.returns (.pair 8 5)) ∧
       mrVerdict tb 38 = some (.returns (.pair 8 5)) ∧
       A.verdict tb 38 = some (.returns (.pair 8 5))) ∧
      (trustedVerdict tb 39 = some (.returns (.pair 12 0)) ∧
       mrVerdict tb 39 = some (.returns (.pair 12 0)) ∧
       A.verdict tb 39 = some (.returns (.pair 12 0))) ∧
      (trustedVerdict tb 40 = some .undefinedBehavior ∧
       mrVerdict tb 40 = some .undefinedBehavior ∧
       A.verdict tb 40 = some .undefinedBehavior) ∧
      (trustedVerdict tb 41 = some .unsupported ∧
       mrVerdict tb 41 = some .unsupported ∧
       A.verdict tb 41 = some .unsupported) ∧
      (trustedVerdict tb 42 = some .unsupported ∧
       mrVerdict tb 42 = some .unsupported ∧
       A.verdict tb 42 = some .unsupported) ∧
      -- `align_of_val` (`43..48`)
      (trustedVerdict tb 43 = some (.returns (.pair 4 4)) ∧
       mrVerdict tb 43 = some (.returns (.pair 4 4)) ∧
       A.verdict tb 43 = some (.returns (.pair 4 4))) ∧
      (trustedVerdict tb 44 = some (.returns (.pair 8 1)) ∧
       mrVerdict tb 44 = some (.returns (.pair 8 1)) ∧
       A.verdict tb 44 = some (.returns (.pair 8 1))) ∧
      (trustedVerdict tb 45 = some (.returns (.pair 4 4)) ∧
       mrVerdict tb 45 = some (.returns (.pair 4 4)) ∧
       A.verdict tb 45 = some (.returns (.pair 4 4))) ∧
      (trustedVerdict tb 46 = some .undefinedBehavior ∧
       mrVerdict tb 46 = some .undefinedBehavior ∧
       A.verdict tb 46 = some .undefinedBehavior) ∧
      (trustedVerdict tb 47 = some .unsupported ∧
       mrVerdict tb 47 = some .unsupported ∧
       A.verdict tb 47 = some .unsupported) ∧
      (trustedVerdict tb 48 = some .unsupported ∧
       mrVerdict tb 48 = some .unsupported ∧
       A.verdict tb 48 = some .unsupported)) := by
  refine ⟨@mr_ubChecks_universal, @mr_constEvalSelect_universal,
    @mr_evalSliceSizeOfVal_correspondence, mr_typeLayout_thin_and_slice, fun tb => ?_⟩
  have hAt : ∀ idx (v : Option (Corpus.Verdict S1Obs)), idx < mrS1CaseCount →
      cellOf (trustedTable tb) idx = v → cellOf (mrTable tb) idx = v → cellOf (lmTable tb) idx = v →
      trustedVerdict tb idx = v ∧ mrVerdict tb idx = v ∧ A.verdict tb idx = v := by
    intro idx v hi hT hM hL
    rw [trustedVerdict_cell tb idx hi, mrVerdict_cell tb idx hi, lmTableCheckOf_sound A hA tb idx hi]
    exact ⟨hT, hM, hL⟩
  cases tb with
  | false =>
    exact ⟨hAt 31 _ (by decide) rfl rfl rfl, hAt 32 _ (by decide) rfl rfl rfl,
           hAt 33 _ (by decide) rfl rfl rfl, hAt 34 _ (by decide) rfl rfl rfl,
           hAt 35 _ (by decide) rfl rfl rfl, hAt 36 _ (by decide) rfl rfl rfl,
           hAt 37 _ (by decide) rfl rfl rfl, hAt 38 _ (by decide) rfl rfl rfl,
           hAt 39 _ (by decide) rfl rfl rfl, hAt 40 _ (by decide) rfl rfl rfl,
           hAt 41 _ (by decide) rfl rfl rfl, hAt 42 _ (by decide) rfl rfl rfl,
           hAt 43 _ (by decide) rfl rfl rfl, hAt 44 _ (by decide) rfl rfl rfl,
           hAt 45 _ (by decide) rfl rfl rfl, hAt 46 _ (by decide) rfl rfl rfl,
           hAt 47 _ (by decide) rfl rfl rfl, hAt 48 _ (by decide) rfl rfl rfl⟩
  | true =>
    exact ⟨hAt 31 _ (by decide) rfl rfl rfl, hAt 32 _ (by decide) rfl rfl rfl,
           hAt 33 _ (by decide) rfl rfl rfl, hAt 34 _ (by decide) rfl rfl rfl,
           hAt 35 _ (by decide) rfl rfl rfl, hAt 36 _ (by decide) rfl rfl rfl,
           hAt 37 _ (by decide) rfl rfl rfl, hAt 38 _ (by decide) rfl rfl rfl,
           hAt 39 _ (by decide) rfl rfl rfl, hAt 40 _ (by decide) rfl rfl rfl,
           hAt 41 _ (by decide) rfl rfl rfl, hAt 42 _ (by decide) rfl rfl rfl,
           hAt 43 _ (by decide) rfl rfl rfl, hAt 44 _ (by decide) rfl rfl rfl,
           hAt 45 _ (by decide) rfl rfl rfl, hAt 46 _ (by decide) rfl rfl rfl,
           hAt 47 _ (by decide) rfl rfl rfl, hAt 48 _ (by decide) rfl rfl rfl⟩

/-- **Exhaustive 3-way 15/15 `Stage1ExtraIntrinsic` coverage theorem (100% constructive)**:
for EVERY `k : S1ExtraIntrinsic`,
1. Trusted `classifyRustIntrinsic? k.defPath = some k.toRustIntrinsicKind`;
2. `k.matrixCases` is non-empty and every index lies strictly below `mrS1CaseCount`;
3. ALL THREE authorities (`trustedVerdict`, `mrVerdict`, AND `A.verdict`) agree on EVERY index in
   `k.matrixCases` across BOTH `basic` and `treeBorrows` modes;
4. `k` has a non-vacuous positive normal-return witness (neither `.undefinedBehavior` nor
   `.unsupported`) shared across all three authorities! -/
theorem dual_all_15_stage1_extra_intrinsics_covered (A : S1LmAuthority)
    (hA : lmTableCheckOf A = true) (k : S1ExtraIntrinsic) :
    Trusted.Rustc.V2026_06_01.MirSemantics.classifyRustIntrinsic? k.defPath =
      some k.toRustIntrinsicKind ∧
    k.matrixCases ≠ [] ∧
    (∀ idx ∈ k.matrixCases, idx < mrS1CaseCount ∧
      (∀ tb : Bool,
        trustedVerdict tb idx = mrVerdict tb idx ∧
        mrVerdict tb idx = A.verdict tb idx)) ∧
    (∃ idx ∈ k.matrixCases,
      ∃ o : S1Obs,
        trustedVerdict false idx = some (.returns o) ∧
        mrVerdict false idx = some (.returns o) ∧
        A.verdict false idx = some (.returns o)) := by
  have hMR := mr_all_15_stage1_extra_intrinsics_covered k
  refine ⟨hMR.1, hMR.2.1, fun idx hmem => ?_, ?_⟩
  · have hi : idx < mrS1CaseCount := (hMR.2.2.1 idx hmem).1
    exact ⟨hi, fun tb => (dual_exact_three_way_classification A hA tb idx hi).1⟩
  · have hPos : ∀ idx (o : S1Obs), idx < mrS1CaseCount →
        cellOf (trustedTable false) idx = some (.returns o) →
        ∃ o' : S1Obs,
          trustedVerdict false idx = some (.returns o') ∧
          mrVerdict false idx = some (.returns o') ∧
          A.verdict false idx = some (.returns o') := by
      intro idx o hi hEq
      have h3 := (dual_exact_three_way_classification A hA false idx hi).1
      rw [trustedVerdict_cell false idx hi] at h3
      exact ⟨o, (trustedVerdict_cell false idx hi).trans hEq,
        h3.1.symm.trans hEq, (h3.2.symm.trans (h3.1.symm.trans hEq))⟩
    cases k with
    | ubChecks => exact ⟨31, by decide, hPos 31 (.scalar 1) (by decide) rfl⟩
    | constEvalSelect => exact ⟨33, by decide, hPos 33 (.scalar 42) (by decide) rfl⟩
    | wrappingAdd => exact ⟨0, by decide, hPos 0 (.pair 4 128) (by decide) rfl⟩
    | wrappingSub => exact ⟨1, by decide, hPos 1 (.pair 254 127) (by decide) rfl⟩
    | wrappingMul => exact ⟨2, by decide, hPos 2 (.pair 144 128) (by decide) rfl⟩
    | uncheckedShl => exact ⟨18, by decide, hPos 18 (.pair 48 32) (by decide) rfl⟩
    | uncheckedShr => exact ⟨21, by decide, hPos 21 (.pair 64 192) (by decide) rfl⟩
    | uncheckedAdd => exact ⟨3, by decide, hPos 3 (.pair 127 226) (by decide) rfl⟩
    | uncheckedSub => exact ⟨6, by decide, hPos 6 (.pair 30 226) (by decide) rfl⟩
    | uncheckedMul => exact ⟨9, by decide, hPos 9 (.pair 120 214) (by decide) rfl⟩
    | uncheckedDiv => exact ⟨12, by decide, hPos 12 (.pair 253 25) (by decide) rfl⟩
    | uncheckedRem => exact ⟨15, by decide, hPos 15 (.pair 255 3) (by decide) rfl⟩
    | threeWayCompare => exact ⟨24, by decide, hPos 24 (.pair 255 0) (by decide) rfl⟩
    | sizeOfVal => exact ⟨37, by decide, hPos 37 (.pair 4 0) (by decide) rfl⟩
    | alignOfVal => exact ⟨43, by decide, hPos 43 (.pair 4 4) (by decide) rfl⟩

/-- **Dual-level `D1` closure (all 10 modular & UB-checked arithmetic / shift intrinsics,
100% constructive)**: in BOTH `basic` and `treeBorrows` modes, ALL 24 `D1` cells (`0..23`) carry the
EXACT brief-mandated verdict on ALL THREE authorities (Trusted `stepMirFn`, MiniRust, and any
certified LeanMiri authority `A`): the unsigned/signed wrap, in-range, truncating-division,
signed-remainder, mixed-signedness-shift and sign-extending-shift values of cases
`0, 1, 2, 3, 6, 9, 12, 15, 18, 21`, and `.undefinedBehavior` for every overflow / underflow /
division-or-remainder-by-zero / `MIN / -1` / `MIN % -1` / shift-count `== width` / negative
shift-count cell (`4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23`). (The universal symbolic
`D1` laws inherit `Classical.choice` upstream and therefore live in MR / LM, not here.) -/
theorem dual_d1_arith_closure (A : S1LmAuthority) (hA : lmTableCheckOf A = true) :
    ∀ tb : Bool,
      -- Case `0`: `wrapping_add`: `250u8+10u8 = 4`, `127i8+1i8 = -128`
      (trustedVerdict tb 0 = some (.returns (.pair 4 128)) ∧ mrVerdict tb 0 = some (.returns (.pair 4 128)) ∧ A.verdict tb 0 = some (.returns (.pair 4 128))) ∧
      -- Case `1`: `wrapping_sub`: `3u8-5u8 = 254`, `-128i8-1i8 = 127`
      (trustedVerdict tb 1 = some (.returns (.pair 254 127)) ∧ mrVerdict tb 1 = some (.returns (.pair 254 127)) ∧ A.verdict tb 1 = some (.returns (.pair 254 127))) ∧
      -- Case `2`: `wrapping_mul`: `20u8*20u8 = 144`, `-128i8*-1i8 = -128`
      (trustedVerdict tb 2 = some (.returns (.pair 144 128)) ∧ mrVerdict tb 2 = some (.returns (.pair 144 128)) ∧ A.verdict tb 2 = some (.returns (.pair 144 128))) ∧
      -- Case `3`: `unchecked_add` in range
      (trustedVerdict tb 3 = some (.returns (.pair 127 226)) ∧ mrVerdict tb 3 = some (.returns (.pair 127 226)) ∧ A.verdict tb 3 = some (.returns (.pair 127 226))) ∧
      (trustedVerdict tb 4 = some .undefinedBehavior ∧ mrVerdict tb 4 = some .undefinedBehavior ∧ A.verdict tb 4 = some .undefinedBehavior) ∧
      (trustedVerdict tb 5 = some .undefinedBehavior ∧ mrVerdict tb 5 = some .undefinedBehavior ∧ A.verdict tb 5 = some .undefinedBehavior) ∧
      -- Case `6`: `unchecked_sub` in range
      (trustedVerdict tb 6 = some (.returns (.pair 30 226)) ∧ mrVerdict tb 6 = some (.returns (.pair 30 226)) ∧ A.verdict tb 6 = some (.returns (.pair 30 226))) ∧
      (trustedVerdict tb 7 = some .undefinedBehavior ∧ mrVerdict tb 7 = some .undefinedBehavior ∧ A.verdict tb 7 = some .undefinedBehavior) ∧
      (trustedVerdict tb 8 = some .undefinedBehavior ∧ mrVerdict tb 8 = some .undefinedBehavior ∧ A.verdict tb 8 = some .undefinedBehavior) ∧
      -- Case `9`: `unchecked_mul` in range
      (trustedVerdict tb 9 = some (.returns (.pair 120 214)) ∧ mrVerdict tb 9 = some (.returns (.pair 120 214)) ∧ A.verdict tb 9 = some (.returns (.pair 120 214))) ∧
      (trustedVerdict tb 10 = some .undefinedBehavior ∧ mrVerdict tb 10 = some .undefinedBehavior ∧ A.verdict tb 10 = some .undefinedBehavior) ∧
      (trustedVerdict tb 11 = some .undefinedBehavior ∧ mrVerdict tb 11 = some .undefinedBehavior ∧ A.verdict tb 11 = some .undefinedBehavior) ∧
      -- Case `12`: `unchecked_div`: `-7i8/2i8 = -3` (truncation toward zero)
      (trustedVerdict tb 12 = some (.returns (.pair 253 25)) ∧ mrVerdict tb 12 = some (.returns (.pair 253 25)) ∧ A.verdict tb 12 = some (.returns (.pair 253 25))) ∧
      (trustedVerdict tb 13 = some .undefinedBehavior ∧ mrVerdict tb 13 = some .undefinedBehavior ∧ A.verdict tb 13 = some .undefinedBehavior) ∧
      (trustedVerdict tb 14 = some .undefinedBehavior ∧ mrVerdict tb 14 = some .undefinedBehavior ∧ A.verdict tb 14 = some .undefinedBehavior) ∧
      -- Case `15`: `unchecked_rem`: `-7i8%2i8 = -1`
      (trustedVerdict tb 15 = some (.returns (.pair 255 3)) ∧ mrVerdict tb 15 = some (.returns (.pair 255 3)) ∧ A.verdict tb 15 = some (.returns (.pair 255 3))) ∧
      (trustedVerdict tb 16 = some .undefinedBehavior ∧ mrVerdict tb 16 = some .undefinedBehavior ∧ A.verdict tb 16 = some .undefinedBehavior) ∧
      (trustedVerdict tb 17 = some .undefinedBehavior ∧ mrVerdict tb 17 = some .undefinedBehavior ∧ A.verdict tb 17 = some .undefinedBehavior) ∧
      -- Case `18`: `unchecked_shl` incl. mixed-signedness `1u32 << 5i8`
      (trustedVerdict tb 18 = some (.returns (.pair 48 32)) ∧ mrVerdict tb 18 = some (.returns (.pair 48 32)) ∧ A.verdict tb 18 = some (.returns (.pair 48 32))) ∧
      (trustedVerdict tb 19 = some .undefinedBehavior ∧ mrVerdict tb 19 = some .undefinedBehavior ∧ A.verdict tb 19 = some .undefinedBehavior) ∧
      (trustedVerdict tb 20 = some .undefinedBehavior ∧ mrVerdict tb 20 = some .undefinedBehavior ∧ A.verdict tb 20 = some .undefinedBehavior) ∧
      -- Case `21`: `unchecked_shr`: logical `128u8>>1 = 64`, arithmetic `-128i8>>1 = -64`
      (trustedVerdict tb 21 = some (.returns (.pair 64 192)) ∧ mrVerdict tb 21 = some (.returns (.pair 64 192)) ∧ A.verdict tb 21 = some (.returns (.pair 64 192))) ∧
      (trustedVerdict tb 22 = some .undefinedBehavior ∧ mrVerdict tb 22 = some .undefinedBehavior ∧ A.verdict tb 22 = some .undefinedBehavior) ∧
      (trustedVerdict tb 23 = some .undefinedBehavior ∧ mrVerdict tb 23 = some .undefinedBehavior ∧ A.verdict tb 23 = some .undefinedBehavior) := by
  intro tb
  have hAt : ∀ idx (v : Option (Corpus.Verdict S1Obs)), idx < mrS1CaseCount →
      cellOf (trustedTable tb) idx = v → cellOf (mrTable tb) idx = v → cellOf (lmTable tb) idx = v →
      trustedVerdict tb idx = v ∧ mrVerdict tb idx = v ∧ A.verdict tb idx = v := by
    intro idx v hi hT hM hL
    rw [trustedVerdict_cell tb idx hi, mrVerdict_cell tb idx hi, lmTableCheckOf_sound A hA tb idx hi]
    exact ⟨hT, hM, hL⟩
  cases tb with
  | false => exact ⟨hAt 0 _ (by decide) rfl rfl rfl, hAt 1 _ (by decide) rfl rfl rfl, hAt 2 _ (by decide) rfl rfl rfl, hAt 3 _ (by decide) rfl rfl rfl, hAt 4 _ (by decide) rfl rfl rfl, hAt 5 _ (by decide) rfl rfl rfl, hAt 6 _ (by decide) rfl rfl rfl, hAt 7 _ (by decide) rfl rfl rfl, hAt 8 _ (by decide) rfl rfl rfl, hAt 9 _ (by decide) rfl rfl rfl, hAt 10 _ (by decide) rfl rfl rfl, hAt 11 _ (by decide) rfl rfl rfl, hAt 12 _ (by decide) rfl rfl rfl, hAt 13 _ (by decide) rfl rfl rfl, hAt 14 _ (by decide) rfl rfl rfl, hAt 15 _ (by decide) rfl rfl rfl, hAt 16 _ (by decide) rfl rfl rfl, hAt 17 _ (by decide) rfl rfl rfl, hAt 18 _ (by decide) rfl rfl rfl, hAt 19 _ (by decide) rfl rfl rfl, hAt 20 _ (by decide) rfl rfl rfl, hAt 21 _ (by decide) rfl rfl rfl, hAt 22 _ (by decide) rfl rfl rfl, hAt 23 _ (by decide) rfl rfl rfl⟩
  | true => exact ⟨hAt 0 _ (by decide) rfl rfl rfl, hAt 1 _ (by decide) rfl rfl rfl, hAt 2 _ (by decide) rfl rfl rfl, hAt 3 _ (by decide) rfl rfl rfl, hAt 4 _ (by decide) rfl rfl rfl, hAt 5 _ (by decide) rfl rfl rfl, hAt 6 _ (by decide) rfl rfl rfl, hAt 7 _ (by decide) rfl rfl rfl, hAt 8 _ (by decide) rfl rfl rfl, hAt 9 _ (by decide) rfl rfl rfl, hAt 10 _ (by decide) rfl rfl rfl, hAt 11 _ (by decide) rfl rfl rfl, hAt 12 _ (by decide) rfl rfl rfl, hAt 13 _ (by decide) rfl rfl rfl, hAt 14 _ (by decide) rfl rfl rfl, hAt 15 _ (by decide) rfl rfl rfl, hAt 16 _ (by decide) rfl rfl rfl, hAt 17 _ (by decide) rfl rfl rfl, hAt 18 _ (by decide) rfl rfl rfl, hAt 19 _ (by decide) rfl rfl rfl, hAt 20 _ (by decide) rfl rfl rfl, hAt 21 _ (by decide) rfl rfl rfl, hAt 22 _ (by decide) rfl rfl rfl, hAt 23 _ (by decide) rfl rfl rfl⟩

/-- **Dual-level `D4` closure (`verus#3633` raw-pointer copy drop-inertia & `slice::from_raw_parts(_mut)`,
100% constructive)**:
1. lifts universal raw-pointer copy/retag/drop inertia (`mr_rawPtr_copy_drop_inertia_universal`) and
   universal `slice::from_raw_parts` `checkPtrM` UB laws (`mr_slice_checkPtrM_ub_laws`);
2. closes ALL 4 `verus#3633` cells (`49..52`, including exact TB mode sensitivity on Case `51`) and
   ALL 7 `slice::from_raw_parts(_mut)` cells (`53..59`, positive + null + unaligned + OOB +
   `isize::MAX` overflow) across ALL THREE authorities in BOTH `basic` and `treeBorrows` modes! -/
theorem dual_d4_rawPtr_drop_inertia_and_slice_closure (A : S1LmAuthority)
    (hA : lmTableCheckOf A = true) :
    type_of% @mr_rawPtr_copy_drop_inertia_universal ∧
    type_of% @mr_slice_checkPtrM_ub_laws ∧
    (∀ tb : Bool,
      -- `verus#3633` Cases `49..52`
      (trustedVerdict tb 49 = some (.returns (.pair 77 77)) ∧
       mrVerdict tb 49 = some (.returns (.pair 77 77)) ∧
       A.verdict tb 49 = some (.returns (.pair 77 77))) ∧
      (trustedVerdict tb 50 = some (.returns (.scalar 77)) ∧
       mrVerdict tb 50 = some (.returns (.scalar 77)) ∧
       A.verdict tb 50 = some (.returns (.scalar 77))) ∧
      (trustedVerdict tb 51 = (if tb then some .undefinedBehavior else some (.returns (.scalar 88))) ∧
       mrVerdict tb 51 = (if tb then some .undefinedBehavior else some (.returns (.scalar 88))) ∧
       A.verdict tb 51 = (if tb then some .undefinedBehavior else some (.returns (.scalar 88)))) ∧
      (trustedVerdict tb 52 = some (.returns (.scalar 77)) ∧
       mrVerdict tb 52 = some (.returns (.scalar 77)) ∧
       A.verdict tb 52 = some (.returns (.scalar 77))) ∧
      -- `slice::from_raw_parts(_mut)` Cases `53..59`
      (trustedVerdict tb 53 = some (.returns (.slice 3 12 4 30)) ∧
       mrVerdict tb 53 = some (.returns (.slice 3 12 4 30)) ∧
       A.verdict tb 53 = some (.returns (.slice 3 12 4 30))) ∧
      (trustedVerdict tb 54 = some (.returns (.slice 3 12 4 99)) ∧
       mrVerdict tb 54 = some (.returns (.slice 3 12 4 99)) ∧
       A.verdict tb 54 = some (.returns (.slice 3 12 4 99))) ∧
      (trustedVerdict tb 55 = some (.returns (.slice 0 0 4 0)) ∧
       mrVerdict tb 55 = some (.returns (.slice 0 0 4 0)) ∧
       A.verdict tb 55 = some (.returns (.slice 0 0 4 0))) ∧
      (trustedVerdict tb 56 = some .undefinedBehavior ∧
       mrVerdict tb 56 = some .undefinedBehavior ∧
       A.verdict tb 56 = some .undefinedBehavior) ∧
      (trustedVerdict tb 57 = some .undefinedBehavior ∧
       mrVerdict tb 57 = some .undefinedBehavior ∧
       A.verdict tb 57 = some .undefinedBehavior) ∧
      (trustedVerdict tb 58 = some .undefinedBehavior ∧
       mrVerdict tb 58 = some .undefinedBehavior ∧
       A.verdict tb 58 = some .undefinedBehavior) ∧
      (trustedVerdict tb 59 = some .undefinedBehavior ∧
       mrVerdict tb 59 = some .undefinedBehavior ∧
       A.verdict tb 59 = some .undefinedBehavior)) := by
  refine ⟨@mr_rawPtr_copy_drop_inertia_universal, @mr_slice_checkPtrM_ub_laws, fun tb => ?_⟩
  have hAt : ∀ idx (v : Option (Corpus.Verdict S1Obs)), idx < mrS1CaseCount →
      cellOf (trustedTable tb) idx = v → cellOf (mrTable tb) idx = v → cellOf (lmTable tb) idx = v →
      trustedVerdict tb idx = v ∧ mrVerdict tb idx = v ∧ A.verdict tb idx = v := by
    intro idx v hi hT hM hL
    rw [trustedVerdict_cell tb idx hi, mrVerdict_cell tb idx hi, lmTableCheckOf_sound A hA tb idx hi]
    exact ⟨hT, hM, hL⟩
  cases tb with
  | false =>
    exact ⟨hAt 49 _ (by decide) rfl rfl rfl, hAt 50 _ (by decide) rfl rfl rfl,
           hAt 51 _ (by decide) rfl rfl rfl, hAt 52 _ (by decide) rfl rfl rfl,
           hAt 53 _ (by decide) rfl rfl rfl, hAt 54 _ (by decide) rfl rfl rfl,
           hAt 55 _ (by decide) rfl rfl rfl, hAt 56 _ (by decide) rfl rfl rfl,
           hAt 57 _ (by decide) rfl rfl rfl, hAt 58 _ (by decide) rfl rfl rfl,
           hAt 59 _ (by decide) rfl rfl rfl⟩
  | true =>
    exact ⟨hAt 49 _ (by decide) rfl rfl rfl, hAt 50 _ (by decide) rfl rfl rfl,
           hAt 51 _ (by decide) rfl rfl rfl, hAt 52 _ (by decide) rfl rfl rfl,
           hAt 53 _ (by decide) rfl rfl rfl, hAt 54 _ (by decide) rfl rfl rfl,
           hAt 55 _ (by decide) rfl rfl rfl, hAt 56 _ (by decide) rfl rfl rfl,
           hAt 57 _ (by decide) rfl rfl rfl, hAt 58 _ (by decide) rfl rfl rfl,
           hAt 59 _ (by decide) rfl rfl rfl⟩

section MiniRustDriver
open MiniRustSpec MiniRustSpec.Gen MiniRustSpec.LibSpecr MiniRustSpec.Interp

/-- Forget the stopping machine of a `runToStopM` result. -/
def stopProj {α : Type} : Except (Stop × α) α → Interp α
  | .ok m => .ok m
  | .error (s, _) => .error s

theorem stepsM_eq_runToStopM {M : Type} [Memory M] [MemoryOps M]
    (fuel : Nat) (m : Machine M) :
    stepsM fuel m =
      stopProj (MiniRustSpec.CrossFrameRefAndPanicMR.runToStopM fuel m) := by
  induction fuel generalizing m with
  | zero => rfl
  | succ n ih =>
    unfold stepsM MiniRustSpec.CrossFrameRefAndPanicMR.runToStopM
    cases stepM m with
    | ok m' => exact ih m'
    | error s => rfl

theorem stepsTB_eq_runToStopM (fuel : Nat) (m : MachTB) :
    stepsTB fuel m =
      stopProj (MiniRustSpec.CrossFrameRefAndPanicMR.runToStopM fuel m) :=
  stepsM_eq_runToStopM fuel m

/-- `Mach` driver identity relative to `stepM_bm_eq` (kept choice-free in DualSpec). -/
theorem steps_eq_runToStopM_bm_of
    (h : ∀ m : Mach, stepM (M := BM) m = step m) (fuel : Nat) (m : Mach) :
    steps fuel m =
      stopProj (MiniRustSpec.CrossFrameRefAndPanicMR.runToStopM (M := BM) fuel m) := by
  induction fuel generalizing m with
  | zero => rfl
  | succ n ih =>
    unfold steps MiniRustSpec.CrossFrameRefAndPanicMR.runToStopM
    rw [h]
    cases step m with
    | ok m' => exact ih m'
    | error s => rfl

/-- Whether MiniRust program `prog` boots and halts cleanly (`Stop.machineStop`) within `fuel`
steps on `Mach` (`tb = false`) or `MachTB` (`tb = true`). -/
def s1TerminatesCleanly (tb : Bool) (prog : Program) (fuel : Nat := 120) : Bool :=
  if tb then
    match MiniRustSpec.CrossFrameRefAndPanicMR.bootProgramM (M := TBM)
        ({ implicit_writes := true } : TreeBorrowsParams) prog with
    | .ok m0 =>
      match MiniRustSpec.CrossFrameRefAndPanicMR.runToStopM fuel m0 with
      | .error (.machineStop, _) => true
      | _ => false
    | .error _ => false
  else
    match MiniRustSpec.CrossFrameRefAndPanicMR.bootProgramM (M := BM) () prog with
    | .ok m0 =>
      match MiniRustSpec.CrossFrameRefAndPanicMR.runToStopM fuel m0 with
      | .error (.machineStop, _) => true
      | _ => false
    | .error _ => false

/-- **Machine termination contrast (`verus#3633` Cases `50` vs `51`)**: copying a raw pointer under
a live protected `&Guarded` (`s1MrProg50`) terminates cleanly on BOTH `Mach` and `MachTB`, while
writing through the copied raw pointer (`s1MrProg51`) terminates cleanly on `Mach` and faults with
Tree Borrows UB on `MachTB`! -/
theorem dual_d4_machine_termination_contrast :
    s1TerminatesCleanly false s1MrProg50 = true ∧
    s1TerminatesCleanly true s1MrProg50 = true ∧
    s1TerminatesCleanly false s1MrProg51 = true ∧
    s1TerminatesCleanly true s1MrProg51 = false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end MiniRustDriver

/-! ## §7b. Verbatim-Copy Locks for the Shared Trusted Runner (Episode 2 Cross-Root Bridge) -/

section RunnerLock
open Trusted.Rustc.V2026_06_01 Trusted.Rustc.V2026_06_01.MirAst

/-- Generic `.running` transition of `s1TrustedStep`, abstracted over the run/outcome inductives
so Episode 2's cross-root bridge can lock `MiniRustSpec.Stage1ExtraIntrinsicsMR.s1RunTrustedRaw`
and `LeanMiriSpec.Stage1ExtraIntrinsicsLM.s1RunTrustedRaw` universally via `Eq.refl` hypotheses! -/
def s1StepG {R O : Type} (running : MirSemantics.MachineState → R)
    (done : O → R) (ret : MirSemantics.Value → O) (ub unsupported : O)
    (body : CapturedMir) (s : MirSemantics.MachineState) : R :=
  match MirSemantics.stepMirFn body s with
  | .tau (.running s') => running s'
  | .tau (.halted (.normal r)) => done (ret r.1)
  | .tau (.faulted .ub) => done ub
  | .vis (.inr (.inl (.emit _))) cont =>
    match cont PUnit.unit with
    | .running s' => running s'
    | _ => done unsupported
  | .ret (.normal r) => done (ret r.1)
  | .vis (.inl (.fail .ub)) _ => done ub
  | _ => done unsupported

theorem s1TrustedStep_running_eq (body : CapturedMir) (s : MirSemantics.MachineState) :
    s1TrustedStep body (.running s) =
      s1StepG S1TrustedRun.running S1TrustedRun.done S1TrustedOutcome.ret
        S1TrustedOutcome.ub S1TrustedOutcome.unsupported body s := rfl

theorem s1StepG_natural {R O R' O' : Type}
    (running : MirSemantics.MachineState → R) (done : O → R)
    (ret : MirSemantics.Value → O) (ub unsupported : O)
    (running' : MirSemantics.MachineState → R') (done' : O' → R')
    (ret' : MirSemantics.Value → O') (ub' unsupported' : O')
    (g : R → R') (f : O → O')
    (hr : ∀ s, g (running s) = running' s)
    (hd : ∀ o, g (done o) = done' (f o))
    (hret : ∀ v, f (ret v) = ret' v) (hub : f ub = ub')
    (hun : f unsupported = unsupported')
    (body : CapturedMir) (s : MirSemantics.MachineState) :
    g (s1StepG running done ret ub unsupported body s) =
      s1StepG running' done' ret' ub' unsupported' body s := by
  unfold s1StepG
  split
  all_goals first
    | exact hr _
    | rw [hd, hret]
    | rw [hd, hub]
    | rw [hd, hun]
    | (split <;> first | exact hr _ | rw [hd, hun])

theorem repeat_natural {R R' : Type} (g : R → R') (step : R → R)
    (step' : R' → R') (h : ∀ r, g (step r) = step' (g r)) :
    ∀ (n : Nat) (r : R), g (Nat.repeat step n r) = Nat.repeat step' n (g r)
  | 0, _ => rfl
  | n + 1, r => by
    show g (step (Nat.repeat step n r)) = step' (Nat.repeat step' n (g r))
    rw [h, repeat_natural g step step' h n r]

/-- **Universal runner copy-lock (100% constructive)**: relates any foreign verbatim copy of
`s1TrustedStep` / `s1RunTrustedRaw` (e.g. from `LeanMiriSpec.Stage1ExtraIntrinsicsLM`) to the
MiniRust-side copy on EVERY body, run state, and callee list using `Eq.refl` hypotheses only! -/
theorem s1Runner_copy_lock {R' O' : Type}
    (running' : MirSemantics.MachineState → R') (done' : O' → R')
    (ret' : MirSemantics.Value → O') (ub' unsupported' outOfFuel' : O')
    (g : S1TrustedRun → R') (f : S1TrustedOutcome → O')
    (step' : CapturedMir → R' → R') (finish' : R' → O')
    (runRaw' : CapturedMir → List CapturedMir → O')
    (hgRun : ∀ s, g (.running s) = running' s)
    (hgDone : ∀ o, g (.done o) = done' (f o))
    (hfRet : ∀ v, f (.ret v) = ret' v) (hfUb : f .ub = ub')
    (hfUns : f .unsupported = unsupported')
    (hfFuel : f .outOfFuel = outOfFuel')
    (hStepRun : ∀ body s, step' body (running' s) =
      s1StepG running' done' ret' ub' unsupported' body s)
    (hStepDone : ∀ body o, step' body (done' o) = done' o)
    (hFinDone : ∀ o, finish' (done' o) = o)
    (hFinRun : ∀ s, finish' (running' s) = outOfFuel')
    (hRaw : ∀ body callees, runRaw' body callees =
      finish' (Nat.repeat (step' body) s1TrustedFuel
        (running' (MirSemantics.initMachineStateWithCallees body [] callees)))) :
    (∀ body r, g (s1TrustedStep body r) = step' body (g r)) ∧
    (∀ body callees, f (s1RunTrustedRaw body callees) = runRaw' body callees) := by
  have hStep : ∀ body r, g (s1TrustedStep body r) = step' body (g r) := by
    intro body r
    cases r with
    | done o =>
      show g (.done o) = step' body (g (.done o))
      rw [hgDone, hStepDone]
    | running s =>
      rw [s1TrustedStep_running_eq, hgRun, hStepRun]
      exact s1StepG_natural _ _ _ _ _ _ _ _ _ _ g f hgRun hgDone hfRet hfUb hfUns body s
  refine ⟨hStep, ?_⟩
  intro body callees
  rw [hRaw]
  have hRep := repeat_natural g (s1TrustedStep body) (step' body) (hStep body)
    s1TrustedFuel (.running (MirSemantics.initMachineStateWithCallees body [] callees))
  rw [hgRun] at hRep
  rw [← hRep]
  unfold s1RunTrustedRaw
  cases Nat.repeat (s1TrustedStep body) s1TrustedFuel
      (.running (MirSemantics.initMachineStateWithCallees body [] callees)) with
  | done o => show f o = finish' (g (.done o)); rw [hgDone, hFinDone]
  | running s =>
    show f .outOfFuel = finish' (g (.running s))
    rw [hgRun, hFinRun, hfFuel]

end RunnerLock

/-- **Universal `s1Combine` copy-lock (100% constructive, zero `Classical.choice`)**: any foreign
copy `combine'` over an observation type `L` in bijection with `MrS1Obs` commutes with `g`. -/
theorem s1Combine_copy_lock {L : Type} [DecidableEq L] (g : L → MrS1Obs)
    (g' : MrS1Obs → L) (hrt : ∀ o, g' (g o) = o) (uns : L)
    (hu : g uns = .unsupported) (combine' : L → L → L)
    (hc : ∀ a b, combine' a b = if a = b then a else uns) (a b : L) :
    g (combine' a b) = s1Combine (g a) (g b) := by
  rw [hc]
  unfold s1Combine
  rcases Decidable.em (a = b) with h | h
  · subst h; simp only [↓reduceIte]
  · have hne : g a ≠ g b := fun e =>
      h ((hrt a).symm.trans ((congrArg g' e).trans (hrt b)))
    simp only [h, hne, ↓reduceIte, hu]

/-! ## §7c. Fuel & Unsupported Audit: No `.unsupported` Cell Hides Fuel Exhaustion -/

def trustedRawOutcome (tb : Bool) (idx : Nat) : Option S1TrustedOutcome :=
  match s1CaseFixture? idx with
  | none => none
  | some (body, callees) =>
    some (s1RunTrustedRaw body (if tb then callees else callees.map s1EraseRetags))

/-- Constructor tag of a raw Trusted outcome (`3` = fuel exhausted). -/
def s1OutcomeTag : S1TrustedOutcome → Nat
  | .ret _ => 0
  | .ub => 1
  | .unsupported => 2
  | .outOfFuel => 3

theorem mrS1TrustedObserve_eq_raw (tb : Bool) (idx : Nat) :
    mrS1TrustedObserve tb idx =
      (trustedRawOutcome tb idx).elim .unsupported (mrS1TrustedObsOf (s1RetKindOf idx)) := by
  unfold mrS1TrustedObserve trustedRawOutcome
  cases s1CaseFixture? idx <;> rfl

/-- Raw Trusted outcomes of all 3 companion fixtures. -/
def trustedRawCompanionOutcomes : List S1TrustedOutcome :=
  [s1RunTrustedRaw s1Case30InvalidCharMir [],
   s1RunTrustedRaw s1Case35NestedSelectMir [s1ConstFn999],
   s1RunTrustedRaw s1GuardedDropDirectMir [s1GuardedDrop]]

open MiniRustSpec.CrossFrameRefAndPanicMR in
/-- Direct MiniRust raw fuel-budget check: whether `prog` boots and reaches a genuine
`Stop.machineStop` or `Stop.ub` within `fuel` steps on `Mach` (`false`) or `MachTB` (`true`). -/
def mrProgStopsWithinFuel (tb : Bool) (prog : MiniRustSpec.Gen.Program) (fuel : Nat := 120) : Bool :=
  if tb then
    match bootProgramM (M := MiniRustSpec.Interp.TBM)
        ({ implicit_writes := true } : MiniRustSpec.Gen.TreeBorrowsParams) prog with
    | .ok m0 =>
      match runToStopM fuel m0 with
      | .error (.machineStop, _) | .error (.ub _, _) => true
      | _ => false
    | .error _ => false
  else
    match bootProgramM (M := MiniRustSpec.Interp.BM) () prog with
    | .ok m0 =>
      match runToStopM fuel m0 with
      | .error (.machineStop, _) | .error (.ub _, _) => true
      | _ => false
    | .error _ => false

/-- **Fuel & unsupported audit across all three authorities**:
1. ZERO of the 120 canonical Trusted runs or 3 companion runs exhaust `s1TrustedFuel` (tag `3`),
   with non-vacuity witness `1`-step Trusted run on `s1Case0Mir` staying `.running _`;
2. The ONLY in-range Trusted `.unsupported` cells in BOTH modes are the 5 honest boundaries
   `[36, 41, 42, 47, 48]`;
3. EVERY runnable MiniRust program (`mrS1Prog? idx` for all 55 `.threeWay` cases, plus all 4
   companion programs `s1MrProg30InvalidChar`, `s1MrProg35NestedSelect`, `s1MrProgGuardedDropDirect`,
   `s1MrProg52ReadDroppedUb`) stops cleanly in `Stop.machineStop` or `Stop.ub` within `fuel := 120`
   in BOTH modes, with non-vacuity witness `fuel := 1` failing on `s1MrProg0`;
4. No `.threeWay` cell on MiniRust or LeanMiri is `.unsupported`. -/
theorem dual_fuel_and_unsupported_audit (A : S1LmAuthority)
    (hA : lmTableCheckOf A = true) :
    (allTbModes.all fun tb => (List.range mrS1CaseCount).all fun idx =>
      (trustedRawOutcome tb idx).map s1OutcomeTag != some 3) = true ∧
    (match Nat.repeat (s1TrustedStep s1Case0Mir) 1
        (.running (Trusted.Rustc.V2026_06_01.MirSemantics.initMachineStateWithCallees
          s1Case0Mir [] [])) with
      | .done _ => false
      | .running _ => true) = true ∧
    (trustedRawCompanionOutcomes.all fun o =>
      s1OutcomeTag o != 3 && s1OutcomeTag o != 2) = true ∧
    (allTbModes.all fun tb =>
      ((List.range mrS1CaseCount).filter fun idx =>
        (trustedRawOutcome tb idx).map s1OutcomeTag == some 2) == [36, 41, 42, 47, 48]) = true ∧
    (allTbModes.all fun tb => (List.range mrS1CaseCount).all fun idx =>
      match mrS1Prog? idx with
      | some prog => mrProgStopsWithinFuel tb prog
      | none => s1ClassOf idx == .honestUnsupported) = true ∧
    (allTbModes.all fun tb =>
      mrProgStopsWithinFuel tb s1MrProg30InvalidChar &&
      mrProgStopsWithinFuel tb s1MrProg35NestedSelect &&
      mrProgStopsWithinFuel tb s1MrProgGuardedDropDirect &&
      mrProgStopsWithinFuel tb s1MrProg52ReadDroppedUb) = true ∧
    mrProgStopsWithinFuel false s1MrProg0 1 = false ∧
    (∀ tb idx, idx < mrS1CaseCount → s1ClassOf idx = .threeWay →
      mrVerdict tb idx ≠ some .unsupported ∧ A.verdict tb idx ≠ some .unsupported) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro tb idx hi hCls
  rw [mrVerdict_cell tb idx hi, lmTableCheckOf_sound A hA tb idx hi]
  revert hCls; revert hi; revert idx
  cases tb <;> decide +kernel

/-! ## §8. Non-Vacuity of the LeanMiri Hypotheses (Root-Side Witness) -/

/-- Root-side authority satisfying `lmTableCheckOf` and `S1LmFailClosed`, built from the REAL
Trusted observer `mrS1TrustedObserve`. It solely witnesses non-vacuity of the capstone's hypotheses;
the semantic LeanMiri closure lives in Episode 2's cross-root bridge over `lmS1Observe`. -/
def rootBackedLmAuthority : S1LmAuthority where
  Obs := MrS1Obs
  observe := mrS1TrustedObserve
  toVerdict := s1VerdictOf

theorem rootBackedLmAuthority_tableCheck :
    lmTableCheckOf rootBackedLmAuthority = true := by
  have hcell : ∀ tb idx, idx < mrS1CaseCount →
      rootBackedLmAuthority.verdict tb idx = cellOf (trustedTable tb) idx :=
    fun tb idx hi => trustedVerdict_cell tb idx hi
  unfold lmTableCheckOf
  apply List.all_eq_true.mpr
  intro tb _
  apply List.all_eq_true.mpr
  intro idx hmem
  have hi := List.mem_range.mp hmem
  rw [hcell tb idx hi]
  revert hi; revert idx
  cases tb <;> decide +kernel

theorem rootBackedLmAuthority_failClosed :
    S1LmFailClosed rootBackedLmAuthority :=
  fun tb idx h => trustedVerdict_out_of_range tb idx h

theorem rootBacked_observer_level (tb : Bool) (idx : Nat) :
    type_of% (observer_level_exact_all_nat rootBackedLmAuthority
      rootBackedLmAuthority_tableCheck rootBackedLmAuthority_failClosed
      (fun o => o) (fun _ => rfl) tb idx) :=
  observer_level_exact_all_nat rootBackedLmAuthority
    rootBackedLmAuthority_tableCheck rootBackedLmAuthority_failClosed
    (fun o => o) (fun _ => rfl) tb idx

/-! ## §9. Capstones (100% Constructive, `[propext, Quot.sound]` Only) -/

/-- **Episode 1 dual-authority capstone (100% constructive, `[propext, Quot.sound]` only)**:
packages the constructive `CodecLaws`, all 5 genuine `DualCorrespondenceBundle` witnesses
(unified + `D1`–`D4`) with non-vacuous `ModeSensitivityWitness` on Case `51`, exact 120-cell
3-way classification, all-`Nat` raw-observer parity, explicit 60/60-case × 2-mode dual closures
across all 4 domains (`D1` `0..23`, `D2` `24..30`, `D3` `31..48`, `D4` `49..59`), fuel &
unsupported audit, MiniRust driver identities & `verus#3633` termination contrast, Episode 2
verbatim copy locks (`s1Runner_copy_lock`, `s1Combine_copy_lock`), and MiniRust's constructive
Episode 1 capstones (including all 15/15 `Stage1ExtraIntrinsic` coverage and universal
`D2`/`D3`/`D4` laws). -/
theorem ep1_stage1_extra_intrinsics_dual_authority_capstone
    (A : S1LmAuthority) (hA : lmTableCheckOf A = true) (hFC : S1LmFailClosed A) :
    type_of% s1Codec_tight ∧
    type_of% s1ValidRep_iff_decode_isSome ∧
    type_of% s1Codec_rejects_malformed ∧
    type_of% (threeWayNormalAgreement A hA) ∧
    type_of% (crossAuthorityFaultEquiv A hA) ∧
    type_of% (exactBehaviorEq_both A hA) ∧
    type_of% (projectPositive A hA) ∧
    type_of% (projectFault A hA) ∧
    type_of% (modeSensitivity_present A hA) ∧
    type_of% (bundle_gate_honestUnsupported A hA) ∧
    type_of% (unified_bundle_witness_kinds A hA) ∧
    (∀ d : S1Domain, type_of% (domain_bundle_claims d A hA)) ∧
    type_of% (dual_exact_three_way_classification A hA) ∧
    type_of% (dual_no_specPanic_all_cells A hA) ∧
    type_of% (dual_fail_closed_out_of_range A hFC) ∧
    type_of% (observer_level_exact_all_nat A hA hFC) ∧
    type_of% (dual_mode_sensitivity_exact A hA) ∧
    type_of% (dual_threeWayCompare_total_order_and_repeatability A hA) ∧
    type_of% (dual_d3_runtime_mode_and_layout_closure A hA) ∧
    type_of% (dual_all_15_stage1_extra_intrinsics_covered A hA) ∧
    type_of% (dual_d1_arith_closure A hA) ∧
    type_of% (dual_d4_rawPtr_drop_inertia_and_slice_closure A hA) ∧
    type_of% dual_d4_machine_termination_contrast ∧
    type_of% (dual_fuel_and_unsupported_audit A hA) ∧
    type_of% @s1Runner_copy_lock ∧
    type_of% @s1Combine_copy_lock ∧
    type_of% ep1_minirust_stage1_extra_intrinsics_capstone ∧
    type_of% ep1_minirust_stage1_extra_intrinsics_constructive_universal_capstone :=
  ⟨s1Codec_tight, s1ValidRep_iff_decode_isSome, s1Codec_rejects_malformed,
   threeWayNormalAgreement A hA, crossAuthorityFaultEquiv A hA, exactBehaviorEq_both A hA,
   projectPositive A hA, projectFault A hA, modeSensitivity_present A hA,
   bundle_gate_honestUnsupported A hA, unified_bundle_witness_kinds A hA,
   fun d => domain_bundle_claims d A hA,
   dual_exact_three_way_classification A hA, dual_no_specPanic_all_cells A hA,
   dual_fail_closed_out_of_range A hFC, observer_level_exact_all_nat A hA hFC,
   dual_mode_sensitivity_exact A hA,
   dual_threeWayCompare_total_order_and_repeatability A hA,
   dual_d3_runtime_mode_and_layout_closure A hA,
   dual_all_15_stage1_extra_intrinsics_covered A hA,
   dual_d1_arith_closure A hA,
   dual_d4_rawPtr_drop_inertia_and_slice_closure A hA,
   dual_d4_machine_termination_contrast, dual_fuel_and_unsupported_audit A hA,
   @s1Runner_copy_lock, @s1Combine_copy_lock,
   ep1_minirust_stage1_extra_intrinsics_capstone,
   ep1_minirust_stage1_extra_intrinsics_constructive_universal_capstone⟩

/-- Root-backed non-vacuous instantiation of the Episode 1 dual-authority capstone. -/
theorem ep1_stage1_extra_intrinsics_dual_authority_capstone_nonvacuous :
    type_of% (ep1_stage1_extra_intrinsics_dual_authority_capstone
      rootBackedLmAuthority rootBackedLmAuthority_tableCheck rootBackedLmAuthority_failClosed) :=
  ep1_stage1_extra_intrinsics_dual_authority_capstone
    rootBackedLmAuthority rootBackedLmAuthority_tableCheck rootBackedLmAuthority_failClosed

/-! ## §10. Strict Import-Isolation, 100% Constructive Purity, Reachability & Independence Audit -/

section AxiomAudit
open Lean Elab Command

run_cmd do
  let env ← getEnv
  -- 1. Strict direct-import boundary.
  for imp in env.header.imports do
    unless imp.module == `Init ||
        imp.module == `Anneal.DualCorrespondenceBundle ||
        imp.module == `Anneal.Mir.DropBinderAndSubtypeBundle ||
        imp.module == `MiniRustSpec.Stage1ExtraIntrinsicsMR do
      throwError "import-isolation violation: unexpected direct import {imp.module}"
  -- 2. Zero `Miri.*` / `LeanMiriSpec.*` modules (even transitively).
  for modName in env.header.moduleNames do
    if (`Miri).isPrefixOf modName || (`LeanMiriSpec).isPrefixOf modName then
      throwError "import-isolation violation: {modName} must not be imported"
  -- 3. 100% constructive `[propext, Quot.sound]` purity across EVERY declaration in this module!
  let ns := `Anneal.Mir.Stage1ExtraIntrinsicsDualSpec
  let mut exhaustiveChoiceFree : Nat := 0
  let mut theorems : Nat := 0
  let mut badChoice : Array Lean.Name := #[]
  for (c, info) in env.constants.map₂.toList do
    if ns.isPrefixOf c then
      for a in ← liftCoreM <| Lean.collectAxioms c do
        if a == ``sorryAx then throwError "{c} depends on sorryAx"
        if a == ``Lean.ofReduceBool || a == ``Lean.trustCompiler then
          throwError "{c} depends on forbidden axiom {a}"
        unless a == ``propext || a == ``Quot.sound do
          badChoice := badChoice.push c
      exhaustiveChoiceFree := exhaustiveChoiceFree + 1
      if !c.isInternal then
        if let .thmInfo _ := info then
          theorems := theorems + 1
  if !badChoice.isEmpty then
    throwError "exhaustive constructive audit failure (non-constructive decls): {badChoice}"
  if exhaustiveChoiceFree < 150 then
    throwError "exhaustive constructive audit vacuous: only {exhaustiveChoiceFree} decls checked"
  if theorems < 35 then
    throwError "axiom audit vacuous: only {theorems} theorems seen"
  -- Auditor self-tests: Classical.em, sorryAx, and Lean.ofReduceBool are caught.
  if (← liftCoreM <| Lean.collectAxioms ``Classical.em).all
      (fun a => a == ``propext || a == ``Quot.sound) then
    throwError "constructive audit self-test failed: Classical.em not caught"
  if (← liftCoreM <| Lean.collectAxioms ``sorryAx).all
      (fun a => a == ``propext || a == ``Quot.sound || a == ``Classical.choice) then
    throwError "axiom audit self-test failed: sorryAx not caught"
  if (← liftCoreM <| Lean.collectAxioms ``Lean.ofReduceBool).all
      (fun a => a == ``propext || a == ``Quot.sound || a == ``Classical.choice) then
    throwError "axiom audit self-test failed: Lean.ofReduceBool not caught"
  -- 4. Zero shadow evaluators: bundleOf, domainBundleOf, and capstone reach REAL interpreters.
  let reachFrom (root : Lean.Name) : NameSet := Id.run do
    let mut seen : NameSet := {}
    let mut todo : Array Lean.Name := #[root]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      if let some ci := env.find? n then
        for d in ci.getUsedConstantsAsSet do
          if !seen.contains d then todo := todo.push d
    return seen
  let reqs : List (Lean.Name × List Lean.Name) :=
    [ (ns ++ `bundleOf,
        [ `Anneal.DualCorrespondenceBundle.DualCorrespondenceBundle,
          `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn,
          `MiniRustSpec.Stage1ExtraIntrinsicsMR.mrS1TrustedObserve,
          `MiniRustSpec.Stage1ExtraIntrinsicsMR.mrS1Observe,
          `MiniRustSpec.Interp.stepM,
          `MiniRustSpec.Interp.evalUnOpM,
          `MiniRustSpec.Interp.checkPtrM ]),
      (ns ++ `domainBundleOf,
        [ `Anneal.DualCorrespondenceBundle.DualCorrespondenceBundle,
          `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn,
          `MiniRustSpec.Stage1ExtraIntrinsicsMR.mrS1Observe,
          `MiniRustSpec.Interp.stepM ]),
      (ns ++ `s1Runner_copy_lock,
        [ `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn,
          `MiniRustSpec.Stage1ExtraIntrinsicsMR.s1TrustedStep,
          `MiniRustSpec.Stage1ExtraIntrinsicsMR.s1RunTrustedRaw,
          `MiniRustSpec.Stage1ExtraIntrinsicsMR.s1TrustedFuel ]),
      (ns ++ `dual_fuel_and_unsupported_audit,
        [ `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn,
          `MiniRustSpec.Stage1ExtraIntrinsicsMR.s1RunTrustedRaw,
          `MiniRustSpec.Stage1ExtraIntrinsicsMR.mrS1Prog?,
          `MiniRustSpec.CrossFrameRefAndPanicMR.bootProgramM,
          `MiniRustSpec.CrossFrameRefAndPanicMR.runToStopM ]),
      (ns ++ `ep1_stage1_extra_intrinsics_dual_authority_capstone,
        [ `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn,
          `MiniRustSpec.Interp.stepM,
          `MiniRustSpec.Interp.evalUnOpM,
          `MiniRustSpec.Interp.checkPtrM,
          ns ++ `dual_d1_arith_closure,
          ns ++ `dual_threeWayCompare_total_order_and_repeatability,
          ns ++ `dual_d3_runtime_mode_and_layout_closure,
          ns ++ `dual_d4_rawPtr_drop_inertia_and_slice_closure,
          ns ++ `dual_all_15_stage1_extra_intrinsics_covered,
          `MiniRustSpec.Stage1ExtraIntrinsicsMR.ep1_minirust_stage1_extra_intrinsics_capstone,
          `MiniRustSpec.Stage1ExtraIntrinsicsMR.ep1_minirust_stage1_extra_intrinsics_constructive_universal_capstone ]) ]
  for (root, rs) in reqs do
    let seen := reachFrom root
    for r in rs do
      unless seen.contains r do
        throwError "shadow-evaluator audit: {root} does not reach real {r}"
  -- Mutual authority independence (anti-contamination) + self-test.
  if (reachFrom `MiniRustSpec.Stage1ExtraIntrinsicsMR.mrS1TrustedObserve).contains
      `MiniRustSpec.Interp.stepM then
    throwError "authority-independence audit failed: Trusted reaches MiniRust stepM"
  if (reachFrom `MiniRustSpec.Stage1ExtraIntrinsicsMR.mrS1Observe).contains
      `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn then
    throwError "authority-independence audit failed: MiniRust reaches Trusted stepMirFn"
  if (reachFrom (ns ++ `s1Codec)).contains
      `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn then
    throwError "shadow-evaluator self-test failed: s1Codec reaches stepMirFn"

end AxiomAudit

end Anneal.Mir.Stage1ExtraIntrinsicsDualSpec
