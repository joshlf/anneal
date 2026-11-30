-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Core
import Init.NotationExtra
import Init.SimpLemmas
import Init.Data.Nat.Basic
import Init.Data.List.Basic
import Trusted.Rustc.V2026_06_01.MirAst.Types

/-!
# Computable Depth-Bounded `RigidTy` / `Ty` Equality over `V2026_06_01`
(`Anneal.MirTyEqV2026`)

Converges `google/zerocopy#4851` (`Anneal.MirTyEq`) onto the unmodified
`Trusted.Rustc.V2026_06_01.MirAst.Types` syntax (`UintTy`, `IntTy`, `FloatTy`,
`Mutability`, `Safety`, `Layout.CallConv`, `RigidTy`, `Ty`, `List RigidTy`).

`Trusted.Rustc.V2026_06_01` deliberately ships no `DecidableEq` / `BEq`
instances for `RigidTy` (a nested inductive through `List RigidTy`), so
downstream computable evaluators and symbolic executors
(`Anneal.MirSymExec.SymTreeV2026`'s call-cut matching on monomorphized callee
type arguments) need one shared, kernel-reducible, proven-exact comparator:

1. **Primitive & metadata comparators** (`boolBeq`, `natBeq`, `stringBeq`,
   `uintTyBeq`, `intTyBeq`, `floatTyBeq`, `mutabilityBeq`, `safetyBeq`,
   `callConvBeq`), each proven sound, reflexive, and exact (`iff`).
   `stringBeq` is `decide (a = b)` over the kernel-pure `String.decEq`, so no
   `Quot.sound` / `Classical.choice` leaks through `String.toList`.
2. **Constructor tag & view (`rigidTyTag`, `RigidTyView`, `rigidTyView`,
   `rigidTyOfView`)**: direct 21-arm `rigidTyTag` fast-rejects mismatched
   constructors before constructing a view; one explicit 21-arm `rigidTyView`
   (no wildcard arms, hence no `_sparseCasesOn` auxiliaries) exposes each
   `RigidTy` as a constructor tag, its non-recursive payload, an optional
   recursive child, and a list of recursive children, proven injective in
   `O(21)` via left inverse `rigidTyOfView` (`rigidTyView_inj`). Every
   comparator below is defined once, generically, over tags and views.
3. **Exact structural depth (`rigidTyDepth`, `rigidTyListDepth`)**
   via pure `@Acc.rec` over the immediate-subterm relation `RigidTySub` with
   transparent `abbrev` accessibility proofs (`rigidTySubAcc`,
   `rigidTyListSubAcc`): exact at all depths (no depth ceiling, zero
   `._unsafe_rec`, zero `_sparseCasesOn`, zero compiler overrides), and every
   constructor equation reduces by `rfl`.
4. **Depth-bounded equality (`rigidTyBeqAt`, `rigidTyEqExact`, `tyBeqAt`,
   `tyEqExact`, and the `List RigidTy` lifts)**, by `@Nat.rec` on the depth
   bound (zero `._unsafe_rec`):
   - `rigidTyBeqAt fuel a b : Bool` fails closed to `false` when `fuel` is
     exhausted; a `true` result is unconditionally sound
     (`rigidTyBeqAt_true_sound`), symmetric (`rigidTyBeqAt_symm`), and exact
     whenever `rigidTyDepth a ≤ fuel` (`rigidTyBeqAt_iff_of_depth`) or
     `rigidTyDepth b ≤ fuel` (`rigidTyBeqAt_iff_of_depth_right`).
   - `rigidTyEqExact fuel a b : Option Bool` returns `none` only when `fuel`
     is exhausted below two structurally matching constructors, `some r` only
     when `r = true ↔ a = b` holds unconditionally (`rigidTyEqExact_sound`),
     is symmetric (`rigidTyEqExact_symm`), and returns `some _` whenever
     `rigidTyDepth a ≤ fuel`, `rigidTyDepth b ≤ fuel`, or
     `rigidTyDepth a ≤ fuel + 1` (`rigidTyEqExact_complete`,
     `rigidTyEqExact_complete_right`, `rigidTyEqExact_complete_succ`).
   - Tight characterizations and fuel monotonicity: `rigidTyBeqAt fuel a b =
     true ↔ a = b ∧ rigidTyDepth a ≤ fuel` (`rigidTyBeqAt_true_iff`, so its
     conservative `false` means exactly `a ≠ b ∨ fuel < rigidTyDepth a`),
     `rigidTyEqExact fuel a b = some true ↔ a = b ∧ rigidTyDepth a ≤ fuel + 1`
     (`rigidTyEqExact_true_iff`), and answers persist at every larger fuel
     (`rigidTyBeqAt_mono`, `rigidTyEqExact_mono`, with `List RigidTy` / `Ty`
     lifts `rigidTyListBeqAt_true_iff`, `rigidTyListBeqAt_mono`,
     `rigidTyListEqExact_true_iff`, `rigidTyListEqExact_mono`,
     `tyBeqAt_true_iff`, `tyBeqAt_mono`, `tyEqExact_true_iff`,
     `tyEqExact_mono`).
5. **Reflection canaries** (`rfl`) over all 21 `RigidTy` constructors
   (pairwise distinctness), every primitive enum constructor, `Ty`
   `layoutIdx` mismatch, depth exhaustion, and `rigidTyDepth` / `rigidTyFitsAt`
   agreement.

Every declaration is computable and depends on at most `propext`.
-/

namespace Anneal.MirTyEqV2026

open Trusted.Rustc.V2026_06_01.Layout
open Trusted.Rustc.V2026_06_01.MirAst

/-! ## 1. Boolean Plumbing -/

theorem band_true_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => exact h
  | true => rfl

theorem band_true_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => cases h
  | true => exact h

theorem band_true_intro {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by
  subst ha
  subst hb
  rfl

theorem bool_eq_false_of_ne_true {a : Bool} (h : a = true → False) : a = false := by
  cases a with
  | false => rfl
  | true => exact False.elim (h rfl)

/-! ## 2. Primitive and Metadata Comparators -/

/-- Computable equality on `Bool`. -/
def boolBeq : Bool → Bool → Bool
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => true

theorem boolBeq_sound {a b : Bool} (h : boolBeq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem boolBeq_refl (a : Bool) : boolBeq a a = true := by
  cases a <;> rfl

theorem boolBeq_iff {a b : Bool} : boolBeq a b = true ↔ a = b :=
  ⟨boolBeq_sound, fun h => h ▸ boolBeq_refl a⟩

theorem boolBeq_symm (a b : Bool) : boolBeq a b = boolBeq b a := by
  cases a <;> cases b <;> rfl

/-- Computable equality on `Nat` (`Nat.beq`, kernel-accelerated on literals). -/
def natBeq (a b : Nat) : Bool := Nat.beq a b

theorem natBeq_sound {a b : Nat} (h : natBeq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

theorem natBeq_refl : ∀ a : Nat, natBeq a a = true
  | 0 => rfl
  | n + 1 => natBeq_refl n

theorem natBeq_iff {a b : Nat} : natBeq a b = true ↔ a = b :=
  ⟨natBeq_sound, fun h => h ▸ natBeq_refl a⟩

theorem natBeq_symm (a b : Nat) : natBeq a b = natBeq b a := by
  cases h1 : natBeq a b with
  | true => exact (natBeq_iff.mpr (natBeq_sound h1).symm).symm
  | false =>
    exact (bool_eq_false_of_ne_true (fun h2 => by
      rw [natBeq_iff.mpr (natBeq_sound h2).symm] at h1
      cases h1)).symm

/-- Computable equality on `String` (`DefPath`, parameter names, rendered
types, ABI names) through the kernel-pure `String.decEq` (byte-list
comparison; never `String.toList`, whose lemmas depend on `Quot.sound` and
`Classical.choice`). -/
def stringBeq (a b : String) : Bool := decide (a = b)

theorem stringBeq_sound {a b : String} (h : stringBeq a b = true) : a = b :=
  of_decide_eq_true h

theorem stringBeq_refl (a : String) : stringBeq a a = true :=
  decide_eq_true rfl

theorem stringBeq_iff {a b : String} : stringBeq a b = true ↔ a = b :=
  ⟨stringBeq_sound, fun h => h ▸ stringBeq_refl a⟩

theorem stringBeq_symm (a b : String) : stringBeq a b = stringBeq b a := by
  cases h1 : stringBeq a b with
  | true => exact (stringBeq_iff.mpr (stringBeq_sound h1).symm).symm
  | false =>
    exact (bool_eq_false_of_ne_true (fun h2 => by
      rw [stringBeq_iff.mpr (stringBeq_sound h2).symm] at h1
      cases h1)).symm

/-- Constructor index of `UintTy`. -/
def uintTyTag : UintTy → Nat
  | .u8 => 0
  | .u16 => 1
  | .u32 => 2
  | .u64 => 3
  | .u128 => 4
  | .usize => 5

/-- Computable equality on `UintTy`. -/
def uintTyBeq (a b : UintTy) : Bool := Nat.beq (uintTyTag a) (uintTyTag b)

theorem uintTyBeq_sound {a b : UintTy} (h : uintTyBeq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem uintTyBeq_refl (a : UintTy) : uintTyBeq a a = true := by
  cases a <;> rfl

theorem uintTyBeq_iff {a b : UintTy} : uintTyBeq a b = true ↔ a = b :=
  ⟨uintTyBeq_sound, fun h => h ▸ uintTyBeq_refl a⟩

theorem uintTyBeq_symm (a b : UintTy) : uintTyBeq a b = uintTyBeq b a :=
  natBeq_symm (uintTyTag a) (uintTyTag b)

/-- Constructor index of `IntTy`. -/
def intTyTag : IntTy → Nat
  | .i8 => 0
  | .i16 => 1
  | .i32 => 2
  | .i64 => 3
  | .i128 => 4
  | .isize => 5

/-- Computable equality on `IntTy`. -/
def intTyBeq (a b : IntTy) : Bool := Nat.beq (intTyTag a) (intTyTag b)

theorem intTyBeq_sound {a b : IntTy} (h : intTyBeq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem intTyBeq_refl (a : IntTy) : intTyBeq a a = true := by
  cases a <;> rfl

theorem intTyBeq_iff {a b : IntTy} : intTyBeq a b = true ↔ a = b :=
  ⟨intTyBeq_sound, fun h => h ▸ intTyBeq_refl a⟩

theorem intTyBeq_symm (a b : IntTy) : intTyBeq a b = intTyBeq b a :=
  natBeq_symm (intTyTag a) (intTyTag b)

/-- Constructor index of `FloatTy`. -/
def floatTyTag : FloatTy → Nat
  | .f16 => 0
  | .f32 => 1
  | .f64 => 2
  | .f128 => 3

/-- Computable equality on `FloatTy`. -/
def floatTyBeq (a b : FloatTy) : Bool := Nat.beq (floatTyTag a) (floatTyTag b)

theorem floatTyBeq_sound {a b : FloatTy} (h : floatTyBeq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem floatTyBeq_refl (a : FloatTy) : floatTyBeq a a = true := by
  cases a <;> rfl

theorem floatTyBeq_iff {a b : FloatTy} : floatTyBeq a b = true ↔ a = b :=
  ⟨floatTyBeq_sound, fun h => h ▸ floatTyBeq_refl a⟩

theorem floatTyBeq_symm (a b : FloatTy) : floatTyBeq a b = floatTyBeq b a :=
  natBeq_symm (floatTyTag a) (floatTyTag b)

/-- Computable equality on `Mutability`. -/
def mutabilityBeq : Mutability → Mutability → Bool
  | .not, .not => true
  | .not, .mut => false
  | .mut, .not => false
  | .mut, .mut => true

theorem mutabilityBeq_sound {a b : Mutability} (h : mutabilityBeq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem mutabilityBeq_refl (a : Mutability) : mutabilityBeq a a = true := by
  cases a <;> rfl

theorem mutabilityBeq_iff {a b : Mutability} : mutabilityBeq a b = true ↔ a = b :=
  ⟨mutabilityBeq_sound, fun h => h ▸ mutabilityBeq_refl a⟩

theorem mutabilityBeq_symm (a b : Mutability) : mutabilityBeq a b = mutabilityBeq b a := by
  cases a <;> cases b <;> rfl

/-- Computable equality on `Safety`. -/
def safetyBeq : Safety → Safety → Bool
  | .safe, .safe => true
  | .safe, .unsafe_ => false
  | .unsafe_, .safe => false
  | .unsafe_, .unsafe_ => true

theorem safetyBeq_sound {a b : Safety} (h : safetyBeq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem safetyBeq_refl (a : Safety) : safetyBeq a a = true := by
  cases a <;> rfl

theorem safetyBeq_iff {a b : Safety} : safetyBeq a b = true ↔ a = b :=
  ⟨safetyBeq_sound, fun h => h ▸ safetyBeq_refl a⟩

theorem safetyBeq_symm (a b : Safety) : safetyBeq a b = safetyBeq b a := by
  cases a <;> cases b <;> rfl

/-- Computable equality on `Layout.CallConv` (all 16 constructor pairs
explicit; `.other` names compared with `stringBeq`). -/
def callConvBeq : CallConv → CallConv → Bool
  | .rust, .rust => true
  | .rust, .c => false
  | .rust, .rustIntrinsic => false
  | .rust, .other _ => false
  | .c, .rust => false
  | .c, .c => true
  | .c, .rustIntrinsic => false
  | .c, .other _ => false
  | .rustIntrinsic, .rust => false
  | .rustIntrinsic, .c => false
  | .rustIntrinsic, .rustIntrinsic => true
  | .rustIntrinsic, .other _ => false
  | .other _, .rust => false
  | .other _, .c => false
  | .other _, .rustIntrinsic => false
  | .other n, .other m => stringBeq n m

theorem callConvBeq_sound {a b : CallConv} (h : callConvBeq a b = true) : a = b := by
  cases a <;> cases b <;> first
    | rfl
    | cases h
    | exact congrArg CallConv.other (stringBeq_sound h)

theorem callConvBeq_refl (a : CallConv) : callConvBeq a a = true := by
  cases a with
  | rust => rfl
  | c => rfl
  | rustIntrinsic => rfl
  | other n => exact stringBeq_refl n

theorem callConvBeq_iff {a b : CallConv} : callConvBeq a b = true ↔ a = b :=
  ⟨callConvBeq_sound, fun h => h ▸ callConvBeq_refl a⟩

theorem callConvBeq_symm (a b : CallConv) : callConvBeq a b = callConvBeq b a := by
  cases a <;> cases b <;> first | rfl | exact stringBeq_symm _ _

/-! ## 3. Constructor View -/

/-- Flat view of one `RigidTy` constructor: its index `tag`, every
non-recursive payload field (unused fields hold fixed defaults), at most one
recursive `child`, and a list of recursive children `kids`. -/
structure RigidTyView : Type where
  /-- Constructor index (`0`..`20`, in declaration order). -/
  tag : Nat
  /-- `param` index / `array` length. -/
  num : Nat
  /-- `param` name / `DefPath` / rendered type. -/
  str : String
  /-- `int` width. -/
  intW : IntTy
  /-- `uint` width. -/
  uintW : UintTy
  /-- `float` width. -/
  floatW : FloatTy
  /-- `ref` / `rawPtr` mutability. -/
  mutbl : Mutability
  /-- `fnPtr` safety. -/
  safety : Safety
  /-- `fnPtr` ABI. -/
  abi : CallConv
  /-- `array` / `slice` element, `ref` / `rawPtr` pointee, `fnPtr` output. -/
  child : Option RigidTy
  /-- `alias` / `adt` / `fnDef` arguments, `tuple` fields, `fnPtr` inputs,
  `closure` upvars. -/
  kids : List RigidTy

/-- View with every payload at its default. -/
def rigidTyViewLeaf (tag : Nat) : RigidTyView :=
  { tag := tag, num := 0, str := "", intW := .i8, uintW := .u8, floatW := .f16
    mutbl := .not, safety := .safe, abi := .rust, child := none, kids := [] }

/-- The constructor view of a `RigidTy` (one explicit arm per constructor). -/
def rigidTyView : RigidTy → RigidTyView
  | .param idx name => { rigidTyViewLeaf 0 with num := idx, str := name }
  | .alias defPath args => { rigidTyViewLeaf 1 with str := defPath, kids := args }
  | .bool => rigidTyViewLeaf 2
  | .char => rigidTyViewLeaf 3
  | .int w => { rigidTyViewLeaf 4 with intW := w }
  | .uint w => { rigidTyViewLeaf 5 with uintW := w }
  | .float w => { rigidTyViewLeaf 6 with floatW := w }
  | .never => rigidTyViewLeaf 7
  | .str => rigidTyViewLeaf 8
  | .tuple fields => { rigidTyViewLeaf 9 with kids := fields }
  | .array elem len => { rigidTyViewLeaf 10 with num := len, child := some elem }
  | .slice elem => { rigidTyViewLeaf 11 with child := some elem }
  | .ref m pointee => { rigidTyViewLeaf 12 with mutbl := m, child := some pointee }
  | .rawPtr m pointee => { rigidTyViewLeaf 13 with mutbl := m, child := some pointee }
  | .adt defPath args => { rigidTyViewLeaf 14 with str := defPath, kids := args }
  | .fnDef defPath args => { rigidTyViewLeaf 15 with str := defPath, kids := args }
  | .fnPtr inputs output safety abi =>
    { rigidTyViewLeaf 16 with
      safety := safety, abi := abi, child := some output, kids := inputs }
  | .closure defPath upvars => { rigidTyViewLeaf 17 with str := defPath, kids := upvars }
  | .dynamic traitPath => { rigidTyViewLeaf 18 with str := traitPath }
  | .foreign defPath => { rigidTyViewLeaf 19 with str := defPath }
  | .other rendered => { rigidTyViewLeaf 20 with str := rendered }

/-- Constructor index of a `RigidTy` (`0`..`20`), matched directly with one
explicit arm per constructor (avoids constructing `RigidTyView` on tag
mismatches). -/
def rigidTyTag : RigidTy → Nat
  | .param _ _ => 0
  | .alias _ _ => 1
  | .bool => 2
  | .char => 3
  | .int _ => 4
  | .uint _ => 5
  | .float _ => 6
  | .never => 7
  | .str => 8
  | .tuple _ => 9
  | .array _ _ => 10
  | .slice _ => 11
  | .ref _ _ => 12
  | .rawPtr _ _ => 13
  | .adt _ _ => 14
  | .fnDef _ _ => 15
  | .fnPtr _ _ _ _ => 16
  | .closure _ _ => 17
  | .dynamic _ => 18
  | .foreign _ => 19
  | .other _ => 20

theorem rigidTyView_tag (a : RigidTy) : (rigidTyView a).tag = rigidTyTag a := by
  cases a <;> rfl

/-- Left inverse of `rigidTyView`: reconstructs the `RigidTy` from its view
(`O(21)` injectivity proof instead of `21 × 21` pairwise case analysis). -/
def rigidTyOfView (v : RigidTyView) : Option RigidTy :=
  match v.tag with
  | 0 => some (.param v.num v.str)
  | 1 => some (.alias v.str v.kids)
  | 2 => some .bool
  | 3 => some .char
  | 4 => some (.int v.intW)
  | 5 => some (.uint v.uintW)
  | 6 => some (.float v.floatW)
  | 7 => some .never
  | 8 => some .str
  | 9 => some (.tuple v.kids)
  | 10 => match v.child with | some e => some (.array e v.num) | none => none
  | 11 => match v.child with | some e => some (.slice e) | none => none
  | 12 => match v.child with | some t => some (.ref v.mutbl t) | none => none
  | 13 => match v.child with | some t => some (.rawPtr v.mutbl t) | none => none
  | 14 => some (.adt v.str v.kids)
  | 15 => some (.fnDef v.str v.kids)
  | 16 => match v.child with | some o => some (.fnPtr v.kids o v.safety v.abi) | none => none
  | 17 => some (.closure v.str v.kids)
  | 18 => some (.dynamic v.str)
  | 19 => some (.foreign v.str)
  | 20 => some (.other v.str)
  | _ => none

theorem rigidTyOfView_view (a : RigidTy) : rigidTyOfView (rigidTyView a) = some a := by
  cases a <;> rfl

/-- The view determines the type: `rigidTyView` is injective across all 21
constructors (proved in `O(21)` via `rigidTyOfView_view`). -/
theorem rigidTyView_inj {a b : RigidTy} (h : rigidTyView a = rigidTyView b) : a = b := by
  have hInv : rigidTyOfView (rigidTyView a) = rigidTyOfView (rigidTyView b) :=
    congrArg rigidTyOfView h
  rw [rigidTyOfView_view a, rigidTyOfView_view b] at hInv
  injection hInv

/-- Equality of every non-recursive view field (tag and payload). -/
def rigidTyViewScalarsBeq (va vb : RigidTyView) : Bool :=
  Nat.beq va.tag vb.tag && (Nat.beq va.num vb.num && (stringBeq va.str vb.str &&
    (intTyBeq va.intW vb.intW && (uintTyBeq va.uintW vb.uintW &&
      (floatTyBeq va.floatW vb.floatW && (mutabilityBeq va.mutbl vb.mutbl &&
        (safetyBeq va.safety vb.safety && callConvBeq va.abi vb.abi)))))))

theorem rigidTyViewScalarsBeq_refl (va : RigidTyView) : rigidTyViewScalarsBeq va va = true :=
  band_true_intro (natBeq_refl va.tag) (band_true_intro (natBeq_refl va.num)
    (band_true_intro (stringBeq_refl va.str) (band_true_intro (intTyBeq_refl va.intW)
      (band_true_intro (uintTyBeq_refl va.uintW) (band_true_intro (floatTyBeq_refl va.floatW)
        (band_true_intro (mutabilityBeq_refl va.mutbl)
          (band_true_intro (safetyBeq_refl va.safety) (callConvBeq_refl va.abi))))))))

theorem rigidTyViewScalarsBeq_symm (va vb : RigidTyView) :
    rigidTyViewScalarsBeq va vb = rigidTyViewScalarsBeq vb va := by
  unfold rigidTyViewScalarsBeq
  rw [show Nat.beq va.tag vb.tag = Nat.beq vb.tag va.tag from natBeq_symm va.tag vb.tag,
    show Nat.beq va.num vb.num = Nat.beq vb.num va.num from natBeq_symm va.num vb.num,
    stringBeq_symm va.str vb.str,
    intTyBeq_symm va.intW vb.intW,
    uintTyBeq_symm va.uintW vb.uintW,
    floatTyBeq_symm va.floatW vb.floatW,
    mutabilityBeq_symm va.mutbl vb.mutbl,
    safetyBeq_symm va.safety vb.safety,
    callConvBeq_symm va.abi vb.abi]

/-- Views with equal scalars, child, and children are equal. -/
theorem rigidTyView_eq_of_scalars {va vb : RigidTyView}
    (hS : rigidTyViewScalarsBeq va vb = true) (hC : va.child = vb.child)
    (hK : va.kids = vb.kids) : va = vb := by
  cases va with
  | mk t1 n1 s1 i1 u1 f1 m1 sf1 ab1 c1 k1 =>
    cases vb with
    | mk t2 n2 s2 i2 u2 f2 m2 sf2 ab2 c2 k2 =>
      have h1 := natBeq_sound (band_true_left hS)
      have r1 := band_true_right hS
      have h2 := natBeq_sound (band_true_left r1)
      have r2 := band_true_right r1
      have h3 := stringBeq_sound (band_true_left r2)
      have r3 := band_true_right r2
      have h4 := intTyBeq_sound (band_true_left r3)
      have r4 := band_true_right r3
      have h5 := uintTyBeq_sound (band_true_left r4)
      have r5 := band_true_right r4
      have h6 := floatTyBeq_sound (band_true_left r5)
      have r6 := band_true_right r5
      have h7 := mutabilityBeq_sound (band_true_left r6)
      have r7 := band_true_right r6
      have h8 := safetyBeq_sound (band_true_left r7)
      have h9 := callConvBeq_sound (band_true_right r7)
      dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 hC hK
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; subst h8
      subst h9; subst hC; subst hK
      rfl

/-! ## 4. Nesting Depth -/

/-- Larger of two `Nat`s (`Nat.ble`-based; no `Nat.max` lemma dependencies). -/
def natMax (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => b
  | false => a

theorem natMax_le_left {a b c : Nat} (h : natMax a b ≤ c) : a ≤ c := by
  unfold natMax at h
  cases hLe : Nat.ble a b with
  | true =>
    rw [hLe] at h
    exact Nat.le_trans (Nat.le_of_ble_eq_true hLe) h
  | false =>
    rw [hLe] at h
    exact h

theorem natMax_le_right {a b c : Nat} (h : natMax a b ≤ c) : b ≤ c := by
  unfold natMax at h
  cases hLe : Nat.ble a b with
  | true =>
    rw [hLe] at h
    exact h
  | false =>
    rw [hLe] at h
    have hLt : b < a := Nat.lt_of_not_le (fun hab => by
      have hT : Nat.ble a b = true := Nat.ble_eq_true_of_le hab
      rw [hT] at hLe
      cases hLe)
    exact Nat.le_trans (Nat.le_of_lt hLt) h

theorem le_natMax_left (a b : Nat) : a ≤ natMax a b := by
  unfold natMax
  cases hLe : Nat.ble a b with
  | true => exact Nat.le_of_ble_eq_true hLe
  | false => exact Nat.le_refl a

theorem le_natMax_right (a b : Nat) : b ≤ natMax a b := by
  unfold natMax
  cases hLe : Nat.ble a b with
  | true => exact Nat.le_refl b
  | false =>
    exact Nat.le_of_lt (Nat.lt_of_not_le (fun hab => by
      have hT : Nat.ble a b = true := Nat.ble_eq_true_of_le hab
      rw [hT] at hLe
      cases hLe))

/-! `Trusted.Rustc.V2026_06_01.MirAst.RigidTy` is a nested inductive (through
`List RigidTy`). Equation-compiler mutual recursion over it emits `._unsafe_rec`
auxiliaries, and the code generator does not support `RigidTy.rec` directly on
`Type`-valued motives. Instead, we define the direct immediate-subterm relation
`RigidTySub` on `Sum RigidTy (List RigidTy)`, prove accessibility in `Prop` via
transparent `abbrev`s (`rigidTySubAcc` / `rigidTyListSubAcc` using `RigidTy.rec`
/ `RigidTy.rec_1` — erased by the compiler, yet definitionally reducible in the
kernel!), and eliminate with `@Acc.rec` (natively compiled to O(size) recursion).
Result: **zero** compiler overrides, **zero** `._unsafe_rec`, **zero**
`_sparseCasesOn`, 100% computable, **zero** axioms, exact at ALL
depths (no bounded-search cutoff), and every constructor equation holds by `rfl`. -/

/-- Direct immediate subterm relation on `RigidTy ⊕ List RigidTy`. -/
inductive RigidTySub : Sum RigidTy (List RigidTy) → Sum RigidTy (List RigidTy) → Prop where
  | aliasArgs (p : DefPath) (args : List RigidTy) : RigidTySub (.inr args) (.inl (.alias p args))
  | tupleFields (fs : List RigidTy) : RigidTySub (.inr fs) (.inl (.tuple fs))
  | arrayElem (e : RigidTy) (n : Nat) : RigidTySub (.inl e) (.inl (.array e n))
  | sliceElem (e : RigidTy) : RigidTySub (.inl e) (.inl (.slice e))
  | refPointee (m : Mutability) (t : RigidTy) : RigidTySub (.inl t) (.inl (.ref m t))
  | rawPtrPointee (m : Mutability) (t : RigidTy) : RigidTySub (.inl t) (.inl (.rawPtr m t))
  | adtArgs (p : DefPath) (args : List RigidTy) : RigidTySub (.inr args) (.inl (.adt p args))
  | fnDefArgs (p : DefPath) (args : List RigidTy) : RigidTySub (.inr args) (.inl (.fnDef p args))
  | fnPtrInputs (ins : List RigidTy) (out : RigidTy) (sf : Safety) (abi : CallConv) :
      RigidTySub (.inr ins) (.inl (.fnPtr ins out sf abi))
  | fnPtrOutput (ins : List RigidTy) (out : RigidTy) (sf : Safety) (abi : CallConv) :
      RigidTySub (.inl out) (.inl (.fnPtr ins out sf abi))
  | closureUpvars (p : DefPath) (us : List RigidTy) : RigidTySub (.inr us) (.inl (.closure p us))
  | consHead (a : RigidTy) (as : List RigidTy) : RigidTySub (.inl a) (.inr (a :: as))
  | consTail (a : RigidTy) (as : List RigidTy) : RigidTySub (.inr as) (.inr (a :: as))

/-- Transparent accessibility proof for `RigidTy` under `RigidTySub` (erased by
codegen since `Acc` lives in `Prop`; definitionally reducible in the kernel). -/
abbrev rigidTySubAcc : (a : RigidTy) → Acc RigidTySub (.inl a) :=
  @RigidTy.rec
    (fun a => Acc RigidTySub (.inl a))
    (fun xs => Acc RigidTySub (.inr xs))
    (fun _ _ => Acc.intro _ (fun _ h => nomatch h))
    (fun _ _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (Acc.intro _ (fun _ h => nomatch h))
    (Acc.intro _ (fun _ h => nomatch h))
    (fun _ => Acc.intro _ (fun _ h => nomatch h))
    (fun _ => Acc.intro _ (fun _ h => nomatch h))
    (fun _ => Acc.intro _ (fun _ h => nomatch h))
    (Acc.intro _ (fun _ h => nomatch h))
    (Acc.intro _ (fun _ h => nomatch h))
    (fun _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (fun _ _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (fun _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (fun _ _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (fun _ _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (fun _ _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (fun _ _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (fun _ _ _ _ ihIns ihOut => Acc.intro _ (fun _ h => by
      cases h with
      | fnPtrInputs => exact ihIns
      | fnPtrOutput => exact ihOut))
    (fun _ _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (fun _ => Acc.intro _ (fun _ h => nomatch h))
    (fun _ => Acc.intro _ (fun _ h => nomatch h))
    (fun _ => Acc.intro _ (fun _ h => nomatch h))
    (Acc.intro _ (fun _ h => nomatch h))
    (fun _ _ ihH ihT => Acc.intro _ (fun _ h => by
      cases h with
      | consHead => exact ihH
      | consTail => exact ihT))

/-- Transparent accessibility proof for `List RigidTy` under `RigidTySub`. -/
abbrev rigidTyListSubAcc : (xs : List RigidTy) → Acc RigidTySub (.inr xs) :=
  @RigidTy.rec_1
    (fun a => Acc RigidTySub (.inl a))
    (fun xs => Acc RigidTySub (.inr xs))
    (fun _ _ => Acc.intro _ (fun _ h => nomatch h))
    (fun _ _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (Acc.intro _ (fun _ h => nomatch h))
    (Acc.intro _ (fun _ h => nomatch h))
    (fun _ => Acc.intro _ (fun _ h => nomatch h))
    (fun _ => Acc.intro _ (fun _ h => nomatch h))
    (fun _ => Acc.intro _ (fun _ h => nomatch h))
    (Acc.intro _ (fun _ h => nomatch h))
    (Acc.intro _ (fun _ h => nomatch h))
    (fun _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (fun _ _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (fun _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (fun _ _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (fun _ _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (fun _ _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (fun _ _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (fun _ _ _ _ ihIns ihOut => Acc.intro _ (fun _ h => by
      cases h with
      | fnPtrInputs => exact ihIns
      | fnPtrOutput => exact ihOut))
    (fun _ _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (fun _ => Acc.intro _ (fun _ h => nomatch h))
    (fun _ => Acc.intro _ (fun _ h => nomatch h))
    (fun _ => Acc.intro _ (fun _ h => nomatch h))
    (Acc.intro _ (fun _ h => nomatch h))
    (fun _ _ ihH ihT => Acc.intro _ (fun _ h => by
      cases h with
      | consHead => exact ihH
      | consTail => exact ihT))

/-- Pure `@Acc.rec` depth computation over `RigidTy ⊕ List RigidTy` (explicit
arms for all 21 `RigidTy` constructors and both `List` constructors; zero
`._unsafe_rec`, zero `_sparseCasesOn`, zero compiler overrides). -/
def rigidTyDepthAux (x : Sum RigidTy (List RigidTy)) (h : Acc RigidTySub x) : Nat :=
  @Acc.rec (Sum RigidTy (List RigidTy)) RigidTySub (fun _ _ => Nat)
    (fun s _ ih =>
      match s with
      | .inr [] => 0
      | .inr (a :: as) =>
        natMax (ih (.inl a) (.consHead a as)) (ih (.inr as) (.consTail a as))
      | .inl a =>
        match a with
        | .param _ _ => 1
        | .alias p args => ih (.inr args) (.aliasArgs p args) + 1
        | .bool => 1
        | .char => 1
        | .int _ => 1
        | .uint _ => 1
        | .float _ => 1
        | .never => 1
        | .str => 1
        | .tuple fs => ih (.inr fs) (.tupleFields fs) + 1
        | .array e n => ih (.inl e) (.arrayElem e n) + 1
        | .slice e => ih (.inl e) (.sliceElem e) + 1
        | .ref m p => ih (.inl p) (.refPointee m p) + 1
        | .rawPtr m p => ih (.inl p) (.rawPtrPointee m p) + 1
        | .adt p args => ih (.inr args) (.adtArgs p args) + 1
        | .fnDef p args => ih (.inr args) (.fnDefArgs p args) + 1
        | .fnPtr ins out sf abi =>
          natMax (ih (.inl out) (.fnPtrOutput ins out sf abi))
            (ih (.inr ins) (.fnPtrInputs ins out sf abi)) + 1
        | .closure p us => ih (.inr us) (.closureUpvars p us) + 1
        | .dynamic _ => 1
        | .foreign _ => 1
        | .other _ => 1)
    x h

/-- Logical nesting depth of a `RigidTy` (leaf constructors have depth `1`; a
compound constructor has depth `1 +` the maximum depth of its recursive
children). Computable directly via `@Acc.rec` (exact for all depths, `O(size)`
runtime, zero compiler overrides, zero `._unsafe_rec`, all 21 defining
equations hold by `rfl`). `rigidTyBeqAt fuel a b` and `rigidTyEqExact fuel a b`
are exact whenever `rigidTyDepth a ≤ fuel` (or `rigidTyDepth b ≤ fuel`). -/
def rigidTyDepth (a : RigidTy) : Nat :=
  rigidTyDepthAux (.inl a) (rigidTySubAcc a)

/-- Maximum nesting depth across a list of `RigidTy`s (`0` for `[]`),
computable directly via `@Acc.rec` (zero compiler overrides). -/
def rigidTyListDepth (xs : List RigidTy) : Nat :=
  rigidTyDepthAux (.inr xs) (rigidTyListSubAcc xs)

/-- `p` holds for an optional recursive child (`true` when absent). -/
def rigidTyOptAll (p : RigidTy → Bool) : Option RigidTy → Bool
  | none => true
  | some c => p c

/-- `p` holds for every element (`List.foldr`, zero `._unsafe_rec`). -/
def rigidTyListAll (p : RigidTy → Bool) (xs : List RigidTy) : Bool :=
  List.foldr (fun x acc => p x && acc) true xs

/-- Computable depth-bound test by `@Nat.rec`: `rigidTyFitsAt d a = true`
exactly when `rigidTyDepth a ≤ d` (`rigidTyFitsAt_iff`). -/
def rigidTyFitsAt (fuel : Nat) : RigidTy → Bool :=
  @Nat.rec (fun _ => RigidTy → Bool)
    (fun _ => false)
    (fun _ ih a =>
      rigidTyOptAll ih (rigidTyView a).child && rigidTyListAll ih (rigidTyView a).kids)
    fuel

/-- Defining equations of `rigidTyDepth`, one per constructor. -/
theorem rigidTyDepth_eqns :
    (∀ i n, rigidTyDepth (.param i n) = 1) ∧
    (∀ p as, rigidTyDepth (.alias p as) = rigidTyListDepth as + 1) ∧
    rigidTyDepth .bool = 1 ∧
    rigidTyDepth .char = 1 ∧
    (∀ w, rigidTyDepth (.int w) = 1) ∧
    (∀ w, rigidTyDepth (.uint w) = 1) ∧
    (∀ w, rigidTyDepth (.float w) = 1) ∧
    rigidTyDepth .never = 1 ∧
    rigidTyDepth .str = 1 ∧
    (∀ fs, rigidTyDepth (.tuple fs) = rigidTyListDepth fs + 1) ∧
    (∀ e n, rigidTyDepth (.array e n) = rigidTyDepth e + 1) ∧
    (∀ e, rigidTyDepth (.slice e) = rigidTyDepth e + 1) ∧
    (∀ m t, rigidTyDepth (.ref m t) = rigidTyDepth t + 1) ∧
    (∀ m t, rigidTyDepth (.rawPtr m t) = rigidTyDepth t + 1) ∧
    (∀ p as, rigidTyDepth (.adt p as) = rigidTyListDepth as + 1) ∧
    (∀ p as, rigidTyDepth (.fnDef p as) = rigidTyListDepth as + 1) ∧
    (∀ ins out sf abi, rigidTyDepth (.fnPtr ins out sf abi) =
      natMax (rigidTyDepth out) (rigidTyListDepth ins) + 1) ∧
    (∀ p us, rigidTyDepth (.closure p us) = rigidTyListDepth us + 1) ∧
    (∀ p, rigidTyDepth (.dynamic p) = 1) ∧
    (∀ p, rigidTyDepth (.foreign p) = 1) ∧
    (∀ r, rigidTyDepth (.other r) = 1) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl,
   fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
   fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Every `RigidTy` has depth at least `1` (all 21 constructors). -/
theorem rigidTyDepth_pos (a : RigidTy) : 1 ≤ rigidTyDepth a := by
  cases a <;> first
    | exact Nat.le_refl 1
    | exact Nat.succ_le_succ (Nat.zero_le _)

theorem rigidTyListDepth_nil : rigidTyListDepth [] = 0 := rfl

theorem rigidTyListDepth_cons (x : RigidTy) (xs : List RigidTy) :
    rigidTyListDepth (x :: xs) = natMax (rigidTyDepth x) (rigidTyListDepth xs) := rfl

/-- Depth of an optional recursive child (`0` when absent). -/
def rigidTyOptDepth : Option RigidTy → Nat
  | none => 0
  | some c => rigidTyDepth c

/-- The view's children are strictly shallower than the type. -/
theorem rigidTyDepth_child_lt {a c : RigidTy} (h : (rigidTyView a).child = some c) :
    rigidTyDepth c + 1 ≤ rigidTyDepth a := by
  cases a <;> first
    | (injection h with h; subst h; exact Nat.le_refl _)
    | (injection h with h; subst h; exact Nat.succ_le_succ (le_natMax_left _ _))
    | cases h

theorem rigidTyDepth_kids_lt (a : RigidTy) :
    rigidTyListDepth (rigidTyView a).kids + 1 ≤ rigidTyDepth a := by
  cases a <;> first
    | exact Nat.le_refl _
    | exact Nat.succ_le_succ (le_natMax_right _ _)
    | exact Nat.succ_le_succ (Nat.zero_le _)

theorem rigidTyOptDepth_child_lt (a : RigidTy) :
    rigidTyOptDepth (rigidTyView a).child + 1 ≤ rigidTyDepth a := by
  cases hC : (rigidTyView a).child with
  | none => exact rigidTyDepth_pos a
  | some c => exact rigidTyDepth_child_lt hC

theorem natMax_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : natMax a b ≤ c := by
  unfold natMax
  cases Nat.ble a b with
  | true => exact hb
  | false => exact ha

/-- The type is at most one level deeper than its view's children. -/
theorem rigidTyDepth_le_view (a : RigidTy) :
    rigidTyDepth a ≤
      natMax (rigidTyOptDepth (rigidTyView a).child)
        (rigidTyListDepth (rigidTyView a).kids) + 1 := by
  cases a with
  | param _ _ | bool | char | int _ | uint _ | float _ | never | str
  | dynamic _ | foreign _ | other _ => exact Nat.le_refl 1
  | alias _ _ | tuple _ | adt _ _ | fnDef _ _ | closure _ _ =>
    exact Nat.succ_le_succ (le_natMax_right _ _)
  | array _ _ | slice _ | ref _ _ | rawPtr _ _ =>
    exact Nat.succ_le_succ (le_natMax_left _ _)
  | fnPtr _ _ _ _ => exact Nat.le_refl _

/-! ### Depth-bound predicate `rigidTyFitsAt` -/

theorem rigidTyListAll_fits_iff {d : Nat}
    (hElem : ∀ a, rigidTyFitsAt d a = true ↔ rigidTyDepth a ≤ d) :
    ∀ xs : List RigidTy,
      rigidTyListAll (rigidTyFitsAt d) xs = true ↔ rigidTyListDepth xs ≤ d
  | [] => ⟨fun _ => Nat.zero_le d, fun _ => rfl⟩
  | x :: xs => by
    have ih := rigidTyListAll_fits_iff hElem xs
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : (rigidTyFitsAt d x && rigidTyListAll (rigidTyFitsAt d) xs) = true := h
      exact natMax_le ((hElem x).mp (band_true_left h')) (ih.mp (band_true_right h'))
    · show (rigidTyFitsAt d x && rigidTyListAll (rigidTyFitsAt d) xs) = true
      exact band_true_intro ((hElem x).mpr (natMax_le_left h)) (ih.mpr (natMax_le_right h))

theorem rigidTyOptAll_fits_iff {d : Nat}
    (hElem : ∀ a, rigidTyFitsAt d a = true ↔ rigidTyDepth a ≤ d) :
    ∀ c : Option RigidTy,
      rigidTyOptAll (rigidTyFitsAt d) c = true ↔ rigidTyOptDepth c ≤ d
  | none => ⟨fun _ => Nat.zero_le d, fun _ => rfl⟩
  | some c => hElem c

/-- `rigidTyFitsAt` decides the depth bound, for every type and every bound. -/
theorem rigidTyFitsAt_iff :
    ∀ (d : Nat) (a : RigidTy), rigidTyFitsAt d a = true ↔ rigidTyDepth a ≤ d
  | 0, a => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans (rigidTyDepth_pos a) h))
  | d + 1, a => by
    have hElem := rigidTyFitsAt_iff d
    have hC := rigidTyOptAll_fits_iff hElem (rigidTyView a).child
    have hK := rigidTyListAll_fits_iff hElem (rigidTyView a).kids
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : (rigidTyOptAll (rigidTyFitsAt d) (rigidTyView a).child &&
          rigidTyListAll (rigidTyFitsAt d) (rigidTyView a).kids) = true := h
      exact Nat.le_trans (rigidTyDepth_le_view a)
        (Nat.succ_le_succ (natMax_le (hC.mp (band_true_left h')) (hK.mp (band_true_right h'))))
    · show (rigidTyOptAll (rigidTyFitsAt d) (rigidTyView a).child &&
          rigidTyListAll (rigidTyFitsAt d) (rigidTyView a).kids) = true
      exact band_true_intro
        (hC.mpr (Nat.le_of_succ_le_succ (Nat.le_trans (rigidTyOptDepth_child_lt a) h)))
        (hK.mpr (Nat.le_of_succ_le_succ (Nat.le_trans (rigidTyDepth_kids_lt a) h)))

/-! ## 5. List and Optional-Child Comparators -/

/-- Elementwise boolean list equality using `elemEq` (`List.foldr`, zero
`._unsafe_rec`; both list shapes matched with explicit arms). -/
def rigidTyListBeqWith (elemEq : RigidTy → RigidTy → Bool)
    (xs ys : List RigidTy) : Bool :=
  List.foldr
    (fun (x : RigidTy) (ih : List RigidTy → Bool) (zs : List RigidTy) =>
      match zs with
      | [] => false
      | z :: tl => elemEq x z && ih tl)
    (fun zs =>
      match zs with
      | [] => true
      | _ :: _ => false)
    xs ys

/-- Elementwise exact `Option Bool` list equality using `elemEq`
(`List.foldr`): `none` only if `elemEq` returns `none` on a pair whose
preceding elements all matched. -/
def rigidTyListEqExactWith (elemEq : RigidTy → RigidTy → Option Bool)
    (xs ys : List RigidTy) : Option Bool :=
  List.foldr
    (fun (x : RigidTy) (ih : List RigidTy → Option Bool) (zs : List RigidTy) =>
      match zs with
      | [] => some false
      | z :: tl =>
        match elemEq x z with
        | none => none
        | some false => some false
        | some true => ih tl)
    (fun zs =>
      match zs with
      | [] => some true
      | _ :: _ => some false)
    xs ys

/-- Boolean equality of optional recursive children using `elemEq`. -/
def rigidTyOptBeqWith (elemEq : RigidTy → RigidTy → Bool) :
    Option RigidTy → Option RigidTy → Bool
  | none, none => true
  | none, some _ => false
  | some _, none => false
  | some x, some y => elemEq x y

/-- Exact equality of optional recursive children using `elemEq`. -/
def rigidTyOptEqExactWith (elemEq : RigidTy → RigidTy → Option Bool) :
    Option RigidTy → Option RigidTy → Option Bool
  | none, none => some true
  | none, some _ => some false
  | some _, none => some false
  | some x, some y => elemEq x y

theorem rigidTyListBeqWith_true_sound {elemEq : RigidTy → RigidTy → Bool}
    (hElem : ∀ a b, elemEq a b = true → a = b) :
    ∀ (xs ys : List RigidTy), rigidTyListBeqWith elemEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    have h' : (elemEq x y && rigidTyListBeqWith elemEq xs ys) = true := h
    have hx : x = y := hElem x y (band_true_left h')
    have hxs : xs = ys :=
      rigidTyListBeqWith_true_sound hElem xs ys (band_true_right h')
    subst hx
    subst hxs
    rfl

theorem rigidTyListBeqWith_refl {elemEq : RigidTy → RigidTy → Bool} {fuel : Nat}
    (hElem : ∀ a, rigidTyDepth a ≤ fuel → elemEq a a = true) :
    ∀ (xs : List RigidTy), rigidTyListDepth xs ≤ fuel →
      rigidTyListBeqWith elemEq xs xs = true
  | [], _ => rfl
  | x :: xs, hDepth => by
    show (elemEq x x && rigidTyListBeqWith elemEq xs xs) = true
    exact band_true_intro (hElem x (natMax_le_left hDepth))
      (rigidTyListBeqWith_refl hElem xs (natMax_le_right hDepth))

theorem rigidTyOptBeqWith_true_sound {elemEq : RigidTy → RigidTy → Bool}
    (hElem : ∀ a b, elemEq a b = true → a = b) :
    ∀ (x y : Option RigidTy), rigidTyOptBeqWith elemEq x y = true → x = y
  | none, none, _ => rfl
  | none, some _, h => by cases h
  | some _, none, h => by cases h
  | some x, some y, h => congrArg some (hElem x y h)

theorem rigidTyOptBeqWith_refl {elemEq : RigidTy → RigidTy → Bool} {fuel : Nat}
    (hElem : ∀ a, rigidTyDepth a ≤ fuel → elemEq a a = true) :
    ∀ (x : Option RigidTy), rigidTyOptDepth x ≤ fuel → rigidTyOptBeqWith elemEq x x = true
  | none, _ => rfl
  | some x, hDepth => hElem x hDepth

/-- Exactness of `rigidTyListEqExactWith` from exactness of `elemEq`. -/
theorem rigidTyListEqExactWith_sound {elemEq : RigidTy → RigidTy → Option Bool}
    (hElem : ∀ a b r, elemEq a b = some r → (r = true ↔ a = b)) :
    ∀ (xs ys : List RigidTy) (r : Bool),
      rigidTyListEqExactWith elemEq xs ys = some r → (r = true ↔ xs = ys)
  | [], [], r, h => by
    cases h
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _, r, h => by
    cases h
    exact ⟨(fun hf => nomatch hf), (fun hf => nomatch hf)⟩
  | _ :: _, [], r, h => by
    cases h
    exact ⟨(fun hf => nomatch hf), (fun hf => nomatch hf)⟩
  | x :: xs, y :: ys, r, h => by
    have h' : (match elemEq x y with
      | none => none
      | some false => some false
      | some true => rigidTyListEqExactWith elemEq xs ys) = some r := h
    cases hE : elemEq x y with
    | none => rw [hE] at h'; cases h'
    | some e =>
      have hx := hElem x y e hE
      cases e with
      | false =>
        rw [hE] at h'
        cases h'
        exact ⟨(fun hf => nomatch hf), fun hEq => by
          injection hEq with h1 _
          exact hx.mpr h1⟩
      | true =>
        rw [hE] at h'
        have hx' : x = y := hx.mp rfl
        have hTail := rigidTyListEqExactWith_sound hElem xs ys r h'
        exact ⟨fun hr => by rw [hx', hTail.mp hr], fun hEq => by
          injection hEq with _ h2
          exact hTail.mpr h2⟩

/-- `rigidTyListEqExactWith` succeeds whenever `elemEq` succeeds on every
element of the left list. -/
theorem rigidTyListEqExactWith_isSome {elemEq : RigidTy → RigidTy → Option Bool} {fuel : Nat}
    (hElem : ∀ a b, rigidTyDepth a ≤ fuel → ∃ r, elemEq a b = some r) :
    ∀ (xs ys : List RigidTy), rigidTyListDepth xs ≤ fuel →
      ∃ r, rigidTyListEqExactWith elemEq xs ys = some r
  | [], [], _ => ⟨true, rfl⟩
  | [], _ :: _, _ => ⟨false, rfl⟩
  | _ :: _, [], _ => ⟨false, rfl⟩
  | x :: xs, y :: ys, hDepth => by
    show ∃ r, (match elemEq x y with
      | none => none
      | some false => some false
      | some true => rigidTyListEqExactWith elemEq xs ys) = some r
    obtain ⟨e, hE⟩ := hElem x y (natMax_le_left hDepth)
    rw [hE]
    cases e with
    | false => exact ⟨false, rfl⟩
    | true => exact rigidTyListEqExactWith_isSome hElem xs ys (natMax_le_right hDepth)

theorem rigidTyOptEqExactWith_sound {elemEq : RigidTy → RigidTy → Option Bool}
    (hElem : ∀ a b r, elemEq a b = some r → (r = true ↔ a = b)) :
    ∀ (x y : Option RigidTy) (r : Bool),
      rigidTyOptEqExactWith elemEq x y = some r → (r = true ↔ x = y)
  | none, none, r, h => by
    cases h
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | none, some _, r, h => by
    cases h
    exact ⟨(fun hf => nomatch hf), (fun hf => nomatch hf)⟩
  | some _, none, r, h => by
    cases h
    exact ⟨(fun hf => nomatch hf), (fun hf => nomatch hf)⟩
  | some x, some y, r, h =>
    ⟨fun hr => congrArg some ((hElem x y r h).mp hr), fun hEq => by
      injection hEq with h1
      exact (hElem x y r h).mpr h1⟩

theorem rigidTyOptEqExactWith_isSome {elemEq : RigidTy → RigidTy → Option Bool} {fuel : Nat}
    (hElem : ∀ a b, rigidTyDepth a ≤ fuel → ∃ r, elemEq a b = some r) :
    ∀ (x y : Option RigidTy), rigidTyOptDepth x ≤ fuel →
      ∃ r, rigidTyOptEqExactWith elemEq x y = some r
  | none, none, _ => ⟨true, rfl⟩
  | none, some _, _ => ⟨false, rfl⟩
  | some _, none, _ => ⟨false, rfl⟩
  | some x, some y, hDepth => hElem x y hDepth

/-! ## 6. Depth-Bounded Computable `RigidTy` / `Ty` Equality -/

/-- Single recursive step of `rigidTyBeqAt`: fast-reject mismatched
constructor tags via `rigidTyTag` before constructing `RigidTyView`, then
compare non-recursive fields, optional child, and children with `ih`. -/
def rigidTyBeqStep (ih : RigidTy → RigidTy → Bool) (a b : RigidTy) : Bool :=
  match Nat.beq (rigidTyTag a) (rigidTyTag b) with
  | false => false
  | true =>
    let va := rigidTyView a
    let vb := rigidTyView b
    rigidTyViewScalarsBeq va vb &&
      (rigidTyOptBeqWith ih va.child vb.child && rigidTyListBeqWith ih va.kids vb.kids)

/-- Depth-bounded computable structural equality on `RigidTy` (`@Nat.rec` on
`fuel`, zero `._unsafe_rec`). Returns `false` conservatively when `fuel = 0`
or when `fuel` is exhausted before reaching the leaves, so a `false` result
alone does not imply `a ≠ b` unless `rigidTyDepth a ≤ fuel`
(`rigidTyBeqAt_iff_of_depth`); use `rigidTyEqExact` when a sound `false` is
needed without a depth bound. -/
def rigidTyBeqAt (fuel : Nat) : RigidTy → RigidTy → Bool :=
  @Nat.rec (fun _ => RigidTy → RigidTy → Bool)
    (fun _ _ => false)
    (fun _ ih => rigidTyBeqStep ih)
    fuel

theorem rigidTyBeqAt_zero (a b : RigidTy) : rigidTyBeqAt 0 a b = false := rfl

theorem rigidTyBeqAt_succ (fuel : Nat) (a b : RigidTy) :
    rigidTyBeqAt (fuel + 1) a b = rigidTyBeqStep (rigidTyBeqAt fuel) a b := rfl

/-- Single recursive step of `rigidTyEqExact`: fast-reject mismatched
constructor tags via `rigidTyTag` before constructing `RigidTyView`; a mismatch
in any non-recursive field is a definite `some false`; otherwise defer to `ih`
on the optional child, then on the children. -/
def rigidTyEqExactStep (ih : RigidTy → RigidTy → Option Bool) (a b : RigidTy) :
    Option Bool :=
  match Nat.beq (rigidTyTag a) (rigidTyTag b) with
  | false => some false
  | true =>
    let va := rigidTyView a
    let vb := rigidTyView b
    match rigidTyViewScalarsBeq va vb with
    | false => some false
    | true =>
      match rigidTyOptEqExactWith ih va.child vb.child with
      | none => none
      | some false => some false
      | some true => rigidTyListEqExactWith ih va.kids vb.kids

/-- Depth-bounded computable exact structural equality on `RigidTy`
(`@Nat.rec` on `fuel`, zero `._unsafe_rec`). Returns `some r` only when
`r = true ↔ a = b` holds unconditionally (`rigidTyEqExact_sound`), and `none`
exactly when `fuel` is exhausted below two constructors that agree on every
non-recursive field. Leaf constructors and mismatched constructors are
decided at `fuel = 0`. -/
def rigidTyEqExact (fuel : Nat) : RigidTy → RigidTy → Option Bool :=
  @Nat.rec (fun _ => RigidTy → RigidTy → Option Bool)
    (rigidTyEqExactStep (fun _ _ => none))
    (fun _ ih => rigidTyEqExactStep ih)
    fuel

theorem rigidTyEqExact_zero (a b : RigidTy) :
    rigidTyEqExact 0 a b = rigidTyEqExactStep (fun _ _ => none) a b := rfl

theorem rigidTyEqExact_succ (fuel : Nat) (a b : RigidTy) :
    rigidTyEqExact (fuel + 1) a b = rigidTyEqExactStep (rigidTyEqExact fuel) a b := rfl

/-- Depth-bounded equality on `List RigidTy` (e.g. monomorphized callee type
arguments). -/
def rigidTyListBeqAt (fuel : Nat) : List RigidTy → List RigidTy → Bool :=
  rigidTyListBeqWith (rigidTyBeqAt fuel)

/-- Depth-bounded exact equality on `List RigidTy`. -/
def rigidTyListEqExact (fuel : Nat) : List RigidTy → List RigidTy → Option Bool :=
  rigidTyListEqExactWith (rigidTyEqExact fuel)

/-- Depth-bounded computable equality on `Ty` (`kind` and `layoutIdx`). -/
def tyBeqAt (fuel : Nat) (a b : Ty) : Bool :=
  Nat.beq a.layoutIdx b.layoutIdx && rigidTyBeqAt fuel a.kind b.kind

/-- Depth-bounded computable exact equality on `Ty`: a `layoutIdx` mismatch is
a definite `some false` at any `fuel`. -/
def tyEqExact (fuel : Nat) (a b : Ty) : Option Bool :=
  match Nat.beq a.layoutIdx b.layoutIdx with
  | false => some false
  | true => rigidTyEqExact fuel a.kind b.kind

/-! ## 7. Soundness, Reflexivity, and Exactness -/

theorem rigidTyBeqStep_true_sound {ih : RigidTy → RigidTy → Bool}
    (hIh : ∀ x y, ih x y = true → x = y) {a b : RigidTy}
    (h : rigidTyBeqStep ih a b = true) : a = b := by
  unfold rigidTyBeqStep at h
  cases hT : Nat.beq (rigidTyTag a) (rigidTyTag b) with
  | false => rw [hT] at h; cases h
  | true =>
    rw [hT] at h
    dsimp only at h
    have hS := band_true_left h
    have hR := band_true_right h
    exact rigidTyView_inj (rigidTyView_eq_of_scalars hS
      (rigidTyOptBeqWith_true_sound hIh _ _ (band_true_left hR))
      (rigidTyListBeqWith_true_sound hIh _ _ (band_true_right hR)))

/-- **Unconditional positive soundness** of `rigidTyBeqAt`: a `true` result
implies `a = b` at any nesting depth and any `fuel`. -/
theorem rigidTyBeqAt_true_sound :
    ∀ {fuel : Nat} {a b : RigidTy}, rigidTyBeqAt fuel a b = true → a = b
  | 0, _, _, h => by cases h
  | fuel + 1, _, _, h =>
    rigidTyBeqStep_true_sound (fun _ _ hx => rigidTyBeqAt_true_sound (fuel := fuel) hx) h

/-- **Reflexivity within the depth bound.** -/
theorem rigidTyBeqAt_refl_of_depth :
    ∀ {fuel : Nat} {a : RigidTy}, rigidTyDepth a ≤ fuel → rigidTyBeqAt fuel a a = true
  | 0, a, hDepth =>
    False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans (rigidTyDepth_pos a) hDepth))
  | fuel + 1, a, hDepth => by
    rw [rigidTyBeqAt_succ]
    unfold rigidTyBeqStep
    rw [show Nat.beq (rigidTyTag a) (rigidTyTag a) = true from natBeq_refl (rigidTyTag a)]
    dsimp only
    have ih : ∀ x, rigidTyDepth x ≤ fuel → rigidTyBeqAt fuel x x = true :=
      fun x hx => rigidTyBeqAt_refl_of_depth hx
    exact band_true_intro (rigidTyViewScalarsBeq_refl _)
      (band_true_intro
        (rigidTyOptBeqWith_refl ih _
          (Nat.le_of_succ_le_succ (Nat.le_trans (rigidTyOptDepth_child_lt a) hDepth)))
        (rigidTyListBeqWith_refl ih _
          (Nat.le_of_succ_le_succ (Nat.le_trans (rigidTyDepth_kids_lt a) hDepth))))

/-- **Exactness within the depth bound**: no silent `false` collisions once
`rigidTyDepth a ≤ fuel`. -/
theorem rigidTyBeqAt_iff_of_depth {fuel : Nat} {a b : RigidTy}
    (hDepth : rigidTyDepth a ≤ fuel) : rigidTyBeqAt fuel a b = true ↔ a = b :=
  ⟨rigidTyBeqAt_true_sound, fun h => h ▸ rigidTyBeqAt_refl_of_depth hDepth⟩

/-- Within the depth bound, a `false` result is a proof of disequality. -/
theorem rigidTyBeqAt_false_ne_of_depth {fuel : Nat} {a b : RigidTy}
    (hDepth : rigidTyDepth a ≤ fuel) (h : rigidTyBeqAt fuel a b = false) : a ≠ b :=
  fun hEq => by
    rw [(rigidTyBeqAt_iff_of_depth hDepth).mpr hEq] at h
    cases h

theorem rigidTyEqExactStep_sound {ih : RigidTy → RigidTy → Option Bool}
    (hIh : ∀ x y r, ih x y = some r → (r = true ↔ x = y)) {a b : RigidTy} {r : Bool}
    (h : rigidTyEqExactStep ih a b = some r) : r = true ↔ a = b := by
  unfold rigidTyEqExactStep at h
  cases hT : Nat.beq (rigidTyTag a) (rigidTyTag b) with
  | false =>
    rw [hT] at h
    cases h
    exact ⟨(fun hf => nomatch hf), fun hEq => by
      subst hEq
      rw [show Nat.beq (rigidTyTag a) (rigidTyTag a) = true from natBeq_refl (rigidTyTag a)] at hT
      cases hT⟩
  | true =>
    rw [hT] at h
    dsimp only at h
    cases hS : rigidTyViewScalarsBeq (rigidTyView a) (rigidTyView b) with
    | false =>
      rw [hS] at h
      cases h
      exact ⟨(fun hf => nomatch hf), fun hEq => by
        subst hEq
        rw [rigidTyViewScalarsBeq_refl] at hS
        cases hS⟩
    | true =>
      rw [hS] at h
      dsimp only at h
      cases hC : rigidTyOptEqExactWith ih (rigidTyView a).child (rigidTyView b).child with
      | none => rw [hC] at h; cases h
      | some c =>
        have hChild := rigidTyOptEqExactWith_sound hIh _ _ c hC
        cases c with
        | false =>
          rw [hC] at h
          cases h
          exact ⟨(fun hf => nomatch hf), fun hEq => by
            subst hEq
            exact hChild.mpr rfl⟩
        | true =>
          rw [hC] at h
          have hKids := rigidTyListEqExactWith_sound hIh _ _ r h
          exact ⟨fun hr => rigidTyView_inj
              (rigidTyView_eq_of_scalars hS (hChild.mp rfl) (hKids.mp hr)),
            fun hEq => by
              subst hEq
              exact hKids.mpr rfl⟩

/-- Exactness of `rigidTyEqExact` in `iff` form: whenever it answers, the
answer decides `a = b`, at any nesting depth and any `fuel`. -/
theorem rigidTyEqExact_some_iff :
    ∀ {fuel : Nat} {a b : RigidTy} {r : Bool},
      rigidTyEqExact fuel a b = some r → (r = true ↔ a = b)
  | 0, _, _, _, h =>
    rigidTyEqExactStep_sound (fun _ _ _ hx => by cases hx) h
  | fuel + 1, _, _, _, h =>
    rigidTyEqExactStep_sound
      (fun _ _ _ hx => rigidTyEqExact_some_iff (fuel := fuel) hx) h

/-- **Unconditional soundness** of `rigidTyEqExact`: `some true` proves
equality and `some false` proves disequality, at any depth and any `fuel`. -/
theorem rigidTyEqExact_sound {fuel : Nat} {a b : RigidTy} :
    (rigidTyEqExact fuel a b = some true → a = b) ∧
      (rigidTyEqExact fuel a b = some false → a ≠ b) :=
  ⟨fun h => (rigidTyEqExact_some_iff h).mp rfl,
   fun h hEq => by
    have hT : false = true := (rigidTyEqExact_some_iff h).mpr hEq
    cases hT⟩

theorem rigidTyEqExactStep_isSome {ih : RigidTy → RigidTy → Option Bool} {fuel : Nat}
    (hIh : ∀ x y, rigidTyDepth x ≤ fuel → ∃ r, ih x y = some r) {a : RigidTy}
    (b : RigidTy) (hDepth : rigidTyDepth a ≤ fuel + 1) :
    ∃ r, rigidTyEqExactStep ih a b = some r := by
  unfold rigidTyEqExactStep
  cases Nat.beq (rigidTyTag a) (rigidTyTag b) with
  | false => exact ⟨false, rfl⟩
  | true =>
    dsimp only
    cases rigidTyViewScalarsBeq (rigidTyView a) (rigidTyView b) with
    | false => exact ⟨false, rfl⟩
    | true =>
      dsimp only
      obtain ⟨c, hC⟩ := rigidTyOptEqExactWith_isSome hIh (rigidTyView a).child
        (rigidTyView b).child
        (Nat.le_of_succ_le_succ (Nat.le_trans (rigidTyOptDepth_child_lt a) hDepth))
      rw [hC]
      cases c with
      | false => exact ⟨false, rfl⟩
      | true =>
        exact rigidTyListEqExactWith_isSome hIh _ _
          (Nat.le_of_succ_le_succ (Nat.le_trans (rigidTyDepth_kids_lt a) hDepth))

theorem rigidTyEqExact_isSome_of_depth :
    ∀ {fuel : Nat} {a : RigidTy} (b : RigidTy), rigidTyDepth a ≤ fuel →
      ∃ r, rigidTyEqExact fuel a b = some r
  | 0, a, _, hDepth =>
    False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans (rigidTyDepth_pos a) hDepth))
  | fuel + 1, _, b, hDepth =>
    rigidTyEqExactStep_isSome
      (fun _ y hx => rigidTyEqExact_isSome_of_depth (fuel := fuel) y hx) b hDepth

/-- **Completeness** of `rigidTyEqExact`: within the depth bound it always
answers, and the answer decides `a = b` (exact `none` only on depth
exhaustion). -/
theorem rigidTyEqExact_complete {fuel : Nat} {a b : RigidTy}
    (hDepth : rigidTyDepth a ≤ fuel) :
    ∃ r, rigidTyEqExact fuel a b = some r ∧ (r = true ↔ a = b) := by
  obtain ⟨r, hr⟩ := rigidTyEqExact_isSome_of_depth b hDepth
  exact ⟨r, hr, rigidTyEqExact_some_iff hr⟩

theorem rigidTyListBeqWith_symm {elemEq : RigidTy → RigidTy → Bool}
    (hSymm : ∀ a b, elemEq a b = elemEq b a) :
    ∀ (xs ys : List RigidTy),
      rigidTyListBeqWith elemEq xs ys = rigidTyListBeqWith elemEq ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    show (elemEq x y && rigidTyListBeqWith elemEq xs ys) =
      (elemEq y x && rigidTyListBeqWith elemEq ys xs)
    rw [hSymm x y, rigidTyListBeqWith_symm hSymm xs ys]

theorem rigidTyOptBeqWith_symm {elemEq : RigidTy → RigidTy → Bool}
    (hSymm : ∀ a b, elemEq a b = elemEq b a) :
    ∀ (x y : Option RigidTy),
      rigidTyOptBeqWith elemEq x y = rigidTyOptBeqWith elemEq y x
  | none, none => rfl
  | none, some _ => rfl
  | some _, none => rfl
  | some x, some y => hSymm x y

theorem rigidTyListEqExactWith_symm {elemEq : RigidTy → RigidTy → Option Bool}
    (hSymm : ∀ a b, elemEq a b = elemEq b a) :
    ∀ (xs ys : List RigidTy),
      rigidTyListEqExactWith elemEq xs ys = rigidTyListEqExactWith elemEq ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    show (match elemEq x y with
      | none => none
      | some false => some false
      | some true => rigidTyListEqExactWith elemEq xs ys) =
      (match elemEq y x with
      | none => none
      | some false => some false
      | some true => rigidTyListEqExactWith elemEq ys xs)
    rw [hSymm x y]
    cases elemEq y x with
    | none => rfl
    | some b =>
      cases b with
      | false => rfl
      | true => exact rigidTyListEqExactWith_symm hSymm xs ys

theorem rigidTyOptEqExactWith_symm {elemEq : RigidTy → RigidTy → Option Bool}
    (hSymm : ∀ a b, elemEq a b = elemEq b a) :
    ∀ (x y : Option RigidTy),
      rigidTyOptEqExactWith elemEq x y = rigidTyOptEqExactWith elemEq y x
  | none, none => rfl
  | none, some _ => rfl
  | some _, none => rfl
  | some x, some y => hSymm x y

theorem rigidTyBeqStep_symm {ih : RigidTy → RigidTy → Bool}
    (hSymm : ∀ x y, ih x y = ih y x) (a b : RigidTy) :
    rigidTyBeqStep ih a b = rigidTyBeqStep ih b a := by
  unfold rigidTyBeqStep
  rw [show Nat.beq (rigidTyTag a) (rigidTyTag b) = Nat.beq (rigidTyTag b) (rigidTyTag a) from
    natBeq_symm (rigidTyTag a) (rigidTyTag b)]
  cases Nat.beq (rigidTyTag b) (rigidTyTag a) with
  | false => rfl
  | true =>
    dsimp only
    rw [rigidTyViewScalarsBeq_symm, rigidTyOptBeqWith_symm hSymm, rigidTyListBeqWith_symm hSymm]

/-- **Symmetry** of `rigidTyBeqAt` at every `fuel`. -/
theorem rigidTyBeqAt_symm :
    ∀ (fuel : Nat) (a b : RigidTy), rigidTyBeqAt fuel a b = rigidTyBeqAt fuel b a
  | 0, _, _ => rfl
  | fuel + 1, a, b => rigidTyBeqStep_symm (rigidTyBeqAt_symm fuel) a b

/-- **Right-side exactness** of `rigidTyBeqAt`: exact whenever `b` fits in
`fuel` (e.g., matching an unknown type `a` against a known pattern `b`). -/
theorem rigidTyBeqAt_iff_of_depth_right {fuel : Nat} {a b : RigidTy}
    (hDepth : rigidTyDepth b ≤ fuel) : rigidTyBeqAt fuel a b = true ↔ a = b := by
  rw [rigidTyBeqAt_symm]
  exact ⟨fun h => (rigidTyBeqAt_iff_of_depth hDepth).mp h |>.symm,
    fun h => (rigidTyBeqAt_iff_of_depth hDepth).mpr h.symm⟩

theorem rigidTyEqExactStep_symm {ih : RigidTy → RigidTy → Option Bool}
    (hSymm : ∀ x y, ih x y = ih y x) (a b : RigidTy) :
    rigidTyEqExactStep ih a b = rigidTyEqExactStep ih b a := by
  unfold rigidTyEqExactStep
  rw [show Nat.beq (rigidTyTag a) (rigidTyTag b) = Nat.beq (rigidTyTag b) (rigidTyTag a) from
    natBeq_symm (rigidTyTag a) (rigidTyTag b)]
  cases Nat.beq (rigidTyTag b) (rigidTyTag a) with
  | false => rfl
  | true =>
    dsimp only
    rw [rigidTyViewScalarsBeq_symm, rigidTyOptEqExactWith_symm hSymm,
      rigidTyListEqExactWith_symm hSymm]

/-- **Symmetry** of `rigidTyEqExact` at every `fuel`. -/
theorem rigidTyEqExact_symm :
    ∀ (fuel : Nat) (a b : RigidTy), rigidTyEqExact fuel a b = rigidTyEqExact fuel b a
  | 0, a, b => rigidTyEqExactStep_symm (fun _ _ => rfl) a b
  | fuel + 1, a, b => rigidTyEqExactStep_symm (rigidTyEqExact_symm fuel) a b

/-- **Tight completeness** of `rigidTyEqExact`: since `fuel = 0` already checks
the root constructor, `rigidTyDepth a ≤ fuel + 1` suffices. -/
theorem rigidTyEqExact_isSome_of_depth_succ :
    ∀ {fuel : Nat} {a : RigidTy} (b : RigidTy), rigidTyDepth a ≤ fuel + 1 →
      ∃ r, rigidTyEqExact fuel a b = some r
  | 0, _, b, hDepth =>
    rigidTyEqExactStep_isSome (fuel := 0)
      (fun x _ hx => False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans (rigidTyDepth_pos x) hx)))
      b hDepth
  | fuel + 1, _, b, hDepth =>
    rigidTyEqExactStep_isSome
      (fun _ y hx => rigidTyEqExact_isSome_of_depth_succ (fuel := fuel) y hx) b hDepth

theorem rigidTyEqExact_complete_succ {fuel : Nat} {a b : RigidTy}
    (hDepth : rigidTyDepth a ≤ fuel + 1) :
    ∃ r, rigidTyEqExact fuel a b = some r ∧ (r = true ↔ a = b) := by
  obtain ⟨r, hr⟩ := rigidTyEqExact_isSome_of_depth_succ b hDepth
  exact ⟨r, hr, rigidTyEqExact_some_iff hr⟩

/-- **Tight right-side completeness** of `rigidTyEqExact`: `rigidTyDepth b ≤ fuel + 1`
suffices. -/
theorem rigidTyEqExact_complete_succ_right {fuel : Nat} {a b : RigidTy}
    (hDepth : rigidTyDepth b ≤ fuel + 1) :
    ∃ r, rigidTyEqExact fuel a b = some r ∧ (r = true ↔ a = b) := by
  obtain ⟨r, hr, hIff⟩ := rigidTyEqExact_complete_succ (fuel := fuel) (b := a) hDepth
  rw [rigidTyEqExact_symm]
  exact ⟨r, hr, ⟨fun h => (hIff.mp h).symm, fun h => hIff.mpr h.symm⟩⟩

/-- **Right-side completeness** of `rigidTyEqExact`: exact whenever `b` fits in
`fuel`. -/
theorem rigidTyEqExact_complete_right {fuel : Nat} {a b : RigidTy}
    (hDepth : rigidTyDepth b ≤ fuel) :
    ∃ r, rigidTyEqExact fuel a b = some r ∧ (r = true ↔ a = b) := by
  obtain ⟨r, hr, hIff⟩ := rigidTyEqExact_complete (fuel := fuel) (b := a) hDepth
  rw [rigidTyEqExact_symm]
  exact ⟨r, hr, ⟨fun h => (hIff.mp h).symm, fun h => hIff.mpr h.symm⟩⟩

/-- Agreement of the two comparators within the depth bound. -/
theorem rigidTyEqExact_eq_beqAt_of_depth {fuel : Nat} {a b : RigidTy}
    (hDepth : rigidTyDepth a ≤ fuel) :
    rigidTyEqExact fuel a b = some (rigidTyBeqAt fuel a b) := by
  obtain ⟨r, hr, hIff⟩ := rigidTyEqExact_complete (b := b) hDepth
  rw [hr]
  cases r with
  | true => rw [(rigidTyBeqAt_iff_of_depth hDepth).mpr (hIff.mp rfl)]
  | false =>
    have hB : rigidTyBeqAt fuel a b = false :=
      bool_eq_false_of_ne_true (fun hT => by
        have hF : false = true := hIff.mpr (rigidTyBeqAt_true_sound hT)
        cases hF)
    rw [hB]

/-! ### Tight characterization and fuel monotonicity -/

theorem rigidTyListBeqWith_true_depth {elemEq : RigidTy → RigidTy → Bool} {fuel : Nat}
    (hElem : ∀ a b, elemEq a b = true → rigidTyDepth a ≤ fuel) :
    ∀ (xs ys : List RigidTy), rigidTyListBeqWith elemEq xs ys = true →
      rigidTyListDepth xs ≤ fuel
  | [], _, _ => by
    rw [rigidTyListDepth_nil]
    exact Nat.zero_le _
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    have h' : (elemEq x y && rigidTyListBeqWith elemEq xs ys) = true := h
    rw [rigidTyListDepth_cons]
    exact natMax_le (hElem x y (band_true_left h'))
      (rigidTyListBeqWith_true_depth hElem xs ys (band_true_right h'))

theorem rigidTyOptBeqWith_true_depth {elemEq : RigidTy → RigidTy → Bool} {fuel : Nat}
    (hElem : ∀ a b, elemEq a b = true → rigidTyDepth a ≤ fuel) :
    ∀ (x y : Option RigidTy), rigidTyOptBeqWith elemEq x y = true → rigidTyOptDepth x ≤ fuel
  | none, _, _ => Nat.zero_le _
  | some _, none, h => by cases h
  | some x, some y, h => hElem x y h

/-- **A `true` answer certifies the depth bound**: `rigidTyBeqAt` answers
`true` only when `fuel` covers the whole nesting depth of `a`. -/
theorem rigidTyBeqAt_true_depth :
    ∀ {fuel : Nat} {a b : RigidTy}, rigidTyBeqAt fuel a b = true → rigidTyDepth a ≤ fuel
  | 0, _, _, h => by cases h
  | fuel + 1, a, b, h => by
    rw [rigidTyBeqAt_succ] at h
    unfold rigidTyBeqStep at h
    cases hT : Nat.beq (rigidTyTag a) (rigidTyTag b) with
    | false => rw [hT] at h; cases h
    | true =>
      rw [hT] at h
      dsimp only at h
      have hR := band_true_right h
      have ih : ∀ x y, rigidTyBeqAt fuel x y = true → rigidTyDepth x ≤ fuel :=
        fun _ _ hx => rigidTyBeqAt_true_depth hx
      exact Nat.le_trans (rigidTyDepth_le_view a)
        (Nat.succ_le_succ (natMax_le
          (rigidTyOptBeqWith_true_depth ih _ _ (band_true_left hR))
          (rigidTyListBeqWith_true_depth ih _ _ (band_true_right hR))))

theorem rigidTyListEqExactWith_true_depth {elemEq : RigidTy → RigidTy → Option Bool} {fuel : Nat}
    (hElem : ∀ a b, elemEq a b = some true → rigidTyDepth a ≤ fuel) :
    ∀ (xs ys : List RigidTy), rigidTyListEqExactWith elemEq xs ys = some true →
      rigidTyListDepth xs ≤ fuel
  | [], _, _ => by
    rw [rigidTyListDepth_nil]
    exact Nat.zero_le _
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    have h' : (match elemEq x y with
      | none => none
      | some false => some false
      | some true => rigidTyListEqExactWith elemEq xs ys) = some true := h
    cases hE : elemEq x y with
    | none => rw [hE] at h'; cases h'
    | some e =>
      rw [hE] at h'
      cases e with
      | false => cases h'
      | true =>
        rw [rigidTyListDepth_cons]
        exact natMax_le (hElem x y hE)
          (rigidTyListEqExactWith_true_depth hElem xs ys h')

theorem rigidTyOptEqExactWith_true_depth {elemEq : RigidTy → RigidTy → Option Bool} {fuel : Nat}
    (hElem : ∀ a b, elemEq a b = some true → rigidTyDepth a ≤ fuel) :
    ∀ (x y : Option RigidTy), rigidTyOptEqExactWith elemEq x y = some true →
      rigidTyOptDepth x ≤ fuel
  | none, _, _ => Nat.zero_le _
  | some _, none, h => by cases h
  | some x, some y, h => hElem x y h

theorem rigidTyEqExactStep_true_depth {ih : RigidTy → RigidTy → Option Bool} {fuel : Nat}
    (hIh : ∀ x y, ih x y = some true → rigidTyDepth x ≤ fuel) {a b : RigidTy}
    (h : rigidTyEqExactStep ih a b = some true) : rigidTyDepth a ≤ fuel + 1 := by
  unfold rigidTyEqExactStep at h
  cases hT : Nat.beq (rigidTyTag a) (rigidTyTag b) with
  | false => rw [hT] at h; cases h
  | true =>
    rw [hT] at h
    dsimp only at h
    cases hS : rigidTyViewScalarsBeq (rigidTyView a) (rigidTyView b) with
    | false => rw [hS] at h; cases h
    | true =>
      rw [hS] at h
      dsimp only at h
      cases hC : rigidTyOptEqExactWith ih (rigidTyView a).child (rigidTyView b).child with
      | none => rw [hC] at h; cases h
      | some c =>
        rw [hC] at h
        cases c with
        | false => cases h
        | true =>
          exact Nat.le_trans (rigidTyDepth_le_view a)
            (Nat.succ_le_succ (natMax_le
              (rigidTyOptEqExactWith_true_depth hIh _ _ hC)
              (rigidTyListEqExactWith_true_depth hIh _ _ h)))

/-- **A `some true` answer of `rigidTyEqExact` certifies the tight depth bound**
`rigidTyDepth a ≤ fuel + 1`. -/
theorem rigidTyEqExact_true_depth :
    ∀ {fuel : Nat} {a b : RigidTy},
      rigidTyEqExact fuel a b = some true → rigidTyDepth a ≤ fuel + 1
  | 0, _, _, h =>
    rigidTyEqExactStep_true_depth (fuel := 0) (fun _ _ hx => by cases hx) h
  | fuel + 1, _, _, h =>
    rigidTyEqExactStep_true_depth
      (fun _ _ hx => rigidTyEqExact_true_depth (fuel := fuel) hx) h

/-- **Tight positive characterization of `rigidTyEqExact`**: answers `some true`
iff `a = b` and `rigidTyDepth a ≤ fuel + 1`. -/
theorem rigidTyEqExact_true_iff {fuel : Nat} {a b : RigidTy} :
    rigidTyEqExact fuel a b = some true ↔ a = b ∧ rigidTyDepth a ≤ fuel + 1 :=
  ⟨fun h => ⟨(rigidTyEqExact_sound).1 h, rigidTyEqExact_true_depth h⟩,
   fun h => by
     obtain ⟨r, hr, hIff⟩ := rigidTyEqExact_complete_succ (b := b) h.2
     rw [hIff.mpr h.1] at hr
     exact hr⟩

/-- **Tight characterization** of `rigidTyBeqAt`: `true` exactly when the types
are equal AND fit in `fuel`. Hence its conservative `false` means precisely
`a ≠ b ∨ fuel < rigidTyDepth a` — never a silent collision within the bound. -/
theorem rigidTyBeqAt_true_iff {fuel : Nat} {a b : RigidTy} :
    rigidTyBeqAt fuel a b = true ↔ a = b ∧ rigidTyDepth a ≤ fuel :=
  ⟨fun h => ⟨rigidTyBeqAt_true_sound h, rigidTyBeqAt_true_depth h⟩,
   fun h => h.1 ▸ rigidTyBeqAt_refl_of_depth h.2⟩

/-- Reflexivity holds exactly within the depth bound. -/
theorem rigidTyBeqAt_refl_iff {fuel : Nat} {a : RigidTy} :
    rigidTyBeqAt fuel a a = true ↔ rigidTyDepth a ≤ fuel :=
  ⟨rigidTyBeqAt_true_depth, rigidTyBeqAt_refl_of_depth⟩

/-- **Fuel monotonicity** of `rigidTyBeqAt`. -/
theorem rigidTyBeqAt_mono {fuel fuel' : Nat} {a b : RigidTy} (hLe : fuel ≤ fuel')
    (h : rigidTyBeqAt fuel a b = true) : rigidTyBeqAt fuel' a b = true :=
  rigidTyBeqAt_true_iff.mpr
    ⟨rigidTyBeqAt_true_sound h, Nat.le_trans (rigidTyBeqAt_true_depth h) hLe⟩

theorem rigidTyListBeqWith_mono {e₁ e₂ : RigidTy → RigidTy → Bool}
    (hElem : ∀ a b, e₁ a b = true → e₂ a b = true) :
    ∀ (xs ys : List RigidTy), rigidTyListBeqWith e₁ xs ys = true →
      rigidTyListBeqWith e₂ xs ys = true
  | [], [], h => h
  | [], _ :: _, h => h
  | _ :: _, [], h => h
  | x :: xs, y :: ys, h => by
    have h' : (e₁ x y && rigidTyListBeqWith e₁ xs ys) = true := h
    show (e₂ x y && rigidTyListBeqWith e₂ xs ys) = true
    exact band_true_intro (hElem x y (band_true_left h'))
      (rigidTyListBeqWith_mono hElem xs ys (band_true_right h'))

theorem rigidTyListEqExactWith_mono {e₁ e₂ : RigidTy → RigidTy → Option Bool}
    (hElem : ∀ a b r, e₁ a b = some r → e₂ a b = some r) :
    ∀ (xs ys : List RigidTy) (r : Bool), rigidTyListEqExactWith e₁ xs ys = some r →
      rigidTyListEqExactWith e₂ xs ys = some r
  | [], [], _, h => h
  | [], _ :: _, _, h => h
  | _ :: _, [], _, h => h
  | x :: xs, y :: ys, r, h => by
    have h' : (match e₁ x y with
      | none => none
      | some false => some false
      | some true => rigidTyListEqExactWith e₁ xs ys) = some r := h
    show (match e₂ x y with
      | none => none
      | some false => some false
      | some true => rigidTyListEqExactWith e₂ xs ys) = some r
    cases hE : e₁ x y with
    | none => rw [hE] at h'; cases h'
    | some e =>
      rw [hElem x y e hE]
      rw [hE] at h'
      cases e with
      | false => exact h'
      | true => exact rigidTyListEqExactWith_mono hElem xs ys r h'

theorem rigidTyOptEqExactWith_mono {e₁ e₂ : RigidTy → RigidTy → Option Bool}
    (hElem : ∀ a b r, e₁ a b = some r → e₂ a b = some r) :
    ∀ (x y : Option RigidTy) (r : Bool), rigidTyOptEqExactWith e₁ x y = some r →
      rigidTyOptEqExactWith e₂ x y = some r
  | none, none, _, h => h
  | none, some _, _, h => h
  | some _, none, _, h => h
  | some x, some y, r, h => hElem x y r h

theorem rigidTyEqExactStep_mono {ih₁ ih₂ : RigidTy → RigidTy → Option Bool}
    (hIh : ∀ x y r, ih₁ x y = some r → ih₂ x y = some r) {a b : RigidTy} {r : Bool}
    (h : rigidTyEqExactStep ih₁ a b = some r) : rigidTyEqExactStep ih₂ a b = some r := by
  unfold rigidTyEqExactStep at h ⊢
  cases hT : Nat.beq (rigidTyTag a) (rigidTyTag b) with
  | false =>
    rw [hT] at h
    exact h
  | true =>
    rw [hT] at h
    dsimp only at h ⊢
    cases hS : rigidTyViewScalarsBeq (rigidTyView a) (rigidTyView b) with
    | false =>
      rw [hS] at h
      exact h
    | true =>
      rw [hS] at h
      dsimp only at h ⊢
      cases hC : rigidTyOptEqExactWith ih₁ (rigidTyView a).child (rigidTyView b).child with
      | none => rw [hC] at h; cases h
      | some c =>
        rw [rigidTyOptEqExactWith_mono hIh _ _ c hC]
        rw [hC] at h
        cases c with
        | false => exact h
        | true => exact rigidTyListEqExactWith_mono hIh _ _ r h

theorem rigidTyEqExact_succ_of_some :
    ∀ {fuel : Nat} {a b : RigidTy} {r : Bool},
      rigidTyEqExact fuel a b = some r → rigidTyEqExact (fuel + 1) a b = some r
  | 0, _, _, _, h => by
    rw [rigidTyEqExact_zero] at h
    rw [rigidTyEqExact_succ]
    exact rigidTyEqExactStep_mono (fun _ _ _ hx => by cases hx) h
  | fuel + 1, _, _, _, h => by
    rw [rigidTyEqExact_succ] at h
    rw [rigidTyEqExact_succ]
    exact rigidTyEqExactStep_mono
      (fun _ _ _ hx => rigidTyEqExact_succ_of_some (fuel := fuel) hx) h

/-- **Fuel monotonicity** of `rigidTyEqExact`: once it answers `some r`, it
answers the same `some r` at every larger `fuel` (answers never flip and never
regress to `none`). -/
theorem rigidTyEqExact_mono {fuel fuel' : Nat} {a b : RigidTy} {r : Bool}
    (hLe : fuel ≤ fuel') (h : rigidTyEqExact fuel a b = some r) :
    rigidTyEqExact fuel' a b = some r := by
  induction hLe with
  | refl => exact h
  | step _ ih => exact rigidTyEqExact_succ_of_some ih

/-! ### `List RigidTy` -/

theorem rigidTyListBeqAt_true_sound {fuel : Nat} {xs ys : List RigidTy}
    (h : rigidTyListBeqAt fuel xs ys = true) : xs = ys :=
  rigidTyListBeqWith_true_sound (fun _ _ hx => rigidTyBeqAt_true_sound hx) xs ys h

theorem rigidTyListBeqAt_refl_of_depth {fuel : Nat} {xs : List RigidTy}
    (hDepth : rigidTyListDepth xs ≤ fuel) : rigidTyListBeqAt fuel xs xs = true :=
  rigidTyListBeqWith_refl (fun _ hx => rigidTyBeqAt_refl_of_depth hx) xs hDepth

theorem rigidTyListBeqAt_iff_of_depth {fuel : Nat} {xs ys : List RigidTy}
    (hDepth : rigidTyListDepth xs ≤ fuel) : rigidTyListBeqAt fuel xs ys = true ↔ xs = ys :=
  ⟨rigidTyListBeqAt_true_sound, fun h => h ▸ rigidTyListBeqAt_refl_of_depth hDepth⟩

theorem rigidTyListBeqAt_symm (fuel : Nat) (xs ys : List RigidTy) :
    rigidTyListBeqAt fuel xs ys = rigidTyListBeqAt fuel ys xs :=
  rigidTyListBeqWith_symm (rigidTyBeqAt_symm fuel) xs ys

theorem rigidTyListBeqAt_iff_of_depth_right {fuel : Nat} {xs ys : List RigidTy}
    (hDepth : rigidTyListDepth ys ≤ fuel) : rigidTyListBeqAt fuel xs ys = true ↔ xs = ys := by
  rw [rigidTyListBeqAt_symm]
  exact ⟨fun h => (rigidTyListBeqAt_iff_of_depth hDepth).mp h |>.symm,
    fun h => (rigidTyListBeqAt_iff_of_depth hDepth).mpr h.symm⟩

theorem rigidTyListEqExact_some_iff {fuel : Nat} {xs ys : List RigidTy} {r : Bool}
    (h : rigidTyListEqExact fuel xs ys = some r) : r = true ↔ xs = ys :=
  rigidTyListEqExactWith_sound (fun _ _ _ hx => rigidTyEqExact_some_iff hx) xs ys r h

theorem rigidTyListEqExact_symm (fuel : Nat) (xs ys : List RigidTy) :
    rigidTyListEqExact fuel xs ys = rigidTyListEqExact fuel ys xs :=
  rigidTyListEqExactWith_symm (rigidTyEqExact_symm fuel) xs ys

theorem rigidTyListEqExact_complete {fuel : Nat} {xs ys : List RigidTy}
    (hDepth : rigidTyListDepth xs ≤ fuel) :
    ∃ r, rigidTyListEqExact fuel xs ys = some r ∧ (r = true ↔ xs = ys) := by
  obtain ⟨r, hr⟩ := rigidTyListEqExactWith_isSome
    (fun _ y hx => rigidTyEqExact_isSome_of_depth (fuel := fuel) y hx) xs ys hDepth
  exact ⟨r, hr, rigidTyListEqExact_some_iff hr⟩

theorem rigidTyListEqExact_complete_right {fuel : Nat} {xs ys : List RigidTy}
    (hDepth : rigidTyListDepth ys ≤ fuel) :
    ∃ r, rigidTyListEqExact fuel xs ys = some r ∧ (r = true ↔ xs = ys) := by
  obtain ⟨r, hr, hIff⟩ := rigidTyListEqExact_complete (fuel := fuel) (ys := xs) hDepth
  rw [rigidTyListEqExact_symm]
  exact ⟨r, hr, ⟨fun h => (hIff.mp h).symm, fun h => hIff.mpr h.symm⟩⟩

/-! ### `Ty` -/

/-- **Unconditional positive soundness** of `tyBeqAt` (`kind` and
`layoutIdx`). -/
theorem tyBeqAt_true_sound {fuel : Nat} {a b : Ty} (h : tyBeqAt fuel a b = true) : a = b := by
  cases a with
  | mk ka la =>
    cases b with
    | mk kb lb =>
      unfold tyBeqAt at h
      have hL : la = lb := natBeq_sound (band_true_left h)
      have hK : ka = kb := rigidTyBeqAt_true_sound (band_true_right h)
      subst hL
      subst hK
      rfl

theorem tyBeqAt_refl_of_depth {fuel : Nat} {a : Ty} (hDepth : rigidTyDepth a.kind ≤ fuel) :
    tyBeqAt fuel a a = true :=
  band_true_intro (natBeq_refl a.layoutIdx) (rigidTyBeqAt_refl_of_depth hDepth)

theorem tyBeqAt_iff_of_depth {fuel : Nat} {a b : Ty} (hDepth : rigidTyDepth a.kind ≤ fuel) :
    tyBeqAt fuel a b = true ↔ a = b :=
  ⟨tyBeqAt_true_sound, fun h => h ▸ tyBeqAt_refl_of_depth hDepth⟩

theorem tyBeqAt_symm (fuel : Nat) (a b : Ty) : tyBeqAt fuel a b = tyBeqAt fuel b a := by
  unfold tyBeqAt
  rw [show Nat.beq a.layoutIdx b.layoutIdx = Nat.beq b.layoutIdx a.layoutIdx from
      natBeq_symm a.layoutIdx b.layoutIdx,
    rigidTyBeqAt_symm fuel a.kind b.kind]

theorem tyBeqAt_iff_of_depth_right {fuel : Nat} {a b : Ty} (hDepth : rigidTyDepth b.kind ≤ fuel) :
    tyBeqAt fuel a b = true ↔ a = b := by
  rw [tyBeqAt_symm]
  exact ⟨fun h => (tyBeqAt_iff_of_depth hDepth).mp h |>.symm,
    fun h => (tyBeqAt_iff_of_depth hDepth).mpr h.symm⟩

/-- Exactness of `tyEqExact` in `iff` form. -/
theorem tyEqExact_some_iff {fuel : Nat} {a b : Ty} {r : Bool}
    (h : tyEqExact fuel a b = some r) : r = true ↔ a = b := by
  cases a with
  | mk ka la =>
    cases b with
    | mk kb lb =>
      unfold tyEqExact at h
      dsimp only at h
      cases hL : Nat.beq la lb with
      | false =>
        rw [hL] at h
        cases h
        exact ⟨(fun hf => nomatch hf), fun hEq => by
          injection hEq with _ h2
          subst h2
          rw [show Nat.beq la la = true from natBeq_refl la] at hL
          cases hL⟩
      | true =>
        rw [hL] at h
        have hLe : la = lb := natBeq_sound hL
        have hK := rigidTyEqExact_some_iff h
        subst hLe
        exact ⟨fun hr => by rw [hK.mp hr], fun hEq => by
          injection hEq with h1 _
          exact hK.mpr h1⟩

theorem tyEqExact_symm (fuel : Nat) (a b : Ty) :
    tyEqExact fuel a b = tyEqExact fuel b a := by
  unfold tyEqExact
  rw [show Nat.beq a.layoutIdx b.layoutIdx = Nat.beq b.layoutIdx a.layoutIdx from
      natBeq_symm a.layoutIdx b.layoutIdx,
    rigidTyEqExact_symm fuel a.kind b.kind]

/-- **Unconditional soundness** of `tyEqExact`. -/
theorem tyEqExact_sound {fuel : Nat} {a b : Ty} :
    (tyEqExact fuel a b = some true → a = b) ∧
      (tyEqExact fuel a b = some false → a ≠ b) :=
  ⟨fun h => (tyEqExact_some_iff h).mp rfl,
   fun h hEq => by
    have hT : false = true := (tyEqExact_some_iff h).mpr hEq
    cases hT⟩

/-- **Completeness** of `tyEqExact` within the depth bound of `a.kind`. -/
theorem tyEqExact_complete {fuel : Nat} {a b : Ty} (hDepth : rigidTyDepth a.kind ≤ fuel) :
    ∃ r, tyEqExact fuel a b = some r ∧ (r = true ↔ a = b) := by
  have hSome : ∃ r, tyEqExact fuel a b = some r := by
    unfold tyEqExact
    cases Nat.beq a.layoutIdx b.layoutIdx with
    | false => exact ⟨false, rfl⟩
    | true => exact rigidTyEqExact_isSome_of_depth b.kind hDepth
  obtain ⟨r, hr⟩ := hSome
  exact ⟨r, hr, tyEqExact_some_iff hr⟩

/-- **Right-side completeness** of `tyEqExact` within the depth bound of `b.kind`. -/
theorem tyEqExact_complete_right {fuel : Nat} {a b : Ty} (hDepth : rigidTyDepth b.kind ≤ fuel) :
    ∃ r, tyEqExact fuel a b = some r ∧ (r = true ↔ a = b) := by
  obtain ⟨r, hr, hIff⟩ := tyEqExact_complete (fuel := fuel) (b := a) hDepth
  rw [tyEqExact_symm]
  exact ⟨r, hr, ⟨fun h => (hIff.mp h).symm, fun h => hIff.mpr h.symm⟩⟩

/-! ### Fuel monotonicity and tight characterization (`List RigidTy`, `Ty`) -/

theorem rigidTyListBeqAt_mono {fuel fuel' : Nat} {xs ys : List RigidTy} (hLe : fuel ≤ fuel')
    (h : rigidTyListBeqAt fuel xs ys = true) : rigidTyListBeqAt fuel' xs ys = true :=
  rigidTyListBeqWith_mono (fun _ _ hx => rigidTyBeqAt_mono hLe hx) xs ys h

theorem rigidTyListEqExact_mono {fuel fuel' : Nat} {xs ys : List RigidTy} {r : Bool}
    (hLe : fuel ≤ fuel') (h : rigidTyListEqExact fuel xs ys = some r) :
    rigidTyListEqExact fuel' xs ys = some r :=
  rigidTyListEqExactWith_mono (fun _ _ _ hx => rigidTyEqExact_mono hLe hx) xs ys r h

/-- A `true` answer of `rigidTyListBeqAt` certifies the list's depth bound. -/
theorem rigidTyListBeqAt_true_depth {fuel : Nat} {xs ys : List RigidTy}
    (h : rigidTyListBeqAt fuel xs ys = true) : rigidTyListDepth xs ≤ fuel :=
  rigidTyListBeqWith_true_depth (fun _ _ hx => rigidTyBeqAt_true_depth hx) xs ys h

/-- **Tight characterization** of `rigidTyListBeqAt`. -/
theorem rigidTyListBeqAt_true_iff {fuel : Nat} {xs ys : List RigidTy} :
    rigidTyListBeqAt fuel xs ys = true ↔ xs = ys ∧ rigidTyListDepth xs ≤ fuel :=
  ⟨fun h => ⟨rigidTyListBeqAt_true_sound h, rigidTyListBeqAt_true_depth h⟩,
   fun h => h.1 ▸ rigidTyListBeqAt_refl_of_depth h.2⟩

theorem rigidTyListBeqAt_refl_iff {fuel : Nat} {xs : List RigidTy} :
    rigidTyListBeqAt fuel xs xs = true ↔ rigidTyListDepth xs ≤ fuel :=
  ⟨rigidTyListBeqAt_true_depth, rigidTyListBeqAt_refl_of_depth⟩

/-- **Tight completeness** of `rigidTyListEqExact` (`rigidTyListDepth xs ≤ fuel + 1`). -/
theorem rigidTyListEqExact_complete_succ {fuel : Nat} {xs ys : List RigidTy}
    (hDepth : rigidTyListDepth xs ≤ fuel + 1) :
    ∃ r, rigidTyListEqExact fuel xs ys = some r ∧ (r = true ↔ xs = ys) := by
  obtain ⟨r, hr⟩ := rigidTyListEqExactWith_isSome
    (fun _ y hx => rigidTyEqExact_isSome_of_depth_succ (fuel := fuel) y hx) xs ys hDepth
  exact ⟨r, hr, rigidTyListEqExact_some_iff hr⟩

theorem rigidTyListEqExact_complete_succ_right {fuel : Nat} {xs ys : List RigidTy}
    (hDepth : rigidTyListDepth ys ≤ fuel + 1) :
    ∃ r, rigidTyListEqExact fuel xs ys = some r ∧ (r = true ↔ xs = ys) := by
  obtain ⟨r, hr, hIff⟩ := rigidTyListEqExact_complete_succ (fuel := fuel) (ys := xs) hDepth
  rw [rigidTyListEqExact_symm]
  exact ⟨r, hr, ⟨fun h => (hIff.mp h).symm, fun h => hIff.mpr h.symm⟩⟩

theorem rigidTyListEqExact_true_depth {fuel : Nat} {xs ys : List RigidTy}
    (h : rigidTyListEqExact fuel xs ys = some true) : rigidTyListDepth xs ≤ fuel + 1 :=
  rigidTyListEqExactWith_true_depth (fun _ _ hx => rigidTyEqExact_true_depth hx) xs ys h

theorem rigidTyListEqExact_true_iff {fuel : Nat} {xs ys : List RigidTy} :
    rigidTyListEqExact fuel xs ys = some true ↔ xs = ys ∧ rigidTyListDepth xs ≤ fuel + 1 :=
  ⟨fun h => ⟨(rigidTyListEqExact_some_iff h).mp rfl, rigidTyListEqExact_true_depth h⟩,
   fun h => by
     obtain ⟨r, hr, hIff⟩ := rigidTyListEqExact_complete_succ (ys := ys) h.2
     rw [hIff.mpr h.1] at hr
     exact hr⟩

theorem tyBeqAt_true_depth {fuel : Nat} {a b : Ty} (h : tyBeqAt fuel a b = true) :
    rigidTyDepth a.kind ≤ fuel := by
  unfold tyBeqAt at h
  exact rigidTyBeqAt_true_depth (band_true_right h)

/-- **Tight characterization** of `tyBeqAt`. -/
theorem tyBeqAt_true_iff {fuel : Nat} {a b : Ty} :
    tyBeqAt fuel a b = true ↔ a = b ∧ rigidTyDepth a.kind ≤ fuel :=
  ⟨fun h => ⟨tyBeqAt_true_sound h, tyBeqAt_true_depth h⟩,
   fun h => h.1 ▸ tyBeqAt_refl_of_depth h.2⟩

theorem tyBeqAt_mono {fuel fuel' : Nat} {a b : Ty} (hLe : fuel ≤ fuel')
    (h : tyBeqAt fuel a b = true) : tyBeqAt fuel' a b = true :=
  tyBeqAt_true_iff.mpr ⟨tyBeqAt_true_sound h, Nat.le_trans (tyBeqAt_true_depth h) hLe⟩

/-- **Tight completeness** of `tyEqExact` (`rigidTyDepth a.kind ≤ fuel + 1`). -/
theorem tyEqExact_complete_succ {fuel : Nat} {a b : Ty}
    (hDepth : rigidTyDepth a.kind ≤ fuel + 1) :
    ∃ r, tyEqExact fuel a b = some r ∧ (r = true ↔ a = b) := by
  have hSome : ∃ r, tyEqExact fuel a b = some r := by
    unfold tyEqExact
    cases Nat.beq a.layoutIdx b.layoutIdx with
    | false => exact ⟨false, rfl⟩
    | true => exact rigidTyEqExact_isSome_of_depth_succ b.kind hDepth
  obtain ⟨r, hr⟩ := hSome
  exact ⟨r, hr, tyEqExact_some_iff hr⟩

theorem tyEqExact_complete_succ_right {fuel : Nat} {a b : Ty}
    (hDepth : rigidTyDepth b.kind ≤ fuel + 1) :
    ∃ r, tyEqExact fuel a b = some r ∧ (r = true ↔ a = b) := by
  obtain ⟨r, hr, hIff⟩ := tyEqExact_complete_succ (fuel := fuel) (b := a) hDepth
  rw [tyEqExact_symm]
  exact ⟨r, hr, ⟨fun h => (hIff.mp h).symm, fun h => hIff.mpr h.symm⟩⟩

theorem tyEqExact_true_depth {fuel : Nat} {a b : Ty}
    (h : tyEqExact fuel a b = some true) : rigidTyDepth a.kind ≤ fuel + 1 := by
  unfold tyEqExact at h
  cases hL : Nat.beq a.layoutIdx b.layoutIdx with
  | false => rw [hL] at h; cases h
  | true =>
    rw [hL] at h
    exact rigidTyEqExact_true_depth h

/-- **Tight positive characterization** of `tyEqExact`. -/
theorem tyEqExact_true_iff {fuel : Nat} {a b : Ty} :
    tyEqExact fuel a b = some true ↔ a = b ∧ rigidTyDepth a.kind ≤ fuel + 1 :=
  ⟨fun h => ⟨tyEqExact_sound.1 h, tyEqExact_true_depth h⟩,
   fun h => by
     obtain ⟨r, hr, hIff⟩ := tyEqExact_complete_succ (b := b) h.2
     rw [hIff.mpr h.1] at hr
     exact hr⟩

theorem tyEqExact_mono {fuel fuel' : Nat} {a b : Ty} {r : Bool} (hLe : fuel ≤ fuel')
    (h : tyEqExact fuel a b = some r) : tyEqExact fuel' a b = some r := by
  unfold tyEqExact at h ⊢
  cases hL : Nat.beq a.layoutIdx b.layoutIdx with
  | false =>
    rw [hL] at h
    exact h
  | true =>
    rw [hL] at h
    exact rigidTyEqExact_mono hLe h

/-! ## 8. Reflection Canaries (All 21 `RigidTy` Constructors) -/

/-- One representative of every `RigidTy` constructor, in declaration order,
plus payload-, child-, and children-distinguished variants of the same
constructor, so computable reflection checks cover the full AST surface. -/
def sampleRigidTys : List RigidTy :=
  [ .param 0 "T"
  , .alias "core::iter::Iterator::Item" [.param 0 "T"]
  , .bool
  , .char
  , .int .i32
  , .uint .u8
  , .float .f64
  , .never
  , .str
  , .tuple [.bool, .uint .u16]
  , .array (.uint .u8) 4
  , .slice (.uint .u8)
  , .ref .not (.slice (.uint .u8))
  , .rawPtr .mut (.int .i64)
  , .adt "core::option::Option" [.uint .u32]
  , .fnDef "canary::bump" []
  , .fnPtr [.uint .u8, .bool] (.uint .u8) .safe .rust
  , .closure "canary::main::{closure#0}" [.ref .mut (.uint .u8)]
  , .dynamic "core::fmt::Debug"
  , .foreign "canary::Opaque"
  , .other "{type error}"
  -- Same-constructor variants differing in exactly one payload / child field.
  , .param 1 "T"
  , .param 0 "U"
  , .alias "core::iter::Iterator::Item" [.param 0 "U"]
  , .int .i64
  , .uint .usize
  , .float .f32
  , .tuple [.bool]
  , .array (.uint .u8) 5
  , .array (.uint .u16) 4
  , .ref .mut (.slice (.uint .u8))
  , .rawPtr .not (.int .i64)
  , .adt "core::option::Option" [.uint .u64]
  , .adt "core::result::Result" [.uint .u32]
  , .fnDef "canary::bump" [.bool]
  , .fnPtr [.uint .u8, .bool] (.uint .u8) .unsafe_ .rust
  , .fnPtr [.uint .u8, .bool] (.uint .u8) .safe .c
  , .fnPtr [.uint .u8, .bool] (.uint .u8) .safe (.other "vectorcall")
  , .fnPtr [.uint .u8, .bool] (.uint .u8) .safe (.other "stdcall")
  , .fnPtr [.uint .u8, .bool] (.uint .u8) .safe .rustIntrinsic
  , .fnPtr [.uint .u8] (.uint .u8) .safe .rust
  , .fnPtr [.uint .u8, .bool] .bool .safe .rust
  , .dynamic "core::fmt::Display"
  , .foreign "canary::Opaque2"
  , .other "{closure}" ]

/-- Pairwise check: element `i` equals element `j` exactly when `i = j`, under
both `rigidTyBeqAt fuel` and `rigidTyEqExact fuel` (in both argument orders,
through the outer and the inner index). -/
def checkPairwiseMatrix (fuel : Nat) (tys : List RigidTy) : Bool :=
  let indexed := tys.zip (List.range tys.length)
  indexed.all (fun ti =>
    indexed.all (fun tj =>
      let expect := Nat.beq ti.2 tj.2
      boolBeq (rigidTyBeqAt fuel ti.1 tj.1) expect &&
        (match rigidTyEqExact fuel ti.1 tj.1 with
         | some r => boolBeq r expect
         | none => false)))

/-- Constructor tags of the first 21 samples are `0, 1, ..., 20`: every
constructor of `RigidTy` is represented, in declaration order. -/
theorem canary_sampleRigidTys_cover_all_constructors :
    (sampleRigidTys.take 21).map rigidTyTag =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] := rfl

/-- Upper-triangular check of a binary boolean predicate over a list
(diagonal + pairs `(i, j)` with `i < j`; `List.foldr`, zero `._unsafe_rec`). -/
def checkUpperByAux {α : Type} (p : α → α → Bool) (xs : List α) : Bool × List α :=
  List.foldr
    (fun x (acc : Bool × List α) =>
      (p x x && (acc.2.all (fun y => p x y) && acc.1), x :: acc.2))
    (true, []) xs

def checkUpperBy {α : Type} (p : α → α → Bool) (xs : List α) : Bool :=
  (checkUpperByAux p xs).1

private theorem checkUpperByAux_snd {α : Type} (p : α → α → Bool) :
    ∀ xs : List α, (checkUpperByAux p xs).2 = xs
  | [] => rfl
  | x :: rest => congrArg (List.cons x) (checkUpperByAux_snd p rest)

private theorem list_all_iff {α : Type} (f : α → Bool) :
    ∀ xs : List α, xs.all f = true ↔ ∀ x, x ∈ xs → f x = true
  | [] => ⟨(fun _ _ h => nomatch h), (fun _ => rfl)⟩
  | x :: xs => by
    have ih := list_all_iff f xs
    refine ⟨fun h y hy => ?_, fun h => ?_⟩
    · have h' : (f x && xs.all f) = true := h
      cases hy with
      | head => exact band_true_left h'
      | tail _ hy' => exact ih.mp (band_true_right h') y hy'
    · show (f x && xs.all f) = true
      exact band_true_intro (h x (List.Mem.head _)) (ih.mpr (fun y hy => h y (List.Mem.tail _ hy)))

private theorem checkUpperBy_sound {α : Type} {p : α → α → Bool}
    (hSymm : ∀ x y, p x y = p y x) :
    ∀ {xs : List α}, checkUpperBy p xs = true → ∀ x y, x ∈ xs → y ∈ xs → p x y = true
  | [], _, _, _, hx, _ => nomatch hx
  | a :: rest, h, x, y, hx, hy => by
    have h' : (p a a && ((checkUpperByAux p rest).2.all (fun z => p a z) &&
        checkUpperBy p rest)) = true := h
    rw [checkUpperByAux_snd p rest] at h'
    have hDiag := band_true_left h'
    have hRest := band_true_right h'
    have hRow := (list_all_iff (fun z => p a z) rest).mp (band_true_left hRest)
    have hSub := checkUpperBy_sound hSymm (band_true_right hRest)
    cases hx with
    | head =>
      cases hy with
      | head => exact hDiag
      | tail _ hy' => exact hRow y hy'
    | tail _ hx' =>
      cases hy with
      | head => rw [hSymm x a]; exact hRow x hx'
      | tail _ hy' => exact hSub x y hx' hy'

/-- Upper-triangular reflection check for `rigidTyBeqAt 3` across all 45 sample
types (`1035` pairs, `rfl` within 5000 heartbeats). -/
theorem canary_sampleRigidTys_upper_beq :
    checkUpperBy (fun ti tj => boolBeq (rigidTyBeqAt 3 ti.1 tj.1) (Nat.beq ti.2 tj.2))
      (sampleRigidTys.zip (List.range sampleRigidTys.length)) = true := rfl

/-- Upper-triangular reflection check for `rigidTyEqExact 3` across all 45
sample types (`1035` pairs, `rfl` within 5000 heartbeats). -/
theorem canary_sampleRigidTys_upper_exact :
    checkUpperBy
      (fun ti tj =>
        match rigidTyEqExact 3 ti.1 tj.1 with
        | some r => boolBeq r (Nat.beq ti.2 tj.2)
        | none => false)
      (sampleRigidTys.zip (List.range sampleRigidTys.length)) = true := rfl

/-- All `45 × 45` sample pairs (all 21 constructors, pairwise distinct, plus
single-field variants) are decided exactly by both `rigidTyBeqAt 3` and
`rigidTyEqExact 3`, in BOTH argument orders (combining the two upper-triangular
kernel reflection checks with `rigidTyBeqAt_symm` and `rigidTyEqExact_symm`). -/
theorem canary_sampleRigidTys_pairwise : checkPairwiseMatrix 3 sampleRigidTys = true := by
  unfold checkPairwiseMatrix
  have hBeq := checkUpperBy_sound
    (p := fun ti tj : RigidTy × Nat => boolBeq (rigidTyBeqAt 3 ti.1 tj.1) (Nat.beq ti.2 tj.2))
    (fun x y => by
      rw [rigidTyBeqAt_symm 3 x.1 y.1,
        show Nat.beq x.2 y.2 = Nat.beq y.2 x.2 from natBeq_symm x.2 y.2])
    canary_sampleRigidTys_upper_beq
  have hExact := checkUpperBy_sound
    (p := fun ti tj : RigidTy × Nat =>
      match rigidTyEqExact 3 ti.1 tj.1 with
      | some r => boolBeq r (Nat.beq ti.2 tj.2)
      | none => false)
    (fun x y => by
      rw [rigidTyEqExact_symm 3 x.1 y.1,
        show Nat.beq x.2 y.2 = Nat.beq y.2 x.2 from natBeq_symm x.2 y.2])
    canary_sampleRigidTys_upper_exact
  exact (list_all_iff _ _).mpr (fun ti hti => (list_all_iff _ _).mpr (fun tj htj =>
    band_true_intro (hBeq ti tj hti htj) (hExact ti tj hti htj)))

/-- Every sample fits in depth `3` (so `rigidTyBeqAt_iff_of_depth` and
`rigidTyEqExact_complete` apply to it at `fuel = 3`), and the deepest has depth
exactly `3`. -/
theorem canary_sampleRigidTys_depth :
    sampleRigidTys.all (fun t => Nat.ble (rigidTyDepth t) 3) = true ∧
      rigidTyDepth (.ref .not (.slice (.uint .u8))) = 3 := ⟨rfl, rfl⟩

/-- Pure `@Acc.rec` depth agrees with `rigidTyFitsAt` across every sample by
kernel reduction (`rfl`), with zero compiler overrides. -/
theorem canary_depth_and_fitsAt :
    rigidTyDepth (.ref .not (.slice (.uint .u8))) = 3 ∧
    rigidTyListDepth [.bool, .slice .bool] = 2 ∧
    rigidTyListDepth [] = 0 ∧
    sampleRigidTys.all (fun t => rigidTyFitsAt (rigidTyDepth t) t) = true ∧
    rigidTyFitsAt 2 (.ref .not (.slice (.uint .u8))) = false ∧
    rigidTyFitsAt 3 (.ref .not (.slice (.uint .u8))) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every constructor of every primitive enum is distinguished from every
other, and equal to itself. -/
theorem canary_primitive_enums :
    (let us : List UintTy := [.u8, .u16, .u32, .u64, .u128, .usize]
     (us.zip (List.range 6)).all (fun a => (us.zip (List.range 6)).all (fun b =>
       boolBeq (uintTyBeq a.1 b.1) (Nat.beq a.2 b.2)))) = true ∧
    (let is : List IntTy := [.i8, .i16, .i32, .i64, .i128, .isize]
     (is.zip (List.range 6)).all (fun a => (is.zip (List.range 6)).all (fun b =>
       boolBeq (intTyBeq a.1 b.1) (Nat.beq a.2 b.2)))) = true ∧
    (let fs : List FloatTy := [.f16, .f32, .f64, .f128]
     (fs.zip (List.range 4)).all (fun a => (fs.zip (List.range 4)).all (fun b =>
       boolBeq (floatTyBeq a.1 b.1) (Nat.beq a.2 b.2)))) = true ∧
    (let ms : List Mutability := [.not, .mut]
     (ms.zip (List.range 2)).all (fun a => (ms.zip (List.range 2)).all (fun b =>
       boolBeq (mutabilityBeq a.1 b.1) (Nat.beq a.2 b.2)))) = true ∧
    (let ss : List Safety := [.safe, .unsafe_]
     (ss.zip (List.range 2)).all (fun a => (ss.zip (List.range 2)).all (fun b =>
       boolBeq (safetyBeq a.1 b.1) (Nat.beq a.2 b.2)))) = true ∧
    (let cs : List CallConv := [.rust, .c, .rustIntrinsic, .other "vectorcall", .other "stdcall"]
     (cs.zip (List.range 5)).all (fun a => (cs.zip (List.range 5)).all (fun b =>
       boolBeq (callConvBeq a.1 b.1) (Nat.beq a.2 b.2)))) = true ∧
    stringBeq "canary::bump" "canary::bump" = true ∧
    stringBeq "canary::bump" "canary::bumq" = false ∧
    stringBeq "" "a" = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Depth exhaustion: `rigidTyBeqAt` fails closed to `false`, `rigidTyEqExact`
answers `none` exactly when `fuel` runs out below matching constructors, and
still decides leaf types, mismatched constructors, and mismatched payloads at
`fuel = 0`. -/
theorem canary_depth_exhaustion :
    rigidTyBeqAt 0 .bool .bool = false ∧
    rigidTyBeqAt 0 (.slice .bool) (.slice .bool) = false ∧
    rigidTyBeqAt 1 (.slice .bool) (.slice .bool) = false ∧
    rigidTyBeqAt 2 (.slice .bool) (.slice .bool) = true ∧
    rigidTyBeqAt 2 (.slice (.slice .bool)) (.slice (.slice .bool)) = false ∧
    rigidTyBeqAt 3 (.slice (.slice .bool)) (.slice (.slice .bool)) = true ∧
    rigidTyEqExact 0 (.slice .bool) (.slice .bool) = none ∧
    rigidTyEqExact 0 (.tuple [.bool]) (.tuple [.bool]) = none ∧
    rigidTyEqExact 0 (.fnPtr [] .bool .safe .rust) (.fnPtr [] .bool .safe .rust) = none ∧
    rigidTyEqExact 1 (.slice (.slice .bool)) (.slice (.slice .bool)) = none ∧
    rigidTyEqExact 2 (.slice (.slice .bool)) (.slice (.slice .bool)) = some true ∧
    rigidTyEqExact 2 (.slice (.slice .bool)) (.slice (.slice .char)) = some false ∧
    rigidTyEqExact 0 .bool .bool = some true ∧
    rigidTyEqExact 0 (.slice .bool) .bool = some false ∧
    rigidTyEqExact 0 (.array .bool 3) (.array .bool 4) = some false ∧
    rigidTyEqExact 0 (.ref .not .bool) (.ref .mut .bool) = some false ∧
    rigidTyEqExact 0 (.tuple []) (.tuple []) = some true ∧
    rigidTyEqExact 0 (.tuple []) (.tuple [.bool]) = some false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Ty` equality compares both `kind` and `layoutIdx`: a `layoutIdx` mismatch
is a definite disequality at any `fuel` (even `0`), a `kind` mismatch is
decided within the depth bound, and depth exhaustion yields `false` / `none`. -/
theorem canary_ty_layoutIdx_and_kind :
    tyBeqAt 2 ⟨.slice (.uint .u8), 3⟩ ⟨.slice (.uint .u8), 3⟩ = true ∧
    tyBeqAt 2 ⟨.slice (.uint .u8), 3⟩ ⟨.slice (.uint .u8), 4⟩ = false ∧
    tyBeqAt 2 ⟨.slice (.uint .u8), 3⟩ ⟨.slice (.uint .u16), 3⟩ = false ∧
    tyBeqAt 1 ⟨.slice (.uint .u8), 3⟩ ⟨.slice (.uint .u8), 3⟩ = false ∧
    tyEqExact 2 ⟨.slice (.uint .u8), 3⟩ ⟨.slice (.uint .u8), 3⟩ = some true ∧
    tyEqExact 0 ⟨.slice (.uint .u8), 3⟩ ⟨.slice (.uint .u8), 4⟩ = some false ∧
    tyEqExact 2 ⟨.slice (.uint .u8), 3⟩ ⟨.slice (.uint .u16), 3⟩ = some false ∧
    tyEqExact 0 ⟨.slice (.uint .u8), 3⟩ ⟨.slice (.uint .u8), 3⟩ = none ∧
    rigidTyListBeqAt 2 [.uint .u8, .slice .bool] [.uint .u8, .slice .bool] = true ∧
    rigidTyListBeqAt 2 [.uint .u8, .slice .bool] [.uint .u8] = false ∧
    rigidTyListEqExact 0 [.uint .u8, .slice .bool] [.uint .u8, .slice .bool] = none ∧
    rigidTyListEqExact 1 [.uint .u8, .slice .bool] [.uint .u16, .slice .bool] = some false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The exactness theorems applied end to end: a kernel-evaluated `true` /
`some false` yields a propositional (dis)equality of types. -/
theorem canary_exactness_applied :
    (RigidTy.ref .not (.slice (.uint .u8)) = .ref .not (.slice (.uint .u8))) ∧
    (RigidTy.ref .not (.slice (.uint .u8)) ≠ .ref .mut (.slice (.uint .u8))) ∧
    ((⟨.uint .u8, 0⟩ : Ty) ≠ ⟨.uint .u8, 1⟩) :=
  ⟨rigidTyBeqAt_true_sound (fuel := 3) rfl,
   (rigidTyEqExact_sound (fuel := 3)).2 rfl,
   (tyEqExact_sound (fuel := 0)).2 rfl⟩

/-- **Symbolic-fuel canaries** (not provable by evaluation alone): a mismatch
decided at `fuel = 0` is decided at EVERY fuel (`rigidTyEqExact_mono`,
`tyEqExact_mono`); a depth-2 type is `rigidTyBeqAt`-reflexive exactly from
`fuel = 2` on (`rigidTyBeqAt_refl_iff`) and `rigidTyEqExact`-positive from
`fuel = 1` on (`rigidTyEqExact_true_iff`, `tyEqExact_true_iff`); and equality
established at `fuel = 2` persists at every larger fuel (`rigidTyBeqAt_mono`). -/
theorem canary_fuel_monotone :
    (∀ fuel, rigidTyEqExact fuel (.ref .not .bool) (.rawPtr .not .bool) = some false) ∧
    (∀ fuel, tyEqExact fuel { kind := .tuple [.bool], layoutIdx := 1 }
      { kind := .tuple [.bool], layoutIdx := 2 } = some false) ∧
    (∀ fuel, rigidTyBeqAt fuel (.ref .not .bool) (.ref .not .bool) = true ↔ 2 ≤ fuel) ∧
    (∀ fuel, 2 ≤ fuel → rigidTyBeqAt fuel (.ref .not .bool) (.ref .not .bool) = true) ∧
    (∀ fuel, rigidTyEqExact fuel (.ref .not .bool) (.ref .not .bool) = some true ↔
      2 ≤ fuel + 1) ∧
    (∀ fuel, tyEqExact fuel ⟨.ref .not .bool, 0⟩ ⟨.ref .not .bool, 0⟩ = some true ↔
      2 ≤ fuel + 1) :=
  ⟨fun fuel => rigidTyEqExact_mono (Nat.zero_le fuel) rfl,
   fun fuel => tyEqExact_mono (Nat.zero_le fuel) rfl,
   fun _ => rigidTyBeqAt_refl_iff,
   fun _ hLe => rigidTyBeqAt_mono hLe rfl,
   fun _ => ⟨fun h => (rigidTyEqExact_true_iff.mp h).2,
     fun hLe => rigidTyEqExact_true_iff.mpr ⟨rfl, hLe⟩⟩,
   fun _ => ⟨fun h => (tyEqExact_true_iff.mp h).2,
     fun hLe => tyEqExact_true_iff.mpr ⟨rfl, hLe⟩⟩⟩

end Anneal.MirTyEqV2026
