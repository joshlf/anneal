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
import Init.Control.Except
import Trusted
import Anneal.Firewall
import Anneal.InitLemmas
import Anneal.MirTyEqV2026
import Anneal.Framework.StepWp
import Anneal.ConjunctiveWp.WlpV2026
import Anneal.StepBound.StepBoundV2026
import Anneal.Generic.MemFrameExtV2026
import Anneal.MirWp.ReturnMemAndLeBytesV2026
import Anneal.MirWp.StepShieldV2026
import Anneal.MirSymExec.ChunkedCallV2026
import Anneal.MirSymExec.SymTreeV2026

/-!
# Universal `V2026_06_01` Return-Safety & Modular Cutpoint Symbolic Executor
(`Anneal.MirSymExec.CutpointExecV2026`)

Converges universal entry/return-safety confinement lemmas and a two-stage
syntax-directed cutpoint symbolic executor directly onto unmodified
`Trusted.Rustc.V2026_06_01.MirSemantics` (`stepMirFn`, `v2026Step`, `evalStmt`,
`evalRvalue`, `evalTerminator`, `disableFrameBorrows`):

1. **Universal Return-Safety & Caller-Memory Confinement:**
   Computable `@Value.rec` collectors (`valuePtrsV2026`, `valueAllocIdsV2026`,
   `valueLocalRefTargetsV2026`, `valueHasNoUninitV2026`) and universal
   confinement theorems (`valueConfinedToGlobals_of_entry_valid`,
   `hasEscapingRodataPtr_entry_false`,
   `valueNoFrameDanglingPtr_of_entry_callerLocals`, structural closure across
   aggregates and `evalRvalue .ref` reborrows, plus negative counterexample
   refutations).
2. **Stage A — Syntax-Directed Cutpoint Tree Builder (`cutExecTreeV2026`):**
   Pure `@Nat.rec` single-frame symbolic executor over `CapturedMir` supporting
   `.assign` (`.use`, `.ref` deref-reborrow, `.unaryOp .not`, `.aggregate`),
   `.storageLive`, `.storageDead`, `.nop`, `.retag`, `.goto`, `.return_`,
   `.switchInt` (`.splitBool` / `.splitSwitch`), `.assert`, and declared
   `.cutBlock` / `.cutCall` cutpoints, failing closed via `CutSymErrV2026`.
3. **Stage B — Compositional Soundness & Bridges:**
   Continuation-passing obligation discharge (`cutObsHoldV2026`),
   `CutSymTreeHoldsV2026`, `cutExecTreeV2026_sound`, its resumable form
   `cutExecTreeV2026_sound_run` (running invariant `CutRunMemInvV2026`, valid
   in the root frame after an inlined call returns) and its
   accumulator-general form `cutExecTreeV2026_sound_acc`, direct `SymTreeV2026`
   continuation bridge (`cutExecTreeV2026_with_symTree_cont`), ergonomic
   one-shot combinators (`cutExecV2026_identity_verified`,
   `cutExecV2026_aggregate_verified`), and bridges into `ExecWithinStepsV2026`,
   `ExecStatefulWithinStepsV2026`, `MirWpConverges`, `VerificationResult`, and
   `StatefulVerificationResult`.

Every definition is computable with zero `._unsafe_rec` and zero
`_sparseCasesOn`. Every core theorem depends on at most `[propext]`; only the
explicitly named thin `*_verificationResult` / `*_statefulVerificationResult`
bridges inherit `Quot.sound`.
-/

namespace Anneal.MirSymExec.CutpointExecV2026

open Trusted.Effect
open Trusted.Sequence
open Trusted.VerificationResult
open Trusted.Rustc.V2026_06_01.Layout
open Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics
open Anneal.Firewall
open Anneal.InitLemmas
open Anneal.MirFuelFree
open Anneal.MirTyEqV2026
open Anneal.Framework.StepWp
open Anneal.ConjunctiveWp
open Anneal.StepBound
open Anneal.Rustc.V2026_06_01.SymbolicEval (mirNormalPost)
open Anneal.Generic
open Anneal.MirWp
open Anneal.MirSymExec.ChunkedCallV2026
open Anneal.MirSymExec.SymTreeV2026

/-! ## Part I: Universal `V2026_06_01` Value Collectors & Confinement -/

/-- Direct immediate-subterm relation on `Value ⊕ List Value` for pure
`@Acc.rec` structural recursion with zero `._unsafe_rec` and zero
`_sparseCasesOn`. -/
inductive ValueSubV2026 :
    Sum Value (List Value) → Sum Value (List Value) → Prop where
  | aggFields (vIdx : VariantIdx) (fs : List Value) :
      ValueSubV2026 (.inr fs) (.inl (.aggregate vIdx fs))
  | consHead (v : Value) (vs : List Value) :
      ValueSubV2026 (.inl v) (.inr (v :: vs))
  | consTail (v : Value) (vs : List Value) :
      ValueSubV2026 (.inr vs) (.inr (v :: vs))

/-- Transparent accessibility proof for `Value` under `ValueSubV2026` (erased
at runtime since `Acc` lives in `Prop`, definitionally reducible in kernel). -/
abbrev valueSubAccV2026 : (v : Value) → Acc ValueSubV2026 (.inl v) :=
  @Value.rec
    (fun v => Acc ValueSubV2026 (.inl v))
    (fun vs => Acc ValueSubV2026 (.inr vs))
    (Acc.intro _ (fun _ h => nomatch h))
    (fun _ => Acc.intro _ (fun _ h => nomatch h))
    (fun _ _ => Acc.intro _ (fun _ h => nomatch h))
    (fun _ _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (Acc.intro _ (fun _ h => nomatch h))
    (Acc.intro _ (fun _ h => nomatch h))
    (fun _ _ ihH ihT => Acc.intro _ (fun _ h => by
      cases h with
      | consHead => exact ihH
      | consTail => exact ihT))

/-- Transparent accessibility proof for `List Value` under `ValueSubV2026`. -/
abbrev valueListSubAccV2026 : (vs : List Value) → Acc ValueSubV2026 (.inr vs) :=
  @Value.rec_1
    (fun v => Acc ValueSubV2026 (.inl v))
    (fun vs => Acc ValueSubV2026 (.inr vs))
    (Acc.intro _ (fun _ h => nomatch h))
    (fun _ => Acc.intro _ (fun _ h => nomatch h))
    (fun _ _ => Acc.intro _ (fun _ h => nomatch h))
    (fun _ _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (Acc.intro _ (fun _ h => nomatch h))
    (Acc.intro _ (fun _ h => nomatch h))
    (fun _ _ ihH ihT => Acc.intro _ (fun _ h => by
      cases h with
      | consHead => exact ihH
      | consTail => exact ihT))

private def valuePtrsAuxV2026 (x : Sum Value (List Value))
    (h : Acc ValueSubV2026 x) : List ProvenancePtr :=
  @Acc.rec (Sum Value (List Value)) ValueSubV2026 (fun _ _ => List ProvenancePtr)
    (fun cur _ ih =>
      match cur with
      | .inl v =>
        match v with
        | .unit => []
        | .scalar _ => []
        | .ptr p _ => [p]
        | .aggregate vIdx fs => ih (.inr fs) (.aggFields vIdx fs)
        | .uninit => []
      | .inr vs =>
        match vs with
        | [] => []
        | v :: rest =>
          ih (.inl v) (.consHead v rest) ++ ih (.inr rest) (.consTail v rest))
    x h

/-- Total computable collector of all `ProvenancePtr` occurrences inside a
`Value` (`@Acc.rec` over `ValueSubV2026`, zero `._unsafe_rec`, zero
`_sparseCasesOn`). -/
def valuePtrsV2026 (v : Value) : List ProvenancePtr :=
  valuePtrsAuxV2026 (.inl v) (valueSubAccV2026 v)

/-- Total computable collector of all `ProvenancePtr` occurrences inside a
`List Value` (`@Acc.rec` over `ValueSubV2026`, zero `._unsafe_rec`). -/
def valueListPtrsV2026 (vs : List Value) : List ProvenancePtr :=
  valuePtrsAuxV2026 (.inr vs) (valueListSubAccV2026 vs)

theorem valuePtrsV2026_unit : valuePtrsV2026 .unit = [] := rfl
theorem valuePtrsV2026_scalar (sc : ScalarInt) :
    valuePtrsV2026 (.scalar sc) = [] := rfl
theorem valuePtrsV2026_ptr (p : ProvenancePtr) (sz : Nat) :
    valuePtrsV2026 (.ptr p sz) = [p] := rfl
theorem valuePtrsV2026_uninit : valuePtrsV2026 .uninit = [] := rfl
theorem valuePtrsV2026_aggregate (vIdx : VariantIdx) (fs : List Value) :
    valuePtrsV2026 (.aggregate vIdx fs) = valueListPtrsV2026 fs := rfl
theorem valueListPtrsV2026_nil : valueListPtrsV2026 [] = [] := rfl
theorem valueListPtrsV2026_cons (v : Value) (vs : List Value) :
    valueListPtrsV2026 (v :: vs) =
      valuePtrsV2026 v ++ valueListPtrsV2026 vs := rfl

private theorem list_mem_append_iff {α : Type} {x : α} :
    ∀ {xs ys : List α}, x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys
  | [], _ => ⟨fun h => Or.inr h, fun h => match h with | Or.inl h0 => nomatch h0 | Or.inr h1 => h1⟩
  | a :: rest, ys => by
    constructor
    · intro h
      cases h with
      | head _ => exact Or.inl (.head _)
      | tail _ hIn =>
        cases (list_mem_append_iff (xs := rest) (ys := ys)).mp hIn with
        | inl h1 => exact Or.inl (.tail _ h1)
        | inr h2 => exact Or.inr h2
    · intro h
      cases h with
      | inl h1 =>
        cases h1 with
        | head _ => exact .head _
        | tail _ hIn =>
          exact .tail a ((list_mem_append_iff (xs := rest) (ys := ys)).mpr (Or.inl hIn))
      | inr h2 =>
        exact .tail a ((list_mem_append_iff (xs := rest) (ys := ys)).mpr (Or.inr h2))

theorem mem_valueListPtrsV2026_iff {p : ProvenancePtr} :
    ∀ {vs : List Value},
      p ∈ valueListPtrsV2026 vs ↔ ∃ v, v ∈ vs ∧ p ∈ valuePtrsV2026 v
  | [] =>
    Iff.intro (fun h => nomatch h) (fun ⟨_, hMem, _⟩ => nomatch hMem)
  | v :: rest => by
    rw [valueListPtrsV2026_cons, list_mem_append_iff]
    constructor
    · intro h
      cases h with
      | inl h1 => exact ⟨v, .head _, h1⟩
      | inr h2 =>
        let ⟨w, hw, hp⟩ := (mem_valueListPtrsV2026_iff (vs := rest)).mp h2
        exact ⟨w, .tail _ hw, hp⟩
    · intro ⟨w, hw, hp⟩
      cases hw with
      | head _ => exact Or.inl hp
      | tail _ hIn =>
        exact Or.inr ((mem_valueListPtrsV2026_iff (vs := rest)).mpr ⟨w, hIn, hp⟩)

/-- Computable extraction of all `AllocId`s carried by pointers in `v`
(`List.map`, zero `._unsafe_rec`). -/
def ptrsAllocIdsV2026 : List ProvenancePtr → List AllocId :=
  List.map (fun p => p.allocId)

theorem ptrsAllocIdsV2026_append :
    ∀ (xs ys : List ProvenancePtr),
      ptrsAllocIdsV2026 (xs ++ ys) =
        ptrsAllocIdsV2026 xs ++ ptrsAllocIdsV2026 ys
  | [], _ => rfl
  | p :: rest, ys => congrArg (p.allocId :: ·) (ptrsAllocIdsV2026_append rest ys)

/-- All `AllocId`s referenced by pointers inside `v` (computable, zero
`._unsafe_rec`). -/
def valueAllocIdsV2026 (v : Value) : List AllocId :=
  ptrsAllocIdsV2026 (valuePtrsV2026 v)

/-- All `AllocId`s referenced by pointers inside `vs`. -/
def valueListAllocIdsV2026 (vs : List Value) : List AllocId :=
  ptrsAllocIdsV2026 (valueListPtrsV2026 vs)

/-- Collect `(targetFrameDepth, targetLocal)` pairs for every pointer in `ps`
that resolves in borrow table `bs` (`List.foldr`, zero `._unsafe_rec`). -/
def ptrsLocalRefTargetsV2026 (bs : List BorrowEntry) :
    List ProvenancePtr → List (Nat × Local) :=
  List.foldr
    (fun p ih =>
      match lookupBorrow bs p.tag with
      | some e => (e.targetFrameDepth, e.targetLocal) :: ih
      | none => ih)
    []

/-- All `(targetFrameDepth, targetLocal)` borrow targets reachable from
pointers inside `v` under borrow table `bs` (zero `._unsafe_rec`). -/
def valueLocalRefTargetsV2026 (bs : List BorrowEntry) (v : Value) :
    List (Nat × Local) :=
  ptrsLocalRefTargetsV2026 bs (valuePtrsV2026 v)

/-- Membership characterization for `ptrsLocalRefTargetsV2026`. -/
theorem mem_ptrsLocalRefTargetsV2026_iff {bs : List BorrowEntry}
    {pair : Nat × Local} :
    ∀ {ps : List ProvenancePtr},
      pair ∈ ptrsLocalRefTargetsV2026 bs ps ↔
        ∃ p e,
          p ∈ ps ∧
          lookupBorrow bs p.tag = some e ∧
          e.targetFrameDepth = pair.1 ∧
          e.targetLocal = pair.2
  | [] =>
    Iff.intro (fun h => nomatch h) (fun ⟨_, _, hMem, _⟩ => nomatch hMem)
  | p :: rest => by
    constructor
    · intro h
      dsimp only [ptrsLocalRefTargetsV2026, List.foldr] at h
      cases hLk : lookupBorrow bs p.tag with
      | none =>
        rw [hLk] at h
        let ⟨q, e, hIn, hQ, hD, hL⟩ :=
          (mem_ptrsLocalRefTargetsV2026_iff (bs := bs) (ps := rest)).mp h
        exact ⟨q, e, .tail p hIn, hQ, hD, hL⟩
      | some e =>
        rw [hLk] at h
        cases h with
        | head _ => exact ⟨p, e, .head rest, hLk, rfl, rfl⟩
        | tail _ hT =>
          let ⟨q, e', hIn, hQ, hD, hL⟩ :=
            (mem_ptrsLocalRefTargetsV2026_iff (bs := bs) (ps := rest)).mp hT
          exact ⟨q, e', .tail p hIn, hQ, hD, hL⟩
    · intro ⟨q, e, hIn, hLk, hD, hL⟩
      dsimp only [ptrsLocalRefTargetsV2026, List.foldr]
      cases hIn with
      | head _ =>
        rw [hLk]
        dsimp only
        cases pair with
        | mk pd pl =>
          dsimp only at hD hL
          rw [hD, hL]
          exact .head _
      | tail _ hInRest =>
        have hTail :=
          (mem_ptrsLocalRefTargetsV2026_iff (bs := bs) (ps := rest)).mpr
            ⟨q, e, hInRest, hLk, hD, hL⟩
        cases lookupBorrow bs p.tag with
        | none => exact hTail
        | some _ => exact .tail _ hTail

/-- Membership characterization for `valueLocalRefTargetsV2026`. -/
theorem mem_valueLocalRefTargetsV2026_iff {bs : List BorrowEntry} {v : Value}
    {pair : Nat × Local} :
    pair ∈ valueLocalRefTargetsV2026 bs v ↔
      ∃ p e,
        p ∈ valuePtrsV2026 v ∧
        lookupBorrow bs p.tag = some e ∧
        e.targetFrameDepth = pair.1 ∧
        e.targetLocal = pair.2 :=
  mem_ptrsLocalRefTargetsV2026_iff

private def valueHasNoUninitAuxV2026 (x : Sum Value (List Value))
    (h : Acc ValueSubV2026 x) : Bool :=
  @Acc.rec (Sum Value (List Value)) ValueSubV2026 (fun _ _ => Bool)
    (fun cur _ ih =>
      match cur with
      | .inl v =>
        match v with
        | .unit => true
        | .scalar _ => true
        | .ptr _ _ => true
        | .aggregate vIdx fs => ih (.inr fs) (.aggFields vIdx fs)
        | .uninit => false
      | .inr vs =>
        match vs with
        | [] => true
        | v :: rest =>
          Bool.and (ih (.inl v) (.consHead v rest))
            (ih (.inr rest) (.consTail v rest)))
    x h

/-- Total computable check that `v` contains no `Value.uninit` (`@Acc.rec`,
zero `._unsafe_rec`, zero `_sparseCasesOn`). -/
def valueHasNoUninitV2026 (v : Value) : Bool :=
  valueHasNoUninitAuxV2026 (.inl v) (valueSubAccV2026 v)

/-- Total computable check that every `Value` in `vs` contains no
`Value.uninit` (`@Acc.rec`, zero `._unsafe_rec`). -/
def valueListHasNoUninitV2026 (vs : List Value) : Bool :=
  valueHasNoUninitAuxV2026 (.inr vs) (valueListSubAccV2026 vs)

theorem valueHasNoUninitV2026_eq_not_containsUninit :
    ∀ v : Value, valueHasNoUninitV2026 v = Bool.not (valueContainsUninit v) :=
  @Value.rec
    (fun v => valueHasNoUninitV2026 v = Bool.not (valueContainsUninit v))
    (fun vs =>
      valueListHasNoUninitV2026 vs = Bool.not (valueListContainsUninit vs))
    rfl
    (fun _ => rfl)
    (fun _ _ => rfl)
    (fun _ _ ih => ih)
    rfl
    rfl
    (fun v rest ihV ihRest => by
      change Bool.and (valueHasNoUninitV2026 v)
          (valueListHasNoUninitV2026 rest) =
        Bool.not
          (match valueContainsUninit v with
           | true => true
           | false => valueListContainsUninit rest)
      rw [ihV, ihRest]
      cases valueContainsUninit v <;> cases valueListContainsUninit rest <;> rfl)

theorem valueContainsUninit_false_of_hasNoUninit {v : Value}
    (h : valueHasNoUninitV2026 v = true) :
    valueContainsUninit v = false := by
  rw [valueHasNoUninitV2026_eq_not_containsUninit] at h
  cases hU : valueContainsUninit v with
  | false => rfl
  | true => rw [hU] at h; cases h

theorem valueHasNoUninit_of_containsUninit_false {v : Value}
    (h : valueContainsUninit v = false) :
    valueHasNoUninitV2026 v = true := by
  rw [valueHasNoUninitV2026_eq_not_containsUninit, h]
  rfl

/-- Caller-global confinement: every pointer in `v` resolves to an allocation
in `callerGlobals`. -/
def ValueConfinedToGlobalsV2026 (callerGlobals : List CapturedAllocation)
    (v : Value) : Prop :=
  ∀ p, p ∈ valuePtrsV2026 v →
    (lookupGlobalAlloc callerGlobals p.allocId).isSome = true

/-- Entry global-pointer validity in `mem.globals`. -/
def ValueGlobalsValidInMemV2026 (mem : Memory) (v : Value) : Prop :=
  ∀ p, p ∈ valuePtrsV2026 v →
    (lookupGlobalAlloc mem.globals p.allocId).isSome = true

/-- Universal confinement theorem: when `mem.globals = callerGlobals`, any
`Value` whose pointers resolve in `mem.globals` satisfies
`ValueConfinedToGlobalsV2026 callerGlobals v` (for ALL `Value` shapes with
zero per-type boilerplate). -/
theorem valueConfinedToGlobals_of_entry_valid
    {callerGlobals : List CapturedAllocation} {mem : Memory} {v : Value}
    (hGlobals : mem.globals = callerGlobals)
    (hValid : ValueGlobalsValidInMemV2026 mem v) :
    ValueConfinedToGlobalsV2026 callerGlobals v := by
  intro p hp
  rw [← hGlobals]
  exact hValid p hp

theorem valueConfinedToGlobals_unit (cg : List CapturedAllocation) :
    ValueConfinedToGlobalsV2026 cg .unit :=
  fun _ h => nomatch h

theorem valueConfinedToGlobals_scalar (cg : List CapturedAllocation)
    (sc : ScalarInt) : ValueConfinedToGlobalsV2026 cg (.scalar sc) :=
  fun _ h => nomatch h

theorem valueConfinedToGlobals_ptr {cg : List CapturedAllocation}
    {p : ProvenancePtr} {sz : Nat}
    (h : (lookupGlobalAlloc cg p.allocId).isSome = true) :
    ValueConfinedToGlobalsV2026 cg (.ptr p sz) := by
  intro q hq
  cases hq with
  | head _ => exact h
  | tail _ hNil => cases hNil

theorem valueConfinedToGlobals_aggregate_iff {cg : List CapturedAllocation}
    {vIdx : VariantIdx} {fields : List Value} :
    ValueConfinedToGlobalsV2026 cg (.aggregate vIdx fields) ↔
      ∀ v, v ∈ fields → ValueConfinedToGlobalsV2026 cg v := by
  constructor
  · intro h v hv p hp
    exact h p ((mem_valueListPtrsV2026_iff).mpr ⟨v, hv, hp⟩)
  · intro h p hp
    let ⟨v, hv, hpv⟩ := (mem_valueListPtrsV2026_iff).mp hp
    exact h v hv p hpv

/-- No pointer/borrow in `v` targets a local slot `< nLocals` owned by the
returning frame at `frameDepth` (which `disableFrameBorrows` deallocates on
`TerminatorKind.return_`). -/
def ValueNoFrameDanglingPtrV2026 (frameDepth : Nat) (nLocals : Nat)
    (mem : Memory) (v : Value) : Prop :=
  ∀ p e,
    p ∈ valuePtrsV2026 v →
    lookupBorrow mem.borrows p.tag = some e →
    e.targetFrameDepth = frameDepth →
    nLocals ≤ e.targetLocal

/-- Every borrow entry in `bs` belongs to a caller frame (`depth ≠ 0`) or a
root caller-owned referent slot (`nLocals ≤ targetLocal`), never to a local
`< nLocals` of the active root frame. -/
def BorrowsAllCallerOwnedV2026 (nLocals : Nat) (bs : List BorrowEntry) : Prop :=
  ∀ e, e ∈ bs → e.targetFrameDepth ≠ 0 ∨ nLocals ≤ e.targetLocal

/-- Every borrow entry in `mem.borrows` has `tag < mem.nextTag`. -/
def NextTagFreshV2026 (mem : Memory) : Prop :=
  ∀ e, e ∈ mem.borrows → e.tag < mem.nextTag

theorem lookupBorrow_mem {tag : Nat} {e : BorrowEntry} :
    ∀ {bs : List BorrowEntry}, lookupBorrow bs tag = some e → e ∈ bs
  | [], h => by cases h
  | entry :: rest, h => by
    unfold lookupBorrow at h
    cases hEq : Nat.beq entry.tag tag with
    | true =>
      rw [hEq] at h
      injection h with hE
      subst hE
      exact .head _
    | false =>
      rw [hEq] at h
      exact .tail _ (lookupBorrow_mem h)

/-- Every borrow entry referenced in `v` survives `disableFrameBorrows` verbatim
whenever `ValueNoFrameDanglingPtrV2026 frameDepth nLocals mem v` holds. -/
theorem valueNoFrameDanglingPtr_survives_disableFrameBorrows
    {frameDepth nLocals : Nat} {mem : Memory} {v : Value}
    (hNoDang : ValueNoFrameDanglingPtrV2026 frameDepth nLocals mem v) :
    ∀ p e,
      p ∈ valuePtrsV2026 v →
      lookupBorrow mem.borrows p.tag = some e →
      lookupBorrow (disableFrameBorrows mem.borrows frameDepth nLocals) p.tag =
        some e := by
  intro p e hp hLook
  cases hEq : Nat.beq e.targetFrameDepth frameDepth with
  | true =>
    have hD : e.targetFrameDepth = frameDepth := Nat.eq_of_beq_eq_true hEq
    exact lookupBorrow_disableFrameBorrows_caller_referent hLook
      (hNoDang p e hp hLook hD)
  | false =>
    have hNe : e.targetFrameDepth ≠ frameDepth := fun hD => by
      have hT : Nat.beq e.targetFrameDepth frameDepth = true := by
        rw [hD]; exact nat_beq_refl frameDepth
      rw [hT] at hEq; cases hEq
    exact lookupBorrow_disableFrameBorrows_other_depth hLook hNe

/-- Equivalence between `ValueNoFrameDanglingPtrV2026` and the computable
collector `valueLocalRefTargetsV2026`. -/
theorem valueNoFrameDanglingPtr_iff_localRefTargets {frameDepth nLocals : Nat}
    {mem : Memory} {v : Value} :
    ValueNoFrameDanglingPtrV2026 frameDepth nLocals mem v ↔
      ∀ pair, pair ∈ valueLocalRefTargetsV2026 mem.borrows v →
        pair.1 = frameDepth → nLocals ≤ pair.2 := by
  constructor
  · intro h pair hMem hD
    let ⟨p, e, hp, hLk, hEd, hEl⟩ :=
      (mem_valueLocalRefTargetsV2026_iff).mp hMem
    rw [← hEl]
    exact h p e hp hLk (hEd.trans hD)
  · intro h p e hp hLk hD
    exact h (e.targetFrameDepth, e.targetLocal)
      ((mem_valueLocalRefTargetsV2026_iff).mpr ⟨p, e, hp, hLk, rfl, rfl⟩) hD

/-- Total computable checker for `ValueNoFrameDanglingPtrV2026` built directly
from `valueLocalRefTargetsV2026` (`List.foldr`, zero `._unsafe_rec`, zero
`_sparseCasesOn`). -/
def valueHasNoFrameDanglingPtrV2026 (frameDepth nLocals : Nat) (mem : Memory)
    (v : Value) : Bool :=
  List.foldr
    (fun pair ih =>
      match Nat.beq pair.1 frameDepth with
      | false => ih
      | true => Bool.and (Nat.ble nLocals pair.2) ih)
    true
    (valueLocalRefTargetsV2026 mem.borrows v)

private theorem foldr_noFrameDangling_iff (frameDepth nLocals : Nat) :
    ∀ xs : List (Nat × Local),
      List.foldr
        (fun pair ih =>
          match Nat.beq pair.1 frameDepth with
          | false => ih
          | true => Bool.and (Nat.ble nLocals pair.2) ih)
        true xs = true ↔
        ∀ pair, pair ∈ xs → pair.1 = frameDepth → nLocals ≤ pair.2
  | [] => Iff.intro (fun _ _ h => nomatch h) (fun _ => rfl)
  | pair :: rest => by
    constructor
    · intro h q hq hD
      dsimp only [List.foldr] at h
      cases hEq : Nat.beq pair.1 frameDepth with
      | false =>
        rw [hEq] at h
        cases hq with
        | head _ =>
          have hT : Nat.beq pair.1 frameDepth = true := by
            rw [hD]; exact nat_beq_refl frameDepth
          rw [hT] at hEq; cases hEq
        | tail _ hIn =>
          exact (foldr_noFrameDangling_iff frameDepth nLocals rest).mp h q hIn hD
      | true =>
        rw [hEq] at h
        cases hBle : Nat.ble nLocals pair.2 with
        | false => rw [hBle] at h; cases h
        | true =>
          rw [hBle] at h
          cases hq with
          | head _ => exact (nat_ble_iff _ _).mp hBle
          | tail _ hIn =>
            exact (foldr_noFrameDangling_iff frameDepth nLocals rest).mp h q
              hIn hD
    · intro hAll
      dsimp only [List.foldr]
      cases hEq : Nat.beq pair.1 frameDepth with
      | false =>
        exact (foldr_noFrameDangling_iff frameDepth nLocals rest).mpr
          (fun q hq => hAll q (.tail _ hq))
      | true =>
        have hLe : nLocals ≤ pair.2 :=
          hAll pair (.head _) (Nat.eq_of_beq_eq_true hEq)
        rw [(nat_ble_iff _ _).mpr hLe]
        exact (foldr_noFrameDangling_iff frameDepth nLocals rest).mpr
          (fun q hq => hAll q (.tail _ hq))

/-- Soundness and completeness of the computable
`valueHasNoFrameDanglingPtrV2026` checker against
`ValueNoFrameDanglingPtrV2026`. -/
theorem valueHasNoFrameDanglingPtrV2026_eq_true_iff {frameDepth nLocals : Nat}
    {mem : Memory} {v : Value} :
    valueHasNoFrameDanglingPtrV2026 frameDepth nLocals mem v = true ↔
      ValueNoFrameDanglingPtrV2026 frameDepth nLocals mem v := by
  unfold valueHasNoFrameDanglingPtrV2026
  rw [foldr_noFrameDangling_iff]
  exact valueNoFrameDanglingPtr_iff_localRefTargets.symm

/-- Universal entry non-dangling theorem: at root entry (`callStack = []`), if
every borrow in `mem.borrows` targets `callerLocals` (`≥ nLocals`) or another
frame, then EVERY `Value` `v` satisfies `ValueNoFrameDanglingPtrV2026 0` and all
its borrows survive `disableFrameBorrows` at `length mem.callStack` across
`TerminatorKind.return_`. -/
theorem valueNoFrameDanglingPtr_of_entry_callerLocals {nLocals : Nat}
    {mem : Memory} (hStack : mem.callStack = [])
    (hCaller : BorrowsAllCallerOwnedV2026 nLocals mem.borrows) (v : Value) :
    ValueNoFrameDanglingPtrV2026 0 nLocals mem v ∧
      (∀ p e,
        p ∈ valuePtrsV2026 v →
        lookupBorrow mem.borrows p.tag = some e →
        lookupBorrow
            (disableFrameBorrows mem.borrows (length mem.callStack) nLocals)
            p.tag =
          some e) := by
  have hNoDang : ValueNoFrameDanglingPtrV2026 0 nLocals mem v := by
    intro p e _ hLook hD
    cases hCaller e (lookupBorrow_mem hLook) with
    | inl hNe => exact False.elim (hNe hD)
    | inr hGe => exact hGe
  refine ⟨hNoDang, ?_⟩
  rw [hStack]
  exact valueNoFrameDanglingPtr_survives_disableFrameBorrows hNoDang

theorem valueNoFrameDanglingPtr_unit (d n : Nat) (mem : Memory) :
    ValueNoFrameDanglingPtrV2026 d n mem .unit :=
  fun _ _ h => nomatch h

theorem valueNoFrameDanglingPtr_scalar (d n : Nat) (mem : Memory)
    (sc : ScalarInt) : ValueNoFrameDanglingPtrV2026 d n mem (.scalar sc) :=
  fun _ _ h => nomatch h

theorem valueNoFrameDanglingPtr_ptr {d n : Nat} {mem : Memory}
    {p : ProvenancePtr} {sz : Nat}
    (h : ∀ e, lookupBorrow mem.borrows p.tag = some e →
      e.targetFrameDepth = d → n ≤ e.targetLocal) :
    ValueNoFrameDanglingPtrV2026 d n mem (.ptr p sz) := by
  intro q e hq hLook hD
  cases hq with
  | head _ => exact h e hLook hD
  | tail _ hNil => cases hNil

theorem valueNoFrameDanglingPtr_aggregate_iff {d n : Nat} {mem : Memory}
    {vIdx : VariantIdx} {fields : List Value} :
    ValueNoFrameDanglingPtrV2026 d n mem (.aggregate vIdx fields) ↔
      ∀ v, v ∈ fields → ValueNoFrameDanglingPtrV2026 d n mem v := by
  constructor
  · intro h v hv p e hp hLook hD
    exact h p e ((mem_valueListPtrsV2026_iff).mpr ⟨v, hv, hp⟩) hLook hD
  · intro h p e hp hLook hD
    let ⟨v, hv, hpv⟩ := (mem_valueListPtrsV2026_iff).mp hp
    exact h v hv p e hpv hLook hD

/-- Check whether `aid` refers to an immutable (`.not`, rodata) global
allocation in `mem.globals` that was absent from `callerGlobals`. -/
def isCalleeRodataAllocIdV2026 (callerGlobals : List CapturedAllocation)
    (mem : Memory) (aid : AllocId) : Bool :=
  match lookupGlobalAlloc callerGlobals aid with
  | some _ => false
  | none =>
    match lookupGlobalAlloc mem.globals aid with
    | some a =>
      match a.mutability with
      | .not => true
      | .mut => false
    | none => false

/-- Check whether any `AllocId` in `ids` escapes to a callee-only rodata
global allocation (`List.foldr`, zero `._unsafe_rec`). -/
def anyCalleeRodataAllocIdV2026 (callerGlobals : List CapturedAllocation)
    (mem : Memory) : List AllocId → Bool :=
  List.foldr
    (fun aid ih =>
      match isCalleeRodataAllocIdV2026 callerGlobals mem aid with
      | true => true
      | false => ih)
    false

theorem anyCalleeRodataAllocIdV2026_append
    (callerGlobals : List CapturedAllocation) (mem : Memory) :
    ∀ xs ys : List AllocId,
      anyCalleeRodataAllocIdV2026 callerGlobals mem (xs ++ ys) =
        Bool.or (anyCalleeRodataAllocIdV2026 callerGlobals mem xs)
          (anyCalleeRodataAllocIdV2026 callerGlobals mem ys)
  | [], _ => rfl
  | aid :: rest, ys => by
    dsimp only [List.cons_append, anyCalleeRodataAllocIdV2026, List.foldr]
    cases isCalleeRodataAllocIdV2026 callerGlobals mem aid with
    | true => rfl
    | false => exact anyCalleeRodataAllocIdV2026_append callerGlobals mem rest ys

/-- Total computable check detecting whether any pointer inside `v` escapes to
a newly-allocated immutable/shared callee global absent from `callerGlobals`. -/
def HasEscapingRodataPtrV2026 (callerGlobals : List CapturedAllocation)
    (mem : Memory) (v : Value) : Bool :=
  anyCalleeRodataAllocIdV2026 callerGlobals mem (valueAllocIdsV2026 v)

private theorem isCalleeRodataAllocIdV2026_entry_false
    {callerGlobals : List CapturedAllocation} {mem : Memory}
    (hGlobals : mem.globals = callerGlobals) (aid : AllocId) :
    isCalleeRodataAllocIdV2026 callerGlobals mem aid = false := by
  unfold isCalleeRodataAllocIdV2026
  rw [hGlobals]
  cases lookupGlobalAlloc callerGlobals aid with
  | some _ => rfl
  | none => rfl

private theorem anyCalleeRodataAllocIdV2026_entry_false
    {callerGlobals : List CapturedAllocation} {mem : Memory}
    (hGlobals : mem.globals = callerGlobals) :
    ∀ ids : List AllocId,
      anyCalleeRodataAllocIdV2026 callerGlobals mem ids = false
  | [] => rfl
  | aid :: rest => by
    dsimp only [anyCalleeRodataAllocIdV2026, List.foldr]
    rw [isCalleeRodataAllocIdV2026_entry_false hGlobals aid]
    exact anyCalleeRodataAllocIdV2026_entry_false hGlobals rest

/-- Universal entry non-escaping rodata theorem: when
`mem.globals = callerGlobals`, NO `Value` `v` can escape to a callee-only
rodata allocation. -/
theorem hasEscapingRodataPtr_entry_false
    (callerGlobals : List CapturedAllocation) (mem : Memory)
    (hGlobals : mem.globals = callerGlobals) (v : Value) :
    HasEscapingRodataPtrV2026 callerGlobals mem v = false :=
  anyCalleeRodataAllocIdV2026_entry_false hGlobals (valueAllocIdsV2026 v)

theorem hasEscapingRodataPtr_unit (cg : List CapturedAllocation) (m : Memory) :
    HasEscapingRodataPtrV2026 cg m .unit = false := rfl

theorem hasEscapingRodataPtr_scalar (cg : List CapturedAllocation) (m : Memory)
    (sc : ScalarInt) : HasEscapingRodataPtrV2026 cg m (.scalar sc) = false := rfl

theorem hasEscapingRodataPtr_aggregate_false_iff
    {cg : List CapturedAllocation} {m : Memory} {vIdx : VariantIdx} :
    ∀ {fields : List Value},
      HasEscapingRodataPtrV2026 cg m (.aggregate vIdx fields) = false ↔
        ∀ v, v ∈ fields → HasEscapingRodataPtrV2026 cg m v = false
  | [] =>
    Iff.intro (fun _ _ h => nomatch h) (fun _ => rfl)
  | v :: rest => by
    change anyCalleeRodataAllocIdV2026 cg m
        (ptrsAllocIdsV2026 (valuePtrsV2026 v ++ valueListPtrsV2026 rest)) = false ↔ _
    rw [ptrsAllocIdsV2026_append, anyCalleeRodataAllocIdV2026_append]
    have ih :=
      hasEscapingRodataPtr_aggregate_false_iff (cg := cg) (m := m) (vIdx := vIdx)
        (fields := rest)
    constructor
    · intro h w hw
      have hBoth := bool_or_eq_false h
      cases hw with
      | head _ => exact hBoth.1
      | tail _ hIn => exact ih.mp hBoth.2 w hIn
    · intro hAll
      have h1 : HasEscapingRodataPtrV2026 cg m v = false := hAll v (.head _)
      have h2 : HasEscapingRodataPtrV2026 cg m (.aggregate vIdx rest) = false :=
        ih.mpr (fun w hw => hAll w (.tail _ hw))
      change Bool.or (HasEscapingRodataPtrV2026 cg m v)
        (HasEscapingRodataPtrV2026 cg m (.aggregate vIdx rest)) = false
      rw [h1, h2]
      rfl

/-! ### List-Level Universal Return-Safety (`List Value`) -/

/-- List counterpart of `ValueConfinedToGlobalsV2026`: every value of `vs`
(for example a call-argument list) is confined to `callerGlobals`. -/
def ValuesConfinedToGlobalsV2026 (callerGlobals : List CapturedAllocation)
    (vs : List Value) : Prop :=
  ∀ v, v ∈ vs → ValueConfinedToGlobalsV2026 callerGlobals v

/-- List counterpart of `ValueNoFrameDanglingPtrV2026`. -/
def ValuesNoFrameDanglingPtrV2026 (frameDepth nLocals : Nat) (mem : Memory)
    (vs : List Value) : Prop :=
  ∀ v, v ∈ vs → ValueNoFrameDanglingPtrV2026 frameDepth nLocals mem v

/-- List counterpart of `HasEscapingRodataPtrV2026` (computable). -/
def valuesHaveEscapingRodataPtrV2026 (callerGlobals : List CapturedAllocation)
    (mem : Memory) (vs : List Value) : Bool :=
  anyCalleeRodataAllocIdV2026 callerGlobals mem (valueListAllocIdsV2026 vs)

/-- Universal list confinement theorem: when `mem.globals = callerGlobals`,
any list of values whose pointers resolve in `mem.globals` is confined, for
ALL value shapes at once. -/
theorem valuesConfinedToGlobals_of_entry_valid
    {callerGlobals : List CapturedAllocation} {mem : Memory} {vs : List Value}
    (hGlobals : mem.globals = callerGlobals)
    (hValid : ∀ v, v ∈ vs → ValueGlobalsValidInMemV2026 mem v) :
    ValuesConfinedToGlobalsV2026 callerGlobals vs :=
  fun v hv => valueConfinedToGlobals_of_entry_valid hGlobals (hValid v hv)

/-- List-level survival across `disableFrameBorrows`: if every value in `vs` is
free of returning-frame pointers at `frameDepth`, every borrow tag referenced
by any value in `vs` survives `disableFrameBorrows` intact. -/
theorem valuesNoFrameDanglingPtr_survives_disableFrameBorrows
    {frameDepth nLocals : Nat} {mem : Memory} {vs : List Value}
    (hNoDang : ValuesNoFrameDanglingPtrV2026 frameDepth nLocals mem vs) :
    ∀ v, v ∈ vs → ∀ p e,
      p ∈ valuePtrsV2026 v →
      lookupBorrow mem.borrows p.tag = some e →
      lookupBorrow (disableFrameBorrows mem.borrows frameDepth nLocals) p.tag =
        some e :=
  fun v hv => valueNoFrameDanglingPtr_survives_disableFrameBorrows (hNoDang v hv)

/-- Universal list entry non-dangling theorem: under the entry borrow
invariant (`callStack = []`, borrows caller-owned), EVERY list of values is
free of returning-frame pointers AND every referenced borrow tag survives
`disableFrameBorrows` on `TerminatorKind.return_`. -/
theorem valuesNoFrameDanglingPtr_of_entry_callerLocals {nLocals : Nat}
    {mem : Memory} (hStack : mem.callStack = [])
    (hCaller : BorrowsAllCallerOwnedV2026 nLocals mem.borrows)
    (vs : List Value) :
    ValuesNoFrameDanglingPtrV2026 0 nLocals mem vs ∧
      (∀ v, v ∈ vs → ∀ p e,
        p ∈ valuePtrsV2026 v →
        lookupBorrow mem.borrows p.tag = some e →
        lookupBorrow
            (disableFrameBorrows mem.borrows (length mem.callStack) nLocals)
            p.tag =
          some e) :=
  ⟨fun v _ => (valueNoFrameDanglingPtr_of_entry_callerLocals hStack hCaller v).1,
   fun v _ => (valueNoFrameDanglingPtr_of_entry_callerLocals hStack hCaller v).2⟩

/-- Total computable list-level returning-frame non-dangling checker
(`List.foldr`, zero `._unsafe_rec`, zero `_sparseCasesOn`). -/
def valuesHasNoFrameDanglingPtrV2026 (frameDepth nLocals : Nat) (mem : Memory) :
    List Value → Bool :=
  List.foldr
    (fun v acc =>
      Bool.and (valueHasNoFrameDanglingPtrV2026 frameDepth nLocals mem v) acc)
    true

theorem valuesHasNoFrameDanglingPtrV2026_eq_true_iff {frameDepth nLocals : Nat}
    {mem : Memory} :
    ∀ {vs : List Value},
      valuesHasNoFrameDanglingPtrV2026 frameDepth nLocals mem vs = true ↔
        ValuesNoFrameDanglingPtrV2026 frameDepth nLocals mem vs
  | [] =>
    Iff.intro (fun _ _ hv => nomatch hv) (fun _ => rfl)
  | v :: rest => by
    have ih :=
      valuesHasNoFrameDanglingPtrV2026_eq_true_iff (frameDepth := frameDepth)
        (nLocals := nLocals) (mem := mem) (vs := rest)
    refine Iff.intro (fun h w hw => ?_) (fun hAll => ?_)
    · change Bool.and (valueHasNoFrameDanglingPtrV2026 frameDepth nLocals mem v)
        (valuesHasNoFrameDanglingPtrV2026 frameDepth nLocals mem rest) = true at h
      cases h1 : valueHasNoFrameDanglingPtrV2026 frameDepth nLocals mem v with
      | false => rw [h1] at h; cases h
      | true =>
        rw [h1] at h
        cases hw with
        | head _ =>
          exact (valueHasNoFrameDanglingPtrV2026_eq_true_iff).mp h1
        | tail _ hIn => exact ih.mp h w hIn
    · change Bool.and (valueHasNoFrameDanglingPtrV2026 frameDepth nLocals mem v)
        (valuesHasNoFrameDanglingPtrV2026 frameDepth nLocals mem rest) = true
      have h1 : valueHasNoFrameDanglingPtrV2026 frameDepth nLocals mem v = true :=
        (valueHasNoFrameDanglingPtrV2026_eq_true_iff).mpr (hAll v (.head _))
      have h2 :
          valuesHasNoFrameDanglingPtrV2026 frameDepth nLocals mem rest = true :=
        ih.mpr (fun w hw => hAll w (.tail _ hw))
      rw [h1, h2]
      rfl

/-- Universal list entry non-escaping rodata theorem. -/
theorem valuesHaveEscapingRodataPtr_entry_false
    (callerGlobals : List CapturedAllocation) (mem : Memory)
    (hGlobals : mem.globals = callerGlobals) (vs : List Value) :
    valuesHaveEscapingRodataPtrV2026 callerGlobals mem vs = false :=
  anyCalleeRodataAllocIdV2026_entry_false hGlobals (valueListAllocIdsV2026 vs)

theorem valuesHaveEscapingRodataPtr_nil (cg : List CapturedAllocation)
    (m : Memory) : valuesHaveEscapingRodataPtrV2026 cg m [] = false := rfl

/-- Per-element `cons` characterization of `valuesHaveEscapingRodataPtrV2026`:
one escaping rodata pointer anywhere in `v :: vs` makes it `true`. -/
theorem valuesHaveEscapingRodataPtr_cons_false_iff
    {cg : List CapturedAllocation} {m : Memory} {v : Value} {vs : List Value} :
    valuesHaveEscapingRodataPtrV2026 cg m (v :: vs) = false ↔
      HasEscapingRodataPtrV2026 cg m v = false ∧
        valuesHaveEscapingRodataPtrV2026 cg m vs = false := by
  unfold valuesHaveEscapingRodataPtrV2026 valueListAllocIdsV2026
  rw [valueListPtrsV2026_cons, ptrsAllocIdsV2026_append,
    anyCalleeRodataAllocIdV2026_append]
  refine Iff.intro (fun h => ?_) (fun ⟨h1, h2⟩ => ?_)
  · cases h1 : HasEscapingRodataPtrV2026 cg m v with
    | true =>
      change Bool.or (HasEscapingRodataPtrV2026 cg m v) _ = false at h
      rw [h1] at h; cases h
    | false =>
      change Bool.or (HasEscapingRodataPtrV2026 cg m v) _ = false at h
      rw [h1] at h
      exact ⟨rfl, h⟩
  · change Bool.or (HasEscapingRodataPtrV2026 cg m v)
      (anyCalleeRodataAllocIdV2026 cg m
        (ptrsAllocIdsV2026 (valueListPtrsV2026 vs))) = false
    rw [h1, h2]
    rfl

theorem valuesHaveEscapingRodataPtr_append_false_iff
    {cg : List CapturedAllocation} {m : Memory} :
    ∀ {xs ys : List Value},
      valuesHaveEscapingRodataPtrV2026 cg m (xs ++ ys) = false ↔
        valuesHaveEscapingRodataPtrV2026 cg m xs = false ∧
          valuesHaveEscapingRodataPtrV2026 cg m ys = false
  | [], _ =>
    Iff.intro (fun h => ⟨rfl, h⟩) (fun ⟨_, h⟩ => h)
  | x :: rest, ys => by
    have ih :=
      valuesHaveEscapingRodataPtr_append_false_iff (cg := cg) (m := m)
        (xs := rest) (ys := ys)
    dsimp only [List.cons_append]
    refine Iff.intro (fun h => ?_) (fun ⟨h1, h2⟩ => ?_)
    · let ⟨hx, hR⟩ := valuesHaveEscapingRodataPtr_cons_false_iff.mp h
      let ⟨hRest, hYs⟩ := ih.mp hR
      exact ⟨valuesHaveEscapingRodataPtr_cons_false_iff.mpr ⟨hx, hRest⟩, hYs⟩
    · let ⟨hx, hRest⟩ := valuesHaveEscapingRodataPtr_cons_false_iff.mp h1
      exact valuesHaveEscapingRodataPtr_cons_false_iff.mpr
        ⟨hx, ih.mpr ⟨hRest, h2⟩⟩

/-- The list predicate is genuinely per-element: one unconfined element
refutes it (so it inherits the non-vacuity of the single-value predicate). -/
theorem valuesConfinedToGlobals_cons_iff {cg : List CapturedAllocation}
    {v : Value} {vs : List Value} :
    ValuesConfinedToGlobalsV2026 cg (v :: vs) ↔
      ValueConfinedToGlobalsV2026 cg v ∧ ValuesConfinedToGlobalsV2026 cg vs :=
  ⟨fun h => ⟨h v (.head _), fun w hw => h w (.tail _ hw)⟩,
   fun h w hw => by
     cases hw with
     | head _ => exact h.1
     | tail _ hIn => exact h.2 w hIn⟩

/-- The list predicate is genuinely per-element: one dangling element refutes
it. -/
theorem valuesNoFrameDanglingPtr_cons_iff {d n : Nat} {mem : Memory}
    {v : Value} {vs : List Value} :
    ValuesNoFrameDanglingPtrV2026 d n mem (v :: vs) ↔
      ValueNoFrameDanglingPtrV2026 d n mem v ∧
        ValuesNoFrameDanglingPtrV2026 d n mem vs :=
  ⟨fun h => ⟨h v (.head _), fun w hw => h w (.tail _ hw)⟩,
   fun h w hw => by
     cases hw with
     | head _ => exact h.1
     | tail _ hIn => exact h.2 w hIn⟩

/-- An aggregate is confined exactly when its field list is. -/
theorem valueConfinedToGlobals_aggregate_iff_values
    {cg : List CapturedAllocation} {vIdx : VariantIdx} {fields : List Value} :
    ValueConfinedToGlobalsV2026 cg (.aggregate vIdx fields) ↔
      ValuesConfinedToGlobalsV2026 cg fields :=
  valueConfinedToGlobals_aggregate_iff

/-- An aggregate is free of returning-frame pointers exactly when its field
list is. -/
theorem valueNoFrameDanglingPtr_aggregate_iff_values {d n : Nat}
    {mem : Memory} {vIdx : VariantIdx} {fields : List Value} :
    ValueNoFrameDanglingPtrV2026 d n mem (.aggregate vIdx fields) ↔
      ValuesNoFrameDanglingPtrV2026 d n mem fields :=
  valueNoFrameDanglingPtr_aggregate_iff

/-- The aggregate rodata check is the list check on its fields. -/
theorem hasEscapingRodataPtr_aggregate_eq_values
    (cg : List CapturedAllocation) (m : Memory) (vIdx : VariantIdx)
    (fields : List Value) :
    HasEscapingRodataPtrV2026 cg m (.aggregate vIdx fields) =
      valuesHaveEscapingRodataPtrV2026 cg m fields := rfl

/-! ### Genuine Negative Non-Vacuity Refutation Theorems -/

/-- Negative counterexample: a pointer targeting a returning-frame local
(`targetFrameDepth = 0`, `targetLocal = 1 < 2`) violates
`ValueNoFrameDanglingPtrV2026` AND becomes `.disabled` / `allocDead := true`
under `disableFrameBorrows`. -/
theorem neg_frame_dangling_ptr_refuted :
    let e : BorrowEntry :=
      { tag := 1
        targetLocal := 1
        targetProjection := []
        perm := .frozen
        targetFrameDepth := 0 }
    let mem : Memory := { emptyMemory with borrows := [e], nextTag := 2 }
    let v : Value := .ptr { allocId := 1, offsetBytes := 0 } 8
    ¬ ValueNoFrameDanglingPtrV2026 0 2 mem v ∧
      lookupBorrow (disableFrameBorrows mem.borrows 0 2) 1 =
        some { e with perm := .disabled, allocDead := true } := by
  intro e mem v
  refine ⟨fun hNoDang => ?_, rfl⟩
  have hLe : 2 ≤ 1 := hNoDang ⟨1, 0⟩ e (.head _) rfl rfl
  exact Nat.not_succ_le_self 1 hLe

/-- Negative counterexample: a pointer targeting a callee-only immutable
(`.not`) global allocation absent from `callerGlobals` has
`HasEscapingRodataPtrV2026 = true` (both bare and wrapped inside an
`Option<&u8>` aggregate) AND violates `ValueConfinedToGlobalsV2026`. -/
theorem neg_escaping_rodata_ptr_refuted :
    let roAlloc : CapturedAllocation :=
      { allocId := 99
        bytes := [some 42]
        relocations := []
        align := ⟨1⟩
        mutability := .not }
    let mem : Memory := { emptyMemory with globals := [roAlloc] }
    let p : ProvenancePtr := { allocId := 99, offsetBytes := 0 }
    let vPtr : Value := .ptr p 8
    let vOpt : Value := .aggregate 1 [vPtr]
    HasEscapingRodataPtrV2026 [] mem vPtr = true ∧
      HasEscapingRodataPtrV2026 [] mem vOpt = true ∧
      ¬ ValueConfinedToGlobalsV2026 [] vPtr := by
  intro roAlloc mem p vPtr vOpt
  refine ⟨rfl, rfl, fun hConf => ?_⟩
  have hSome := hConf p (.head _)
  cases hSome

/-! ## Part II: `BorrowsAllCallerOwnedV2026` Frame Preservation Lemmas -/

theorem hasProtectedWriteConflict_eq_false_of_callerOwned {nLocals : Nat}
    {prots : List Nat} {loc : Local} {wTag : Option Nat}
    {wProj : List ProjectionElem} {wOff wLen : Nat} (hLoc : loc < nLocals) :
    ∀ {bs : List BorrowEntry},
      BorrowsAllCallerOwnedV2026 nLocals bs →
      hasProtectedWriteConflict bs prots loc wTag wProj wOff wLen 0 = false
  | [], _ => rfl
  | entry :: rest, hAll => by
    unfold hasProtectedWriteConflict
    cases hAll entry (.head _) with
    | inl hD =>
      rw [nat_beq_false_of_ne_v2026 hD]
      dsimp only [Bool.and]
      exact hasProtectedWriteConflict_eq_false_of_callerOwned hLoc
        (fun e he => hAll e (.tail _ he))
    | inr hGe =>
      have hNe : entry.targetLocal ≠ loc :=
        Nat.ne_of_gt (Nat.lt_of_lt_of_le hLoc hGe)
      rw [nat_beq_false_of_ne_v2026 hNe, Bool.and_false]
      dsimp only [Bool.and]
      exact hasProtectedWriteConflict_eq_false_of_callerOwned hLoc
        (fun e he => hAll e (.tail _ he))

theorem invalidateConflictingBorrows_eq_of_callerOwned {nLocals : Nat}
    {loc : Local} {wTag : Option Nat} (hLoc : loc < nLocals) :
    ∀ {bs : List BorrowEntry},
      BorrowsAllCallerOwnedV2026 nLocals bs →
      invalidateConflictingBorrows bs loc wTag 0 = bs
  | [], _ => rfl
  | entry :: rest, hAll => by
    unfold invalidateConflictingBorrows
    have hUpd : updateBorrowPerm entry loc wTag 0 = entry := by
      unfold updateBorrowPerm
      cases hAll entry (.head _) with
      | inl hD => rw [nat_beq_false_of_ne_v2026 hD]; rfl
      | inr hGe =>
        have hNe : entry.targetLocal ≠ loc :=
          Nat.ne_of_gt (Nat.lt_of_lt_of_le hLoc hGe)
        rw [nat_beq_false_of_ne_v2026 hNe, Bool.and_false]
    rw [hUpd, invalidateConflictingBorrows_eq_of_callerOwned hLoc
      (fun e he => hAll e (.tail _ he))]

theorem hasProtectedLocalBorrow_eq_false_of_callerOwned {nLocals : Nat}
    {prots : List Nat} {loc : Local} (hLoc : loc < nLocals) :
    ∀ {bs : List BorrowEntry},
      BorrowsAllCallerOwnedV2026 nLocals bs →
      hasProtectedLocalBorrow bs prots loc 0 = false
  | [], _ => rfl
  | entry :: rest, hAll => by
    unfold hasProtectedLocalBorrow
    cases hAll entry (.head _) with
    | inl hD =>
      rw [nat_beq_false_of_ne_v2026 hD]
      dsimp only [Bool.and]
      exact hasProtectedLocalBorrow_eq_false_of_callerOwned hLoc
        (fun e he => hAll e (.tail _ he))
    | inr hGe =>
      have hNe : entry.targetLocal ≠ loc :=
        Nat.ne_of_gt (Nat.lt_of_lt_of_le hLoc hGe)
      rw [nat_beq_false_of_ne_v2026 hNe, Bool.and_false]
      dsimp only [Bool.and]
      exact hasProtectedLocalBorrow_eq_false_of_callerOwned hLoc
        (fun e he => hAll e (.tail _ he))

theorem disableLocalBorrows_eq_of_callerOwned {nLocals : Nat} {loc : Local}
    (hLoc : loc < nLocals) :
    ∀ {bs : List BorrowEntry},
      BorrowsAllCallerOwnedV2026 nLocals bs →
      disableLocalBorrows bs loc 0 = bs
  | [], _ => rfl
  | entry :: rest, hAll => by
    unfold disableLocalBorrows
    cases hAll entry (.head _) with
    | inl hD =>
      rw [nat_beq_false_of_ne_v2026 hD]
      dsimp only [Bool.and]
      rw [disableLocalBorrows_eq_of_callerOwned hLoc
        (fun e he => hAll e (.tail _ he))]
    | inr hGe =>
      have hNe : entry.targetLocal ≠ loc :=
        Nat.ne_of_gt (Nat.lt_of_lt_of_le hLoc hGe)
      rw [nat_beq_false_of_ne_v2026 hNe, Bool.and_false]
      dsimp only [Bool.and]
      rw [disableLocalBorrows_eq_of_callerOwned hLoc
        (fun e he => hAll e (.tail _ he))]

theorem hasFrameDeallocProtectorConflict_eq_false_of_callerOwned
    {nLocals : Nat} {prots : List Nat} :
    ∀ {bs : List BorrowEntry},
      BorrowsAllCallerOwnedV2026 nLocals bs →
      hasFrameDeallocProtectorConflict bs prots 0 nLocals = false
  | [], _ => by cases prots <;> rfl
  | entry :: rest, hAll => by
    cases prots with
    | nil => rfl
    | cons ph pt =>
      unfold hasFrameDeallocProtectorConflict
      dsimp only
      cases hAll entry (.head _) with
      | inl hD =>
        rw [nat_beq_false_of_ne_v2026 hD]
        dsimp only [Bool.and]
        exact hasFrameDeallocProtectorConflict_eq_false_of_callerOwned
          (fun e he => hAll e (.tail _ he))
      | inr hGe =>
        have hNotLt : Nat.blt entry.targetLocal nLocals = false :=
          (nat_blt_false_iff entry.targetLocal nLocals).mpr hGe
        rw [hNotLt, Bool.and_false]
        dsimp only [Bool.and]
        exact hasFrameDeallocProtectorConflict_eq_false_of_callerOwned
          (fun e he => hAll e (.tail _ he))

theorem disableFrameBorrows_eq_of_callerOwned {nLocals : Nat} :
    ∀ {bs : List BorrowEntry},
      BorrowsAllCallerOwnedV2026 nLocals bs →
      disableFrameBorrows bs 0 nLocals = bs
  | [], _ => rfl
  | entry :: rest, hAll => by
    unfold disableFrameBorrows
    cases hAll entry (.head _) with
    | inl hD =>
      rw [nat_beq_false_of_ne_v2026 hD]
      dsimp only [Bool.and]
      rw [disableFrameBorrows_eq_of_callerOwned
        (fun e he => hAll e (.tail _ he))]
    | inr hGe =>
      have hNotLt : Nat.blt entry.targetLocal nLocals = false :=
        (nat_blt_false_iff entry.targetLocal nLocals).mpr hGe
      rw [hNotLt, Bool.and_false]
      dsimp only [Bool.and]
      rw [disableFrameBorrows_eq_of_callerOwned
        (fun e he => hAll e (.tail _ he))]

/-- Exact Tree Borrows permission discipline for a child borrow created by a
reborrow or retag of mutability `mut`:
- `.not` (shared `&T`): strictly shared (`.frozen` or `.cell`).
- `.mut` (mutable `&mut T`): strictly reserved mutable (`.reservedFrz _` or
  `.reservedIM`).
Both branches are disjoint, exclude `.disabled`, and are invariant under
read-induced transitions (`freezeTreeBorrowsOnReadAtProj`). -/
def ReborrowPermMatchesMutV2026 (m : Mutability) (perm : TreeBorrowPerm) :
    Prop :=
  match m with
  | .not => perm = .frozen ∨ perm = .cell
  | .mut => (∃ c, perm = .reservedFrz c) ∨ perm = .reservedIM

theorem sharedBorrowPerm_matches_not (decls : List LocalDecl)
    (layouts : LayoutTable) (place : Place) :
    ReborrowPermMatchesMutV2026 .not (sharedBorrowPerm decls layouts place) := by
  unfold sharedBorrowPerm ReborrowPermMatchesMutV2026
  cases placeTy decls layouts place with
  | none => exact Or.inl rfl
  | some ty =>
    dsimp only
    cases tyIsFreeze ty with
    | true => exact Or.inl rfl
    | false => exact Or.inr rfl

theorem mutableBorrowPerm_matches_mut (decls : List LocalDecl)
    (layouts : LayoutTable) (place : Place) :
    ReborrowPermMatchesMutV2026 .mut (mutableBorrowPerm decls layouts place) := by
  unfold mutableBorrowPerm ReborrowPermMatchesMutV2026
  cases placeTy decls layouts place with
  | none => exact Or.inl ⟨false, rfl⟩
  | some ty =>
    dsimp only
    cases tyIsFreeze ty with
    | true => exact Or.inl ⟨false, rfl⟩
    | false => exact Or.inr rfl

theorem fnEntryRetagPerm_matches_mut (m : Mutability) (pointee : RigidTy) :
    ReborrowPermMatchesMutV2026 m (fnEntryRetagPerm m pointee) := by
  unfold fnEntryRetagPerm ReborrowPermMatchesMutV2026
  cases m with
  | not =>
    cases rigidTyIsFreeze 16 pointee with
    | true => exact Or.inl rfl
    | false => exact Or.inr rfl
  | «mut» => exact Or.inl ⟨false, rfl⟩

theorem retagPerm_matches_mut (kind : RetagKind) (m : Mutability)
    (pointee : RigidTy) :
    ReborrowPermMatchesMutV2026 m (retagPerm kind m pointee) := by
  unfold retagPerm ReborrowPermMatchesMutV2026
  cases kind with
  | fnEntry => exact fnEntryRetagPerm_matches_mut m pointee
  | default | twoPhase | raw =>
    cases m with
    | not =>
      cases rigidTyIsFreeze 16 pointee with
      | true => exact Or.inl rfl
      | false => exact Or.inr rfl
    | «mut» =>
      cases rigidTyIsFreeze 16 pointee with
      | true => exact Or.inl ⟨false, rfl⟩
      | false => exact Or.inr rfl

private theorem applyTreeBorrowTransition_meta (entry : BorrowEntry)
    (out : TreeBorrowTransition) :
    (applyTreeBorrowTransition entry out).tag = entry.tag ∧
    (applyTreeBorrowTransition entry out).targetLocal = entry.targetLocal ∧
    (applyTreeBorrowTransition entry out).targetFrameDepth =
      entry.targetFrameDepth ∧
    (applyTreeBorrowTransition entry out).targetProjection =
      entry.targetProjection ∧
    (applyTreeBorrowTransition entry out).parentTag = entry.parentTag ∧
    (applyTreeBorrowTransition entry out).rangeOffset = entry.rangeOffset ∧
    (applyTreeBorrowTransition entry out).rangeLen = entry.rangeLen ∧
    (applyTreeBorrowTransition entry out).allocDead = entry.allocDead ∧
    (applyTreeBorrowTransition entry out).protector = entry.protector := by
  cases out <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem foreignRead_preserves_reborrowPerm (entry : BorrowEntry)
    (isProt : Bool) (m : Mutability)
    (hPerm : ReborrowPermMatchesMutV2026 m entry.perm) :
    ReborrowPermMatchesMutV2026 m
      (applyTreeBorrowTransition entry
        (treeBorrowNodeAccess .read .foreignAccess entry.perm isProt)).perm := by
  cases m with
  | not =>
    cases hPerm with
    | inl hF => rw [hF]; exact Or.inl rfl
    | inr hC => rw [hC]; exact Or.inr rfl
  | «mut» =>
    cases hPerm with
    | inl hR =>
      let ⟨c, hEq⟩ := hR
      rw [hEq]
      cases isProt with
      | true => exact Or.inl ⟨true, rfl⟩
      | false => exact Or.inl ⟨c, rfl⟩
    | inr hIM =>
      rw [hIM]
      cases isProt with
      | true => exact Or.inr hIM
      | false => exact Or.inr rfl

private theorem foreignRead_preserves_nonDisabled (entry : BorrowEntry)
    (isProt : Bool) (hNe : entry.perm ≠ .disabled) :
    (applyTreeBorrowTransition entry
      (treeBorrowNodeAccess .read .foreignAccess entry.perm isProt)).perm ≠
      .disabled := by
  cases hP : entry.perm with
  | disabled => exact False.elim (hNe hP)
  | unique =>
    cases isProt with
    | true => exact hNe
    | false => intro h; cases h
  | frozen => intro h; cases h
  | reservedFrz _ =>
    cases isProt with
    | true => intro h; cases h
    | false => intro h; cases h
  | reservedIM =>
    cases isProt with
    | true => exact hNe
    | false => intro h; cases h
  | cell => intro h; cases h

private theorem updateBorrowPermOnReadAtProj_meta (all : List BorrowEntry)
    (entry : BorrowEntry) (loc : Local) (rTag : Option Nat)
    (rProj : List ProjectionElem) (rOff rLen : Nat) (prots : List Nat)
    (depth : Nat) :
    let u := updateBorrowPermOnReadAtProj all entry loc rTag rProj rOff rLen
      prots depth
    u.tag = entry.tag ∧ u.targetLocal = entry.targetLocal ∧
    u.targetFrameDepth = entry.targetFrameDepth ∧
    u.targetProjection = entry.targetProjection ∧
    u.parentTag = entry.parentTag ∧
    u.rangeOffset = entry.rangeOffset ∧
    u.rangeLen = entry.rangeLen ∧
    u.allocDead = entry.allocDead ∧
    u.protector = entry.protector ∧
    (∀ m, ReborrowPermMatchesMutV2026 m entry.perm →
      ReborrowPermMatchesMutV2026 m u.perm) ∧
    (entry.perm ≠ .disabled → u.perm ≠ .disabled) := by
  unfold updateBorrowPermOnReadAtProj
  cases Bool.and (Nat.beq entry.targetFrameDepth depth)
      (Nat.beq entry.targetLocal loc) with
  | false =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, id⟩
  | true =>
    cases borrowEntryOverlapsWrite entry rProj rOff rLen with
    | false =>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, id⟩
    | true =>
      dsimp only
      cases rTag with
      | none =>
        have hM := applyTreeBorrowTransition_meta entry
          (treeBorrowNodeAccess .read .foreignAccess entry.perm
            (isBorrowProtected prots entry))
        exact ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1,
          hM.2.2.2.2.2.1, hM.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.1,
          hM.2.2.2.2.2.2.2.2,
          (fun m hm => foreignRead_preserves_reborrowPerm entry _ m hm),
          (fun hNe => foreignRead_preserves_nonDisabled entry _ hNe)⟩
      | some rt =>
        dsimp only
        cases isBorrowDescendantOrSelf all rt entry.tag with
        | true =>
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, id⟩
        | false =>
          have hM := applyTreeBorrowTransition_meta entry
            (treeBorrowNodeAccess .read .foreignAccess entry.perm
              (isBorrowProtected prots entry))
          exact ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1,
            hM.2.2.2.2.2.1, hM.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.1,
            hM.2.2.2.2.2.2.2.2,
            (fun m hm => foreignRead_preserves_reborrowPerm entry _ m hm),
            (fun hNe => foreignRead_preserves_nonDisabled entry _ hNe)⟩

theorem freezeTreeBorrowsOnReadAtProj_preserves_callerOwned
    {all : List BorrowEntry} {nLocals : Nat} {loc : Local}
    {rTag : Option Nat} {rProj : List ProjectionElem} {rOff rLen : Nat}
    {prots : List Nat} {depth : Nat} :
    ∀ {bs : List BorrowEntry},
      BorrowsAllCallerOwnedV2026 nLocals bs →
      BorrowsAllCallerOwnedV2026 nLocals
        (freezeTreeBorrowsOnReadAtProj all bs loc rTag rProj rOff rLen prots
          depth)
  | [], _ => fun _ h => nomatch h
  | entry :: rest, hAll => by
    intro e he
    unfold freezeTreeBorrowsOnReadAtProj at he
    cases he with
    | head _ =>
      have hM :=
        updateBorrowPermOnReadAtProj_meta all entry loc rTag rProj rOff rLen
          prots depth
      rw [hM.2.2.1, hM.2.1]
      exact hAll entry (.head _)
    | tail _ hIn =>
      exact freezeTreeBorrowsOnReadAtProj_preserves_callerOwned
        (fun x hx => hAll x (.tail _ hx)) e hIn

theorem freezeTreeBorrowsOnReadAtProj_preserves_tag_lt
    {all : List BorrowEntry} {bound : Nat} {loc : Local}
    {rTag : Option Nat} {rProj : List ProjectionElem} {rOff rLen : Nat}
    {prots : List Nat} {depth : Nat} :
    ∀ {bs : List BorrowEntry},
      (∀ e, e ∈ bs → e.tag < bound) →
      ∀ e, e ∈ freezeTreeBorrowsOnReadAtProj all bs loc rTag rProj rOff rLen
          prots depth → e.tag < bound
  | [], _ => fun _ h => nomatch h
  | entry :: rest, hLt => by
    intro e he
    unfold freezeTreeBorrowsOnReadAtProj at he
    cases he with
    | head _ =>
      have hM :=
        updateBorrowPermOnReadAtProj_meta all entry loc rTag rProj rOff rLen
          prots depth
      rw [hM.1]
      exact hLt entry (.head _)
    | tail _ hIn =>
      exact freezeTreeBorrowsOnReadAtProj_preserves_tag_lt
        (fun x hx => hLt x (.tail _ hx)) e hIn

theorem lookupBorrow_freezeTreeBorrowsOnReadAtProj_meta
    {all : List BorrowEntry} {loc rOff rLen depth tag : Nat}
    {rTag : Option Nat} {rProj : List ProjectionElem} {prots : List Nat}
    {e : BorrowEntry} :
    ∀ {bs : List BorrowEntry},
      lookupBorrow bs tag = some e →
      ∃ e',
        lookupBorrow
            (freezeTreeBorrowsOnReadAtProj all bs loc rTag rProj rOff rLen
              prots depth) tag = some e' ∧
        e'.targetLocal = e.targetLocal ∧
        e'.targetFrameDepth = e.targetFrameDepth ∧
        e'.targetProjection = e.targetProjection ∧
        e'.parentTag = e.parentTag ∧
        e'.rangeOffset = e.rangeOffset ∧
        e'.rangeLen = e.rangeLen ∧
        e'.allocDead = e.allocDead ∧
        e'.protector = e.protector ∧
        (∀ m, ReborrowPermMatchesMutV2026 m e.perm →
          ReborrowPermMatchesMutV2026 m e'.perm) ∧
        (e.perm ≠ .disabled → e'.perm ≠ .disabled)
  | [], h => by cases h
  | entry :: rest, h => by
    unfold lookupBorrow at h
    have hM :=
      updateBorrowPermOnReadAtProj_meta all entry loc rTag rProj rOff rLen
        prots depth
    cases hTag : Nat.beq entry.tag tag with
    | true =>
      rw [hTag] at h
      injection h with hE
      subst hE
      refine ⟨updateBorrowPermOnReadAtProj all entry loc rTag rProj rOff rLen
        prots depth, ?_, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1,
        hM.2.2.2.2.2.1, hM.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.1,
        hM.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2⟩
      unfold freezeTreeBorrowsOnReadAtProj lookupBorrow
      rw [hM.1, hTag]
    | false =>
      rw [hTag] at h
      let ⟨e', hL', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
        lookupBorrow_freezeTreeBorrowsOnReadAtProj_meta (all := all)
          (loc := loc) (rTag := rTag) (rProj := rProj) (rOff := rOff)
          (rLen := rLen) (prots := prots) (depth := depth) h
      refine ⟨e', ?_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      unfold freezeTreeBorrowsOnReadAtProj lookupBorrow
      rw [hM.1, hTag]
      exact hL'

/-- `freezeTreeBorrowsOnReadAtProj` never forges a borrow: a tag unresolved in
`bs` stays unresolved after the read-induced Tree Borrows transitions. -/
theorem lookupBorrow_freezeTreeBorrowsOnReadAtProj_none
    {all : List BorrowEntry} {loc rOff rLen depth tag : Nat}
    {rTag : Option Nat} {rProj : List ProjectionElem} {prots : List Nat} :
    ∀ {bs : List BorrowEntry},
      lookupBorrow bs tag = none →
      lookupBorrow
          (freezeTreeBorrowsOnReadAtProj all bs loc rTag rProj rOff rLen
            prots depth) tag = none
  | [], _ => rfl
  | entry :: rest, h => by
    unfold lookupBorrow at h
    have hM :=
      updateBorrowPermOnReadAtProj_meta all entry loc rTag rProj rOff rLen
        prots depth
    cases hTag : Nat.beq entry.tag tag with
    | true => rw [hTag] at h; cases h
    | false =>
      rw [hTag] at h
      unfold freezeTreeBorrowsOnReadAtProj lookupBorrow
      rw [hM.1, hTag]
      exact lookupBorrow_freezeTreeBorrowsOnReadAtProj_none h

theorem attachBorrowProtector_preserves_callerOwned {nLocals tag protId : Nat} :
    ∀ {bs : List BorrowEntry},
      BorrowsAllCallerOwnedV2026 nLocals bs →
      BorrowsAllCallerOwnedV2026 nLocals (attachBorrowProtector bs tag protId)
  | [], _ => fun _ h => nomatch h
  | entry :: rest, hAll => by
    intro e he
    unfold attachBorrowProtector at he
    cases hT : Nat.beq entry.tag tag with
    | true =>
      rw [hT] at he
      cases he with
      | head _ => exact hAll entry (.head _)
      | tail _ hIn =>
        exact attachBorrowProtector_preserves_callerOwned
          (fun x hx => hAll x (.tail _ hx)) e hIn
    | false =>
      rw [hT] at he
      cases he with
      | head _ => exact hAll entry (.head _)
      | tail _ hIn =>
        exact attachBorrowProtector_preserves_callerOwned
          (fun x hx => hAll x (.tail _ hx)) e hIn

theorem attachBorrowProtector_preserves_tag_lt {bound tag protId : Nat} :
    ∀ {bs : List BorrowEntry},
      (∀ e, e ∈ bs → e.tag < bound) →
      ∀ e, e ∈ attachBorrowProtector bs tag protId → e.tag < bound
  | [], _ => fun _ h => nomatch h
  | entry :: rest, hLt => by
    intro e he
    unfold attachBorrowProtector at he
    cases hT : Nat.beq entry.tag tag with
    | true =>
      rw [hT] at he
      cases he with
      | head _ => exact hLt entry (.head _)
      | tail _ hIn =>
        exact attachBorrowProtector_preserves_tag_lt
          (fun x hx => hLt x (.tail _ hx)) e hIn
    | false =>
      rw [hT] at he
      cases he with
      | head _ => exact hLt entry (.head _)
      | tail _ hIn =>
        exact attachBorrowProtector_preserves_tag_lt
          (fun x hx => hLt x (.tail _ hx)) e hIn

theorem lookupBorrow_attachBorrowProtector_meta {t protId tag : Nat}
    {e : BorrowEntry} :
    ∀ {bs : List BorrowEntry},
      lookupBorrow bs tag = some e →
      ∃ e',
        lookupBorrow (attachBorrowProtector bs t protId) tag = some e' ∧
        e'.targetLocal = e.targetLocal ∧
        e'.targetFrameDepth = e.targetFrameDepth ∧
        e'.targetProjection = e.targetProjection ∧
        e'.parentTag = e.parentTag ∧
        e'.rangeOffset = e.rangeOffset ∧
        e'.rangeLen = e.rangeLen ∧
        e'.allocDead = e.allocDead ∧
        e'.perm = e.perm ∧
        (tag = t → e'.protector = some protId) ∧
        (tag ≠ t → e'.protector = e.protector)
  | [], h => by cases h
  | entry :: rest, h => by
    unfold lookupBorrow at h
    cases hTag : Nat.beq entry.tag tag with
    | true =>
      rw [hTag] at h
      injection h with hE
      subst hE
      have hEntryTag : entry.tag = tag := Nat.eq_of_beq_eq_true hTag
      cases hT : Nat.beq entry.tag t with
      | true =>
        have hEqT : tag = t := hEntryTag.symm.trans (Nat.eq_of_beq_eq_true hT)
        refine ⟨{ entry with protector := some protId }, ?_,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          (fun _ => rfl), (fun hNe => False.elim (hNe hEqT))⟩
        unfold attachBorrowProtector
        rw [hT]
        unfold lookupBorrow
        rw [hTag]
      | false =>
        have hNeT : tag ≠ t := fun hEq => by
          have hBeq : Nat.beq entry.tag t = true := by
            rw [hEntryTag, hEq]; exact nat_beq_refl t
          rw [hBeq] at hT; cases hT
        refine ⟨entry, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          (fun hEq => False.elim (hNeT hEq)), (fun _ => rfl)⟩
        unfold attachBorrowProtector
        rw [hT]
        unfold lookupBorrow
        rw [hTag]
    | false =>
      rw [hTag] at h
      let ⟨e', hL', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
        lookupBorrow_attachBorrowProtector_meta (t := t) (protId := protId) h
      cases hT : Nat.beq entry.tag t with
      | true =>
        refine ⟨e', ?_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
        unfold attachBorrowProtector
        rw [hT]
        unfold lookupBorrow
        rw [hTag]
        exact hL'
      | false =>
        refine ⟨e', ?_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
        unfold attachBorrowProtector
        rw [hT]
        unfold lookupBorrow
        rw [hTag]
        exact hL'

/-- `attachBorrowProtector` never forges a borrow entry for an unresolved
tag. -/
theorem lookupBorrow_attachBorrowProtector_none {t protId tag : Nat} :
    ∀ {bs : List BorrowEntry},
      lookupBorrow bs tag = none →
      lookupBorrow (attachBorrowProtector bs t protId) tag = none
  | [], _ => rfl
  | entry :: rest, h => by
    unfold lookupBorrow at h
    cases hTag : Nat.beq entry.tag tag with
    | true => rw [hTag] at h; cases h
    | false =>
      rw [hTag] at h
      cases hT : Nat.beq entry.tag t with
      | true =>
        unfold attachBorrowProtector
        rw [hT]
        unfold lookupBorrow
        rw [hTag]
        exact lookupBorrow_attachBorrowProtector_none h
      | false =>
        unfold attachBorrowProtector
        rw [hT]
        unfold lookupBorrow
        rw [hTag]
        exact lookupBorrow_attachBorrowProtector_none h

/-- Entry invariant for single-frame symbolic execution on `mem`: empty
`callStack`, `activeCallee = none`, all borrows caller-owned (`depth ≠ 0` or
`nLocals ≤ targetLocal`), and every existing borrow tag `< mem.nextTag`. -/
structure CutEntryMemInvV2026 (nLocals : Nat) (mem : Memory) : Prop where
  callStackNil : mem.callStack = []
  activeCalleeNone : mem.activeCallee = none
  borrowsCallerOwned : BorrowsAllCallerOwnedV2026 nLocals mem.borrows
  nextTagFresh : NextTagFreshV2026 mem

/-- Running invariant for single-frame symbolic execution of `body` on `mem`:
`CutEntryMemInvV2026` except that the active body may also be `some body`
(the root body itself).

The trusted callee-to-caller `TerminatorKind.return_` restores
`activeCallee := some callerBody`, so a root frame that has returned from an
inlined call satisfies `activeCallee = some body`, never `none`. Stating every
step lemma and the core soundness proof against this weaker invariant is what
lets symbolic execution RESUME after a `.cutCall` cutpoint
(`cutExecTreeV2026_sound_run`). -/
structure CutRunMemInvV2026 (body : CapturedMir) (nLocals : Nat)
    (mem : Memory) : Prop where
  callStackNil : mem.callStack = []
  activeBodyRoot : mem.activeCallee = none ∨ mem.activeCallee = some body
  borrowsCallerOwned : BorrowsAllCallerOwnedV2026 nLocals mem.borrows
  nextTagFresh : NextTagFreshV2026 mem

theorem CutEntryMemInvV2026.toRun {nLocals : Nat} {mem : Memory}
    (h : CutEntryMemInvV2026 nLocals mem) (body : CapturedMir) :
    CutRunMemInvV2026 body nLocals mem :=
  ⟨h.callStackNil, Or.inl h.activeCalleeNone, h.borrowsCallerOwned,
   h.nextTagFresh⟩

/-- Under the running invariant, `stepMirFn body s` executes `body` itself. -/
theorem CutRunMemInvV2026.activeBody_eq {body : CapturedMir} {nLocals : Nat}
    {s : MachineState} (h : CutRunMemInvV2026 body nLocals s.memory) :
    activeBodyV2026 body s = body := by
  unfold activeBodyV2026
  cases h.activeBodyRoot with
  | inl hNone => rw [hNone]; rfl
  | inr hSome => rw [hSome]; rfl

/-- Memory transition invariant preserved across every straight-line symbolic
step (including `Rvalue.ref` deref-reborrows and `StatementKind.retag`).

Beyond `FramedMemV2026` (which only bounds counters from below and lets
`exposedAllocIds` grow), this pins down the fields a straight-line step may
never disturb: `globals`, `nextAllocId`, and `exposedAllocIds` are preserved
verbatim, every caller protector stays active (`activeProtectorsSuffix`: a
function-entry retag may only push fresh protectors in front), and no borrow is
forged for a stale tag (`noStaleBorrowForged`: every tag below the old
`nextTag` that was unresolved stays unresolved, so new borrows only ever use
fresh tags). -/
structure CutMemStepV2026 (nLocals : Nat) (mem mem' : Memory) : Prop where
  framed : FramedMemV2026 (fun _ => False) mem mem'
  globalsEq : mem'.globals = mem.globals
  callStackNil : mem'.callStack = []
  activeCalleeEq : mem'.activeCallee = mem.activeCallee
  borrowsCallerOwned : BorrowsAllCallerOwnedV2026 nLocals mem'.borrows
  nextTagFresh : NextTagFreshV2026 mem'
  borrowsMetaPreserved :
    ∀ tag e,
      lookupBorrow mem.borrows tag = some e →
      ∃ e',
        lookupBorrow mem'.borrows tag = some e' ∧
        e'.targetLocal = e.targetLocal ∧
        e'.targetFrameDepth = e.targetFrameDepth ∧
        e'.targetProjection = e.targetProjection ∧
        e'.parentTag = e.parentTag ∧
        e'.rangeOffset = e.rangeOffset ∧
        e'.rangeLen = e.rangeLen ∧
        e'.allocDead = e.allocDead ∧
        (e'.protector = e.protector ∨
          ∃ pid,
            e'.protector = some pid ∧
            mem.nextProtector ≤ pid ∧
            pid ∈ mem'.activeProtectors) ∧
        (∀ m, ReborrowPermMatchesMutV2026 m e.perm →
          ReborrowPermMatchesMutV2026 m e'.perm) ∧
        (e.perm ≠ .disabled → e'.perm ≠ .disabled)
  nextAllocIdEq : mem'.nextAllocId = mem.nextAllocId
  exposedAllocIdsEq : mem'.exposedAllocIds = mem.exposedAllocIds
  activeProtectorsSuffix :
    ∃ pre, mem'.activeProtectors = pre ++ mem.activeProtectors
  noStaleBorrowForged :
    ∀ tag, tag < mem.nextTag →
      lookupBorrow mem.borrows tag = none →
      lookupBorrow mem'.borrows tag = none

theorem CutMemStepV2026.refl {body : CapturedMir} {nLocals : Nat}
    {mem : Memory} (h : CutRunMemInvV2026 body nLocals mem) :
    CutMemStepV2026 nLocals mem mem :=
  ⟨FramedMemV2026.refl _ mem, rfl, h.callStackNil, rfl,
   h.borrowsCallerOwned, h.nextTagFresh,
   fun _ e hL =>
     ⟨e, hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl,
       (fun _ hm => hm), id⟩,
   rfl, rfl, ⟨[], rfl⟩, fun _ _ hN => hN⟩

theorem CutMemStepV2026.trans {nLocals : Nat} {m₁ m₂ m₃ : Memory}
    (h₁₂ : CutMemStepV2026 nLocals m₁ m₂)
    (h₂₃ : CutMemStepV2026 nLocals m₂ m₃) :
    CutMemStepV2026 nLocals m₁ m₃ :=
  ⟨h₁₂.framed.trans h₂₃.framed,
   h₂₃.globalsEq.trans h₁₂.globalsEq,
   h₂₃.callStackNil, h₂₃.activeCalleeEq.trans h₁₂.activeCalleeEq,
   h₂₃.borrowsCallerOwned, h₂₃.nextTagFresh,
   fun tag e hL => by
     let ⟨e₂, hL₂, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀⟩ :=
       h₁₂.borrowsMetaPreserved tag e hL
     let ⟨e₃, hL₃, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀⟩ :=
       h₂₃.borrowsMetaPreserved tag e₂ hL₂
     have hProt :
         e₃.protector = e.protector ∨
           ∃ pid,
             e₃.protector = some pid ∧
             m₁.nextProtector ≤ pid ∧
             pid ∈ m₃.activeProtectors := by
       cases b₈ with
       | inl hEq₂₃ =>
         cases a₈ with
         | inl hEq₁₂ => exact Or.inl (hEq₂₃.trans hEq₁₂)
         | inr hNew₁₂ =>
           let ⟨pid, hP, hLe, hIn₂⟩ := hNew₁₂
           let ⟨p₂, hSuf⟩ := h₂₃.activeProtectorsSuffix
           refine Or.inr ⟨pid, hEq₂₃.trans hP, hLe, ?_⟩
           rw [hSuf]
           exact (list_mem_append_iff).mpr (Or.inr hIn₂)
       | inr hNew₂₃ =>
         let ⟨pid, hP, hLe, hIn₃⟩ := hNew₂₃
         exact Or.inr
           ⟨pid, hP, Nat.le_trans h₁₂.framed.nextProtectorLe hLe, hIn₃⟩
     exact ⟨e₃, hL₃, b₁.trans a₁, b₂.trans a₂, b₃.trans a₃, b₄.trans a₄,
       b₅.trans a₅, b₆.trans a₆, b₇.trans a₇, hProt,
       (fun m hm => b₉ m (a₉ m hm)), (fun hNe => b₁₀ (a₁₀ hNe))⟩,
   h₂₃.nextAllocIdEq.trans h₁₂.nextAllocIdEq,
   h₂₃.exposedAllocIdsEq.trans h₁₂.exposedAllocIdsEq,
   (by
     let ⟨p₁, e₁⟩ := h₁₂.activeProtectorsSuffix
     let ⟨p₂, e₂⟩ := h₂₃.activeProtectorsSuffix
     exact ⟨p₂ ++ p₁, by rw [e₂, e₁, List.append_assoc]⟩),
   fun tag hLt hN =>
     h₂₃.noStaleBorrowForged tag
       (Nat.lt_of_lt_of_le hLt h₁₂.framed.nextTagLe)
       (h₁₂.noStaleBorrowForged tag hLt hN)⟩

theorem CutMemStepV2026.toEntry {nLocals : Nat} {m₁ m₂ : Memory}
    (hInv : CutEntryMemInvV2026 nLocals m₁)
    (h : CutMemStepV2026 nLocals m₁ m₂) :
    CutEntryMemInvV2026 nLocals m₂ :=
  ⟨h.callStackNil, h.activeCalleeEq.trans hInv.activeCalleeNone,
   h.borrowsCallerOwned, h.nextTagFresh⟩

theorem CutMemStepV2026.toRun {body : CapturedMir} {nLocals : Nat}
    {m₁ m₂ : Memory} (hInv : CutRunMemInvV2026 body nLocals m₁)
    (h : CutMemStepV2026 nLocals m₁ m₂) :
    CutRunMemInvV2026 body nLocals m₂ :=
  ⟨h.callStackNil, by rw [h.activeCalleeEq]; exact hInv.activeBodyRoot,
   h.borrowsCallerOwned, h.nextTagFresh⟩

private theorem bool_match_true_eq {α : Type} {b : Bool} {u v res : α} :
    b = true → v = res → (match b with | false => u | true => v) = res := by
  intro hb hv
  rw [hb]
  exact hv

private theorem bool_match_true_first_eq {α : Type} {b : Bool} {u v res : α} :
    b = true → v = res → (match b with | true => v | false => u) = res := by
  intro hb hv
  rw [hb]
  exact hv

private theorem bool_match_false_eq {α : Type} {b : Bool} {u v res : α} :
    b = false → u = res → (match b with | true => v | false => u) = res := by
  intro hb hu
  rw [hb]
  exact hu

private abbrev borrowKindPermV2026 (borrowKind : BorrowKind)
    (decls : List LocalDecl) (layouts : LayoutTable) (place : Place) :
    TreeBorrowPerm :=
  match borrowKind with
  | .shared => sharedBorrowPerm decls layouts place
  | .mut _ => mutableBorrowPerm decls layouts place

private theorem borrowKindPerm_matches_mut (borrowKind : BorrowKind)
    (decls : List LocalDecl) (layouts : LayoutTable) (place : Place) :
    ReborrowPermMatchesMutV2026
      (match borrowKind with | .shared => .not | .mut _ => .mut)
      (borrowKindPermV2026 borrowKind decls layouts place) := by
  cases borrowKind with
  | shared => exact sharedBorrowPerm_matches_not decls layouts place
  | «mut» _ => exact mutableBorrowPerm_matches_mut decls layouts place

/-- Structural closure of return-safety confinement across a real
`Trusted.Rustc.V2026_06_01.MirSemantics.evalRvalue` deref-reborrow on a
caller-owned borrow-table referent (`callerLocals`). -/
theorem evalRvalue_ref_deref_callerLocal_preserves_confinement
    {body : CapturedMir}
    {locals : List LocalSlot} {borrowKind : BorrowKind} {srcLid : Local}
    {mem : Memory} {decls : List LocalDecl} {layouts : LayoutTable}
    {parentPtr : ProvenancePtr} {ptrSz : Nat} {parentEntry : BorrowEntry}
    {targetRootVal : Value} {fullProj : List ProjectionElem}
    {residualOffset : Nat} {callerGlobals : List CapturedAllocation}
    (hInv : CutRunMemInvV2026 body (length locals) mem)
    (hGlobals : mem.globals = callerGlobals)
    (hSlot : get? locals srcLid = some (.init (.ptr parentPtr ptrSz)))
    (hSz : ptrSz = layoutPointerBytes layouts)
    (hAlign :
      checkDerefAlign decls layouts
        (placeTyResolved decls layouts
          { local_ := srcLid, projection := [.deref] })
        parentPtr.offsetBytes = true)
    (hLook : lookupBorrow mem.borrows parentPtr.tag = some parentEntry)
    (hPerm :
      match parentEntry.perm with
      | .disabled => False
      | .frozen =>
        match borrowKind with
        | .shared => True
        | .mut _ => False
      | .cell => True
      | .reservedFrz _ => True
      | .reservedIM => True
      | .unique => True)
    (hCallerTarget :
      get? mem.callerLocals parentEntry.targetLocal = some (.init targetRootVal))
    (hResolve :
      resolveRefDerefTarget? locals targetRootVal parentEntry parentPtr []
        [] layouts
        (placeTyResolved decls layouts
          { local_ := srcLid, projection := [.deref] })
        (placeTyResolved decls layouts
          { local_ := srcLid, projection := [.deref] })
        false decls layouts = some (some (fullProj, residualOffset)))
    (hNoReadUB :
      let perm :=
        match borrowKind with
        | .shared =>
          sharedBorrowPerm decls layouts
            { local_ := srcLid, projection := [.deref] }
        | .mut _ =>
          mutableBorrowPerm decls layouts
            { local_ := srcLid, projection := [.deref] }
      let skipInitRead :=
        match perm with
        | .cell => true
        | .reservedFrz _ =>
          placeIsZeroSized decls layouts
            { local_ := srcLid, projection := [.deref] }
        | .reservedIM =>
          placeIsZeroSized decls layouts
            { local_ := srcLid, projection := [.deref] }
        | .unique =>
          placeIsZeroSized decls layouts
            { local_ := srcLid, projection := [.deref] }
        | .frozen =>
          placeIsZeroSized decls layouts
            { local_ := srcLid, projection := [.deref] }
        | .disabled =>
          placeIsZeroSized decls layouts
            { local_ := srcLid, projection := [.deref] }
      (match mem.borrows with
       | [] => false
       | _ :: rest =>
         match rest with
         | [] => false
         | _ :: _ =>
           match skipInitRead with
           | true => false
           | false =>
             hasTreeReadUB mem.borrows mem.borrows mem.activeProtectors
               parentEntry.targetLocal (.some parentPtr.tag) fullProj
               parentEntry.rangeOffset parentEntry.rangeLen
               parentEntry.targetFrameDepth) = false)
    (hDepth0 : parentEntry.targetFrameDepth = 0) :
    let childVal : Value :=
      .ptr { allocId := mem.nextTag, offsetBytes := residualOffset }
        (layoutPointerBytes layouts)
    ∃ mem',
      evalRvalue locals
          (.ref borrowKind { local_ := srcLid, projection := [.deref] })
          mem decls layouts = .ok childVal locals mem' ∧
      CutMemStepV2026 (length locals) mem mem' ∧
      (∃ childE,
        lookupBorrow mem'.borrows mem.nextTag = some childE ∧
        childE.targetLocal = parentEntry.targetLocal ∧
        childE.targetFrameDepth = parentEntry.targetFrameDepth ∧
        childE.targetProjection = fullProj ∧
        childE.rangeOffset = parentEntry.rangeOffset ∧
        childE.rangeLen = parentEntry.rangeLen ∧
        childE.allocDead = parentEntry.allocDead ∧
        childE.parentTag = some parentPtr.tag ∧
        childE.protector = none ∧
        ReborrowPermMatchesMutV2026
          (match borrowKind with | .shared => .not | .mut _ => .mut)
          childE.perm) ∧
      parentPtr.tag < mem.nextTag ∧
      ValueNoFrameDanglingPtrV2026 0 (length locals) mem' childVal ∧
      HasEscapingRodataPtrV2026 callerGlobals mem' childVal = false ∧
      mem'.nextTag = Nat.add mem.nextTag 1 ∧
      mem'.activeProtectors = mem.activeProtectors ∧
      mem'.nextProtector = mem.nextProtector := by
  intro childVal
  have hGe : length locals ≤ parentEntry.targetLocal := by
    cases hInv.borrowsCallerOwned parentEntry (lookupBorrow_mem hLook) with
    | inl hNe => exact False.elim (hNe hDepth0)
    | inr hG => exact hG
  have hActiveNone :
      activeFrameSlot? locals mem.callStack parentEntry.targetFrameDepth
        parentEntry.targetLocal = none := by
    rw [hInv.callStackNil]
    show get? locals parentEntry.targetLocal = none
    have hGen : ∀ (xs : List LocalSlot) (idx : Nat),
        length xs ≤ idx → get? xs idx = none := by
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons _ rest ih =>
        intro idx hL
        cases idx with
        | zero => cases hL
        | succ k => exact ih k (Nat.le_of_succ_le_succ hL)
    exact hGen locals parentEntry.targetLocal hGe
  have hForeignSome :
      foreignFrameSlot? mem.callStack mem.callerLocals
        parentEntry.targetFrameDepth parentEntry.targetLocal =
        some (.init targetRootVal) := by
    rw [hInv.callStackNil]
    exact hCallerTarget
  let place : Place := { local_ := srcLid, projection := [.deref] }
  let perm : TreeBorrowPerm :=
    borrowKindPermV2026 borrowKind decls layouts place
  let skipInitRead : Bool :=
    match perm with
    | .cell => true
    | .reservedFrz _ => placeIsZeroSized decls layouts place
    | .reservedIM => placeIsZeroSized decls layouts place
    | .unique => placeIsZeroSized decls layouts place
    | .frozen => placeIsZeroSized decls layouts place
    | .disabled => placeIsZeroSized decls layouts place
  let borrowsAfterRead : List BorrowEntry :=
    match skipInitRead with
    | true => mem.borrows
    | false =>
      freezeTreeBorrowsOnReadAtProj mem.borrows mem.borrows
        parentEntry.targetLocal (.some parentPtr.tag) fullProj
        parentEntry.rangeOffset parentEntry.rangeLen mem.activeProtectors
        parentEntry.targetFrameDepth
  let childEntry : BorrowEntry :=
    { tag := mem.nextTag
      targetLocal := parentEntry.targetLocal
      targetFrameDepth := parentEntry.targetFrameDepth
      allocDead := parentEntry.allocDead
      targetProjection := fullProj
      perm := perm
      rangeOffset := parentEntry.rangeOffset
      rangeLen := parentEntry.rangeLen
      parentTag := .some parentPtr.tag }
  let mem' : Memory :=
    { mem with
      borrows := childEntry :: borrowsAfterRead
      nextTag := Nat.add mem.nextTag 1 }
  have hEval : evalRvalue locals (.ref borrowKind place) mem decls layouts =
      .ok childVal locals mem' := by
    unfold evalRvalue
    dsimp only [evalRvalueRefDeref, place, stripTransparentProjections]
    rw [hSlot]
    dsimp only
    rw [hSz, nat_beq_refl (layoutPointerBytes layouts)]
    dsimp only [Bool.and]
    refine bool_match_true_eq ?_ ?_
    · cases hPt : placeTyResolved decls layouts place with
      | none => rw [hPt] at hAlign; exact hAlign
      | some pt => rw [hPt] at hAlign; exact hAlign
    rw [hLook]
    dsimp only
    have hFD :
        foreignFrameDeclsAndLayouts mem.callStack layouts
          parentEntry.targetFrameDepth parentEntry.targetLocal =
          ([], layouts) := by
      rw [hInv.callStackNil]; rfl
    cases borrowKind with
    | shared =>
      cases hP : parentEntry.perm with
      | disabled => rw [hP] at hPerm; exact False.elim hPerm
      | cell | reservedFrz | reservedIM | unique | frozen =>
        dsimp only [resolveBorrowProjectionElems, childVal, mem', childEntry,
          borrowsAfterRead, skipInitRead, perm, borrowKindPermV2026, place]
          at hNoReadUB ⊢
        rw [hActiveNone, hForeignSome]
        dsimp only
        rw [hFD]
        dsimp only
        rw [hResolve]
        dsimp only
        cases hPV : sharedBorrowPerm decls layouts
            { local_ := srcLid, projection := [.deref] } with
        | cell =>
          cases mem.borrows with
          | nil => rfl
          | cons _ rest => cases rest <;> rfl
        | reservedFrz | reservedIM | unique | frozen | disabled =>
          rw [hPV] at hNoReadUB
          refine bool_match_false_eq ?_ rfl
          cases hBs : mem.borrows with
          | nil => rfl
          | cons _ rest =>
            cases rest with
            | nil => rfl
            | cons _ _ =>
              rw [hBs] at hNoReadUB
              cases hZ : placeIsZeroSized decls layouts
                  { local_ := srcLid, projection := [.deref] } with
              | true => rfl
              | false => rw [hZ] at hNoReadUB; exact hNoReadUB
    | «mut» _ =>
      cases hP : parentEntry.perm with
      | disabled | frozen => rw [hP] at hPerm; exact False.elim hPerm
      | cell | reservedFrz | reservedIM | unique =>
        dsimp only [resolveBorrowProjectionElems, childVal, mem', childEntry,
          borrowsAfterRead, skipInitRead, perm, borrowKindPermV2026, place]
          at hNoReadUB ⊢
        rw [hActiveNone, hForeignSome]
        dsimp only
        rw [hFD]
        dsimp only
        rw [hResolve]
        dsimp only
        cases hPV : mutableBorrowPerm decls layouts
            { local_ := srcLid, projection := [.deref] } with
        | cell =>
          cases mem.borrows with
          | nil => rfl
          | cons _ rest => cases rest <;> rfl
        | reservedFrz | reservedIM | unique | frozen | disabled =>
          rw [hPV] at hNoReadUB
          refine bool_match_false_eq ?_ rfl
          cases hBs : mem.borrows with
          | nil => rfl
          | cons _ rest =>
            cases rest with
            | nil => rfl
            | cons _ _ =>
              rw [hBs] at hNoReadUB
              cases hZ : placeIsZeroSized decls layouts
                  { local_ := srcLid, projection := [.deref] } with
              | true => rfl
              | false => rw [hZ] at hNoReadUB; exact hNoReadUB
  have hAfterCO : BorrowsAllCallerOwnedV2026 (length locals) borrowsAfterRead := by
    dsimp only [borrowsAfterRead]
    cases skipInitRead with
    | true => exact hInv.borrowsCallerOwned
    | false =>
      exact freezeTreeBorrowsOnReadAtProj_preserves_callerOwned
        hInv.borrowsCallerOwned
  have hAfterFresh : ∀ e, e ∈ borrowsAfterRead → e.tag < mem.nextTag := by
    dsimp only [borrowsAfterRead]
    cases skipInitRead with
    | true => exact hInv.nextTagFresh
    | false =>
      exact freezeTreeBorrowsOnReadAtProj_preserves_tag_lt hInv.nextTagFresh
  have hCO' : BorrowsAllCallerOwnedV2026 (length locals) mem'.borrows := by
    intro e he
    cases he with
    | head _ => exact Or.inr hGe
    | tail _ hIn => exact hAfterCO e hIn
  have hFresh' : NextTagFreshV2026 mem' := by
    intro e he
    cases he with
    | head _ => exact Nat.lt_succ_self mem.nextTag
    | tail _ hIn =>
      exact Nat.lt_trans (hAfterFresh e hIn) (Nat.lt_succ_self mem.nextTag)
  have hMeta' :
      ∀ tag e,
        lookupBorrow mem.borrows tag = some e →
        ∃ e',
          lookupBorrow mem'.borrows tag = some e' ∧
          e'.targetLocal = e.targetLocal ∧
          e'.targetFrameDepth = e.targetFrameDepth ∧
          e'.targetProjection = e.targetProjection ∧
          e'.parentTag = e.parentTag ∧
          e'.rangeOffset = e.rangeOffset ∧
          e'.rangeLen = e.rangeLen ∧
          e'.allocDead = e.allocDead ∧
          (e'.protector = e.protector ∨
            ∃ pid,
              e'.protector = some pid ∧
              mem.nextProtector ≤ pid ∧
              pid ∈ mem'.activeProtectors) ∧
          (∀ m, ReborrowPermMatchesMutV2026 m e.perm →
            ReborrowPermMatchesMutV2026 m e'.perm) ∧
          (e.perm ≠ .disabled → e'.perm ≠ .disabled) := by
    intro tag e hL
    have hTagLt : tag < mem.nextTag := by
      have hEq : e.tag = tag := by
        have hGen : ∀ {bs : List BorrowEntry} {t : Nat} {x : BorrowEntry},
            lookupBorrow bs t = some x → x.tag = t := by
          intro bs
          induction bs with
          | nil => intro _ _ h; cases h
          | cons b rest ih =>
            intro t x h
            unfold lookupBorrow at h
            cases hB : Nat.beq b.tag t with
            | true =>
              rw [hB] at h; injection h with hX; subst hX
              exact Nat.eq_of_beq_eq_true hB
            | false => rw [hB] at h; exact ih h
        exact hGen hL
      rw [← hEq]
      exact hInv.nextTagFresh e (lookupBorrow_mem hL)
    have hHeadNe : Nat.beq mem.nextTag tag = false :=
      nat_beq_false_of_ne_v2026 (Nat.ne_of_gt hTagLt)
    dsimp only [mem', borrowsAfterRead]
    cases skipInitRead with
    | true =>
      refine ⟨e, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl,
        (fun _ hm => hm), id⟩
      unfold lookupBorrow
      rw [hHeadNe]
      exact hL
    | false =>
      let ⟨e', hL', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
        lookupBorrow_freezeTreeBorrowsOnReadAtProj_meta (all := mem.borrows)
          (loc := parentEntry.targetLocal) (rTag := some parentPtr.tag)
          (rProj := fullProj) (rOff := parentEntry.rangeOffset)
          (rLen := parentEntry.rangeLen) (prots := mem.activeProtectors)
          (depth := parentEntry.targetFrameDepth) hL
      refine ⟨e', ?_, h1, h2, h3, h4, h5, h6, h7, Or.inl h8, h9, h10⟩
      unfold lookupBorrow
      rw [hHeadNe]
      exact hL'
  have hNoStale' :
      ∀ tag, tag < mem.nextTag →
        lookupBorrow mem.borrows tag = none →
        lookupBorrow mem'.borrows tag = none := by
    intro tag hTagLt hN
    have hHeadNe : Nat.beq mem.nextTag tag = false :=
      nat_beq_false_of_ne_v2026 (Nat.ne_of_gt hTagLt)
    dsimp only [mem', borrowsAfterRead]
    cases skipInitRead with
    | true =>
      unfold lookupBorrow
      rw [hHeadNe]
      exact hN
    | false =>
      unfold lookupBorrow
      rw [hHeadNe]
      exact lookupBorrow_freezeTreeBorrowsOnReadAtProj_none hN
  have hStep : CutMemStepV2026 (length locals) mem mem' :=
    ⟨⟨fun _ _ h _ => h, Nat.le_refl _, Nat.le_succ _, Nat.le_refl _,
      rfl, rfl, rfl, rfl, fun _ h => h, rfl⟩,
     rfl, hInv.callStackNil, rfl, hCO', hFresh', hMeta',
     rfl, rfl, ⟨[], rfl⟩, hNoStale'⟩
  have hChildLook :
      lookupBorrow mem'.borrows mem.nextTag = some childEntry := by
    unfold lookupBorrow
    dsimp only [mem', childEntry]
    rw [nat_beq_refl mem.nextTag]
  have hParentTagLt : parentPtr.tag < mem.nextTag := by
    have hEq : parentEntry.tag = parentPtr.tag := by
      have hGen : ∀ {bs : List BorrowEntry} {t : Nat} {x : BorrowEntry},
          lookupBorrow bs t = some x → x.tag = t := by
        intro bs
        induction bs with
        | nil => intro _ _ h; cases h
        | cons b rest ih =>
          intro t x h
          unfold lookupBorrow at h
          cases hB : Nat.beq b.tag t with
          | true =>
            rw [hB] at h; injection h with hX; subst hX
            exact Nat.eq_of_beq_eq_true hB
          | false => rw [hB] at h; exact ih h
      exact hGen hLook
    rw [← hEq]
    exact hInv.nextTagFresh parentEntry (lookupBorrow_mem hLook)
  have hNoDang :
      ValueNoFrameDanglingPtrV2026 0 (length locals) mem' childVal :=
    (valueNoFrameDanglingPtr_of_entry_callerLocals (mem := mem')
      hInv.callStackNil hCO' childVal).1
  have hNoRo : HasEscapingRodataPtrV2026 callerGlobals mem' childVal = false :=
    hasEscapingRodataPtr_entry_false callerGlobals mem' hGlobals childVal
  exact ⟨mem', hEval, hStep,
    ⟨childEntry, hChildLook, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      borrowKindPerm_matches_mut borrowKind decls layouts place⟩,
    hParentTagLt, hNoDang, hNoRo, rfl, rfl, rfl⟩

/-- Structural closure of return-safety confinement across a real
`Trusted.Rustc.V2026_06_01.MirSemantics.evalRvalue` deref-reborrow on a global
allocation pointer (`lookupGlobalAlloc`). -/
theorem evalRvalue_ref_deref_global_preserves_confinement
    {body : CapturedMir}
    {locals : List LocalSlot} {borrowKind : BorrowKind} {srcLid : Local}
    {mem : Memory} {decls : List LocalDecl} {layouts : LayoutTable}
    {parentPtr : ProvenancePtr} {ptrSz : Nat} {alloc : CapturedAllocation}
    {callerGlobals : List CapturedAllocation}
    (hInv : CutRunMemInvV2026 body (length locals) mem)
    (hGlobals : mem.globals = callerGlobals)
    (hSlot : get? locals srcLid = some (.init (.ptr parentPtr ptrSz)))
    (hSz : ptrSz = layoutPointerBytes layouts)
    (hNoBorrow : lookupBorrow mem.borrows parentPtr.tag = none)
    (hGlobal : lookupGlobalAlloc mem.globals parentPtr.allocId = some alloc)
    (hAlign :
      checkDerefAlign decls layouts
        (placeTyResolved decls layouts
          { local_ := srcLid, projection := [.deref] })
        parentPtr.offsetBytes = true)
    (hGlobAlign :
      checkGlobalAllocAlign decls layouts
        (placeTyResolved decls layouts
          { local_ := srcLid, projection := [.deref] })
        alloc parentPtr.offsetBytes = true)
    (hBounds :
      let reqBytes :=
        match placeTyResolved decls layouts
            { local_ := srcLid, projection := [.deref] } with
        | some accTy =>
          match tyByteSize decls layouts accTy with
          | some n => n
          | none => 0
        | none => 0
      Nat.ble (Nat.add parentPtr.offsetBytes reqBytes)
        (length alloc.bytes) = true)
    (hMut :
      match borrowKind with
      | .shared => True
      | .mut _ =>
        match alloc.mutability with
        | .not => False
        | .mut => True) :
    let childVal : Value := .ptr parentPtr (layoutPointerBytes layouts)
    evalRvalue locals
        (.ref borrowKind { local_ := srcLid, projection := [.deref] })
        mem decls layouts = .ok childVal locals mem ∧
      CutMemStepV2026 (length locals) mem mem ∧
      ValueConfinedToGlobalsV2026 callerGlobals childVal ∧
      ValueNoFrameDanglingPtrV2026 0 (length locals) mem childVal ∧
      HasEscapingRodataPtrV2026 callerGlobals mem childVal = false := by
  intro childVal
  have hOffLe : Nat.ble parentPtr.offsetBytes (length alloc.bytes) = true := by
    have hLe := (nat_ble_iff _ _).mp hBounds
    exact (nat_ble_iff _ _).mpr (Nat.le_trans (Nat.le_add_right _ _) hLe)
  have hReqLeRem :
      let reqBytes :=
        match placeTyResolved decls layouts
            { local_ := srcLid, projection := [.deref] } with
        | some accTy =>
          match tyByteSize decls layouts accTy with
          | some n => n
          | none => 0
        | none => 0
      Nat.ble reqBytes (Nat.sub (length alloc.bytes) parentPtr.offsetBytes) =
        true := by
    dsimp only
    have hLe := (nat_ble_iff _ _).mp hBounds
    exact (nat_ble_iff _ _).mpr
      (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hLe))
  have hWOk :
      (match placeTyResolved decls layouts
          { local_ := srcLid, projection := [.deref] } with
       | some accTy =>
         match tyByteSize decls layouts accTy with
         | some reqB =>
           Nat.ble (Nat.add parentPtr.offsetBytes reqB) (length alloc.bytes)
         | none => true
       | none => true) = true := by
    dsimp only at hBounds
    cases hPt : placeTyResolved decls layouts
        { local_ := srcLid, projection := [.deref] } with
    | none => rfl
    | some accTy =>
      dsimp only
      rw [hPt] at hBounds
      dsimp only at hBounds
      cases hSzTy : tyByteSize decls layouts accTy with
      | none => rfl
      | some reqB =>
        dsimp only
        rw [hSzTy] at hBounds
        dsimp only at hBounds
        exact hBounds
  have hEval :
      evalRvalue locals
        (.ref borrowKind { local_ := srcLid, projection := [.deref] })
        mem decls layouts = .ok childVal locals mem := by
    unfold evalRvalue
    dsimp only [evalRvalueRefDeref, stripTransparentProjections]
    rw [hSlot]
    dsimp only
    rw [hSz, nat_beq_refl (layoutPointerBytes layouts)]
    dsimp only [Bool.and]
    refine bool_match_true_eq ?_ ?_
    · cases hPt : placeTyResolved decls layouts
          { local_ := srcLid, projection := [.deref] } with
      | none => rw [hPt] at hAlign; exact hAlign
      | some pt => rw [hPt] at hAlign; exact hAlign
    rw [hNoBorrow, hGlobal]
    dsimp only [stripTransparentProjections]
    refine bool_match_true_eq ?_ ?_
    · cases hPt : placeTyResolved decls layouts
          { local_ := srcLid, projection := [.deref] } with
      | none => rfl
      | some accTy =>
        dsimp only
        rw [hPt] at hGlobAlign hWOk
        dsimp only at hWOk
        rw [hGlobAlign]
        cases hSzTy : tyByteSize decls layouts accTy with
        | none => rfl
        | some reqB =>
          dsimp only
          rw [hSzTy] at hWOk
          dsimp only at hWOk
          rw [hWOk]
    unfold evalGlobalThinPtrDerefBorrow
    dsimp only [Bool.and, resolveBorrowProjectionElems,
      stripTransparentProjections, normalizeSubsliceProjections]
    rw [nat_beq_refl (layoutPointerBytes layouts)]
    refine bool_match_true_eq ?_ ?_
    · cases hK : borrowKind <;> cases hM : alloc.mutability
      · exact hOffLe
      · exact hOffLe
      · rw [hK, hM] at hMut; exact False.elim hMut
      · exact hOffLe
    rw [hAlign, hGlobAlign]
    refine bool_match_true_first_eq ?_ rfl
    dsimp only at hReqLeRem
    cases hPt : placeTyResolved decls layouts
        { local_ := srcLid, projection := [.deref] } with
    | none =>
      rw [hPt] at hReqLeRem
      dsimp only at hReqLeRem ⊢
      rw [hReqLeRem]
    | some pt =>
      rw [hPt] at hReqLeRem
      dsimp only at hReqLeRem ⊢
      cases hSzTy : tyByteSize decls layouts pt with
      | none =>
        rw [hSzTy] at hReqLeRem
        dsimp only at hReqLeRem ⊢
        rw [hReqLeRem]
      | some n =>
        rw [hSzTy] at hReqLeRem
        dsimp only at hReqLeRem ⊢
        rw [hReqLeRem]
  have hConf : ValueConfinedToGlobalsV2026 callerGlobals childVal :=
    valueConfinedToGlobals_ptr (by rw [← hGlobals, hGlobal]; rfl)
  have hNoDang :
      ValueNoFrameDanglingPtrV2026 0 (length locals) mem childVal :=
    (valueNoFrameDanglingPtr_of_entry_callerLocals hInv.callStackNil
      hInv.borrowsCallerOwned childVal).1
  have hNoRo : HasEscapingRodataPtrV2026 callerGlobals mem childVal = false :=
    hasEscapingRodataPtr_entry_false callerGlobals mem hGlobals childVal
  exact ⟨hEval, CutMemStepV2026.refl hInv, hConf, hNoDang, hNoRo⟩

private theorem lookupBorrow_tag_eq {tag : Nat} {e : BorrowEntry} :
    ∀ {bs : List BorrowEntry}, lookupBorrow bs tag = some e → e.tag = tag
  | [], h => by cases h
  | b :: rest, h => by
    unfold lookupBorrow at h
    cases hB : Nat.beq b.tag tag with
    | true =>
      rw [hB] at h
      injection h with hEq
      subst hEq
      exact Nat.eq_of_beq_eq_true hB
    | false =>
      rw [hB] at h
      exact lookupBorrow_tag_eq h

private theorem list_get?_some_lt_length {α : Type} :
    ∀ {xs : List α} {idx : Nat} {x : α},
      get? xs idx = some x → idx < xs.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: rest, idx + 1, _, h =>
    Nat.succ_lt_succ (list_get?_some_lt_length (xs := rest) h)

private theorem list_set_eq_of_get? {α : Type} :
    ∀ {xs : List α} {idx : Nat} {x : α},
      get? xs idx = some x → xs.set idx x = xs
  | [], _, _, h => by cases h
  | y :: rest, 0, x, h => by
    injection h with hEq
    subst hEq
    rfl
  | y :: rest, idx + 1, x, h =>
    congrArg (y :: ·) (list_set_eq_of_get? h)

/-- Writing back the exact element already present at `idx` leaves `xs`
unchanged. -/
theorem seqSet?_same_of_get? {α : Type} {xs : List α} {idx : Nat} {x : α}
    (h : get? xs idx = some x) : set? xs idx x = some xs := by
  unfold set?
  rw [ite_true_of (list_get?_some_lt_length h), list_set_eq_of_get? h]

/-- Structural closure of return-safety confinement across a real
`Trusted.Rustc.V2026_06_01.MirSemantics.evalStmt` function-entry retag
(`StatementKind.retag .fnEntry`) on a caller-owned borrow-table `&T`/`&mut T`
local: allocates fresh child tag `s.memory.nextTag`, attaches protector
`s.memory.nextProtector`, pushes it onto `activeProtectors`, preserves
`CutMemStepV2026`, `ValueNoFrameDanglingPtrV2026`, and
`HasEscapingRodataPtrV2026 = false`. -/
theorem evalStmt_retag_fnEntry_callerLocal_preserves_confinement
    {body : CapturedMir} {s : MachineState} {lid : Local}
    {decls : List LocalDecl} {layouts : LayoutTable}
    {parentPtr : ProvenancePtr} {ptrSz : Nat} {decl : LocalDecl}
    {mutability : Mutability} {pointee : RigidTy} {parentEntry : BorrowEntry}
    {locals' : List LocalSlot} {callerGlobals : List CapturedAllocation}
    (hInv : CutRunMemInvV2026 body (length s.frame.locals) s.memory)
    (hGlobals : s.memory.globals = callerGlobals)
    (hSlot : get? s.frame.locals lid = some (.init (.ptr parentPtr ptrSz)))
    (hDecl : get? decls lid = some decl)
    (hRefTy : decl.ty.kind = .ref mutability pointee)
    (hInhab : rigidTyIsUninhabited 16 pointee = false)
    (hLook : lookupBorrow s.memory.borrows parentPtr.tag = some parentEntry)
    (hPerm :
      match parentEntry.perm with
      | .disabled => False
      | .unique => True
      | .reservedFrz _ => True
      | .reservedIM => True
      | .frozen => True
      | .cell => True)
    (hNoReadUB :
      let skipInitRead : Bool :=
        match fnEntryRetagPerm mutability pointee with
        | .cell => true
        | .unique => rigidTyIsZeroSized 16 pointee
        | .reservedFrz _ => rigidTyIsZeroSized 16 pointee
        | .reservedIM => rigidTyIsZeroSized 16 pointee
        | .frozen => rigidTyIsZeroSized 16 pointee
        | .disabled => rigidTyIsZeroSized 16 pointee
      (match skipInitRead with
       | true => false
       | false =>
         hasTreeReadUB s.memory.borrows s.memory.borrows
           s.memory.activeProtectors parentEntry.targetLocal
           (.some parentPtr.tag) parentEntry.targetProjection
           parentEntry.rangeOffset parentEntry.rangeLen
           parentEntry.targetFrameDepth) = false)
    (hSet :
      set? s.frame.locals lid
          (.init (.ptr
            { allocId := s.memory.nextTag
              offsetBytes := parentPtr.offsetBytes } ptrSz)) =
        some locals') :
    let childVal : Value :=
      .ptr { allocId := s.memory.nextTag
             offsetBytes := parentPtr.offsetBytes } ptrSz
    ∃ mem' : Memory,
      evalStmt s
          { kind := .retag .fnEntry { local_ := lid, projection := [] }
            span := "" }
          decls layouts =
        MirStepNode.step (advanceStmt s locals' mem') ∧
      CutMemStepV2026 (length s.frame.locals) s.memory mem' ∧
      (∃ childE : BorrowEntry,
        lookupBorrow mem'.borrows s.memory.nextTag = some childE ∧
        childE.targetLocal = parentEntry.targetLocal ∧
        childE.targetFrameDepth = parentEntry.targetFrameDepth ∧
        childE.targetProjection = parentEntry.targetProjection ∧
        childE.rangeOffset = parentEntry.rangeOffset ∧
        childE.rangeLen = parentEntry.rangeLen ∧
        childE.allocDead = parentEntry.allocDead ∧
        childE.parentTag = some parentPtr.tag ∧
        childE.protector = some s.memory.nextProtector ∧
        ReborrowPermMatchesMutV2026 mutability childE.perm) ∧
      parentPtr.tag < s.memory.nextTag ∧
      ValueNoFrameDanglingPtrV2026 0 (length s.frame.locals) mem' childVal ∧
      HasEscapingRodataPtrV2026 callerGlobals mem' childVal = false ∧
      mem'.nextTag = Nat.add s.memory.nextTag 1 ∧
      mem'.nextProtector = Nat.add s.memory.nextProtector 1 ∧
      mem'.activeProtectors =
        s.memory.nextProtector :: s.memory.activeProtectors := by
  intro childVal
  let childPerm := fnEntryRetagPerm mutability pointee
  let skipInitRead : Bool :=
    match childPerm with
    | .cell => true
    | .unique => rigidTyIsZeroSized 16 pointee
    | .reservedFrz _ => rigidTyIsZeroSized 16 pointee
    | .reservedIM => rigidTyIsZeroSized 16 pointee
    | .frozen => rigidTyIsZeroSized 16 pointee
    | .disabled => rigidTyIsZeroSized 16 pointee
  let borrowsAfterRead : List BorrowEntry :=
    match skipInitRead with
    | true => s.memory.borrows
    | false =>
      freezeTreeBorrowsOnReadAtProj s.memory.borrows s.memory.borrows
        parentEntry.targetLocal (.some parentPtr.tag)
        parentEntry.targetProjection parentEntry.rangeOffset
        parentEntry.rangeLen s.memory.activeProtectors
        parentEntry.targetFrameDepth
  let childEntry : BorrowEntry :=
    { tag := s.memory.nextTag
      targetLocal := parentEntry.targetLocal
      targetFrameDepth := parentEntry.targetFrameDepth
      allocDead := parentEntry.allocDead
      targetProjection := parentEntry.targetProjection
      perm := childPerm
      rangeOffset := parentEntry.rangeOffset
      rangeLen := parentEntry.rangeLen
      protector := .some s.memory.nextProtector
      parentTag := .some parentPtr.tag }
  let mem' : Memory :=
    { s.memory with
      borrows := childEntry :: borrowsAfterRead
      nextTag := Nat.add s.memory.nextTag 1
      activeProtectors := s.memory.nextProtector :: s.memory.activeProtectors
      nextProtector := Nat.add s.memory.nextProtector 1 }
  have hEvalOp :
      evalOperand s.frame.locals (.copy { local_ := lid, projection := [] })
        s.memory.borrows s.memory.globals layouts s.memory.callerLocals decls
        s.memory.callStack =
      .ok (.ptr parentPtr ptrSz) s.frame.locals := by
    unfold evalOperand
    dsimp only
    rw [hSlot]
    rfl
  have hPlaceTy :
      placeTy decls layouts { local_ := lid, projection := [] } =
        some decl.ty := by
    unfold placeTy
    dsimp only
    rw [hDecl]
  have hEval :
      evalStmt s
          { kind := .retag .fnEntry { local_ := lid, projection := [] }
            span := "" }
          decls layouts =
        MirStepNode.step (advanceStmt s locals' mem') := by
    unfold evalStmt
    dsimp only
    rw [hEvalOp]
    dsimp only
    rw [hPlaceTy]
    cases hDeclTy : decl.ty with
    | mk dKind dLay =>
      rw [hDeclTy] at hRefTy
      dsimp only at hRefTy
      subst hRefTy
      dsimp only
      rw [hInhab]
      dsimp only
      rw [hLook]
      dsimp only
      have hEvalFn :
          evalFnEntryRetag s decls layouts { local_ := lid, projection := [] }
            parentPtr ptrSz parentEntry s.frame.locals =
          MirStepNode.step (advanceStmt s locals' mem') := by
        unfold evalFnEntryRetag
        dsimp only
        rw [hPlaceTy, hDeclTy]
        dsimp only
        rw [hInhab]
        dsimp only
        cases hPermC : fnEntryRetagPerm mutability pointee with
        | cell =>
          dsimp only
          rw [hSet]
          dsimp only [mem', childEntry, borrowsAfterRead, skipInitRead, childPerm]
          rw [hPermC]
        | unique =>
          dsimp only [skipInitRead, childPerm] at hNoReadUB
          rw [hPermC] at hNoReadUB
          dsimp only at hNoReadUB
          dsimp only
          refine bool_match_false_eq hNoReadUB ?_
          rw [hSet]
          dsimp only [mem', childEntry, borrowsAfterRead, skipInitRead, childPerm]
          rw [hPermC]
          rfl
        | reservedFrz _ =>
          dsimp only [skipInitRead, childPerm] at hNoReadUB
          rw [hPermC] at hNoReadUB
          dsimp only at hNoReadUB
          dsimp only
          refine bool_match_false_eq hNoReadUB ?_
          rw [hSet]
          dsimp only [mem', childEntry, borrowsAfterRead, skipInitRead, childPerm]
          rw [hPermC]
          rfl
        | reservedIM =>
          dsimp only [skipInitRead, childPerm] at hNoReadUB
          rw [hPermC] at hNoReadUB
          dsimp only at hNoReadUB
          dsimp only
          refine bool_match_false_eq hNoReadUB ?_
          rw [hSet]
          dsimp only [mem', childEntry, borrowsAfterRead, skipInitRead, childPerm]
          rw [hPermC]
          rfl
        | frozen =>
          dsimp only [skipInitRead, childPerm] at hNoReadUB
          rw [hPermC] at hNoReadUB
          dsimp only at hNoReadUB
          dsimp only
          refine bool_match_false_eq hNoReadUB ?_
          rw [hSet]
          dsimp only [mem', childEntry, borrowsAfterRead, skipInitRead, childPerm]
          rw [hPermC]
          rfl
        | disabled =>
          dsimp only [skipInitRead, childPerm] at hNoReadUB
          rw [hPermC] at hNoReadUB
          dsimp only at hNoReadUB
          dsimp only
          refine bool_match_false_eq hNoReadUB ?_
          rw [hSet]
          dsimp only [mem', childEntry, borrowsAfterRead, skipInitRead, childPerm]
          rw [hPermC]
          rfl
      cases hP : parentEntry.perm with
      | disabled => rw [hP] at hPerm; exact False.elim hPerm
      | unique => exact hEvalFn
      | reservedFrz _ => exact hEvalFn
      | reservedIM => exact hEvalFn
      | frozen => exact hEvalFn
      | cell => exact hEvalFn
  have hParentCO :
      parentEntry.targetFrameDepth ≠ 0 ∨
        length s.frame.locals ≤ parentEntry.targetLocal :=
    hInv.borrowsCallerOwned parentEntry (lookupBorrow_mem hLook)
  have hCO' : BorrowsAllCallerOwnedV2026 (length s.frame.locals) mem'.borrows := by
    intro e he
    cases he with
    | head _ => exact hParentCO
    | tail _ hIn =>
      dsimp only [borrowsAfterRead] at hIn
      cases hSk : skipInitRead with
      | true => rw [hSk] at hIn; exact hInv.borrowsCallerOwned e hIn
      | false =>
        rw [hSk] at hIn
        exact freezeTreeBorrowsOnReadAtProj_preserves_callerOwned
          hInv.borrowsCallerOwned e hIn
  have hFresh' : NextTagFreshV2026 mem' := by
    intro e he
    cases he with
    | head _ => exact Nat.lt_succ_self s.memory.nextTag
    | tail _ hIn =>
      have hLt : e.tag < s.memory.nextTag := by
        dsimp only [borrowsAfterRead] at hIn
        cases hSk : skipInitRead with
        | true => rw [hSk] at hIn; exact hInv.nextTagFresh e hIn
        | false =>
          rw [hSk] at hIn
          exact freezeTreeBorrowsOnReadAtProj_preserves_tag_lt
            hInv.nextTagFresh e hIn
      exact Nat.lt_trans hLt (Nat.lt_succ_self s.memory.nextTag)
  have hMeta' :
      ∀ tag e,
        lookupBorrow s.memory.borrows tag = some e →
        ∃ e',
          lookupBorrow mem'.borrows tag = some e' ∧
          e'.targetLocal = e.targetLocal ∧
          e'.targetFrameDepth = e.targetFrameDepth ∧
          e'.targetProjection = e.targetProjection ∧
          e'.parentTag = e.parentTag ∧
          e'.rangeOffset = e.rangeOffset ∧
          e'.rangeLen = e.rangeLen ∧
          e'.allocDead = e.allocDead ∧
          (e'.protector = e.protector ∨
            ∃ pid,
              e'.protector = some pid ∧
              s.memory.nextProtector ≤ pid ∧
              pid ∈ mem'.activeProtectors) ∧
          (∀ m, ReborrowPermMatchesMutV2026 m e.perm →
            ReborrowPermMatchesMutV2026 m e'.perm) ∧
          (e.perm ≠ .disabled → e'.perm ≠ .disabled) := by
    intro tag e hL
    have hTagEq : e.tag = tag := lookupBorrow_tag_eq hL
    have hTagLt : tag < s.memory.nextTag := by
      rw [← hTagEq]
      exact hInv.nextTagFresh e (lookupBorrow_mem hL)
    have hHeadNe : Nat.beq s.memory.nextTag tag = false :=
      nat_beq_false_of_ne_v2026 (Nat.ne_of_gt hTagLt)
    dsimp only [mem', borrowsAfterRead]
    cases skipInitRead with
    | true =>
      refine ⟨e, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl,
        (fun _ hm => hm), id⟩
      unfold lookupBorrow
      rw [hHeadNe]
      exact hL
    | false =>
      let ⟨e', hL', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
        lookupBorrow_freezeTreeBorrowsOnReadAtProj_meta
          (all := s.memory.borrows) (loc := parentEntry.targetLocal)
          (rTag := .some parentPtr.tag) (rProj := parentEntry.targetProjection)
          (rOff := parentEntry.rangeOffset) (rLen := parentEntry.rangeLen)
          (prots := s.memory.activeProtectors)
          (depth := parentEntry.targetFrameDepth) hL
      refine ⟨e', ?_, h1, h2, h3, h4, h5, h6, h7, Or.inl h8, h9, h10⟩
      unfold lookupBorrow
      rw [hHeadNe]
      exact hL'
  have hNoStale' :
      ∀ tag, tag < s.memory.nextTag →
        lookupBorrow s.memory.borrows tag = none →
        lookupBorrow mem'.borrows tag = none := by
    intro tag hTagLt hN
    have hHeadNe : Nat.beq s.memory.nextTag tag = false :=
      nat_beq_false_of_ne_v2026 (Nat.ne_of_gt hTagLt)
    dsimp only [mem', borrowsAfterRead]
    cases skipInitRead with
    | true =>
      unfold lookupBorrow
      rw [hHeadNe]
      exact hN
    | false =>
      unfold lookupBorrow
      rw [hHeadNe]
      exact lookupBorrow_freezeTreeBorrowsOnReadAtProj_none hN
  have hStep : CutMemStepV2026 (length s.frame.locals) s.memory mem' :=
    ⟨⟨fun _ _ h _ => h, Nat.le_refl _, Nat.le_succ _, Nat.le_succ _,
      rfl, rfl, rfl, rfl, fun _ h => h, rfl⟩,
     rfl, hInv.callStackNil, rfl, hCO', hFresh', hMeta',
     rfl, rfl, ⟨[s.memory.nextProtector], rfl⟩, hNoStale'⟩
  have hChildLook :
      lookupBorrow mem'.borrows s.memory.nextTag = some childEntry := by
    unfold lookupBorrow
    rw [nat_beq_refl s.memory.nextTag]
  have hParentTagLt : parentPtr.tag < s.memory.nextTag := by
    rw [← lookupBorrow_tag_eq hLook]
    exact hInv.nextTagFresh parentEntry (lookupBorrow_mem hLook)
  have hNoDang :
      ValueNoFrameDanglingPtrV2026 0 (length s.frame.locals) mem' childVal :=
    (valueNoFrameDanglingPtr_of_entry_callerLocals hStep.callStackNil hCO'
      childVal).1
  have hNoRo : HasEscapingRodataPtrV2026 callerGlobals mem' childVal = false :=
    hasEscapingRodataPtr_entry_false callerGlobals mem' hGlobals childVal
  exact ⟨mem', hEval, hStep,
    ⟨childEntry, hChildLook, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fnEntryRetagPerm_matches_mut mutability pointee⟩,
    hParentTagLt, hNoDang, hNoRo, rfl, rfl, rfl⟩

/-- Structural closure of return-safety confinement across a real
`Trusted.Rustc.V2026_06_01.MirSemantics.evalStmt` non-function-entry retag
(`.default`, `.twoPhase`, or `.raw`) on a caller-owned borrow-table
`&T`/`&mut T` local: allocates unprotected fresh child tag `s.memory.nextTag`,
keeps `activeProtectors`/`nextProtector` verbatim, and preserves
`CutMemStepV2026`, `ValueNoFrameDanglingPtrV2026`, and
`HasEscapingRodataPtrV2026 = false`. -/
theorem evalStmt_retag_nonFnEntry_callerLocal_preserves_confinement
    {body : CapturedMir} {retagKind : RetagKind} {s : MachineState}
    {lid : Local} {decls : List LocalDecl} {layouts : LayoutTable}
    {parentPtr : ProvenancePtr} {ptrSz : Nat} {decl : LocalDecl}
    {mutability : Mutability} {pointee : RigidTy} {parentEntry : BorrowEntry}
    {locals' : List LocalSlot} {callerGlobals : List CapturedAllocation}
    (hNonFn :
      match retagKind with
      | .fnEntry => False
      | .default => True
      | .twoPhase => True
      | .raw => True)
    (hInv : CutRunMemInvV2026 body (length s.frame.locals) s.memory)
    (hGlobals : s.memory.globals = callerGlobals)
    (hSlot : get? s.frame.locals lid = some (.init (.ptr parentPtr ptrSz)))
    (hDecl : get? decls lid = some decl)
    (hRefTy : decl.ty.kind = .ref mutability pointee)
    (hInhab : rigidTyIsUninhabited 16 pointee = false)
    (hLook : lookupBorrow s.memory.borrows parentPtr.tag = some parentEntry)
    (hPerm :
      match parentEntry.perm with
      | .disabled => False
      | .unique => True
      | .reservedFrz _ => True
      | .reservedIM => True
      | .frozen => True
      | .cell => True)
    (hNoReadUB :
      let skipInitRead : Bool :=
        match retagPerm retagKind mutability pointee with
        | .cell => true
        | .unique => rigidTyIsZeroSized 16 pointee
        | .reservedFrz _ => rigidTyIsZeroSized 16 pointee
        | .reservedIM => rigidTyIsZeroSized 16 pointee
        | .frozen => rigidTyIsZeroSized 16 pointee
        | .disabled => rigidTyIsZeroSized 16 pointee
      (match skipInitRead with
       | true => false
       | false =>
         hasTreeReadUB s.memory.borrows s.memory.borrows
           s.memory.activeProtectors parentEntry.targetLocal
           (.some parentPtr.tag) parentEntry.targetProjection
           parentEntry.rangeOffset parentEntry.rangeLen
           parentEntry.targetFrameDepth) = false)
    (hSet :
      set? s.frame.locals lid
          (.init (.ptr
            { allocId := s.memory.nextTag
              offsetBytes := parentPtr.offsetBytes } ptrSz)) =
        some locals') :
    let childVal : Value :=
      .ptr { allocId := s.memory.nextTag
             offsetBytes := parentPtr.offsetBytes } ptrSz
    ∃ mem' : Memory,
      evalStmt s
          { kind := .retag retagKind { local_ := lid, projection := [] }
            span := "" }
          decls layouts =
        MirStepNode.step (advanceStmt s locals' mem') ∧
      CutMemStepV2026 (length s.frame.locals) s.memory mem' ∧
      (∃ childE : BorrowEntry,
        lookupBorrow mem'.borrows s.memory.nextTag = some childE ∧
        childE.targetLocal = parentEntry.targetLocal ∧
        childE.targetFrameDepth = parentEntry.targetFrameDepth ∧
        childE.targetProjection = parentEntry.targetProjection ∧
        childE.rangeOffset = parentEntry.rangeOffset ∧
        childE.rangeLen = parentEntry.rangeLen ∧
        childE.allocDead = parentEntry.allocDead ∧
        childE.parentTag = some parentPtr.tag ∧
        childE.protector = none ∧
        ReborrowPermMatchesMutV2026 mutability childE.perm) ∧
      parentPtr.tag < s.memory.nextTag ∧
      ValueNoFrameDanglingPtrV2026 0 (length s.frame.locals) mem' childVal ∧
      HasEscapingRodataPtrV2026 callerGlobals mem' childVal = false ∧
      mem'.nextTag = Nat.add s.memory.nextTag 1 ∧
      mem'.activeProtectors = s.memory.activeProtectors ∧
      mem'.nextProtector = s.memory.nextProtector := by
  intro childVal
  let childPerm := retagPerm retagKind mutability pointee
  let skipInitRead : Bool :=
    match childPerm with
    | .cell => true
    | .unique => rigidTyIsZeroSized 16 pointee
    | .reservedFrz _ => rigidTyIsZeroSized 16 pointee
    | .reservedIM => rigidTyIsZeroSized 16 pointee
    | .frozen => rigidTyIsZeroSized 16 pointee
    | .disabled => rigidTyIsZeroSized 16 pointee
  let borrowsAfterRead : List BorrowEntry :=
    match skipInitRead with
    | true => s.memory.borrows
    | false =>
      freezeTreeBorrowsOnReadAtProj s.memory.borrows s.memory.borrows
        parentEntry.targetLocal (.some parentPtr.tag)
        parentEntry.targetProjection parentEntry.rangeOffset
        parentEntry.rangeLen s.memory.activeProtectors
        parentEntry.targetFrameDepth
  let childEntry : BorrowEntry :=
    { tag := s.memory.nextTag
      targetLocal := parentEntry.targetLocal
      targetFrameDepth := parentEntry.targetFrameDepth
      allocDead := parentEntry.allocDead
      targetProjection := parentEntry.targetProjection
      perm := childPerm
      rangeOffset := parentEntry.rangeOffset
      rangeLen := parentEntry.rangeLen
      protector := .none
      parentTag := .some parentPtr.tag }
  let mem' : Memory :=
    { s.memory with
      borrows := childEntry :: borrowsAfterRead
      nextTag := Nat.add s.memory.nextTag 1 }
  have hEvalOp :
      evalOperand s.frame.locals (.copy { local_ := lid, projection := [] })
        s.memory.borrows s.memory.globals layouts s.memory.callerLocals decls
        s.memory.callStack =
      .ok (.ptr parentPtr ptrSz) s.frame.locals := by
    unfold evalOperand
    dsimp only
    rw [hSlot]
    rfl
  have hPlaceTy :
      placeTy decls layouts { local_ := lid, projection := [] } =
        some decl.ty := by
    unfold placeTy
    dsimp only
    rw [hDecl]
  have hEval :
      evalStmt s
          { kind := .retag retagKind { local_ := lid, projection := [] }
            span := "" }
          decls layouts =
        MirStepNode.step (advanceStmt s locals' mem') := by
    unfold evalStmt
    dsimp only
    rw [hEvalOp]
    dsimp only
    rw [hPlaceTy]
    cases hDeclTy : decl.ty with
    | mk dKind dLay =>
      rw [hDeclTy] at hRefTy
      dsimp only at hRefTy
      subst hRefTy
      dsimp only
      rw [hInhab]
      dsimp only
      rw [hLook]
      dsimp only
      have hEvalNonFn :
          evalNonFnEntryRetag retagKind s decls layouts
            { local_ := lid, projection := [] }
            parentPtr ptrSz parentEntry s.frame.locals =
          MirStepNode.step (advanceStmt s locals' mem') := by
        unfold evalNonFnEntryRetag
        dsimp only
        rw [hPlaceTy, hDeclTy]
        dsimp only
        rw [hInhab]
        dsimp only
        cases hPermC : retagPerm retagKind mutability pointee with
        | cell =>
          dsimp only
          rw [hSet]
          dsimp only [mem', childEntry, borrowsAfterRead, skipInitRead, childPerm]
          rw [hPermC]
        | unique =>
          dsimp only [skipInitRead, childPerm] at hNoReadUB
          rw [hPermC] at hNoReadUB
          dsimp only at hNoReadUB
          dsimp only
          refine bool_match_false_eq hNoReadUB ?_
          rw [hSet]
          dsimp only [mem', childEntry, borrowsAfterRead, skipInitRead, childPerm]
          rw [hPermC]
          rfl
        | reservedFrz _ =>
          dsimp only [skipInitRead, childPerm] at hNoReadUB
          rw [hPermC] at hNoReadUB
          dsimp only at hNoReadUB
          dsimp only
          refine bool_match_false_eq hNoReadUB ?_
          rw [hSet]
          dsimp only [mem', childEntry, borrowsAfterRead, skipInitRead, childPerm]
          rw [hPermC]
          rfl
        | reservedIM =>
          dsimp only [skipInitRead, childPerm] at hNoReadUB
          rw [hPermC] at hNoReadUB
          dsimp only at hNoReadUB
          dsimp only
          refine bool_match_false_eq hNoReadUB ?_
          rw [hSet]
          dsimp only [mem', childEntry, borrowsAfterRead, skipInitRead, childPerm]
          rw [hPermC]
          rfl
        | frozen =>
          dsimp only [skipInitRead, childPerm] at hNoReadUB
          rw [hPermC] at hNoReadUB
          dsimp only at hNoReadUB
          dsimp only
          refine bool_match_false_eq hNoReadUB ?_
          rw [hSet]
          dsimp only [mem', childEntry, borrowsAfterRead, skipInitRead, childPerm]
          rw [hPermC]
          rfl
        | disabled =>
          dsimp only [skipInitRead, childPerm] at hNoReadUB
          rw [hPermC] at hNoReadUB
          dsimp only at hNoReadUB
          dsimp only
          refine bool_match_false_eq hNoReadUB ?_
          rw [hSet]
          dsimp only [mem', childEntry, borrowsAfterRead, skipInitRead, childPerm]
          rw [hPermC]
          rfl
      cases hP : parentEntry.perm with
      | disabled => rw [hP] at hPerm; exact False.elim hPerm
      | unique =>
        dsimp only
        cases hRk : retagKind with
        | fnEntry => rw [hRk] at hNonFn; exact False.elim hNonFn
        | default => dsimp only; rw [← hRk]; exact hEvalNonFn
        | twoPhase => dsimp only; rw [← hRk]; exact hEvalNonFn
        | raw => dsimp only; rw [← hRk]; exact hEvalNonFn
      | reservedFrz _ =>
        dsimp only
        cases hRk : retagKind with
        | fnEntry => rw [hRk] at hNonFn; exact False.elim hNonFn
        | default => dsimp only; rw [← hRk]; exact hEvalNonFn
        | twoPhase => dsimp only; rw [← hRk]; exact hEvalNonFn
        | raw => dsimp only; rw [← hRk]; exact hEvalNonFn
      | reservedIM =>
        dsimp only
        cases hRk : retagKind with
        | fnEntry => rw [hRk] at hNonFn; exact False.elim hNonFn
        | default => dsimp only; rw [← hRk]; exact hEvalNonFn
        | twoPhase => dsimp only; rw [← hRk]; exact hEvalNonFn
        | raw => dsimp only; rw [← hRk]; exact hEvalNonFn
      | frozen =>
        dsimp only
        cases hRk : retagKind with
        | fnEntry => rw [hRk] at hNonFn; exact False.elim hNonFn
        | default => dsimp only; rw [← hRk]; exact hEvalNonFn
        | twoPhase => dsimp only; rw [← hRk]; exact hEvalNonFn
        | raw => dsimp only; rw [← hRk]; exact hEvalNonFn
      | cell =>
        dsimp only
        cases hRk : retagKind with
        | fnEntry => rw [hRk] at hNonFn; exact False.elim hNonFn
        | default => dsimp only; rw [← hRk]; exact hEvalNonFn
        | twoPhase => dsimp only; rw [← hRk]; exact hEvalNonFn
        | raw => dsimp only; rw [← hRk]; exact hEvalNonFn
  have hParentCO :
      parentEntry.targetFrameDepth ≠ 0 ∨
        length s.frame.locals ≤ parentEntry.targetLocal :=
    hInv.borrowsCallerOwned parentEntry (lookupBorrow_mem hLook)
  have hCO' : BorrowsAllCallerOwnedV2026 (length s.frame.locals) mem'.borrows := by
    intro e he
    cases he with
    | head _ => exact hParentCO
    | tail _ hIn =>
      dsimp only [borrowsAfterRead] at hIn
      cases hSk : skipInitRead with
      | true => rw [hSk] at hIn; exact hInv.borrowsCallerOwned e hIn
      | false =>
        rw [hSk] at hIn
        exact freezeTreeBorrowsOnReadAtProj_preserves_callerOwned
          hInv.borrowsCallerOwned e hIn
  have hFresh' : NextTagFreshV2026 mem' := by
    intro e he
    cases he with
    | head _ => exact Nat.lt_succ_self s.memory.nextTag
    | tail _ hIn =>
      have hLt : e.tag < s.memory.nextTag := by
        dsimp only [borrowsAfterRead] at hIn
        cases hSk : skipInitRead with
        | true => rw [hSk] at hIn; exact hInv.nextTagFresh e hIn
        | false =>
          rw [hSk] at hIn
          exact freezeTreeBorrowsOnReadAtProj_preserves_tag_lt
            hInv.nextTagFresh e hIn
      exact Nat.lt_trans hLt (Nat.lt_succ_self s.memory.nextTag)
  have hMeta' :
      ∀ tag e,
        lookupBorrow s.memory.borrows tag = some e →
        ∃ e',
          lookupBorrow mem'.borrows tag = some e' ∧
          e'.targetLocal = e.targetLocal ∧
          e'.targetFrameDepth = e.targetFrameDepth ∧
          e'.targetProjection = e.targetProjection ∧
          e'.parentTag = e.parentTag ∧
          e'.rangeOffset = e.rangeOffset ∧
          e'.rangeLen = e.rangeLen ∧
          e'.allocDead = e.allocDead ∧
          (e'.protector = e.protector ∨
            ∃ pid,
              e'.protector = some pid ∧
              s.memory.nextProtector ≤ pid ∧
              pid ∈ mem'.activeProtectors) ∧
          (∀ m, ReborrowPermMatchesMutV2026 m e.perm →
            ReborrowPermMatchesMutV2026 m e'.perm) ∧
          (e.perm ≠ .disabled → e'.perm ≠ .disabled) := by
    intro tag e hL
    have hTagEq : e.tag = tag := lookupBorrow_tag_eq hL
    have hTagLt : tag < s.memory.nextTag := by
      rw [← hTagEq]
      exact hInv.nextTagFresh e (lookupBorrow_mem hL)
    have hHeadNe : Nat.beq s.memory.nextTag tag = false :=
      nat_beq_false_of_ne_v2026 (Nat.ne_of_gt hTagLt)
    dsimp only [mem', borrowsAfterRead]
    cases skipInitRead with
    | true =>
      refine ⟨e, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl,
        (fun _ hm => hm), id⟩
      unfold lookupBorrow
      rw [hHeadNe]
      exact hL
    | false =>
      let ⟨e', hL', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
        lookupBorrow_freezeTreeBorrowsOnReadAtProj_meta
          (all := s.memory.borrows) (loc := parentEntry.targetLocal)
          (rTag := .some parentPtr.tag) (rProj := parentEntry.targetProjection)
          (rOff := parentEntry.rangeOffset) (rLen := parentEntry.rangeLen)
          (prots := s.memory.activeProtectors)
          (depth := parentEntry.targetFrameDepth) hL
      refine ⟨e', ?_, h1, h2, h3, h4, h5, h6, h7, Or.inl h8, h9, h10⟩
      unfold lookupBorrow
      rw [hHeadNe]
      exact hL'
  have hNoStale' :
      ∀ tag, tag < s.memory.nextTag →
        lookupBorrow s.memory.borrows tag = none →
        lookupBorrow mem'.borrows tag = none := by
    intro tag hTagLt hN
    have hHeadNe : Nat.beq s.memory.nextTag tag = false :=
      nat_beq_false_of_ne_v2026 (Nat.ne_of_gt hTagLt)
    dsimp only [mem', borrowsAfterRead]
    cases skipInitRead with
    | true =>
      unfold lookupBorrow
      rw [hHeadNe]
      exact hN
    | false =>
      unfold lookupBorrow
      rw [hHeadNe]
      exact lookupBorrow_freezeTreeBorrowsOnReadAtProj_none hN
  have hStep : CutMemStepV2026 (length s.frame.locals) s.memory mem' :=
    ⟨⟨fun _ _ h _ => h, Nat.le_refl _, Nat.le_succ _, Nat.le_refl _,
      rfl, rfl, rfl, rfl, fun _ h => h, rfl⟩,
     rfl, hInv.callStackNil, rfl, hCO', hFresh', hMeta',
     rfl, rfl, ⟨[], rfl⟩, hNoStale'⟩
  have hChildLook :
      lookupBorrow mem'.borrows s.memory.nextTag = some childEntry := by
    unfold lookupBorrow
    rw [nat_beq_refl s.memory.nextTag]
  have hParentTagLt : parentPtr.tag < s.memory.nextTag := by
    rw [← lookupBorrow_tag_eq hLook]
    exact hInv.nextTagFresh parentEntry (lookupBorrow_mem hLook)
  have hNoDang :
      ValueNoFrameDanglingPtrV2026 0 (length s.frame.locals) mem' childVal :=
    (valueNoFrameDanglingPtr_of_entry_callerLocals hStep.callStackNil hCO'
      childVal).1
  have hNoRo : HasEscapingRodataPtrV2026 callerGlobals mem' childVal = false :=
    hasEscapingRodataPtr_entry_false callerGlobals mem' hGlobals childVal
  exact ⟨mem', hEval, hStep,
    ⟨childEntry, hChildLook, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      retagPerm_matches_mut retagKind mutability pointee⟩,
    hParentTagLt, hNoDang, hNoRo, rfl, rfl, rfl⟩

/-- Structural closure of return-safety confinement across a real
`Trusted.Rustc.V2026_06_01.MirSemantics.evalStmt` retag of ANY `RetagKind` on a
global-allocation `&T`/`&mut T` local (`lookupBorrow = none`,
`lookupGlobalAlloc = some alloc`). -/
theorem evalStmt_retag_global_preserves_confinement
    {body : CapturedMir} {retagKind : RetagKind} {s : MachineState}
    {lid : Local} {decls : List LocalDecl} {layouts : LayoutTable}
    {parentPtr : ProvenancePtr} {ptrSz : Nat} {decl : LocalDecl}
    {mutability : Mutability} {pointee : RigidTy}
    {alloc : CapturedAllocation} {callerGlobals : List CapturedAllocation}
    (hInv : CutRunMemInvV2026 body (length s.frame.locals) s.memory)
    (hGlobals : s.memory.globals = callerGlobals)
    (hSlot : get? s.frame.locals lid = some (.init (.ptr parentPtr ptrSz)))
    (hDecl : get? decls lid = some decl)
    (hRefTy : decl.ty.kind = .ref mutability pointee)
    (hInhab : rigidTyIsUninhabited 16 pointee = false)
    (hNoBorrow : lookupBorrow s.memory.borrows parentPtr.tag = none)
    (hGlobal : lookupGlobalAlloc s.memory.globals parentPtr.allocId = some alloc)
    (hMut : mutability = .mut → alloc.mutability = .mut)
    (hBounds :
      let pointeeBytes : Nat :=
        match pointeeTyOf decl.ty with
        | some innerTy =>
          match rigidTyByteSize layouts innerTy with
          | some n => n
          | none => 0
        | none => 0
      Nat.ble (Nat.add parentPtr.offsetBytes pointeeBytes) (length alloc.bytes) =
        true) :
    let val : Value := .ptr parentPtr ptrSz
    evalStmt s
        { kind := .retag retagKind { local_ := lid, projection := [] }
          span := "" }
        decls layouts =
      MirStepNode.step (advanceStmt s s.frame.locals s.memory) ∧
    set? s.frame.locals lid (.init val) = some s.frame.locals ∧
    CutMemStepV2026 (length s.frame.locals) s.memory s.memory ∧
    ValueConfinedToGlobalsV2026 callerGlobals val ∧
    ValueNoFrameDanglingPtrV2026 0 (length s.frame.locals) s.memory val ∧
    HasEscapingRodataPtrV2026 callerGlobals s.memory val = false := by
  intro val
  have hEvalOp :
      evalOperand s.frame.locals (.copy { local_ := lid, projection := [] })
        s.memory.borrows s.memory.globals layouts s.memory.callerLocals decls
        s.memory.callStack =
      .ok val s.frame.locals := by
    unfold evalOperand
    dsimp only
    rw [hSlot]
    rfl
  have hPlaceTy :
      placeTy decls layouts { local_ := lid, projection := [] } =
        some decl.ty := by
    unfold placeTy
    dsimp only
    rw [hDecl]
  have hEval :
      evalStmt s
          { kind := .retag retagKind { local_ := lid, projection := [] }
            span := "" }
          decls layouts =
        MirStepNode.step (advanceStmt s s.frame.locals s.memory) := by
    unfold evalStmt
    dsimp only
    rw [hEvalOp]
    dsimp only
    rw [hPlaceTy]
    cases hDeclTy : decl.ty with
    | mk dKind dLay =>
      rw [hDeclTy] at hRefTy hBounds
      dsimp only at hRefTy hBounds
      subst hRefTy
      dsimp only
      rw [hInhab]
      dsimp only [val]
      rw [hNoBorrow]
      dsimp only
      rw [hGlobal]
      dsimp only
      cases hM : mutability with
      | not =>
        rw [hM] at hBounds
        dsimp only [pointeeTyOf] at hBounds
        refine bool_match_true_first_eq ?_ rfl
        exact hBounds
      | «mut» =>
        rw [hM] at hBounds
        dsimp only [pointeeTyOf] at hBounds
        dsimp only
        rw [hMut hM]
        refine bool_match_true_first_eq ?_ rfl
        exact hBounds
  have hConf : ValueConfinedToGlobalsV2026 callerGlobals val :=
    valueConfinedToGlobals_ptr (by rw [← hGlobals, hGlobal]; rfl)
  have hNoDang :
      ValueNoFrameDanglingPtrV2026 0 (length s.frame.locals) s.memory val :=
    (valueNoFrameDanglingPtr_of_entry_callerLocals hInv.callStackNil
      hInv.borrowsCallerOwned val).1
  have hNoRo : HasEscapingRodataPtrV2026 callerGlobals s.memory val = false :=
    hasEscapingRodataPtr_entry_false callerGlobals s.memory hGlobals val
  exact ⟨hEval, seqSet?_same_of_get? hSlot, CutMemStepV2026.refl hInv,
    hConf, hNoDang, hNoRo⟩

/-- Structural closure of return-safety confinement across a real
`Trusted.Rustc.V2026_06_01.MirSemantics.evalStmt` `StatementKind.retag .fnEntry`
on a wide/fat slice reference (`&[T]` or `&mut [T]`) backed by a caller-owned
borrow entry.

In `V2026_06_01`, `evalStmt` on a wide-slice `fnEntry` retag attaches a fresh
protector `s.memory.nextProtector` to the slice's data pointer tag via
`attachBorrowProtector` while leaving the fat-slice value itself intact. The
monotonic protector clause on `CutMemStepV2026.borrowsMetaPreserved` allows
this exact protector upgrade while still preventing any protector removal or
forging. -/
theorem evalStmt_retag_fnEntry_fatSlice_callerLocal_preserves_confinement
    {body : CapturedMir} {s : MachineState} {lid : Local}
    {decls : List LocalDecl} {layouts : LayoutTable}
    {parentPtr : ProvenancePtr} {lenSc : ScalarInt} {decl : LocalDecl}
    {mutability : Mutability} {pointee : RigidTy} {parentEntry : BorrowEntry}
    {callerGlobals : List CapturedAllocation}
    (hInv : CutRunMemInvV2026 body (length s.frame.locals) s.memory)
    (hGlobals : s.memory.globals = callerGlobals)
    (hSlot :
      get? s.frame.locals lid =
        some (.init (.aggregate 0 [.ptr parentPtr 8, .scalar lenSc])))
    (hDecl : get? decls lid = some decl)
    (hRefTy : decl.ty.kind = .ref mutability pointee)
    (hInhab : rigidTyIsUninhabited 16 pointee = false)
    (hLook : lookupBorrow s.memory.borrows parentPtr.tag = some parentEntry)
    (hPerm :
      match mutability with
      | .not => parentEntry.perm ≠ .disabled
      | .mut => parentEntry.perm ≠ .disabled ∧ parentEntry.perm ≠ .frozen) :
    let sliceVal : Value := .aggregate 0 [.ptr parentPtr 8, .scalar lenSc]
    let mem' : Memory :=
      { s.memory with
        borrows :=
          attachBorrowProtector s.memory.borrows parentPtr.tag
            s.memory.nextProtector
        activeProtectors := s.memory.nextProtector :: s.memory.activeProtectors
        nextProtector := Nat.add s.memory.nextProtector 1 }
    evalStmt s
        { kind := .retag .fnEntry { local_ := lid, projection := [] }
          span := "" }
        decls layouts =
      MirStepNode.step (advanceStmt s s.frame.locals mem') ∧
    set? s.frame.locals lid (.init sliceVal) = some s.frame.locals ∧
    CutMemStepV2026 (length s.frame.locals) s.memory mem' ∧
    (∃ protE,
      lookupBorrow mem'.borrows parentPtr.tag = some protE ∧
      protE.targetLocal = parentEntry.targetLocal ∧
      protE.targetFrameDepth = parentEntry.targetFrameDepth ∧
      protE.targetProjection = parentEntry.targetProjection ∧
      protE.rangeOffset = parentEntry.rangeOffset ∧
      protE.rangeLen = parentEntry.rangeLen ∧
      protE.allocDead = parentEntry.allocDead ∧
      protE.perm = parentEntry.perm ∧
      protE.protector = some s.memory.nextProtector) ∧
    ValueNoFrameDanglingPtrV2026 0 (length s.frame.locals) mem' sliceVal ∧
    HasEscapingRodataPtrV2026 callerGlobals mem' sliceVal = false ∧
    mem'.nextProtector = Nat.add s.memory.nextProtector 1 ∧
    mem'.activeProtectors =
      s.memory.nextProtector :: s.memory.activeProtectors := by
  intro sliceVal mem'
  have hEvalOp :
      evalOperand s.frame.locals (.copy { local_ := lid, projection := [] })
        s.memory.borrows s.memory.globals layouts s.memory.callerLocals decls
        s.memory.callStack =
      .ok sliceVal s.frame.locals := by
    unfold evalOperand
    dsimp only
    rw [hSlot]
    rfl
  have hPlaceTy :
      placeTy decls layouts { local_ := lid, projection := [] } =
        some decl.ty := by
    unfold placeTy
    dsimp only
    rw [hDecl]
  have hEval :
      evalStmt s
          { kind := .retag .fnEntry { local_ := lid, projection := [] }
            span := "" }
          decls layouts =
        MirStepNode.step (advanceStmt s s.frame.locals mem') := by
    unfold evalStmt
    dsimp only
    rw [hEvalOp]
    dsimp only
    rw [hPlaceTy]
    cases hDeclTy : decl.ty with
    | mk dKind dLay =>
      rw [hDeclTy] at hRefTy
      dsimp only at hRefTy
      subst hRefTy
      dsimp only
      rw [hInhab]
      dsimp only [sliceVal]
      conv => lhs; whnf
      rw [hLook]
      dsimp only
      cases mutability with
      | not =>
        cases hP : parentEntry.perm with
        | disabled => exact False.elim (hPerm hP)
        | unique | frozen | reservedFrz _ | reservedIM | cell => rfl
      | «mut» =>
        cases hP : parentEntry.perm with
        | disabled => exact False.elim (hPerm.1 hP)
        | frozen => exact False.elim (hPerm.2 hP)
        | unique | reservedFrz _ | reservedIM | cell => rfl
  have hCO' : BorrowsAllCallerOwnedV2026 (length s.frame.locals) mem'.borrows :=
    attachBorrowProtector_preserves_callerOwned hInv.borrowsCallerOwned
  have hFresh' : NextTagFreshV2026 mem' :=
    attachBorrowProtector_preserves_tag_lt hInv.nextTagFresh
  have hMeta' :
      ∀ tag e,
        lookupBorrow s.memory.borrows tag = some e →
        ∃ e',
          lookupBorrow mem'.borrows tag = some e' ∧
          e'.targetLocal = e.targetLocal ∧
          e'.targetFrameDepth = e.targetFrameDepth ∧
          e'.targetProjection = e.targetProjection ∧
          e'.parentTag = e.parentTag ∧
          e'.rangeOffset = e.rangeOffset ∧
          e'.rangeLen = e.rangeLen ∧
          e'.allocDead = e.allocDead ∧
          (e'.protector = e.protector ∨
            ∃ pid,
              e'.protector = some pid ∧
              s.memory.nextProtector ≤ pid ∧
              pid ∈ mem'.activeProtectors) ∧
          (∀ m, ReborrowPermMatchesMutV2026 m e.perm →
            ReborrowPermMatchesMutV2026 m e'.perm) ∧
          (e.perm ≠ .disabled → e'.perm ≠ .disabled) := by
    intro tag e hL
    let ⟨e', hL', h1, h2, h3, h4, h5, h6, h7, h8, hEqP, hNeP⟩ :=
      lookupBorrow_attachBorrowProtector_meta (t := parentPtr.tag)
        (protId := s.memory.nextProtector) hL
    have hProt :
        e'.protector = e.protector ∨
          ∃ pid,
            e'.protector = some pid ∧
            s.memory.nextProtector ≤ pid ∧
            pid ∈ mem'.activeProtectors := by
      cases hB : Nat.beq tag parentPtr.tag with
      | true =>
        exact Or.inr ⟨s.memory.nextProtector,
          hEqP (Nat.eq_of_beq_eq_true hB), Nat.le_refl _, .head _⟩
      | false =>
        have hNe : tag ≠ parentPtr.tag := fun hEq => by
          have hT : Nat.beq tag parentPtr.tag = true := by
            rw [hEq]; exact nat_beq_refl parentPtr.tag
          rw [hT] at hB; cases hB
        exact Or.inl (hNeP hNe)
    exact ⟨e', hL', h1, h2, h3, h4, h5, h6, h7, hProt,
      (fun _ hm => by rw [h8]; exact hm),
      (fun hNe => by rw [h8]; exact hNe)⟩
  have hNoStale' :
      ∀ tag, tag < s.memory.nextTag →
        lookupBorrow s.memory.borrows tag = none →
        lookupBorrow mem'.borrows tag = none :=
    fun _ _ hN => lookupBorrow_attachBorrowProtector_none hN
  have hStep : CutMemStepV2026 (length s.frame.locals) s.memory mem' :=
    ⟨⟨fun _ _ h _ => h, Nat.le_refl _, Nat.le_refl _, Nat.le_succ _,
      rfl, rfl, rfl, rfl, fun _ h => h, rfl⟩,
     rfl, hInv.callStackNil, rfl, hCO', hFresh', hMeta',
     rfl, rfl, ⟨[s.memory.nextProtector], rfl⟩, hNoStale'⟩
  let ⟨protE, hPLk, hP1, hP2, hP3, _, hP5, hP6, hP7, hP8, hPEqP, _⟩ :=
    lookupBorrow_attachBorrowProtector_meta (t := parentPtr.tag)
      (protId := s.memory.nextProtector) hLook
  have hNoDang :
      ValueNoFrameDanglingPtrV2026 0 (length s.frame.locals) mem' sliceVal :=
    (valueNoFrameDanglingPtr_of_entry_callerLocals hStep.callStackNil hCO'
      sliceVal).1
  have hNoRo : HasEscapingRodataPtrV2026 callerGlobals mem' sliceVal = false :=
    hasEscapingRodataPtr_entry_false callerGlobals mem' hGlobals sliceVal
  exact ⟨hEval, seqSet?_same_of_get? hSlot, hStep,
    ⟨protE, hPLk, hP1, hP2, hP3, hP5, hP6, hP7, hP8, hPEqP rfl⟩,
    hNoDang, hNoRo, rfl, rfl⟩

/-- Structural closure of return-safety confinement across a real
`Trusted.Rustc.V2026_06_01.MirSemantics.evalStmt` non-`fnEntry` retag
(`.default`, `.twoPhase`, `.raw`) on a wide/fat slice reference (`&[T]` or
`&mut [T]`) backed by a caller-owned borrow entry.

In `V2026_06_01`, `evalStmt` validates the borrow entry's permission
(`≠ .disabled`, and `≠ .frozen` when `mutability = .mut`) and leaves the fat
slice value and `Memory` verbatim (`CutMemStepV2026.refl`). -/
theorem evalStmt_retag_nonFnEntry_fatSlice_callerLocal_preserves_confinement
    {body : CapturedMir} {retagKind : RetagKind} {s : MachineState}
    {lid : Local} {decls : List LocalDecl} {layouts : LayoutTable}
    {parentPtr : ProvenancePtr} {lenSc : ScalarInt} {decl : LocalDecl}
    {mutability : Mutability} {pointee : RigidTy} {parentEntry : BorrowEntry}
    {callerGlobals : List CapturedAllocation}
    (hNonFn :
      match retagKind with
      | .fnEntry => False
      | .default => True
      | .twoPhase => True
      | .raw => True)
    (hInv : CutRunMemInvV2026 body (length s.frame.locals) s.memory)
    (hGlobals : s.memory.globals = callerGlobals)
    (hSlot :
      get? s.frame.locals lid =
        some (.init (.aggregate 0 [.ptr parentPtr 8, .scalar lenSc])))
    (hDecl : get? decls lid = some decl)
    (hRefTy : decl.ty.kind = .ref mutability pointee)
    (hInhab : rigidTyIsUninhabited 16 pointee = false)
    (hLook : lookupBorrow s.memory.borrows parentPtr.tag = some parentEntry)
    (hPerm :
      match mutability with
      | .not => parentEntry.perm ≠ .disabled
      | .mut => parentEntry.perm ≠ .disabled ∧ parentEntry.perm ≠ .frozen) :
    let sliceVal : Value := .aggregate 0 [.ptr parentPtr 8, .scalar lenSc]
    evalStmt s
        { kind := .retag retagKind { local_ := lid, projection := [] }
          span := "" }
        decls layouts =
      MirStepNode.step (advanceStmt s s.frame.locals s.memory) ∧
    set? s.frame.locals lid (.init sliceVal) = some s.frame.locals ∧
    CutMemStepV2026 (length s.frame.locals) s.memory s.memory ∧
    ValueNoFrameDanglingPtrV2026 0 (length s.frame.locals) s.memory sliceVal ∧
    HasEscapingRodataPtrV2026 callerGlobals s.memory sliceVal = false := by
  intro sliceVal
  have hEvalOp :
      evalOperand s.frame.locals (.copy { local_ := lid, projection := [] })
        s.memory.borrows s.memory.globals layouts s.memory.callerLocals decls
        s.memory.callStack =
      .ok sliceVal s.frame.locals := by
    unfold evalOperand
    dsimp only
    rw [hSlot]
    rfl
  have hPlaceTy :
      placeTy decls layouts { local_ := lid, projection := [] } =
        some decl.ty := by
    unfold placeTy
    dsimp only
    rw [hDecl]
  have hEval :
      evalStmt s
          { kind := .retag retagKind { local_ := lid, projection := [] }
            span := "" }
          decls layouts =
        MirStepNode.step (advanceStmt s s.frame.locals s.memory) := by
    unfold evalStmt
    dsimp only
    rw [hEvalOp]
    dsimp only
    rw [hPlaceTy]
    cases hDeclTy : decl.ty with
    | mk dKind dLay =>
      rw [hDeclTy] at hRefTy
      dsimp only at hRefTy
      subst hRefTy
      dsimp only
      rw [hInhab]
      dsimp only [sliceVal]
      conv => lhs; whnf
      rw [hLook]
      dsimp only
      cases mutability with
      | not =>
        cases hP : parentEntry.perm with
        | disabled => exact False.elim (hPerm hP)
        | unique | frozen | reservedFrz _ | reservedIM | cell =>
          cases retagKind with
          | fnEntry => exact False.elim hNonFn
          | default | twoPhase | raw => rfl
      | «mut» =>
        cases hP : parentEntry.perm with
        | disabled => exact False.elim (hPerm.1 hP)
        | frozen => exact False.elim (hPerm.2 hP)
        | unique | reservedFrz _ | reservedIM | cell =>
          cases retagKind with
          | fnEntry => exact False.elim hNonFn
          | default | twoPhase | raw => rfl
  have hNoDang :
      ValueNoFrameDanglingPtrV2026 0 (length s.frame.locals) s.memory
        sliceVal :=
    (valueNoFrameDanglingPtr_of_entry_callerLocals hInv.callStackNil
      hInv.borrowsCallerOwned sliceVal).1
  have hNoRo :
      HasEscapingRodataPtrV2026 callerGlobals s.memory sliceVal = false :=
    hasEscapingRodataPtr_entry_false callerGlobals s.memory hGlobals sliceVal
  exact ⟨hEval, seqSet?_same_of_get? hSlot, CutMemStepV2026.refl hInv,
    hNoDang, hNoRo⟩

/-! ## Part III: Two-Stage Cutpoint Symbolic Executor (`CutpointExecV2026`) -/

/-- Modular cutpoint configuration: basic-block indices and callee `DefPath`s
where `cutExecTreeV2026` pauses and emits a composable `.cutBlock` or
`.cutCall` leaf. -/
structure CutConfigV2026 : Type where
  cutBlocks : List BasicBlockIdx := []
  cutCalls : List DefPath := []

/-- Empty cutpoint configuration. -/
def CutConfigV2026.empty : CutConfigV2026 :=
  { cutBlocks := [], cutCalls := [] }

/-- Symbolic values tracked by `CutpointExecV2026`. -/
inductive CutSymValV2026 : Type where
  | arg (idx : Nat) : CutSymValV2026
  | constVal (v : Value) : CutSymValV2026
  | boolNot (x : CutSymValV2026) : CutSymValV2026
  | aggregate (variantIdx : VariantIdx) (fields : List CutSymValV2026) :
      CutSymValV2026
  | reborrow (mutability : Mutability) (x : CutSymValV2026) : CutSymValV2026

/-- Total boolean scalar negation matching `evalUnaryNot` on `bool` (`0`
`_sparseCasesOn`). -/
def valBoolScalarNot? : Value → Option Value
  | .scalar sc =>
    match Nat.beq sc.sizeBytes 1 with
    | false => none
    | true =>
      match Nat.beq sc.bits 0 with
      | true => some (.scalar ⟨1, 1⟩)
      | false =>
        match Nat.beq sc.bits 1 with
        | true => some (.scalar ⟨0, 1⟩)
        | false => none
  | .unit => none
  | .ptr _ _ => none
  | .aggregate _ _ => none
  | .uninit => none

/-- Well-founded subterm relation for `CutSymValV2026` and
`List CutSymValV2026` enabling zero-`._unsafe_rec` evaluation via `@Acc.rec`. -/
inductive CutSymValSubV2026 :
    Sum CutSymValV2026 (List CutSymValV2026) →
    Sum CutSymValV2026 (List CutSymValV2026) → Prop where
  | boolNotArg (x : CutSymValV2026) :
      CutSymValSubV2026 (.inl x) (.inl (.boolNot x))
  | aggFields (vIdx : VariantIdx) (fs : List CutSymValV2026) :
      CutSymValSubV2026 (.inr fs) (.inl (.aggregate vIdx fs))
  | reborrowArg (m : Mutability) (x : CutSymValV2026) :
      CutSymValSubV2026 (.inl x) (.inl (.reborrow m x))
  | consHead (sv : CutSymValV2026) (svs : List CutSymValV2026) :
      CutSymValSubV2026 (.inl sv) (.inr (sv :: svs))
  | consTail (sv : CutSymValV2026) (svs : List CutSymValV2026) :
      CutSymValSubV2026 (.inr svs) (.inr (sv :: svs))

/-- Transparent accessibility proof for `CutSymValV2026` under
`CutSymValSubV2026`. -/
abbrev cutSymValSubAccV2026 :
    (sv : CutSymValV2026) → Acc CutSymValSubV2026 (.inl sv) :=
  @CutSymValV2026.rec
    (fun sv => Acc CutSymValSubV2026 (.inl sv))
    (fun svs => Acc CutSymValSubV2026 (.inr svs))
    (fun _ => Acc.intro _ (fun _ h => nomatch h))
    (fun _ => Acc.intro _ (fun _ h => nomatch h))
    (fun _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (fun _ _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (fun _ _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (Acc.intro _ (fun _ h => nomatch h))
    (fun _ _ ihH ihT => Acc.intro _ (fun _ h => by
      cases h with
      | consHead => exact ihH
      | consTail => exact ihT))

/-- Transparent accessibility proof for `List CutSymValV2026` under
`CutSymValSubV2026`. -/
abbrev cutSymValListSubAccV2026 :
    (svs : List CutSymValV2026) → Acc CutSymValSubV2026 (.inr svs) :=
  @CutSymValV2026.rec_1
    (fun sv => Acc CutSymValSubV2026 (.inl sv))
    (fun svs => Acc CutSymValSubV2026 (.inr svs))
    (fun _ => Acc.intro _ (fun _ h => nomatch h))
    (fun _ => Acc.intro _ (fun _ h => nomatch h))
    (fun _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (fun _ _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (fun _ _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))
    (Acc.intro _ (fun _ h => nomatch h))
    (fun _ _ ihH ihT => Acc.intro _ (fun _ h => by
      cases h with
      | consHead => exact ihH
      | consTail => exact ihT))

private def cutSymValEvalAuxV2026 (args : List Value)
    (x : Sum CutSymValV2026 (List CutSymValV2026))
    (h : Acc CutSymValSubV2026 x) : Option (Sum Value (List Value)) :=
  @Acc.rec (Sum CutSymValV2026 (List CutSymValV2026)) CutSymValSubV2026
    (fun _ _ => Option (Sum Value (List Value)))
    (fun cur _ ih =>
      match cur with
      | .inl sv =>
        match sv with
        | .arg idx =>
          match get? args idx with
          | some v => some (.inl v)
          | none => none
        | .constVal v => some (.inl v)
        | .boolNot inner =>
          match ih (.inl inner) (.boolNotArg inner) with
          | some (.inl v) =>
            match valBoolScalarNot? v with
            | some v' => some (.inl v')
            | none => none
          | some (.inr _) => none
          | none => none
        | .aggregate vIdx fields =>
          match ih (.inr fields) (.aggFields vIdx fields) with
          | some (.inr vs) => some (.inl (.aggregate vIdx vs))
          | some (.inl _) => none
          | none => none
        | .reborrow m inner => ih (.inl inner) (.reborrowArg m inner)
      | .inr svs =>
        match svs with
        | [] => some (.inr [])
        | sv :: rest =>
          match ih (.inl sv) (.consHead sv rest) with
          | some (.inl v) =>
            match ih (.inr rest) (.consTail sv rest) with
            | some (.inr vs) => some (.inr (v :: vs))
            | some (.inl _) => none
            | none => none
          | some (.inr _) => none
          | none => none)
    x h

/-- Pure deterministic evaluation of `CutSymValV2026` under entry `args`
(non-dependent `@Acc.rec` over `CutSymValSubV2026`, zero `._unsafe_rec`, zero
`_sparseCasesOn`, zero abstracted `_proof_` terms). -/
def CutSymValV2026.eval (args : List Value) (sv : CutSymValV2026) :
    Option Value :=
  match cutSymValEvalAuxV2026 args (.inl sv) (cutSymValSubAccV2026 sv) with
  | some (.inl v) => some v
  | some (.inr _) => none
  | none => none

/-- Evaluate a list of `CutSymValV2026` under `args` (non-dependent `@Acc.rec`,
zero `._unsafe_rec`, zero abstracted `_proof_` terms). -/
def evalCutSymValsV2026 (args : List Value) (svs : List CutSymValV2026) :
    Option (List Value) :=
  match cutSymValEvalAuxV2026 args (.inr svs) (cutSymValListSubAccV2026 svs) with
  | some (.inr vs) => some vs
  | some (.inl _) => none
  | none => none

private def cutSymValNoReborrowAuxV2026
    (x : Sum CutSymValV2026 (List CutSymValV2026))
    (h : Acc CutSymValSubV2026 x) : Bool :=
  @Acc.rec (Sum CutSymValV2026 (List CutSymValV2026)) CutSymValSubV2026
    (fun _ _ => Bool)
    (fun cur _ ih =>
      match cur with
      | .inl sv =>
        match sv with
        | .arg _ => true
        | .constVal _ => true
        | .boolNot inner => ih (.inl inner) (.boolNotArg inner)
        | .aggregate vIdx fields => ih (.inr fields) (.aggFields vIdx fields)
        | .reborrow _ _ => false
      | .inr svs =>
        match svs with
        | [] => true
        | sv :: rest =>
          Bool.and (ih (.inl sv) (.consHead sv rest))
            (ih (.inr rest) (.consTail sv rest)))
    x h

/-- Total computable check that `sv` contains no `.reborrow` nodes (`@Acc.rec`,
zero `._unsafe_rec`, zero `_sparseCasesOn`). -/
def CutSymValV2026.hasNoReborrow (sv : CutSymValV2026) : Bool :=
  cutSymValNoReborrowAuxV2026 (.inl sv) (cutSymValSubAccV2026 sv)

/-- Total computable check that no element of `svs` contains `.reborrow`. -/
def cutSymValsHaveNoReborrow (svs : List CutSymValV2026) : Bool :=
  cutSymValNoReborrowAuxV2026 (.inr svs) (cutSymValListSubAccV2026 svs)

theorem CutSymValV2026.eval_arg (args : List Value) (idx : Nat) :
    CutSymValV2026.eval args (.arg idx) = get? args idx := by
  change (match (match get? args idx with
      | some v => some (Sum.inl (β := List Value) v)
      | none => none) with
    | some (Sum.inl v) => some v
    | some (Sum.inr _) => none
    | none => none) = get? args idx
  cases get? args idx <;> rfl

theorem CutSymValV2026.eval_constVal (args : List Value) (v : Value) :
    CutSymValV2026.eval args (.constVal v) = some v := rfl

theorem CutSymValV2026.eval_boolNot (args : List Value) (x : CutSymValV2026) :
    CutSymValV2026.eval args (.boolNot x) =
      (match CutSymValV2026.eval args x with
       | some v => valBoolScalarNot? v
       | none => none) := by
  unfold CutSymValV2026.eval
  change (match (match cutSymValEvalAuxV2026 args (.inl x)
      (cutSymValSubAccV2026 x) with
    | some (Sum.inl v) =>
      match valBoolScalarNot? v with
      | some v' => some (Sum.inl (β := List Value) v')
      | none => none
    | some (Sum.inr _) => none
    | none => none) with
    | some (Sum.inl v) => some v
    | some (Sum.inr _) => none
    | none => none) = _
  cases cutSymValEvalAuxV2026 args (.inl x) (cutSymValSubAccV2026 x) with
  | none => rfl
  | some s =>
    cases s with
    | inr _ => rfl
    | inl v =>
      dsimp only
      cases valBoolScalarNot? v <;> rfl

theorem CutSymValV2026.eval_aggregate (args : List Value) (vIdx : VariantIdx)
    (fs : List CutSymValV2026) :
    CutSymValV2026.eval args (.aggregate vIdx fs) =
      (match evalCutSymValsV2026 args fs with
       | some vs => some (.aggregate vIdx vs)
       | none => none) := by
  unfold CutSymValV2026.eval evalCutSymValsV2026
  change (match (match cutSymValEvalAuxV2026 args (.inr fs)
      (cutSymValListSubAccV2026 fs) with
    | some (Sum.inr vs) =>
      some (Sum.inl (β := List Value) (Value.aggregate vIdx vs))
    | some (Sum.inl _) => none
    | none => none) with
    | some (Sum.inl v) => some v
    | some (Sum.inr _) => none
    | none => none) = _
  cases cutSymValEvalAuxV2026 args (.inr fs) (cutSymValListSubAccV2026 fs) with
  | none => rfl
  | some s => cases s <;> rfl

theorem CutSymValV2026.eval_reborrow (args : List Value) (m : Mutability)
    (x : CutSymValV2026) :
    CutSymValV2026.eval args (.reborrow m x) = CutSymValV2026.eval args x := rfl

theorem evalCutSymValsV2026_nil (args : List Value) :
    evalCutSymValsV2026 args [] = some [] := rfl

theorem evalCutSymValsV2026_cons (args : List Value) (sv : CutSymValV2026)
    (rest : List CutSymValV2026) :
    evalCutSymValsV2026 args (sv :: rest) =
      (match CutSymValV2026.eval args sv with
       | none => none
       | some v =>
         match evalCutSymValsV2026 args rest with
         | none => none
         | some vs => some (v :: vs)) := by
  unfold CutSymValV2026.eval evalCutSymValsV2026
  change (match (match cutSymValEvalAuxV2026 args (.inl sv)
      (cutSymValSubAccV2026 sv) with
    | some (Sum.inl v) =>
      match cutSymValEvalAuxV2026 args (.inr rest)
          (cutSymValListSubAccV2026 rest) with
      | some (Sum.inr vs) => some (Sum.inr (α := Value) (v :: vs))
      | some (Sum.inl _) => none
      | none => none
    | some (Sum.inr _) => none
    | none => none) with
    | some (Sum.inr vs) => some vs
    | some (Sum.inl _) => none
    | none => none) = _
  cases cutSymValEvalAuxV2026 args (.inl sv) (cutSymValSubAccV2026 sv) with
  | none => rfl
  | some s1 =>
    cases s1 with
    | inr _ => rfl
    | inl v =>
      cases cutSymValEvalAuxV2026 args (.inr rest)
          (cutSymValListSubAccV2026 rest) with
      | none => rfl
      | some s2 => cases s2 <;> rfl

/-- Symbolic local variable slot inside a `CutSymFrameV2026`. -/
inductive CutSymSlotV2026 : Type where
  | dead : CutSymSlotV2026
  | uninit : CutSymSlotV2026
  | init (v : CutSymValV2026) : CutSymSlotV2026

/-- Symbolic single-frame state for `CutpointExecV2026`. -/
structure CutSymFrameV2026 : Type where
  blockIdx : BasicBlockIdx
  stmtIdx : Nat
  locals : List CutSymSlotV2026

/-- Build symbolic initial locals mirroring `initLocalsAux` (`_0 := .uninit`,
`_1..=argCount := .init (.arg (i - 1))`, remaining locals `.dead`,
`List.foldr`, zero `._unsafe_rec`). -/
def initCutSymLocalsAuxV2026 (idx remArgs : Nat) (decls : List LocalDecl) :
    List CutSymSlotV2026 :=
  List.foldr
    (fun _ ih i r =>
      match i with
      | 0 => .uninit :: ih 1 r
      | i' + 1 =>
        match r with
        | 0 => .dead :: ih (i' + 2) 0
        | r' + 1 => .init (.arg i') :: ih (i' + 2) r')
    (fun _ _ => [])
    decls idx remArgs

/-- Initial symbolic frame for `body` at `bb0`, statement `0`. -/
def initCutSymFrameV2026 (body : CapturedMir) : CutSymFrameV2026 :=
  { blockIdx := 0
    stmtIdx := 0
    locals := initCutSymLocalsAuxV2026 0 body.argCount body.localDecls }

/-- Explicit semantic side-obligations emitted along a symbolic path (NEVER
silently dropped). -/
inductive CutSymObligationV2026 : Type where
  /-- Loaded/returned value must contain no `Value.uninit`. -/
  | nonUninit (sv : CutSymValV2026) : CutSymObligationV2026
  /-- Loaded operand value must satisfy `validateLoadedValue`. -/
  | validLoaded (op : Operand) (sv : CutSymValV2026) : CutSymObligationV2026
  /-- Operand of `UnOp.not` / boolean `switchInt` must be a 1-byte bool
  scalar (`0` or `1`). -/
  | isBoolScalar (sv : CutSymValV2026) : CutSymObligationV2026
  /-- Discriminant of general `switchInt` must be a concrete `.scalar`. -/
  | isScalar (sv : CutSymValV2026) : CutSymObligationV2026
  /-- Deref-reborrow `Rvalue.ref borrowKind ⟨srcLid, [.deref]⟩` must succeed
  in `evalRvalue` on caller-owned memory. -/
  | reborrowValid (borrowKind : BorrowKind) (srcLid : Local)
      (sv : CutSymValV2026) : CutSymObligationV2026
  /-- `StatementKind.retag kind ⟨lid, []⟩` must succeed in `evalStmt` on
  caller-owned memory. -/
  | retagValid (kind : RetagKind) (lid : Local) (sv : CutSymValV2026) :
      CutSymObligationV2026
  /-- Assert condition scalar must match `expected`. -/
  | assertMatch (sv : CutSymValV2026) (expected : Bool) :
      CutSymObligationV2026

/-- First-order symbolic execution tree emitted by `cutExecTreeV2026`. -/
inductive CutSymTreeV2026 : Type where
  | ret (retVal : CutSymValV2026) (obs : List CutSymObligationV2026) :
      CutSymTreeV2026
  | splitBool (discr : CutSymValV2026) (obs : List CutSymObligationV2026)
      (onFalse onTrue : CutSymTreeV2026) : CutSymTreeV2026
  | splitSwitch (discr : CutSymValV2026)
      (branches : List (Nat × BasicBlockIdx))
      (obs : List CutSymObligationV2026)
      (alts : List (Nat × CutSymTreeV2026))
      (otherwiseTree : CutSymTreeV2026) : CutSymTreeV2026
  | assertGuard (cond : CutSymValV2026) (expected : Bool)
      (obs : List CutSymObligationV2026) (cont : CutSymTreeV2026) :
      CutSymTreeV2026
  | cutBlock (bb : BasicBlockIdx) (frame : CutSymFrameV2026)
      (obs : List CutSymObligationV2026) : CutSymTreeV2026
  | cutCall (callee : DefPath) (args : List CutSymValV2026) (dst : Local)
      (target : BasicBlockIdx) (frame : CutSymFrameV2026)
      (obs : List CutSymObligationV2026) : CutSymTreeV2026

/-- Prepend accumulated straight-line obligations to the root of a
`CutSymTreeV2026` (non-recursive, zero `_sparseCasesOn`). -/
def CutSymTreeV2026.prependObs (pre : List CutSymObligationV2026) :
    CutSymTreeV2026 → CutSymTreeV2026
  | .ret rv obs => .ret rv (pre ++ obs)
  | .splitBool d obs f t => .splitBool d (pre ++ obs) f t
  | .splitSwitch d bs obs alts oth => .splitSwitch d bs (pre ++ obs) alts oth
  | .assertGuard c e obs k => .assertGuard c e (pre ++ obs) k
  | .cutBlock bb fr obs => .cutBlock bb fr (pre ++ obs)
  | .cutCall cal args dst tgt fr obs =>
    .cutCall cal args dst tgt fr (pre ++ obs)

/-- Explicit fail-closed error type reported by `cutExecTreeV2026`. -/
inductive CutSymErrV2026 : Type where
  | outOfFuel : CutSymErrV2026
  | unsupportedPhase (phase : MirPhaseTag) : CutSymErrV2026
  | missingBlock (bb : BasicBlockIdx) : CutSymErrV2026
  | unsupportedStmt (stmt : StatementKind) : CutSymErrV2026
  | unsupportedRvalue (rv : Rvalue) : CutSymErrV2026
  | unsupportedTerm (term : TerminatorKind) : CutSymErrV2026
  | badLocal (lid : Local) : CutSymErrV2026
  | uninitRead (lid : Local) : CutSymErrV2026
  | invalidConst (c : ConstOperand) : CutSymErrV2026

/-! ### Stage A — Kernel-Reducible Syntax-Directed Tree Builder -/

def natElemV2026 (x : Nat) : List Nat → Bool :=
  List.foldr
    (fun y ih =>
      match Nat.beq x y with
      | true => true
      | false => ih)
    false

def defPathElemV2026 (x : DefPath) : List DefPath → Bool :=
  List.foldr
    (fun y ih =>
      match stringEq x y with
      | true => true
      | false => ih)
    false

def borrowKindToMutV2026 : BorrowKind → Mutability
  | .shared => .not
  | .mut _ => .mut

def isDerefElemV2026 : ProjectionElem → Bool
  | .deref => true
  | .field _ _ => false
  | .index _ => false
  | .constantIndex _ _ _ => false
  | .subslice _ _ _ => false
  | .downcast _ _ => false
  | .opaqueCast _ => false
  | .unwrapUnsafeBinder _ => false

def isSingleDerefProjV2026 : List ProjectionElem → Bool
  | [] => false
  | e :: rest =>
    match rest with
    | [] => isDerefElemV2026 e
    | _ :: _ => false

def isRigidBoolV2026 : RigidTy → Bool
  | .bool => true
  | .param _ _ => false
  | .alias _ _ => false
  | .char => false
  | .int _ => false
  | .uint _ => false
  | .float _ => false
  | .never => false
  | .str => false
  | .tuple _ => false
  | .array _ _ => false
  | .slice _ => false
  | .ref _ _ => false
  | .rawPtr _ _ => false
  | .adt _ _ => false
  | .fnDef _ _ => false
  | .fnPtr _ _ _ _ => false
  | .closure _ _ => false
  | .dynamic _ => false
  | .foreign _ => false
  | .other _ => false

def isBoolOperandV2026 (decls : List LocalDecl) (layouts : LayoutTable)
    (op : Operand) : Bool :=
  match operandTy decls layouts op with
  | some ty => isRigidBoolV2026 ty.kind
  | none => false

/-- Evaluate a pure (global-independent) `ConstOperand` in Stage A, failing
closed on `.indirect` / `.unevaluated`. -/
def cutEvalPureConstV2026 (layouts : LayoutTable) (c : ConstOperand) :
    Option Value :=
  let ptrBytes := layoutPointerBytes layouts
  match c.val with
  | .zeroSized => some .unit
  | .scalar (.int s) => some (.scalar s)
  | .scalar (.ptr p sz) => some (.ptr p sz)
  | .slice (.ptr p sz) lenMeta =>
    some (.aggregate 0 (.ptr p sz :: .scalar ⟨lenMeta, ptrBytes⟩ :: []))
  | .slice (.int s) lenMeta =>
    let p : ProvenancePtr :=
      { allocId := Nat.div s.bits 65536
        offsetBytes := Nat.mod s.bits 65536 }
    some (.aggregate 0 (.ptr p ptrBytes :: .scalar ⟨lenMeta, ptrBytes⟩ :: []))
  | .indirect _ _ => none
  | .unevaluated _ => none

private def cutSetSlotAux? (xs : List CutSymSlotV2026)
    (h : Acc (@ListTailSubV2026 CutSymSlotV2026) xs) :
    Nat → CutSymSlotV2026 → Option (List CutSymSlotV2026) :=
  @Acc.rec (List CutSymSlotV2026) (@ListTailSubV2026 CutSymSlotV2026)
    (fun _ _ => Nat → CutSymSlotV2026 → Option (List CutSymSlotV2026))
    (fun cur _ ih n val =>
      match cur with
      | [] => none
      | x :: rest =>
        match n with
        | 0 => some (val :: rest)
        | n' + 1 =>
          match ih rest (.tail x rest) n' val with
          | some rest' => some (x :: rest')
          | none => none)
    xs h

/-- Total list element update matching `Trusted.Sequence.set?` without
decidability case-splits (`@Acc.rec` over `ListTailSubV2026`, zero
`._unsafe_rec`). -/
def cutSetSlot? (xs : List CutSymSlotV2026) (idx : Nat) (v : CutSymSlotV2026) :
    Option (List CutSymSlotV2026) :=
  cutSetSlotAux? xs (listTailSubAccV2026 xs) idx v

private theorem cutSetSlot?_cons_succ (x : CutSymSlotV2026)
    (rest : List CutSymSlotV2026) (n : Nat) (v : CutSymSlotV2026) :
    cutSetSlot? (x :: rest) (n + 1) v =
      (match cutSetSlot? rest n v with
       | some rest' => some (x :: rest')
       | none => none) := rfl

/-- Evaluate a single operand symbolically on unprojected locals or pure
constants, recording explicit `.nonUninit` obligations. -/
def cutEvalOperandV2026 (layouts : LayoutTable) (locals : List CutSymSlotV2026)
    (op : Operand) :
    Except CutSymErrV2026
      (CutSymValV2026 × List CutSymSlotV2026 × List CutSymObligationV2026) :=
  match op with
  | .constant c =>
    match cutEvalPureConstV2026 layouts c with
    | some v => .ok (.constVal v, locals, [])
    | none => .error (.invalidConst c)
  | .copy p =>
    match p.projection with
    | _ :: _ => .error (.unsupportedRvalue (.use op))
    | [] =>
      match get? locals p.local_ with
      | none => .error (.badLocal p.local_)
      | some .dead => .error (.badLocal p.local_)
      | some .uninit => .error (.uninitRead p.local_)
      | some (.init sv) => .ok (sv, locals, [.nonUninit sv])
  | .move p =>
    match p.projection with
    | _ :: _ => .error (.unsupportedRvalue (.use op))
    | [] =>
      match get? locals p.local_ with
      | none => .error (.badLocal p.local_)
      | some .dead => .error (.badLocal p.local_)
      | some .uninit => .error (.uninitRead p.local_)
      | some (.init sv) =>
        match cutSetSlot? locals p.local_ .uninit with
        | some locals' => .ok (sv, locals', [.nonUninit sv])
        | none => .error (.badLocal p.local_)

/-- Evaluate a list of operands left-to-right symbolically (`List.foldr`, zero
`._unsafe_rec`). -/
def cutEvalOperandsV2026 (layouts : LayoutTable)
    (locals : List CutSymSlotV2026) (ops : List Operand) :
    Except CutSymErrV2026
      (List CutSymValV2026 × List CutSymSlotV2026 ×
        List CutSymObligationV2026) :=
  List.foldr
    (fun op ih ls =>
      match cutEvalOperandV2026 layouts ls op with
      | .error e => .error e
      | .ok (sv, locals₁, obs₁) =>
        match ih locals₁ with
        | .error e => .error e
        | .ok (svs, locals₂, obs₂) => .ok (sv :: svs, locals₂, obs₁ ++ obs₂))
    (fun ls => .ok ([], ls, []))
    ops locals

private theorem cutEvalOperandsV2026_cons (layouts : LayoutTable)
    (locals : List CutSymSlotV2026) (op : Operand) (rest : List Operand) :
    cutEvalOperandsV2026 layouts locals (op :: rest) =
      (match cutEvalOperandV2026 layouts locals op with
       | .error e => .error e
       | .ok (sv, locals₁, obs₁) =>
         match cutEvalOperandsV2026 layouts locals₁ rest with
         | .error e => .error e
         | .ok (svs, locals₂, obs₂) =>
           .ok (sv :: svs, locals₂, obs₁ ++ obs₂)) := rfl

/-- Evaluate a supported `V2026_06_01` `Rvalue` symbolically, emitting explicit
side-obligations and failing closed on every unsupported rvalue. -/
def cutEvalRvalueV2026 (body : CapturedMir) (locals : List CutSymSlotV2026)
    (rv : Rvalue) :
    Except CutSymErrV2026
      (CutSymValV2026 × List CutSymSlotV2026 × List CutSymObligationV2026) :=
  match rv with
  | .use op =>
    match cutEvalOperandV2026 body.layouts locals op with
    | .error e => .error e
    | .ok (sv, locals₁, opObs) =>
      .ok (sv, locals₁, opObs ++ [.validLoaded op sv])
  | .ref borrowKind p =>
    match isSingleDerefProjV2026 p.projection with
    | false => .error (.unsupportedRvalue rv)
    | true =>
      match get? locals p.local_ with
      | none => .error (.badLocal p.local_)
      | some .dead => .error (.badLocal p.local_)
      | some .uninit => .error (.uninitRead p.local_)
      | some (.init sv) =>
        .ok (.reborrow (borrowKindToMutV2026 borrowKind) sv, locals,
          [.reborrowValid borrowKind p.local_ sv])
  | .unaryOp uop op =>
    match uop with
    | .not =>
      match isBoolOperandV2026 body.localDecls body.layouts op with
      | false => .error (.unsupportedRvalue rv)
      | true =>
        match cutEvalOperandV2026 body.layouts locals op with
        | .error e => .error e
        | .ok (sv, locals₁, opObs) =>
          .ok (.boolNot sv, locals₁, opObs ++ [.isBoolScalar sv])
    | .neg => .error (.unsupportedRvalue rv)
    | .ptrMetadata => .error (.unsupportedRvalue rv)
  | .aggregate kind ops =>
    match kind with
    | .tuple =>
      match cutEvalOperandsV2026 body.layouts locals ops with
      | .error e => .error e
      | .ok (svs, locals₁, opObs) => .ok (.aggregate 0 svs, locals₁, opObs)
    | .array _ =>
      match cutEvalOperandsV2026 body.layouts locals ops with
      | .error e => .error e
      | .ok (svs, locals₁, opObs) => .ok (.aggregate 0 svs, locals₁, opObs)
    | .adt _ vIdx activeField =>
      match activeField with
      | some _ => .error (.unsupportedRvalue rv)
      | none =>
        match cutEvalOperandsV2026 body.layouts locals ops with
        | .error e => .error e
        | .ok (svs, locals₁, opObs) =>
          .ok (.aggregate vIdx svs, locals₁, opObs)
    | .closure _ =>
      match cutEvalOperandsV2026 body.layouts locals ops with
      | .error e => .error e
      | .ok (svs, locals₁, opObs) => .ok (.aggregate 0 svs, locals₁, opObs)
    | .coroutine _ => .error (.unsupportedRvalue rv)
    | .rawPtr _ _ => .error (.unsupportedRvalue rv)
  | .repeat _ _ => .error (.unsupportedRvalue rv)
  | .threadLocalRef _ => .error (.unsupportedRvalue rv)
  | .rawPtr _ _ => .error (.unsupportedRvalue rv)
  | .len _ => .error (.unsupportedRvalue rv)
  | .cast _ _ _ => .error (.unsupportedRvalue rv)
  | .binaryOp _ _ _ => .error (.unsupportedRvalue rv)
  | .nullaryOp _ _ => .error (.unsupportedRvalue rv)
  | .discriminant _ => .error (.unsupportedRvalue rv)
  | .shallowInitBox _ _ => .error (.unsupportedRvalue rv)
  | .copyForDeref _ => .error (.unsupportedRvalue rv)
  | .wrapUnsafeBinder _ _ => .error (.unsupportedRvalue rv)

/-- Check whether `lid` has a `.ref mutability _` declaration in `decls`,
returning `some mutability` (zero `_sparseCasesOn`). -/
def localRefMutV2026 (decls : List LocalDecl) (lid : Local) :
    Option Mutability :=
  match get? decls lid with
  | none => none
  | some d =>
    match d.ty.kind with
    | .ref m _ => some m
    | .param _ _ => none
    | .alias _ _ => none
    | .bool => none
    | .char => none
    | .int _ => none
    | .uint _ => none
    | .float _ => none
    | .never => none
    | .str => none
    | .tuple _ => none
    | .array _ _ => none
    | .slice _ => none
    | .rawPtr _ _ => none
    | .adt _ _ => none
    | .fnDef _ _ => none
    | .fnPtr _ _ _ _ => none
    | .closure _ _ => none
    | .dynamic _ => none
    | .foreign _ => none
    | .other _ => none

/-- Step a single `V2026_06_01` statement symbolically, failing closed on any
unsupported statement kind or projected destination. -/
def cutStepStmtV2026 (body : CapturedMir) (sf : CutSymFrameV2026)
    (stmt : StatementKind) :
    Except CutSymErrV2026 (CutSymFrameV2026 × List CutSymObligationV2026) :=
  match stmt with
  | .nop => .ok ({ sf with stmtIdx := sf.stmtIdx + 1 }, [])
  | .storageLive loc =>
    match get? sf.locals loc with
    | none => .error (.badLocal loc)
    | some _ =>
      match cutSetSlot? sf.locals loc .uninit with
      | some locals' =>
        .ok ({ sf with stmtIdx := sf.stmtIdx + 1, locals := locals' }, [])
      | none => .error (.badLocal loc)
  | .storageDead loc =>
    match get? sf.locals loc with
    | none => .error (.badLocal loc)
    | some _ =>
      match cutSetSlot? sf.locals loc .dead with
      | some locals' =>
        .ok ({ sf with stmtIdx := sf.stmtIdx + 1, locals := locals' }, [])
      | none => .error (.badLocal loc)
  | .assign dst rv =>
    match dst.projection with
    | _ :: _ => .error (.unsupportedStmt stmt)
    | [] =>
      match cutEvalRvalueV2026 body sf.locals rv with
      | .error e => .error e
      | .ok (sv, locals₁, rvObs) =>
        match get? locals₁ dst.local_ with
        | none => .error (.badLocal dst.local_)
        | some .dead => .error (.badLocal dst.local_)
        | some .uninit =>
          match cutSetSlot? locals₁ dst.local_ (.init sv) with
          | some locals₂ =>
            .ok ({ sf with stmtIdx := sf.stmtIdx + 1, locals := locals₂ }, rvObs)
          | none => .error (.badLocal dst.local_)
        | some (.init _) =>
          match cutSetSlot? locals₁ dst.local_ (.init sv) with
          | some locals₂ =>
            .ok ({ sf with stmtIdx := sf.stmtIdx + 1, locals := locals₂ }, rvObs)
          | none => .error (.badLocal dst.local_)
  | .retag kind place =>
    match place.projection with
    | _ :: _ => .error (.unsupportedStmt stmt)
    | [] =>
      match get? sf.locals place.local_ with
      | none => .error (.badLocal place.local_)
      | some .dead => .error (.badLocal place.local_)
      | some .uninit => .error (.uninitRead place.local_)
      | some (.init sv) =>
        let newSv : CutSymValV2026 :=
          match localRefMutV2026 body.localDecls place.local_ with
          | some m => .reborrow m sv
          | none => sv
        match cutSetSlot? sf.locals place.local_ (.init newSv) with
        | some locals' =>
          .ok ({ sf with stmtIdx := sf.stmtIdx + 1, locals := locals' },
            [.retagValid kind place.local_ sv])
        | none => .error (.badLocal place.local_)
  | .setDiscriminant _ _ => .error (.unsupportedStmt stmt)
  | .deinit _ => .error (.unsupportedStmt stmt)
  | .placeMention _ => .error (.unsupportedStmt stmt)
  | .intrinsic _ => .error (.unsupportedStmt stmt)
  | .coverage => .error (.unsupportedStmt stmt)
  | .constEvalCounter => .error (.unsupportedStmt stmt)
  | .backwardIncompatibleDropHint _ => .error (.unsupportedStmt stmt)

/-- Build switch-branch subtrees over `branches` using continuation `recExec`
(`List.foldr` on `branches`, zero `._unsafe_rec`). -/
def cutExecSwitchAltsV2026
    (recExec :
      CutSymFrameV2026 → List CutSymObligationV2026 →
        Except CutSymErrV2026 CutSymTreeV2026)
    (locals : List CutSymSlotV2026) :
    List (Nat × BasicBlockIdx) →
      Except CutSymErrV2026 (List (Nat × CutSymTreeV2026)) :=
  List.foldr
    (fun arm ih =>
      match recExec { blockIdx := arm.2, stmtIdx := 0, locals := locals } [] with
      | .error e => .error e
      | .ok tr =>
        match ih with
        | .error e => .error e
        | .ok alts => .ok ((arm.1, tr) :: alts))
    (.ok [])

private theorem cutExecSwitchAltsV2026_cons
    (recExec :
      CutSymFrameV2026 → List CutSymObligationV2026 →
        Except CutSymErrV2026 CutSymTreeV2026)
    (locals : List CutSymSlotV2026) (bVal : Nat) (tgt : BasicBlockIdx)
    (rest : List (Nat × BasicBlockIdx)) :
    cutExecSwitchAltsV2026 recExec locals ((bVal, tgt) :: rest) =
      (match recExec { blockIdx := tgt, stmtIdx := 0, locals := locals } [] with
       | .error e => .error e
       | .ok tr =>
         match cutExecSwitchAltsV2026 recExec locals rest with
         | .error e => .error e
         | .ok alts => .ok ((bVal, tr) :: alts)) := rfl

/-- Stage A syntax-directed cutpoint symbolic executor over `V2026_06_01`
`CapturedMir` (`@Nat.rec` on `fuel`, zero `._unsafe_rec`, zero
`_sparseCasesOn`). -/
def cutExecTreeV2026 (body : CapturedMir) (cfg : CutConfigV2026) :
    Nat → CutSymFrameV2026 → List CutSymObligationV2026 →
      Except CutSymErrV2026 CutSymTreeV2026 :=
  @Nat.rec
    (fun _ => CutSymFrameV2026 → List CutSymObligationV2026 →
      Except CutSymErrV2026 CutSymTreeV2026)
    (fun _ _ => .error .outOfFuel)
    (fun _ ih sf obsAcc =>
      match isSupportedPhaseV2026 body.phase with
      | false => .error (.unsupportedPhase body.phase)
      | true =>
        match Bool.and (Nat.beq sf.stmtIdx 0)
            (natElemV2026 sf.blockIdx cfg.cutBlocks) with
        | true => .ok (.cutBlock sf.blockIdx sf obsAcc)
        | false =>
          match get? body.basicBlocks sf.blockIdx with
          | none => .error (.missingBlock sf.blockIdx)
          | some bb =>
            match get? bb.statements sf.stmtIdx with
            | some stmt =>
              match cutStepStmtV2026 body sf stmt.kind with
              | .error e => .error e
              | .ok (sf', stepObs) => ih sf' (obsAcc ++ stepObs)
            | none =>
              match Nat.beq sf.stmtIdx (length bb.statements) with
              | false => .error (.missingBlock sf.blockIdx)
              | true =>
                match bb.terminator.kind with
                | .goto target =>
                  ih { sf with blockIdx := target, stmtIdx := 0 } obsAcc
                | .return_ =>
                  match get? sf.locals 0 with
                  | none => .error (.badLocal 0)
                  | some .dead => .error (.badLocal 0)
                  | some .uninit => .error (.uninitRead 0)
                  | some (.init retSv) => .ok (.ret retSv obsAcc)
                | .switchInt discr targets =>
                  match cutEvalOperandV2026 body.layouts sf.locals discr with
                  | .error e => .error e
                  | .ok (discrSv, locals₁, opObs) =>
                    match isBoolOperandV2026 body.localDecls body.layouts
                        discr with
                    | true =>
                      let tgtF :=
                        lookupSwitchTarget 0 targets.branches targets.otherwise
                      let tgtT :=
                        lookupSwitchTarget 1 targets.branches targets.otherwise
                      match ih { blockIdx := tgtF, stmtIdx := 0,
                                 locals := locals₁ } [] with
                      | .error e => .error e
                      | .ok trF =>
                        match ih { blockIdx := tgtT, stmtIdx := 0,
                                   locals := locals₁ } [] with
                        | .error e => .error e
                        | .ok trT =>
                          .ok (.splitBool discrSv (obsAcc ++ opObs) trF trT)
                    | false =>
                      match cutExecSwitchAltsV2026 ih locals₁
                          targets.branches with
                      | .error e => .error e
                      | .ok alts =>
                        match ih { blockIdx := targets.otherwise, stmtIdx := 0,
                                   locals := locals₁ } [] with
                        | .error e => .error e
                        | .ok trOth =>
                          .ok (.splitSwitch discrSv targets.branches
                            (obsAcc ++ (opObs ++ [.isScalar discrSv]))
                            alts trOth)
                | .assert cond expected target _ =>
                  match cutEvalOperandV2026 body.layouts sf.locals cond with
                  | .error e => .error e
                  | .ok (condSv, locals₁, opObs) =>
                    match ih { blockIdx := target, stmtIdx := 0,
                               locals := locals₁ } [] with
                    | .error e => .error e
                    | .ok trCont =>
                      .ok (.assertGuard condSv expected
                        (obsAcc ++ (opObs ++ [.assertMatch condSv expected]))
                        trCont)
                | .call func argOps dst optTarget _ =>
                  match dst.projection with
                  | _ :: _ => .error (.unsupportedTerm bb.terminator.kind)
                  | [] =>
                    match optTarget with
                    | none => .error (.unsupportedTerm bb.terminator.kind)
                    | some target =>
                      match extractCalleeDefPath? func with
                      | none => .error (.unsupportedTerm bb.terminator.kind)
                      | some callee =>
                        match defPathElemV2026 callee cfg.cutCalls with
                        | false => .error (.unsupportedTerm bb.terminator.kind)
                        | true =>
                          match cutEvalOperandsV2026 body.layouts sf.locals
                              argOps with
                          | .error e => .error e
                          | .ok (argSvs, _, argObs) =>
                            .ok (.cutCall callee argSvs dst.local_ target sf
                              (obsAcc ++ argObs))
                | .unwindResume => .error (.unsupportedTerm .unwindResume)
                | .unwindTerminate => .error (.unsupportedTerm .unwindTerminate)
                | .unreachable => .error (.unsupportedTerm .unreachable)
                | .drop p t u => .error (.unsupportedTerm (.drop p t u))
                | .tailCall f a => .error (.unsupportedTerm (.tailCall f a))
                | .inlineAsm t ts u =>
                  .error (.unsupportedTerm (.inlineAsm t ts u)))

private theorem cutExecTreeV2026_succ (body : CapturedMir)
    (cfg : CutConfigV2026) (fuel : Nat) (sf : CutSymFrameV2026)
    (obsAcc : List CutSymObligationV2026) :
    cutExecTreeV2026 body cfg (fuel + 1) sf obsAcc =
      match isSupportedPhaseV2026 body.phase with
      | false => .error (.unsupportedPhase body.phase)
      | true =>
        match Bool.and (Nat.beq sf.stmtIdx 0)
            (natElemV2026 sf.blockIdx cfg.cutBlocks) with
        | true => .ok (.cutBlock sf.blockIdx sf obsAcc)
        | false =>
          match get? body.basicBlocks sf.blockIdx with
          | none => .error (.missingBlock sf.blockIdx)
          | some bb =>
            match get? bb.statements sf.stmtIdx with
            | some stmt =>
              match cutStepStmtV2026 body sf stmt.kind with
              | .error e => .error e
              | .ok (sf', stepObs) =>
                cutExecTreeV2026 body cfg fuel sf' (obsAcc ++ stepObs)
            | none =>
              match Nat.beq sf.stmtIdx (length bb.statements) with
              | false => .error (.missingBlock sf.blockIdx)
              | true =>
                match bb.terminator.kind with
                | .goto target =>
                  cutExecTreeV2026 body cfg fuel
                    { sf with blockIdx := target, stmtIdx := 0 } obsAcc
                | .return_ =>
                  match get? sf.locals 0 with
                  | none => .error (.badLocal 0)
                  | some .dead => .error (.badLocal 0)
                  | some .uninit => .error (.uninitRead 0)
                  | some (.init retSv) => .ok (.ret retSv obsAcc)
                | .switchInt discr targets =>
                  match cutEvalOperandV2026 body.layouts sf.locals discr with
                  | .error e => .error e
                  | .ok (discrSv, locals₁, opObs) =>
                    match isBoolOperandV2026 body.localDecls body.layouts
                        discr with
                    | true =>
                      let tgtF :=
                        lookupSwitchTarget 0 targets.branches targets.otherwise
                      let tgtT :=
                        lookupSwitchTarget 1 targets.branches targets.otherwise
                      match cutExecTreeV2026 body cfg fuel
                          { blockIdx := tgtF, stmtIdx := 0,
                            locals := locals₁ } [] with
                      | .error e => .error e
                      | .ok trF =>
                        match cutExecTreeV2026 body cfg fuel
                            { blockIdx := tgtT, stmtIdx := 0,
                              locals := locals₁ } [] with
                        | .error e => .error e
                        | .ok trT =>
                          .ok (.splitBool discrSv (obsAcc ++ opObs) trF trT)
                    | false =>
                      match cutExecSwitchAltsV2026
                          (cutExecTreeV2026 body cfg fuel) locals₁
                          targets.branches with
                      | .error e => .error e
                      | .ok alts =>
                        match cutExecTreeV2026 body cfg fuel
                            { blockIdx := targets.otherwise, stmtIdx := 0,
                              locals := locals₁ } [] with
                        | .error e => .error e
                        | .ok trOth =>
                          .ok (.splitSwitch discrSv targets.branches
                            (obsAcc ++ (opObs ++ [.isScalar discrSv]))
                            alts trOth)
                | .assert cond expected target _ =>
                  match cutEvalOperandV2026 body.layouts sf.locals cond with
                  | .error e => .error e
                  | .ok (condSv, locals₁, opObs) =>
                    match cutExecTreeV2026 body cfg fuel
                        { blockIdx := target, stmtIdx := 0,
                          locals := locals₁ } [] with
                    | .error e => .error e
                    | .ok trCont =>
                      .ok (.assertGuard condSv expected
                        (obsAcc ++ (opObs ++ [.assertMatch condSv expected]))
                        trCont)
                | .call func argOps dst optTarget _ =>
                  match dst.projection with
                  | _ :: _ => .error (.unsupportedTerm bb.terminator.kind)
                  | [] =>
                    match optTarget with
                    | none => .error (.unsupportedTerm bb.terminator.kind)
                    | some target =>
                      match extractCalleeDefPath? func with
                      | none => .error (.unsupportedTerm bb.terminator.kind)
                      | some callee =>
                        match defPathElemV2026 callee cfg.cutCalls with
                        | false => .error (.unsupportedTerm bb.terminator.kind)
                        | true =>
                          match cutEvalOperandsV2026 body.layouts sf.locals
                              argOps with
                          | .error e => .error e
                          | .ok (argSvs, _, argObs) =>
                            .ok (.cutCall callee argSvs dst.local_ target sf
                              (obsAcc ++ argObs))
                | .unwindResume => .error (.unsupportedTerm .unwindResume)
                | .unwindTerminate => .error (.unsupportedTerm .unwindTerminate)
                | .unreachable => .error (.unsupportedTerm .unreachable)
                | .drop p t u => .error (.unsupportedTerm (.drop p t u))
                | .tailCall f a => .error (.unsupportedTerm (.tailCall f a))
                | .inlineAsm t ts u =>
                  .error (.unsupportedTerm (.inlineAsm t ts u)) := rfl

/-- Exact obligation-prefix factorization of `cutExecTreeV2026`: prepending
`pre` to `obsAcc` is equivalent to prepending `pre` to the resulting tree's
top-level obligations. -/
theorem cutExecTreeV2026_prepend_obs (body : CapturedMir)
    (cfg : CutConfigV2026) (pre : List CutSymObligationV2026) :
    ∀ (fuel : Nat) (sf : CutSymFrameV2026) (acc : List CutSymObligationV2026),
      cutExecTreeV2026 body cfg fuel sf (pre ++ acc) =
        match cutExecTreeV2026 body cfg fuel sf acc with
        | .error e => .error e
        | .ok tr => .ok (tr.prependObs pre)
  | 0, _, _ => rfl
  | fuel + 1, sf, acc => by
    rw [cutExecTreeV2026_succ, cutExecTreeV2026_succ]
    cases hPh : isSupportedPhaseV2026 body.phase with
    | false => rfl
    | true =>
      dsimp only
      cases hCut : Bool.and (Nat.beq sf.stmtIdx 0)
          (natElemV2026 sf.blockIdx cfg.cutBlocks) with
      | true => rfl
      | false =>
        dsimp only
        cases hBB : get? body.basicBlocks sf.blockIdx with
        | none => rfl
        | some bb =>
          dsimp only
          cases hStmt : get? bb.statements sf.stmtIdx with
          | some stmt =>
            dsimp only
            cases hSt : cutStepStmtV2026 body sf stmt.kind with
            | error _ => rfl
            | ok r =>
              dsimp only
              rw [List.append_assoc]
              exact cutExecTreeV2026_prepend_obs body cfg pre fuel r.1
                (acc ++ r.2)
          | none =>
            dsimp only
            cases hEnd : Nat.beq sf.stmtIdx (length bb.statements) with
            | false => rfl
            | true =>
              dsimp only
              cases bb.terminator.kind with
              | goto target =>
                exact cutExecTreeV2026_prepend_obs body cfg pre fuel
                  { sf with blockIdx := target, stmtIdx := 0 } acc
              | return_ =>
                dsimp only
                cases get? sf.locals 0 with
                | none => rfl
                | some sl => cases sl <;> rfl
              | switchInt discr targets =>
                dsimp only
                cases cutEvalOperandV2026 body.layouts sf.locals discr with
                | error _ => rfl
                | ok r =>
                  dsimp only
                  cases isBoolOperandV2026 body.localDecls body.layouts discr with
                  | true =>
                    dsimp only
                    cases cutExecTreeV2026 body cfg fuel
                        { blockIdx :=
                            lookupSwitchTarget 0 targets.branches
                              targets.otherwise
                          stmtIdx := 0
                          locals := r.2.1 } [] with
                    | error _ => rfl
                    | ok trF =>
                      dsimp only
                      cases cutExecTreeV2026 body cfg fuel
                          { blockIdx :=
                              lookupSwitchTarget 1 targets.branches
                                targets.otherwise
                            stmtIdx := 0
                            locals := r.2.1 } [] with
                      | error _ => rfl
                      | ok trT =>
                        dsimp only [CutSymTreeV2026.prependObs]
                        rw [List.append_assoc]
                  | false =>
                    dsimp only
                    cases cutExecSwitchAltsV2026
                        (cutExecTreeV2026 body cfg fuel) r.2.1
                        targets.branches with
                    | error _ => rfl
                    | ok alts =>
                      dsimp only
                      cases cutExecTreeV2026 body cfg fuel
                          { blockIdx := targets.otherwise
                            stmtIdx := 0
                            locals := r.2.1 } [] with
                      | error _ => rfl
                      | ok trOth =>
                        dsimp only [CutSymTreeV2026.prependObs]
                        rw [List.append_assoc]
              | assert cond expected target _ =>
                dsimp only
                cases cutEvalOperandV2026 body.layouts sf.locals cond with
                | error _ => rfl
                | ok r =>
                  dsimp only
                  cases cutExecTreeV2026 body cfg fuel
                      { blockIdx := target, stmtIdx := 0, locals := r.2.1 } [] with
                  | error _ => rfl
                  | ok trCont =>
                    dsimp only [CutSymTreeV2026.prependObs]
                    rw [List.append_assoc]
              | call func argOps dst optTarget _ =>
                dsimp only
                cases dst.projection with
                | cons _ _ => rfl
                | nil =>
                  dsimp only
                  cases optTarget with
                  | none => rfl
                  | some target =>
                    dsimp only
                    cases extractCalleeDefPath? func with
                    | none => rfl
                    | some callee =>
                      dsimp only
                      cases defPathElemV2026 callee cfg.cutCalls with
                      | false => rfl
                      | true =>
                        dsimp only
                        cases cutEvalOperandsV2026 body.layouts sf.locals
                            argOps with
                        | error _ => rfl
                        | ok r =>
                          dsimp only [CutSymTreeV2026.prependObs]
                          rw [List.append_assoc]
              | unwindResume => rfl
              | unwindTerminate => rfl
              | unreachable => rfl
              | drop _ _ _ => rfl
              | tailCall _ _ => rfl
              | inlineAsm _ _ _ => rfl

/-! ### Stage B — Reborrow-Aware Value Refinement, Obligations, & Soundness -/

/-- Reborrow value refinement: `childVal` is either identical to `parentVal`
(global-allocation or wide-slice reborrow/retag, where:
- any thin `.ptr pPtr sz` MUST resolve in `mem.globals` with
  `m = .mut → alloc.mutability = .mut`; and
- any wide slice `.aggregate 0 [.ptr pPtr 8, .scalar lenSc]` MUST either
  resolve in `mem.globals` with `m = .mut → alloc.mutability = .mut`, OR
  resolve in `mem.borrows` to a non-disabled caller-owned borrow entry)
OR a fresh Tree Borrows child pointer carrying the EXACT same byte offset
(`cPtr.offsetBytes = pPtr.offsetBytes`), size (`sz`), caller-owned referent
(`targetLocal`, `targetFrameDepth`, `targetProjection`), byte range
(`rangeOffset`, `rangeLen`), liveness (`allocDead`), strict child-tag ordering
(`pPtr.tag < cPtr.tag`, `cEntry.parentTag = some pPtr.tag`), and
mutability-matched Tree Borrows permission (`ReborrowPermMatchesMutV2026`). -/
def ReborrowValueRelV2026 (m : Mutability) (mem : Memory) (nLocals : Nat)
    (parentVal childVal : Value) : Prop :=
  (childVal = parentVal ∧
    (∀ pPtr sz, parentVal = .ptr pPtr sz →
      ∃ alloc,
        lookupGlobalAlloc mem.globals pPtr.allocId = some alloc ∧
        (m = .mut → alloc.mutability = .mut)) ∧
    (∀ pPtr lenSc,
      parentVal = .aggregate 0 [.ptr pPtr 8, .scalar lenSc] →
      (∃ alloc,
        lookupGlobalAlloc mem.globals pPtr.allocId = some alloc ∧
        (m = .mut → alloc.mutability = .mut)) ∨
      (∃ e,
        lookupBorrow mem.borrows pPtr.tag = some e ∧
        e.perm ≠ .disabled ∧
        (e.targetFrameDepth ≠ 0 ∨ nLocals ≤ e.targetLocal)))) ∨
    ∃ (pPtr cPtr : ProvenancePtr) (sz : Nat) (pEntry cEntry : BorrowEntry),
      parentVal = .ptr pPtr sz ∧
      childVal = .ptr cPtr sz ∧
      cPtr.offsetBytes = pPtr.offsetBytes ∧
      pPtr.tag < cPtr.tag ∧
      lookupBorrow mem.borrows pPtr.tag = some pEntry ∧
      lookupBorrow mem.borrows cPtr.tag = some cEntry ∧
      cEntry.targetLocal = pEntry.targetLocal ∧
      cEntry.targetFrameDepth = pEntry.targetFrameDepth ∧
      cEntry.targetProjection = pEntry.targetProjection ∧
      cEntry.rangeOffset = pEntry.rangeOffset ∧
      cEntry.rangeLen = pEntry.rangeLen ∧
      cEntry.allocDead = pEntry.allocDead ∧
      cEntry.parentTag = some pPtr.tag ∧
      ReborrowPermMatchesMutV2026 m cEntry.perm ∧
      (cEntry.targetFrameDepth ≠ 0 ∨ nLocals ≤ cEntry.targetLocal)

theorem ReborrowValueRelV2026.mono {m : Mutability} {nLocals : Nat}
    {mem mem' : Memory} {parentVal childVal : Value}
    (hStep : CutMemStepV2026 nLocals mem mem')
    (hRel : ReborrowValueRelV2026 m mem nLocals parentVal childVal) :
    ReborrowValueRelV2026 m mem' nLocals parentVal childVal := by
  cases hRel with
  | inl hEq =>
    refine Or.inl ⟨hEq.1, fun pPtr sz hP => ?_, fun pPtr lenSc hAgg => ?_⟩
    · rw [hStep.globalsEq]
      exact hEq.2.1 pPtr sz hP
    · cases hEq.2.2 pPtr lenSc hAgg with
      | inl hGlob =>
        rw [hStep.globalsEq]
        exact Or.inl hGlob
      | inr hBor =>
        let ⟨e, hLk, hNeDis, hCO⟩ := hBor
        let ⟨e', hLk', hLoc, hDep, _, _, _, _, _, _, _, hNeDis'⟩ :=
          hStep.borrowsMetaPreserved pPtr.tag e hLk
        exact Or.inr ⟨e', hLk', hNeDis' hNeDis, by rw [hDep, hLoc]; exact hCO⟩
  | inr hCh =>
    let ⟨pPtr, cPtr, sz, pE, cE, hP, hC, hOff, hTagLt, hLP, hLC, hLoc, hDep,
      hProj, hROff, hRLen, hDead, hPar, hPerm, hCO⟩ := hCh
    let ⟨pE', hLP', p1, p2, p3, _, p5, p6, p7, _, _, _⟩ :=
      hStep.borrowsMetaPreserved pPtr.tag pE hLP
    let ⟨cE', hLC', c1, c2, c3, c4, c5, c6, c7, _, c9, _⟩ :=
      hStep.borrowsMetaPreserved cPtr.tag cE hLC
    exact Or.inr ⟨pPtr, cPtr, sz, pE', cE', hP, hC, hOff, hTagLt, hLP', hLC',
      by rw [c1, p1, hLoc],
      by rw [c2, p2, hDep],
      by rw [c3, p3, hProj],
      by rw [c5, p5, hROff],
      by rw [c6, p6, hRLen],
      by rw [c7, p7, hDead],
      by rw [c4, hPar],
      c9 m hPerm,
      by rw [c2, c1]; exact hCO⟩

/-- Reborrow-aware denotation relation between `CutSymValV2026` and runtime
`Value` (`@CutSymValV2026.rec`, zero `._unsafe_rec`, zero `_sparseCasesOn`).
This relation, not the computable `CutSymValV2026.eval`, is what every
soundness theorem below is stated against. -/
def CutSymValRelV2026 (args : List Value) (mem : Memory) (nLocals : Nat) :
    CutSymValV2026 → Value → Prop :=
  @CutSymValV2026.rec
    (fun _ => Value → Prop)
    (fun _ => List Value → Prop)
    (fun idx v => get? args idx = some v)
    (fun c v => v = c)
    (fun _ ih v =>
      ∃ b : Bool,
        ih (.scalar ⟨match b with | true => 1 | false => 0, 1⟩) ∧
        v = .scalar ⟨match b with | true => 0 | false => 1, 1⟩)
    (fun vIdx _ ih v =>
      ∃ vs, v = .aggregate vIdx vs ∧ ih vs)
    (fun m _ ih v =>
      ∃ parentV, ih parentV ∧ ReborrowValueRelV2026 m mem nLocals parentV v)
    (fun vs => vs = [])
    (fun _ _ ihH ihT vs =>
      ∃ vh vt, vs = vh :: vt ∧ ihH vh ∧ ihT vt)

/-- Pointwise list counterpart of `CutSymValRelV2026`. -/
def CutSymValListRelV2026 (args : List Value) (mem : Memory) (nLocals : Nat) :
    List CutSymValV2026 → List Value → Prop :=
  @CutSymValV2026.rec_1
    (fun _ => Value → Prop)
    (fun _ => List Value → Prop)
    (fun idx v => get? args idx = some v)
    (fun c v => v = c)
    (fun _ ih v =>
      ∃ b : Bool,
        ih (.scalar ⟨match b with | true => 1 | false => 0, 1⟩) ∧
        v = .scalar ⟨match b with | true => 0 | false => 1, 1⟩)
    (fun vIdx _ ih v =>
      ∃ vs, v = .aggregate vIdx vs ∧ ih vs)
    (fun m _ ih v =>
      ∃ parentV, ih parentV ∧ ReborrowValueRelV2026 m mem nLocals parentV v)
    (fun vs => vs = [])
    (fun _ _ ihH ihT vs =>
      ∃ vh vt, vs = vh :: vt ∧ ihH vh ∧ ihT vt)

theorem CutSymValRelV2026.mono {args : List Value} {nLocals : Nat}
    {mem mem' : Memory} (hStep : CutMemStepV2026 nLocals mem mem') :
    ∀ sv v,
      CutSymValRelV2026 args mem nLocals sv v →
      CutSymValRelV2026 args mem' nLocals sv v :=
  @CutSymValV2026.rec
    (fun sv => ∀ v,
      CutSymValRelV2026 args mem nLocals sv v →
      CutSymValRelV2026 args mem' nLocals sv v)
    (fun svs => ∀ vs,
      CutSymValListRelV2026 args mem nLocals svs vs →
      CutSymValListRelV2026 args mem' nLocals svs vs)
    (fun _ _ h => h)
    (fun _ _ h => h)
    (fun _ ih _ ⟨b, hb, hv⟩ => ⟨b, ih _ hb, hv⟩)
    (fun _ _ ih _ ⟨vs, hEq, hVs⟩ => ⟨vs, hEq, ih vs hVs⟩)
    (fun _ _ ih _ ⟨pV, hP, hR⟩ => ⟨pV, ih pV hP, hR.mono hStep⟩)
    (fun _ h => h)
    (fun _ _ ihH ihT _ ⟨vh, vt, hEq, hH, hT⟩ =>
      ⟨vh, vt, hEq, ihH vh hH, ihT vt hT⟩)

private theorem valBoolScalarNot?_eq_some_iff {v w : Value} :
    valBoolScalarNot? v = some w ↔
      ∃ b : Bool,
        v = .scalar ⟨match b with | true => 1 | false => 0, 1⟩ ∧
        w = .scalar ⟨match b with | true => 0 | false => 1, 1⟩ := by
  constructor
  · intro h
    cases v with
    | unit => cases h
    | ptr _ _ => cases h
    | aggregate _ _ => cases h
    | uninit => cases h
    | scalar sc =>
      cases sc with
      | mk bits sz =>
        unfold valBoolScalarNot? at h
        dsimp only at h
        cases hSz : Nat.beq sz 1 with
        | false => rw [hSz] at h; cases h
        | true =>
          rw [hSz] at h
          have hSzEq : sz = 1 := Nat.eq_of_beq_eq_true hSz
          subst hSzEq
          cases hB0 : Nat.beq bits 0 with
          | true =>
            rw [hB0] at h
            injection h with hW
            exact ⟨false, by rw [Nat.eq_of_beq_eq_true hB0], hW.symm⟩
          | false =>
            rw [hB0] at h
            cases hB1 : Nat.beq bits 1 with
            | false => rw [hB1] at h; cases h
            | true =>
              rw [hB1] at h
              injection h with hW
              exact ⟨true, by rw [Nat.eq_of_beq_eq_true hB1], hW.symm⟩
  · intro ⟨b, hv, hw⟩
    subst hv; subst hw
    cases b <;> rfl

/-- Exact agreement between computable `CutSymValV2026.eval` and the
reborrow-aware relation `CutSymValRelV2026` whenever `sv` contains no
`.reborrow` nodes (`sv.hasNoReborrow = true`). -/
theorem cutSymVal_eval_iff_rel_of_noReborrow (args : List Value)
    (mem : Memory) (nLocals : Nat) :
    ∀ (sv : CutSymValV2026),
      sv.hasNoReborrow = true →
      ∀ v : Value,
        CutSymValV2026.eval args sv = some v ↔
          CutSymValRelV2026 args mem nLocals sv v :=
  @CutSymValV2026.rec
    (fun sv => sv.hasNoReborrow = true →
      ∀ v : Value,
        CutSymValV2026.eval args sv = some v ↔
          CutSymValRelV2026 args mem nLocals sv v)
    (fun svs => cutSymValsHaveNoReborrow svs = true →
      ∀ vs : List Value,
        evalCutSymValsV2026 args svs = some vs ↔
          CutSymValListRelV2026 args mem nLocals svs vs)
    (fun idx _ v => by
      rw [CutSymValV2026.eval_arg]
      exact Iff.rfl)
    (fun c _ v => by
      rw [CutSymValV2026.eval_constVal]
      exact ⟨fun h => by injection h with hE; exact hE.symm,
             fun h => by rw [h]⟩)
    (fun x ih hNoR v => by
      rw [CutSymValV2026.eval_boolNot]
      constructor
      · intro h
        cases hEx : CutSymValV2026.eval args x with
        | none => rw [hEx] at h; cases h
        | some vx =>
          rw [hEx] at h
          let ⟨b, hVx, hV⟩ := valBoolScalarNot?_eq_some_iff.mp h
          subst hVx
          exact ⟨b, (ih hNoR _).mp hEx, hV⟩
      · intro ⟨b, hRelX, hV⟩
        rw [(ih hNoR _).mpr hRelX]
        exact valBoolScalarNot?_eq_some_iff.mpr ⟨b, rfl, hV⟩)
    (fun vIdx fs ih hNoR v => by
      rw [CutSymValV2026.eval_aggregate]
      constructor
      · intro h
        cases hEf : evalCutSymValsV2026 args fs with
        | none => rw [hEf] at h; cases h
        | some vs =>
          rw [hEf] at h
          injection h with hV
          exact ⟨vs, hV.symm, (ih hNoR vs).mp hEf⟩
      · intro ⟨vs, hV, hRelFs⟩
        rw [(ih hNoR vs).mpr hRelFs, hV])
    (fun _ _ _ hNoR _ => by cases hNoR)
    (fun _ vs => by
      rw [evalCutSymValsV2026_nil]
      exact ⟨fun h => by injection h with hE; exact hE.symm,
             fun h => by rw [h]⟩)
    (fun sv rest ihH ihT hNoR vs => by
      change Bool.and sv.hasNoReborrow (cutSymValsHaveNoReborrow rest) = true
        at hNoR
      cases hH : sv.hasNoReborrow with
      | false => rw [hH] at hNoR; cases hNoR
      | true =>
        rw [hH] at hNoR
        rw [evalCutSymValsV2026_cons]
        constructor
        · intro h
          cases hE1 : CutSymValV2026.eval args sv with
          | none => rw [hE1] at h; cases h
          | some vh =>
            rw [hE1] at h
            cases hE2 : evalCutSymValsV2026 args rest with
            | none => rw [hE2] at h; cases h
            | some vt =>
              rw [hE2] at h
              injection h with hVs
              exact ⟨vh, vt, hVs.symm, (ihH hH vh).mp hE1, (ihT hNoR vt).mp hE2⟩
        · intro ⟨vh, vt, hVs, hRelH, hRelT⟩
          rw [(ihH hH vh).mpr hRelH, (ihT hNoR vt).mpr hRelT, hVs])

/-- Symbolic-to-concrete slot refinement. -/
def CutSymSlotRelV2026 (args : List Value) (mem : Memory) (nLocals : Nat) :
    CutSymSlotV2026 → LocalSlot → Prop
  | .dead, .dead => True
  | .uninit, .uninit => True
  | .init sv, .init v => CutSymValRelV2026 args mem nLocals sv v
  | .dead, .uninit => False
  | .dead, .init _ => False
  | .uninit, .dead => False
  | .uninit, .init _ => False
  | .init _, .dead => False
  | .init _, .uninit => False

/-- Symbolic-to-concrete local-slot list refinement (`@List.rec`, zero
`._unsafe_rec`, zero `_sparseCasesOn`). -/
def CutSymSlotsRelV2026 (args : List Value) (mem : Memory) (nLocals : Nat) :
    List CutSymSlotV2026 → List LocalSlot → Prop :=
  @List.rec CutSymSlotV2026 (fun _ => List LocalSlot → Prop)
    (fun cs =>
      match cs with
      | [] => True
      | _ :: _ => False)
    (fun s _ ih cs =>
      match cs with
      | [] => False
      | c :: cs' => CutSymSlotRelV2026 args mem nLocals s c ∧ ih cs')

/-- Symbolic-to-concrete frame refinement. -/
def CutSymFrameRelV2026 (args : List Value) (mem : Memory) (nLocals : Nat)
    (sf : CutSymFrameV2026) (fr : StackFrame) : Prop :=
  fr.blockIdx = sf.blockIdx ∧
    fr.stmtIdx = sf.stmtIdx ∧
    CutSymSlotsRelV2026 args mem nLocals sf.locals fr.locals

theorem CutSymSlotsRelV2026.mono {args : List Value} {nLocals : Nat}
    {mem mem' : Memory} (hStep : CutMemStepV2026 nLocals mem mem') :
    ∀ {ss : List CutSymSlotV2026} {cs : List LocalSlot},
      CutSymSlotsRelV2026 args mem nLocals ss cs →
      CutSymSlotsRelV2026 args mem' nLocals ss cs
  | [], [], _ => trivial
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | s :: ss, c :: cs, ⟨hH, hT⟩ => by
    refine ⟨?_, CutSymSlotsRelV2026.mono hStep hT⟩
    cases s with
    | dead => cases c <;> exact hH
    | uninit => cases c <;> exact hH
    | init sv =>
      cases c with
      | dead => exact False.elim hH
      | uninit => exact False.elim hH
      | init v => exact CutSymValRelV2026.mono hStep sv v hH

theorem CutSymSlotsRelV2026.length_eq {args : List Value} {mem : Memory}
    {nLocals : Nat} :
    ∀ {ss : List CutSymSlotV2026} {cs : List LocalSlot},
      CutSymSlotsRelV2026 args mem nLocals ss cs → length cs = length ss
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: _, _ :: _, ⟨_, hT⟩ =>
    congrArg Nat.succ (CutSymSlotsRelV2026.length_eq hT)

theorem CutSymSlotsRelV2026.get?_some {args : List Value} {mem : Memory}
    {nLocals : Nat} :
    ∀ {ss : List CutSymSlotV2026} {cs : List LocalSlot} {idx : Nat}
      {s : CutSymSlotV2026},
      CutSymSlotsRelV2026 args mem nLocals ss cs →
      get? ss idx = some s →
      ∃ c, get? cs idx = some c ∧ CutSymSlotRelV2026 args mem nLocals s c
  | [], _, _, _, _, hGet => by cases hGet
  | _ :: _, [], _, _, hRel, _ => False.elim hRel
  | _ :: _, c :: _, 0, _, ⟨hH, _⟩, hGet => by
    cases hGet
    exact ⟨c, rfl, hH⟩
  | _ :: ss, _ :: cs, idx + 1, s, ⟨_, hT⟩, hGet =>
    CutSymSlotsRelV2026.get?_some (ss := ss) (cs := cs) hT hGet

theorem get?_some_lt_length {α : Type} :
    ∀ {xs : List α} {idx : Nat} {x : α},
      get? xs idx = some x → idx < length xs
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: rest, idx + 1, _, h =>
    Nat.succ_lt_succ (get?_some_lt_length (xs := rest) h)

theorem CutSymSlotsRelV2026.set?_some {args : List Value} {mem : Memory}
    {nLocals : Nat} :
    ∀ {ss ss' : List CutSymSlotV2026} {cs : List LocalSlot} {idx : Nat}
      {s : CutSymSlotV2026} {c : LocalSlot},
      CutSymSlotsRelV2026 args mem nLocals ss cs →
      cutSetSlot? ss idx s = some ss' →
      CutSymSlotRelV2026 args mem nLocals s c →
      ∃ cs', set? cs idx c = some cs' ∧
        CutSymSlotsRelV2026 args mem nLocals ss' cs'
  | [], _, _, _, _, _, _, hSet, _ => by cases hSet
  | _ :: _, _, [], _, _, _, hRel, _, _ => False.elim hRel
  | _ :: ss, ss', _ :: cs, 0, s, c, ⟨_, hT⟩, hSet, hSc => by
    cases hSet
    exact ⟨c :: cs, seqSet?_cons_zero _ c cs, ⟨hSc, hT⟩⟩
  | x :: ss, ss', y :: cs, idx + 1, s, c, ⟨hH, hT⟩, hSet, hSc => by
    rw [cutSetSlot?_cons_succ] at hSet
    cases hRec : cutSetSlot? ss idx s with
    | none => rw [hRec] at hSet; cases hSet
    | some ssRest =>
      rw [hRec] at hSet
      cases hSet
      let ⟨csRest, hSetCs, hRelRest⟩ :=
        CutSymSlotsRelV2026.set?_some hT hRec hSc
      unfold set? at hSetCs
      cases Nat.lt_or_ge idx cs.length with
      | inr hGe =>
        rw [ite_false_of (Nat.not_lt_of_ge hGe)] at hSetCs
        cases hSetCs
      | inl hLt =>
        rw [ite_true_of hLt] at hSetCs
        injection hSetCs with hEq
        subst hEq
        refine ⟨y :: cs.set idx c, ?_, ⟨hH, hRelRest⟩⟩
        unfold set?
        dsimp only [List.length]
        rw [ite_true_of (Nat.succ_lt_succ hLt)]
        rfl

private theorem initCutSymLocalsAuxV2026_rel_pos (mem : Memory)
    (nLocals : Nat) :
    ∀ (idx m : Nat) (decls : List LocalDecl) (args : List Value)
      (allArgs : List Value),
      (∀ k v, get? args k = some v → get? allArgs (idx + k) = some v) →
      CutSymSlotsRelV2026 allArgs mem nLocals
        (initCutSymLocalsAuxV2026 (idx + 1) (length args) decls)
        (initLocalsAux (m + 1) decls args)
  | _, _, [], _, _, _ => trivial
  | idx, m, _ :: decls, [], allArgs, _ => by
    refine ⟨trivial, ?_⟩
    exact initCutSymLocalsAuxV2026_rel_pos mem nLocals (idx + 1) m decls []
      allArgs (fun _ _ h => by cases h)
  | idx, m, _ :: decls, a :: restArgs, allArgs, hShift => by
    have hHead : get? allArgs idx = some a := by
      have h0 := hShift 0 a rfl
      rw [Nat.add_zero] at h0
      exact h0
    refine ⟨hHead, ?_⟩
    exact initCutSymLocalsAuxV2026_rel_pos mem nLocals (idx + 1) m decls
      restArgs allArgs (fun k v hk => by
        have h1 := hShift (k + 1) v hk
        have hIdx : idx + (k + 1) = idx + 1 + k := by
          rw [Nat.add_comm k 1, ← Nat.add_assoc]
        rw [hIdx] at h1
        exact h1)

/-- `initCutSymLocalsAuxV2026` refines `initLocalsAux` whenever `args` has
exactly `body.argCount` elements. -/
theorem initCutSymLocalsAuxV2026_rel (mem : Memory) (nLocals : Nat)
    (decls : List LocalDecl) (args : List Value) :
    CutSymSlotsRelV2026 args mem nLocals
      (initCutSymLocalsAuxV2026 0 (length args) decls)
      (initLocalsAux 0 decls args) := by
  cases decls with
  | nil => trivial
  | cons _ rest =>
    refine ⟨trivial, ?_⟩
    exact initCutSymLocalsAuxV2026_rel_pos mem nLocals 0 0 rest args args
      (fun k v hk => by rw [Nat.zero_add]; exact hk)

theorem initCutSymFrameV2026_rel {body : CapturedMir} {args : List Value}
    {mem : Memory} (hArgLen : length args = body.argCount) :
    CutSymFrameRelV2026 args mem (length (initCutSymFrameV2026 body).locals)
      (initCutSymFrameV2026 body)
      { blockIdx := 0
        stmtIdx := 0
        locals := initLocalsAux 0 body.localDecls args } := by
  refine ⟨rfl, rfl, ?_⟩
  dsimp only [initCutSymFrameV2026]
  rw [← hArgLen]
  exact initCutSymLocalsAuxV2026_rel mem _ body.localDecls args

theorem initCutSymLocalsAuxV2026_length :
    ∀ (idx rem : Nat) (decls : List LocalDecl),
      length (initCutSymLocalsAuxV2026 idx rem decls) = length decls
  | _, _, [] => rfl
  | 0, rem, _ :: decls =>
    congrArg Nat.succ (initCutSymLocalsAuxV2026_length 1 rem decls)
  | idx + 1, 0, _ :: decls =>
    congrArg Nat.succ (initCutSymLocalsAuxV2026_length (idx + 2) 0 decls)
  | idx + 1, rem + 1, _ :: decls =>
    congrArg Nat.succ (initCutSymLocalsAuxV2026_length (idx + 2) rem decls)

theorem initCutSymFrameV2026_locals_length (body : CapturedMir) :
    length (initCutSymFrameV2026 body).locals = length body.localDecls :=
  initCutSymLocalsAuxV2026_length 0 body.argCount body.localDecls

/-- Continuation-passing obligation discharge over `List CutSymObligationV2026`:
threads `Memory` through `.reborrowValid` and `.retagValid` steps without
losing precision on chained reborrows/retags, while reducing to plain
conjunction for memory-preserving obligations (`@List.rec`, zero
`._unsafe_rec`). -/
def cutObsHoldV2026 (body : CapturedMir) (args : List Value) (nLocals : Nat) :
    List CutSymObligationV2026 → Memory → (Memory → Prop) → Prop :=
  @List.rec CutSymObligationV2026 (fun _ => Memory → (Memory → Prop) → Prop)
    (fun mem k => k mem)
    (fun ob _ ih mem k =>
      match ob with
      | .nonUninit sv =>
        (∀ v, CutSymValRelV2026 args mem nLocals sv v →
          valueContainsUninit v = false) ∧ ih mem k
      | .validLoaded op sv =>
        (∀ v, CutSymValRelV2026 args mem nLocals sv v →
          validateLoadedValue body.layouts body.localDecls op v = true) ∧
          ih mem k
      | .isBoolScalar sv =>
        (∀ v, CutSymValRelV2026 args mem nLocals sv v →
          ∃ b : Bool,
            v = .scalar ⟨match b with | true => 1 | false => 0, 1⟩) ∧
          ih mem k
      | .isScalar sv =>
        (∀ v, CutSymValRelV2026 args mem nLocals sv v → ∃ sc, v = .scalar sc) ∧
          ih mem k
      | .reborrowValid borrowKind srcLid sv =>
        ∀ (locals : List LocalSlot) (v : Value),
          length locals = nLocals →
          get? locals srcLid = some (.init v) →
          CutSymValRelV2026 args mem nLocals sv v →
          ∃ childV mem',
            evalRvalue locals
                (.ref borrowKind { local_ := srcLid, projection := [.deref] })
                mem body.localDecls body.layouts = .ok childV locals mem' ∧
            CutMemStepV2026 nLocals mem mem' ∧
            ReborrowValueRelV2026 (borrowKindToMutV2026 borrowKind) mem' nLocals
              v childV ∧
            ih mem' k
      | .retagValid kind lid sv =>
        ∀ (s : MachineState) (v : Value),
          s.memory = mem →
          length s.frame.locals = nLocals →
          get? s.frame.locals lid = some (.init v) →
          CutSymValRelV2026 args mem nLocals sv v →
          ∃ v' locals' mem',
            evalStmt s
                { kind := .retag kind { local_ := lid, projection := [] }
                  span := "" }
                body.localDecls body.layouts =
              MirStepNode.step (advanceStmt s locals' mem') ∧
            set? s.frame.locals lid (.init v') = some locals' ∧
            CutMemStepV2026 nLocals mem mem' ∧
            (match localRefMutV2026 body.localDecls lid with
             | some m => ReborrowValueRelV2026 m mem' nLocals v v'
             | none => v' = v) ∧
            ih mem' k
      | .assertMatch sv expected =>
        (∀ v, CutSymValRelV2026 args mem nLocals sv v →
          ∃ sc, v = .scalar sc ∧
            Nat.beq sc.bits (match expected with | true => 1 | false => 0) =
              true) ∧
          ih mem k)

theorem cutObsHoldV2026_mono {body : CapturedMir} {args : List Value}
    {nLocals : Nat} {k₁ k₂ : Memory → Prop} (hImp : ∀ m, k₁ m → k₂ m) :
    ∀ {obs : List CutSymObligationV2026} {mem : Memory},
      cutObsHoldV2026 body args nLocals obs mem k₁ →
      cutObsHoldV2026 body args nLocals obs mem k₂
  | [], _, h => hImp _ h
  | .nonUninit _ :: rest, _, ⟨h1, h2⟩ =>
    ⟨h1, cutObsHoldV2026_mono hImp (obs := rest) h2⟩
  | .validLoaded _ _ :: rest, _, ⟨h1, h2⟩ =>
    ⟨h1, cutObsHoldV2026_mono hImp (obs := rest) h2⟩
  | .isBoolScalar _ :: rest, _, ⟨h1, h2⟩ =>
    ⟨h1, cutObsHoldV2026_mono hImp (obs := rest) h2⟩
  | .isScalar _ :: rest, _, ⟨h1, h2⟩ =>
    ⟨h1, cutObsHoldV2026_mono hImp (obs := rest) h2⟩
  | .reborrowValid _ _ _ :: rest, _, h =>
    fun locals v hLen hGet hRel => by
      let ⟨cV, m', hEv, hSt, hRb, hRest⟩ := h locals v hLen hGet hRel
      exact ⟨cV, m', hEv, hSt, hRb, cutObsHoldV2026_mono hImp (obs := rest) hRest⟩
  | .retagValid _ _ _ :: rest, _, h =>
    fun s v hM hLen hGet hRel => by
      let ⟨v', ls', m', hEv, hSet, hSt, hRb, hRest⟩ := h s v hM hLen hGet hRel
      exact ⟨v', ls', m', hEv, hSet, hSt, hRb,
        cutObsHoldV2026_mono hImp (obs := rest) hRest⟩
  | .assertMatch _ _ :: rest, _, ⟨h1, h2⟩ =>
    ⟨h1, cutObsHoldV2026_mono hImp (obs := rest) h2⟩

theorem cutObsHoldV2026_append {body : CapturedMir} {args : List Value}
    {nLocals : Nat} :
    ∀ {xs ys : List CutSymObligationV2026} {mem : Memory} {k : Memory → Prop},
      cutObsHoldV2026 body args nLocals (xs ++ ys) mem k ↔
        cutObsHoldV2026 body args nLocals xs mem
          (fun m' => cutObsHoldV2026 body args nLocals ys m' k)
  | [], _, _, _ => Iff.rfl
  | .nonUninit _ :: rest, ys, mem, k => by
    have ih := cutObsHoldV2026_append (body := body) (args := args)
      (nLocals := nLocals) (xs := rest) (ys := ys) (mem := mem) (k := k)
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.mpr h2⟩⟩
  | .validLoaded _ _ :: rest, ys, mem, k => by
    have ih := cutObsHoldV2026_append (body := body) (args := args)
      (nLocals := nLocals) (xs := rest) (ys := ys) (mem := mem) (k := k)
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.mpr h2⟩⟩
  | .isBoolScalar _ :: rest, ys, mem, k => by
    have ih := cutObsHoldV2026_append (body := body) (args := args)
      (nLocals := nLocals) (xs := rest) (ys := ys) (mem := mem) (k := k)
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.mpr h2⟩⟩
  | .isScalar _ :: rest, ys, mem, k => by
    have ih := cutObsHoldV2026_append (body := body) (args := args)
      (nLocals := nLocals) (xs := rest) (ys := ys) (mem := mem) (k := k)
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.mpr h2⟩⟩
  | .reborrowValid _ _ _ :: rest, ys, _, k =>
    ⟨fun h locals v hLen hGet hRel => by
      let ⟨cV, m', hEv, hSt, hRb, hRest⟩ := h locals v hLen hGet hRel
      exact ⟨cV, m', hEv, hSt, hRb,
        (cutObsHoldV2026_append (xs := rest) (ys := ys)).mp hRest⟩,
     fun h locals v hLen hGet hRel => by
      let ⟨cV, m', hEv, hSt, hRb, hRest⟩ := h locals v hLen hGet hRel
      exact ⟨cV, m', hEv, hSt, hRb,
        (cutObsHoldV2026_append (xs := rest) (ys := ys)).mpr hRest⟩⟩
  | .retagValid _ _ _ :: rest, ys, _, k =>
    ⟨fun h s v hM hLen hGet hRel => by
      let ⟨v', ls', m', hEv, hSet, hSt, hRb, hRest⟩ := h s v hM hLen hGet hRel
      exact ⟨v', ls', m', hEv, hSet, hSt, hRb,
        (cutObsHoldV2026_append (xs := rest) (ys := ys)).mp hRest⟩,
     fun h s v hM hLen hGet hRel => by
      let ⟨v', ls', m', hEv, hSet, hSt, hRb, hRest⟩ := h s v hM hLen hGet hRel
      exact ⟨v', ls', m', hEv, hSet, hSt, hRb,
        (cutObsHoldV2026_append (xs := rest) (ys := ys)).mpr hRest⟩⟩
  | .assertMatch _ _ :: rest, ys, mem, k => by
    have ih := cutObsHoldV2026_append (body := body) (args := args)
      (nLocals := nLocals) (xs := rest) (ys := ys) (mem := mem) (k := k)
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.mpr h2⟩⟩

/-- First-match branch obligation predicate for `.splitSwitch` matching
`lookupSwitchTarget`. -/
def CutSymTreeHoldsV2026 (body : CapturedMir) (args : List Value)
    (nLocals : Nat) (post : MirOutcome → Prop)
    (onCutBlock : BasicBlockIdx → StackFrame → Memory → Prop)
    (onCutCall :
      DefPath → List Value → Local → BasicBlockIdx → StackFrame → Memory → Prop) :
    CutSymTreeV2026 → Memory → Prop :=
  @CutSymTreeV2026.rec
    (fun _ => Memory → Prop)
    (fun _ => Nat → Memory → (Memory → Prop) → Prop)
    (fun _ => Nat → Memory → Prop)
    -- .ret
    (fun retSv obs mem =>
      cutObsHoldV2026 body args nLocals obs mem (fun memEnd =>
        ∀ retVal,
          CutSymValRelV2026 args memEnd nLocals retSv retVal →
          valueContainsUninit retVal = false ∧ post (.normal (retVal, memEnd))))
    -- .splitBool
    (fun discrSv obs _ _ ihF ihT mem =>
      cutObsHoldV2026 body args nLocals obs mem (fun memEnd =>
        ∀ v,
          CutSymValRelV2026 args memEnd nLocals discrSv v →
          ∃ sc, v = .scalar sc ∧
            ((sc.bits = 0 ∧ ihF memEnd) ∨ (sc.bits = 1 ∧ ihT memEnd))))
    -- .splitSwitch
    (fun discrSv _ obs _ _ ihAlts ihOth mem =>
      cutObsHoldV2026 body args nLocals obs mem (fun memEnd =>
        ∀ v sc,
          CutSymValRelV2026 args memEnd nLocals discrSv v →
          v = .scalar sc →
          ihAlts sc.bits memEnd ihOth))
    -- .assertGuard
    (fun _ _ obs _ ihCont mem =>
      cutObsHoldV2026 body args nLocals obs mem ihCont)
    -- .cutBlock
    (fun bb sf obs mem =>
      cutObsHoldV2026 body args nLocals obs mem (fun memEnd =>
        ∀ fr,
          CutSymFrameRelV2026 args memEnd nLocals sf fr →
          onCutBlock bb fr memEnd))
    -- .cutCall
    (fun callee argSvs dst tgt sf obs mem =>
      cutObsHoldV2026 body args nLocals obs mem (fun memEnd =>
        ∀ argVals fr,
          CutSymValListRelV2026 args memEnd nLocals argSvs argVals →
          CutSymFrameRelV2026 args memEnd nLocals sf fr →
          onCutCall callee argVals dst tgt fr memEnd))
    -- alts nil
    (fun _ mem ihOth => ihOth mem)
    -- alts cons
    (fun head _ ihHead ihTail bits mem ihOth =>
      (bits = head.1 → ihHead bits mem) ∧
      (bits ≠ head.1 → ihTail bits mem ihOth))
    -- pair
    (fun _ _ ihT _ mem => ihT mem)

/-- List counterpart of `CutSymTreeHoldsV2026` for `.splitSwitch` branches. -/
def CutSymSwitchAltsHoldV2026 (body : CapturedMir) (args : List Value)
    (nLocals : Nat) (post : MirOutcome → Prop)
    (onCutBlock : BasicBlockIdx → StackFrame → Memory → Prop)
    (onCutCall :
      DefPath → List Value → Local → BasicBlockIdx → StackFrame → Memory → Prop) :
    List (Nat × CutSymTreeV2026) → Nat → Memory → (Memory → Prop) → Prop :=
  @CutSymTreeV2026.rec_1
    (fun _ => Memory → Prop)
    (fun _ => Nat → Memory → (Memory → Prop) → Prop)
    (fun _ => Nat → Memory → Prop)
    (fun retSv obs mem =>
      cutObsHoldV2026 body args nLocals obs mem (fun memEnd =>
        ∀ retVal,
          CutSymValRelV2026 args memEnd nLocals retSv retVal →
          valueContainsUninit retVal = false ∧ post (.normal (retVal, memEnd))))
    (fun discrSv obs _ _ ihF ihT mem =>
      cutObsHoldV2026 body args nLocals obs mem (fun memEnd =>
        ∀ v,
          CutSymValRelV2026 args memEnd nLocals discrSv v →
          ∃ sc, v = .scalar sc ∧
            ((sc.bits = 0 ∧ ihF memEnd) ∨ (sc.bits = 1 ∧ ihT memEnd))))
    (fun discrSv _ obs _ _ ihAlts ihOth mem =>
      cutObsHoldV2026 body args nLocals obs mem (fun memEnd =>
        ∀ v sc,
          CutSymValRelV2026 args memEnd nLocals discrSv v →
          v = .scalar sc →
          ihAlts sc.bits memEnd ihOth))
    (fun _ _ obs _ ihCont mem =>
      cutObsHoldV2026 body args nLocals obs mem ihCont)
    (fun bb sf obs mem =>
      cutObsHoldV2026 body args nLocals obs mem (fun memEnd =>
        ∀ fr,
          CutSymFrameRelV2026 args memEnd nLocals sf fr →
          onCutBlock bb fr memEnd))
    (fun callee argSvs dst tgt sf obs mem =>
      cutObsHoldV2026 body args nLocals obs mem (fun memEnd =>
        ∀ argVals fr,
          CutSymValListRelV2026 args memEnd nLocals argSvs argVals →
          CutSymFrameRelV2026 args memEnd nLocals sf fr →
          onCutCall callee argVals dst tgt fr memEnd))
    (fun _ mem ihOth => ihOth mem)
    (fun head _ ihHead ihTail bits mem ihOth =>
      (bits = head.1 → ihHead bits mem) ∧
      (bits ≠ head.1 → ihTail bits mem ihOth))
    (fun _ _ ihT _ mem => ihT mem)

theorem cutSymTreeHoldsV2026_prependObs {body : CapturedMir} {args : List Value}
    {nLocals : Nat} {post : MirOutcome → Prop}
    {onCutBlock : BasicBlockIdx → StackFrame → Memory → Prop}
    {onCutCall :
      DefPath → List Value → Local → BasicBlockIdx → StackFrame → Memory → Prop}
    {pre : List CutSymObligationV2026} {tr : CutSymTreeV2026} {mem : Memory} :
    CutSymTreeHoldsV2026 body args nLocals post onCutBlock onCutCall
        (tr.prependObs pre) mem ↔
      cutObsHoldV2026 body args nLocals pre mem (fun mem' =>
        CutSymTreeHoldsV2026 body args nLocals post onCutBlock onCutCall
          tr mem') := by
  cases tr with
  | ret _ _ => exact cutObsHoldV2026_append
  | splitBool _ _ _ _ => exact cutObsHoldV2026_append
  | splitSwitch _ _ _ _ _ => exact cutObsHoldV2026_append
  | assertGuard _ _ _ _ => exact cutObsHoldV2026_append
  | cutBlock _ _ _ => exact cutObsHoldV2026_append
  | cutCall _ _ _ _ _ _ => exact cutObsHoldV2026_append

/-! ### Stage B Step-Soundness Lemmas -/

private theorem cutEvalPureConstV2026_sound {layouts : LayoutTable}
    {c : ConstOperand} {v : Value} (globals : List CapturedAllocation)
    (h : cutEvalPureConstV2026 layouts c = some v) :
    evalOperand locals (.constant c) borrows globals layouts callerLocals
      localDecls callStack = .ok v locals := by
  unfold cutEvalPureConstV2026 at h
  cases hV : c.val with
  | indirect _ _ => rw [hV] at h; cases h
  | unevaluated _ => rw [hV] at h; cases h
  | zeroSized =>
    rw [hV] at h; cases h
    unfold evalOperand
    dsimp only
    rw [hV]; rfl
  | scalar cs =>
    cases cs with
    | int s =>
      rw [hV] at h; cases h
      unfold evalOperand
      dsimp only
      rw [hV]; rfl
    | ptr p sz =>
      rw [hV] at h; cases h
      unfold evalOperand
      dsimp only
      rw [hV]; rfl
  | slice cs lenMeta =>
    cases cs with
    | ptr p sz =>
      rw [hV] at h; cases h
      unfold evalOperand
      dsimp only
      rw [hV]; rfl
    | int s =>
      rw [hV] at h; cases h
      unfold evalOperand
      dsimp only
      rw [hV]; rfl

private theorem cutEvalOperandV2026_sound {body : CapturedMir}
    {args : List Value} {mem : Memory} {nLocals : Nat}
    {slots slots₁ : List CutSymSlotV2026} {ls : List LocalSlot}
    {op : Operand} {sv : CutSymValV2026} {obs : List CutSymObligationV2026}
    {k : Memory → Prop} (decls : List LocalDecl)
    (hRel : CutSymSlotsRelV2026 args mem nLocals slots ls)
    (hOp : cutEvalOperandV2026 body.layouts slots op = .ok (sv, slots₁, obs))
    (hObs : cutObsHoldV2026 body args nLocals obs mem k) :
    ∃ v ls₁,
      CutSymValRelV2026 args mem nLocals sv v ∧
      CutSymSlotsRelV2026 args mem nLocals slots₁ ls₁ ∧
      evalOperand ls op mem.borrows mem.globals body.layouts mem.callerLocals
        decls mem.callStack = .ok v ls₁ ∧
      k mem := by
  cases op with
  | constant c =>
    unfold cutEvalOperandV2026 at hOp
    dsimp only at hOp
    cases hC : cutEvalPureConstV2026 body.layouts c with
    | none => rw [hC] at hOp; cases hOp
    | some v =>
      rw [hC] at hOp; cases hOp
      exact ⟨v, ls, rfl, hRel, cutEvalPureConstV2026_sound mem.globals hC, hObs⟩
  | copy p =>
    cases p with
    | mk lid proj =>
      cases proj with
      | cons _ _ => cases hOp
      | nil =>
        unfold cutEvalOperandV2026 at hOp
        dsimp only at hOp
        cases hGet : get? slots lid with
        | none => rw [hGet] at hOp; cases hOp
        | some sl =>
          rw [hGet] at hOp
          cases sl with
          | dead => cases hOp
          | uninit => cases hOp
          | init sv0 =>
            cases hOp
            let ⟨c, hCGet, hCRel⟩ := CutSymSlotsRelV2026.get?_some hRel hGet
            cases c with
            | dead => exact False.elim hCRel
            | uninit => exact False.elim hCRel
            | init v =>
              let ⟨hNonU, hK⟩ := hObs
              have hNoU : valueContainsUninit v = false := hNonU v hCRel
              refine ⟨v, ls, hCRel, hRel, ?_, hK⟩
              unfold evalOperand
              dsimp only
              rw [hCGet]
              dsimp only [readProjectedValue]
              rw [hNoU]
  | move p =>
    cases p with
    | mk lid proj =>
      cases proj with
      | cons _ _ => cases hOp
      | nil =>
        unfold cutEvalOperandV2026 at hOp
        dsimp only at hOp
        cases hGet : get? slots lid with
        | none => rw [hGet] at hOp; cases hOp
        | some sl =>
          rw [hGet] at hOp
          cases sl with
          | dead => cases hOp
          | uninit => cases hOp
          | init sv0 =>
            cases hSet : cutSetSlot? slots lid .uninit with
            | none => rw [hSet] at hOp; cases hOp
            | some slots1 =>
              rw [hSet] at hOp
              cases hOp
              let ⟨c, hCGet, hCRel⟩ := CutSymSlotsRelV2026.get?_some hRel hGet
              cases c with
              | dead => exact False.elim hCRel
              | uninit => exact False.elim hCRel
              | init v =>
                let ⟨hNonU, hK⟩ := hObs
                have hNoU : valueContainsUninit v = false := hNonU v hCRel
                let ⟨ls₁, hSetLs, hRel₁⟩ :=
                  CutSymSlotsRelV2026.set?_some hRel hSet (c := .uninit) trivial
                refine ⟨v, ls₁, hCRel, hRel₁, ?_, hK⟩
                unfold evalOperand
                dsimp only
                rw [hCGet]
                dsimp only [readProjectedValue]
                rw [hNoU]
                dsimp only
                rw [hSetLs]

private theorem cutEvalOperandV2026_not_opaqueCastMove {layouts : LayoutTable}
    {slots slots₁ : List CutSymSlotV2026} {op : Operand} {sv : CutSymValV2026}
    {obs : List CutSymObligationV2026}
    (hOp : cutEvalOperandV2026 layouts slots op = .ok (sv, slots₁, obs)) :
    operandIsLeadingOpaqueCastMove op = false := by
  cases op with
  | constant _ => rfl
  | copy _ => rfl
  | move p =>
    cases p with
    | mk _ proj =>
      cases proj with
      | nil => rfl
      | cons _ _ => cases hOp

private theorem cutEvalOperandV2026_sound_bodyCast {body : CapturedMir}
    {args : List Value} {mem : Memory} {nLocals : Nat}
    {slots slots₁ : List CutSymSlotV2026} {ls : List LocalSlot}
    {op : Operand} {sv : CutSymValV2026} {obs : List CutSymObligationV2026}
    {k : Memory → Prop}
    (hRel : CutSymSlotsRelV2026 args mem nLocals slots ls)
    (hOp : cutEvalOperandV2026 body.layouts slots op = .ok (sv, slots₁, obs))
    (hObs : cutObsHoldV2026 body args nLocals obs mem k) :
    ∃ v ls₁,
      CutSymValRelV2026 args mem nLocals sv v ∧
      CutSymSlotsRelV2026 args mem nLocals slots₁ ls₁ ∧
      evalOperandWithBodyCast ls op mem.borrows mem.globals body.layouts
        mem.callerLocals body.localDecls mem.callStack = .ok v ls₁ ∧
      k mem := by
  let ⟨v, ls₁, hVal, hRel₁, hEval, hK⟩ :=
    cutEvalOperandV2026_sound (decls := .nil) hRel hOp hObs
  refine ⟨v, ls₁, hVal, hRel₁, ?_, hK⟩
  unfold evalOperandWithBodyCast
  rw [cutEvalOperandV2026_not_opaqueCastMove hOp]
  exact hEval

private theorem cutEvalOperandsV2026_sound {body : CapturedMir}
    {args : List Value} {mem : Memory} {nLocals : Nat} :
    ∀ {slots slots₁ : List CutSymSlotV2026} {ls : List LocalSlot}
      {ops : List Operand} {svs : List CutSymValV2026}
      {obs : List CutSymObligationV2026} {k : Memory → Prop},
      CutSymSlotsRelV2026 args mem nLocals slots ls →
      cutEvalOperandsV2026 body.layouts slots ops = .ok (svs, slots₁, obs) →
      cutObsHoldV2026 body args nLocals obs mem k →
      ∃ vals ls₁,
        CutSymValListRelV2026 args mem nLocals svs vals ∧
        CutSymSlotsRelV2026 args mem nLocals slots₁ ls₁ ∧
        evalOperands ls ops mem.borrows mem.globals body.layouts
          mem.callerLocals body.localDecls mem.callStack = .ok vals ls₁ ∧
        k mem
  | slots, slots₁, ls, [], svs, obs, k, hRel, hOps, hObs => by
    cases hOps
    exact ⟨[], ls, rfl, hRel, rfl, hObs⟩
  | slots, slots₁, ls, op :: rest, svs, obs, k, hRel, hOps, hObs => by
    rw [cutEvalOperandsV2026_cons] at hOps
    cases h1 : cutEvalOperandV2026 body.layouts slots op with
    | error _ => rw [h1] at hOps; cases hOps
    | ok r1 =>
      let (sv, sMid, obs1) := r1
      rw [h1] at hOps
      dsimp only at hOps
      cases h2 : cutEvalOperandsV2026 body.layouts sMid rest with
      | error _ => rw [h2] at hOps; cases hOps
      | ok r2 =>
        let (svRest, sEnd, obs2) := r2
        rw [h2] at hOps
        cases hOps
        have hSplit := (cutObsHoldV2026_append (xs := obs1) (ys := obs2)).mp hObs
        let ⟨v, lsMid, hVRel, hRelMid, hEv1, hObs2⟩ :=
          cutEvalOperandV2026_sound (decls := body.localDecls) hRel h1 hSplit
        let ⟨vs, lsEnd, hVsRel, hRelEnd, hEv2, hK⟩ :=
          cutEvalOperandsV2026_sound hRelMid h2 hObs2
        refine ⟨v :: vs, lsEnd, ⟨v, vs, rfl, hVRel, hVsRel⟩, hRelEnd, ?_, hK⟩
        unfold evalOperands
        rw [hEv1]
        dsimp only
        rw [hEv2]

private theorem cutEvalRvalueV2026_sound {body : CapturedMir}
    {args : List Value} {mem : Memory} {nLocals : Nat}
    {slots slots₁ : List CutSymSlotV2026} {ls : List LocalSlot}
    {rv : Rvalue} {sv : CutSymValV2026} {obs : List CutSymObligationV2026}
    {k : Memory → Prop}
    (hInv : CutRunMemInvV2026 body nLocals mem)
    (hLen : length ls = nLocals)
    (hRel : CutSymSlotsRelV2026 args mem nLocals slots ls)
    (hRv : cutEvalRvalueV2026 body slots rv = .ok (sv, slots₁, obs))
    (hObs : cutObsHoldV2026 body args nLocals obs mem k) :
    ∃ v ls₁ mem',
      CutMemStepV2026 nLocals mem mem' ∧
      CutSymValRelV2026 args mem' nLocals sv v ∧
      CutSymSlotsRelV2026 args mem' nLocals slots₁ ls₁ ∧
      evalRvalue ls rv mem body.localDecls body.layouts = .ok v ls₁ mem' ∧
      k mem' := by
  cases rv with
  | use op =>
    unfold cutEvalRvalueV2026 at hRv
    dsimp only at hRv
    cases hOp : cutEvalOperandV2026 body.layouts slots op with
    | error _ => rw [hOp] at hRv; cases hRv
    | ok r =>
      cases r with
      | mk sv0 r2 =>
        cases r2 with
        | mk s1 opObs =>
          rw [hOp] at hRv
          cases hRv
          have hSplit :=
            (cutObsHoldV2026_append (xs := opObs) (ys := [.validLoaded op sv])).mp
              hObs
          let ⟨v, ls₁, hVRel, hRel₁, hEvOp, hRest⟩ :=
            cutEvalOperandV2026_sound (decls := body.localDecls) hRel hOp hSplit
          let ⟨hValLoad, hK⟩ := hRest
          have hValOk := hValLoad v hVRel
          have hNoDeref :
              evalRvalue ls (.use op) mem body.localDecls body.layouts =
                .ok v ls₁ mem := by
            unfold evalRvalue
            dsimp only
            rw [hEvOp]
            dsimp only
            rw [hValOk]
            cases op with
            | constant _ => rfl
            | copy p =>
              cases p with
              | mk _ proj =>
                cases proj with
                | nil => rfl
                | cons _ _ => cases hOp
            | move p =>
              cases p with
              | mk _ proj =>
                cases proj with
                | nil => rfl
                | cons _ _ => cases hOp
          exact ⟨v, ls₁, mem, CutMemStepV2026.refl hInv, hVRel, hRel₁, hNoDeref, hK⟩
  | ref borrowKind p =>
    unfold cutEvalRvalueV2026 at hRv
    dsimp only at hRv
    cases hDeref : isSingleDerefProjV2026 p.projection with
    | false => rw [hDeref] at hRv; cases hRv
    | true =>
      rw [hDeref] at hRv
      dsimp only at hRv
      have hProjEq : p.projection = [.deref] := by
        cases hP : p.projection with
        | nil => rw [hP] at hDeref; cases hDeref
        | cons e rest =>
          rw [hP] at hDeref
          cases rest with
          | cons _ _ => cases hDeref
          | nil =>
            cases e with
            | deref => rfl
            | field _ _ | index _ | constantIndex _ _ _ | subslice _ _ _
            | downcast _ _ | opaqueCast _ | unwrapUnsafeBinder _ =>
              cases hDeref
      have hPlaceEq : p = { local_ := p.local_, projection := [.deref] } := by
        cases p with
        | mk loc proj =>
          dsimp only at hProjEq
          subst hProjEq
          rfl
      cases hGet : get? slots p.local_ with
      | none => rw [hGet] at hRv; cases hRv
      | some sl =>
        rw [hGet] at hRv
        cases sl with
        | dead => cases hRv
        | uninit => cases hRv
        | init sv0 =>
          cases hRv
          let ⟨c, hCGet, hCRel⟩ := CutSymSlotsRelV2026.get?_some hRel hGet
          cases c with
          | dead => exact False.elim hCRel
          | uninit => exact False.elim hCRel
          | init v =>
            let ⟨childV, mem', hEv, hStep, hRb, hK⟩ :=
              hObs ls v hLen hCGet hCRel
            refine ⟨childV, ls, mem', hStep,
              ⟨v, CutSymValRelV2026.mono hStep sv0 v hCRel, hRb⟩,
              CutSymSlotsRelV2026.mono hStep hRel, ?_, hK⟩
            rw [hPlaceEq]
            exact hEv
  | unaryOp uop op =>
    unfold cutEvalRvalueV2026 at hRv
    dsimp only at hRv
    cases uop with
    | neg | ptrMetadata => cases hRv
    | not =>
      dsimp only at hRv
      cases hBool : isBoolOperandV2026 body.localDecls body.layouts op with
      | false => rw [hBool] at hRv; cases hRv
      | true =>
        rw [hBool] at hRv
        dsimp only at hRv
        cases hOp : cutEvalOperandV2026 body.layouts slots op with
        | error _ => rw [hOp] at hRv; cases hRv
        | ok r =>
          cases r with
          | mk sv0 r2 =>
            cases r2 with
            | mk s1 opObs =>
              rw [hOp] at hRv
              cases hRv
              have hSplit :=
                (cutObsHoldV2026_append (xs := opObs) (ys := [.isBoolScalar sv0])).mp
                  hObs
              let ⟨v, ls₁, hVRel, hRel₁, hEvOp, hRest⟩ :=
                cutEvalOperandV2026_sound (decls := body.localDecls) hRel hOp hSplit
              let ⟨hIsBool, hK⟩ := hRest
              let ⟨b, hVEq⟩ := hIsBool v hVRel
              have hOpTy :
                  ∃ ty, operandTy body.localDecls body.layouts op = some ty ∧
                    ty.kind = .bool := by
                unfold isBoolOperandV2026 at hBool
                cases hT : operandTy body.localDecls body.layouts op with
                | none => rw [hT] at hBool; cases hBool
                | some ty =>
                  rw [hT] at hBool
                  dsimp only at hBool
                  cases hKnd : ty.kind with
                  | bool => exact ⟨ty, rfl, hKnd⟩
                  | param _ _ | alias _ _ | char | int _ | uint _ | float _ | never
                  | str | tuple _ | array _ _ | slice _ | ref _ _ | rawPtr _ _
                  | adt _ _ | fnDef _ _ | fnPtr _ _ _ _ | closure _ _ | dynamic _
                  | foreign _ | other _ =>
                    rw [hKnd] at hBool; cases hBool
              let ⟨ty, hTyEq, hKindBool⟩ := hOpTy
              subst hVEq
              cases b with
              | true =>
                refine ⟨.scalar ⟨0, 1⟩, ls₁, mem,
                  CutMemStepV2026.refl hInv, ⟨true, hVRel, rfl⟩, hRel₁, ?_, hK⟩
                unfold evalRvalue
                dsimp only
                rw [hEvOp]
                dsimp only
                unfold evalUnaryNot
                rw [hTyEq]
                dsimp only
                rw [hKindBool]
              | false =>
                refine ⟨.scalar ⟨1, 1⟩, ls₁, mem,
                  CutMemStepV2026.refl hInv, ⟨false, hVRel, rfl⟩, hRel₁, ?_, hK⟩
                unfold evalRvalue
                dsimp only
                rw [hEvOp]
                dsimp only
                unfold evalUnaryNot
                rw [hTyEq]
                dsimp only
                rw [hKindBool]
  | aggregate kind ops =>
    unfold cutEvalRvalueV2026 at hRv
    dsimp only at hRv
    cases kind with
    | tuple =>
      dsimp only at hRv
      cases hOps : cutEvalOperandsV2026 body.layouts slots ops with
      | error _ => rw [hOps] at hRv; cases hRv
      | ok r =>
        rw [hOps] at hRv; cases hRv
        let ⟨vals, ls₁, hVsRel, hRel₁, hEvOps, hK⟩ :=
          cutEvalOperandsV2026_sound hRel hOps hObs
        refine ⟨.aggregate 0 vals, ls₁, mem, CutMemStepV2026.refl hInv,
          ⟨vals, rfl, hVsRel⟩, hRel₁, ?_, hK⟩
        unfold evalRvalue
        dsimp only
        rw [hEvOps]
    | array _ =>
      dsimp only at hRv
      cases hOps : cutEvalOperandsV2026 body.layouts slots ops with
      | error _ => rw [hOps] at hRv; cases hRv
      | ok r =>
        rw [hOps] at hRv; cases hRv
        let ⟨vals, ls₁, hVsRel, hRel₁, hEvOps, hK⟩ :=
          cutEvalOperandsV2026_sound hRel hOps hObs
        refine ⟨.aggregate 0 vals, ls₁, mem, CutMemStepV2026.refl hInv,
          ⟨vals, rfl, hVsRel⟩, hRel₁, ?_, hK⟩
        unfold evalRvalue
        dsimp only
        rw [hEvOps]
    | adt defPath vIdx activeField =>
      dsimp only at hRv
      cases activeField with
      | some _ => cases hRv
      | none =>
        dsimp only at hRv
        cases hOps : cutEvalOperandsV2026 body.layouts slots ops with
        | error _ => rw [hOps] at hRv; cases hRv
        | ok r =>
          rw [hOps] at hRv; cases hRv
          let ⟨vals, ls₁, hVsRel, hRel₁, hEvOps, hK⟩ :=
            cutEvalOperandsV2026_sound hRel hOps hObs
          refine ⟨.aggregate vIdx vals, ls₁, mem, CutMemStepV2026.refl hInv,
            ⟨vals, rfl, hVsRel⟩, hRel₁, ?_, hK⟩
          unfold evalRvalue
          dsimp only [evalAggregateAdt]
          rw [hEvOps]
    | closure _ =>
      dsimp only at hRv
      cases hOps : cutEvalOperandsV2026 body.layouts slots ops with
      | error _ => rw [hOps] at hRv; cases hRv
      | ok r =>
        rw [hOps] at hRv; cases hRv
        let ⟨vals, ls₁, hVsRel, hRel₁, hEvOps, hK⟩ :=
          cutEvalOperandsV2026_sound hRel hOps hObs
        refine ⟨.aggregate 0 vals, ls₁, mem, CutMemStepV2026.refl hInv,
          ⟨vals, rfl, hVsRel⟩, hRel₁, ?_, hK⟩
        unfold evalRvalue
        dsimp only
        rw [hEvOps]
    | coroutine _ | rawPtr _ _ => cases hRv
  | «repeat» _ _ | threadLocalRef _ | rawPtr _ _ | len _ | cast _ _ _
  | binaryOp _ _ _ | nullaryOp _ _ | discriminant _ | shallowInitBox _ _
  | copyForDeref _ | wrapUnsafeBinder _ => cases hRv

private theorem cutSetSlot?_length :
    ∀ {u w : List CutSymSlotV2026} {i : Nat} {sl : CutSymSlotV2026},
      cutSetSlot? u i sl = some w → length w = length u
  | [], _, _, _, hS => by cases hS
  | _ :: _, _, 0, _, hS => by cases hS; rfl
  | _ :: rs, _, j + 1, sl, hS => by
    rw [cutSetSlot?_cons_succ] at hS
    cases hSub : cutSetSlot? rs j sl with
    | none => rw [hSub] at hS; cases hS
    | some rs' =>
      rw [hSub] at hS; cases hS
      exact congrArg Nat.succ (cutSetSlot?_length hSub)

private theorem cutEvalOperandV2026_length {layouts : LayoutTable}
    {x y : List CutSymSlotV2026} {op : Operand} {sv : CutSymValV2026}
    {obs : List CutSymObligationV2026}
    (hO : cutEvalOperandV2026 layouts x op = .ok (sv, y, obs)) :
    length y = length x := by
  cases op with
  | constant c =>
    unfold cutEvalOperandV2026 at hO
    dsimp only at hO
    cases hC : cutEvalPureConstV2026 layouts c with
    | none => rw [hC] at hO; cases hO
    | some _ => rw [hC] at hO; cases hO; rfl
  | copy pl =>
    cases pl with
    | mk l pr =>
      cases pr with
      | cons _ _ => cases hO
      | nil =>
        unfold cutEvalOperandV2026 at hO
        dsimp only at hO
        cases hG : get? x l with
        | none => rw [hG] at hO; cases hO
        | some s0 =>
          rw [hG] at hO
          cases s0 with
          | dead | uninit => cases hO
          | init _ => cases hO; rfl
  | move pl =>
    cases pl with
    | mk l pr =>
      cases pr with
      | cons _ _ => cases hO
      | nil =>
        unfold cutEvalOperandV2026 at hO
        dsimp only at hO
        cases hG : get? x l with
        | none => rw [hG] at hO; cases hO
        | some s0 =>
          rw [hG] at hO
          cases s0 with
          | dead | uninit => cases hO
          | init _ =>
            cases hS : cutSetSlot? x l .uninit with
            | none => rw [hS] at hO; cases hO
            | some _ => rw [hS] at hO; cases hO; exact cutSetSlot?_length hS

private theorem cutEvalOperandsV2026_length {layouts : LayoutTable} :
    ∀ {ops : List Operand} {x y : List CutSymSlotV2026}
      {ss : List CutSymValV2026} {obs : List CutSymObligationV2026},
      cutEvalOperandsV2026 layouts x ops = .ok (ss, y, obs) →
      length y = length x
  | [], _, _, _, _, hO => by cases hO; rfl
  | o :: os, x, _, _, _, hO => by
    rw [cutEvalOperandsV2026_cons] at hO
    cases h1 : cutEvalOperandV2026 layouts x o with
    | error _ => rw [h1] at hO; cases hO
    | ok r1 =>
      rw [h1] at hO; dsimp only at hO
      cases h2 : cutEvalOperandsV2026 layouts r1.2.1 os with
      | error _ => rw [h2] at hO; cases hO
      | ok r2 =>
        rw [h2] at hO; cases hO
        exact (cutEvalOperandsV2026_length h2).trans
          (cutEvalOperandV2026_length h1)

private theorem cutEvalRvalueV2026_length {body : CapturedMir}
    {a b : List CutSymSlotV2026} {rv : Rvalue} {sv : CutSymValV2026}
    {obs : List CutSymObligationV2026}
    (hE : cutEvalRvalueV2026 body a rv = .ok (sv, b, obs)) :
    length b = length a := by
  cases rv with
  | use op =>
    unfold cutEvalRvalueV2026 at hE
    dsimp only at hE
    cases h1 : cutEvalOperandV2026 body.layouts a op with
    | error _ => rw [h1] at hE; cases hE
    | ok _ =>
      rw [h1] at hE; cases hE; exact cutEvalOperandV2026_length h1
  | ref bk pl =>
    unfold cutEvalRvalueV2026 at hE
    dsimp only at hE
    cases hD : isSingleDerefProjV2026 pl.projection with
    | false => rw [hD] at hE; cases hE
    | true =>
      rw [hD] at hE; dsimp only at hE
      cases hG : get? a pl.local_ with
      | none => rw [hG] at hE; cases hE
      | some s0 =>
        rw [hG] at hE
        cases s0 with
        | dead | uninit => cases hE
        | init _ => cases hE; rfl
  | unaryOp uop op =>
    unfold cutEvalRvalueV2026 at hE
    dsimp only at hE
    cases uop with
    | neg | ptrMetadata => cases hE
    | not =>
      dsimp only at hE
      cases hB : isBoolOperandV2026 body.localDecls body.layouts op with
      | false => rw [hB] at hE; cases hE
      | true =>
        rw [hB] at hE; dsimp only at hE
        cases h1 : cutEvalOperandV2026 body.layouts a op with
        | error _ => rw [h1] at hE; cases hE
        | ok _ =>
          rw [h1] at hE; cases hE; exact cutEvalOperandV2026_length h1
  | aggregate k ops =>
    unfold cutEvalRvalueV2026 at hE
    dsimp only at hE
    cases k with
    | tuple | array _ | closure _ =>
      dsimp only at hE
      cases h1 : cutEvalOperandsV2026 body.layouts a ops with
      | error _ => rw [h1] at hE; cases hE
      | ok _ =>
        rw [h1] at hE; cases hE; exact cutEvalOperandsV2026_length h1
    | adt _ _ af =>
      dsimp only at hE
      cases af with
      | some _ => cases hE
      | none =>
        dsimp only at hE
        cases h1 : cutEvalOperandsV2026 body.layouts a ops with
        | error _ => rw [h1] at hE; cases hE
        | ok _ =>
          rw [h1] at hE; cases hE; exact cutEvalOperandsV2026_length h1
    | coroutine _ | rawPtr _ _ => cases hE
  | «repeat» _ _ | threadLocalRef _ | rawPtr _ _ | len _ | cast _ _ _
  | binaryOp _ _ _ | nullaryOp _ _ | discriminant _ | shallowInitBox _ _
  | copyForDeref _ | wrapUnsafeBinder _ => cases hE

private theorem cutStepStmtV2026_sound {body : CapturedMir} {bb : BasicBlockData}
    {args : List Value} {s : MachineState} {sf sf' : CutSymFrameV2026}
    {stmt : Statement} {obs : List CutSymObligationV2026} {k : Memory → Prop}
    (hInv : CutRunMemInvV2026 body (length sf.locals) s.memory)
    (hPhase : isSupportedPhaseV2026 body.phase = true)
    (hBB : get? body.basicBlocks sf.blockIdx = some bb)
    (hStmt : get? bb.statements sf.stmtIdx = some stmt)
    (hFrame : CutSymFrameRelV2026 args s.memory (length sf.locals) sf s.frame)
    (hStep : cutStepStmtV2026 body sf stmt.kind = .ok (sf', obs))
    (hObs : cutObsHoldV2026 body args (length sf.locals) obs s.memory k) :
    ∃ s',
      v2026Step body s = .step s' ∧
      CutMemStepV2026 (length sf.locals) s.memory s'.memory ∧
      length sf'.locals = length sf.locals ∧
      CutSymFrameRelV2026 args s'.memory (length sf.locals) sf' s'.frame ∧
      k s'.memory := by
  have hCur : activeBodyV2026 body s = body := by
    exact hInv.activeBody_eq
  have hBBs : get? body.basicBlocks s.frame.blockIdx = some bb := by
    rw [hFrame.1]; exact hBB
  have hStmts : get? bb.statements s.frame.stmtIdx = some stmt := by
    rw [hFrame.2.1]; exact hStmt
  have hLenLs : length s.frame.locals = length sf.locals :=
    CutSymSlotsRelV2026.length_eq hFrame.2.2
  cases hKind : stmt.kind with
  | nop =>
    rw [hKind] at hStep; cases hStep
    refine ⟨advanceStmt s s.frame.locals,
      v2026Step_nop hCur hPhase hBBs hStmts hKind,
      CutMemStepV2026.refl hInv, rfl, ?_, hObs⟩
    refine ⟨hFrame.1, ?_, hFrame.2.2⟩
    show Nat.add s.frame.stmtIdx 1 = sf.stmtIdx + 1
    rw [hFrame.2.1]
  | storageLive loc =>
    rw [hKind] at hStep
    unfold cutStepStmtV2026 at hStep
    dsimp only at hStep
    cases hGet : get? sf.locals loc with
    | none => rw [hGet] at hStep; cases hStep
    | some oldSl =>
      rw [hGet] at hStep
      dsimp only at hStep
      cases hSet : cutSetSlot? sf.locals loc .uninit with
      | none => rw [hSet] at hStep; cases hStep
      | some slots' =>
        rw [hSet] at hStep; cases hStep
        let ⟨oldC, hCGet, _⟩ := CutSymSlotsRelV2026.get?_some hFrame.2.2 hGet
        let ⟨ls', hSetLs, hRel'⟩ :=
          CutSymSlotsRelV2026.set?_some hFrame.2.2 hSet (c := .uninit) trivial
        have hLocLt : loc < length sf.locals := get?_some_lt_length hGet
        have hProt :
            hasProtectedLocalBorrow s.memory.borrows s.memory.activeProtectors
              loc (length s.memory.callStack) = false := by
          rw [hInv.callStackNil]
          exact hasProtectedLocalBorrow_eq_false_of_callerOwned hLocLt
            hInv.borrowsCallerOwned
        have hDisEq :
            disableLocalBorrows s.memory.borrows loc
              (length s.memory.callStack) = s.memory.borrows := by
          rw [hInv.callStackNil]
          exact disableLocalBorrows_eq_of_callerOwned hLocLt
            hInv.borrowsCallerOwned
        have hStepEq :=
          v2026Step_storageLive hCur hPhase hBBs hStmts hKind hCGet hSetLs hProt
        rw [hDisEq] at hStepEq
        have hLenEq : length slots' = length sf.locals := cutSetSlot?_length hSet
        refine ⟨advanceStmt s ls' s.memory, hStepEq,
          CutMemStepV2026.refl hInv, hLenEq, ?_, hObs⟩
        refine ⟨hFrame.1, ?_, hRel'⟩
        show Nat.add s.frame.stmtIdx 1 = sf.stmtIdx + 1
        rw [hFrame.2.1]
  | storageDead loc =>
    rw [hKind] at hStep
    unfold cutStepStmtV2026 at hStep
    dsimp only at hStep
    cases hGet : get? sf.locals loc with
    | none => rw [hGet] at hStep; cases hStep
    | some oldSl =>
      rw [hGet] at hStep
      dsimp only at hStep
      cases hSet : cutSetSlot? sf.locals loc .dead with
      | none => rw [hSet] at hStep; cases hStep
      | some slots' =>
        rw [hSet] at hStep; cases hStep
        let ⟨oldC, hCGet, _⟩ := CutSymSlotsRelV2026.get?_some hFrame.2.2 hGet
        let ⟨ls', hSetLs, hRel'⟩ :=
          CutSymSlotsRelV2026.set?_some hFrame.2.2 hSet (c := .dead) trivial
        have hLocLt : loc < length sf.locals := get?_some_lt_length hGet
        have hProt :
            hasProtectedLocalBorrow s.memory.borrows s.memory.activeProtectors
              loc (length s.memory.callStack) = false := by
          rw [hInv.callStackNil]
          exact hasProtectedLocalBorrow_eq_false_of_callerOwned hLocLt
            hInv.borrowsCallerOwned
        have hDisEq :
            disableLocalBorrows s.memory.borrows loc
              (length s.memory.callStack) = s.memory.borrows := by
          rw [hInv.callStackNil]
          exact disableLocalBorrows_eq_of_callerOwned hLocLt
            hInv.borrowsCallerOwned
        have hStepEq :=
          v2026Step_storageDead hCur hPhase hBBs hStmts hKind hCGet hSetLs hProt
        rw [hDisEq] at hStepEq
        have hLenEq : length slots' = length sf.locals := cutSetSlot?_length hSet
        refine ⟨advanceStmt s ls' s.memory, hStepEq,
          CutMemStepV2026.refl hInv, hLenEq, ?_, hObs⟩
        refine ⟨hFrame.1, ?_, hRel'⟩
        show Nat.add s.frame.stmtIdx 1 = sf.stmtIdx + 1
        rw [hFrame.2.1]
  | assign dst rv =>
    rw [hKind] at hStep
    unfold cutStepStmtV2026 at hStep
    dsimp only at hStep
    cases dst with
    | mk lid proj =>
      cases proj with
      | cons _ _ => cases hStep
      | nil =>
        dsimp only at hStep
        cases hRv : cutEvalRvalueV2026 body sf.locals rv with
        | error _ => rw [hRv] at hStep; cases hStep
        | ok r =>
          let (sv, slots₁, rvObs) := r
          rw [hRv] at hStep
          dsimp only at hStep
          cases hDst : get? slots₁ lid with
          | none => rw [hDst] at hStep; cases hStep
          | some dstSl =>
            rw [hDst] at hStep
            cases dstSl with
            | dead => cases hStep
            | uninit =>
              cases hSet : cutSetSlot? slots₁ lid (.init sv) with
              | none => rw [hSet] at hStep; cases hStep
              | some slots₂ =>
                rw [hSet] at hStep; cases hStep
                let ⟨v, ls₁, mem₁, hMemStep, hVRel, hRel₁, hEvRv, hK⟩ :=
                  cutEvalRvalueV2026_sound hInv hLenLs hFrame.2.2 hRv hObs
                let ⟨dstC, hDstC, hDstRel⟩ :=
                  CutSymSlotsRelV2026.get?_some hRel₁ hDst
                have hLive : dstC ≠ .dead := by
                  cases dstC with
                  | dead => exact False.elim hDstRel
                  | uninit | init _ => intro h; cases h
                let ⟨ls₂, hSetLs₂, hRel₂⟩ :=
                  CutSymSlotsRelV2026.set?_some hRel₁ hSet (c := .init v) hVRel
                have hLen₁ : length slots₁ = length sf.locals :=
                  cutEvalRvalueV2026_length hRv
                have hLidLt : lid < length sf.locals := by
                  rw [← hLen₁]
                  exact get?_some_lt_length hDst
                have hProt :
                    hasProtectedWriteConflict mem₁.borrows mem₁.activeProtectors
                      lid .none .nil 0 0 (length mem₁.callStack) = false := by
                  rw [hMemStep.callStackNil]
                  exact hasProtectedWriteConflict_eq_false_of_callerOwned hLidLt
                    hMemStep.borrowsCallerOwned
                have hInvEq :
                    invalidateConflictingBorrows mem₁.borrows lid .none
                      (length mem₁.callStack) = mem₁.borrows := by
                  rw [hMemStep.callStackNil]
                  exact invalidateConflictingBorrows_eq_of_callerOwned hLidLt
                    hMemStep.borrowsCallerOwned
                have hStepEq :=
                  v2026Step_assign_local hCur hPhase hBBs hStmts hKind hEvRv
                    hDstC hLive hSetLs₂ hProt
                rw [hInvEq] at hStepEq
                have hLen₂ : length slots₂ = length sf.locals :=
                  (cutSetSlot?_length hSet).trans hLen₁
                refine ⟨advanceStmt s ls₂ mem₁, hStepEq, hMemStep, hLen₂, ?_, hK⟩
                refine ⟨hFrame.1, ?_, hRel₂⟩
                show Nat.add s.frame.stmtIdx 1 = sf.stmtIdx + 1
                rw [hFrame.2.1]
            | init _ =>
              cases hSet : cutSetSlot? slots₁ lid (.init sv) with
              | none => rw [hSet] at hStep; cases hStep
              | some slots₂ =>
                rw [hSet] at hStep; cases hStep
                let ⟨v, ls₁, mem₁, hMemStep, hVRel, hRel₁, hEvRv, hK⟩ :=
                  cutEvalRvalueV2026_sound hInv hLenLs hFrame.2.2 hRv hObs
                let ⟨dstC, hDstC, hDstRel⟩ :=
                  CutSymSlotsRelV2026.get?_some hRel₁ hDst
                have hLive : dstC ≠ .dead := by
                  cases dstC with
                  | dead => exact False.elim hDstRel
                  | uninit | init _ => intro h; cases h
                let ⟨ls₂, hSetLs₂, hRel₂⟩ :=
                  CutSymSlotsRelV2026.set?_some hRel₁ hSet (c := .init v) hVRel
                have hLen₁ : length slots₁ = length sf.locals :=
                  cutEvalRvalueV2026_length hRv
                have hLidLt : lid < length sf.locals := by
                  rw [← hLen₁]
                  exact get?_some_lt_length hDst
                have hProt :
                    hasProtectedWriteConflict mem₁.borrows mem₁.activeProtectors
                      lid .none .nil 0 0 (length mem₁.callStack) = false := by
                  rw [hMemStep.callStackNil]
                  exact hasProtectedWriteConflict_eq_false_of_callerOwned hLidLt
                    hMemStep.borrowsCallerOwned
                have hInvEq :
                    invalidateConflictingBorrows mem₁.borrows lid .none
                      (length mem₁.callStack) = mem₁.borrows := by
                  rw [hMemStep.callStackNil]
                  exact invalidateConflictingBorrows_eq_of_callerOwned hLidLt
                    hMemStep.borrowsCallerOwned
                have hStepEq :=
                  v2026Step_assign_local hCur hPhase hBBs hStmts hKind hEvRv
                    hDstC hLive hSetLs₂ hProt
                rw [hInvEq] at hStepEq
                have hLen₂ : length slots₂ = length sf.locals :=
                  (cutSetSlot?_length hSet).trans hLen₁
                refine ⟨advanceStmt s ls₂ mem₁, hStepEq, hMemStep, hLen₂, ?_, hK⟩
                refine ⟨hFrame.1, ?_, hRel₂⟩
                show Nat.add s.frame.stmtIdx 1 = sf.stmtIdx + 1
                rw [hFrame.2.1]
  | retag kind place =>
    rw [hKind] at hStep
    unfold cutStepStmtV2026 at hStep
    dsimp only at hStep
    cases place with
    | mk lid proj =>
      cases proj with
      | cons _ _ => cases hStep
      | nil =>
        dsimp only at hStep
        cases hGet : get? sf.locals lid with
        | none => rw [hGet] at hStep; cases hStep
        | some sl =>
          rw [hGet] at hStep
          cases sl with
          | dead | uninit => cases hStep
          | init sv0 =>
            dsimp only at hStep
            let newSv : CutSymValV2026 :=
              match localRefMutV2026 body.localDecls lid with
              | some m => .reborrow m sv0
              | none => sv0
            cases hSet : cutSetSlot? sf.locals lid (.init newSv) with
            | none => rw [hSet] at hStep; cases hStep
            | some slots' =>
              rw [hSet] at hStep; cases hStep
              let ⟨c, hCGet, hCRel⟩ := CutSymSlotsRelV2026.get?_some hFrame.2.2 hGet
              cases c with
              | dead | uninit => exact False.elim hCRel
              | init v =>
                let ⟨v', ls', mem', hEvalStmt, hSetLs, hMemStep, hV'Rel, hK⟩ :=
                  hObs s v rfl hLenLs hCGet hCRel
                have hStepEq :
                    v2026Step body s = .step (advanceStmt s ls' mem') := by
                  rw [v2026Step_stmt hCur hPhase hBBs hStmts]
                  have hStmtEq :
                      evalStmt s stmt body.localDecls body.layouts =
                        evalStmt s
                          { kind := .retag kind { local_ := lid, projection := [] }
                            span := "" }
                          body.localDecls body.layouts := by
                    unfold evalStmt
                    rw [hKind]
                  rw [hStmtEq, hEvalStmt]
                  rfl
                have hSlotRel :
                    CutSymSlotRelV2026 args mem' (length sf.locals)
                      (.init newSv) (.init v') := by
                  dsimp only [CutSymSlotRelV2026, newSv]
                  cases hRef : localRefMutV2026 body.localDecls lid with
                  | some m =>
                    rw [hRef] at hV'Rel
                    exact ⟨v, CutSymValRelV2026.mono hMemStep sv0 v hCRel, hV'Rel⟩
                  | none =>
                    rw [hRef] at hV'Rel
                    rw [hV'Rel]
                    exact CutSymValRelV2026.mono hMemStep sv0 v hCRel
                have hRelMono := CutSymSlotsRelV2026.mono hMemStep hFrame.2.2
                let ⟨ls'', hSetLs'', hRel'⟩ :=
                  CutSymSlotsRelV2026.set?_some hRelMono hSet hSlotRel
                rw [hSetLs] at hSetLs''
                injection hSetLs'' with hLsEq
                subst hLsEq
                have hLenEq : length slots' = length sf.locals := by
                  have h1 := CutSymSlotsRelV2026.length_eq hRel'
                  have h2 := seqLength_set? hSetLs
                  rw [← h1, h2, hLenLs]
                refine ⟨advanceStmt s ls' mem', hStepEq, hMemStep, hLenEq, ?_, hK⟩
                refine ⟨hFrame.1, ?_, hRel'⟩
                show Nat.add s.frame.stmtIdx 1 = sf.stmtIdx + 1
                rw [hFrame.2.1]
  | setDiscriminant _ _ | deinit _ | placeMention _ | intrinsic _
  | coverage | constEvalCounter | backwardIncompatibleDropHint _ =>
    rw [hKind] at hStep; cases hStep

/-- Dispatch helper for `.splitSwitch` connecting `cutExecSwitchAltsV2026`,
`CutSymSwitchAltsHoldV2026`, and `lookupSwitchTarget`. -/
private theorem cutExecSwitchAlts_dispatch {body : CapturedMir}
    {cfg : CutConfigV2026} {fuel : Nat} {args : List Value} {nLocals : Nat}
    {post : MirOutcome → Prop}
    {onCutBlock : BasicBlockIdx → StackFrame → Memory → Prop}
    {onCutCall :
      DefPath → List Value → Local → BasicBlockIdx → StackFrame → Memory → Prop}
    {locals₁ : List CutSymSlotV2026} {mem : Memory} {oth : BasicBlockIdx}
    {trOth : CutSymTreeV2026} {bits : Nat}
    (hOthExec :
      cutExecTreeV2026 body cfg fuel
        { blockIdx := oth, stmtIdx := 0, locals := locals₁ } [] = .ok trOth) :
    ∀ {branches : List (Nat × BasicBlockIdx)}
      {alts : List (Nat × CutSymTreeV2026)},
      cutExecSwitchAltsV2026 (cutExecTreeV2026 body cfg fuel) locals₁
          branches = .ok alts →
      CutSymSwitchAltsHoldV2026 body args nLocals post onCutBlock onCutCall
        alts bits mem
        (CutSymTreeHoldsV2026 body args nLocals post onCutBlock onCutCall
          trOth) →
      ∃ tr,
        cutExecTreeV2026 body cfg fuel
          { blockIdx := lookupSwitchTarget bits branches oth
            stmtIdx := 0
            locals := locals₁ } [] = .ok tr ∧
        CutSymTreeHoldsV2026 body args nLocals post onCutBlock onCutCall tr mem
  | [], alts, hExec, hHold => by
    cases hExec
    exact ⟨trOth, hOthExec, hHold⟩
  | (bVal, tgt) :: rest, alts, hExec, hHold => by
    rw [cutExecSwitchAltsV2026_cons] at hExec
    cases hT : cutExecTreeV2026 body cfg fuel
        { blockIdx := tgt, stmtIdx := 0, locals := locals₁ } [] with
    | error _ => rw [hT] at hExec; cases hExec
    | ok tr =>
      rw [hT] at hExec
      cases hRest : cutExecSwitchAltsV2026 (cutExecTreeV2026 body cfg fuel)
          locals₁ rest with
      | error _ => rw [hRest] at hExec; cases hExec
      | ok altsRest =>
        rw [hRest] at hExec; cases hExec
        let ⟨hEqArm, hNeArm⟩ := hHold
        cases hBeq : Nat.beq bits bVal with
        | true =>
          refine ⟨tr, ?_, hEqArm (Nat.eq_of_beq_eq_true hBeq)⟩
          unfold lookupSwitchTarget
          rw [hBeq]
          exact hT
        | false =>
          have hNe : bits ≠ bVal := fun hEq => by
            have hT0 : Nat.beq bits bVal = true := by
              rw [hEq]; exact nat_beq_refl bVal
            rw [hT0] at hBeq; cases hBeq
          let ⟨tr', hExec', hHold'⟩ :=
            cutExecSwitchAlts_dispatch hOthExec hRest (hNeArm hNe)
          refine ⟨tr', ?_, hHold'⟩
          unfold lookupSwitchTarget
          rw [hBeq]
          exact hExec'

/-- Core soundness proof for `obsAcc = []`. -/
private theorem cutExecTreeV2026_sound_nil {body : CapturedMir}
    {cfg : CutConfigV2026} {args : List Value} {post : MirOutcome → Prop}
    {onCutBlock : BasicBlockIdx → StackFrame → Memory → Prop}
    {onCutCall :
      DefPath → List Value → Local → BasicBlockIdx → StackFrame → Memory → Prop}
    (hCutBlock : ∀ bb fr mem, onCutBlock bb fr mem →
      RunsV2026 body post (stateV2026 fr mem))
    (hCutCall : ∀ callee argVals dst tgt fr mem,
      onCutCall callee argVals dst tgt fr mem →
      RunsV2026 body post (stateV2026 fr mem)) :
    ∀ {fuel : Nat} {sf : CutSymFrameV2026} {s : MachineState}
      {tree : CutSymTreeV2026},
      CutRunMemInvV2026 body (length sf.locals) s.memory →
      CutSymFrameRelV2026 args s.memory (length sf.locals) sf s.frame →
      cutExecTreeV2026 body cfg fuel sf [] = .ok tree →
      CutSymTreeHoldsV2026 body args (length sf.locals) post onCutBlock
        onCutCall tree s.memory →
      RunsV2026 body post s
  | 0, _, _, _, _, _, hExec, _ => by cases hExec
  | fuel + 1, sf, s, tree, hInv, hFrame, hExec, hHolds => by
    rw [cutExecTreeV2026_succ] at hExec
    cases hPh : isSupportedPhaseV2026 body.phase with
    | false => rw [hPh] at hExec; cases hExec
    | true =>
      rw [hPh] at hExec
      dsimp only at hExec
      cases hCut : Bool.and (Nat.beq sf.stmtIdx 0)
          (natElemV2026 sf.blockIdx cfg.cutBlocks) with
      | true =>
        rw [hCut] at hExec; cases hExec
        exact hCutBlock sf.blockIdx s.frame s.memory (hHolds s.frame hFrame)
      | false =>
        rw [hCut] at hExec
        dsimp only at hExec
        cases hBB : get? body.basicBlocks sf.blockIdx with
        | none => rw [hBB] at hExec; cases hExec
        | some bb =>
          rw [hBB] at hExec
          dsimp only at hExec
          cases hStmt : get? bb.statements sf.stmtIdx with
          | some stmt =>
            rw [hStmt] at hExec
            dsimp only at hExec
            cases hSt : cutStepStmtV2026 body sf stmt.kind with
            | error _ => rw [hSt] at hExec; cases hExec
            | ok r =>
              let (sf', stepObs) := r
              rw [hSt] at hExec
              dsimp only at hExec
              have hFact :=
                cutExecTreeV2026_prepend_obs body cfg stepObs fuel sf' []
              rw [List.append_nil] at hFact
              rw [List.nil_append, hFact] at hExec
              cases hSub : cutExecTreeV2026 body cfg fuel sf' [] with
              | error _ => rw [hSub] at hExec; cases hExec
              | ok tr₀ =>
                rw [hSub] at hExec
                cases hExec
                have hSplit := cutSymTreeHoldsV2026_prependObs.mp hHolds
                let ⟨s', hStepS, hMemStep, hLenEq, hFrame', hHolds'⟩ :=
                  cutStepStmtV2026_sound hInv hPh hBB hStmt hFrame hSt hSplit
                rw [← hLenEq] at hFrame' hHolds'
                have hInv' : CutRunMemInvV2026 body (length sf'.locals) s'.memory := by
                  rw [hLenEq]
                  exact hMemStep.toRun hInv
                exact runsV2026_step hStepS
                  (cutExecTreeV2026_sound_nil hCutBlock hCutCall
                    hInv' hFrame' hSub hHolds')
          | none =>
            rw [hStmt] at hExec
            dsimp only at hExec
            cases hEnd : Nat.beq sf.stmtIdx (length bb.statements) with
            | false => rw [hEnd] at hExec; cases hExec
            | true =>
              rw [hEnd] at hExec
              dsimp only at hExec
              have hCur : activeBodyV2026 body s = body := by
                exact hInv.activeBody_eq
              have hBBs : get? body.basicBlocks s.frame.blockIdx = some bb := by
                rw [hFrame.1]; exact hBB
              have hStmts : get? bb.statements s.frame.stmtIdx = none := by
                rw [hFrame.2.1]; exact hStmt
              have hEnds :
                  Nat.beq s.frame.stmtIdx (length bb.statements) = true := by
                rw [hFrame.2.1]; exact hEnd
              cases hTerm : bb.terminator.kind with
              | goto target =>
                rw [hTerm] at hExec
                dsimp only at hExec
                have hStep :=
                  v2026Step_goto hCur hPh hBBs hStmts hEnds hTerm
                exact runsV2026_step hStep
                  (cutExecTreeV2026_sound_nil hCutBlock hCutCall
                    (sf := { sf with blockIdx := target, stmtIdx := 0 })
                    hInv ⟨rfl, rfl, hFrame.2.2⟩ hExec hHolds)
              | return_ =>
                rw [hTerm] at hExec
                dsimp only at hExec
                cases hRet : get? sf.locals 0 with
                | none => rw [hRet] at hExec; cases hExec
                | some sl =>
                  rw [hRet] at hExec
                  cases sl with
                  | dead | uninit => cases hExec
                  | init retSv =>
                    cases hExec
                    let ⟨c0, hC0, hC0Rel⟩ :=
                      CutSymSlotsRelV2026.get?_some hFrame.2.2 hRet
                    cases c0 with
                    | dead | uninit => exact False.elim hC0Rel
                    | init retVal =>
                      let ⟨hNoU, hPost⟩ := hHolds retVal hC0Rel
                      have hLenLs : length s.frame.locals = length sf.locals :=
                        CutSymSlotsRelV2026.length_eq hFrame.2.2
                      have hProt :
                          hasFrameDeallocProtectorConflict s.memory.borrows
                            s.memory.activeProtectors 0
                            (length s.frame.locals) = false := by
                        rw [hLenLs]
                        exact hasFrameDeallocProtectorConflict_eq_false_of_callerOwned
                          hInv.borrowsCallerOwned
                      have hDisEq :
                          disableFrameBorrows s.memory.borrows 0
                            (length s.frame.locals) = s.memory.borrows := by
                        rw [hLenLs]
                        exact disableFrameBorrows_eq_of_callerOwned
                          hInv.borrowsCallerOwned
                      have hStep :=
                        v2026Step_return_ok hCur hPh hBBs hStmts hEnds hTerm
                          hInv.callStackNil hC0 hProt hNoU
                      rw [hDisEq] at hStep
                      exact runsV2026_done hStep hPost
              | switchInt discr targets =>
                rw [hTerm] at hExec
                dsimp only at hExec
                cases hOp : cutEvalOperandV2026 body.layouts sf.locals discr with
                | error _ => rw [hOp] at hExec; cases hExec
                | ok r =>
                  let (discrSv, locals₁, opObs) := r
                  rw [hOp] at hExec
                  dsimp only at hExec
                  have hLen₁ : length locals₁ = length sf.locals :=
                    cutEvalOperandV2026_length hOp
                  cases hBool : isBoolOperandV2026 body.localDecls body.layouts
                      discr with
                  | true =>
                    rw [hBool] at hExec
                    dsimp only at hExec
                    cases hEF : cutExecTreeV2026 body cfg fuel
                        { blockIdx :=
                            lookupSwitchTarget 0 targets.branches
                              targets.otherwise
                          stmtIdx := 0
                          locals := locals₁ } [] with
                    | error _ => rw [hEF] at hExec; cases hExec
                    | ok trF =>
                      rw [hEF] at hExec
                      cases hET : cutExecTreeV2026 body cfg fuel
                          { blockIdx :=
                              lookupSwitchTarget 1 targets.branches
                                targets.otherwise
                            stmtIdx := 0
                            locals := locals₁ } [] with
                      | error _ => rw [hET] at hExec; cases hExec
                      | ok trT =>
                        rw [hET] at hExec; cases hExec
                        let ⟨v, ls₁, hVRel, hRel₁, hEvOp, hBranch⟩ :=
                          cutEvalOperandV2026_sound_bodyCast hFrame.2.2 hOp
                            hHolds
                        let ⟨sc, hVEq, hCases⟩ := hBranch v hVRel
                        rw [hVEq] at hEvOp
                        have hStep :=
                          v2026Step_switchInt hCur hPh hBBs hStmts hEnds hTerm
                            hEvOp
                        cases hCases with
                        | inl hZero =>
                          rw [hZero.1] at hStep
                          have hInv₁ : CutRunMemInvV2026 body (length locals₁) s.memory := by
                            rw [hLen₁]; exact hInv
                          have hFr₁ :
                              CutSymFrameRelV2026 args s.memory (length locals₁)
                                { blockIdx :=
                                    lookupSwitchTarget 0 targets.branches
                                      targets.otherwise
                                  stmtIdx := 0
                                  locals := locals₁ }
                                (headFrameV2026
                                  (lookupSwitchTarget 0 targets.branches
                                    targets.otherwise) ls₁) := by
                            rw [hLen₁]; exact ⟨rfl, rfl, hRel₁⟩
                          have hHF := hZero.2
                          rw [← hLen₁] at hHF
                          exact runsV2026_step hStep
                            (cutExecTreeV2026_sound_nil hCutBlock hCutCall
                              hInv₁ hFr₁ hEF hHF)
                        | inr hOne =>
                          rw [hOne.1] at hStep
                          have hInv₁ : CutRunMemInvV2026 body (length locals₁) s.memory := by
                            rw [hLen₁]; exact hInv
                          have hFr₁ :
                              CutSymFrameRelV2026 args s.memory (length locals₁)
                                { blockIdx :=
                                    lookupSwitchTarget 1 targets.branches
                                      targets.otherwise
                                  stmtIdx := 0
                                  locals := locals₁ }
                                (headFrameV2026
                                  (lookupSwitchTarget 1 targets.branches
                                    targets.otherwise) ls₁) := by
                            rw [hLen₁]; exact ⟨rfl, rfl, hRel₁⟩
                          have hHT := hOne.2
                          rw [← hLen₁] at hHT
                          exact runsV2026_step hStep
                            (cutExecTreeV2026_sound_nil hCutBlock hCutCall
                              hInv₁ hFr₁ hET hHT)
                  | false =>
                    rw [hBool] at hExec
                    dsimp only at hExec
                    cases hAlts : cutExecSwitchAltsV2026
                        (cutExecTreeV2026 body cfg fuel) locals₁
                        targets.branches with
                    | error _ => rw [hAlts] at hExec; cases hExec
                    | ok alts =>
                      rw [hAlts] at hExec
                      cases hOth : cutExecTreeV2026 body cfg fuel
                          { blockIdx := targets.otherwise
                            stmtIdx := 0
                            locals := locals₁ } [] with
                      | error _ => rw [hOth] at hExec; cases hExec
                      | ok trOth =>
                        rw [hOth] at hExec; cases hExec
                        have hSplit :=
                          (cutObsHoldV2026_append (xs := opObs)
                            (ys := [.isScalar discrSv])).mp hHolds
                        let ⟨v, ls₁, hVRel, hRel₁, hEvOp, hSw⟩ :=
                          cutEvalOperandV2026_sound_bodyCast hFrame.2.2 hOp
                            hSplit
                        let ⟨hIsSc, hAltsK⟩ := hSw
                        let ⟨sc, hVEq⟩ := hIsSc v hVRel
                        have hAltsHold := hAltsK v sc hVRel hVEq
                        rw [hVEq] at hEvOp
                        have hStep :=
                          v2026Step_switchInt hCur hPh hBBs hStmts hEnds hTerm
                            hEvOp
                        let ⟨trNext, hExecNext, hHoldNext⟩ :=
                          cutExecSwitchAlts_dispatch hOth hAlts hAltsHold
                        have hInv₁ : CutRunMemInvV2026 body (length locals₁) s.memory := by
                          rw [hLen₁]; exact hInv
                        have hFr₁ :
                            CutSymFrameRelV2026 args s.memory (length locals₁)
                              { blockIdx :=
                                  lookupSwitchTarget sc.bits targets.branches
                                    targets.otherwise
                                stmtIdx := 0
                                locals := locals₁ }
                              (headFrameV2026
                                (lookupSwitchTarget sc.bits targets.branches
                                  targets.otherwise) ls₁) := by
                          rw [hLen₁]; exact ⟨rfl, rfl, hRel₁⟩
                        rw [← hLen₁] at hHoldNext
                        exact runsV2026_step hStep
                          (cutExecTreeV2026_sound_nil hCutBlock hCutCall
                            hInv₁ hFr₁ hExecNext hHoldNext)
              | assert cond expected target unwind =>
                rw [hTerm] at hExec
                dsimp only at hExec
                cases hOp : cutEvalOperandV2026 body.layouts sf.locals cond with
                | error _ => rw [hOp] at hExec; cases hExec
                | ok r =>
                  let (condSv, locals₁, opObs) := r
                  rw [hOp] at hExec
                  dsimp only at hExec
                  cases hCont : cutExecTreeV2026 body cfg fuel
                      { blockIdx := target, stmtIdx := 0, locals := locals₁ } [] with
                  | error _ => rw [hCont] at hExec; cases hExec
                  | ok trCont =>
                    rw [hCont] at hExec; cases hExec
                    have hSplit :=
                      (cutObsHoldV2026_append (xs := opObs)
                        (ys := [.assertMatch condSv expected])).mp hHolds
                    let ⟨v, ls₁, hVRel, hRel₁, hEvOp, hAssert⟩ :=
                      cutEvalOperandV2026_sound_bodyCast hFrame.2.2 hOp hSplit
                    let ⟨hCondOk, hContHolds⟩ := hAssert
                    let ⟨sc, hVEq, hMatch⟩ := hCondOk v hVRel
                    rw [hVEq] at hEvOp
                    have hMatchIf :
                        Nat.beq sc.bits (if expected then 1 else 0) = true := by
                      cases expected <;> exact hMatch
                    have hStep :=
                      v2026Step_assert hCur hPh hBBs hStmts hEnds hTerm hEvOp
                        hMatchIf
                    have hLen₁ : length locals₁ = length sf.locals :=
                      cutEvalOperandV2026_length hOp
                    have hInv₁ : CutRunMemInvV2026 body (length locals₁) s.memory := by
                      rw [hLen₁]; exact hInv
                    have hFr₁ :
                        CutSymFrameRelV2026 args s.memory (length locals₁)
                          { blockIdx := target, stmtIdx := 0, locals := locals₁ }
                          (headFrameV2026 target ls₁) := by
                      rw [hLen₁]; exact ⟨rfl, rfl, hRel₁⟩
                    rw [← hLen₁] at hContHolds
                    exact runsV2026_step hStep
                      (cutExecTreeV2026_sound_nil hCutBlock hCutCall hInv₁ hFr₁
                        hCont hContHolds)
              | call func argOps dst optTarget _ =>
                rw [hTerm] at hExec
                dsimp only at hExec
                cases dst with
                | mk dstLid dstProj =>
                  cases dstProj with
                  | cons _ _ => cases hExec
                  | nil =>
                    dsimp only at hExec
                    cases optTarget with
                    | none => cases hExec
                    | some target =>
                      dsimp only at hExec
                      cases hCal : extractCalleeDefPath? func with
                      | none => rw [hCal] at hExec; cases hExec
                      | some callee =>
                        rw [hCal] at hExec
                        dsimp only at hExec
                        cases hIn : defPathElemV2026 callee cfg.cutCalls with
                        | false => rw [hIn] at hExec; cases hExec
                        | true =>
                          rw [hIn] at hExec
                          dsimp only at hExec
                          cases hArgs : cutEvalOperandsV2026 body.layouts
                              sf.locals argOps with
                          | error _ => rw [hArgs] at hExec; cases hExec
                          | ok r =>
                            let (argSvs, _, argObs) := r
                            rw [hArgs] at hExec; cases hExec
                            let ⟨argVals, _, hArgRel, _, _, hCallK⟩ :=
                              cutEvalOperandsV2026_sound hFrame.2.2 hArgs hHolds
                            exact hCutCall callee argVals dstLid target s.frame
                              s.memory (hCallK argVals s.frame hArgRel hFrame)
              | unwindResume | unwindTerminate | unreachable | drop _ _ _
              | tailCall _ _ | inlineAsm _ _ _ =>
                rw [hTerm] at hExec; cases hExec

/-- **Main Soundness Theorem (`cutExecTreeV2026_sound`)**: any verified
`CutSymTreeV2026` produced by `cutExecTreeV2026` (starting with `obsAcc = []`)
with sound cutpoint handlers proves `RunsV2026 body post s` directly over
unmodified `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn` / `v2026Step`. -/
theorem cutExecTreeV2026_sound {body : CapturedMir} {cfg : CutConfigV2026}
    {fuel : Nat} {args : List Value} {sf : CutSymFrameV2026}
    {s : MachineState} {tree : CutSymTreeV2026} {post : MirOutcome → Prop}
    {onCutBlock : BasicBlockIdx → StackFrame → Memory → Prop}
    {onCutCall :
      DefPath → List Value → Local → BasicBlockIdx → StackFrame → Memory → Prop}
    (hInv : CutEntryMemInvV2026 (length sf.locals) s.memory)
    (hFrame : CutSymFrameRelV2026 args s.memory (length sf.locals) sf s.frame)
    (hTree : cutExecTreeV2026 body cfg fuel sf [] = .ok tree)
    (hCutBlock : ∀ bb fr mem, onCutBlock bb fr mem →
      RunsV2026 body post (stateV2026 fr mem))
    (hCutCall : ∀ callee argVals dst tgt fr mem,
      onCutCall callee argVals dst tgt fr mem →
      RunsV2026 body post (stateV2026 fr mem))
    (hHolds : CutSymTreeHoldsV2026 body args (length sf.locals) post
      onCutBlock onCutCall tree s.memory) :
    RunsV2026 body post s :=
  cutExecTreeV2026_sound_nil hCutBlock hCutCall (hInv.toRun body) hFrame hTree
    hHolds

/-- **Resumable soundness (`cutExecTreeV2026_sound_run`)**: the main soundness
theorem under the weaker running invariant `CutRunMemInvV2026 body`, which
also allows `activeCallee = some body`. This is the entry point for RESUMING
symbolic execution in the root frame after an inlined call has returned (the
state reached behind a `.cutCall` cutpoint), where `CutEntryMemInvV2026` is
false. -/
theorem cutExecTreeV2026_sound_run {body : CapturedMir} {cfg : CutConfigV2026}
    {fuel : Nat} {args : List Value} {sf : CutSymFrameV2026}
    {s : MachineState} {tree : CutSymTreeV2026} {post : MirOutcome → Prop}
    {onCutBlock : BasicBlockIdx → StackFrame → Memory → Prop}
    {onCutCall :
      DefPath → List Value → Local → BasicBlockIdx → StackFrame → Memory → Prop}
    (hInv : CutRunMemInvV2026 body (length sf.locals) s.memory)
    (hFrame : CutSymFrameRelV2026 args s.memory (length sf.locals) sf s.frame)
    (hTree : cutExecTreeV2026 body cfg fuel sf [] = .ok tree)
    (hCutBlock : ∀ bb fr mem, onCutBlock bb fr mem →
      RunsV2026 body post (stateV2026 fr mem))
    (hCutCall : ∀ callee argVals dst tgt fr mem,
      onCutCall callee argVals dst tgt fr mem →
      RunsV2026 body post (stateV2026 fr mem))
    (hHolds : CutSymTreeHoldsV2026 body args (length sf.locals) post
      onCutBlock onCutCall tree s.memory) :
    RunsV2026 body post s :=
  cutExecTreeV2026_sound_nil hCutBlock hCutCall hInv hFrame hTree hHolds

/-- Accumulator factorization: running Stage A with an arbitrary obligation
accumulator `obsAcc` yields exactly the `obsAcc = []` tree with `obsAcc`
prepended to its root obligations (no accumulated obligation is dropped or
reordered). -/
theorem cutExecTreeV2026_acc_factor {body : CapturedMir} {cfg : CutConfigV2026}
    {fuel : Nat} {sf : CutSymFrameV2026} {obsAcc : List CutSymObligationV2026}
    {tree : CutSymTreeV2026}
    (hTree : cutExecTreeV2026 body cfg fuel sf obsAcc = .ok tree) :
    ∃ tr,
      cutExecTreeV2026 body cfg fuel sf [] = .ok tr ∧
      tree = tr.prependObs obsAcc := by
  have hFact := cutExecTreeV2026_prepend_obs body cfg obsAcc fuel sf []
  rw [List.append_nil] at hFact
  rw [hFact] at hTree
  cases hSub : cutExecTreeV2026 body cfg fuel sf [] with
  | error _ => rw [hSub] at hTree; cases hTree
  | ok tr =>
    rw [hSub] at hTree
    cases hTree
    exact ⟨tr, rfl, rfl⟩

/-- Resumable soundness for an arbitrary Stage A obligation accumulator
`obsAcc` under `CutRunMemInvV2026`. -/
theorem cutExecTreeV2026_sound_acc_run {body : CapturedMir}
    {cfg : CutConfigV2026} {fuel : Nat} {args : List Value}
    {sf : CutSymFrameV2026} {obsAcc : List CutSymObligationV2026}
    {s : MachineState} {tree : CutSymTreeV2026} {post : MirOutcome → Prop}
    {onCutBlock : BasicBlockIdx → StackFrame → Memory → Prop}
    {onCutCall :
      DefPath → List Value → Local → BasicBlockIdx → StackFrame → Memory → Prop}
    (hInv : CutRunMemInvV2026 body (length sf.locals) s.memory)
    (hFrame : CutSymFrameRelV2026 args s.memory (length sf.locals) sf s.frame)
    (hTree : cutExecTreeV2026 body cfg fuel sf obsAcc = .ok tree)
    (hCutBlock : ∀ bb fr mem, onCutBlock bb fr mem →
      RunsV2026 body post (stateV2026 fr mem))
    (hCutCall : ∀ callee argVals dst tgt fr mem,
      onCutCall callee argVals dst tgt fr mem →
      RunsV2026 body post (stateV2026 fr mem))
    (hHolds : ∀ tr, tree = tr.prependObs obsAcc →
      CutSymTreeHoldsV2026 body args (length sf.locals) post onCutBlock
        onCutCall tr s.memory) :
    RunsV2026 body post s := by
  let ⟨tr, hTr, hEq⟩ := cutExecTreeV2026_acc_factor hTree
  exact cutExecTreeV2026_sound_run hInv hFrame hTr hCutBlock hCutCall
    (hHolds tr hEq)

/-- Soundness for an arbitrary Stage A obligation accumulator `obsAcc`: the
tree factors as `tr.prependObs obsAcc` (`cutExecTreeV2026_acc_factor`), and it
suffices that the factored `obsAcc = []` tree `tr` holds at the memory of the
concrete start state `s`. -/
theorem cutExecTreeV2026_sound_acc {body : CapturedMir} {cfg : CutConfigV2026}
    {fuel : Nat} {args : List Value} {sf : CutSymFrameV2026}
    {obsAcc : List CutSymObligationV2026}
    {s : MachineState} {tree : CutSymTreeV2026} {post : MirOutcome → Prop}
    {onCutBlock : BasicBlockIdx → StackFrame → Memory → Prop}
    {onCutCall :
      DefPath → List Value → Local → BasicBlockIdx → StackFrame → Memory → Prop}
    (hInv : CutEntryMemInvV2026 (length sf.locals) s.memory)
    (hFrame : CutSymFrameRelV2026 args s.memory (length sf.locals) sf s.frame)
    (hTree : cutExecTreeV2026 body cfg fuel sf obsAcc = .ok tree)
    (hCutBlock : ∀ bb fr mem, onCutBlock bb fr mem →
      RunsV2026 body post (stateV2026 fr mem))
    (hCutCall : ∀ callee argVals dst tgt fr mem,
      onCutCall callee argVals dst tgt fr mem →
      RunsV2026 body post (stateV2026 fr mem))
    (hHolds : ∀ tr, tree = tr.prependObs obsAcc →
      CutSymTreeHoldsV2026 body args (length sf.locals) post onCutBlock
        onCutCall tr s.memory) :
    RunsV2026 body post s :=
  cutExecTreeV2026_sound_acc_run (hInv.toRun body) hFrame hTree hCutBlock
    hCutCall hHolds

/-- Resumable compositional `SymTreeV2026` bridge under `CutRunMemInvV2026`:
discharges `.cutBlock` leaves by handing them off to
`SymTreeV2026.symProgExecTreeUntil` / `ReachesDoneWithinV2026`, valid both at
entry and after `.cutCall` return. -/
theorem cutExecTreeV2026_with_symTree_cont_run {body : CapturedMir}
    {cfg : CutConfigV2026} {fuel : Nat} {args : List Value}
    {sf : CutSymFrameV2026} {s : MachineState} {tree : CutSymTreeV2026}
    {post : MirOutcome → Prop}
    {onCutBlock : BasicBlockIdx → StackFrame → Memory → Prop}
    {onCutCall :
      DefPath → List Value → Local → BasicBlockIdx → StackFrame → Memory → Prop}
    (hInv : CutRunMemInvV2026 body (length sf.locals) s.memory)
    (hFrame : CutSymFrameRelV2026 args s.memory (length sf.locals) sf s.frame)
    (hTree : cutExecTreeV2026 body cfg fuel sf [] = .ok tree)
    (hSymCont : ∀ bb fr mem, onCutBlock bb fr mem →
      ∃ (scfg : SymConfig) (cuts : List SymCallCut) (stop : SymProg → Bool)
        (symFuel : Nat) (p : SymProg) (stTree : SymPathTree) (env : SymEnv),
        scfg.body = body ∧
        SymMemCompat scfg mem ∧
        p.toMachineStateOver mem env = stateV2026 fr mem ∧
        symProgExecTreeUntil scfg cuts stop symFuel p = stTree ∧
        SymTreeHolds scfg mem post (fun _ => False) env stTree)
    (hCutCall : ∀ callee argVals dst tgt fr mem,
      onCutCall callee argVals dst tgt fr mem →
      RunsV2026 body post (stateV2026 fr mem))
    (hHolds : CutSymTreeHoldsV2026 body args (length sf.locals) post
      onCutBlock onCutCall tree s.memory) :
    RunsV2026 body post s := by
  refine cutExecTreeV2026_sound_run hInv hFrame hTree ?_ hCutCall hHolds
  intro bb fr mem hCB
  let ⟨scfg, cuts, stop, symFuel, p, stTree, env, hBodyEq, hCompat, hStEq,
    hStTree, hStHolds⟩ := hSymCont bb fr mem hCB
  have hReach :
      ReachesDoneWithinV2026 scfg.body post (symFuel + stTree.maxCutSteps)
        (p.toMachineStateOver mem env) :=
    reachesOrCut_false_iff.mp (symTreeHolds_sound hCompat hStTree hStHolds)
  rw [hBodyEq, hStEq] at hReach
  exact RunsV2026.of_reachesDone hReach

/-- **Compositional `SymTreeV2026` Bridge**:
Discharges `.cutBlock` leaves of `CutpointExecV2026` directly by handing them
off to `SymTreeV2026.symProgExecTreeUntil` / `ReachesDoneWithinV2026`. -/
theorem cutExecTreeV2026_with_symTree_cont {body : CapturedMir}
    {cfg : CutConfigV2026} {fuel : Nat} {args : List Value}
    {sf : CutSymFrameV2026} {s : MachineState} {tree : CutSymTreeV2026}
    {post : MirOutcome → Prop}
    {onCutBlock : BasicBlockIdx → StackFrame → Memory → Prop}
    {onCutCall :
      DefPath → List Value → Local → BasicBlockIdx → StackFrame → Memory → Prop}
    (hInv : CutEntryMemInvV2026 (length sf.locals) s.memory)
    (hFrame : CutSymFrameRelV2026 args s.memory (length sf.locals) sf s.frame)
    (hTree : cutExecTreeV2026 body cfg fuel sf [] = .ok tree)
    (hSymCont : ∀ bb fr mem, onCutBlock bb fr mem →
      ∃ (scfg : SymConfig) (cuts : List SymCallCut) (stop : SymProg → Bool)
        (symFuel : Nat) (p : SymProg) (stTree : SymPathTree) (env : SymEnv),
        scfg.body = body ∧
        SymMemCompat scfg mem ∧
        p.toMachineStateOver mem env = stateV2026 fr mem ∧
        symProgExecTreeUntil scfg cuts stop symFuel p = stTree ∧
        SymTreeHolds scfg mem post (fun _ => False) env stTree)
    (hCutCall : ∀ callee argVals dst tgt fr mem,
      onCutCall callee argVals dst tgt fr mem →
      RunsV2026 body post (stateV2026 fr mem))
    (hHolds : CutSymTreeHoldsV2026 body args (length sf.locals) post
      onCutBlock onCutCall tree s.memory) :
    RunsV2026 body post s :=
  cutExecTreeV2026_with_symTree_cont_run (hInv.toRun body) hFrame hTree
    hSymCont hCutCall hHolds

/-! ### Top-Level Entry Bridges & Ergonomic One-Shot Combinators -/

/-- Entry `CutEntryMemInvV2026` holds for `initMachineStateWithCallees`. -/
theorem cutEntryMemInv_initMachineStateWithCallees (body : CapturedMir)
    (args : List Value) (callees : List CapturedMir) (nLocals : Nat) :
    CutEntryMemInvV2026 nLocals
      (initMachineStateWithCallees body args callees).memory := by
  rw [initMachineStateWithCallees_eq_stateV2026]
  exact ⟨rfl, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

/-- Bridge `cutExecTreeV2026` into `ExecWithinStepsV2026`. -/
theorem cutExecTreeV2026_execWithinSteps {body : CapturedMir}
    {cfg : CutConfigV2026} {fuel : Nat} {args : List Value}
    {callees : List CapturedMir} {tree : CutSymTreeV2026}
    {post : MirOutcome → Prop}
    {onCutBlock : BasicBlockIdx → StackFrame → Memory → Prop}
    {onCutCall :
      DefPath → List Value → Local → BasicBlockIdx → StackFrame → Memory → Prop}
    (hArgLen : length args = body.argCount)
    (hTree : cutExecTreeV2026 body cfg fuel (initCutSymFrameV2026 body) [] =
      .ok tree)
    (hCutBlock : ∀ bb fr mem, onCutBlock bb fr mem →
      RunsV2026 body post (stateV2026 fr mem))
    (hCutCall : ∀ callee argVals dst tgt fr mem,
      onCutCall callee argVals dst tgt fr mem →
      RunsV2026 body post (stateV2026 fr mem))
    (hHolds : CutSymTreeHoldsV2026 body args (length body.localDecls) post
      onCutBlock onCutCall tree
      (initMachineStateWithCallees body args callees).memory) :
    ∃ bound : Nat, ExecWithinStepsV2026 body args callees post bound := by
  have hInv :=
    cutEntryMemInv_initMachineStateWithCallees body args callees
      (length (initCutSymFrameV2026 body).locals)
  have hFr :
      CutSymFrameRelV2026 args
        (initMachineStateWithCallees body args callees).memory
        (length (initCutSymFrameV2026 body).locals)
        (initCutSymFrameV2026 body)
        (initMachineStateWithCallees body args callees).frame := by
    rw [initMachineStateWithCallees_eq_stateV2026]
    exact initCutSymFrameV2026_rel hArgLen
  rw [← initCutSymFrameV2026_locals_length body] at hHolds
  exact execWithinStepsV2026_of_runsV2026
    (cutExecTreeV2026_sound hInv hFr hTree hCutBlock hCutCall hHolds)

/-- Bridge `cutExecTreeV2026` into `ExecStatefulWithinStepsV2026`. -/
theorem cutExecTreeV2026_execStatefulWithinSteps {body : CapturedMir}
    {cfg : CutConfigV2026} {fuel : Nat} {args : List Value}
    {mem : Memory} {callees : List CapturedMir} {tree : CutSymTreeV2026}
    {post : MirOutcome → Prop}
    {onCutBlock : BasicBlockIdx → StackFrame → Memory → Prop}
    {onCutCall :
      DefPath → List Value → Local → BasicBlockIdx → StackFrame → Memory → Prop}
    (hArgLen : length args = body.argCount)
    (hInv : CutEntryMemInvV2026 (length body.localDecls) mem)
    (hTree : cutExecTreeV2026 body cfg fuel (initCutSymFrameV2026 body) [] =
      .ok tree)
    (hCutBlock : ∀ bb fr m, onCutBlock bb fr m →
      RunsV2026 body post (stateV2026 fr m))
    (hCutCall : ∀ callee argVals dst tgt fr m,
      onCutCall callee argVals dst tgt fr m →
      RunsV2026 body post (stateV2026 fr m))
    (hHolds : CutSymTreeHoldsV2026 body args (length body.localDecls) post
      onCutBlock onCutCall tree
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        body args mem callees).memory) :
    ∃ bound : Nat,
      ExecStatefulWithinStepsV2026 body args mem callees post bound := by
  have hInvInit :
      CutEntryMemInvV2026 (length (initCutSymFrameV2026 body).locals)
        (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
          body args mem callees).memory := by
    rw [initCutSymFrameV2026_locals_length]
    cases callees with
    | nil => exact hInv
    | cons _ _ =>
      exact ⟨hInv.callStackNil, hInv.activeCalleeNone,
        hInv.borrowsCallerOwned, hInv.nextTagFresh⟩
  have hFr :
      CutSymFrameRelV2026 args
        (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
          body args mem callees).memory
        (length (initCutSymFrameV2026 body).locals)
        (initCutSymFrameV2026 body)
        (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
          body args mem callees).frame := by
    cases callees with
    | nil => exact initCutSymFrameV2026_rel hArgLen
    | cons _ _ => exact initCutSymFrameV2026_rel hArgLen
  rw [← initCutSymFrameV2026_locals_length body] at hHolds
  exact execStatefulWithinStepsV2026_of_runsV2026
    (cutExecTreeV2026_sound hInvInit hFr hTree hCutBlock hCutCall hHolds)

/-- Bridge `cutExecTreeV2026` into `MirWpConverges`. -/
theorem cutExecTreeV2026_mirWpConverges {body : CapturedMir}
    {cfg : CutConfigV2026} {fuel : Nat} {args : List Value}
    {sf : CutSymFrameV2026} {s : MachineState} {tree : CutSymTreeV2026}
    {post : MirOutcome → Prop}
    {onCutBlock : BasicBlockIdx → StackFrame → Memory → Prop}
    {onCutCall :
      DefPath → List Value → Local → BasicBlockIdx → StackFrame → Memory → Prop}
    (hInv : CutEntryMemInvV2026 (length sf.locals) s.memory)
    (hFrame : CutSymFrameRelV2026 args s.memory (length sf.locals) sf s.frame)
    (hTree : cutExecTreeV2026 body cfg fuel sf [] = .ok tree)
    (hCutBlock : ∀ bb fr mem, onCutBlock bb fr mem →
      RunsV2026 body post (stateV2026 fr mem))
    (hCutCall : ∀ callee argVals dst tgt fr mem,
      onCutCall callee argVals dst tgt fr mem →
      RunsV2026 body post (stateV2026 fr mem))
    (hHolds : CutSymTreeHoldsV2026 body args (length sf.locals) post
      onCutBlock onCutCall tree s.memory) :
    MirWpConverges body s post :=
  runsV2026_to_mirWpConverges
    (cutExecTreeV2026_sound hInv hFrame hTree hCutBlock hCutCall hHolds)

/-- Thin allow-listed `VerificationResult` bridge from `cutExecTreeV2026`
(inherits `Quot.sound` from
`Anneal.StepBound.verifyMirNoPanic_of_execWithinStepsV2026`). -/
theorem cutExecTreeV2026_verificationResult (c : Claim) {cfg : CutConfigV2026}
    {fuel : Nat} {tree : CutSymTreeV2026}
    (hTree : cutExecTreeV2026 c.body cfg fuel (initCutSymFrameV2026 c.body) [] =
      .ok tree)
    (hAll : ∀ args : List Value, c.pre args →
      length args = c.body.argCount ∧
      ∃ (onCutBlock : BasicBlockIdx → StackFrame → Memory → Prop)
        (onCutCall :
          DefPath → List Value → Local → BasicBlockIdx → StackFrame → Memory →
            Prop),
        (∀ bb fr mem, onCutBlock bb fr mem →
          RunsV2026 c.body (mirNormalPost (fun r _ => c.post args r))
            (stateV2026 fr mem)) ∧
        (∀ callee argVals dst tgt fr mem,
          onCutCall callee argVals dst tgt fr mem →
          RunsV2026 c.body (mirNormalPost (fun r _ => c.post args r))
            (stateV2026 fr mem)) ∧
        CutSymTreeHoldsV2026 c.body args (length c.body.localDecls)
          (mirNormalPost (fun r _ => c.post args r)) onCutBlock onCutCall tree
          (initMachineStateWithCallees c.body args c.callees).memory) :
    VerificationResult c :=
  verifyMirNoPanic_of_execWithinStepsV2026 c (fun args hPre => by
    let ⟨hLen, onCB, onCC, hCB, hCC, hH⟩ := hAll args hPre
    exact cutExecTreeV2026_execWithinSteps hLen hTree hCB hCC hH)

/-- Thin allow-listed `StatefulVerificationResult` bridge from
`cutExecTreeV2026` (inherits `Quot.sound` from
`Anneal.StepBound.verifyStatefulMirNoPanic_of_execWithinStepsV2026`). -/
theorem cutExecTreeV2026_statefulVerificationResult (c : StatefulClaim)
    {cfg : CutConfigV2026} {fuel : Nat} {tree : CutSymTreeV2026}
    (hTree : cutExecTreeV2026 c.body cfg fuel (initCutSymFrameV2026 c.body) [] =
      .ok tree)
    (hAll : ∀ (args : List Value) (mem : Memory), c.pre args mem →
      length args = c.body.argCount ∧
      CutEntryMemInvV2026 (length c.body.localDecls) mem ∧
      ∃ (onCutBlock : BasicBlockIdx → StackFrame → Memory → Prop)
        (onCutCall :
          DefPath → List Value → Local → BasicBlockIdx → StackFrame → Memory →
            Prop),
        (∀ bb fr m, onCutBlock bb fr m →
          RunsV2026 c.body (mirNormalPost (c.post args mem))
            (stateV2026 fr m)) ∧
        (∀ callee argVals dst tgt fr m,
          onCutCall callee argVals dst tgt fr m →
          RunsV2026 c.body (mirNormalPost (c.post args mem))
            (stateV2026 fr m)) ∧
        CutSymTreeHoldsV2026 c.body args (length c.body.localDecls)
          (mirNormalPost (c.post args mem)) onCutBlock onCutCall tree
          (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
            c.body args mem c.callees).memory) :
    StatefulVerificationResult c :=
  verifyStatefulMirNoPanic_of_execWithinStepsV2026 c (fun args mem hPre => by
    let ⟨hLen, hInv, onCB, onCC, hCB, hCC, hH⟩ := hAll args mem hPre
    exact cutExecTreeV2026_execStatefulWithinSteps hLen hInv hTree hCB hCC hH)

/-- Ergonomic one-shot discharge combinator for ANY 1-argument `V2026_06_01`
identity body (`fn f<T>(x: T) -> T { x }`) over arbitrary caller-owned `Memory`,
bundling exact return value, `ReturnMemGoalV2026`, non-dangling pointers, and
`HasEscapingRodataPtrV2026 = false` (pure `[propext]`-only!). -/
theorem cutExecV2026_identity_verified {body : CapturedMir} {fuel : Nat}
    {obs : List CutSymObligationV2026} {v : Value} {mem : Memory}
    (hArgCnt : body.argCount = 1)
    (hInv : CutEntryMemInvV2026 (length body.localDecls) mem)
    (hNoU : valueContainsUninit v = false)
    (hTree : cutExecTreeV2026 body CutConfigV2026.empty fuel
      (initCutSymFrameV2026 body) [] = .ok (.ret (.arg 0) obs))
    (hObs : cutObsHoldV2026 body [v] (length body.localDecls) obs mem
      (fun mEnd => mEnd = mem)) :
    RunsV2026 body
      (fun out =>
        out = .normal (v, mem) ∧
        ReturnMemGoalV2026 (fun _ => False) (length body.localDecls) mem mem
          True ∧
        ValueNoFrameDanglingPtrV2026 0 (length body.localDecls) mem v ∧
        HasEscapingRodataPtrV2026 mem.globals mem v = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        body [v] mem []) := by
  have hArgLen : length [v] = body.argCount := hArgCnt.symm
  have hFr :
      CutSymFrameRelV2026 [v] mem (length (initCutSymFrameV2026 body).locals)
        (initCutSymFrameV2026 body)
        (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
          body [v] mem []).frame :=
    initCutSymFrameV2026_rel hArgLen
  have hInv' : CutEntryMemInvV2026 (length (initCutSymFrameV2026 body).locals)
      mem := by
    rw [initCutSymFrameV2026_locals_length]; exact hInv
  have hNoDang :
      ValueNoFrameDanglingPtrV2026 0 (length body.localDecls) mem v :=
    (valueNoFrameDanglingPtr_of_entry_callerLocals hInv.callStackNil
      hInv.borrowsCallerOwned v).1
  have hNoRo : HasEscapingRodataPtrV2026 mem.globals mem v = false :=
    hasEscapingRodataPtr_entry_false mem.globals mem rfl v
  have hRetGoal :
      ReturnMemGoalV2026 (fun _ => False) (length body.localDecls) mem mem True := by
    have hDis := disableFrameBorrows_eq_of_callerOwned hInv.borrowsCallerOwned
    have hG :=
      ReturnMemGoalV2026.of_root_return (fun _ => False)
        (length body.localDecls) mem trivial
    rw [hDis] at hG
    exact hG
  have hHolds :
      CutSymTreeHoldsV2026 body [v] (length (initCutSymFrameV2026 body).locals)
        (fun out =>
          out = .normal (v, mem) ∧
          ReturnMemGoalV2026 (fun _ => False) (length body.localDecls) mem mem
            True ∧
          ValueNoFrameDanglingPtrV2026 0 (length body.localDecls) mem v ∧
          HasEscapingRodataPtrV2026 mem.globals mem v = false)
        (fun _ _ _ => False) (fun _ _ _ _ _ _ => False)
        (.ret (.arg 0) obs) mem := by
    rw [initCutSymFrameV2026_locals_length]
    refine cutObsHoldV2026_mono (fun mEnd hEq => ?_) hObs
    subst mEnd
    intro retVal hRel
    have hEqV : v = retVal := by
      injection (hRel : some v = some retVal)
    subst hEqV
    exact ⟨hNoU, rfl, hRetGoal, hNoDang, hNoRo⟩
  exact cutExecTreeV2026_sound hInv' hFr hTree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) hHolds

/-- Ergonomic one-shot discharge combinator for ANY `V2026_06_01` aggregate
constructor body returning `.aggregate vIdx fieldSvs` over arbitrary
caller-owned `Memory` (pure `[propext]`-only!). -/
theorem cutExecV2026_aggregate_verified {body : CapturedMir} {fuel : Nat}
    {vIdx : VariantIdx} {fieldSvs : List CutSymValV2026}
    {obs : List CutSymObligationV2026} {args : List Value} {mem : Memory}
    (hArgLen : length args = body.argCount)
    (hInv : CutEntryMemInvV2026 (length body.localDecls) mem)
    (hTree : cutExecTreeV2026 body CutConfigV2026.empty fuel
      (initCutSymFrameV2026 body) [] =
      .ok (.ret (.aggregate vIdx fieldSvs) obs))
    (hObs : cutObsHoldV2026 body args (length body.localDecls) obs mem
      (fun mEnd => mEnd = mem))
    (hFields : ∀ vs,
      CutSymValListRelV2026 args mem (length body.localDecls) fieldSvs vs →
      valueListContainsUninit vs = false) :
    RunsV2026 body
      (fun out =>
        ∃ vs,
          CutSymValListRelV2026 args mem (length body.localDecls) fieldSvs vs ∧
          out = .normal (.aggregate vIdx vs, mem) ∧
          ReturnMemGoalV2026 (fun _ => False) (length body.localDecls) mem mem
            True ∧
          ValueNoFrameDanglingPtrV2026 0 (length body.localDecls) mem
            (.aggregate vIdx vs) ∧
          HasEscapingRodataPtrV2026 mem.globals mem (.aggregate vIdx vs) = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        body args mem []) := by
  have hFr :
      CutSymFrameRelV2026 args mem (length (initCutSymFrameV2026 body).locals)
        (initCutSymFrameV2026 body)
        (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
          body args mem []).frame :=
    initCutSymFrameV2026_rel hArgLen
  have hInv' : CutEntryMemInvV2026 (length (initCutSymFrameV2026 body).locals)
      mem := by
    rw [initCutSymFrameV2026_locals_length]; exact hInv
  have hRetGoal :
      ReturnMemGoalV2026 (fun _ => False) (length body.localDecls) mem mem True := by
    have hDis := disableFrameBorrows_eq_of_callerOwned hInv.borrowsCallerOwned
    have hG :=
      ReturnMemGoalV2026.of_root_return (fun _ => False)
        (length body.localDecls) mem trivial
    rw [hDis] at hG
    exact hG
  have hHolds :
      CutSymTreeHoldsV2026 body args (length (initCutSymFrameV2026 body).locals)
        (fun out =>
          ∃ vs,
            CutSymValListRelV2026 args mem (length body.localDecls) fieldSvs vs ∧
            out = .normal (.aggregate vIdx vs, mem) ∧
            ReturnMemGoalV2026 (fun _ => False) (length body.localDecls) mem mem
              True ∧
            ValueNoFrameDanglingPtrV2026 0 (length body.localDecls) mem
              (.aggregate vIdx vs) ∧
            HasEscapingRodataPtrV2026 mem.globals mem (.aggregate vIdx vs) =
              false)
        (fun _ _ _ => False) (fun _ _ _ _ _ _ => False)
        (.ret (.aggregate vIdx fieldSvs) obs) mem := by
    rw [initCutSymFrameV2026_locals_length]
    refine cutObsHoldV2026_mono (fun mEnd hEq => ?_) hObs
    subst mEnd
    intro retVal hRel
    let ⟨vs, hEqAgg, hVsRel⟩ := hRel
    subst hEqAgg
    have hNoU : valueContainsUninit (.aggregate vIdx vs) = false :=
      hFields vs hVsRel
    have hNoDang :
        ValueNoFrameDanglingPtrV2026 0 (length body.localDecls) mem
          (.aggregate vIdx vs) :=
      (valueNoFrameDanglingPtr_of_entry_callerLocals hInv.callStackNil
        hInv.borrowsCallerOwned (.aggregate vIdx vs)).1
    have hNoRo :
        HasEscapingRodataPtrV2026 mem.globals mem (.aggregate vIdx vs) = false :=
      hasEscapingRodataPtr_entry_false mem.globals mem rfl (.aggregate vIdx vs)
    exact ⟨hNoU, vs, hVsRel, rfl, hRetGoal, hNoDang, hNoRo⟩
  exact cutExecTreeV2026_sound hInv' hFr hTree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) hHolds

/-! ## Part IV: Real `zerocopy` First-Customer & Negative Canaries -/

/-! ### Shared `V2026_06_01` Canary Layouts & MIR Builders -/

private def canaryU8Layout : TypeLayout :=
  { size := { bytes := 1 }
    align := { bytes := 1 }
    backendRepr :=
      .scalar (.initialized (.int 8 false) { start := 0, end_ := 255 })
    fields := .primitive
    variants := .single 0
    isUninhabited := false }

private def canaryUnitLayout : TypeLayout :=
  { size := { bytes := 0 }
    align := { bytes := 1 }
    backendRepr := .memory
    fields := .primitive
    variants := .single 0
    isUninhabited := false }

private def canaryU32Layout : TypeLayout :=
  { size := { bytes := 4 }
    align := { bytes := 4 }
    backendRepr :=
      .scalar (.initialized (.int 32 false) { start := 0, end_ := 4294967295 })
    fields := .primitive
    variants := .single 0
    isUninhabited := false }

private def canaryU64Layout : TypeLayout :=
  { size := { bytes := 8 }
    align := { bytes := 8 }
    backendRepr :=
      .scalar
        (.initialized (.int 64 false)
          { start := 0, end_ := 18446744073709551615 })
    fields := .primitive
    variants := .single 0
    isUninhabited := false }

private def canaryI8Layout : TypeLayout :=
  { size := { bytes := 1 }
    align := { bytes := 1 }
    backendRepr :=
      .scalar (.initialized (.int 8 true) { start := 0, end_ := 255 })
    fields := .primitive
    variants := .single 0
    isUninhabited := false }

private def canaryBoolLayout : TypeLayout :=
  { size := { bytes := 1 }
    align := { bytes := 1 }
    backendRepr :=
      .scalar (.initialized (.int 8 false) { start := 0, end_ := 1 })
    fields := .primitive
    variants := .single 0
    isUninhabited := false }

private def canaryThinPtrLayout : TypeLayout :=
  { size := { bytes := 8 }
    align := { bytes := 8 }
    backendRepr :=
      .scalar
        (.initialized (.pointer 0)
          { start := 1, end_ := 18446744073709551615 })
    fields := .primitive
    variants := .single 0
    isUninhabited := false }

private def canaryWideSliceLayout : TypeLayout :=
  { size := { bytes := 16 }
    align := { bytes := 8 }
    backendRepr :=
      .scalarPair
        (.initialized (.pointer 0)
          { start := 1, end_ := 18446744073709551615 })
        (.initialized (.int 64 false)
          { start := 0, end_ := 9223372036854775807 })
    fields := .primitive
    variants := .single 0
    isUninhabited := false }

private def canaryPairU8U32Layout : TypeLayout :=
  { size := { bytes := 8 }
    align := { bytes := 4 }
    backendRepr := .memory
    fields := .arbitrary [{ bytes := 4 }, { bytes := 0 }] [1, 0]
    variants := .single 0
    isUninhabited := false }

private def canaryArr4U8Layout : TypeLayout :=
  { size := { bytes := 4 }
    align := { bytes := 1 }
    backendRepr := .memory
    fields := .array { bytes := 1 } 4
    variants := .single 0
    isUninhabited := false }

private def canaryLayouts : LayoutTable :=
  { pointerBits := 64
    isLittleEndian := true
    entries :=
      [ canaryU8Layout, canaryUnitLayout, canaryU32Layout, canaryU64Layout
      , canaryI8Layout, canaryBoolLayout, canaryThinPtrLayout
      , canaryWideSliceLayout, canaryPairU8U32Layout, canaryArr4U8Layout ] }

private def canaryU8Ty : Ty := { kind := .uint .u8, layoutIdx := 0 }
private def canaryUnitTy : Ty := { kind := .tuple [], layoutIdx := 1 }
private def canaryU32Ty : Ty := { kind := .uint .u32, layoutIdx := 2 }
private def canaryU64Ty : Ty := { kind := .uint .u64, layoutIdx := 3 }
private def canaryI8Ty : Ty := { kind := .int .i8, layoutIdx := 4 }
private def canaryBoolTy : Ty := { kind := .bool, layoutIdx := 5 }
private def canaryCharTy : Ty := { kind := .char, layoutIdx := 2 }
private def canaryRefU8Ty : Ty :=
  { kind := .ref .not (.uint .u8), layoutIdx := 6 }
private def canaryRefMutU8Ty : Ty :=
  { kind := .ref .mut (.uint .u8), layoutIdx := 6 }
private def canaryRefSliceU8Ty : Ty :=
  { kind := .ref .not (.slice (.uint .u8)), layoutIdx := 7 }
private def canaryRefMutSliceU8Ty : Ty :=
  { kind := .ref .mut (.slice (.uint .u8)), layoutIdx := 7 }
private def canaryOptionRefU8Ty : Ty :=
  { kind := .adt "core::option::Option" [.ref .not (.uint .u8)], layoutIdx := 6 }
private def canaryPairU8U32Ty : Ty :=
  { kind := .tuple [.uint .u8, .uint .u32], layoutIdx := 8 }
private def canaryArr4U8Ty : Ty :=
  { kind := .array (.uint .u8) 4, layoutIdx := 9 }

private def canaryDecl (name : String) (ty : Ty) : LocalDecl :=
  { mutability := .mut, ty := ty, debugName := some name }

private def canaryPlace (lid : Local) : Place :=
  { local_ := lid, projection := [] }

private def canaryStmt (k : StatementKind) : Statement :=
  { kind := k, span := "zerocopy_canary" }

private def canaryTerm (k : TerminatorKind) : Terminator :=
  { kind := k, span := "zerocopy_canary" }

private def canaryFnAbi : FnAbi :=
  { args := []
    ret := { layout := canaryUnitLayout, mode := .ignore }
    conv := .rust
    canUnwind := false }

private def mkCanaryBody (path : DefPath) (argCnt : Nat)
    (decls : List LocalDecl) (bbs : List BasicBlockData)
    (phase : MirPhaseTag := .runtimePostCleanup) : CapturedMir :=
  { defPath := path
    phase := phase
    role := .subject
    argCount := argCnt
    localDecls := decls
    basicBlocks := bbs
    fnAbi := canaryFnAbi
    layouts := canaryLayouts
    allocations := [] }

/-! ### Canary Family 1: `zerocopy::util::must_use::<T>` Identities (9 Types) -/

/-- Canonical `V2026_06_01` `CapturedMir` body for `zerocopy::util::must_use<T>`
(`_0 = move _1; return_`) parameterized by monomorphized `Ty`. -/
def canaryMustUseBody (suffix : String) (ty : Ty) : CapturedMir :=
  mkCanaryBody ("zerocopy::util::must_use::<" ++ suffix ++ ">") 1
    [canaryDecl "_0" ty, canaryDecl "x" ty]
    [ { statements :=
          [canaryStmt (.assign (canaryPlace 0) (.use (.move (canaryPlace 1))))]
        terminator := canaryTerm .return_
        isCleanup := false } ]

private theorem canary_mustUse_verified_generic (suffix : String) (ty : Ty)
    (hValOk : ∀ v : Value,
      validateLoadedValue canaryLayouts
        [canaryDecl "_0" ty, canaryDecl "x" ty]
        (.move (canaryPlace 1)) v = true)
    (v : Value) (mem : Memory)
    (hInv : CutEntryMemInvV2026 2 mem)
    (hNoU : valueContainsUninit v = false) :
    RunsV2026 (canaryMustUseBody suffix ty)
      (fun out =>
        out = .normal (v, mem) ∧
        ReturnMemGoalV2026 (fun _ => False) 2 mem mem True ∧
        ValueNoFrameDanglingPtrV2026 0 2 mem v ∧
        HasEscapingRodataPtrV2026 mem.globals mem v = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        (canaryMustUseBody suffix ty) [v] mem []) := by
  refine cutExecV2026_identity_verified (fuel := 6)
    (obs := [.nonUninit (.arg 0), .validLoaded (.move (canaryPlace 1)) (.arg 0)])
    rfl hInv hNoU rfl ?_
  refine ⟨fun w hW => ?_, fun w hW => ?_, rfl⟩
  · have hEq : v = w := by injection (hW : some v = some w)
    subst hEq; exact hNoU
  · have hEq : v = w := by injection (hW : some v = some w)
    subst hEq; exact hValOk v

/-- Canary 1a (`u64` identity): `zerocopy::util::must_use::<u64>`. -/
theorem canary_identity_u64 (n : Nat) (mem : Memory)
    (hInv : CutEntryMemInvV2026 2 mem) :
    RunsV2026 (canaryMustUseBody "u64" canaryU64Ty)
      (fun out =>
        out = .normal (.scalar ⟨n, 8⟩, mem) ∧
        ReturnMemGoalV2026 (fun _ => False) 2 mem mem True ∧
        ValueNoFrameDanglingPtrV2026 0 2 mem (.scalar ⟨n, 8⟩) ∧
        HasEscapingRodataPtrV2026 mem.globals mem (.scalar ⟨n, 8⟩) = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        (canaryMustUseBody "u64" canaryU64Ty) [.scalar ⟨n, 8⟩] mem []) :=
  canary_mustUse_verified_generic "u64" canaryU64Ty (fun _ => rfl)
    (.scalar ⟨n, 8⟩) mem hInv rfl

/-- Canary 1b (`i8` identity): `zerocopy::util::must_use::<i8>`. -/
theorem canary_identity_i8 (n : Nat) (mem : Memory)
    (hInv : CutEntryMemInvV2026 2 mem) :
    RunsV2026 (canaryMustUseBody "i8" canaryI8Ty)
      (fun out =>
        out = .normal (.scalar ⟨n, 1⟩, mem) ∧
        ReturnMemGoalV2026 (fun _ => False) 2 mem mem True ∧
        ValueNoFrameDanglingPtrV2026 0 2 mem (.scalar ⟨n, 1⟩) ∧
        HasEscapingRodataPtrV2026 mem.globals mem (.scalar ⟨n, 1⟩) = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        (canaryMustUseBody "i8" canaryI8Ty) [.scalar ⟨n, 1⟩] mem []) :=
  canary_mustUse_verified_generic "i8" canaryI8Ty (fun _ => rfl)
    (.scalar ⟨n, 1⟩) mem hInv rfl

/-- Canary 1c (`()` identity): `zerocopy::util::must_use::<()>`. -/
theorem canary_identity_unit (mem : Memory)
    (hInv : CutEntryMemInvV2026 2 mem) :
    RunsV2026 (canaryMustUseBody "()" canaryUnitTy)
      (fun out =>
        out = .normal (.unit, mem) ∧
        ReturnMemGoalV2026 (fun _ => False) 2 mem mem True ∧
        ValueNoFrameDanglingPtrV2026 0 2 mem .unit ∧
        HasEscapingRodataPtrV2026 mem.globals mem .unit = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        (canaryMustUseBody "()" canaryUnitTy) [.unit] mem []) :=
  canary_mustUse_verified_generic "()" canaryUnitTy (fun _ => rfl)
    .unit mem hInv rfl

/-- Canary 1d (`&u8` identity): `zerocopy::util::must_use::<&u8>` over
arbitrary caller-owned `Memory` (works for both global and caller-local
borrow-table pointers). -/
theorem canary_identity_ref_u8 (p : ProvenancePtr) (mem : Memory)
    (hInv : CutEntryMemInvV2026 2 mem) :
    RunsV2026 (canaryMustUseBody "&u8" canaryRefU8Ty)
      (fun out =>
        out = .normal (.ptr p 8, mem) ∧
        ReturnMemGoalV2026 (fun _ => False) 2 mem mem True ∧
        ValueNoFrameDanglingPtrV2026 0 2 mem (.ptr p 8) ∧
        HasEscapingRodataPtrV2026 mem.globals mem (.ptr p 8) = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        (canaryMustUseBody "&u8" canaryRefU8Ty) [.ptr p 8] mem []) :=
  canary_mustUse_verified_generic "&u8" canaryRefU8Ty (fun _ => rfl)
    (.ptr p 8) mem hInv rfl

/-- Canary 1e (`&mut u8` identity): `zerocopy::util::must_use::<&mut u8>`. -/
theorem canary_identity_ref_mut_u8 (p : ProvenancePtr) (mem : Memory)
    (hInv : CutEntryMemInvV2026 2 mem) :
    RunsV2026 (canaryMustUseBody "&mut u8" canaryRefMutU8Ty)
      (fun out =>
        out = .normal (.ptr p 8, mem) ∧
        ReturnMemGoalV2026 (fun _ => False) 2 mem mem True ∧
        ValueNoFrameDanglingPtrV2026 0 2 mem (.ptr p 8) ∧
        HasEscapingRodataPtrV2026 mem.globals mem (.ptr p 8) = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        (canaryMustUseBody "&mut u8" canaryRefMutU8Ty) [.ptr p 8] mem []) :=
  canary_mustUse_verified_generic "&mut u8" canaryRefMutU8Ty (fun _ => rfl)
    (.ptr p 8) mem hInv rfl

/-- Canary 1f (`&[u8]` wide-pointer identity):
`zerocopy::util::must_use::<&[u8]>`. -/
theorem canary_identity_ref_slice_u8 (p : ProvenancePtr) (len : Nat)
    (mem : Memory) (hInv : CutEntryMemInvV2026 2 mem) :
    let v : Value := .aggregate 0 [.ptr p 8, .scalar ⟨len, 8⟩]
    RunsV2026 (canaryMustUseBody "&[u8]" canaryRefSliceU8Ty)
      (fun out =>
        out = .normal (v, mem) ∧
        ReturnMemGoalV2026 (fun _ => False) 2 mem mem True ∧
        ValueNoFrameDanglingPtrV2026 0 2 mem v ∧
        HasEscapingRodataPtrV2026 mem.globals mem v = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        (canaryMustUseBody "&[u8]" canaryRefSliceU8Ty) [v] mem []) :=
  canary_mustUse_verified_generic "&[u8]" canaryRefSliceU8Ty (fun _ => rfl)
    (.aggregate 0 [.ptr p 8, .scalar ⟨len, 8⟩]) mem hInv rfl

/-- Canary 1g (`Option<&u8>` identity — both `None` and `Some(p)`):
`zerocopy::util::must_use::<Option<&u8>>`. -/
theorem canary_identity_option_ref_u8 (optP : Option ProvenancePtr)
    (mem : Memory) (hInv : CutEntryMemInvV2026 2 mem) :
    let v : Value :=
      match optP with
      | none => .aggregate 0 []
      | some p => .aggregate 1 [.ptr p 8]
    RunsV2026 (canaryMustUseBody "Option<&u8>" canaryOptionRefU8Ty)
      (fun out =>
        out = .normal (v, mem) ∧
        ReturnMemGoalV2026 (fun _ => False) 2 mem mem True ∧
        ValueNoFrameDanglingPtrV2026 0 2 mem v ∧
        HasEscapingRodataPtrV2026 mem.globals mem v = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        (canaryMustUseBody "Option<&u8>" canaryOptionRefU8Ty) [v] mem []) := by
  cases optP with
  | none =>
    exact canary_mustUse_verified_generic "Option<&u8>" canaryOptionRefU8Ty
      (fun _ => rfl) (.aggregate 0 []) mem hInv rfl
  | some p =>
    exact canary_mustUse_verified_generic "Option<&u8>" canaryOptionRefU8Ty
      (fun _ => rfl) (.aggregate 1 [.ptr p 8]) mem hInv rfl

/-- Canary 1h (`(u8, u32)` tuple identity):
`zerocopy::util::must_use::<(u8, u32)>`. -/
theorem canary_identity_tuple_u8_u32 (a b : Nat) (mem : Memory)
    (hInv : CutEntryMemInvV2026 2 mem) :
    let v : Value := .aggregate 0 [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩]
    RunsV2026 (canaryMustUseBody "(u8, u32)" canaryPairU8U32Ty)
      (fun out =>
        out = .normal (v, mem) ∧
        ReturnMemGoalV2026 (fun _ => False) 2 mem mem True ∧
        ValueNoFrameDanglingPtrV2026 0 2 mem v ∧
        HasEscapingRodataPtrV2026 mem.globals mem v = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        (canaryMustUseBody "(u8, u32)" canaryPairU8U32Ty) [v] mem []) :=
  canary_mustUse_verified_generic "(u8, u32)" canaryPairU8U32Ty (fun _ => rfl)
    (.aggregate 0 [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩]) mem hInv rfl

/-- Canary 1i (`[u8; 4]` array identity):
`zerocopy::util::must_use::<[u8; 4]>`. -/
theorem canary_identity_array_u8_4 (b0 b1 b2 b3 : Nat) (mem : Memory)
    (hInv : CutEntryMemInvV2026 2 mem) :
    let v : Value :=
      .aggregate 0
        [.scalar ⟨b0, 1⟩, .scalar ⟨b1, 1⟩, .scalar ⟨b2, 1⟩, .scalar ⟨b3, 1⟩]
    RunsV2026 (canaryMustUseBody "[u8; 4]" canaryArr4U8Ty)
      (fun out =>
        out = .normal (v, mem) ∧
        ReturnMemGoalV2026 (fun _ => False) 2 mem mem True ∧
        ValueNoFrameDanglingPtrV2026 0 2 mem v ∧
        HasEscapingRodataPtrV2026 mem.globals mem v = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        (canaryMustUseBody "[u8; 4]" canaryArr4U8Ty) [v] mem []) :=
  canary_mustUse_verified_generic "[u8; 4]" canaryArr4U8Ty (fun _ => rfl)
    (.aggregate 0
      [.scalar ⟨b0, 1⟩, .scalar ⟨b1, 1⟩, .scalar ⟨b2, 1⟩, .scalar ⟨b3, 1⟩])
    mem hInv rfl

/-- Canary 1j (`bool` identity): `zerocopy::util::must_use::<bool>`, exercising
the non-trivial `.bool` branch of `validateLoadedValue` (bits must be `0` or
`1`). -/
theorem canary_identity_bool (b : Bool) (mem : Memory)
    (hInv : CutEntryMemInvV2026 2 mem) :
    let v : Value := .scalar ⟨match b with | true => 1 | false => 0, 1⟩
    RunsV2026 (canaryMustUseBody "bool" canaryBoolTy)
      (fun out =>
        out = .normal (v, mem) ∧
        ReturnMemGoalV2026 (fun _ => False) 2 mem mem True ∧
        ValueNoFrameDanglingPtrV2026 0 2 mem v ∧
        HasEscapingRodataPtrV2026 mem.globals mem v = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        (canaryMustUseBody "bool" canaryBoolTy) [v] mem []) := by
  intro v
  refine cutExecV2026_identity_verified (fuel := 6)
    (obs := [.nonUninit (.arg 0), .validLoaded (.move (canaryPlace 1)) (.arg 0)])
    rfl hInv rfl rfl ?_
  refine ⟨fun w hW => ?_, fun w hW => ?_, rfl⟩
  · have hEq : v = w := by injection (hW : some v = some w)
    subst hEq; rfl
  · have hEq : v = w := by injection (hW : some v = some w)
    subst hEq
    cases b <;> rfl

/-- Canary 1k (`char` identity): `zerocopy::util::must_use::<char>`, exercising
the non-trivial `.char` branch of `validateLoadedValue` (`sizeBytes = 4` and
`isValidCharCode c = true`). -/
theorem canary_identity_char (c : Nat) (hValid : isValidCharCode c = true)
    (mem : Memory) (hInv : CutEntryMemInvV2026 2 mem) :
    let v : Value := .scalar ⟨c, 4⟩
    RunsV2026 (canaryMustUseBody "char" canaryCharTy)
      (fun out =>
        out = .normal (v, mem) ∧
        ReturnMemGoalV2026 (fun _ => False) 2 mem mem True ∧
        ValueNoFrameDanglingPtrV2026 0 2 mem v ∧
        HasEscapingRodataPtrV2026 mem.globals mem v = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        (canaryMustUseBody "char" canaryCharTy) [v] mem []) := by
  intro v
  refine cutExecV2026_identity_verified (fuel := 6)
    (obs := [.nonUninit (.arg 0), .validLoaded (.move (canaryPlace 1)) (.arg 0)])
    rfl hInv rfl rfl ?_
  refine ⟨fun w hW => ?_, fun w hW => ?_, rfl⟩
  · have hEq : v = w := by injection (hW : some v = some w)
    subst hEq; rfl
  · have hEq : v = w := by injection (hW : some v = some w)
    subst hEq
    exact hValid

/-- Thin end-to-end `VerificationResult` canary for `must_use::<u64>`
(allow-listed `Quot.sound` bridge via `cutExecTreeV2026_verificationResult`). -/
theorem canary_identity_u64_verificationResult :
    VerificationResult
      { body := canaryMustUseBody "u64" canaryU64Ty
        pre := fun args => ∃ n : Nat, args = [.scalar ⟨n, 8⟩]
        post := fun args ret =>
          ∀ n : Nat, args = [.scalar ⟨n, 8⟩] → ret = .scalar ⟨n, 8⟩ } := by
  refine cutExecTreeV2026_verificationResult
    (cfg := CutConfigV2026.empty) (fuel := 6)
    (tree := .ret (.arg 0)
      [.nonUninit (.arg 0), .validLoaded (.move (canaryPlace 1)) (.arg 0)])
    _ rfl (fun args hPre => ?_)
  let ⟨n, hArgs⟩ := hPre
  subst hArgs
  refine ⟨rfl, fun _ _ _ => False, fun _ _ _ _ _ _ => False,
    fun _ _ _ h => False.elim h, fun _ _ _ _ _ _ h => False.elim h, ?_⟩
  refine ⟨fun w hW => ?_, fun _ _ => rfl, fun ret hRet => ?_⟩
  · have hEq : Value.scalar ⟨n, 8⟩ = w := by injection hW
    subst hEq; rfl
  · have hEq : Value.scalar ⟨n, 8⟩ = ret := by injection hRet
    subst hEq
    exact ⟨rfl, fun _ hEqA => by injection hEqA⟩

/-- Thin end-to-end `StatefulVerificationResult` canary for `must_use::<&u8>`
over arbitrary caller-owned `Memory` (allow-listed `Quot.sound` bridge via
`cutExecTreeV2026_statefulVerificationResult`). -/
theorem canary_identity_ref_u8_statefulVerificationResult :
    StatefulVerificationResult
      { body := canaryMustUseBody "&u8" canaryRefU8Ty
        pre := fun args mem =>
          (∃ p : ProvenancePtr, args = [.ptr p 8]) ∧
          CutEntryMemInvV2026 2 mem
        post := fun args mem ret mem' =>
          (∀ p, args = [.ptr p 8] → ret = .ptr p 8) ∧
          mem' = mem ∧
          ValueNoFrameDanglingPtrV2026 0 2 mem' ret ∧
          HasEscapingRodataPtrV2026 mem.globals mem' ret = false } := by
  refine cutExecTreeV2026_statefulVerificationResult
    (cfg := CutConfigV2026.empty) (fuel := 6)
    (tree := .ret (.arg 0)
      [.nonUninit (.arg 0), .validLoaded (.move (canaryPlace 1)) (.arg 0)])
    _ rfl (fun args mem hPre => ?_)
  let ⟨⟨p, hArgs⟩, hInv⟩ := hPre
  subst hArgs
  refine ⟨rfl, hInv, fun _ _ _ => False, fun _ _ _ _ _ _ => False,
    fun _ _ _ h => False.elim h, fun _ _ _ _ _ _ h => False.elim h, ?_⟩
  refine ⟨fun w hW => ?_, fun _ _ => rfl, fun ret hRet => ?_⟩
  · have hEq : Value.ptr p 8 = w := by injection hW
    subst hEq; rfl
  · have hEq : Value.ptr p 8 = ret := by injection hRet
    subst hEq
    exact ⟨rfl,
      (fun _ hA => by injection hA),
      rfl,
      (valueNoFrameDanglingPtr_of_entry_callerLocals hInv.callStackNil
        hInv.borrowsCallerOwned (.ptr p 8)).1,
      hasEscapingRodataPtr_entry_false mem.globals mem rfl (.ptr p 8)⟩

/-! ### Canary Family 2: Aggregate Constructor `(u8, u32)` Lifecycle -/

/-- Concrete `V2026_06_01` `CapturedMir` body for
`mk_pair(a: u8, b: u32) -> (u8, u32)` exercising `StorageLive`, `Nop`, `Copy`,
`Move`, `Aggregate(tuple)`, `StorageDead`, `Goto`, and `Return`. -/
def canaryMkPairBody : CapturedMir :=
  mkCanaryBody "canary::mk_pair" 2
    [ canaryDecl "_0" canaryPairU8U32Ty
    , canaryDecl "a" canaryU8Ty
    , canaryDecl "b" canaryU32Ty
    , canaryDecl "tmp" canaryU8Ty ]
    [ { statements :=
          [ canaryStmt (.storageLive 3)
          , canaryStmt .nop
          , canaryStmt (.assign (canaryPlace 3) (.use (.copy (canaryPlace 1))))
          , canaryStmt (.assign (canaryPlace 0)
              (.aggregate .tuple
                [.move (canaryPlace 3), .copy (canaryPlace 2)]))
          , canaryStmt (.storageDead 3) ]
        terminator := canaryTerm (.goto 1)
        isCleanup := false }
    , { statements := []
        terminator := canaryTerm .return_
        isCleanup := false } ]

/-- Stage A produces the exact symbolic tuple tree by kernel `rfl`. -/
theorem canary_mkPair_tree :
    cutExecTreeV2026 canaryMkPairBody CutConfigV2026.empty 10
      (initCutSymFrameV2026 canaryMkPairBody) [] =
      .ok (.ret (.aggregate 0 [.arg 0, .arg 1])
        [ .nonUninit (.arg 0)
        , .validLoaded (.copy (canaryPlace 1)) (.arg 0)
        , .nonUninit (.arg 0)
        , .nonUninit (.arg 1) ]) := rfl

/-- Canary 2: `(u8, u32)` aggregate constructor verified over arbitrary
caller-owned `Memory` via `cutExecV2026_aggregate_verified`. -/
theorem canary_mkPair_verified (a b : Nat) (mem : Memory)
    (hInv : CutEntryMemInvV2026 4 mem) :
    RunsV2026 canaryMkPairBody
      (fun out =>
        out = .normal (.aggregate 0 [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩], mem) ∧
        ReturnMemGoalV2026 (fun _ => False) 4 mem mem True ∧
        ValueNoFrameDanglingPtrV2026 0 4 mem
          (.aggregate 0 [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩]) ∧
        HasEscapingRodataPtrV2026 mem.globals mem
          (.aggregate 0 [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩]) = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryMkPairBody [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩] mem []) := by
  have hRuns := cutExecV2026_aggregate_verified (body := canaryMkPairBody)
    (fuel := 10) (args := [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩]) (mem := mem)
    rfl hInv canary_mkPair_tree
    (by
      refine ⟨fun w hW => ?_, fun _ _ => rfl, fun w hW => ?_,
        fun w hW => ?_, rfl⟩
      · have hEq : Value.scalar ⟨a, 1⟩ = w := by injection hW
        subst hEq; rfl
      · have hEq : Value.scalar ⟨a, 1⟩ = w := by injection hW
        subst hEq; rfl
      · have hEq : Value.scalar ⟨b, 4⟩ = w := by injection hW
        subst hEq; rfl)
    (fun vs hVs => by
      let ⟨v0, rest1, hEq1, hR0, hVs1⟩ := hVs
      let ⟨v1, rest2, hEq2, hR1, hVs2⟩ := hVs1
      have hNil : rest2 = [] := hVs2
      have h0 : Value.scalar ⟨a, 1⟩ = v0 := by injection hR0
      have h1 : Value.scalar ⟨b, 4⟩ = v1 := by injection hR1
      subst hEq1; subst hEq2; subst hNil; subst h0; subst h1; rfl)
  refine runsV2026_mono (fun out hOut => ?_) hRuns
  let ⟨vs, hVs, hNorm, hMemG, hNoD, hNoR⟩ := hOut
  let ⟨v0, rest1, hEq1, hR0, hVs1⟩ := hVs
  let ⟨v1, rest2, hEq2, hR1, hVs2⟩ := hVs1
  have hNil : rest2 = [] := hVs2
  have h0 : Value.scalar ⟨a, 1⟩ = v0 := by injection hR0
  have h1 : Value.scalar ⟨b, 4⟩ = v1 := by injection hR1
  subst hEq1; subst hEq2; subst hNil; subst h0; subst h1
  exact ⟨hNorm, hMemG, hNoD, hNoR⟩

/-- Concrete `V2026_06_01` `CapturedMir` body for
`wrap_some_ref(x: &u8) -> Option<&u8>`: constructs an `AggregateKind.adt`
variant `1` (`Option::Some`) holding caller reference `x`. -/
def canaryWrapSomeRefBody : CapturedMir :=
  mkCanaryBody "canary::wrap_some_ref" 1
    [ canaryDecl "_0" canaryOptionRefU8Ty
    , canaryDecl "x" canaryRefU8Ty ]
    [ { statements :=
          [ canaryStmt (.assign (canaryPlace 0)
              (.aggregate (.adt "core::option::Option" 1 none)
                [.move (canaryPlace 1)])) ]
        terminator := canaryTerm .return_
        isCleanup := false } ]

theorem canary_wrapSomeRef_tree :
    cutExecTreeV2026 canaryWrapSomeRefBody CutConfigV2026.empty 6
      (initCutSymFrameV2026 canaryWrapSomeRefBody) [] =
      .ok (.ret (.aggregate 1 [.arg 0]) [.nonUninit (.arg 0)]) := rfl

/-- Canary 2b: ADT aggregate constructor `Option::Some(&u8)` (non-zero variant
`vIdx = 1`) verified over arbitrary caller-owned `Memory` via
`cutExecV2026_aggregate_verified`, bridging to the list-level confinement
predicates `ValuesNoFrameDanglingPtrV2026` and
`valuesHaveEscapingRodataPtrV2026`. -/
theorem canary_wrapSomeRef_verified (p : ProvenancePtr) (mem : Memory)
    (hInv : CutEntryMemInvV2026 2 mem) :
    RunsV2026 canaryWrapSomeRefBody
      (fun out =>
        out = .normal (.aggregate 1 [.ptr p 8], mem) ∧
        ReturnMemGoalV2026 (fun _ => False) 2 mem mem True ∧
        ValuesNoFrameDanglingPtrV2026 0 2 mem [.ptr p 8] ∧
        valuesHaveEscapingRodataPtrV2026 mem.globals mem [.ptr p 8] = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryWrapSomeRefBody [.ptr p 8] mem []) := by
  have hRuns := cutExecV2026_aggregate_verified (body := canaryWrapSomeRefBody)
    (fuel := 6) (args := [.ptr p 8]) (mem := mem) rfl hInv
    canary_wrapSomeRef_tree
    (by
      refine ⟨fun w hW => ?_, rfl⟩
      have hEq : Value.ptr p 8 = w := by injection hW
      subst hEq; rfl)
    (by
      intro vs hVs
      let ⟨v0, vt, hEq, h0, hT⟩ := hVs
      have h0Eq : Value.ptr p 8 = v0 := by injection h0
      have hTEq : vt = [] := hT
      subst hEq; subst h0Eq; subst hTEq; rfl)
  refine runsV2026_mono (fun out h => ?_) hRuns
  let ⟨vs, hVs, hOut, hGoal, hNoDang, hNoRo⟩ := h
  let ⟨v0, vt, hEq, h0, hT⟩ := hVs
  have h0Eq : Value.ptr p 8 = v0 := by injection h0
  have hTEq : vt = [] := hT
  subst hEq; subst h0Eq; subst hTEq
  exact ⟨hOut, hGoal,
    valueNoFrameDanglingPtr_aggregate_iff_values.mp hNoDang,
    by rw [← hasEscapingRodataPtr_aggregate_eq_values mem.globals mem 1]; exact hNoRo⟩

/-! ### Canary Family 3: Reference Reborrow (`&u8` Deref-Reborrow) -/

/-- Concrete `V2026_06_01` `CapturedMir` body for `reborrow_u8(x: &u8) -> &u8`:
`_2 = &(*_1); _0 = move _2; return_`. -/
def canaryReborrowU8Body : CapturedMir :=
  mkCanaryBody "canary::reborrow_u8" 1
    [ canaryDecl "_0" canaryRefU8Ty
    , canaryDecl "x" canaryRefU8Ty
    , canaryDecl "rb" canaryRefU8Ty ]
    [ { statements :=
          [ canaryStmt (.storageLive 2)
          , canaryStmt (.assign (canaryPlace 2)
              (.ref .shared { local_ := 1, projection := [.deref] }))
          , canaryStmt (.assign (canaryPlace 0) (.use (.move (canaryPlace 2))))
          , canaryStmt (.storageDead 2) ]
        terminator := canaryTerm .return_
        isCleanup := false } ]

/-- Stage A produces the exact `.reborrow .not (.arg 0)` tree by `rfl`. -/
theorem canary_reborrow_u8_tree :
    cutExecTreeV2026 canaryReborrowU8Body CutConfigV2026.empty 10
      (initCutSymFrameV2026 canaryReborrowU8Body) [] =
      .ok (.ret (.reborrow .not (.arg 0))
        [ .reborrowValid .shared 1 (.arg 0)
        , .nonUninit (.reborrow .not (.arg 0))
        , .validLoaded (.move (canaryPlace 2)) (.reborrow .not (.arg 0)) ]) :=
  rfl

/-- Canary 3a: Global-allocation `&u8` deref-reborrow verified over arbitrary
caller-owned `Memory` via `evalRvalue_ref_deref_global_preserves_confinement`
and `cutExecTreeV2026_sound`. -/
theorem canary_reborrow_u8_global_verified (p : ProvenancePtr)
    (alloc : CapturedAllocation) (mem : Memory)
    (hInv : CutEntryMemInvV2026 3 mem)
    (hNoBorrow : lookupBorrow mem.borrows p.tag = none)
    (hGlobal : lookupGlobalAlloc mem.globals p.allocId = some alloc)
    (hInBounds : Nat.ble (Nat.add p.offsetBytes 1) (length alloc.bytes) = true) :
    RunsV2026 canaryReborrowU8Body
      (fun out =>
        out = .normal (.ptr p 8, mem) ∧
        ReturnMemGoalV2026 (fun _ => False) 3 mem mem True ∧
        ValueConfinedToGlobalsV2026 mem.globals (.ptr p 8) ∧
        ValueNoFrameDanglingPtrV2026 0 3 mem (.ptr p 8) ∧
        HasEscapingRodataPtrV2026 mem.globals mem (.ptr p 8) = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryReborrowU8Body [.ptr p 8] mem []) := by
  have hFr := initCutSymFrameV2026_rel (body := canaryReborrowU8Body)
    (args := [.ptr p 8]) (mem := mem) rfl
  have hRetGoal : ReturnMemGoalV2026 (fun _ => False) 3 mem mem True := by
    have hDis := disableFrameBorrows_eq_of_callerOwned hInv.borrowsCallerOwned
    have hG := ReturnMemGoalV2026.of_root_return (fun _ => False) 3 mem trivial
    rw [hDis] at hG; exact hG
  refine cutExecTreeV2026_sound (body := canaryReborrowU8Body)
    (cfg := CutConfigV2026.empty) (fuel := 10) (args := [.ptr p 8])
    (sf := initCutSymFrameV2026 canaryReborrowU8Body)
    hInv hFr canary_reborrow_u8_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) ?_
  intro ls v hLen hSlot hVRel
  have hEqV : Value.ptr p 8 = v := by injection hVRel
  subst hEqV
  have hInvLs : CutEntryMemInvV2026 (length ls) mem := by rw [hLen]; exact hInv
  have hG :=
    evalRvalue_ref_deref_global_preserves_confinement
      (locals := ls) (borrowKind := .shared) (srcLid := 1)
      (mem := mem) (decls := canaryReborrowU8Body.localDecls)
      (layouts := canaryLayouts) (parentPtr := p) (ptrSz := 8) (alloc := alloc)
      (callerGlobals := mem.globals)
      (hInvLs.toRun canaryReborrowU8Body) rfl hSlot rfl hNoBorrow hGlobal
      (by unfold checkDerefAlign; cases Nat.beq p.offsetBytes 0 <;> rfl)
      rfl hInBounds trivial
  let ⟨hEv, hMemStep, hConf, hNoDang, hNoRo⟩ := hG
  refine ⟨.ptr p 8, mem, hEv, by rw [← hLen]; exact hMemStep,
    Or.inl ⟨rfl,
      (fun pPtr _ hEq => by
        injection hEq with hPp _
        rw [← hPp]
        exact ⟨alloc, hGlobal, fun h => by cases h⟩),
      (fun _ _ hAgg => by cases hAgg)⟩,
    ?_⟩
  refine ⟨fun w hW => ?_, fun _ _ => rfl, fun ret hRet => ?_⟩
  · let ⟨u, hU, hRb⟩ := hW
    have hEqU : Value.ptr p 8 = u := by injection hU
    subst hEqU
    cases hRb with
    | inl hEq => rw [hEq.1]
    | inr hC =>
      let ⟨_, _, _, _, _, _, hEq, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hC
      rw [hEq]
  · let ⟨u, hU, hRb⟩ := hRet
    have hEqU : Value.ptr p 8 = u := by injection hU
    subst hEqU
    cases hRb with
    | inl hEq =>
      rw [hEq.1]
      rw [hLen] at hNoDang
      exact ⟨rfl, rfl, hRetGoal, hConf, hNoDang, hNoRo⟩
    | inr hC =>
      let ⟨pPtr, _, _, _, _, hP, _, _, _, hLk, _, _, _, _, _, _, _, _, _, _⟩ := hC
      have hPEq : p = pPtr := by injection hP
      subst hPEq
      rw [hNoBorrow] at hLk
      cases hLk

/-- Canary 3b: Caller-local borrow-table `&u8` deref-reborrow verified over
arbitrary caller-owned `Memory` via
`evalRvalue_ref_deref_callerLocal_preserves_confinement` and
`cutExecTreeV2026_sound`.

The postcondition pins the returned pointer universally via the strengthened
`ReborrowValueRelV2026`: exact byte offset (`cp.offsetBytes = 0`), strict child
tag ordering (`tag < cp.tag`), exact parent lineage (`cE.parentTag = some tag`),
exact caller referent (`targetLocal = 3`, `targetFrameDepth = 0`,
`targetProjection = []`, `rangeOffset = 0`, `rangeLen = 1`,
`allocDead = false`), shared Tree Borrows permission
(`ReborrowPermMatchesMutV2026 .not cE.perm`, i.e., `.frozen` or `.cell`), full
`CutMemStepV2026`, preserved caller byte, and return confinement. -/
theorem canary_reborrow_u8_callerLocal_verified (tag targetByte : Nat)
    (mem : Memory)
    (hInv : CutEntryMemInvV2026 3 mem)
    (hNoGlob : lookupGlobalAlloc mem.globals tag = none)
    (hLook :
      lookupBorrow mem.borrows tag =
        some { tag := tag
               targetLocal := 3
               targetProjection := []
               perm := .unique
               rangeOffset := 0
               rangeLen := 1
               parentTag := none
               targetFrameDepth := 0
               allocDead := false })
    (hCallerTarget :
      get? mem.callerLocals 3 = some (.init (.scalar ⟨targetByte, 1⟩)))
    (hNoReadUB :
      (match mem.borrows with
       | [] => false
       | _ :: rest =>
         match rest with
         | [] => false
         | _ :: _ =>
           hasTreeReadUB mem.borrows mem.borrows mem.activeProtectors
             3 (.some tag) [] 0 1 0) = false) :
    let p : ProvenancePtr := { allocId := tag, offsetBytes := 0 }
    RunsV2026 canaryReborrowU8Body
      (fun out =>
        ∃ (cp : ProvenancePtr) (mem' : Memory) (cE : BorrowEntry),
          out = .normal (.ptr cp 8, mem') ∧
          cp.offsetBytes = 0 ∧
          tag < cp.tag ∧
          CutMemStepV2026 3 mem mem' ∧
          mem'.activeProtectors = mem.activeProtectors ∧
          mem'.nextTag = Nat.add mem.nextTag 1 ∧
          lookupBorrow mem'.borrows cp.tag = some cE ∧
          cE.targetLocal = 3 ∧
          cE.targetFrameDepth = 0 ∧
          cE.targetProjection = [] ∧
          cE.rangeOffset = 0 ∧
          cE.rangeLen = 1 ∧
          cE.allocDead = false ∧
          cE.parentTag = some tag ∧
          ReborrowPermMatchesMutV2026 .not cE.perm ∧
          get? mem'.callerLocals 3 =
            some (.init (.scalar ⟨targetByte, 1⟩)) ∧
          ValueNoFrameDanglingPtrV2026 0 3 mem' (.ptr cp 8) ∧
          HasEscapingRodataPtrV2026 mem.globals mem' (.ptr cp 8) = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryReborrowU8Body [.ptr p 8] mem []) := by
  intro p
  let parentEntry : BorrowEntry :=
    { tag := tag
      targetLocal := 3
      targetProjection := []
      perm := .unique
      rangeOffset := 0
      rangeLen := 1
      parentTag := none
      targetFrameDepth := 0
      allocDead := false }
  have hFr := initCutSymFrameV2026_rel (body := canaryReborrowU8Body)
    (args := [.ptr p 8]) (mem := mem) rfl
  refine cutExecTreeV2026_sound (body := canaryReborrowU8Body)
    (cfg := CutConfigV2026.empty) (fuel := 10) (args := [.ptr p 8])
    (sf := initCutSymFrameV2026 canaryReborrowU8Body)
    hInv hFr canary_reborrow_u8_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) ?_
  intro ls v hLen hSlot hVRel
  have hEqV : Value.ptr p 8 = v := by injection hVRel
  subst hEqV
  have hInvLs : CutEntryMemInvV2026 (length ls) mem := by rw [hLen]; exact hInv
  have hResolve :
      resolveRefDerefTarget? ls (.scalar ⟨targetByte, 1⟩) parentEntry p [] []
        canaryLayouts
        (placeTyResolved canaryReborrowU8Body.localDecls canaryLayouts
          { local_ := 1, projection := [.deref] })
        (placeTyResolved canaryReborrowU8Body.localDecls canaryLayouts
          { local_ := 1, projection := [.deref] })
        false canaryReborrowU8Body.localDecls canaryLayouts =
      some (some ([], 0)) := rfl
  let ⟨mem', hEv, hMemStep,
      ⟨childE, hChildLk, hChLoc, hChDep, hChProj, hChROff, hChRLen, hChDead,
        hChPar, _, hChPerm⟩,
      hTagLt, hNoDang, hNoRo, hTagEq, hProtEq, _⟩ :=
    evalRvalue_ref_deref_callerLocal_preserves_confinement
      (locals := ls) (borrowKind := .shared) (srcLid := 1)
      (mem := mem) (decls := canaryReborrowU8Body.localDecls)
      (layouts := canaryLayouts) (parentPtr := p) (ptrSz := 8)
      (parentEntry := parentEntry) (targetRootVal := .scalar ⟨targetByte, 1⟩)
      (fullProj := []) (residualOffset := 0) (callerGlobals := mem.globals)
      (hInvLs.toRun canaryReborrowU8Body) rfl hSlot rfl rfl hLook trivial
      hCallerTarget hResolve hNoReadUB rfl
  let childPtr : ProvenancePtr := { allocId := mem.nextTag, offsetBytes := 0 }
  let ⟨pE', hPLk', hPLoc', hPDep', hPProj', _, hPROff', hPRLen', hPDead', _,
    _⟩ := hMemStep.borrowsMetaPreserved p.tag parentEntry hLook
  have hStep3 : CutMemStepV2026 3 mem mem' := by
    change CutMemStepV2026 (length (initCutSymFrameV2026 canaryReborrowU8Body).locals) mem mem'
    rw [← hLen]; exact hMemStep
  have hRbRel :
      ReborrowValueRelV2026 .not mem' 3 (.ptr p 8) (.ptr childPtr 8) :=
    Or.inr ⟨p, childPtr, 8, pE', childE, rfl, rfl, rfl, hTagLt, hPLk', hChildLk,
      hChLoc.trans hPLoc'.symm, hChDep.trans hPDep'.symm,
      hChProj.trans hPProj'.symm, hChROff.trans hPROff'.symm,
      hChRLen.trans hPRLen'.symm, hChDead.trans hPDead'.symm, hChPar, hChPerm,
      Or.inr (by rw [hChLoc]; exact Nat.le_refl 3)⟩
  refine ⟨.ptr childPtr 8, mem', hEv, hStep3, hRbRel, ?_⟩
  refine ⟨fun w hW => ?_, fun _ _ => rfl, fun ret hRet => ?_⟩
  · let ⟨u, hU, hRb⟩ := hW
    have hEqU : Value.ptr p 8 = u := by injection hU
    subst hEqU
    cases hRb with
    | inl hEq => rw [hEq.1]
    | inr hC =>
      let ⟨_, _, _, _, _, _, hEq, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hC
      rw [hEq]
  · let ⟨u, hU, hRb⟩ := hRet
    have hEqU : Value.ptr p 8 = u := by injection hU
    subst hEqU
    have hNoDang' : ValueNoFrameDanglingPtrV2026 0 3 mem' ret :=
      (valueNoFrameDanglingPtr_of_entry_callerLocals hStep3.callStackNil
        hStep3.borrowsCallerOwned ret).1
    have hNoRo' : HasEscapingRodataPtrV2026 mem.globals mem' ret = false :=
      hasEscapingRodataPtr_entry_false mem.globals mem' hStep3.globalsEq ret
    cases hRb with
    | inl hEq =>
      let ⟨alloc, hGlob, _⟩ := hEq.2.1 p 8 rfl
      rw [hStep3.globalsEq, hNoGlob] at hGlob
      cases hGlob
    | inr hC =>
      let ⟨pPtr, cp, sz, pEn, cEn, hP1, hP2, hOff, hTagGt, hLkP, hLkC, hLoc,
        hDep, hProj, hROff, hRLen, hDead, hPar, hPerm, _⟩ := hC
      have hSzEq : sz = 8 := by injection hP1 with _ hS; exact hS.symm
      have hPEq : pPtr = p := by injection hP1 with hPp _; exact hPp.symm
      subst hSzEq
      subst hPEq
      have hPEn : pEn = pE' := by
        rw [hPLk'] at hLkP
        injection hLkP with hE
        exact hE.symm
      subst hPEn
      have hNoU : valueContainsUninit ret = false := by rw [hP2]
      have hReferent :
          get? mem'.callerLocals 3 = some (.init (.scalar ⟨targetByte, 1⟩)) := by
        rw [hStep3.framed.callerLocalsEq]
        exact hCallerTarget
      subst hP2
      exact ⟨hNoU, cp, mem', cEn, rfl, hOff, hTagGt, hStep3, hProtEq, hTagEq,
        hLkC, hLoc.trans hPLoc', hDep.trans hPDep', hProj.trans hPProj',
        hROff.trans hPROff', hRLen.trans hPRLen', hDead.trans hPDead', hPar,
        hPerm, hReferent, hNoDang', hNoRo'⟩

/-- Concrete `V2026_06_01` `CapturedMir` body for
`id_ref_retag_fnEntry(x: &u8) -> &u8`: executes
`StatementKind.retag .fnEntry _1` followed by `_0 = move _1; return_`,
mirroring real Tree Borrows MIR emitted on entry to reference-taking
`zerocopy` wrappers. -/
def canaryRetagFnEntryU8Body : CapturedMir :=
  mkCanaryBody "canary::id_ref_retag_fnEntry" 1
    [ canaryDecl "_0" canaryRefU8Ty
    , canaryDecl "x" canaryRefU8Ty ]
    [ { statements :=
          [ canaryStmt (.retag .fnEntry (canaryPlace 1))
          , canaryStmt (.assign (canaryPlace 0) (.use (.move (canaryPlace 1)))) ]
        terminator := canaryTerm .return_
        isCleanup := false } ]

/-- Stage A produces the exact `.retagValid .fnEntry` tree by kernel `rfl`. -/
theorem canary_retag_fnEntry_u8_tree :
    cutExecTreeV2026 canaryRetagFnEntryU8Body CutConfigV2026.empty 8
      (initCutSymFrameV2026 canaryRetagFnEntryU8Body) [] =
      .ok (.ret (.reborrow .not (.arg 0))
        [ .retagValid .fnEntry 1 (.arg 0)
        , .nonUninit (.reborrow .not (.arg 0))
        , .validLoaded (.move (canaryPlace 1)) (.reborrow .not (.arg 0)) ]) :=
  rfl

/-- Canary 3c: End-to-end `StatementKind.retag .fnEntry` over arbitrary byte
offset `offset` and arbitrary caller-owned `Memory`, discharged via
`evalStmt_retag_fnEntry_callerLocal_preserves_confinement` and
`cutExecTreeV2026_sound`.

Proves the fresh protector `mem.nextProtector` attached to child tag
`mem.nextTag` is pushed onto `activeProtectors`, does NOT fault
`TerminatorKind.return_` (since target slot `3 ≥ 2` is caller-owned), survives
`disableFrameBorrows` intact, preserves `CutMemStepV2026`, pins exact byte
offset (`cp.offsetBytes = offset`), strict child tag ordering (`tag < cp.tag`),
parent lineage (`cE.parentTag = some tag`), range/liveness metadata, shared
Tree Borrows permission (`ReborrowPermMatchesMutV2026 .not cE.perm`), referent
identity to caller slot `3`, `ValueNoFrameDanglingPtrV2026`, and
`HasEscapingRodataPtrV2026 = false`. -/
theorem canary_retag_fnEntry_u8_callerLocal_verified
    (tag offset targetByte : Nat) (mem : Memory)
    (hInv : CutEntryMemInvV2026 2 mem)
    (hNoGlob : lookupGlobalAlloc mem.globals tag = none)
    (hLook :
      lookupBorrow mem.borrows tag =
        some { tag := tag
               targetLocal := 3
               targetProjection := []
               perm := .unique
               rangeOffset := 0
               rangeLen := 1
               parentTag := none
               targetFrameDepth := 0
               allocDead := false })
    (hCallerTarget :
      get? mem.callerLocals 3 = some (.init (.scalar ⟨targetByte, 1⟩)))
    (hNoReadUB :
      hasTreeReadUB mem.borrows mem.borrows mem.activeProtectors
        3 (.some tag) [] 0 1 0 = false) :
    let p : ProvenancePtr := { allocId := tag, offsetBytes := offset }
    RunsV2026 canaryRetagFnEntryU8Body
      (fun out =>
        ∃ (cp : ProvenancePtr) (mem' : Memory) (protE cE : BorrowEntry),
          out = .normal (.ptr cp 8, mem') ∧
          cp.offsetBytes = offset ∧
          tag < cp.tag ∧
          CutMemStepV2026 2 mem mem' ∧
          mem'.nextTag = Nat.add mem.nextTag 1 ∧
          mem'.nextProtector = Nat.add mem.nextProtector 1 ∧
          mem'.activeProtectors = mem.nextProtector :: mem.activeProtectors ∧
          lookupBorrow mem'.borrows mem.nextTag = some protE ∧
          protE.protector = some mem.nextProtector ∧
          protE.targetLocal = 3 ∧
          protE.parentTag = some tag ∧
          lookupBorrow mem'.borrows cp.tag = some cE ∧
          cE.targetLocal = 3 ∧
          cE.targetFrameDepth = 0 ∧
          cE.targetProjection = [] ∧
          cE.rangeOffset = 0 ∧
          cE.rangeLen = 1 ∧
          cE.allocDead = false ∧
          cE.parentTag = some tag ∧
          ReborrowPermMatchesMutV2026 .not cE.perm ∧
          get? mem'.callerLocals 3 =
            some (.init (.scalar ⟨targetByte, 1⟩)) ∧
          ValueNoFrameDanglingPtrV2026 0 2 mem' (.ptr cp 8) ∧
          HasEscapingRodataPtrV2026 mem.globals mem' (.ptr cp 8) = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryRetagFnEntryU8Body [.ptr p 8] mem []) := by
  intro p
  let parentEntry : BorrowEntry :=
    { tag := tag
      targetLocal := 3
      targetProjection := []
      perm := .unique
      rangeOffset := 0
      rangeLen := 1
      parentTag := none
      targetFrameDepth := 0
      allocDead := false }
  have hFr := initCutSymFrameV2026_rel (body := canaryRetagFnEntryU8Body)
    (args := [.ptr p 8]) (mem := mem) rfl
  refine cutExecTreeV2026_sound (body := canaryRetagFnEntryU8Body)
    (cfg := CutConfigV2026.empty) (fuel := 8) (args := [.ptr p 8])
    (sf := initCutSymFrameV2026 canaryRetagFnEntryU8Body)
    hInv hFr canary_retag_fnEntry_u8_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) ?_
  intro s₁ v₁ hMemEq0 hLen₁0 hSlot₁ hVRel₁
  have hMemEq : s₁.memory = mem := hMemEq0
  have hLen₁ : length s₁.frame.locals = 2 := hLen₁0
  have hEqV₁ : Value.ptr p 8 = v₁ := by injection hVRel₁
  subst hEqV₁
  let childPtr : ProvenancePtr :=
    { allocId := mem.nextTag, offsetBytes := offset }
  have hLt₁ : 1 < s₁.frame.locals.length := by
    have h1 : 1 < length s₁.frame.locals := by rw [hLen₁]; exact Nat.lt_succ_self 1
    exact h1
  let locals₁ : List LocalSlot :=
    s₁.frame.locals.set 1 (.init (.ptr childPtr 8))
  have hSet₁ :
      set? s₁.frame.locals 1 (.init (.ptr childPtr 8)) = some locals₁ := by
    unfold set?
    rw [ite_true_of hLt₁]
  have hInvS₁ :
      CutRunMemInvV2026 canaryRetagFnEntryU8Body (length s₁.frame.locals)
        s₁.memory := by
    rw [hLen₁, hMemEq]
    exact hInv.toRun canaryRetagFnEntryU8Body
  have hLookS₁ : lookupBorrow s₁.memory.borrows tag = some parentEntry := by
    rw [hMemEq]; exact hLook
  have hNoUBS₁ :
      hasTreeReadUB s₁.memory.borrows s₁.memory.borrows
        s₁.memory.activeProtectors 3 (.some tag) [] 0 1 0 = false := by
    rw [hMemEq]; exact hNoReadUB
  have hSetS₁ :
      set? s₁.frame.locals 1
          (.init (.ptr
            { allocId := s₁.memory.nextTag, offsetBytes := p.offsetBytes } 8)) =
        some locals₁ := by
    rw [hMemEq]; exact hSet₁
  let ⟨mem', hEvalRetag, hMemStep,
      ⟨childE, hChildLk, hChLoc, hChDep, hChProj, hChROff, hChRLen, hChDead,
        hChPar, hChProt, hChPerm⟩,
      hTagLt, _, _, hTagEq, hProtNext, hActProt⟩ :=
    evalStmt_retag_fnEntry_callerLocal_preserves_confinement
      (body := canaryRetagFnEntryU8Body) (s := s₁) (lid := 1)
      (decls := canaryRetagFnEntryU8Body.localDecls)
      (layouts := canaryLayouts) (parentPtr := p) (ptrSz := 8)
      (decl := canaryDecl "x" canaryRefU8Ty) (mutability := .not)
      (pointee := .uint .u8) (parentEntry := parentEntry)
      (locals' := locals₁) (callerGlobals := mem.globals)
      hInvS₁ (by rw [hMemEq]) hSlot₁ rfl rfl rfl hLookS₁ trivial
      hNoUBS₁ hSetS₁
  have hStep2 : CutMemStepV2026 2 mem mem' := by
    rw [← hMemEq, ← hLen₁]; exact hMemStep
  let ⟨pE', hPLk', hPLoc', hPDep', hPProj', _, hPROff', hPRLen', hPDead', _,
    _⟩ := hStep2.borrowsMetaPreserved p.tag parentEntry hLook
  have hChildLk' : lookupBorrow mem'.borrows mem.nextTag = some childE := by
    rw [← hMemEq]; exact hChildLk
  have hTagLt' : tag < mem.nextTag := by
    rw [← hMemEq]; exact hTagLt
  have hChProt' : childE.protector = some mem.nextProtector := by
    rw [← hMemEq]; exact hChProt
  have hTagEq' : mem'.nextTag = Nat.add mem.nextTag 1 := by
    rw [← hMemEq]; exact hTagEq
  have hProtNext' : mem'.nextProtector = Nat.add mem.nextProtector 1 := by
    rw [← hMemEq]; exact hProtNext
  have hActProt' :
      mem'.activeProtectors = mem.nextProtector :: mem.activeProtectors := by
    rw [← hMemEq]; exact hActProt
  have hRbRel :
      ReborrowValueRelV2026 .not mem' 2 (.ptr p 8) (.ptr childPtr 8) :=
    Or.inr ⟨p, childPtr, 8, pE', childE, rfl, rfl, rfl, hTagLt', hPLk',
      hChildLk', hChLoc.trans hPLoc'.symm, hChDep.trans hPDep'.symm,
      hChProj.trans hPProj'.symm, hChROff.trans hPROff'.symm,
      hChRLen.trans hPRLen'.symm, hChDead.trans hPDead'.symm, hChPar, hChPerm,
      Or.inr (by rw [hChLoc]; exact Nat.le_succ 2)⟩
  refine ⟨.ptr childPtr 8, locals₁, mem', hEvalRetag, hSet₁, hStep2, hRbRel,
    ?_⟩
  refine ⟨fun w hW => ?_, fun _ _ => rfl, fun ret hRet => ?_⟩
  · let ⟨u, hU, hRb⟩ := hW
    have hEqU : Value.ptr p 8 = u := by injection hU
    subst hEqU
    cases hRb with
    | inl hEq => rw [hEq.1]
    | inr hC =>
      let ⟨_, _, _, _, _, _, hEq, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hC
      rw [hEq]
  · let ⟨u, hU, hRb⟩ := hRet
    have hEqU : Value.ptr p 8 = u := by injection hU
    subst hEqU
    have hNoDang' : ValueNoFrameDanglingPtrV2026 0 2 mem' ret :=
      (valueNoFrameDanglingPtr_of_entry_callerLocals hStep2.callStackNil
        hStep2.borrowsCallerOwned ret).1
    have hNoRo' : HasEscapingRodataPtrV2026 mem.globals mem' ret = false :=
      hasEscapingRodataPtr_entry_false mem.globals mem' hStep2.globalsEq ret
    cases hRb with
    | inl hEq =>
      let ⟨alloc, hGlob, _⟩ := hEq.2.1 p 8 rfl
      rw [hStep2.globalsEq, hNoGlob] at hGlob
      cases hGlob
    | inr hC =>
      let ⟨pPtr, cp, sz, pEn, cEn, hP1, hP2, hOff, hTagGt, hLkP, hLkC, hLoc,
        hDep, hProj, hROff, hRLen, hDead, hPar, hPerm, _⟩ := hC
      have hSzEq : sz = 8 := by injection hP1 with _ hS; exact hS.symm
      have hPEq : pPtr = p := by injection hP1 with hPp _; exact hPp.symm
      subst hSzEq; subst hPEq
      have hPEn : pEn = pE' := by
        rw [hPLk'] at hLkP
        injection hLkP with hE
        exact hE.symm
      subst hPEn
      have hNoU : valueContainsUninit ret = false := by rw [hP2]
      have hReferent :
          get? mem'.callerLocals 3 = some (.init (.scalar ⟨targetByte, 1⟩)) := by
        rw [hStep2.framed.callerLocalsEq]
        exact hCallerTarget
      subst hP2
      exact ⟨hNoU, cp, mem', childE, cEn, rfl, hOff, hTagGt, hStep2, hTagEq',
        hProtNext', hActProt', hChildLk', hChProt', hChLoc, hChPar, hLkC,
        hLoc.trans hPLoc', hDep.trans hPDep', hProj.trans hPProj',
        hROff.trans hPROff', hRLen.trans hPRLen', hDead.trans hPDead', hPar,
        hPerm, hReferent, hNoDang', hNoRo'⟩

/-- Concrete caller memory of `canary_retag_fnEntry_u8_concrete`: one unique
caller borrow (tag `1`) of caller slot `3`, next tag `2`, next protector `7`. -/
def canaryRetagConcreteMemV2026 (targetByte : Nat) : Memory :=
  { nextAllocId := 0
    globals := []
    borrows :=
      [{ tag := 1
         targetLocal := 3
         targetProjection := []
         perm := .unique
         rangeOffset := 0
         rangeLen := 1
         parentTag := none
         targetFrameDepth := 0
         allocDead := false }]
    nextTag := 2
    activeProtectors := []
    nextProtector := 7
    callees := []
    callStack := []
    activeCallee := none
    callerLocals :=
      [.dead, .dead, .dead, .init (.scalar ⟨targetByte, 1⟩)]
    traitImpls := [] }

/-- Non-vacuity witness for Canary 3c: concrete caller memory where every
precondition of `canary_retag_fnEntry_u8_callerLocal_verified` discharges
directly by `rfl` / elementary arithmetic.

With the strengthened `ReborrowValueRelV2026` (`cp.offsetBytes = 0`,
`1 < cp.tag`, and `cp.tag < mem'.nextTag = 3`), pure symbolic execution ALONE
now pins the EXACT returned pointer `{ allocId := 2, offsetBytes := 0 }`,
protector `some 7`, and shared permission (`ReborrowPermMatchesMutV2026 .not`),
without needing a separate concrete step trace. -/
theorem canary_retag_fnEntry_u8_concrete (targetByte : Nat) :
    let mem0 : Memory := canaryRetagConcreteMemV2026 targetByte
    RunsV2026 canaryRetagFnEntryU8Body
      (fun out =>
        ∃ (mem' : Memory) (cE : BorrowEntry),
          out = .normal (.ptr { allocId := 2, offsetBytes := 0 } 8, mem') ∧
          CutMemStepV2026 2 mem0 mem' ∧
          mem'.nextTag = 3 ∧
          mem'.nextProtector = 8 ∧
          mem'.activeProtectors = [7] ∧
          lookupBorrow mem'.borrows 2 = some cE ∧
          cE.protector = some 7 ∧
          cE.targetLocal = 3 ∧
          cE.targetFrameDepth = 0 ∧
          cE.targetProjection = [] ∧
          cE.rangeOffset = 0 ∧
          cE.rangeLen = 1 ∧
          cE.allocDead = false ∧
          cE.parentTag = some 1 ∧
          ReborrowPermMatchesMutV2026 .not cE.perm ∧
          get? mem'.callerLocals 3 =
            some (.init (.scalar ⟨targetByte, 1⟩)) ∧
          ValueNoFrameDanglingPtrV2026 0 2 mem'
            (.ptr { allocId := 2, offsetBytes := 0 } 8) ∧
          HasEscapingRodataPtrV2026 mem0.globals mem'
            (.ptr { allocId := 2, offsetBytes := 0 } 8) = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryRetagFnEntryU8Body [.ptr { allocId := 1, offsetBytes := 0 } 8]
        mem0 []) := by
  intro mem0
  have hSym :=
    canary_retag_fnEntry_u8_callerLocal_verified 1 0 targetByte mem0
      ⟨rfl, rfl,
        (fun e he => by
          cases he with
          | head _ => exact Or.inr (Nat.le_succ 2)
          | tail _ hNil => cases hNil),
        (fun e he => by
          cases he with
          | head _ => exact Nat.lt_succ_self 1
          | tail _ hNil => cases hNil)⟩
      rfl rfl rfl rfl
  refine runsV2026_mono (fun out h => ?_) hSym
  let ⟨cp, mem', protE, cE, hOut, hOff, hGt1, hStep, hTagEq, hProtNext, hAct,
    hProtLk, hProtId, _, _, hCLk, hCLoc, hCDep, hCProj, hCROff, hCRLen, hCDead,
    hCPar, hCPerm, hRef, hNoDang, hNoRo⟩ := h
  have hLt3 : cp.tag < 3 := by
    have hTagEqE : cE.tag = cp.tag := lookupBorrow_tag_eq hCLk
    have hLt := hStep.nextTagFresh cE (lookupBorrow_mem hCLk)
    rw [hTagEqE, hTagEq] at hLt
    exact hLt
  have hTag2 : cp.tag = 2 := by
    cases cp with
    | mk aid off =>
      dsimp only [ProvenancePtr.tag] at hGt1 hLt3 ⊢
      cases aid with
      | zero => cases hGt1
      | succ k1 =>
        cases k1 with
        | zero => exact False.elim (Nat.not_lt_of_ge (Nat.le_refl 1) hGt1)
        | succ k2 =>
          cases k2 with
          | zero => rfl
          | succ k3 =>
            exact False.elim
              (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ
                (Nat.succ_le_succ (Nat.zero_le k3)))) hLt3)
  have hCpEq : cp = { allocId := 2, offsetBytes := 0 } := by
    cases cp with
    | mk aid off =>
      dsimp only [ProvenancePtr.tag] at hTag2 hOff
      subst hTag2
      subst hOff
      rfl
  subst hCpEq
  have hProtCE : cE = protE := by
    dsimp only [mem0, canaryRetagConcreteMemV2026] at hProtLk
    dsimp only [ProvenancePtr.tag] at hCLk
    rw [hProtLk] at hCLk
    injection hCLk with hEq
    exact hEq.symm
  have hCProt : cE.protector = some 7 := by rw [hProtCE]; exact hProtId
  exact ⟨mem', cE, hOut, hStep, hTagEq, hProtNext, hAct, hCLk, hCProt, hCLoc,
    hCDep, hCProj, hCROff, hCRLen, hCDead, hCPar, hCPerm, hRef, hNoDang, hNoRo⟩

/-- Differential canary 3c-real (unmodified `stepMirFn`, exact outcome): direct
`v2026Step` execution of the function-entry retag body on
`canaryRetagConcreteMemV2026` returns EXACTLY the fresh child pointer
`⟨2, 0⟩` (same offset as the argument), whose borrow entry is a child of tag
`1` guarded by the fresh protector `7`. -/
theorem canary_retag_fnEntry_u8_concrete_real (targetByte : Nat) :
    RunsV2026 canaryRetagFnEntryU8Body
      (fun out =>
        ∃ (memRet : Memory) (childE : BorrowEntry),
          out = .normal (.ptr { allocId := 2, offsetBytes := 0 } 8, memRet) ∧
          memRet.nextTag = 3 ∧
          memRet.nextProtector = 8 ∧
          memRet.activeProtectors = [7] ∧
          lookupBorrow memRet.borrows 2 = some childE ∧
          childE.protector = some 7 ∧
          childE.parentTag = some 1 ∧
          childE.targetLocal = 3 ∧
          childE.targetFrameDepth = 0)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryRetagFnEntryU8Body [.ptr { allocId := 1, offsetBytes := 0 } 8]
        (canaryRetagConcreteMemV2026 targetByte) []) :=
  runsV2026_step rfl
    (runsV2026_step rfl
      (runsV2026_done rfl ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))

/-- Differential canary 3c-joint: by determinism (`runsV2026_and`) the
symbolic-executor result (`canary_retag_fnEntry_u8_concrete`) and the direct
real-semantics trace (`canary_retag_fnEntry_u8_concrete_real`) agree on the
exact terminal outcome and final memory. -/
theorem canary_retag_fnEntry_u8_concrete_joint (targetByte : Nat) :
    RunsV2026 canaryRetagFnEntryU8Body
      (fun out =>
        ∃ mem' : Memory,
          out = .normal (.ptr { allocId := 2, offsetBytes := 0 } 8, mem') ∧
          CutMemStepV2026 2 (canaryRetagConcreteMemV2026 targetByte) mem' ∧
          mem'.activeProtectors = [7] ∧
          ValueNoFrameDanglingPtrV2026 0 2 mem'
            (.ptr { allocId := 2, offsetBytes := 0 } 8))
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryRetagFnEntryU8Body [.ptr { allocId := 1, offsetBytes := 0 } 8]
        (canaryRetagConcreteMemV2026 targetByte) []) := by
  refine runsV2026_mono (fun out h => ?_)
    (runsV2026_and (canary_retag_fnEntry_u8_concrete targetByte)
      (canary_retag_fnEntry_u8_concrete_real targetByte))
  let ⟨⟨mem', _, hOut, hStep, _, _, hAct, _, _, _, _, _, _, _, _, _, _, _,
    hNoDang, _⟩, _⟩ := h
  exact ⟨mem', hOut, hStep, hAct, hNoDang⟩

/-- Concrete `V2026_06_01` `CapturedMir` body for
`id_ref_retag_default(x: &u8) -> &u8`: executes
`StatementKind.retag .default _1` followed by `_0 = move _1; return_`. -/
def canaryRetagDefaultU8Body : CapturedMir :=
  mkCanaryBody "canary::id_ref_retag_default" 1
    [ canaryDecl "_0" canaryRefU8Ty
    , canaryDecl "x" canaryRefU8Ty ]
    [ { statements :=
          [ canaryStmt (.retag .default (canaryPlace 1))
          , canaryStmt (.assign (canaryPlace 0) (.use (.move (canaryPlace 1)))) ]
        terminator := canaryTerm .return_
        isCleanup := false } ]

theorem canary_retag_default_u8_tree :
    cutExecTreeV2026 canaryRetagDefaultU8Body CutConfigV2026.empty 8
      (initCutSymFrameV2026 canaryRetagDefaultU8Body) [] =
      .ok (.ret (.reborrow .not (.arg 0))
        [ .retagValid .default 1 (.arg 0)
        , .nonUninit (.reborrow .not (.arg 0))
        , .validLoaded (.move (canaryPlace 1)) (.reborrow .not (.arg 0)) ]) :=
  rfl

/-- Canary 3d: Non-function-entry `StatementKind.retag .default` over arbitrary
byte offset `offset` and arbitrary caller-owned `Memory`, discharged via
`evalStmt_retag_nonFnEntry_callerLocal_preserves_confinement` and
`cutExecTreeV2026_sound`, proving exact offset preservation, strict child tag
ordering, unprotected fresh child tag creation, shared Tree Borrows permission,
and untouched `activeProtectors`/`nextProtector`. -/
theorem canary_retag_default_u8_callerLocal_verified
    (tag offset targetByte : Nat) (mem : Memory)
    (hInv : CutEntryMemInvV2026 2 mem)
    (hNoGlob : lookupGlobalAlloc mem.globals tag = none)
    (hLook :
      lookupBorrow mem.borrows tag =
        some { tag := tag
               targetLocal := 3
               targetProjection := []
               perm := .unique
               rangeOffset := 0
               rangeLen := 1
               parentTag := none
               targetFrameDepth := 0
               allocDead := false })
    (hCallerTarget :
      get? mem.callerLocals 3 = some (.init (.scalar ⟨targetByte, 1⟩)))
    (hNoReadUB :
      hasTreeReadUB mem.borrows mem.borrows mem.activeProtectors
        3 (.some tag) [] 0 1 0 = false) :
    let p : ProvenancePtr := { allocId := tag, offsetBytes := offset }
    RunsV2026 canaryRetagDefaultU8Body
      (fun out =>
        ∃ (cp : ProvenancePtr) (mem' : Memory) (childE cE : BorrowEntry),
          out = .normal (.ptr cp 8, mem') ∧
          cp.offsetBytes = offset ∧
          tag < cp.tag ∧
          CutMemStepV2026 2 mem mem' ∧
          mem'.nextTag = Nat.add mem.nextTag 1 ∧
          mem'.activeProtectors = mem.activeProtectors ∧
          mem'.nextProtector = mem.nextProtector ∧
          lookupBorrow mem'.borrows mem.nextTag = some childE ∧
          childE.protector = none ∧
          childE.targetLocal = 3 ∧
          lookupBorrow mem'.borrows cp.tag = some cE ∧
          cE.targetLocal = 3 ∧
          cE.targetFrameDepth = 0 ∧
          cE.targetProjection = [] ∧
          cE.rangeOffset = 0 ∧
          cE.rangeLen = 1 ∧
          cE.allocDead = false ∧
          cE.parentTag = some tag ∧
          ReborrowPermMatchesMutV2026 .not cE.perm ∧
          get? mem'.callerLocals 3 =
            some (.init (.scalar ⟨targetByte, 1⟩)) ∧
          ValueNoFrameDanglingPtrV2026 0 2 mem' (.ptr cp 8) ∧
          HasEscapingRodataPtrV2026 mem.globals mem' (.ptr cp 8) = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryRetagDefaultU8Body [.ptr p 8] mem []) := by
  intro p
  let parentEntry : BorrowEntry :=
    { tag := tag
      targetLocal := 3
      targetProjection := []
      perm := .unique
      rangeOffset := 0
      rangeLen := 1
      parentTag := none
      targetFrameDepth := 0
      allocDead := false }
  have hFr := initCutSymFrameV2026_rel (body := canaryRetagDefaultU8Body)
    (args := [.ptr p 8]) (mem := mem) rfl
  refine cutExecTreeV2026_sound (body := canaryRetagDefaultU8Body)
    (cfg := CutConfigV2026.empty) (fuel := 8) (args := [.ptr p 8])
    (sf := initCutSymFrameV2026 canaryRetagDefaultU8Body)
    hInv hFr canary_retag_default_u8_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) ?_
  intro s₁ v₁ hMemEq0 hLen₁0 hSlot₁ hVRel₁
  have hMemEq : s₁.memory = mem := hMemEq0
  have hLen₁ : length s₁.frame.locals = 2 := hLen₁0
  have hEqV₁ : Value.ptr p 8 = v₁ := by injection hVRel₁
  subst hEqV₁
  let childPtr : ProvenancePtr :=
    { allocId := mem.nextTag, offsetBytes := offset }
  have hLt₁ : 1 < s₁.frame.locals.length := by
    have h1 : 1 < length s₁.frame.locals := by rw [hLen₁]; exact Nat.lt_succ_self 1
    exact h1
  let locals₁ : List LocalSlot :=
    s₁.frame.locals.set 1 (.init (.ptr childPtr 8))
  have hSet₁ :
      set? s₁.frame.locals 1 (.init (.ptr childPtr 8)) = some locals₁ := by
    unfold set?
    rw [ite_true_of hLt₁]
  have hInvS₁ :
      CutRunMemInvV2026 canaryRetagDefaultU8Body (length s₁.frame.locals)
        s₁.memory := by
    rw [hLen₁, hMemEq]
    exact hInv.toRun canaryRetagDefaultU8Body
  have hLookS₁ : lookupBorrow s₁.memory.borrows tag = some parentEntry := by
    rw [hMemEq]; exact hLook
  have hNoUBS₁ :
      hasTreeReadUB s₁.memory.borrows s₁.memory.borrows
        s₁.memory.activeProtectors 3 (.some tag) [] 0 1 0 = false := by
    rw [hMemEq]; exact hNoReadUB
  have hSetS₁ :
      set? s₁.frame.locals 1
          (.init (.ptr
            { allocId := s₁.memory.nextTag, offsetBytes := p.offsetBytes } 8)) =
        some locals₁ := by
    rw [hMemEq]; exact hSet₁
  let ⟨mem', hEvalRetag, hMemStep,
      ⟨childE, hChildLk, hChLoc, hChDep, hChProj, hChROff, hChRLen, hChDead,
        hChPar, hChProt, hChPerm⟩,
      hTagLt, _, _, hTagEq, hActProt, hProtNext⟩ :=
    evalStmt_retag_nonFnEntry_callerLocal_preserves_confinement
      (body := canaryRetagDefaultU8Body) (retagKind := .default) (s := s₁)
      (lid := 1) (decls := canaryRetagDefaultU8Body.localDecls)
      (layouts := canaryLayouts) (parentPtr := p) (ptrSz := 8)
      (decl := canaryDecl "x" canaryRefU8Ty) (mutability := .not)
      (pointee := .uint .u8) (parentEntry := parentEntry)
      (locals' := locals₁) (callerGlobals := mem.globals)
      trivial hInvS₁ (by rw [hMemEq]) hSlot₁ rfl rfl rfl hLookS₁ trivial
      hNoUBS₁ hSetS₁
  have hStep2 : CutMemStepV2026 2 mem mem' := by
    rw [← hMemEq, ← hLen₁]; exact hMemStep
  let ⟨pE', hPLk', hPLoc', hPDep', hPProj', _, hPROff', hPRLen', hPDead', _,
    _⟩ := hStep2.borrowsMetaPreserved p.tag parentEntry hLook
  have hChildLk' : lookupBorrow mem'.borrows mem.nextTag = some childE := by
    rw [← hMemEq]; exact hChildLk
  have hTagLt' : tag < mem.nextTag := by
    rw [← hMemEq]; exact hTagLt
  have hTagEq' : mem'.nextTag = Nat.add mem.nextTag 1 := by
    rw [← hMemEq]; exact hTagEq
  have hActProt' : mem'.activeProtectors = mem.activeProtectors := by
    rw [← hMemEq]; exact hActProt
  have hProtNext' : mem'.nextProtector = mem.nextProtector := by
    rw [← hMemEq]; exact hProtNext
  have hRbRel :
      ReborrowValueRelV2026 .not mem' 2 (.ptr p 8) (.ptr childPtr 8) :=
    Or.inr ⟨p, childPtr, 8, pE', childE, rfl, rfl, rfl, hTagLt', hPLk',
      hChildLk', hChLoc.trans hPLoc'.symm, hChDep.trans hPDep'.symm,
      hChProj.trans hPProj'.symm, hChROff.trans hPROff'.symm,
      hChRLen.trans hPRLen'.symm, hChDead.trans hPDead'.symm, hChPar, hChPerm,
      Or.inr (by rw [hChLoc]; exact Nat.le_succ 2)⟩
  refine ⟨.ptr childPtr 8, locals₁, mem', hEvalRetag, hSet₁, hStep2, hRbRel,
    ?_⟩
  refine ⟨fun w hW => ?_, fun _ _ => rfl, fun ret hRet => ?_⟩
  · let ⟨u, hU, hRb⟩ := hW
    have hEqU : Value.ptr p 8 = u := by injection hU
    subst hEqU
    cases hRb with
    | inl hEq => rw [hEq.1]
    | inr hC =>
      let ⟨_, _, _, _, _, _, hEq, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hC
      rw [hEq]
  · let ⟨u, hU, hRb⟩ := hRet
    have hEqU : Value.ptr p 8 = u := by injection hU
    subst hEqU
    have hNoDang' : ValueNoFrameDanglingPtrV2026 0 2 mem' ret :=
      (valueNoFrameDanglingPtr_of_entry_callerLocals hStep2.callStackNil
        hStep2.borrowsCallerOwned ret).1
    have hNoRo' : HasEscapingRodataPtrV2026 mem.globals mem' ret = false :=
      hasEscapingRodataPtr_entry_false mem.globals mem' hStep2.globalsEq ret
    cases hRb with
    | inl hEq =>
      let ⟨alloc, hGlob, _⟩ := hEq.2.1 p 8 rfl
      rw [hStep2.globalsEq, hNoGlob] at hGlob
      cases hGlob
    | inr hC =>
      let ⟨pPtr, cp, sz, pEn, cEn, hP1, hP2, hOff, hTagGt, hLkP, hLkC, hLoc,
        hDep, hProj, hROff, hRLen, hDead, hPar, hPerm, _⟩ := hC
      have hSzEq : sz = 8 := by injection hP1 with _ hS; exact hS.symm
      have hPEq : pPtr = p := by injection hP1 with hPp _; exact hPp.symm
      subst hSzEq; subst hPEq
      have hPEn : pEn = pE' := by
        rw [hPLk'] at hLkP
        injection hLkP with hE
        exact hE.symm
      subst hPEn
      have hNoU : valueContainsUninit ret = false := by rw [hP2]
      have hReferent :
          get? mem'.callerLocals 3 = some (.init (.scalar ⟨targetByte, 1⟩)) := by
        rw [hStep2.framed.callerLocalsEq]
        exact hCallerTarget
      subst hP2
      exact ⟨hNoU, cp, mem', childE, cEn, rfl, hOff, hTagGt, hStep2, hTagEq',
        hActProt', hProtNext', hChildLk', hChProt, hChLoc, hLkC,
        hLoc.trans hPLoc', hDep.trans hPDep', hProj.trans hPProj',
        hROff.trans hPROff', hRLen.trans hPRLen', hDead.trans hPDead', hPar,
        hPerm, hReferent, hNoDang', hNoRo'⟩

/-- Canary 3e: Global-allocation `&u8` `StatementKind.retag .fnEntry` verified
over arbitrary caller-owned `Memory` via
`evalStmt_retag_global_preserves_confinement` and `cutExecTreeV2026_sound`. -/
theorem canary_retag_fnEntry_u8_global_verified (p : ProvenancePtr)
    (mem : Memory) (alloc : CapturedAllocation)
    (hInv : CutEntryMemInvV2026 2 mem)
    (hNoBorrow : lookupBorrow mem.borrows p.tag = none)
    (hGlobal : lookupGlobalAlloc mem.globals p.allocId = some alloc)
    (hInBounds : Nat.ble (Nat.add p.offsetBytes 1) (length alloc.bytes) = true) :
    RunsV2026 canaryRetagFnEntryU8Body
      (fun out =>
        out = .normal (.ptr p 8, mem) ∧
        ReturnMemGoalV2026 (fun _ => False) 2 mem mem True ∧
        ValueConfinedToGlobalsV2026 mem.globals (.ptr p 8) ∧
        ValueNoFrameDanglingPtrV2026 0 2 mem (.ptr p 8) ∧
        HasEscapingRodataPtrV2026 mem.globals mem (.ptr p 8) = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryRetagFnEntryU8Body [.ptr p 8] mem []) := by
  have hFr := initCutSymFrameV2026_rel (body := canaryRetagFnEntryU8Body)
    (args := [.ptr p 8]) (mem := mem) rfl
  have hRetGoal : ReturnMemGoalV2026 (fun _ => False) 2 mem mem True := by
    have hDis := disableFrameBorrows_eq_of_callerOwned hInv.borrowsCallerOwned
    have hG := ReturnMemGoalV2026.of_root_return (fun _ => False) 2 mem trivial
    rw [hDis] at hG; exact hG
  refine cutExecTreeV2026_sound (body := canaryRetagFnEntryU8Body)
    (cfg := CutConfigV2026.empty) (fuel := 8) (args := [.ptr p 8])
    (sf := initCutSymFrameV2026 canaryRetagFnEntryU8Body)
    hInv hFr canary_retag_fnEntry_u8_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) ?_
  intro s₁ v₁ hMemEq0 hLen₁0 hSlot₁ hVRel₁
  have hMemEq : s₁.memory = mem := hMemEq0
  have hLen₁ : length s₁.frame.locals = 2 := hLen₁0
  have hEqV₁ : Value.ptr p 8 = v₁ := by injection hVRel₁
  subst hEqV₁
  have hInvS₁ :
      CutRunMemInvV2026 canaryRetagFnEntryU8Body (length s₁.frame.locals)
        s₁.memory := by
    rw [hLen₁, hMemEq]
    exact hInv.toRun canaryRetagFnEntryU8Body
  let ⟨hEv, hSet, hStep, hConf, hNoDang, hNoRo⟩ :=
    evalStmt_retag_global_preserves_confinement
      (body := canaryRetagFnEntryU8Body) (retagKind := .fnEntry) (s := s₁)
      (lid := 1) (decls := canaryRetagFnEntryU8Body.localDecls)
      (layouts := canaryLayouts) (parentPtr := p) (ptrSz := 8)
      (decl := canaryDecl "x" canaryRefU8Ty) (mutability := .not)
      (pointee := .uint .u8) (alloc := alloc) (callerGlobals := mem.globals)
      hInvS₁ (by rw [hMemEq]) hSlot₁ rfl rfl rfl
      (by rw [hMemEq]; exact hNoBorrow)
      (by rw [hMemEq]; exact hGlobal)
      (fun h => by cases h) hInBounds
  have hStep2 : CutMemStepV2026 2 mem mem := by
    rw [← hMemEq, ← hLen₁]; exact hStep
  rw [hMemEq] at hEv hNoDang hNoRo
  rw [hLen₁] at hNoDang
  refine ⟨.ptr p 8, s₁.frame.locals, mem, hEv, hSet, hStep2,
    Or.inl ⟨rfl,
      (fun pPtr _ hEq => by
        injection hEq with hPp _
        rw [← hPp]
        exact ⟨alloc, hGlobal, fun h => by cases h⟩),
      (fun _ _ hAgg => by cases hAgg)⟩,
    fun w hW => ?_, fun _ _ => rfl, fun ret hRet => ?_⟩
  · let ⟨u, hU, hRb⟩ := hW
    have hEqU : Value.ptr p 8 = u := by injection hU
    subst hEqU
    cases hRb with
    | inl hEq => rw [hEq.1]
    | inr hC =>
      let ⟨_, _, _, _, _, _, hEq, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hC
      rw [hEq]
  · let ⟨u, hU, hRb⟩ := hRet
    have hEqU : Value.ptr p 8 = u := by injection hU
    subst hEqU
    cases hRb with
    | inl hEq =>
      rw [hEq.1]
      exact ⟨rfl, rfl, hRetGoal, hConf, hNoDang, hNoRo⟩
    | inr hC =>
      let ⟨pPtr, _, _, _, _, hP, _, _, _, hLk, _, _, _, _, _, _, _, _, _, _⟩ := hC
      have hPEq : p = pPtr := by injection hP
      subst hPEq
      rw [hNoBorrow] at hLk
      cases hLk

/-! ### Canary Family 3f/3g: Mutable `&mut u8` Reborrow & `fnEntry` Retag -/

/-- Concrete `V2026_06_01` `CapturedMir` body for
`reborrow_mut_u8(x: &mut u8) -> &mut u8`:
`_2 = &mut (*_1); _0 = move _2; return_`. -/
def canaryReborrowMutU8Body : CapturedMir :=
  mkCanaryBody "canary::reborrow_mut_u8" 1
    [ canaryDecl "_0" canaryRefMutU8Ty
    , canaryDecl "x" canaryRefMutU8Ty
    , canaryDecl "rb" canaryRefMutU8Ty ]
    [ { statements :=
          [ canaryStmt (.storageLive 2)
          , canaryStmt (.assign (canaryPlace 2)
              (.ref (.mut false) { local_ := 1, projection := [.deref] }))
          , canaryStmt (.assign (canaryPlace 0) (.use (.move (canaryPlace 2))))
          , canaryStmt (.storageDead 2) ]
        terminator := canaryTerm .return_
        isCleanup := false } ]

/-- Stage A produces the exact `.reborrow .mut (.arg 0)` tree by `rfl`. -/
theorem canary_reborrow_mut_u8_tree :
    cutExecTreeV2026 canaryReborrowMutU8Body CutConfigV2026.empty 10
      (initCutSymFrameV2026 canaryReborrowMutU8Body) [] =
      .ok (.ret (.reborrow .mut (.arg 0))
        [ .reborrowValid (.mut false) 1 (.arg 0)
        , .nonUninit (.reborrow .mut (.arg 0))
        , .validLoaded (.move (canaryPlace 2)) (.reborrow .mut (.arg 0)) ]) :=
  rfl

/-- Canary 3f: Mutable `&mut u8` deref-reborrow verified over arbitrary
caller-owned `Memory`, exercising `ReborrowPermMatchesMutV2026 .mut` (proving
the child borrow is strictly reserved mutable `.reservedFrz _ ∨ .reservedIM`,
with exact offset `0`, strict child tag `tag < cp.tag`, parent lineage, and
full `CutMemStepV2026`). -/
theorem canary_reborrow_mut_u8_callerLocal_verified (tag targetByte : Nat)
    (mem : Memory)
    (hInv : CutEntryMemInvV2026 3 mem)
    (hNoGlob : lookupGlobalAlloc mem.globals tag = none)
    (hLook :
      lookupBorrow mem.borrows tag =
        some { tag := tag
               targetLocal := 3
               targetProjection := []
               perm := .unique
               rangeOffset := 0
               rangeLen := 1
               parentTag := none
               targetFrameDepth := 0
               allocDead := false })
    (hCallerTarget :
      get? mem.callerLocals 3 = some (.init (.scalar ⟨targetByte, 1⟩)))
    (hNoReadUB :
      (match mem.borrows with
       | [] => false
       | _ :: rest =>
         match rest with
         | [] => false
         | _ :: _ =>
           hasTreeReadUB mem.borrows mem.borrows mem.activeProtectors
             3 (.some tag) [] 0 1 0) = false) :
    let p : ProvenancePtr := { allocId := tag, offsetBytes := 0 }
    RunsV2026 canaryReborrowMutU8Body
      (fun out =>
        ∃ (cp : ProvenancePtr) (mem' : Memory) (cE : BorrowEntry),
          out = .normal (.ptr cp 8, mem') ∧
          cp.offsetBytes = 0 ∧
          tag < cp.tag ∧
          CutMemStepV2026 3 mem mem' ∧
          mem'.activeProtectors = mem.activeProtectors ∧
          mem'.nextTag = Nat.add mem.nextTag 1 ∧
          lookupBorrow mem'.borrows cp.tag = some cE ∧
          cE.targetLocal = 3 ∧
          cE.targetFrameDepth = 0 ∧
          cE.targetProjection = [] ∧
          cE.rangeOffset = 0 ∧
          cE.rangeLen = 1 ∧
          cE.allocDead = false ∧
          cE.parentTag = some tag ∧
          ReborrowPermMatchesMutV2026 .mut cE.perm ∧
          get? mem'.callerLocals 3 =
            some (.init (.scalar ⟨targetByte, 1⟩)) ∧
          ValueNoFrameDanglingPtrV2026 0 3 mem' (.ptr cp 8) ∧
          HasEscapingRodataPtrV2026 mem.globals mem' (.ptr cp 8) = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryReborrowMutU8Body [.ptr p 8] mem []) := by
  intro p
  let parentEntry : BorrowEntry :=
    { tag := tag
      targetLocal := 3
      targetProjection := []
      perm := .unique
      rangeOffset := 0
      rangeLen := 1
      parentTag := none
      targetFrameDepth := 0
      allocDead := false }
  have hFr := initCutSymFrameV2026_rel (body := canaryReborrowMutU8Body)
    (args := [.ptr p 8]) (mem := mem) rfl
  refine cutExecTreeV2026_sound (body := canaryReborrowMutU8Body)
    (cfg := CutConfigV2026.empty) (fuel := 10) (args := [.ptr p 8])
    (sf := initCutSymFrameV2026 canaryReborrowMutU8Body)
    hInv hFr canary_reborrow_mut_u8_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) ?_
  intro ls v hLen hSlot hVRel
  have hEqV : Value.ptr p 8 = v := by injection hVRel
  subst hEqV
  have hInvLs : CutEntryMemInvV2026 (length ls) mem := by rw [hLen]; exact hInv
  have hResolve :
      resolveRefDerefTarget? ls (.scalar ⟨targetByte, 1⟩) parentEntry p [] []
        canaryLayouts
        (placeTyResolved canaryReborrowMutU8Body.localDecls canaryLayouts
          { local_ := 1, projection := [.deref] })
        (placeTyResolved canaryReborrowMutU8Body.localDecls canaryLayouts
          { local_ := 1, projection := [.deref] })
        false canaryReborrowMutU8Body.localDecls canaryLayouts =
      some (some ([], 0)) := rfl
  let ⟨mem', hEv, hMemStep,
      ⟨childE, hChildLk, hChLoc, hChDep, hChProj, hChROff, hChRLen, hChDead,
        hChPar, _, hChPerm⟩,
      hTagLt, _, _, hTagEq, hProtEq, _⟩ :=
    evalRvalue_ref_deref_callerLocal_preserves_confinement
      (locals := ls) (borrowKind := .mut false) (srcLid := 1)
      (mem := mem) (decls := canaryReborrowMutU8Body.localDecls)
      (layouts := canaryLayouts) (parentPtr := p) (ptrSz := 8)
      (parentEntry := parentEntry) (targetRootVal := .scalar ⟨targetByte, 1⟩)
      (fullProj := []) (residualOffset := 0) (callerGlobals := mem.globals)
      (hInvLs.toRun canaryReborrowMutU8Body) rfl hSlot rfl rfl hLook trivial
      hCallerTarget hResolve hNoReadUB rfl
  let childPtr : ProvenancePtr := { allocId := mem.nextTag, offsetBytes := 0 }
  let ⟨pE', hPLk', hPLoc', hPDep', hPProj', _, hPROff', hPRLen', hPDead', _,
    _⟩ := hMemStep.borrowsMetaPreserved p.tag parentEntry hLook
  have hStep3 : CutMemStepV2026 3 mem mem' := by
    change CutMemStepV2026
      (length (initCutSymFrameV2026 canaryReborrowMutU8Body).locals) mem mem'
    rw [← hLen]; exact hMemStep
  have hRbRel :
      ReborrowValueRelV2026 .mut mem' 3 (.ptr p 8) (.ptr childPtr 8) :=
    Or.inr ⟨p, childPtr, 8, pE', childE, rfl, rfl, rfl, hTagLt, hPLk', hChildLk,
      hChLoc.trans hPLoc'.symm, hChDep.trans hPDep'.symm,
      hChProj.trans hPProj'.symm, hChROff.trans hPROff'.symm,
      hChRLen.trans hPRLen'.symm, hChDead.trans hPDead'.symm, hChPar, hChPerm,
      Or.inr (by rw [hChLoc]; exact Nat.le_refl 3)⟩
  refine ⟨.ptr childPtr 8, mem', hEv, hStep3, hRbRel, ?_⟩
  refine ⟨fun w hW => ?_, fun _ _ => rfl, fun ret hRet => ?_⟩
  · let ⟨u, hU, hRb⟩ := hW
    have hEqU : Value.ptr p 8 = u := by injection hU
    subst hEqU
    cases hRb with
    | inl hEq => rw [hEq.1]
    | inr hC =>
      let ⟨_, _, _, _, _, _, hEq, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hC
      rw [hEq]
  · let ⟨u, hU, hRb⟩ := hRet
    have hEqU : Value.ptr p 8 = u := by injection hU
    subst hEqU
    have hNoDang' : ValueNoFrameDanglingPtrV2026 0 3 mem' ret :=
      (valueNoFrameDanglingPtr_of_entry_callerLocals hStep3.callStackNil
        hStep3.borrowsCallerOwned ret).1
    have hNoRo' : HasEscapingRodataPtrV2026 mem.globals mem' ret = false :=
      hasEscapingRodataPtr_entry_false mem.globals mem' hStep3.globalsEq ret
    cases hRb with
    | inl hEq =>
      let ⟨alloc, hGlob, _⟩ := hEq.2.1 p 8 rfl
      rw [hStep3.globalsEq, hNoGlob] at hGlob
      cases hGlob
    | inr hC =>
      let ⟨pPtr, cp, sz, pEn, cEn, hP1, hP2, hOff, hTagGt, hLkP, hLkC, hLoc,
        hDep, hProj, hROff, hRLen, hDead, hPar, hPerm, _⟩ := hC
      have hSzEq : sz = 8 := by injection hP1 with _ hS; exact hS.symm
      have hPEq : pPtr = p := by injection hP1 with hPp _; exact hPp.symm
      subst hSzEq; subst hPEq
      have hPEn : pEn = pE' := by
        rw [hPLk'] at hLkP
        injection hLkP with hE
        exact hE.symm
      subst hPEn
      have hNoU : valueContainsUninit ret = false := by rw [hP2]
      have hReferent :
          get? mem'.callerLocals 3 = some (.init (.scalar ⟨targetByte, 1⟩)) := by
        rw [hStep3.framed.callerLocalsEq]
        exact hCallerTarget
      subst hP2
      exact ⟨hNoU, cp, mem', cEn, rfl, hOff, hTagGt, hStep3, hProtEq, hTagEq,
        hLkC, hLoc.trans hPLoc', hDep.trans hPDep', hProj.trans hPProj',
        hROff.trans hPROff', hRLen.trans hPRLen', hDead.trans hPDead', hPar,
        hPerm, hReferent, hNoDang', hNoRo'⟩

/-- Non-vacuity witness for Canary 3f: concrete caller memory proving pure
symbolic execution pins the exact mutable reborrow pointer `⟨2, 0⟩` and
`ReborrowPermMatchesMutV2026 .mut`. -/
theorem canary_reborrow_mut_u8_concrete (targetByte : Nat) :
    let mem0 : Memory := canaryRetagConcreteMemV2026 targetByte
    RunsV2026 canaryReborrowMutU8Body
      (fun out =>
        ∃ (mem' : Memory) (cE : BorrowEntry),
          out = .normal (.ptr { allocId := 2, offsetBytes := 0 } 8, mem') ∧
          CutMemStepV2026 3 mem0 mem' ∧
          lookupBorrow mem'.borrows 2 = some cE ∧
          cE.parentTag = some 1 ∧
          ReborrowPermMatchesMutV2026 .mut cE.perm ∧
          ValueNoFrameDanglingPtrV2026 0 3 mem'
            (.ptr { allocId := 2, offsetBytes := 0 } 8))
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryReborrowMutU8Body [.ptr { allocId := 1, offsetBytes := 0 } 8]
        mem0 []) := by
  intro mem0
  have hSym :=
    canary_reborrow_mut_u8_callerLocal_verified 1 targetByte mem0
      ⟨rfl, rfl,
        (fun e he => by
          cases he with
          | head _ => exact Or.inr (Nat.le_refl 3)
          | tail _ hNil => cases hNil),
        (fun e he => by
          cases he with
          | head _ => exact Nat.lt_succ_self 1
          | tail _ hNil => cases hNil)⟩
      rfl rfl rfl rfl
  refine runsV2026_mono (fun out h => ?_) hSym
  let ⟨cp, mem', cE, hOut, hOff, hGt1, hStep, _, hTagEq, hCLk, _, _, _, _, _,
    _, hCPar, hCPerm, _, hNoDang, _⟩ := h
  have hLt3 : cp.tag < 3 := by
    have hTagEqE : cE.tag = cp.tag := lookupBorrow_tag_eq hCLk
    have hLt := hStep.nextTagFresh cE (lookupBorrow_mem hCLk)
    rw [hTagEqE, hTagEq] at hLt
    exact hLt
  have hTag2 : cp.tag = 2 := by
    cases cp with
    | mk aid off =>
      dsimp only [ProvenancePtr.tag] at hGt1 hLt3 ⊢
      cases aid with
      | zero => cases hGt1
      | succ k1 =>
        cases k1 with
        | zero => exact False.elim (Nat.not_lt_of_ge (Nat.le_refl 1) hGt1)
        | succ k2 =>
          cases k2 with
          | zero => rfl
          | succ k3 =>
            exact False.elim
              (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ
                (Nat.succ_le_succ (Nat.zero_le k3)))) hLt3)
  have hCpEq : cp = { allocId := 2, offsetBytes := 0 } := by
    cases cp with
    | mk aid off =>
      dsimp only [ProvenancePtr.tag] at hTag2 hOff
      subst hTag2; subst hOff; rfl
  subst hCpEq
  exact ⟨mem', cE, hOut, hStep, hCLk, hCPar, hCPerm, hNoDang⟩

/-- Concrete `V2026_06_01` `CapturedMir` body for
`id_ref_mut_retag_fnEntry(x: &mut u8) -> &mut u8`: executes
`StatementKind.retag .fnEntry _1` followed by `_0 = move _1; return_`. -/
def canaryRetagFnEntryMutU8Body : CapturedMir :=
  mkCanaryBody "canary::id_ref_mut_retag_fnEntry" 1
    [ canaryDecl "_0" canaryRefMutU8Ty
    , canaryDecl "x" canaryRefMutU8Ty ]
    [ { statements :=
          [ canaryStmt (.retag .fnEntry (canaryPlace 1))
          , canaryStmt (.assign (canaryPlace 0) (.use (.move (canaryPlace 1)))) ]
        terminator := canaryTerm .return_
        isCleanup := false } ]

theorem canary_retag_fnEntry_mut_u8_tree :
    cutExecTreeV2026 canaryRetagFnEntryMutU8Body CutConfigV2026.empty 8
      (initCutSymFrameV2026 canaryRetagFnEntryMutU8Body) [] =
      .ok (.ret (.reborrow .mut (.arg 0))
        [ .retagValid .fnEntry 1 (.arg 0)
        , .nonUninit (.reborrow .mut (.arg 0))
        , .validLoaded (.move (canaryPlace 1)) (.reborrow .mut (.arg 0)) ]) :=
  rfl

/-- Canary 3g: Mutable `&mut u8` `StatementKind.retag .fnEntry` verified over
arbitrary byte offset `offset` and arbitrary caller-owned `Memory`, proving
protected fresh child creation, exact offset preservation, strict child tag
ordering, and `ReborrowPermMatchesMutV2026 .mut`. -/
theorem canary_retag_fnEntry_mut_u8_callerLocal_verified
    (tag offset targetByte : Nat) (mem : Memory)
    (hInv : CutEntryMemInvV2026 2 mem)
    (hNoGlob : lookupGlobalAlloc mem.globals tag = none)
    (hLook :
      lookupBorrow mem.borrows tag =
        some { tag := tag
               targetLocal := 3
               targetProjection := []
               perm := .unique
               rangeOffset := 0
               rangeLen := 1
               parentTag := none
               targetFrameDepth := 0
               allocDead := false })
    (hCallerTarget :
      get? mem.callerLocals 3 = some (.init (.scalar ⟨targetByte, 1⟩)))
    (hNoReadUB :
      hasTreeReadUB mem.borrows mem.borrows mem.activeProtectors
        3 (.some tag) [] 0 1 0 = false) :
    let p : ProvenancePtr := { allocId := tag, offsetBytes := offset }
    RunsV2026 canaryRetagFnEntryMutU8Body
      (fun out =>
        ∃ (cp : ProvenancePtr) (mem' : Memory) (protE cE : BorrowEntry),
          out = .normal (.ptr cp 8, mem') ∧
          cp.offsetBytes = offset ∧
          tag < cp.tag ∧
          CutMemStepV2026 2 mem mem' ∧
          mem'.nextTag = Nat.add mem.nextTag 1 ∧
          mem'.nextProtector = Nat.add mem.nextProtector 1 ∧
          mem'.activeProtectors = mem.nextProtector :: mem.activeProtectors ∧
          lookupBorrow mem'.borrows mem.nextTag = some protE ∧
          protE.protector = some mem.nextProtector ∧
          lookupBorrow mem'.borrows cp.tag = some cE ∧
          cE.targetLocal = 3 ∧
          cE.targetFrameDepth = 0 ∧
          cE.targetProjection = [] ∧
          cE.rangeOffset = 0 ∧
          cE.rangeLen = 1 ∧
          cE.allocDead = false ∧
          cE.parentTag = some tag ∧
          ReborrowPermMatchesMutV2026 .mut cE.perm ∧
          get? mem'.callerLocals 3 =
            some (.init (.scalar ⟨targetByte, 1⟩)) ∧
          ValueNoFrameDanglingPtrV2026 0 2 mem' (.ptr cp 8) ∧
          HasEscapingRodataPtrV2026 mem.globals mem' (.ptr cp 8) = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryRetagFnEntryMutU8Body [.ptr p 8] mem []) := by
  intro p
  let parentEntry : BorrowEntry :=
    { tag := tag
      targetLocal := 3
      targetProjection := []
      perm := .unique
      rangeOffset := 0
      rangeLen := 1
      parentTag := none
      targetFrameDepth := 0
      allocDead := false }
  have hFr := initCutSymFrameV2026_rel (body := canaryRetagFnEntryMutU8Body)
    (args := [.ptr p 8]) (mem := mem) rfl
  refine cutExecTreeV2026_sound (body := canaryRetagFnEntryMutU8Body)
    (cfg := CutConfigV2026.empty) (fuel := 8) (args := [.ptr p 8])
    (sf := initCutSymFrameV2026 canaryRetagFnEntryMutU8Body)
    hInv hFr canary_retag_fnEntry_mut_u8_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) ?_
  intro s₁ v₁ hMemEq0 hLen₁0 hSlot₁ hVRel₁
  have hMemEq : s₁.memory = mem := hMemEq0
  have hLen₁ : length s₁.frame.locals = 2 := hLen₁0
  have hEqV₁ : Value.ptr p 8 = v₁ := by injection hVRel₁
  subst hEqV₁
  let childPtr : ProvenancePtr :=
    { allocId := mem.nextTag, offsetBytes := offset }
  have hLt₁ : 1 < s₁.frame.locals.length := by
    have h1 : 1 < length s₁.frame.locals := by rw [hLen₁]; exact Nat.lt_succ_self 1
    exact h1
  let locals₁ : List LocalSlot :=
    s₁.frame.locals.set 1 (.init (.ptr childPtr 8))
  have hSet₁ :
      set? s₁.frame.locals 1 (.init (.ptr childPtr 8)) = some locals₁ := by
    unfold set?
    rw [ite_true_of hLt₁]
  have hInvS₁ :
      CutRunMemInvV2026 canaryRetagFnEntryMutU8Body (length s₁.frame.locals)
        s₁.memory := by
    rw [hLen₁, hMemEq]
    exact hInv.toRun canaryRetagFnEntryMutU8Body
  have hLookS₁ : lookupBorrow s₁.memory.borrows tag = some parentEntry := by
    rw [hMemEq]; exact hLook
  have hNoUBS₁ :
      hasTreeReadUB s₁.memory.borrows s₁.memory.borrows
        s₁.memory.activeProtectors 3 (.some tag) [] 0 1 0 = false := by
    rw [hMemEq]; exact hNoReadUB
  have hSetS₁ :
      set? s₁.frame.locals 1
          (.init (.ptr
            { allocId := s₁.memory.nextTag, offsetBytes := p.offsetBytes } 8)) =
        some locals₁ := by
    rw [hMemEq]; exact hSet₁
  let ⟨mem', hEvalRetag, hMemStep,
      ⟨childE, hChildLk, hChLoc, hChDep, hChProj, hChROff, hChRLen, hChDead,
        hChPar, hChProt, hChPerm⟩,
      hTagLt, _, _, hTagEq, hProtNext, hActProt⟩ :=
    evalStmt_retag_fnEntry_callerLocal_preserves_confinement
      (body := canaryRetagFnEntryMutU8Body) (s := s₁) (lid := 1)
      (decls := canaryRetagFnEntryMutU8Body.localDecls)
      (layouts := canaryLayouts) (parentPtr := p) (ptrSz := 8)
      (decl := canaryDecl "x" canaryRefMutU8Ty) (mutability := .mut)
      (pointee := .uint .u8) (parentEntry := parentEntry)
      (locals' := locals₁) (callerGlobals := mem.globals)
      hInvS₁ (by rw [hMemEq]) hSlot₁ rfl rfl rfl hLookS₁ trivial
      hNoUBS₁ hSetS₁
  have hStep2 : CutMemStepV2026 2 mem mem' := by
    rw [← hMemEq, ← hLen₁]; exact hMemStep
  let ⟨pE', hPLk', hPLoc', hPDep', hPProj', _, hPROff', hPRLen', hPDead', _,
    _⟩ := hStep2.borrowsMetaPreserved p.tag parentEntry hLook
  have hChildLk' : lookupBorrow mem'.borrows mem.nextTag = some childE := by
    rw [← hMemEq]; exact hChildLk
  have hTagLt' : tag < mem.nextTag := by
    rw [← hMemEq]; exact hTagLt
  have hChProt' : childE.protector = some mem.nextProtector := by
    rw [← hMemEq]; exact hChProt
  have hTagEq' : mem'.nextTag = Nat.add mem.nextTag 1 := by
    rw [← hMemEq]; exact hTagEq
  have hProtNext' : mem'.nextProtector = Nat.add mem.nextProtector 1 := by
    rw [← hMemEq]; exact hProtNext
  have hActProt' :
      mem'.activeProtectors = mem.nextProtector :: mem.activeProtectors := by
    rw [← hMemEq]; exact hActProt
  have hRbRel :
      ReborrowValueRelV2026 .mut mem' 2 (.ptr p 8) (.ptr childPtr 8) :=
    Or.inr ⟨p, childPtr, 8, pE', childE, rfl, rfl, rfl, hTagLt', hPLk',
      hChildLk', hChLoc.trans hPLoc'.symm, hChDep.trans hPDep'.symm,
      hChProj.trans hPProj'.symm, hChROff.trans hPROff'.symm,
      hChRLen.trans hPRLen'.symm, hChDead.trans hPDead'.symm, hChPar, hChPerm,
      Or.inr (by rw [hChLoc]; exact Nat.le_succ 2)⟩
  refine ⟨.ptr childPtr 8, locals₁, mem', hEvalRetag, hSet₁, hStep2, hRbRel,
    ?_⟩
  refine ⟨fun w hW => ?_, fun _ _ => rfl, fun ret hRet => ?_⟩
  · let ⟨u, hU, hRb⟩ := hW
    have hEqU : Value.ptr p 8 = u := by injection hU
    subst hEqU
    cases hRb with
    | inl hEq => rw [hEq.1]
    | inr hC =>
      let ⟨_, _, _, _, _, _, hEq, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hC
      rw [hEq]
  · let ⟨u, hU, hRb⟩ := hRet
    have hEqU : Value.ptr p 8 = u := by injection hU
    subst hEqU
    have hNoDang' : ValueNoFrameDanglingPtrV2026 0 2 mem' ret :=
      (valueNoFrameDanglingPtr_of_entry_callerLocals hStep2.callStackNil
        hStep2.borrowsCallerOwned ret).1
    have hNoRo' : HasEscapingRodataPtrV2026 mem.globals mem' ret = false :=
      hasEscapingRodataPtr_entry_false mem.globals mem' hStep2.globalsEq ret
    cases hRb with
    | inl hEq =>
      let ⟨alloc, hGlob, _⟩ := hEq.2.1 p 8 rfl
      rw [hStep2.globalsEq, hNoGlob] at hGlob
      cases hGlob
    | inr hC =>
      let ⟨pPtr, cp, sz, pEn, cEn, hP1, hP2, hOff, hTagGt, hLkP, hLkC, hLoc,
        hDep, hProj, hROff, hRLen, hDead, hPar, hPerm, _⟩ := hC
      have hSzEq : sz = 8 := by injection hP1 with _ hS; exact hS.symm
      have hPEq : pPtr = p := by injection hP1 with hPp _; exact hPp.symm
      subst hSzEq; subst hPEq
      have hPEn : pEn = pE' := by
        rw [hPLk'] at hLkP
        injection hLkP with hE
        exact hE.symm
      subst hPEn
      have hNoU : valueContainsUninit ret = false := by rw [hP2]
      have hReferent :
          get? mem'.callerLocals 3 = some (.init (.scalar ⟨targetByte, 1⟩)) := by
        rw [hStep2.framed.callerLocalsEq]
        exact hCallerTarget
      subst hP2
      exact ⟨hNoU, cp, mem', childE, cEn, rfl, hOff, hTagGt, hStep2, hTagEq',
        hProtNext', hActProt', hChildLk', hChProt', hLkC, hLoc.trans hPLoc',
        hDep.trans hPDep', hProj.trans hPProj', hROff.trans hPROff',
        hRLen.trans hPRLen', hDead.trans hPDead', hPar, hPerm, hReferent,
        hNoDang', hNoRo'⟩

/-- Non-vacuity witness for Canary 3g: concrete caller memory where pure
symbolic execution pins the exact mutable `fnEntry`-retagged pointer `⟨2, 0⟩`,
fresh protector `some 7`, and `ReborrowPermMatchesMutV2026 .mut`. -/
theorem canary_retag_fnEntry_mut_u8_concrete (targetByte : Nat) :
    let mem0 : Memory := canaryRetagConcreteMemV2026 targetByte
    RunsV2026 canaryRetagFnEntryMutU8Body
      (fun out =>
        ∃ (mem' : Memory) (cE : BorrowEntry),
          out = .normal (.ptr { allocId := 2, offsetBytes := 0 } 8, mem') ∧
          CutMemStepV2026 2 mem0 mem' ∧
          mem'.activeProtectors = [7] ∧
          lookupBorrow mem'.borrows 2 = some cE ∧
          cE.protector = some 7 ∧
          cE.parentTag = some 1 ∧
          ReborrowPermMatchesMutV2026 .mut cE.perm ∧
          ValueNoFrameDanglingPtrV2026 0 2 mem'
            (.ptr { allocId := 2, offsetBytes := 0 } 8))
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryRetagFnEntryMutU8Body [.ptr { allocId := 1, offsetBytes := 0 } 8]
        mem0 []) := by
  intro mem0
  have hSym :=
    canary_retag_fnEntry_mut_u8_callerLocal_verified 1 0 targetByte mem0
      ⟨rfl, rfl,
        (fun e he => by
          cases he with
          | head _ => exact Or.inr (Nat.le_succ 2)
          | tail _ hNil => cases hNil),
        (fun e he => by
          cases he with
          | head _ => exact Nat.lt_succ_self 1
          | tail _ hNil => cases hNil)⟩
      rfl rfl rfl rfl
  refine runsV2026_mono (fun out h => ?_) hSym
  let ⟨cp, mem', protE, cE, hOut, hOff, hGt1, hStep, hTagEq, _, hAct, hProtLk,
    hProtId, hCLk, _, _, _, _, _, _, hCPar, hCPerm, _, hNoDang, _⟩ := h
  have hLt3 : cp.tag < 3 := by
    have hTagEqE : cE.tag = cp.tag := lookupBorrow_tag_eq hCLk
    have hLt := hStep.nextTagFresh cE (lookupBorrow_mem hCLk)
    rw [hTagEqE, hTagEq] at hLt
    exact hLt
  have hTag2 : cp.tag = 2 := by
    cases cp with
    | mk aid off =>
      dsimp only [ProvenancePtr.tag] at hGt1 hLt3 ⊢
      cases aid with
      | zero => cases hGt1
      | succ k1 =>
        cases k1 with
        | zero => exact False.elim (Nat.not_lt_of_ge (Nat.le_refl 1) hGt1)
        | succ k2 =>
          cases k2 with
          | zero => rfl
          | succ k3 =>
            exact False.elim
              (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ
                (Nat.succ_le_succ (Nat.zero_le k3)))) hLt3)
  have hCpEq : cp = { allocId := 2, offsetBytes := 0 } := by
    cases cp with
    | mk aid off =>
      dsimp only [ProvenancePtr.tag] at hTag2 hOff
      subst hTag2; subst hOff; rfl
  subst hCpEq
  have hProtCE : cE = protE := by
    dsimp only [mem0, canaryRetagConcreteMemV2026] at hProtLk
    dsimp only [ProvenancePtr.tag] at hCLk
    rw [hProtLk] at hCLk
    injection hCLk with hEq
    exact hEq.symm
  have hCProt : cE.protector = some 7 := by rw [hProtCE]; exact hProtId
  exact ⟨mem', cE, hOut, hStep, hAct, hCLk, hCProt, hCPar, hCPerm, hNoDang⟩

/-- Differential canary 3f-real (unmodified `stepMirFn`): direct `v2026Step`
execution of `canaryReborrowMutU8Body` on `canaryRetagConcreteMemV2026`
produces the exact mutable child pointer `⟨2, 0⟩` with
`perm = .reservedFrz false`, `parentTag = some 1`, and `protector = none`. -/
theorem canary_reborrow_mut_u8_concrete_real (targetByte : Nat) :
    RunsV2026 canaryReborrowMutU8Body
      (fun out =>
        ∃ (memRet : Memory) (childE : BorrowEntry),
          out = .normal (.ptr { allocId := 2, offsetBytes := 0 } 8, memRet) ∧
          memRet.nextTag = 3 ∧
          memRet.activeProtectors = [] ∧
          lookupBorrow memRet.borrows 2 = some childE ∧
          childE.perm = .reservedFrz false ∧
          childE.protector = none ∧
          childE.parentTag = some 1 ∧
          childE.targetLocal = 3 ∧
          childE.targetFrameDepth = 0)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryReborrowMutU8Body [.ptr { allocId := 1, offsetBytes := 0 } 8]
        (canaryRetagConcreteMemV2026 targetByte) []) :=
  runsV2026_step rfl
    (runsV2026_step rfl
      (runsV2026_step rfl
        (runsV2026_step rfl
          (runsV2026_done rfl
            ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))

/-- Differential canary 3g-real (unmodified `stepMirFn`): direct `v2026Step`
execution of `canaryRetagFnEntryMutU8Body` on `canaryRetagConcreteMemV2026`
produces the exact mutable protected child pointer `⟨2, 0⟩` with
`perm = .reservedFrz false`, `protector = some 7`, and
`activeProtectors = [7]`. -/
theorem canary_retag_fnEntry_mut_u8_concrete_real (targetByte : Nat) :
    RunsV2026 canaryRetagFnEntryMutU8Body
      (fun out =>
        ∃ (memRet : Memory) (childE : BorrowEntry),
          out = .normal (.ptr { allocId := 2, offsetBytes := 0 } 8, memRet) ∧
          memRet.nextTag = 3 ∧
          memRet.nextProtector = 8 ∧
          memRet.activeProtectors = [7] ∧
          lookupBorrow memRet.borrows 2 = some childE ∧
          childE.perm = .reservedFrz false ∧
          childE.protector = some 7 ∧
          childE.parentTag = some 1 ∧
          childE.targetLocal = 3 ∧
          childE.targetFrameDepth = 0)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryRetagFnEntryMutU8Body [.ptr { allocId := 1, offsetBytes := 0 } 8]
        (canaryRetagConcreteMemV2026 targetByte) []) :=
  runsV2026_step rfl
    (runsV2026_step rfl
      (runsV2026_done rfl
        ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))

/-- Differential canary 3g-joint: symbolic execution and direct `v2026Step`
execution agree on the exact mutable `fnEntry`-retagged outcome and final
memory (via `runsV2026_and`). -/
theorem canary_retag_fnEntry_mut_u8_concrete_joint (targetByte : Nat) :
    RunsV2026 canaryRetagFnEntryMutU8Body
      (fun out =>
        ∃ (mem' : Memory) (cE : BorrowEntry),
          out = .normal (.ptr { allocId := 2, offsetBytes := 0 } 8, mem') ∧
          CutMemStepV2026 2 (canaryRetagConcreteMemV2026 targetByte) mem' ∧
          mem'.activeProtectors = [7] ∧
          lookupBorrow mem'.borrows 2 = some cE ∧
          cE.perm = .reservedFrz false ∧
          cE.protector = some 7 ∧
          ValueNoFrameDanglingPtrV2026 0 2 mem'
            (.ptr { allocId := 2, offsetBytes := 0 } 8))
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryRetagFnEntryMutU8Body [.ptr { allocId := 1, offsetBytes := 0 } 8]
        (canaryRetagConcreteMemV2026 targetByte) []) := by
  refine runsV2026_mono (fun out h => ?_)
    (runsV2026_and (canary_retag_fnEntry_mut_u8_concrete targetByte)
      (canary_retag_fnEntry_mut_u8_concrete_real targetByte))
  let ⟨⟨mem', _, hOut, hStep, hAct, _, _, _, _, hNoDang⟩,
    ⟨memRet, childE, hOut', _, _, _, hLk', hPerm', hProt', _, _, _⟩⟩ := h
  have hEq := hOut.symm.trans hOut'
  injection hEq with hPair
  injection hPair with _ hMemEq
  subst hMemEq
  exact ⟨mem', childE, hOut, hStep, hAct, hLk', hPerm', hProt', hNoDang⟩

/-! ### Canary Family 3h: Wide-Slice `&[u8]` `StatementKind.retag .fnEntry` -/

/-- Concrete `V2026_06_01` `CapturedMir` body for
`id_slice_retag_fnEntry(x: &[u8]) -> &[u8]`: executes
`StatementKind.retag .fnEntry _1` (which invokes `attachBorrowProtector` on the
slice's data pointer tag) followed by `_0 = move _1; return_`. -/
def canaryRetagFnEntrySliceU8Body : CapturedMir :=
  mkCanaryBody "canary::id_slice_retag_fnEntry" 1
    [ canaryDecl "_0" canaryRefSliceU8Ty
    , canaryDecl "x" canaryRefSliceU8Ty ]
    [ { statements :=
          [ canaryStmt (.retag .fnEntry (canaryPlace 1))
          , canaryStmt (.assign (canaryPlace 0) (.use (.move (canaryPlace 1)))) ]
        terminator := canaryTerm .return_
        isCleanup := false } ]

theorem canary_retag_fnEntry_slice_u8_tree :
    cutExecTreeV2026 canaryRetagFnEntrySliceU8Body CutConfigV2026.empty 8
      (initCutSymFrameV2026 canaryRetagFnEntrySliceU8Body) [] =
      .ok (.ret (.reborrow .not (.arg 0))
        [ .retagValid .fnEntry 1 (.arg 0)
        , .nonUninit (.reborrow .not (.arg 0))
        , .validLoaded (.move (canaryPlace 1)) (.reborrow .not (.arg 0)) ]) :=
  rfl

/-- Canary 3h: End-to-end wide-slice `&[u8]` `StatementKind.retag .fnEntry`
over arbitrary offset, slice length, and caller-owned `Memory` (with NO
`lookupGlobalAlloc = none` side condition needed). Proves
`attachBorrowProtector` attaches fresh protector `mem.nextProtector` to the
slice's borrow tag while preserving `CutMemStepV2026`, exact returned fat-slice
value, and return confinement. -/
theorem canary_retag_fnEntry_slice_u8_callerLocal_verified
    (tag offset sliceLen : Nat) (parentEntry : BorrowEntry) (mem : Memory)
    (hInv : CutEntryMemInvV2026 2 mem)
    (hLook : lookupBorrow mem.borrows tag = some parentEntry)
    (hPerm : parentEntry.perm ≠ .disabled) :
    let p : ProvenancePtr := { allocId := tag, offsetBytes := offset }
    let sliceVal : Value := .aggregate 0 [.ptr p 8, .scalar ⟨sliceLen, 8⟩]
    RunsV2026 canaryRetagFnEntrySliceU8Body
      (fun out =>
        ∃ (mem' : Memory) (protE : BorrowEntry),
          out = .normal (sliceVal, mem') ∧
          CutMemStepV2026 2 mem mem' ∧
          mem'.nextProtector = Nat.add mem.nextProtector 1 ∧
          mem'.activeProtectors = mem.nextProtector :: mem.activeProtectors ∧
          lookupBorrow mem'.borrows tag = some protE ∧
          protE.protector = some mem.nextProtector ∧
          protE.targetLocal = parentEntry.targetLocal ∧
          protE.targetFrameDepth = parentEntry.targetFrameDepth ∧
          protE.perm = parentEntry.perm ∧
          ValueNoFrameDanglingPtrV2026 0 2 mem' sliceVal ∧
          HasEscapingRodataPtrV2026 mem.globals mem' sliceVal = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryRetagFnEntrySliceU8Body [sliceVal] mem []) := by
  intro p sliceVal
  have hFr := initCutSymFrameV2026_rel (body := canaryRetagFnEntrySliceU8Body)
    (args := [sliceVal]) (mem := mem) rfl
  refine cutExecTreeV2026_sound (body := canaryRetagFnEntrySliceU8Body)
    (cfg := CutConfigV2026.empty) (fuel := 8) (args := [sliceVal])
    (sf := initCutSymFrameV2026 canaryRetagFnEntrySliceU8Body)
    hInv hFr canary_retag_fnEntry_slice_u8_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) ?_
  intro s₁ v₁ hMemEq0 hLen₁0 hSlot₁ hVRel₁
  have hMemEq : s₁.memory = mem := hMemEq0
  have hLen₁ : length s₁.frame.locals = 2 := hLen₁0
  have hEqV₁ : sliceVal = v₁ := by injection hVRel₁
  subst hEqV₁
  have hInvS₁ :
      CutRunMemInvV2026 canaryRetagFnEntrySliceU8Body (length s₁.frame.locals)
        s₁.memory := by
    rw [hLen₁, hMemEq]
    exact hInv.toRun canaryRetagFnEntrySliceU8Body
  have hLookS₁ : lookupBorrow s₁.memory.borrows tag = some parentEntry := by
    rw [hMemEq]; exact hLook
  let ⟨hEvalRetag, hSetS₁, hMemStep,
      ⟨protE, hPLk, hPLoc, hPDep, _, _, _, _, hPPerm, hPProt⟩,
      hNoDang, hNoRo, _, _⟩ :=
    evalStmt_retag_fnEntry_fatSlice_callerLocal_preserves_confinement
      (body := canaryRetagFnEntrySliceU8Body) (s := s₁) (lid := 1)
      (decls := canaryRetagFnEntrySliceU8Body.localDecls)
      (layouts := canaryLayouts) (parentPtr := p) (lenSc := ⟨sliceLen, 8⟩)
      (decl := canaryDecl "x" canaryRefSliceU8Ty) (mutability := .not)
      (pointee := .slice (.uint .u8)) (parentEntry := parentEntry)
      (callerGlobals := mem.globals)
      hInvS₁ (by rw [hMemEq]) hSlot₁ rfl rfl rfl hLookS₁ hPerm
  let mem' : Memory :=
    { s₁.memory with
      borrows :=
        attachBorrowProtector s₁.memory.borrows p.tag
          s₁.memory.nextProtector
      activeProtectors := s₁.memory.nextProtector :: s₁.memory.activeProtectors
      nextProtector := Nat.add s₁.memory.nextProtector 1 }
  have hStep2 : CutMemStepV2026 2 mem mem' := by
    rw [← hMemEq, ← hLen₁]; exact hMemStep
  have hProtNext' : mem'.nextProtector = Nat.add mem.nextProtector 1 := by
    rw [← hMemEq]
  have hActProt' :
      mem'.activeProtectors = mem.nextProtector :: mem.activeProtectors := by
    rw [← hMemEq]
  have hPProt' : protE.protector = some mem.nextProtector := by
    rw [← hMemEq]; exact hPProt
  have hRbRel : ReborrowValueRelV2026 .not mem' 2 sliceVal sliceVal :=
    Or.inl ⟨rfl,
      (fun _ _ hP => by dsimp only [sliceVal] at hP; cases hP),
      (fun pPtr _ hAgg => by
        dsimp only [sliceVal] at hAgg
        injection hAgg with _ hFs
        injection hFs with hHd _
        injection hHd with hPp _
        rw [← hPp]
        exact Or.inr ⟨protE, hPLk, (by rw [hPPerm]; exact hPerm),
          hStep2.borrowsCallerOwned protE (lookupBorrow_mem hPLk)⟩)⟩
  refine ⟨sliceVal, s₁.frame.locals, mem', hEvalRetag, hSetS₁, hStep2, hRbRel,
    ?_⟩
  refine ⟨fun w hW => ?_, fun _ _ => rfl, fun ret hRet => ?_⟩
  · let ⟨u, hU, hRb⟩ := hW
    have hEqU : sliceVal = u := by injection hU
    subst hEqU
    cases hRb with
    | inl hEq => rw [hEq.1]
    | inr hC =>
      let ⟨_, _, _, _, _, hP, _⟩ := hC
      dsimp only [sliceVal] at hP
      cases hP
  · let ⟨u, hU, hRb⟩ := hRet
    have hEqU : sliceVal = u := by injection hU
    subst hEqU
    cases hRb with
    | inr hC =>
      let ⟨_, _, _, _, _, hP, _⟩ := hC
      dsimp only [sliceVal] at hP
      cases hP
    | inl hEq =>
      rw [hEq.1]
      rw [hLen₁] at hNoDang
      exact ⟨rfl, mem', protE, rfl, hStep2, hProtNext', hActProt', hPLk,
        hPProt', hPLoc, hPDep, hPPerm, hNoDang, hNoRo⟩

/-- Non-vacuity and real-semantics differential witness for Canary 3h: concrete
wide slice `&[u8]` over `canaryRetagConcreteMemV2026`, proved both symbolically
(`canary_retag_fnEntry_slice_u8_callerLocal_verified`) and by direct
`v2026Step` execution. -/
theorem canary_retag_fnEntry_slice_u8_concrete (targetByte sliceLen : Nat) :
    let mem0 : Memory := canaryRetagConcreteMemV2026 targetByte
    let sliceVal : Value :=
      .aggregate 0 [.ptr { allocId := 1, offsetBytes := 0 } 8,
        .scalar ⟨sliceLen, 8⟩]
    RunsV2026 canaryRetagFnEntrySliceU8Body
      (fun out =>
        ∃ (mem' : Memory) (protE : BorrowEntry),
          out = .normal (sliceVal, mem') ∧
          CutMemStepV2026 2 mem0 mem' ∧
          mem'.nextProtector = 8 ∧
          mem'.activeProtectors = [7] ∧
          lookupBorrow mem'.borrows 1 = some protE ∧
          protE.protector = some 7 ∧
          protE.perm = .unique ∧
          ValueNoFrameDanglingPtrV2026 0 2 mem' sliceVal)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryRetagFnEntrySliceU8Body [sliceVal] mem0 []) := by
  intro mem0 sliceVal
  have hSym :=
    canary_retag_fnEntry_slice_u8_callerLocal_verified 1 0 sliceLen
      { tag := 1, targetLocal := 3, targetProjection := [], perm := .unique,
        rangeOffset := 0, rangeLen := 1, parentTag := none,
        targetFrameDepth := 0, allocDead := false }
      mem0
      ⟨rfl, rfl,
        (fun e he => by
          cases he with
          | head _ => exact Or.inr (Nat.le_succ 2)
          | tail _ hNil => cases hNil),
        (fun e he => by
          cases he with
          | head _ => exact Nat.lt_succ_self 1
          | tail _ hNil => cases hNil)⟩
      rfl (fun h => by cases h)
  refine runsV2026_mono (fun out h => ?_) hSym
  let ⟨mem', protE, hOut, hStep, hPN, hAct, hLk, hProt, _, _, hPerm, hNoDang,
    _⟩ := h
  exact ⟨mem', protE, hOut, hStep, hPN, hAct, hLk, hProt, hPerm, hNoDang⟩

theorem canary_retag_fnEntry_slice_u8_concrete_real (targetByte sliceLen : Nat) :
    let mem0 : Memory := canaryRetagConcreteMemV2026 targetByte
    let sliceVal : Value :=
      .aggregate 0 [.ptr { allocId := 1, offsetBytes := 0 } 8,
        .scalar ⟨sliceLen, 8⟩]
    RunsV2026 canaryRetagFnEntrySliceU8Body
      (fun out =>
        ∃ (memRet : Memory) (protE : BorrowEntry),
          out = .normal (sliceVal, memRet) ∧
          memRet.nextProtector = 8 ∧
          memRet.activeProtectors = [7] ∧
          lookupBorrow memRet.borrows 1 = some protE ∧
          protE.protector = some 7)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryRetagFnEntrySliceU8Body [sliceVal] mem0 []) :=
  runsV2026_step rfl
    (runsV2026_step rfl
      (runsV2026_done rfl ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩))

/-! ### Canary Family 3i: Wide-Slice `&mut [u8]` `fnEntry` & `.default` Retag -/

/-- Concrete `V2026_06_01` `CapturedMir` body for
`id_mut_slice_retag_fnEntry(x: &mut [u8]) -> &mut [u8]`. -/
def canaryRetagFnEntryMutSliceU8Body : CapturedMir :=
  mkCanaryBody "canary::id_mut_slice_retag_fnEntry" 1
    [ canaryDecl "_0" canaryRefMutSliceU8Ty
    , canaryDecl "x" canaryRefMutSliceU8Ty ]
    [ { statements :=
          [ canaryStmt (.retag .fnEntry (canaryPlace 1))
          , canaryStmt (.assign (canaryPlace 0) (.use (.move (canaryPlace 1)))) ]
        terminator := canaryTerm .return_
        isCleanup := false } ]

theorem canary_retag_fnEntry_mut_slice_u8_tree :
    cutExecTreeV2026 canaryRetagFnEntryMutSliceU8Body CutConfigV2026.empty 8
      (initCutSymFrameV2026 canaryRetagFnEntryMutSliceU8Body) [] =
      .ok (.ret (.reborrow .mut (.arg 0))
        [ .retagValid .fnEntry 1 (.arg 0)
        , .nonUninit (.reborrow .mut (.arg 0))
        , .validLoaded (.move (canaryPlace 1)) (.reborrow .mut (.arg 0)) ]) :=
  rfl

/-- Canary 3i: End-to-end mutable wide-slice `&mut [u8]` `retag .fnEntry` over
arbitrary offset, slice length, and caller-owned `Memory`. Requires
`parentEntry.perm ≠ .disabled ∧ parentEntry.perm ≠ .frozen`, discharges
non-vacuous `ReborrowValueRelV2026 .mut`, attaches fresh protector
`mem.nextProtector`, and preserves `CutMemStepV2026` and return confinement. -/
theorem canary_retag_fnEntry_mut_slice_u8_callerLocal_verified
    (tag offset sliceLen : Nat) (parentEntry : BorrowEntry) (mem : Memory)
    (hInv : CutEntryMemInvV2026 2 mem)
    (hLook : lookupBorrow mem.borrows tag = some parentEntry)
    (hPerm : parentEntry.perm ≠ .disabled ∧ parentEntry.perm ≠ .frozen) :
    let p : ProvenancePtr := { allocId := tag, offsetBytes := offset }
    let sliceVal : Value := .aggregate 0 [.ptr p 8, .scalar ⟨sliceLen, 8⟩]
    RunsV2026 canaryRetagFnEntryMutSliceU8Body
      (fun out =>
        ∃ (mem' : Memory) (protE : BorrowEntry),
          out = .normal (sliceVal, mem') ∧
          CutMemStepV2026 2 mem mem' ∧
          mem'.nextProtector = Nat.add mem.nextProtector 1 ∧
          mem'.activeProtectors = mem.nextProtector :: mem.activeProtectors ∧
          lookupBorrow mem'.borrows tag = some protE ∧
          protE.protector = some mem.nextProtector ∧
          protE.perm = parentEntry.perm ∧
          ValueNoFrameDanglingPtrV2026 0 2 mem' sliceVal ∧
          HasEscapingRodataPtrV2026 mem.globals mem' sliceVal = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryRetagFnEntryMutSliceU8Body [sliceVal] mem []) := by
  intro p sliceVal
  have hFr := initCutSymFrameV2026_rel (body := canaryRetagFnEntryMutSliceU8Body)
    (args := [sliceVal]) (mem := mem) rfl
  refine cutExecTreeV2026_sound (body := canaryRetagFnEntryMutSliceU8Body)
    (cfg := CutConfigV2026.empty) (fuel := 8) (args := [sliceVal])
    (sf := initCutSymFrameV2026 canaryRetagFnEntryMutSliceU8Body)
    hInv hFr canary_retag_fnEntry_mut_slice_u8_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) ?_
  intro s₁ v₁ hMemEq0 hLen₁0 hSlot₁ hVRel₁
  have hMemEq : s₁.memory = mem := hMemEq0
  have hLen₁ : length s₁.frame.locals = 2 := hLen₁0
  have hEqV₁ : sliceVal = v₁ := by injection hVRel₁
  subst hEqV₁
  have hInvS₁ :
      CutRunMemInvV2026 canaryRetagFnEntryMutSliceU8Body (length s₁.frame.locals)
        s₁.memory := by
    rw [hLen₁, hMemEq]
    exact hInv.toRun canaryRetagFnEntryMutSliceU8Body
  have hLookS₁ : lookupBorrow s₁.memory.borrows tag = some parentEntry := by
    rw [hMemEq]; exact hLook
  let ⟨hEvalRetag, hSetS₁, hMemStep,
      ⟨protE, hPLk, _, _, _, _, _, _, hPPerm, hPProt⟩,
      hNoDang, hNoRo, _, _⟩ :=
    evalStmt_retag_fnEntry_fatSlice_callerLocal_preserves_confinement
      (body := canaryRetagFnEntryMutSliceU8Body) (s := s₁) (lid := 1)
      (decls := canaryRetagFnEntryMutSliceU8Body.localDecls)
      (layouts := canaryLayouts) (parentPtr := p) (lenSc := ⟨sliceLen, 8⟩)
      (decl := canaryDecl "x" canaryRefMutSliceU8Ty) (mutability := .mut)
      (pointee := .slice (.uint .u8)) (parentEntry := parentEntry)
      (callerGlobals := mem.globals)
      hInvS₁ (by rw [hMemEq]) hSlot₁ rfl rfl rfl hLookS₁ hPerm
  let mem' : Memory :=
    { s₁.memory with
      borrows :=
        attachBorrowProtector s₁.memory.borrows p.tag
          s₁.memory.nextProtector
      activeProtectors := s₁.memory.nextProtector :: s₁.memory.activeProtectors
      nextProtector := Nat.add s₁.memory.nextProtector 1 }
  have hStep2 : CutMemStepV2026 2 mem mem' := by
    rw [← hMemEq, ← hLen₁]; exact hMemStep
  have hProtNext' : mem'.nextProtector = Nat.add mem.nextProtector 1 := by
    rw [← hMemEq]
  have hActProt' :
      mem'.activeProtectors = mem.nextProtector :: mem.activeProtectors := by
    rw [← hMemEq]
  have hPProt' : protE.protector = some mem.nextProtector := by
    rw [← hMemEq]; exact hPProt
  have hRbRel : ReborrowValueRelV2026 .mut mem' 2 sliceVal sliceVal :=
    Or.inl ⟨rfl,
      (fun _ _ hP => by dsimp only [sliceVal] at hP; cases hP),
      (fun pPtr _ hAgg => by
        dsimp only [sliceVal] at hAgg
        injection hAgg with _ hFs
        injection hFs with hHd _
        injection hHd with hPp _
        rw [← hPp]
        exact Or.inr ⟨protE, hPLk, (by rw [hPPerm]; exact hPerm.1),
          hStep2.borrowsCallerOwned protE (lookupBorrow_mem hPLk)⟩)⟩
  refine ⟨sliceVal, s₁.frame.locals, mem', hEvalRetag, hSetS₁, hStep2, hRbRel,
    ?_⟩
  refine ⟨fun w hW => ?_, fun _ _ => rfl, fun ret hRet => ?_⟩
  · let ⟨u, hU, hRb⟩ := hW
    have hEqU : sliceVal = u := by injection hU
    subst hEqU
    cases hRb with
    | inl hEq => rw [hEq.1]
    | inr hC =>
      let ⟨_, _, _, _, _, hP, _⟩ := hC
      dsimp only [sliceVal] at hP
      cases hP
  · let ⟨u, hU, hRb⟩ := hRet
    have hEqU : sliceVal = u := by injection hU
    subst hEqU
    cases hRb with
    | inr hC =>
      let ⟨_, _, _, _, _, hP, _⟩ := hC
      dsimp only [sliceVal] at hP
      cases hP
    | inl hEq =>
      rw [hEq.1]
      rw [hLen₁] at hNoDang
      exact ⟨rfl, mem', protE, rfl, hStep2, hProtNext', hActProt', hPLk,
        hPProt', hPPerm, hNoDang, hNoRo⟩

/-- Differential concrete witness for Canary 3i (`&mut [u8]` `fnEntry` retag),
proved both symbolically and directly on unmodified `v2026Step`. -/
theorem canary_retag_fnEntry_mut_slice_u8_concrete (targetByte sliceLen : Nat) :
    let mem0 : Memory := canaryRetagConcreteMemV2026 targetByte
    let sliceVal : Value :=
      .aggregate 0 [.ptr { allocId := 1, offsetBytes := 0 } 8,
        .scalar ⟨sliceLen, 8⟩]
    RunsV2026 canaryRetagFnEntryMutSliceU8Body
      (fun out =>
        ∃ (mem' : Memory) (protE : BorrowEntry),
          out = .normal (sliceVal, mem') ∧
          CutMemStepV2026 2 mem0 mem' ∧
          mem'.nextProtector = 8 ∧
          mem'.activeProtectors = [7] ∧
          lookupBorrow mem'.borrows 1 = some protE ∧
          protE.protector = some 7 ∧
          protE.perm = .unique)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryRetagFnEntryMutSliceU8Body [sliceVal] mem0 []) := by
  intro mem0 sliceVal
  have hSym :=
    canary_retag_fnEntry_mut_slice_u8_callerLocal_verified 1 0 sliceLen
      { tag := 1, targetLocal := 3, targetProjection := [], perm := .unique,
        rangeOffset := 0, rangeLen := 1, parentTag := none,
        targetFrameDepth := 0, allocDead := false }
      mem0
      ⟨rfl, rfl,
        (fun e he => by
          cases he with
          | head _ => exact Or.inr (Nat.le_succ 2)
          | tail _ hNil => cases hNil),
        (fun e he => by
          cases he with
          | head _ => exact Nat.lt_succ_self 1
          | tail _ hNil => cases hNil)⟩
      rfl ⟨(fun h => by cases h), (fun h => by cases h)⟩
  refine runsV2026_mono (fun out h => ?_) hSym
  let ⟨mem', protE, hOut, hStep, hPN, hAct, hLk, hProt, hPerm, _, _⟩ := h
  exact ⟨mem', protE, hOut, hStep, hPN, hAct, hLk, hProt, hPerm⟩

theorem canary_retag_fnEntry_mut_slice_u8_concrete_real
    (targetByte sliceLen : Nat) :
    let mem0 : Memory := canaryRetagConcreteMemV2026 targetByte
    let sliceVal : Value :=
      .aggregate 0 [.ptr { allocId := 1, offsetBytes := 0 } 8,
        .scalar ⟨sliceLen, 8⟩]
    RunsV2026 canaryRetagFnEntryMutSliceU8Body
      (fun out =>
        ∃ (memRet : Memory) (protE : BorrowEntry),
          out = .normal (sliceVal, memRet) ∧
          memRet.nextProtector = 8 ∧
          memRet.activeProtectors = [7] ∧
          lookupBorrow memRet.borrows 1 = some protE ∧
          protE.protector = some 7)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryRetagFnEntryMutSliceU8Body [sliceVal] mem0 []) :=
  runsV2026_step rfl
    (runsV2026_step rfl
      (runsV2026_done rfl ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩))

/-- Concrete `V2026_06_01` `CapturedMir` body for a non-`fnEntry` (`.default`)
wide-slice retag `id_slice_retag_default(x: &[u8]) -> &[u8]`. -/
def canaryRetagDefaultSliceU8Body : CapturedMir :=
  mkCanaryBody "canary::id_slice_retag_default" 1
    [ canaryDecl "_0" canaryRefSliceU8Ty
    , canaryDecl "x" canaryRefSliceU8Ty ]
    [ { statements :=
          [ canaryStmt (.retag .default (canaryPlace 1))
          , canaryStmt (.assign (canaryPlace 0) (.use (.move (canaryPlace 1)))) ]
        terminator := canaryTerm .return_
        isCleanup := false } ]

theorem canary_retag_default_slice_u8_tree :
    cutExecTreeV2026 canaryRetagDefaultSliceU8Body CutConfigV2026.empty 8
      (initCutSymFrameV2026 canaryRetagDefaultSliceU8Body) [] =
      .ok (.ret (.reborrow .not (.arg 0))
        [ .retagValid .default 1 (.arg 0)
        , .nonUninit (.reborrow .not (.arg 0))
        , .validLoaded (.move (canaryPlace 1)) (.reborrow .not (.arg 0)) ]) :=
  rfl

/-- Canary 3i-default: End-to-end non-`fnEntry` (`.default`) wide-slice `&[u8]`
retag via
`evalStmt_retag_nonFnEntry_fatSlice_callerLocal_preserves_confinement`, proving
`Memory` is preserved verbatim (`out = .normal (sliceVal, mem)`). -/
theorem canary_retag_default_slice_u8_callerLocal_verified
    (tag offset sliceLen : Nat) (parentEntry : BorrowEntry) (mem : Memory)
    (hInv : CutEntryMemInvV2026 2 mem)
    (hLook : lookupBorrow mem.borrows tag = some parentEntry)
    (hPerm : parentEntry.perm ≠ .disabled) :
    let p : ProvenancePtr := { allocId := tag, offsetBytes := offset }
    let sliceVal : Value := .aggregate 0 [.ptr p 8, .scalar ⟨sliceLen, 8⟩]
    RunsV2026 canaryRetagDefaultSliceU8Body
      (fun out =>
        out = .normal (sliceVal, mem) ∧
        ValueNoFrameDanglingPtrV2026 0 2 mem sliceVal ∧
        HasEscapingRodataPtrV2026 mem.globals mem sliceVal = false)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryRetagDefaultSliceU8Body [sliceVal] mem []) := by
  intro p sliceVal
  have hFr := initCutSymFrameV2026_rel (body := canaryRetagDefaultSliceU8Body)
    (args := [sliceVal]) (mem := mem) rfl
  refine cutExecTreeV2026_sound (body := canaryRetagDefaultSliceU8Body)
    (cfg := CutConfigV2026.empty) (fuel := 8) (args := [sliceVal])
    (sf := initCutSymFrameV2026 canaryRetagDefaultSliceU8Body)
    hInv hFr canary_retag_default_slice_u8_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) ?_
  intro s₁ v₁ hMemEq0 hLen₁0 hSlot₁ hVRel₁
  have hMemEq : s₁.memory = mem := hMemEq0
  have hLen₁ : length s₁.frame.locals = 2 := hLen₁0
  have hEqV₁ : sliceVal = v₁ := by injection hVRel₁
  subst hEqV₁
  have hInvS₁ :
      CutRunMemInvV2026 canaryRetagDefaultSliceU8Body (length s₁.frame.locals)
        s₁.memory := by
    rw [hLen₁, hMemEq]
    exact hInv.toRun canaryRetagDefaultSliceU8Body
  have hLookS₁ : lookupBorrow s₁.memory.borrows tag = some parentEntry := by
    rw [hMemEq]; exact hLook
  let ⟨hEvalRetag, hSetS₁, hMemStep, hNoDang, hNoRo⟩ :=
    evalStmt_retag_nonFnEntry_fatSlice_callerLocal_preserves_confinement
      (body := canaryRetagDefaultSliceU8Body) (retagKind := .default)
      (s := s₁) (lid := 1)
      (decls := canaryRetagDefaultSliceU8Body.localDecls)
      (layouts := canaryLayouts) (parentPtr := p) (lenSc := ⟨sliceLen, 8⟩)
      (decl := canaryDecl "x" canaryRefSliceU8Ty) (mutability := .not)
      (pointee := .slice (.uint .u8)) (parentEntry := parentEntry)
      (callerGlobals := mem.globals)
      trivial hInvS₁ (by rw [hMemEq]) hSlot₁ rfl rfl rfl hLookS₁ hPerm
  have hStep2 : CutMemStepV2026 2 mem mem := by
    rw [← hMemEq, ← hLen₁]; exact hMemStep
  have hRbRel : ReborrowValueRelV2026 .not mem 2 sliceVal sliceVal :=
    Or.inl ⟨rfl,
      (fun _ _ hP => by dsimp only [sliceVal] at hP; cases hP),
      (fun pPtr _ hAgg => by
        dsimp only [sliceVal] at hAgg
        injection hAgg with _ hFs
        injection hFs with hHd _
        injection hHd with hPp _
        rw [← hPp]
        exact Or.inr ⟨parentEntry, hLook, hPerm,
          hInv.borrowsCallerOwned parentEntry (lookupBorrow_mem hLook)⟩)⟩
  refine ⟨sliceVal, s₁.frame.locals, mem, ?_, hSetS₁, hStep2, hRbRel, ?_⟩
  · rw [← hMemEq]; exact hEvalRetag
  · refine ⟨fun w hW => ?_, fun _ _ => rfl, fun ret hRet => ?_⟩
    · let ⟨u, hU, hRb⟩ := hW
      have hEqU : sliceVal = u := by injection hU
      subst hEqU
      cases hRb with
      | inl hEq => rw [hEq.1]
      | inr hC =>
        let ⟨_, _, _, _, _, hP, _⟩ := hC
        dsimp only [sliceVal] at hP
        cases hP
    · let ⟨u, hU, hRb⟩ := hRet
      have hEqU : sliceVal = u := by injection hU
      subst hEqU
      cases hRb with
      | inr hC =>
        let ⟨_, _, _, _, _, hP, _⟩ := hC
        dsimp only [sliceVal] at hP
        cases hP
      | inl hEq =>
        rw [hEq.1]
        rw [hLen₁, hMemEq] at hNoDang
        rw [hMemEq] at hNoRo
        exact ⟨rfl, rfl, hNoDang, hNoRo⟩

/-! ### Canary Family 4: Boolean `switchInt` + `unaryOp .not` + `assert`, &
Multi-Way `switchInt` -/

/-- Concrete `V2026_06_01` `CapturedMir` body for
`not_via_branch(b: bool) -> bool` exercising boolean `switchInt`,
`unaryOp .not`, and `assert`. -/
def canaryBoolBranchBody : CapturedMir :=
  mkCanaryBody "canary::not_via_branch" 1
    [ canaryDecl "_0" canaryBoolTy
    , canaryDecl "b" canaryBoolTy
    , canaryDecl "neg" canaryBoolTy ]
    [ { statements := []
        terminator := canaryTerm
          (.switchInt (.copy (canaryPlace 1))
            { branches := [(0, 1)], otherwise := 2 })
        isCleanup := false }
    , { statements :=
          [ canaryStmt (.storageLive 2)
          , canaryStmt (.assign (canaryPlace 2)
              (.unaryOp .not (.copy (canaryPlace 1)))) ]
        terminator := canaryTerm
          (.assert (.copy (canaryPlace 2)) true 3 .continue_)
        isCleanup := false }
    , { statements :=
          [ canaryStmt (.storageLive 2)
          , canaryStmt (.assign (canaryPlace 2)
              (.unaryOp .not (.copy (canaryPlace 1)))) ]
        terminator := canaryTerm
          (.assert (.copy (canaryPlace 2)) false 3 .continue_)
        isCleanup := false }
    , { statements :=
          [ canaryStmt (.assign (canaryPlace 0) (.use (.move (canaryPlace 2))))
          , canaryStmt (.storageDead 2) ]
        terminator := canaryTerm .return_
        isCleanup := false } ]

/-- Stage A produces the exact `.splitBool` + `.assertGuard` tree by `rfl`. -/
theorem canary_boolBranch_tree :
    cutExecTreeV2026 canaryBoolBranchBody CutConfigV2026.empty 12
      (initCutSymFrameV2026 canaryBoolBranchBody) [] =
      .ok (.splitBool (.arg 0) [.nonUninit (.arg 0)]
        (.assertGuard (.boolNot (.arg 0)) true
          [ .nonUninit (.arg 0)
          , .isBoolScalar (.arg 0)
          , .nonUninit (.boolNot (.arg 0))
          , .assertMatch (.boolNot (.arg 0)) true ]
          (.ret (.boolNot (.arg 0))
            [ .nonUninit (.boolNot (.arg 0))
            , .validLoaded (.move (canaryPlace 2)) (.boolNot (.arg 0)) ]))
        (.assertGuard (.boolNot (.arg 0)) false
          [ .nonUninit (.arg 0)
          , .isBoolScalar (.arg 0)
          , .nonUninit (.boolNot (.arg 0))
          , .assertMatch (.boolNot (.arg 0)) false ]
          (.ret (.boolNot (.arg 0))
            [ .nonUninit (.boolNot (.arg 0))
            , .validLoaded (.move (canaryPlace 2)) (.boolNot (.arg 0)) ]))) :=
  rfl

/-- Canary 4a: Boolean `switchInt` + `unaryOp .not` + `assert` verified over
every `b : Bool` and arbitrary caller-owned `Memory`. -/
theorem canary_boolBranch_verified (b : Bool) (mem : Memory)
    (hInv : CutEntryMemInvV2026 3 mem) :
    let inVal : Value := .scalar ⟨match b with | true => 1 | false => 0, 1⟩
    let outVal : Value := .scalar ⟨match b with | true => 0 | false => 1, 1⟩
    RunsV2026 canaryBoolBranchBody
      (fun out =>
        out = .normal (outVal, mem) ∧
        ReturnMemGoalV2026 (fun _ => False) 3 mem mem True)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryBoolBranchBody [inVal] mem []) := by
  intro inVal outVal
  have hFr := initCutSymFrameV2026_rel (body := canaryBoolBranchBody)
    (args := [inVal]) (mem := mem) rfl
  have hRetGoal : ReturnMemGoalV2026 (fun _ => False) 3 mem mem True := by
    have hDis := disableFrameBorrows_eq_of_callerOwned hInv.borrowsCallerOwned
    have hG := ReturnMemGoalV2026.of_root_return (fun _ => False) 3 mem trivial
    rw [hDis] at hG; exact hG
  refine cutExecTreeV2026_sound (body := canaryBoolBranchBody)
    (cfg := CutConfigV2026.empty) (fuel := 12) (args := [inVal])
    (sf := initCutSymFrameV2026 canaryBoolBranchBody)
    hInv hFr canary_boolBranch_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) ?_
  refine ⟨fun w hW => ?_, fun w hW => ?_⟩
  · have hEq : inVal = w := by injection hW
    subst hEq; cases b <;> rfl
  · have hEq : inVal = w := by injection hW
    subst hEq
    cases b with
    | false =>
      have hNotTrue : ∀ {b0 : Bool},
          Value.scalar ⟨0, 1⟩ =
            .scalar ⟨match b0 with | true => 1 | false => 0, 1⟩ →
          b0 = false := by
        intro b0 hE
        cases b0 with
        | false => rfl
        | true =>
          injection hE with hSc
          injection hSc with hBits _
          cases hBits
      refine ⟨⟨0, 1⟩, rfl, Or.inl ⟨rfl, ?_⟩⟩
      refine ⟨fun u hU => ?_, fun u hU => ?_, fun u hU => ?_,
        fun u hU => ?_, fun u hU => ?_, fun u hU => ?_, fun ret hRet => ?_⟩
      · have hE : inVal = u := by injection hU
        subst hE; rfl
      · have hE : inVal = u := by injection hU
        subst hE; exact ⟨false, rfl⟩
      · let ⟨b0, hB0, hEqU⟩ := hU
        have hB : b0 = false := hNotTrue (by injection hB0)
        subst hB; rw [hEqU]
      · let ⟨b0, hB0, hEqU⟩ := hU
        have hB : b0 = false := hNotTrue (by injection hB0)
        subst hB; exact ⟨⟨1, 1⟩, hEqU, rfl⟩
      · let ⟨b0, hB0, hEqU⟩ := hU
        have hB : b0 = false := hNotTrue (by injection hB0)
        subst hB; rw [hEqU]
      · let ⟨b0, hB0, hEqU⟩ := hU
        have hB : b0 = false := hNotTrue (by injection hB0)
        subst hB; rw [hEqU]; rfl
      · let ⟨b0, hB0, hEqR⟩ := hRet
        have hB : b0 = false := hNotTrue (by injection hB0)
        subst hB; rw [hEqR]; exact ⟨rfl, rfl, hRetGoal⟩
    | true =>
      have hNotFalse : ∀ {b0 : Bool},
          Value.scalar ⟨1, 1⟩ =
            .scalar ⟨match b0 with | true => 1 | false => 0, 1⟩ →
          b0 = true := by
        intro b0 hE
        cases b0 with
        | true => rfl
        | false =>
          injection hE with hSc
          injection hSc with hBits _
          cases hBits
      refine ⟨⟨1, 1⟩, rfl, Or.inr ⟨rfl, ?_⟩⟩
      refine ⟨fun u hU => ?_, fun u hU => ?_, fun u hU => ?_,
        fun u hU => ?_, fun u hU => ?_, fun u hU => ?_, fun ret hRet => ?_⟩
      · have hE : inVal = u := by injection hU
        subst hE; rfl
      · have hE : inVal = u := by injection hU
        subst hE; exact ⟨true, rfl⟩
      · let ⟨b0, hB0, hEqU⟩ := hU
        have hB : b0 = true := hNotFalse (by injection hB0)
        subst hB; rw [hEqU]
      · let ⟨b0, hB0, hEqU⟩ := hU
        have hB : b0 = true := hNotFalse (by injection hB0)
        subst hB; exact ⟨⟨0, 1⟩, hEqU, rfl⟩
      · let ⟨b0, hB0, hEqU⟩ := hU
        have hB : b0 = true := hNotFalse (by injection hB0)
        subst hB; rw [hEqU]
      · let ⟨b0, hB0, hEqU⟩ := hU
        have hB : b0 = true := hNotFalse (by injection hB0)
        subst hB; rw [hEqU]; rfl
      · let ⟨b0, hB0, hEqR⟩ := hRet
        have hB : b0 = true := hNotFalse (by injection hB0)
        subst hB; rw [hEqR]; exact ⟨rfl, rfl, hRetGoal⟩

/-- Thin end-to-end `VerificationResult` canary for the `(u8, u32)` aggregate
constructor (`canary::mk_pair`), exercising `StorageLive`, `Nop`, `Copy`,
`Move`, `Aggregate`, `StorageDead`, `Goto`, and `Return` through the trusted
`VerificationResult` claim (allow-listed `Quot.sound` bridge via
`verifyMirNoPanic_of_runsV2026`). -/
theorem canary_mkPair_verificationResult :
    VerificationResult
      { body := canaryMkPairBody
        pre := fun args =>
          ∃ a b : Nat, args = [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩]
        post := fun args ret =>
          ∀ a b : Nat, args = [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩] →
            ret = .aggregate 0 [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩] } := by
  refine verifyMirNoPanic_of_runsV2026 _ (fun args hPre => ?_)
  let ⟨a, b, hArgs⟩ := hPre
  subst hArgs
  refine runsV2026_mono (fun out hOut => ?_)
    (canary_mkPair_verified a b _
      (cutEntryMemInv_initMachineStateWithCallees canaryMkPairBody
        [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩] [] 4))
  rw [hOut.1]
  intro a' b' hEq
  injection hEq with hHead hTail
  injection hTail with hSnd _
  injection hHead with hScA
  injection hScA with hA _
  injection hSnd with hScB
  injection hScB with hB _
  subst hA
  subst hB
  rfl

/-- Thin end-to-end `VerificationResult` canary for boolean `switchInt` +
`unaryOp .not` + `assert` control flow (`canary::not_via_branch`), exercising
the `.splitBool` and `.assertGuard` tree nodes through the trusted
`VerificationResult` claim (allow-listed `Quot.sound` bridge via
`verifyMirNoPanic_of_runsV2026`). -/
theorem canary_boolBranch_verificationResult :
    VerificationResult
      { body := canaryBoolBranchBody
        pre := fun args =>
          args = [.scalar ⟨0, 1⟩] ∨ args = [.scalar ⟨1, 1⟩]
        post := fun args ret =>
          (args = [.scalar ⟨0, 1⟩] → ret = .scalar ⟨1, 1⟩) ∧
          (args = [.scalar ⟨1, 1⟩] → ret = .scalar ⟨0, 1⟩) } := by
  refine verifyMirNoPanic_of_runsV2026 _ (fun args hPre => ?_)
  cases hPre with
  | inl hArgs =>
    subst hArgs
    refine runsV2026_mono (fun out hOut => ?_)
      (canary_boolBranch_verified false _
        (cutEntryMemInv_initMachineStateWithCallees canaryBoolBranchBody
          [.scalar ⟨0, 1⟩] [] 3))
    rw [hOut.1]
    refine ⟨fun _ => rfl, fun hEq => ?_⟩
    injection hEq with hHead _
    injection hHead with hSc
    injection hSc with hBits _
    cases hBits
  | inr hArgs =>
    subst hArgs
    refine runsV2026_mono (fun out hOut => ?_)
      (canary_boolBranch_verified true _
        (cutEntryMemInv_initMachineStateWithCallees canaryBoolBranchBody
          [.scalar ⟨1, 1⟩] [] 3))
    rw [hOut.1]
    refine ⟨fun hEq => ?_, fun _ => rfl⟩
    injection hEq with hHead _
    injection hHead with hSc
    injection hSc with hBits _
    cases hBits

/-- Concrete `V2026_06_01` `CapturedMir` body exercising multi-way integer
`switchInt` (`.splitSwitch`): maps `0 -> 10`, `1 -> 20`, otherwise `-> 30`. -/
def canaryIntSwitchBody : CapturedMir :=
  mkCanaryBody "canary::int_switch" 1
    [canaryDecl "_0" canaryU8Ty, canaryDecl "x" canaryU8Ty]
    [ { statements := []
        terminator := canaryTerm
          (.switchInt (.copy (canaryPlace 1))
            { branches := [(0, 1), (1, 2)], otherwise := 3 })
        isCleanup := false }
    , { statements :=
          [canaryStmt (.assign (canaryPlace 0)
            (.use (.constant { ty := canaryU8Ty, val := .scalar (.int ⟨10, 1⟩) })))]
        terminator := canaryTerm .return_
        isCleanup := false }
    , { statements :=
          [canaryStmt (.assign (canaryPlace 0)
            (.use (.constant { ty := canaryU8Ty, val := .scalar (.int ⟨20, 1⟩) })))]
        terminator := canaryTerm .return_
        isCleanup := false }
    , { statements :=
          [canaryStmt (.assign (canaryPlace 0)
            (.use (.constant { ty := canaryU8Ty, val := .scalar (.int ⟨30, 1⟩) })))]
        terminator := canaryTerm .return_
        isCleanup := false } ]

/-- Stage A produces the exact `.splitSwitch` tree by kernel `rfl`. -/
theorem canary_intSwitch_tree :
    cutExecTreeV2026 canaryIntSwitchBody CutConfigV2026.empty 8
      (initCutSymFrameV2026 canaryIntSwitchBody) [] =
      .ok (.splitSwitch (.arg 0) [(0, 1), (1, 2)]
        [.nonUninit (.arg 0), .isScalar (.arg 0)]
        [ (0, .ret (.constVal (.scalar ⟨10, 1⟩))
            [.validLoaded
              (.constant { ty := canaryU8Ty, val := .scalar (.int ⟨10, 1⟩) })
              (.constVal (.scalar ⟨10, 1⟩))])
        , (1, .ret (.constVal (.scalar ⟨20, 1⟩))
            [.validLoaded
              (.constant { ty := canaryU8Ty, val := .scalar (.int ⟨20, 1⟩) })
              (.constVal (.scalar ⟨20, 1⟩))]) ]
        (.ret (.constVal (.scalar ⟨30, 1⟩))
          [.validLoaded
            (.constant { ty := canaryU8Ty, val := .scalar (.int ⟨30, 1⟩) })
            (.constVal (.scalar ⟨30, 1⟩))])) := rfl

/-- Canary 4b: Multi-way integer `switchInt` (`.splitSwitch`) verified for
arbitrary `n : Nat` and arbitrary caller-owned `Memory`. -/
theorem canary_intSwitch_verified (n : Nat) (mem : Memory)
    (hInv : CutEntryMemInvV2026 2 mem) :
    let expected : Nat :=
      match Nat.beq n 0 with
      | true => 10
      | false =>
        match Nat.beq n 1 with
        | true => 20
        | false => 30
    RunsV2026 canaryIntSwitchBody
      (fun out => out = .normal (.scalar ⟨expected, 1⟩, mem))
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryIntSwitchBody [.scalar ⟨n, 1⟩] mem []) := by
  intro expected
  have hFr := initCutSymFrameV2026_rel (body := canaryIntSwitchBody)
    (args := [.scalar ⟨n, 1⟩]) (mem := mem) rfl
  refine cutExecTreeV2026_sound (body := canaryIntSwitchBody)
    (cfg := CutConfigV2026.empty) (fuel := 8) (args := [.scalar ⟨n, 1⟩])
    (sf := initCutSymFrameV2026 canaryIntSwitchBody)
    hInv hFr canary_intSwitch_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) ?_
  refine ⟨fun w hW => ?_, fun w hW => ?_, fun w sc hW hSc => ?_⟩
  · have hEq : Value.scalar ⟨n, 1⟩ = w := by injection hW
    subst hEq; rfl
  · have hEq : Value.scalar ⟨n, 1⟩ = w := by injection hW
    subst hEq; exact ⟨⟨n, 1⟩, rfl⟩
  · have hEq : Value.scalar ⟨n, 1⟩ = w := by injection hW
    subst hEq
    have hScEq : ScalarInt.mk n 1 = sc := by injection hSc
    subst hScEq
    refine ⟨fun hEq0 => ⟨fun _ _ => rfl, fun ret hRet => ?_⟩,
      fun hNe0 => ⟨fun hEq1 => ⟨fun _ _ => rfl, fun ret hRet => ?_⟩,
        fun hNe1 => ⟨fun _ _ => rfl, fun ret hRet => ?_⟩⟩⟩
    · subst hRet
      dsimp only at hEq0
      exact ⟨rfl, by dsimp only [expected]; rw [hEq0]; rfl⟩
    · subst hRet
      dsimp only at hNe0 hEq1
      exact ⟨rfl, by
        dsimp only [expected]
        rw [nat_beq_false_of_ne_v2026 hNe0, hEq1]; rfl⟩
    · subst hRet
      dsimp only at hNe0 hNe1
      exact ⟨rfl, by
        dsimp only [expected]
        rw [nat_beq_false_of_ne_v2026 hNe0, nat_beq_false_of_ne_v2026 hNe1]; rfl⟩

/-! ### Canary Family 5: Modular `cutBlocks := [1]` & `.cutCall` Composition -/

/-- Concrete `V2026_06_01` `CapturedMir` body with explicit block cutpoint at
`bb1` (`bb0: _0 = move _1; goto 1`, `bb1: return_`). -/
def canaryCutBlockBody : CapturedMir :=
  mkCanaryBody "canary::cut_id_u8" 1
    [canaryDecl "_0" canaryU8Ty, canaryDecl "x" canaryU8Ty]
    [ { statements :=
          [canaryStmt (.assign (canaryPlace 0) (.use (.move (canaryPlace 1))))]
        terminator := canaryTerm (.goto 1)
        isCleanup := false }
    , { statements := []
        terminator := canaryTerm .return_
        isCleanup := false } ]

/-- Stage A stops cleanly at `cutBlocks := [1]` by kernel `rfl`. -/
theorem canary_cutBlock_tree :
    cutExecTreeV2026 canaryCutBlockBody { cutBlocks := [1] } 10
      (initCutSymFrameV2026 canaryCutBlockBody) [] =
      .ok (.cutBlock 1
        { blockIdx := 1
          stmtIdx := 0
          locals := [.init (.arg 0), .uninit] }
        [ .nonUninit (.arg 0)
        , .validLoaded (.move (canaryPlace 1)) (.arg 0) ]) := rfl

/-- Canary 5a: Modular `cutBlocks := [1]` composed with an independent
`RunsV2026` continuation using `runsV2026_root_return_with_memGoal` over
arbitrary caller-owned `Memory`. -/
theorem canary_cutBlock_runsV2026_verified (n : Nat) (mem : Memory)
    (hInv : CutEntryMemInvV2026 2 mem) :
    RunsV2026 canaryCutBlockBody
      (fun out =>
        out = .normal (.scalar ⟨n, 1⟩, mem) ∧
        ReturnMemGoalV2026 (fun _ => False) 2 mem mem True)
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryCutBlockBody [.scalar ⟨n, 1⟩] mem []) := by
  have hFr := initCutSymFrameV2026_rel (body := canaryCutBlockBody)
    (args := [.scalar ⟨n, 1⟩]) (mem := mem) rfl
  let onCB : BasicBlockIdx → StackFrame → Memory → Prop :=
    fun bb fr m =>
      bb = 1 ∧ fr = { blockIdx := 1, stmtIdx := 0,
                      locals := [.init (.scalar ⟨n, 1⟩), .uninit] } ∧
      m = mem
  refine cutExecTreeV2026_sound (body := canaryCutBlockBody)
    (cfg := { cutBlocks := [1] }) (fuel := 10) (args := [.scalar ⟨n, 1⟩])
    (sf := initCutSymFrameV2026 canaryCutBlockBody)
    (onCutBlock := onCB) (onCutCall := fun _ _ _ _ _ _ => False)
    hInv hFr canary_cutBlock_tree ?_ (fun _ _ _ _ _ _ h => False.elim h) ?_
  · intro bb fr m ⟨hBb, hF, hM⟩
    subst hBb; subst hF; subst hM
    have hDis := disableFrameBorrows_eq_of_callerOwned hInv.borrowsCallerOwned
    have hProt :=
      hasFrameDeallocProtectorConflict_eq_false_of_callerOwned
        (prots := m.activeProtectors) hInv.borrowsCallerOwned
    have hRun :=
      runsV2026_root_return_with_memGoal
        (body := canaryCutBlockBody)
        (bb := { statements := [], terminator := canaryTerm .return_,
                 isCleanup := false })
        (s := stateV2026
          { blockIdx := 1, stmtIdx := 0,
            locals := [.init (.scalar ⟨n, 1⟩), .uninit] } m)
        (retVal := .scalar ⟨n, 1⟩) (W := fun _ => False) (extra := True)
        ⟨hInv.callStackNil, hInv.activeCalleeNone⟩ rfl rfl rfl rfl rfl
        hProt rfl trivial
    dsimp only [stateV2026, length, List.length] at hRun
    rw [hDis] at hRun
    exact hRun
  · refine ⟨fun w hW => ?_, fun _ _ => rfl, fun fr hFRel => ?_⟩
    · have hEq : Value.scalar ⟨n, 1⟩ = w := by injection hW
      subst hEq; rfl
    · let ⟨hB, hS, hL⟩ := hFRel
      cases fr with
      | mk fb fs fl =>
        dsimp only at hB hS hL
        cases fl with
        | nil => exact False.elim hL
        | cons l0 rest1 =>
          cases rest1 with
          | nil => exact False.elim hL.2
          | cons l1 rest2 =>
            cases rest2 with
            | cons _ _ => exact False.elim hL.2.2
            | nil =>
              cases l0 with
              | dead | uninit => exact False.elim hL.1
              | init v0 =>
                have hV0 : Value.scalar ⟨n, 1⟩ = v0 := by injection hL.1
                cases l1 with
                | dead | init _ => exact False.elim hL.2.1
                | uninit =>
                  subst hB; subst hS; subst hV0
                  exact ⟨rfl, rfl, rfl⟩

/-- Canary 5b: Modular `cutBlocks := [1]` composed directly with a genuine
`SymTreeV2026.symProgExecTreeUntil` continuation via
`cutExecTreeV2026_with_symTree_cont`. -/
theorem canary_cutBlock_with_symTree_verified (n : Nat) :
    RunsV2026 canaryCutBlockBody
      (fun out =>
        out = .normal (.scalar ⟨n, 1⟩,
          (initMachineStateWithCallees canaryCutBlockBody
            [.scalar ⟨n, 1⟩] []).memory))
      (initMachineStateWithCallees canaryCutBlockBody [.scalar ⟨n, 1⟩] []) := by
  let mem0 : Memory :=
    (initMachineStateWithCallees canaryCutBlockBody [.scalar ⟨n, 1⟩] []).memory
  have hInv : CutEntryMemInvV2026 2 mem0 :=
    cutEntryMemInv_initMachineStateWithCallees canaryCutBlockBody
      [.scalar ⟨n, 1⟩] [] 2
  have hFr :
      CutSymFrameRelV2026 [.scalar ⟨n, 1⟩] mem0 2
        (initCutSymFrameV2026 canaryCutBlockBody)
        (initMachineStateWithCallees canaryCutBlockBody
          [.scalar ⟨n, 1⟩] []).frame := by
    rw [initMachineStateWithCallees_eq_stateV2026]
    exact initCutSymFrameV2026_rel rfl
  let scfg : SymConfig := { body := canaryCutBlockBody, callees := [] }
  let pCut : SymProg :=
    { frame :=
        { blockIdx := 1
          stmtIdx := 0
          locals := [.init (.scalar (.var 0 1)), .uninit] }
      stack := []
      active := none }
  let env : SymEnv := fun _ => n
  let onCB : BasicBlockIdx → StackFrame → Memory → Prop :=
    fun bb fr m =>
      bb = 1 ∧ fr = { blockIdx := 1, stmtIdx := 0,
                      locals := [.init (.scalar ⟨n, 1⟩), .uninit] } ∧
      m = mem0
  refine cutExecTreeV2026_with_symTree_cont (body := canaryCutBlockBody)
    (cfg := { cutBlocks := [1] }) (fuel := 10) (args := [.scalar ⟨n, 1⟩])
    (sf := initCutSymFrameV2026 canaryCutBlockBody)
    (onCutBlock := onCB) (onCutCall := fun _ _ _ _ _ _ => False)
    hInv hFr canary_cutBlock_tree ?_ (fun _ _ _ _ _ _ h => False.elim h) ?_
  · intro bb fr m ⟨hBb, hF, hM⟩
    subst hBb; subst hF; subst hM
    refine ⟨scfg, [], symNoStop, 2, pCut,
      .ret (.scalar (.var 0 1)) pCut [], env,
      rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_⟩
    exact SymTreeHolds.ret trivial rfl
  · refine ⟨fun w hW => ?_, fun _ _ => rfl, fun fr hFRel => ?_⟩
    · have hEq : Value.scalar ⟨n, 1⟩ = w := by injection hW
      subst hEq; rfl
    · let ⟨hB, hS, hL⟩ := hFRel
      cases fr with
      | mk fb fs fl =>
        dsimp only at hB hS hL
        cases fl with
        | nil => exact False.elim hL
        | cons l0 rest1 =>
          cases rest1 with
          | nil => exact False.elim hL.2
          | cons l1 rest2 =>
            cases rest2 with
            | cons _ _ => exact False.elim hL.2.2
            | nil =>
              cases l0 with
              | dead | uninit => exact False.elim hL.1
              | init v0 =>
                have hV0 : Value.scalar ⟨n, 1⟩ = v0 := by injection hL.1
                cases l1 with
                | dead | init _ => exact False.elim hL.2.1
                | uninit =>
                  subst hB; subst hS; subst hV0
                  exact ⟨rfl, rfl, rfl⟩

/-- Concrete `V2026_06_01` `CapturedMir` body containing a `.call` terminator
for testing `.cutCall` interception. -/
def canaryCutCallBody : CapturedMir :=
  mkCanaryBody "canary::call_cut_caller" 1
    [canaryDecl "_0" canaryU8Ty, canaryDecl "x" canaryU8Ty]
    [ { statements := []
        terminator := canaryTerm
          (.call
            (.constant
              { ty := { kind := .fnDef "canary::helper" [], layoutIdx := 1 }
                val := .zeroSized })
            [.copy (canaryPlace 1)] (canaryPlace 0) (some 1) .continue_)
        isCleanup := false }
    , { statements := []
        terminator := canaryTerm .return_
        isCleanup := false } ]

/-- Canary 5c: Stage A intercepts `cutCalls := ["canary::helper"]` cleanly as
`.cutCall` by kernel `rfl`. -/
theorem canary_cutCall_tree :
    cutExecTreeV2026 canaryCutCallBody { cutCalls := ["canary::helper"] } 6
      (initCutSymFrameV2026 canaryCutCallBody) [] =
      .ok (.cutCall "canary::helper" [.arg 0] 0 1
        { blockIdx := 0
          stmtIdx := 0
          locals := [.uninit, .init (.arg 0)] }
        [.nonUninit (.arg 0)]) := rfl

/-- Concrete `V2026_06_01` `CapturedMir` callee body for `canary::helper`
(`fn helper(x: u8) -> u8 { x }`: `_0 = move _1; return_`). -/
def canaryHelperBody : CapturedMir :=
  mkCanaryBody "canary::helper" 1
    [canaryDecl "_0" canaryU8Ty, canaryDecl "x" canaryU8Ty]
    [ { statements :=
          [canaryStmt (.assign (canaryPlace 0) (.use (.move (canaryPlace 1))))]
        terminator := canaryTerm .return_
        isCleanup := false } ]

/-- Canary 5d: End-to-end `.cutCall` soundness WITH resumption. Stage A stops
at the declared call cutpoint; the `onCutCall` continuation is discharged by
REAL `v2026Step` execution of the inlined callee (`TerminatorKind.call` frame
push, callee `_0 = move _1`, callee-to-caller `TerminatorKind.return_`), and
symbolic execution then RESUMES in the root frame at the call's target block
through `cutExecTreeV2026_sound_run`.

The resumed root-frame memory has `callStack = []` but
`activeCallee = some canaryCutCallBody` (the trusted return restores the saved
caller body rather than `none`), so `CutEntryMemInvV2026` is false there and
only the running invariant `CutRunMemInvV2026` applies; the postcondition
records that memory shape. -/
theorem canary_cutCall_verified (n : Nat) :
    RunsV2026 canaryCutCallBody
      (fun out =>
        ∃ memRet : Memory,
          out = .normal (.scalar ⟨n, 1⟩, memRet) ∧
          memRet.callStack = [] ∧
          memRet.borrows = [] ∧
          memRet.activeCallee = some canaryCutCallBody)
      (initMachineStateWithCallees canaryCutCallBody [.scalar ⟨n, 1⟩]
        [canaryHelperBody]) := by
  let mem0 : Memory :=
    (initMachineStateWithCallees canaryCutCallBody [.scalar ⟨n, 1⟩]
      [canaryHelperBody]).memory
  have hInv : CutEntryMemInvV2026 2 mem0 :=
    cutEntryMemInv_initMachineStateWithCallees canaryCutCallBody
      [.scalar ⟨n, 1⟩] [canaryHelperBody] 2
  have hFr :
      CutSymFrameRelV2026 [.scalar ⟨n, 1⟩] mem0 2
        (initCutSymFrameV2026 canaryCutCallBody)
        (initMachineStateWithCallees canaryCutCallBody
          [.scalar ⟨n, 1⟩] [canaryHelperBody]).frame := by
    rw [initMachineStateWithCallees_eq_stateV2026]
    exact initCutSymFrameV2026_rel rfl
  let onCC :
      DefPath → List Value → Local → BasicBlockIdx → StackFrame → Memory →
        Prop :=
    fun callee argVals dst tgt fr m =>
      callee = "canary::helper" ∧ argVals = [.scalar ⟨n, 1⟩] ∧ dst = 0 ∧
      tgt = 1 ∧
      fr = { blockIdx := 0, stmtIdx := 0,
             locals := [.uninit, .init (.scalar ⟨n, 1⟩)] } ∧
      m = mem0
  refine cutExecTreeV2026_sound (body := canaryCutCallBody)
    (cfg := { cutCalls := ["canary::helper"] }) (fuel := 6)
    (args := [.scalar ⟨n, 1⟩])
    (sf := initCutSymFrameV2026 canaryCutCallBody)
    (onCutBlock := fun _ _ _ => False) (onCutCall := onCC)
    hInv hFr canary_cutCall_tree (fun _ _ _ h => False.elim h) ?_ ?_
  · intro callee argVals dst tgt fr m ⟨_, _, _, _, hF, hM⟩
    subst hF; subst hM
    refine runsV2026_step rfl (runsV2026_step rfl (runsV2026_step rfl ?_))
    refine cutExecTreeV2026_sound_run (body := canaryCutCallBody)
      (cfg := CutConfigV2026.empty) (fuel := 4) (args := [.scalar ⟨n, 1⟩])
      (sf := { blockIdx := 1
               stmtIdx := 0
               locals := [.init (.arg 0), .init (.arg 0)] })
      (tree := .ret (.arg 0) [])
      (onCutBlock := fun _ _ _ => False)
      (onCutCall := fun _ _ _ _ _ _ => False)
      ⟨rfl, Or.inr rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
      ⟨rfl, rfl, rfl, rfl, trivial⟩ rfl
      (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) ?_
    intro retVal hRel
    have hEq : Value.scalar ⟨n, 1⟩ = retVal := by injection hRel
    subst hEq
    exact ⟨rfl, _, rfl, rfl, rfl, rfl⟩
  · refine ⟨fun w hW => ?_, fun argVals fr hArgs hFRel => ?_⟩
    · have hEq : Value.scalar ⟨n, 1⟩ = w := by injection hW
      subst hEq; rfl
    · let ⟨vh, vt, hArgEq, hHead, hTail⟩ := hArgs
      have hVh : Value.scalar ⟨n, 1⟩ = vh := by injection hHead
      have hVt : vt = [] := hTail
      subst hArgEq; subst hVh; subst hVt
      let ⟨hB, hS, hL⟩ := hFRel
      cases fr with
      | mk fb fs fl =>
        dsimp only at hB hS hL
        cases fl with
        | nil => exact False.elim hL
        | cons l0 rest1 =>
          cases rest1 with
          | nil => exact False.elim hL.2
          | cons l1 rest2 =>
            cases rest2 with
            | cons _ _ => exact False.elim hL.2.2
            | nil =>
              cases l0 with
              | dead | init _ => exact False.elim hL.1
              | uninit =>
                cases l1 with
                | dead | uninit => exact False.elim hL.2.1
                | init v1 =>
                  have hV1 : Value.scalar ⟨n, 1⟩ = v1 := by injection hL.2.1
                  subst hB; subst hS; subst hV1
                  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Canary 5e: End-to-end `StepShieldV2026` + `CalleeReturnMemGoalV2026` +
`StepGoalShieldV2026.of_root_return` witness over `canaryCutCallBody` calling
`canaryHelperBody`, proving non-vacuity of all 17 hypotheses of
`CalleeReturnMemGoalV2026.of_return_step`, genuinely consuming its
`FramedMemV2026` return-framing guarantee, and composing directly with
resumable root-frame return (`ReturnMemGoalV2026`). -/
theorem canary_cutCall_calleeReturnMemGoal_verified (n : Nat) :
    let s0 :=
      initMachineStateWithCallees canaryCutCallBody [.scalar ⟨n, 1⟩]
        [canaryHelperBody]
    StepGoalShieldV2026 canaryCutCallBody
      (fun out =>
        ∃ memRet : Memory,
          out = .normal (.scalar ⟨n, 1⟩, memRet) ∧
          FramedMemV2026 (fun _ => False) s0.memory memRet ∧
          ReturnMemGoalV2026 (fun _ => False) 2 memRet memRet
            (memRet.activeCallee = some canaryCutCallBody))
      s0 := by
  intro s0
  let sCall : MachineState :=
    { frame := { blockIdx := 0, stmtIdx := 0,
                 locals := [.uninit, .init (.scalar ⟨n, 1⟩)] }
      memory :=
        { s0.memory with
          callStack :=
            [{ frame := s0.frame
               destination := canaryPlace 0
               returnTarget := 1
               callerBody := canaryCutCallBody
               calleeProtectors := []
               isDiverging := false }]
          activeCallee := some canaryHelperBody } }
  let sCalleeRet : MachineState :=
    { frame := { blockIdx := 0, stmtIdx := 1,
                 locals := [.init (.scalar ⟨n, 1⟩), .uninit] }
      memory := sCall.memory }
  have hStepCall : v2026Step canaryCutCallBody s0 = .step sCall := rfl
  have hStepAssign : v2026Step canaryCutCallBody sCall = .step sCalleeRet := rfl
  let caller : SavedCallerFrame :=
    { frame := s0.frame
      destination := canaryPlace 0
      returnTarget := 1
      callerBody := canaryCutCallBody
      calleeProtectors := []
      isDiverging := false }
  have hRetStep :=
    CalleeReturnMemGoalV2026.of_return_step
      (rootBody := canaryCutCallBody) (calleeBody := canaryHelperBody)
      (bb := { statements :=
                 [canaryStmt (.assign (canaryPlace 0)
                   (.use (.move (canaryPlace 1))))]
               terminator := canaryTerm .return_
               isCleanup := false })
      (s := sCalleeRet) (caller := caller) (restStack := [])
      (retVal := .scalar ⟨n, 1⟩) (slot := .uninit)
      (localsAfter := [.init (.scalar ⟨n, 1⟩), .init (.scalar ⟨n, 1⟩)])
      (extra := True)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun h => by cases h) rfl rfl trivial
  have hStepShield := hRetStep.1
  have hCalleeFramed := CalleeReturnMemGoalV2026.framed hRetStep.2
  have hEntryFramed :
      FramedMemV2026 (fun _ => False) s0.memory sCalleeRet.memory :=
    ⟨fun _ _ h _ => h, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
     rfl, rfl, rfl, rfl, fun _ h => h, rfl⟩
  let sResumed :=
    stateV2026 (headFrameV2026 1 [.init (.scalar ⟨n, 1⟩), .init (.scalar ⟨n, 1⟩)])
      { popCalleeFrameV2026 sCalleeRet caller [] with
        borrows :=
          invalidateConflictingBorrows
            (popCalleeFrameV2026 sCalleeRet caller []).borrows 0 .none 0 }
  have hFullFramed :
      FramedMemV2026 (fun _ => False) s0.memory sResumed.memory :=
    hEntryFramed.trans hCalleeFramed
  have hRootRet :
      StepGoalShieldV2026 canaryCutCallBody
        (fun out =>
          ∃ memRet : Memory,
            out = .normal (.scalar ⟨n, 1⟩, memRet) ∧
            FramedMemV2026 (fun _ => False) s0.memory memRet ∧
            ReturnMemGoalV2026 (fun _ => False) 2 memRet memRet
              (memRet.activeCallee = some canaryCutCallBody))
        sResumed := by
    refine StepGoalShieldV2026.mono (fun out ⟨hOut, hGoal⟩ => ?_)
      (StepGoalShieldV2026.of_root_return
        (body := canaryCutCallBody)
        (bb := { statements := [], terminator := canaryTerm .return_,
                 isCleanup := false })
        (s := sResumed) (retVal := .scalar ⟨n, 1⟩)
        (W := fun _ => False)
        (extra := sResumed.memory.activeCallee = some canaryCutCallBody)
        ⟨rfl, Or.inr rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl)
    exact ⟨sResumed.memory, hOut, hFullFramed, hGoal⟩
  exact StepGoalShieldV2026.step_raw hStepCall
    (StepGoalShieldV2026.step_raw hStepAssign
      (StepGoalShieldV2026.step hStepShield hRootRet))

/-- Concrete 2-argument caller body for Canary 5f: calls
`canary::helper_ref_first(x: &u8, y: u8) -> &u8` and returns the result. -/
def canaryCutCallRefPairBody : CapturedMir :=
  mkCanaryBody "canary::call_cut_ref_pair" 2
    [ canaryDecl "_0" canaryRefU8Ty
    , canaryDecl "x" canaryRefU8Ty
    , canaryDecl "y" canaryU8Ty ]
    [ { statements := []
        terminator := canaryTerm
          (.call
            (.constant
              { ty :=
                  { kind := .fnDef "canary::helper_ref_first" []
                    layoutIdx := 1 }
                val := .zeroSized })
            [.copy (canaryPlace 1), .copy (canaryPlace 2)]
            (canaryPlace 0) (some 1) .continue_)
        isCleanup := false }
    , { statements := []
        terminator := canaryTerm .return_
        isCleanup := false } ]

/-- Concrete 2-argument callee body for Canary 5f:
`fn helper_ref_first(x: &u8, _y: u8) -> &u8 { x }`. -/
def canaryHelperRefFirstBody : CapturedMir :=
  mkCanaryBody "canary::helper_ref_first" 2
    [ canaryDecl "_0" canaryRefU8Ty
    , canaryDecl "x" canaryRefU8Ty
    , canaryDecl "y" canaryU8Ty ]
    [ { statements :=
          [canaryStmt (.assign (canaryPlace 0) (.use (.move (canaryPlace 1))))]
        terminator := canaryTerm .return_
        isCleanup := false } ]

theorem canary_cutCall_refPair_tree :
    cutExecTreeV2026 canaryCutCallRefPairBody
      { cutCalls := ["canary::helper_ref_first"] } 6
      (initCutSymFrameV2026 canaryCutCallRefPairBody) [] =
      .ok (.cutCall "canary::helper_ref_first" [.arg 0, .arg 1] 0 1
        { blockIdx := 0
          stmtIdx := 0
          locals := [.uninit, .init (.arg 0), .init (.arg 1)] }
        [.nonUninit (.arg 0), .nonUninit (.arg 1)]) := rfl

private theorem hasProtectedWriteConflict_depth1_false_of_depth0
    {prots : List Nat} {loc : Local} {wTag : Option Nat}
    {wProj : List ProjectionElem} {wOff wLen : Nat} :
    ∀ {bs : List BorrowEntry},
      (∀ e, e ∈ bs → e.targetFrameDepth = 0) →
      hasProtectedWriteConflict bs prots loc wTag wProj wOff wLen 1 = false
  | [], _ => rfl
  | e :: rest, hAll => by
    unfold hasProtectedWriteConflict
    rw [hAll e (.head _)]
    dsimp only [Nat.beq, Bool.and]
    exact hasProtectedWriteConflict_depth1_false_of_depth0
      (fun x hx => hAll x (.tail _ hx))

private theorem invalidateConflictingBorrows_depth1_eq_of_depth0
    {loc : Local} {wTag : Option Nat} :
    ∀ {bs : List BorrowEntry},
      (∀ e, e ∈ bs → e.targetFrameDepth = 0) →
      invalidateConflictingBorrows bs loc wTag 1 = bs
  | [], _ => rfl
  | e :: rest, hAll => by
    unfold invalidateConflictingBorrows updateBorrowPerm
    rw [hAll e (.head _)]
    dsimp only [Nat.beq, Bool.and]
    exact congrArg (e :: ·)
      (invalidateConflictingBorrows_depth1_eq_of_depth0
        (fun x hx => hAll x (.tail _ hx)))

private theorem hasFrameDeallocProtectorConflict_depth1_false_of_depth0
    {prots : List Nat} {nLocals : Nat} :
    ∀ {bs : List BorrowEntry},
      (∀ e, e ∈ bs → e.targetFrameDepth = 0) →
      hasFrameDeallocProtectorConflict bs prots 1 nLocals = false
  | [], _ => by
    cases prots with
    | nil => rfl
    | cons _ _ => rfl
  | e :: rest, hAll => by
    cases prots with
    | nil => rfl
    | cons p ps =>
      unfold hasFrameDeallocProtectorConflict
      dsimp only
      rw [hAll e (.head _)]
      dsimp only [Nat.beq, Bool.and]
      exact hasFrameDeallocProtectorConflict_depth1_false_of_depth0
        (fun x hx => hAll x (.tail _ hx))

private theorem disableFrameBorrows_depth1_eq_of_depth0 {nLocals : Nat} :
    ∀ {bs : List BorrowEntry},
      (∀ e, e ∈ bs → e.targetFrameDepth = 0) →
      disableFrameBorrows bs 1 nLocals = bs
  | [], _ => rfl
  | e :: rest, hAll => by
    unfold disableFrameBorrows
    rw [hAll e (.head _)]
    dsimp only [Nat.beq, Bool.and]
    exact congrArg (e :: ·)
      (disableFrameBorrows_depth1_eq_of_depth0
        (fun x hx => hAll x (.tail _ hx)))

/-- Canary 5f: End-to-end 2-argument reference-carrying `.cutCall` over
arbitrary caller-owned `Memory` (arbitrary globals, caller locals, active
protectors, and root-depth caller borrows), where `onCutCall` directly
exercises the list-level universal theorems
`valuesNoFrameDanglingPtr_of_entry_callerLocals` and
`valuesHaveEscapingRodataPtr_entry_false` on the call-argument list `argVals`
before executing the inlined callee via `v2026Step` and resuming via
`cutExecTreeV2026_sound_run`. -/
theorem canary_cutCall_refArgs_listSafety_verified (p : ProvenancePtr)
    (y : Nat) (mem : Memory)
    (hInv : CutEntryMemInvV2026 3 mem)
    (hDepth0 : ∀ e, e ∈ mem.borrows → e.targetFrameDepth = 0) :
    let args : List Value := [.ptr p 8, .scalar ⟨y, 1⟩]
    let s0 :=
      Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryCutCallRefPairBody args mem [canaryHelperRefFirstBody]
    RunsV2026 canaryCutCallRefPairBody
      (fun out =>
        ∃ memRet : Memory,
          out = .normal (.ptr p 8, memRet) ∧
          FramedMemV2026 (fun _ => False) s0.memory memRet ∧
          ReturnMemGoalV2026 (fun _ => False) 3 memRet memRet
            (memRet.activeCallee = some canaryCutCallRefPairBody) ∧
          memRet.globals = mem.globals ∧
          memRet.borrows = mem.borrows ∧
          memRet.activeProtectors = mem.activeProtectors ∧
          ValuesNoFrameDanglingPtrV2026 0 3 memRet args ∧
          valuesHaveEscapingRodataPtrV2026 mem.globals memRet args = false)
      s0 := by
  intro args s0
  let mem0 : Memory := s0.memory
  have hMem0Eq :
      mem0 = { mem with callees := [canaryHelperRefFirstBody], traitImpls := [] } :=
    rfl
  have hInv0 : CutEntryMemInvV2026 3 mem0 :=
    ⟨hInv.callStackNil, hInv.activeCalleeNone, hInv.borrowsCallerOwned,
     hInv.nextTagFresh⟩
  have hFr :
      CutSymFrameRelV2026 args mem0 3
        (initCutSymFrameV2026 canaryCutCallRefPairBody) s0.frame :=
    initCutSymFrameV2026_rel rfl
  let onCC :
      DefPath → List Value → Local → BasicBlockIdx → StackFrame → Memory →
        Prop :=
    fun callee argVals dst tgt fr m =>
      callee = "canary::helper_ref_first" ∧
      argVals = args ∧
      dst = 0 ∧
      tgt = 1 ∧
      fr = { blockIdx := 0, stmtIdx := 0,
             locals := [.uninit, .init (.ptr p 8), .init (.scalar ⟨y, 1⟩)] } ∧
      m = mem0 ∧
      ValuesNoFrameDanglingPtrV2026 0 3 m argVals ∧
      valuesHaveEscapingRodataPtrV2026 mem.globals m argVals = false
  refine cutExecTreeV2026_sound (body := canaryCutCallRefPairBody)
    (cfg := { cutCalls := ["canary::helper_ref_first"] }) (fuel := 6)
    (args := args) (sf := initCutSymFrameV2026 canaryCutCallRefPairBody)
    (onCutBlock := fun _ _ _ => False) (onCutCall := onCC)
    hInv0 hFr canary_cutCall_refPair_tree (fun _ _ _ h => False.elim h) ?_ ?_
  · intro callee argVals dst tgt fr m
      ⟨_, hArgsEq, _, _, hFrEq, hMEq, hListNoDang, hListNoRo⟩
    subst hArgsEq; subst hFrEq; subst hMEq
    let caller : SavedCallerFrame :=
      { callerBody := canaryCutCallRefPairBody
        frame :=
          { blockIdx := 0, stmtIdx := 0,
            locals := [.uninit, .init (.ptr p 8), .init (.scalar ⟨y, 1⟩)] }
        destination := canaryPlace 0
        returnTarget := 1
        callerProtector := none
        calleeProtectors := mem0.activeProtectors
        returnUnwind := .continue_
        isDiverging := false }
    let sCallee0 : MachineState :=
      { frame :=
          { blockIdx := 0, stmtIdx := 0,
            locals := [.uninit, .init (.ptr p 8), .init (.scalar ⟨y, 1⟩)] }
        memory :=
          { mem0 with
            callStack := [caller]
            activeCallee := some canaryHelperRefFirstBody } }
    have hStep1 :
        v2026Step canaryCutCallRefPairBody
          (stateV2026
            { blockIdx := 0, stmtIdx := 0,
              locals := [.uninit, .init (.ptr p 8), .init (.scalar ⟨y, 1⟩)] }
            mem0) = .step sCallee0 := by
      have hCur : activeBodyV2026 canaryCutCallRefPairBody
          (stateV2026
            { blockIdx := 0, stmtIdx := 0,
              locals := [.uninit, .init (.ptr p 8), .init (.scalar ⟨y, 1⟩)] }
            mem0) = canaryCutCallRefPairBody :=
        (hInv0.toRun canaryCutCallRefPairBody).activeBody_eq
      rw [v2026Step_term hCur rfl rfl rfl rfl]
      unfold evalTerminator
      dsimp only [canaryCutCallRefPairBody, mkCanaryBody, canaryTerm,
        canaryPlace, bodyLocalDeclsOf, evalOperandWithBodyCast,
        operandIsLeadingOpaqueCastMove, evalOperand, evalOperands,
        readProjectedValue, lookupCallee, mem0, s0,
        Trusted.VerificationResult.initMachineStateWithMemoryAndCallees,
        initMachineStateWithMemory, canaryHelperRefFirstBody]
      rw [hInv.callStackNil]
      rfl
    let sCallee1 : MachineState :=
      { frame :=
          { blockIdx := 0, stmtIdx := 1,
            locals := [.init (.ptr p 8), .uninit, .init (.scalar ⟨y, 1⟩)] }
        memory := sCallee0.memory }
    have hStep2 :
        v2026Step canaryCutCallRefPairBody sCallee0 = .step sCallee1 := by
      have hProtW :
          hasProtectedWriteConflict sCallee0.memory.borrows
            sCallee0.memory.activeProtectors 0 .none .nil 0 0
            (length sCallee0.memory.callStack) = false :=
        hasProtectedWriteConflict_depth1_false_of_depth0 hDepth0
      have hInvW :
          invalidateConflictingBorrows sCallee0.memory.borrows 0 .none
            (length sCallee0.memory.callStack) = sCallee0.memory.borrows :=
        invalidateConflictingBorrows_depth1_eq_of_depth0 hDepth0
      have hStep :=
        v2026Step_assign_local (rootBody := canaryCutCallRefPairBody)
          (s := sCallee0) (curBody := canaryHelperRefFirstBody)
          rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) rfl hProtW
      rw [hInvW] at hStep
      exact hStep
    let memResumed : Memory :=
      { mem0 with
        callStack := []
        activeCallee := some canaryCutCallRefPairBody }
    have hProtCallee :
        hasFrameDeallocProtectorConflict sCallee1.memory.borrows
          sCallee1.memory.activeProtectors (length [caller])
          (length sCallee1.frame.locals) = false :=
      hasFrameDeallocProtectorConflict_depth1_false_of_depth0 hDepth0
    have hDisCallee :
        disableFrameBorrows mem.borrows 1 3 = mem.borrows :=
      disableFrameBorrows_depth1_eq_of_depth0 hDepth0
    have hProtCaller :
        hasProtectedWriteConflict
          (popCalleeFrameV2026 sCallee1 caller []).borrows
          (restoreCallerProtectors caller) caller.destination.local_ .none
          .nil 0 0 (length ([] : List SavedCallerFrame)) = false := by
      dsimp only [popCalleeFrameV2026, sCallee1, sCallee0, caller,
        canaryPlace, length, List.length, mem0, s0,
        Trusted.VerificationResult.initMachineStateWithMemoryAndCallees,
        initMachineStateWithMemory]
      rw [hDisCallee]
      exact hasProtectedWriteConflict_eq_false_of_callerOwned
        (Nat.zero_lt_succ 2) hInv.borrowsCallerOwned
    have hInvB :
        invalidateConflictingBorrows mem.borrows 0 .none 0 = mem.borrows :=
      invalidateConflictingBorrows_eq_of_callerOwned
        (Nat.zero_lt_succ 2) hInv.borrowsCallerOwned
    have hRet :=
      CalleeReturnMemGoalV2026.of_return_step
        (rootBody := canaryCutCallRefPairBody)
        (calleeBody := canaryHelperRefFirstBody)
        (bb := { statements :=
                   [canaryStmt (.assign (canaryPlace 0)
                     (.use (.move (canaryPlace 1))))]
                 terminator := canaryTerm .return_
                 isCleanup := false })
        (s := sCallee1) (caller := caller) (restStack := [])
        (retVal := .ptr p 8) (slot := .uninit)
        (localsAfter :=
          [.init (.ptr p 8), .init (.ptr p 8), .init (.scalar ⟨y, 1⟩)])
        (extra := True)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl hProtCallee rfl rfl rfl
        (fun h => by cases h) hProtCaller rfl trivial
    have hStep3 :
        v2026Step canaryCutCallRefPairBody sCallee1 =
          .step
            (stateV2026
              (headFrameV2026 1
                [.init (.ptr p 8), .init (.ptr p 8), .init (.scalar ⟨y, 1⟩)])
              memResumed) := by
      have hStep := StepShieldV2026.unseal hRet.1
      dsimp only [popCalleeFrameV2026, restoreCallerProtectors, caller,
        canaryPlace, sCallee1, sCallee0, length, List.length, mem0, s0,
        Trusted.VerificationResult.initMachineStateWithMemoryAndCallees,
        initMachineStateWithMemory] at hStep
      rw [hDisCallee, hInvB] at hStep
      exact hStep
    have hEntryFramed :
        FramedMemV2026 (fun _ => False) s0.memory sCallee1.memory :=
      ⟨fun _ _ h _ => h, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
       rfl, rfl, rfl, rfl, fun _ h => h, rfl⟩
    have hCalleeFramed :
        FramedMemV2026 (fun _ => False) sCallee1.memory memResumed := by
      have hF := CalleeReturnMemGoalV2026.framed hRet.2
      dsimp only [popCalleeFrameV2026, restoreCallerProtectors, caller,
        canaryPlace, sCallee1, sCallee0, length, List.length, mem0, s0,
        Trusted.VerificationResult.initMachineStateWithMemoryAndCallees,
        initMachineStateWithMemory] at hF
      rw [hDisCallee, hInvB] at hF
      exact hF
    have hFullFramed :
        FramedMemV2026 (fun _ => False) s0.memory memResumed :=
      hEntryFramed.trans hCalleeFramed
    have hRetMemGoal :
        ReturnMemGoalV2026 (fun _ => False) 3 memResumed memResumed
          (memResumed.activeCallee = some canaryCutCallRefPairBody) := by
      have hDis0 :=
        disableFrameBorrows_eq_of_callerOwned (nLocals := 3)
          hInv.borrowsCallerOwned
      have hG :=
        ReturnMemGoalV2026.of_root_return (fun _ => False) 3 memResumed
          (extra := memResumed.activeCallee = some canaryCutCallRefPairBody) rfl
      dsimp only [memResumed, mem0, s0,
        Trusted.VerificationResult.initMachineStateWithMemoryAndCallees,
        initMachineStateWithMemory] at hG ⊢
      rw [hDis0] at hG
      exact hG
    refine runsV2026_step hStep1 (runsV2026_step hStep2 (runsV2026_step hStep3 ?_))
    refine cutExecTreeV2026_sound_run (body := canaryCutCallRefPairBody)
      (cfg := CutConfigV2026.empty) (fuel := 4) (args := args)
      (sf := { blockIdx := 1
               stmtIdx := 0
               locals := [.init (.arg 0), .init (.arg 0), .init (.arg 1)] })
      (tree := .ret (.arg 0) [])
      (onCutBlock := fun _ _ _ => False)
      (onCutCall := fun _ _ _ _ _ _ => False)
      ⟨rfl, Or.inr rfl, hInv.borrowsCallerOwned, hInv.nextTagFresh⟩
      ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ rfl
      (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) ?_
    intro retVal hRel
    have hEq : Value.ptr p 8 = retVal := by injection hRel
    subst hEq
    exact ⟨rfl, memResumed, rfl, hFullFramed, hRetMemGoal, rfl, rfl, rfl,
      hListNoDang, hListNoRo⟩
  · refine ⟨fun w hW => ?_, fun w hW => ?_, fun argVals fr hArgs hFRel => ?_⟩
    · have hEq : Value.ptr p 8 = w := by injection hW
      subst hEq; rfl
    · have hEq : Value.scalar ⟨y, 1⟩ = w := by injection hW
      subst hEq; rfl
    · let ⟨v0, vt1, hEq1, h0, hT1⟩ := hArgs
      let ⟨v1, vt2, hEq2, h1, hT2⟩ := hT1
      have hV0 : Value.ptr p 8 = v0 := by injection h0
      have hV1 : Value.scalar ⟨y, 1⟩ = v1 := by injection h1
      have hVt2 : vt2 = [] := hT2
      subst hEq1; subst hEq2; subst hV0; subst hV1; subst hVt2
      let ⟨hB, hS, hL⟩ := hFRel
      cases fr with
      | mk fb fs fl =>
        dsimp only at hB hS hL
        cases fl with
        | nil => exact False.elim hL
        | cons l0 r1 =>
          cases r1 with
          | nil => exact False.elim hL.2
          | cons l1 r2 =>
            cases r2 with
            | nil => exact False.elim hL.2.2
            | cons l2 r3 =>
              cases r3 with
              | cons _ _ => exact False.elim hL.2.2.2
              | nil =>
                cases l0 with
                | dead | init _ => exact False.elim hL.1
                | uninit =>
                  cases l1 with
                  | dead | uninit => exact False.elim hL.2.1
                  | init x1 =>
                    cases l2 with
                    | dead | uninit => exact False.elim hL.2.2.1
                    | init x2 =>
                      have hX1 : Value.ptr p 8 = x1 := by injection hL.2.1
                      have hX2 : Value.scalar ⟨y, 1⟩ = x2 := by injection hL.2.2.1
                      subst hB; subst hS; subst hX1; subst hX2
                      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
                        (valuesNoFrameDanglingPtr_of_entry_callerLocals
                          hInv0.callStackNil hInv0.borrowsCallerOwned args).1,
                        valuesHaveEscapingRodataPtr_entry_false
                          mem.globals mem0 rfl args⟩

/-- Non-vacuity concrete witness for Canary 5f on non-empty caller memory
`canaryRetagConcreteMemV2026` (confirming `hInv` and `hDepth0` are jointly
satisfiable with live caller borrows and `callerLocals`). -/
theorem canary_cutCall_refArgs_listSafety_concrete (targetByte y : Nat) :
    let mem0 : Memory := canaryRetagConcreteMemV2026 targetByte
    let args : List Value :=
      [.ptr { allocId := 1, offsetBytes := 0 } 8, .scalar ⟨y, 1⟩]
    let s0 :=
      Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryCutCallRefPairBody args mem0 [canaryHelperRefFirstBody]
    RunsV2026 canaryCutCallRefPairBody
      (fun out =>
        ∃ memRet : Memory,
          out = .normal (.ptr { allocId := 1, offsetBytes := 0 } 8, memRet) ∧
          FramedMemV2026 (fun _ => False) s0.memory memRet ∧
          ReturnMemGoalV2026 (fun _ => False) 3 memRet memRet
            (memRet.activeCallee = some canaryCutCallRefPairBody) ∧
          memRet.globals = mem0.globals ∧
          memRet.borrows = mem0.borrows ∧
          memRet.activeProtectors = mem0.activeProtectors ∧
          ValuesNoFrameDanglingPtrV2026 0 3 memRet args ∧
          valuesHaveEscapingRodataPtrV2026 mem0.globals memRet args = false)
      s0 :=
  canary_cutCall_refArgs_listSafety_verified
    { allocId := 1, offsetBytes := 0 } y (canaryRetagConcreteMemV2026 targetByte)
    ⟨rfl, rfl,
      (fun e he => by
        cases he with
        | head _ => exact Or.inr (Nat.le_refl 3)
        | tail _ hNil => cases hNil),
      (fun e he => by
        cases he with
        | head _ => exact Nat.lt_succ_self 1
        | tail _ hNil => cases hNil)⟩
    (fun e he => by
      cases he with
      | head _ => rfl
      | tail _ hNil => cases hNil)

/-- Concrete `V2026_06_01` caller body for Canary 5g: sets `_0 = (0u8, b)`,
calls `canary::helper(a)` writing directly into projected field `_0.0`, and
returns `(a, b)` preserving sibling field `_0.1` (`b`). -/
def canaryCutCallFieldBody : CapturedMir :=
  mkCanaryBody "canary::call_cut_field_dest" 2
    [ canaryDecl "_0" canaryPairU8U32Ty
    , canaryDecl "a" canaryU8Ty
    , canaryDecl "b" canaryU32Ty ]
    [ { statements :=
          [ canaryStmt (.assign (canaryPlace 0)
              (.aggregate .tuple
                [ .constant { ty := canaryU8Ty, val := .scalar (.int ⟨0, 1⟩) }
                , .copy (canaryPlace 2) ])) ]
        terminator := canaryTerm
          (.call
            (.constant
              { ty := { kind := .fnDef "canary::helper" [], layoutIdx := 1 }
                val := .zeroSized })
            [.copy (canaryPlace 1)]
            { local_ := 0, projection := [.field 0 canaryU8Ty] }
            (some 1) .continue_)
        isCleanup := false }
    , { statements := []
        terminator := canaryTerm .return_
        isCleanup := false } ]

/-- Canary 5g: End-to-end witness for
`CalleeReturnMemFieldGoalV2026.of_return_step`, discharging all 19 hypotheses
on a real projected-field callee return into `_0.0` of a `(u8, u32)` pair,
proving sibling field `_0.1` (`b : u32`) is preserved verbatim and bridging
through `StepGoalShieldV2026.of_root_return`. -/
theorem canary_cutCall_fieldReturnMemGoal_verified (a b : Nat) :
    let s0 :=
      initMachineStateWithCallees canaryCutCallFieldBody
        [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩] [canaryHelperBody]
    StepGoalShieldV2026 canaryCutCallFieldBody
      (fun out =>
        ∃ memRet : Memory,
          out = .normal (.aggregate 0 [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩], memRet) ∧
          FramedMemV2026 (fun _ => False) s0.memory memRet ∧
          ReturnMemGoalV2026 (fun _ => False) 3 memRet memRet
            (memRet.activeCallee = some canaryCutCallFieldBody))
      s0 := by
  intro s0
  let sInitAgg : MachineState :=
    { frame :=
        { blockIdx := 0, stmtIdx := 1,
          locals :=
            [ .init (.aggregate 0 [.scalar ⟨0, 1⟩, .scalar ⟨b, 4⟩])
            , .init (.scalar ⟨a, 1⟩)
            , .init (.scalar ⟨b, 4⟩) ] }
      memory := s0.memory }
  let caller : SavedCallerFrame :=
    { callerBody := canaryCutCallFieldBody
      frame := sInitAgg.frame
      destination := { local_ := 0, projection := [.field 0 canaryU8Ty] }
      returnTarget := 1
      calleeProtectors := []
      isDiverging := false }
  let sCall : MachineState :=
    { frame := { blockIdx := 0, stmtIdx := 0,
                 locals := [.uninit, .init (.scalar ⟨a, 1⟩)] }
      memory :=
        { s0.memory with
          callStack := [caller]
          activeCallee := some canaryHelperBody } }
  let sCalleeRet : MachineState :=
    { frame := { blockIdx := 0, stmtIdx := 1,
                 locals := [.init (.scalar ⟨a, 1⟩), .uninit] }
      memory := sCall.memory }
  have hStepAgg : v2026Step canaryCutCallFieldBody s0 = .step sInitAgg := rfl
  have hStepCall : v2026Step canaryCutCallFieldBody sInitAgg = .step sCall := rfl
  have hStepAssign :
      v2026Step canaryCutCallFieldBody sCall = .step sCalleeRet := rfl
  have hRetStep :=
    CalleeReturnMemFieldGoalV2026.of_return_step
      (rootBody := canaryCutCallFieldBody) (calleeBody := canaryHelperBody)
      (bb := { statements :=
                 [canaryStmt (.assign (canaryPlace 0)
                   (.use (.move (canaryPlace 1))))]
               terminator := canaryTerm .return_
               isCleanup := false })
      (s := sCalleeRet) (caller := caller) (restStack := []) (vIdx := 0)
      (oldFields := [.scalar ⟨0, 1⟩, .scalar ⟨b, 4⟩])
      (newFields := [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩])
      (fIdx := 0) (fTy := canaryU8Ty) (oldFieldVal := .scalar ⟨0, 1⟩)
      (retVal := .scalar ⟨a, 1⟩)
      (localsAfter :=
        [ .init (.aggregate 0 [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩])
        , .init (.scalar ⟨a, 1⟩)
        , .init (.scalar ⟨b, 4⟩) ])
      (extra := True)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      trivial
  have hStepShield := hRetStep.1
  have hCalleeFramed := CalleeReturnMemFieldGoalV2026.framed hRetStep.2
  have hEntryFramed :
      FramedMemV2026 (fun _ => False) s0.memory sCalleeRet.memory :=
    ⟨fun _ _ h _ => h, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
     rfl, rfl, rfl, rfl, fun _ h => h, rfl⟩
  let sResumed :=
    stateV2026
      (headFrameV2026 1
        [ .init (.aggregate 0 [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩])
        , .init (.scalar ⟨a, 1⟩)
        , .init (.scalar ⟨b, 4⟩) ])
      { popCalleeFrameV2026 sCalleeRet caller [] with
        borrows :=
          invalidateConflictingBorrowsAtProj
            (popCalleeFrameV2026 sCalleeRet caller []).borrows 0 .none
            [.field 0 canaryU8Ty] 0 0 0 }
  have hFullFramed :
      FramedMemV2026 (fun _ => False) s0.memory sResumed.memory :=
    hEntryFramed.trans hCalleeFramed
  have hRootRet :
      StepGoalShieldV2026 canaryCutCallFieldBody
        (fun out =>
          ∃ memRet : Memory,
            out = .normal (.aggregate 0 [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩],
              memRet) ∧
            FramedMemV2026 (fun _ => False) s0.memory memRet ∧
            ReturnMemGoalV2026 (fun _ => False) 3 memRet memRet
              (memRet.activeCallee = some canaryCutCallFieldBody))
        sResumed := by
    refine StepGoalShieldV2026.mono (fun out ⟨hOut, hGoal⟩ => ?_)
      (StepGoalShieldV2026.of_root_return
        (body := canaryCutCallFieldBody)
        (bb := { statements := [], terminator := canaryTerm .return_,
                 isCleanup := false })
        (s := sResumed)
        (retVal := .aggregate 0 [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩])
        (W := fun _ => False)
        (extra := sResumed.memory.activeCallee = some canaryCutCallFieldBody)
        ⟨rfl, Or.inr rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl)
    exact ⟨sResumed.memory, hOut, hFullFramed, hGoal⟩
  exact StepGoalShieldV2026.step_raw hStepAgg
    (StepGoalShieldV2026.step_raw hStepCall
      (StepGoalShieldV2026.step_raw hStepAssign
        (StepGoalShieldV2026.step hStepShield hRootRet)))

/-- Concrete `V2026_06_01` caller body for Canary 5h: initializes
`_0 = (0u8, b)`, creates a live shared borrow `_3 = &(_0.1)` of sibling field
`_0.1`, calls `canary::helper(a)` returning into `_0.0`, and returns `_0`. -/
def canaryCutCallFieldSiblingBorrowBody : CapturedMir :=
  mkCanaryBody "canary::call_cut_field_sibling_borrow" 2
    [ canaryDecl "_0" canaryPairU8U32Ty
    , canaryDecl "a" canaryU8Ty
    , canaryDecl "b" canaryU32Ty
    , canaryDecl "sibRef" { kind := .ref .not (.uint .u32), layoutIdx := 6 } ]
    [ { statements :=
          [ canaryStmt (.assign (canaryPlace 0)
              (.aggregate .tuple
                [ .constant { ty := canaryU8Ty, val := .scalar (.int ⟨0, 1⟩) }
                , .copy (canaryPlace 2) ]))
          , canaryStmt (.storageLive 3)
          , canaryStmt (.assign (canaryPlace 3)
              (.ref .shared { local_ := 0, projection := [.field 1 canaryU32Ty] })) ]
        terminator := canaryTerm
          (.call
            (.constant
              { ty := { kind := .fnDef "canary::helper" [], layoutIdx := 1 }
                val := .zeroSized })
            [.copy (canaryPlace 1)]
            { local_ := 0, projection := [.field 0 canaryU8Ty] }
            (some 1) .continue_)
        isCleanup := false }
    , { statements := [canaryStmt (.storageDead 3)]
        terminator := canaryTerm .return_
        isCleanup := false } ]

/-- Canary 5h: Non-empty-borrow-table end-to-end witness for
`CalleeReturnMemFieldGoalV2026`: executes real `Rvalue.ref` to create a live
borrow (`tag = 2`) targeting sibling field `_0.1` alongside a caller borrow
(`tag = 1` on caller slot `4`), returns from `canary::helper(a)` into `_0.0`,
genuinely consumes `CalleeReturnMemFieldGoalV2026.siblingFieldBorrowsPreserved`
and `CalleeReturnMemFieldGoalV2026.returnMem`'s `.callerBorrowsPreserved` to
prove BOTH borrows survive the projected callee return verbatim, and then
proves via `StepGoalShieldV2026.of_root_return` and `ReturnMemGoalV2026.root`
that root `disableFrameBorrows` disables `tag = 2` (`targetLocal = 0 < 4`)
while preserving caller borrow `tag = 1` (`targetLocal = 4 ≥ 4`) verbatim. -/
theorem canary_cutCall_fieldReturnMemGoal_siblingBorrow_verified
    (a b callerByte : Nat) :
    let callerE : BorrowEntry :=
      { tag := 1, targetLocal := 4, targetProjection := [], perm := .unique,
        rangeOffset := 0, rangeLen := 1, parentTag := none,
        targetFrameDepth := 0, allocDead := false }
    let memEntry : Memory :=
      { emptyMemory with
        borrows := [callerE]
        nextTag := 2
        callerLocals :=
          [.dead, .dead, .dead, .dead, .init (.scalar ⟨callerByte, 1⟩)] }
    let s0 :=
      Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        canaryCutCallFieldSiblingBorrowBody
        [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩] memEntry [canaryHelperBody]
    StepGoalShieldV2026 canaryCutCallFieldSiblingBorrowBody
      (fun out =>
        ∃ (memRet : Memory) (sibEAfter callerEAfter : BorrowEntry),
          out = .normal (.aggregate 0 [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩], memRet) ∧
          FramedMemV2026 (fun _ => False) s0.memory memRet ∧
          lookupBorrow memRet.borrows 2 = some sibEAfter ∧
          sibEAfter.perm = .disabled ∧
          sibEAfter.allocDead = true ∧
          lookupBorrow memRet.borrows 1 = some callerEAfter ∧
          callerEAfter = callerE)
      s0 := by
  intro callerE memEntry s0
  let s1 : MachineState :=
    { frame :=
        { blockIdx := 0, stmtIdx := 1,
          locals :=
            [ .init (.aggregate 0 [.scalar ⟨0, 1⟩, .scalar ⟨b, 4⟩])
            , .init (.scalar ⟨a, 1⟩)
            , .init (.scalar ⟨b, 4⟩)
            , .dead ] }
      memory := s0.memory }
  let s2 : MachineState :=
    { frame :=
        { blockIdx := 0, stmtIdx := 2,
          locals :=
            [ .init (.aggregate 0 [.scalar ⟨0, 1⟩, .scalar ⟨b, 4⟩])
            , .init (.scalar ⟨a, 1⟩)
            , .init (.scalar ⟨b, 4⟩)
            , .uninit ] }
      memory := s0.memory }
  let sibE : BorrowEntry :=
    { tag := 2, targetLocal := 0, targetProjection := [.field 1 canaryU32Ty],
      perm := .frozen, rangeOffset := 0, rangeLen := 0, parentTag := none,
      targetFrameDepth := 0, allocDead := false }
  let memWithSib : Memory :=
    { s0.memory with borrows := [sibE, callerE], nextTag := 3 }
  let s3 : MachineState :=
    { frame :=
        { blockIdx := 0, stmtIdx := 3,
          locals :=
            [ .init (.aggregate 0 [.scalar ⟨0, 1⟩, .scalar ⟨b, 4⟩])
            , .init (.scalar ⟨a, 1⟩)
            , .init (.scalar ⟨b, 4⟩)
            , .init (.ptr { allocId := 2, offsetBytes := 0 } 8) ] }
      memory := memWithSib }
  let caller : SavedCallerFrame :=
    { callerBody := canaryCutCallFieldSiblingBorrowBody
      frame := s3.frame
      destination := { local_ := 0, projection := [.field 0 canaryU8Ty] }
      returnTarget := 1
      calleeProtectors := []
      isDiverging := false }
  let sCall : MachineState :=
    { frame := { blockIdx := 0, stmtIdx := 0,
                 locals := [.uninit, .init (.scalar ⟨a, 1⟩)] }
      memory :=
        { memWithSib with
          callStack := [caller]
          activeCallee := some canaryHelperBody } }
  let sCalleeRet : MachineState :=
    { frame := { blockIdx := 0, stmtIdx := 1,
                 locals := [.init (.scalar ⟨a, 1⟩), .uninit] }
      memory := sCall.memory }
  have hStep1 : v2026Step canaryCutCallFieldSiblingBorrowBody s0 = .step s1 := rfl
  have hStep2 : v2026Step canaryCutCallFieldSiblingBorrowBody s1 = .step s2 := rfl
  have hStep3 : v2026Step canaryCutCallFieldSiblingBorrowBody s2 = .step s3 := rfl
  have hStep4 : v2026Step canaryCutCallFieldSiblingBorrowBody s3 = .step sCall := rfl
  have hStep5 :
      v2026Step canaryCutCallFieldSiblingBorrowBody sCall = .step sCalleeRet := rfl
  have hRetStep :=
    CalleeReturnMemFieldGoalV2026.of_return_step
      (rootBody := canaryCutCallFieldSiblingBorrowBody)
      (calleeBody := canaryHelperBody)
      (bb := { statements :=
                 [canaryStmt (.assign (canaryPlace 0)
                   (.use (.move (canaryPlace 1))))]
               terminator := canaryTerm .return_
               isCleanup := false })
      (s := sCalleeRet) (caller := caller) (restStack := []) (vIdx := 0)
      (oldFields := [.scalar ⟨0, 1⟩, .scalar ⟨b, 4⟩])
      (newFields := [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩])
      (fIdx := 0) (fTy := canaryU8Ty) (oldFieldVal := .scalar ⟨0, 1⟩)
      (retVal := .scalar ⟨a, 1⟩)
      (localsAfter :=
        [ .init (.aggregate 0 [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩])
        , .init (.scalar ⟨a, 1⟩)
        , .init (.scalar ⟨b, 4⟩)
        , .init (.ptr { allocId := 2, offsetBytes := 0 } 8) ])
      (extra := True)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      trivial
  have hSibSurvived :
      lookupBorrow
          { popCalleeFrameV2026 sCalleeRet caller [] with
            borrows :=
              invalidateConflictingBorrowsAtProj
                (popCalleeFrameV2026 sCalleeRet caller []).borrows 0 .none
                [.field 0 canaryU8Ty] 0 0 0 }.borrows 2 =
        some sibE :=
    CalleeReturnMemFieldGoalV2026.siblingFieldBorrowsPreserved hRetStep.2
      (tag := 2) (e := sibE) (otherIdx := 1) (otherTy := canaryU32Ty)
      rfl rfl rfl rfl (fun h => by cases h)
  have hCallerSurvived :
      lookupBorrow
          { popCalleeFrameV2026 sCalleeRet caller [] with
            borrows :=
              invalidateConflictingBorrowsAtProj
                (popCalleeFrameV2026 sCalleeRet caller []).borrows 0 .none
                [.field 0 canaryU8Ty] 0 0 0 }.borrows 1 =
        some callerE :=
    (CalleeReturnMemFieldGoalV2026.returnMem hRetStep.2).callerBorrowsPreserved
      1 callerE rfl (Or.inr ⟨rfl, fun h => by cases h⟩)
  let sResumed :=
    stateV2026
      (headFrameV2026 1
        [ .init (.aggregate 0 [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩])
        , .init (.scalar ⟨a, 1⟩)
        , .init (.scalar ⟨b, 4⟩)
        , .init (.ptr { allocId := 2, offsetBytes := 0 } 8) ])
      { popCalleeFrameV2026 sCalleeRet caller [] with
        borrows :=
          invalidateConflictingBorrowsAtProj
            (popCalleeFrameV2026 sCalleeRet caller []).borrows 0 .none
            [.field 0 canaryU8Ty] 0 0 0 }
  let sDead3 : MachineState :=
    { frame :=
        { blockIdx := 1, stmtIdx := 1,
          locals :=
            [ .init (.aggregate 0 [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩])
            , .init (.scalar ⟨a, 1⟩)
            , .init (.scalar ⟨b, 4⟩)
            , .dead ] }
      memory := sResumed.memory }
  have hStepDead3 :
      v2026Step canaryCutCallFieldSiblingBorrowBody sResumed = .step sDead3 := rfl
  have hEntryFramed :
      FramedMemV2026 (fun _ => False) s0.memory sCalleeRet.memory :=
    ⟨fun _ _ h _ => h, Nat.le_refl _, Nat.le_succ _, Nat.le_refl _,
     rfl, rfl, rfl, rfl, fun _ h => h, rfl⟩
  have hPreRetFramed :
      FramedMemV2026 (fun _ => False) s0.memory sDead3.memory :=
    hEntryFramed.trans (CalleeReturnMemFieldGoalV2026.framed hRetStep.2)
  have hRootRet :
      StepGoalShieldV2026 canaryCutCallFieldSiblingBorrowBody
        (fun out =>
          ∃ (memRet : Memory) (sibEAfter callerEAfter : BorrowEntry),
            out = .normal (.aggregate 0 [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩],
              memRet) ∧
            FramedMemV2026 (fun _ => False) s0.memory memRet ∧
            lookupBorrow memRet.borrows 2 = some sibEAfter ∧
            sibEAfter.perm = .disabled ∧
            sibEAfter.allocDead = true ∧
            lookupBorrow memRet.borrows 1 = some callerEAfter ∧
            callerEAfter = callerE)
        sDead3 := by
    refine StepGoalShieldV2026.mono (fun out ⟨hOut, hGoal⟩ => ?_)
      (StepGoalShieldV2026.of_root_return
        (body := canaryCutCallFieldSiblingBorrowBody)
        (bb := { statements := [canaryStmt (.storageDead 3)],
                 terminator := canaryTerm .return_, isCleanup := false })
        (s := sDead3)
        (retVal := .aggregate 0 [.scalar ⟨a, 1⟩, .scalar ⟨b, 4⟩])
        (W := fun _ => False) (extra := True)
        ⟨rfl, Or.inr rfl⟩ rfl rfl rfl rfl rfl rfl rfl trivial)
    have hRoot := ReturnMemGoalV2026.root hGoal
    have hSibDis :=
      hRoot.frameBorrowsDisabled 2 sibE hSibSurvived rfl (Nat.zero_lt_succ 3)
    have hCalKeep :=
      hRoot.callerReferentBorrowsPreserved 1 callerE hCallerSurvived
        (Or.inr (Nat.le_refl 4))
    exact ⟨_, { sibE with perm := .disabled, allocDead := true }, callerE,
      hOut, hPreRetFramed.trans hRoot.framed, hSibDis, rfl, rfl, hCalKeep, rfl⟩
  exact StepGoalShieldV2026.step_raw hStep1
    (StepGoalShieldV2026.step_raw hStep2
      (StepGoalShieldV2026.step_raw hStep3
        (StepGoalShieldV2026.step_raw hStep4
          (StepGoalShieldV2026.step_raw hStep5
            (StepGoalShieldV2026.step hRetStep.1
              (StepGoalShieldV2026.step_raw hStepDead3 hRootRet))))))

/-! ### Canary Family 6: Fail-Closed Negative Canaries -/

/-- Negative canary 6a: zero fuel fails closed with `.error .outOfFuel`. -/
theorem canary_neg_outOfFuel :
    cutExecTreeV2026 canaryMkPairBody CutConfigV2026.empty 0
      (initCutSymFrameV2026 canaryMkPairBody) [] =
      .error .outOfFuel := rfl

/-- Negative canary 6b: non-runtime MIR phase fails closed with
`.error (.unsupportedPhase _)`. -/
def canaryBadPhaseBody : CapturedMir :=
  mkCanaryBody "canary::bad_phase" 0 [canaryDecl "_0" canaryUnitTy]
    [ { statements := [], terminator := canaryTerm .return_, isCleanup := false } ]
    (phase := .other "built")

theorem canary_neg_unsupportedPhase :
    cutExecTreeV2026 canaryBadPhaseBody CutConfigV2026.empty 4
      (initCutSymFrameV2026 canaryBadPhaseBody) [] =
      .error (.unsupportedPhase (.other "built")) := rfl

/-- Negative canary 6c: unsupported statement (`StatementKind.deinit`) fails
closed with `.error (.unsupportedStmt _)`. -/
def canaryBadStmtBody : CapturedMir :=
  mkCanaryBody "canary::bad_stmt" 0 [canaryDecl "_0" canaryBoolTy]
    [ { statements := [canaryStmt (.deinit (canaryPlace 0))]
        terminator := canaryTerm .return_
        isCleanup := false } ]

theorem canary_neg_unsupportedStmt :
    cutExecTreeV2026 canaryBadStmtBody CutConfigV2026.empty 4
      (initCutSymFrameV2026 canaryBadStmtBody) [] =
      .error (.unsupportedStmt (.deinit (canaryPlace 0))) := rfl

/-- Negative canary 6d: unsupported terminator (`TerminatorKind.unreachable`)
fails closed with `.error (.unsupportedTerm _)`. -/
def canaryBadTermBody : CapturedMir :=
  mkCanaryBody "canary::bad_term" 0 [canaryDecl "_0" canaryBoolTy]
    [ { statements := []
        terminator := canaryTerm .unreachable
        isCleanup := false } ]

theorem canary_neg_unsupportedTerm :
    cutExecTreeV2026 canaryBadTermBody CutConfigV2026.empty 4
      (initCutSymFrameV2026 canaryBadTermBody) [] =
      .error (.unsupportedTerm .unreachable) := rfl

/-- Negative canary 6e: returning an uninitialized `_0` fails closed with
`.error (.uninitRead 0)`. -/
def canaryUninitRetBody : CapturedMir :=
  mkCanaryBody "canary::uninit_ret" 0 [canaryDecl "_0" canaryU8Ty]
    [ { statements := []
        terminator := canaryTerm .return_
        isCleanup := false } ]

theorem canary_neg_uninitRead :
    cutExecTreeV2026 canaryUninitRetBody CutConfigV2026.empty 4
      (initCutSymFrameV2026 canaryUninitRetBody) [] =
      .error (.uninitRead 0) := rfl

/-- Negative canary 6f: reading an unevaluated constant fails closed with
`.error (.invalidConst _)`. -/
def canaryBadConstBody : CapturedMir :=
  mkCanaryBody "canary::bad_const" 0 [canaryDecl "_0" canaryU8Ty]
    [ { statements :=
          [canaryStmt (.assign (canaryPlace 0)
            (.use (.constant { ty := canaryU8Ty, val := .unevaluated "K" })))]
        terminator := canaryTerm .return_
        isCleanup := false } ]

theorem canary_neg_invalidConst :
    cutExecTreeV2026 canaryBadConstBody CutConfigV2026.empty 4
      (initCutSymFrameV2026 canaryBadConstBody) [] =
      .error (.invalidConst { ty := canaryU8Ty, val := .unevaluated "K" }) :=
  rfl

/-- Concrete `V2026_06_01` `CapturedMir` body for the ill-formed
`fn dangle(x: u8) -> &u8 { &x }` (`_0 = &_1; return_`), which returns a
reference to a local of the returning frame. -/
def canaryDanglingRefBody : CapturedMir :=
  mkCanaryBody "canary::dangling_ref" 1
    [canaryDecl "_0" canaryRefU8Ty, canaryDecl "x" canaryU8Ty]
    [ { statements :=
          [canaryStmt (.assign (canaryPlace 0)
            (.ref .shared (canaryPlace 1)))]
        terminator := canaryTerm .return_
        isCleanup := false } ]

/-- Negative canary 6h (Stage A): borrowing a local of the returning frame
fails closed with `.error (.unsupportedRvalue _)`, so `CutpointExecV2026` can
never build a tree that returns a frame-local reference. -/
theorem canary_neg_danglingRef_stageA :
    cutExecTreeV2026 canaryDanglingRefBody CutConfigV2026.empty 6
      (initCutSymFrameV2026 canaryDanglingRefBody) [] =
      .error (.unsupportedRvalue (.ref .shared (canaryPlace 1))) := rfl

/-- Negative canary 6i (real `stepMirFn` semantics, end to end): running the
dangling-reference body on unmodified `V2026_06_01` semantics returns a
pointer whose borrow-table entry targets local `1` of the returned root frame
and has been disabled and marked dead by `disableFrameBorrows`. The trusted
`TerminatorKind.return_` does NOT reject this return, which is exactly why
return safety is a separate obligation (`ValueNoFrameDanglingPtrV2026`). -/
theorem canary_neg_danglingRef_real_semantics (n : Nat) :
    RunsV2026 canaryDanglingRefBody
      (fun out =>
        ∃ (memRet : Memory) (e : BorrowEntry),
          out = .normal (.ptr { allocId := 1, offsetBytes := 0 } 8, memRet) ∧
          lookupBorrow memRet.borrows 1 = some e ∧
          e.perm = .disabled ∧
          e.allocDead = true ∧
          e.targetFrameDepth = 0 ∧
          e.targetLocal = 1)
      (initMachineStateWithCallees canaryDanglingRefBody [.scalar ⟨n, 1⟩] []) :=
  runsV2026_step rfl
    (runsV2026_done rfl ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- Negative canary 6j (return-safety rejection on the real pre-return state):
the state reached by real `v2026Step` execution just before the return holds
the frame-local reference in `_0`, and both the return-safety predicate
`ValueNoFrameDanglingPtrV2026` and the executor's entry invariant
`CutEntryMemInvV2026` are provably FALSE there. -/
theorem canary_neg_danglingRef_rejected (n : Nat) :
    ∃ s₁ : MachineState,
      RunsToV2026 canaryDanglingRefBody
        (initMachineStateWithCallees canaryDanglingRefBody [.scalar ⟨n, 1⟩] [])
        s₁ ∧
      get? s₁.frame.locals 0 =
        some (.init (.ptr { allocId := 1, offsetBytes := 0 } 8)) ∧
      ¬ ValueNoFrameDanglingPtrV2026 0 2 s₁.memory
        (.ptr { allocId := 1, offsetBytes := 0 } 8) ∧
      ¬ CutEntryMemInvV2026 2 s₁.memory := by
  refine ⟨_, .step rfl (.refl _), rfl, fun hNoDang => ?_, fun hInv => ?_⟩
  · have hLe : 2 ≤ 1 := hNoDang ⟨1, 0⟩ _ (.head _) rfl rfl
    exact Nat.not_succ_le_self 1 hLe
  · cases hInv.borrowsCallerOwned _ (.head _) with
    | inl hNe => exact hNe rfl
    | inr hGe => exact Nat.not_succ_le_self 1 hGe

/-- Negative canary 6k: non-vacuity refutations for the strengthened
`ReborrowValueRelV2026`:
1. A child pointer with the right borrow entry but a bogus byte offset (`4 ≠ 0`)
   is rejected.
2. A shared (`.frozen`) child borrow is rejected under mutable `.mut`, and a
   mutable (`.reservedFrz false`) child borrow is rejected under shared `.not`.
3. A `.disabled` child borrow is rejected under both `.not` and `.mut`.
4. A stale/self-loop non-global pointer (`cPtr = pPtr`, `globals = []`) is
   rejected.
5. A child borrow targeting a returning-frame local (`targetLocal = 1 < 2`) is
   rejected.
6. A child borrow targeting a different caller local (`targetLocal = 4 ≠ 3`),
   a mismatched byte range (`rangeLen = 2 ≠ 1`), a dead allocation
   (`allocDead = true`), or a wrong parent tag (`parentTag = some 99`) is
   rejected.
7. An immutable (`.not`) global allocation is rejected under mutable `.mut` for
   both thin pointers and wide slices, and a wide slice backed by a `.disabled`
   or returning-frame borrow is rejected under `.not`. -/
theorem canary_neg_reborrowValueRel_refutations :
    let parentE : BorrowEntry :=
      { tag := 1, targetLocal := 3, targetProjection := [], perm := .unique,
        rangeOffset := 0, rangeLen := 1, parentTag := none,
        targetFrameDepth := 0, allocDead := false }
    let parentFrameE : BorrowEntry :=
      { tag := 1, targetLocal := 1, targetProjection := [], perm := .unique,
        rangeOffset := 0, rangeLen := 1, parentTag := none,
        targetFrameDepth := 0, allocDead := false }
    let frozenChildE : BorrowEntry :=
      { tag := 2, targetLocal := 3, targetProjection := [], perm := .frozen,
        rangeOffset := 0, rangeLen := 1, parentTag := some 1,
        targetFrameDepth := 0, allocDead := false }
    let mutChildE : BorrowEntry :=
      { tag := 2, targetLocal := 3, targetProjection := [],
        perm := .reservedFrz false, rangeOffset := 0, rangeLen := 1,
        parentTag := some 1, targetFrameDepth := 0, allocDead := false }
    let disChildE : BorrowEntry :=
      { tag := 2, targetLocal := 3, targetProjection := [], perm := .disabled,
        rangeOffset := 0, rangeLen := 1, parentTag := some 1,
        targetFrameDepth := 0, allocDead := false }
    let frameChildE : BorrowEntry :=
      { tag := 2, targetLocal := 1, targetProjection := [], perm := .frozen,
        rangeOffset := 0, rangeLen := 1, parentTag := some 1,
        targetFrameDepth := 0, allocDead := false }
    let wrongLocChildE : BorrowEntry :=
      { tag := 2, targetLocal := 4, targetProjection := [], perm := .frozen,
        rangeOffset := 0, rangeLen := 1, parentTag := some 1,
        targetFrameDepth := 0, allocDead := false }
    let wrongRangeChildE : BorrowEntry :=
      { tag := 2, targetLocal := 3, targetProjection := [], perm := .frozen,
        rangeOffset := 0, rangeLen := 2, parentTag := some 1,
        targetFrameDepth := 0, allocDead := false }
    let deadChildE : BorrowEntry :=
      { tag := 2, targetLocal := 3, targetProjection := [], perm := .frozen,
        rangeOffset := 0, rangeLen := 1, parentTag := some 1,
        targetFrameDepth := 0, allocDead := true }
    let wrongParChildE : BorrowEntry :=
      { tag := 2, targetLocal := 3, targetProjection := [], perm := .frozen,
        rangeOffset := 0, rangeLen := 1, parentTag := some 99,
        targetFrameDepth := 0, allocDead := false }
    let immGlob : CapturedAllocation :=
      { allocId := 50, bytes := [some 7], relocations := [],
        align := ⟨1⟩, mutability := .not }
    let memFrz : Memory :=
      { emptyMemory with borrows := [frozenChildE, parentE], nextTag := 3 }
    let memMut : Memory :=
      { emptyMemory with borrows := [mutChildE, parentE], nextTag := 3 }
    let memDis : Memory :=
      { emptyMemory with borrows := [disChildE, parentE], nextTag := 3 }
    let memFrame : Memory :=
      { emptyMemory with borrows := [frameChildE, parentFrameE], nextTag := 3 }
    let memWrongLoc : Memory :=
      { emptyMemory with borrows := [wrongLocChildE, parentE], nextTag := 3 }
    let memWrongRange : Memory :=
      { emptyMemory with borrows := [wrongRangeChildE, parentE], nextTag := 3 }
    let memDead : Memory :=
      { emptyMemory with borrows := [deadChildE, parentE], nextTag := 3 }
    let memWrongPar : Memory :=
      { emptyMemory with borrows := [wrongParChildE, parentE], nextTag := 3 }
    let memImmGlob : Memory :=
      { emptyMemory with globals := [immGlob] }
    (¬ ReborrowValueRelV2026 .not memFrz 2
        (.ptr { allocId := 1, offsetBytes := 0 } 8)
        (.ptr { allocId := 2, offsetBytes := 4 } 8)) ∧
    (¬ ReborrowValueRelV2026 .mut memFrz 2
        (.ptr { allocId := 1, offsetBytes := 0 } 8)
        (.ptr { allocId := 2, offsetBytes := 0 } 8)) ∧
    (¬ ReborrowValueRelV2026 .not memMut 2
        (.ptr { allocId := 1, offsetBytes := 0 } 8)
        (.ptr { allocId := 2, offsetBytes := 0 } 8)) ∧
    (¬ ReborrowValueRelV2026 .not memDis 2
        (.ptr { allocId := 1, offsetBytes := 0 } 8)
        (.ptr { allocId := 2, offsetBytes := 0 } 8)) ∧
    (¬ ReborrowValueRelV2026 .mut memDis 2
        (.ptr { allocId := 1, offsetBytes := 0 } 8)
        (.ptr { allocId := 2, offsetBytes := 0 } 8)) ∧
    (¬ ReborrowValueRelV2026 .not memFrz 2
        (.ptr { allocId := 1, offsetBytes := 0 } 8)
        (.ptr { allocId := 1, offsetBytes := 0 } 8)) ∧
    (¬ ReborrowValueRelV2026 .not memFrame 2
        (.ptr { allocId := 1, offsetBytes := 0 } 8)
        (.ptr { allocId := 2, offsetBytes := 0 } 8)) ∧
    (¬ ReborrowValueRelV2026 .not memWrongLoc 2
        (.ptr { allocId := 1, offsetBytes := 0 } 8)
        (.ptr { allocId := 2, offsetBytes := 0 } 8)) ∧
    (¬ ReborrowValueRelV2026 .not memWrongRange 2
        (.ptr { allocId := 1, offsetBytes := 0 } 8)
        (.ptr { allocId := 2, offsetBytes := 0 } 8)) ∧
    (¬ ReborrowValueRelV2026 .not memDead 2
        (.ptr { allocId := 1, offsetBytes := 0 } 8)
        (.ptr { allocId := 2, offsetBytes := 0 } 8)) ∧
    (¬ ReborrowValueRelV2026 .not memWrongPar 2
        (.ptr { allocId := 1, offsetBytes := 0 } 8)
        (.ptr { allocId := 2, offsetBytes := 0 } 8)) ∧
    (¬ ReborrowValueRelV2026 .mut memImmGlob 2
        (.ptr { allocId := 50, offsetBytes := 0 } 8)
        (.ptr { allocId := 50, offsetBytes := 0 } 8)) ∧
    (¬ ReborrowValueRelV2026 .mut memImmGlob 2
        (.aggregate 0 [.ptr { allocId := 50, offsetBytes := 0 } 8,
          .scalar ⟨1, 8⟩])
        (.aggregate 0 [.ptr { allocId := 50, offsetBytes := 0 } 8,
          .scalar ⟨1, 8⟩])) ∧
    (¬ ReborrowValueRelV2026 .not memDis 2
        (.aggregate 0 [.ptr { allocId := 2, offsetBytes := 0 } 8,
          .scalar ⟨1, 8⟩])
        (.aggregate 0 [.ptr { allocId := 2, offsetBytes := 0 } 8,
          .scalar ⟨1, 8⟩])) ∧
    (¬ ReborrowValueRelV2026 .not memFrame 2
        (.aggregate 0 [.ptr { allocId := 1, offsetBytes := 0 } 8,
          .scalar ⟨1, 8⟩])
        (.aggregate 0 [.ptr { allocId := 1, offsetBytes := 0 } 8,
          .scalar ⟨1, 8⟩])) := by
  intro parentE parentFrameE frozenChildE mutChildE disChildE frameChildE
    wrongLocChildE wrongRangeChildE deadChildE wrongParChildE immGlob memFrz
    memMut memDis memFrame memWrongLoc memWrongRange memDead memWrongPar
    memImmGlob
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    cases h with
    | inl hEq =>
      let ⟨_, hG, _⟩ := hEq.2.1 _ 8 rfl
      cases hG
    | inr hC =>
      let ⟨pPtr, cPtr, _, _, _, hP, hC2, hOff, _, _, _, _, _, _, _, _, _, _, _,
        _⟩ := hC
      injection hP with hPp _
      injection hC2 with hCp _
      rw [← hPp, ← hCp] at hOff
      cases hOff
  · intro h
    cases h with
    | inl hEq =>
      let ⟨_, hG, _⟩ := hEq.2.1 _ 8 rfl
      cases hG
    | inr hC =>
      let ⟨_, cPtr, _, _, cE, _, hC2, _, _, _, hLkC, _, _, _, _, _, _, _,
        hPerm, _⟩ := hC
      injection hC2 with hCp _
      rw [← hCp] at hLkC
      have hCEq : frozenChildE = cE := by injection hLkC
      rw [← hCEq] at hPerm
      cases hPerm with
      | inl hR => let ⟨_, hEq⟩ := hR; cases hEq
      | inr hIM => cases hIM
  · intro h
    cases h with
    | inl hEq =>
      let ⟨_, hG, _⟩ := hEq.2.1 _ 8 rfl
      cases hG
    | inr hC =>
      let ⟨_, cPtr, _, _, cE, _, hC2, _, _, _, hLkC, _, _, _, _, _, _, _,
        hPerm, _⟩ := hC
      injection hC2 with hCp _
      rw [← hCp] at hLkC
      have hCEq : mutChildE = cE := by injection hLkC
      rw [← hCEq] at hPerm
      cases hPerm with
      | inl hF => cases hF
      | inr hCe => cases hCe
  · intro h
    cases h with
    | inl hEq =>
      let ⟨_, hG, _⟩ := hEq.2.1 _ 8 rfl
      cases hG
    | inr hC =>
      let ⟨_, cPtr, _, _, cE, _, hC2, _, _, _, hLkC, _, _, _, _, _, _, _,
        hPerm, _⟩ := hC
      injection hC2 with hCp _
      rw [← hCp] at hLkC
      have hCEq : disChildE = cE := by injection hLkC
      rw [← hCEq] at hPerm
      cases hPerm with
      | inl hF => cases hF
      | inr hCe => cases hCe
  · intro h
    cases h with
    | inl hEq =>
      let ⟨_, hG, _⟩ := hEq.2.1 _ 8 rfl
      cases hG
    | inr hC =>
      let ⟨_, cPtr, _, _, cE, _, hC2, _, _, _, hLkC, _, _, _, _, _, _, _,
        hPerm, _⟩ := hC
      injection hC2 with hCp _
      rw [← hCp] at hLkC
      have hCEq : disChildE = cE := by injection hLkC
      rw [← hCEq] at hPerm
      cases hPerm with
      | inl hR => let ⟨_, hEq⟩ := hR; cases hEq
      | inr hIM => cases hIM
  · intro h
    cases h with
    | inl hEq =>
      let ⟨_, hG, _⟩ := hEq.2.1 _ 8 rfl
      cases hG
    | inr hC =>
      let ⟨pPtr, cPtr, _, _, _, hP, hC2, _, hLt, _, _, _, _, _, _, _, _, _, _,
        _⟩ := hC
      injection hP with hPp _
      injection hC2 with hCp _
      rw [← hPp, ← hCp] at hLt
      exact Nat.lt_irrefl 1 hLt
  · intro h
    cases h with
    | inl hEq => let ⟨_, hG, _⟩ := hEq.2.1 _ 8 rfl; cases hG
    | inr hC =>
      let ⟨_, cPtr, _, _, cE, _, hC2, _, _, _, hLkC, _, _, _, _, _, _, _, _,
        hCO⟩ := hC
      injection hC2 with hCp _
      rw [← hCp] at hLkC
      have hCEq : frameChildE = cE := by injection hLkC
      rw [← hCEq] at hCO
      cases hCO with
      | inl hNe => exact hNe rfl
      | inr hGe => exact Nat.not_succ_le_self 1 hGe
  · intro h
    cases h with
    | inl hEq => let ⟨_, hG, _⟩ := hEq.2.1 _ 8 rfl; cases hG
    | inr hC =>
      let ⟨pPtr, cPtr, _, pE, cE, hP, hC2, _, _, hLkP, hLkC, hLoc, _, _, _, _,
        _, _, _, _⟩ := hC
      injection hP with hPp _
      injection hC2 with hCp _
      rw [← hPp] at hLkP
      rw [← hCp] at hLkC
      have hPEq : parentE = pE := by injection hLkP
      have hCEq : wrongLocChildE = cE := by injection hLkC
      rw [← hPEq, ← hCEq] at hLoc
      cases hLoc
  · intro h
    cases h with
    | inl hEq => let ⟨_, hG, _⟩ := hEq.2.1 _ 8 rfl; cases hG
    | inr hC =>
      let ⟨pPtr, cPtr, _, pE, cE, hP, hC2, _, _, hLkP, hLkC, _, _, _, _, hRLen,
        _, _, _, _⟩ := hC
      injection hP with hPp _
      injection hC2 with hCp _
      rw [← hPp] at hLkP
      rw [← hCp] at hLkC
      have hPEq : parentE = pE := by injection hLkP
      have hCEq : wrongRangeChildE = cE := by injection hLkC
      rw [← hPEq, ← hCEq] at hRLen
      cases hRLen
  · intro h
    cases h with
    | inl hEq => let ⟨_, hG, _⟩ := hEq.2.1 _ 8 rfl; cases hG
    | inr hC =>
      let ⟨pPtr, cPtr, _, pE, cE, hP, hC2, _, _, hLkP, hLkC, _, _, _, _, _,
        hDead, _, _, _⟩ := hC
      injection hP with hPp _
      injection hC2 with hCp _
      rw [← hPp] at hLkP
      rw [← hCp] at hLkC
      have hPEq : parentE = pE := by injection hLkP
      have hCEq : deadChildE = cE := by injection hLkC
      rw [← hPEq, ← hCEq] at hDead
      cases hDead
  · intro h
    cases h with
    | inl hEq => let ⟨_, hG, _⟩ := hEq.2.1 _ 8 rfl; cases hG
    | inr hC =>
      let ⟨pPtr, cPtr, _, _, cE, hP, hC2, _, _, _, hLkC, _, _, _, _, _, _,
        hPar, _, _⟩ := hC
      injection hP with hPp _
      injection hC2 with hCp _
      rw [← hPp] at hPar
      rw [← hCp] at hLkC
      have hCEq : wrongParChildE = cE := by injection hLkC
      rw [← hCEq] at hPar
      cases hPar
  · intro h
    cases h with
    | inl hEq =>
      let ⟨a, hG, hM⟩ := hEq.2.1 _ 8 rfl
      have hAEq : immGlob = a := by injection hG
      have hMut := hM rfl
      rw [← hAEq] at hMut
      cases hMut
    | inr hC =>
      let ⟨pPtr, _, _, _, _, hP, _, _, _, hLkP, _, _, _, _, _, _, _, _, _, _⟩ :=
        hC
      injection hP with hPp _
      rw [← hPp] at hLkP
      cases hLkP
  · intro h
    cases h with
    | inl hEq =>
      cases hEq.2.2 _ _ rfl with
      | inl hGlob =>
        let ⟨a, hG, hM⟩ := hGlob
        have hAEq : immGlob = a := by injection hG
        have hMut := hM rfl
        rw [← hAEq] at hMut
        cases hMut
      | inr hBor =>
        let ⟨_, hLk, _, _⟩ := hBor
        cases hLk
    | inr hC =>
      let ⟨_, _, _, _, _, hP, _⟩ := hC
      cases hP
  · intro h
    cases h with
    | inl hEq =>
      cases hEq.2.2 _ _ rfl with
      | inl hGlob => let ⟨_, hG, _⟩ := hGlob; cases hG
      | inr hBor =>
        let ⟨e, hLk, hNeDis, _⟩ := hBor
        have hEqE : disChildE = e := by injection hLk
        rw [← hEqE] at hNeDis
        exact hNeDis rfl
    | inr hC =>
      let ⟨_, _, _, _, _, hP, _⟩ := hC
      cases hP
  · intro h
    cases h with
    | inl hEq =>
      cases hEq.2.2 _ _ rfl with
      | inl hGlob => let ⟨_, hG, _⟩ := hGlob; cases hG
      | inr hBor =>
        let ⟨e, hLk, _, hCO⟩ := hBor
        have hEqE : parentFrameE = e := by injection hLk
        rw [← hEqE] at hCO
        cases hCO with
        | inl hNe => exact hNe rfl
        | inr hGe => exact Nat.not_succ_le_self 1 hGe
    | inr hC =>
      let ⟨_, _, _, _, _, hP, _⟩ := hC
      cases hP

/-- Negative canary 6l: list-level non-vacuity refutations on concrete mixed
value lists `[cleanScalar, badPtr]` (head is clean, tail is bad), proving one
dangling, unconfined, or escaping-rodata element refutes
`ValuesNoFrameDanglingPtrV2026`, `valuesHasNoFrameDanglingPtrV2026`,
`ValuesConfinedToGlobalsV2026`, and `valuesHaveEscapingRodataPtrV2026`. -/
theorem canary_neg_listConfinement_refutations :
    let memDang : Memory :=
      { emptyMemory with
        borrows :=
          [{ tag := 1, targetLocal := 1, targetProjection := [],
             perm := .frozen, targetFrameDepth := 0 }]
        nextTag := 2 }
    let memRo : Memory :=
      { emptyMemory with
        globals :=
          [{ allocId := 99, bytes := [some 42], relocations := [],
             align := ⟨1⟩, mutability := .not }] }
    let mixedDang : List Value :=
      [.scalar ⟨42, 1⟩, .ptr { allocId := 1, offsetBytes := 0 } 8]
    let mixedRo : List Value :=
      [.scalar ⟨42, 1⟩, .ptr { allocId := 99, offsetBytes := 0 } 8]
    (¬ ValuesNoFrameDanglingPtrV2026 0 2 memDang mixedDang) ∧
    valuesHasNoFrameDanglingPtrV2026 0 2 memDang mixedDang = false ∧
    (¬ ValuesConfinedToGlobalsV2026 [] mixedRo) ∧
    valuesHaveEscapingRodataPtrV2026 [] memRo mixedRo = true := by
  intro memDang memRo mixedDang mixedRo
  refine ⟨?_, rfl, ?_, rfl⟩
  · intro hAll
    have hBad := (valuesNoFrameDanglingPtr_cons_iff.mp hAll).2
    exact neg_frame_dangling_ptr_refuted.1
      (valuesNoFrameDanglingPtr_cons_iff.mp hBad).1
  · intro hAll
    have hBad := (valuesConfinedToGlobals_cons_iff.mp hAll).2
    have hPtr := (valuesConfinedToGlobals_cons_iff.mp hBad).1
    have hRes := hPtr { allocId := 99, offsetBytes := 0 } (.head _)
    cases hRes

/-- Negative canary 6m: non-vacuity of `.validLoaded` on `bool`: loading an
invalid `bool` scalar (`bits = 2`) into `zerocopy::util::must_use::<bool>` is
rejected by `validateLoadedValue` (`= false`) AND faults with real
`V2026StepFault.fail .ub` under unmodified `v2026Step`. -/
theorem canary_neg_invalidBool_validLoaded_ub :
    let body := canaryMustUseBody "bool" canaryBoolTy
    let badVal : Value := .scalar ⟨2, 1⟩
    validateLoadedValue body.layouts body.localDecls
        (.move (canaryPlace 1)) badVal = false ∧
      v2026Step body (initMachineStateWithCallees body [badVal] []) =
        .fault (.fail .ub) :=
  ⟨rfl, rfl⟩

/-- Negative canary 6n: non-vacuity of `.validLoaded` on `char`: loading a
UTF-16 surrogate (`0xD800 = 55296`), an out-of-range code point
(`0x110000 = 1114112`), or a wrong-width scalar (`sizeBytes = 1`) into
`zerocopy::util::must_use::<char>` is rejected by `validateLoadedValue`
(`= false`) AND faults with real `V2026StepFault.fail .ub` under unmodified
`v2026Step`. -/
theorem canary_neg_invalidChar_validLoaded_ub :
    let body := canaryMustUseBody "char" canaryCharTy
    let surrVal : Value := .scalar ⟨55296, 4⟩
    let oobVal : Value := .scalar ⟨1114112, 4⟩
    let narrowVal : Value := .scalar ⟨65, 1⟩
    validateLoadedValue body.layouts body.localDecls
        (.move (canaryPlace 1)) surrVal = false ∧
      v2026Step body (initMachineStateWithCallees body [surrVal] []) =
        .fault (.fail .ub) ∧
    validateLoadedValue body.layouts body.localDecls
        (.move (canaryPlace 1)) oobVal = false ∧
      v2026Step body (initMachineStateWithCallees body [oobVal] []) =
        .fault (.fail .ub) ∧
    validateLoadedValue body.layouts body.localDecls
        (.move (canaryPlace 1)) narrowVal = false ∧
      v2026Step body (initMachineStateWithCallees body [narrowVal] []) =
        .fault (.fail .ub) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative canary 6o: real-semantics UB witnesses for `StatementKind.retag`
on unmodified `v2026Step`:
1. `&mut [u8]` `fnEntry` retag on `.frozen` borrow faults `.fault (.fail .ub)`.
2. `&[u8]` `fnEntry` retag on `.disabled` borrow faults `.fault (.fail .ub)`.
3. `&mut u8` `fnEntry` retag on an immutable (`.not`) global allocation faults
   `.fault (.fail .ub)`. -/
theorem canary_neg_retag_fatSlice_and_mutGlobal_ub :
    let memFrz : Memory :=
      { emptyMemory with
        borrows :=
          [{ tag := 1, targetLocal := 3, targetProjection := [],
             perm := .frozen, rangeOffset := 0, rangeLen := 1,
             parentTag := none, targetFrameDepth := 0, allocDead := false }]
        nextTag := 2, nextProtector := 7 }
    let memDis : Memory :=
      { emptyMemory with
        borrows :=
          [{ tag := 1, targetLocal := 3, targetProjection := [],
             perm := .disabled, rangeOffset := 0, rangeLen := 1,
             parentTag := none, targetFrameDepth := 0, allocDead := false }]
        nextTag := 2, nextProtector := 7 }
    let memImmGlob : Memory :=
      { emptyMemory with
        globals :=
          [{ allocId := 50, bytes := [some 7], relocations := [],
             align := ⟨1⟩, mutability := .not }] }
    let sliceVal : Value :=
      .aggregate 0 [.ptr { allocId := 1, offsetBytes := 0 } 8, .scalar ⟨1, 8⟩]
    let globPtr : Value := .ptr { allocId := 50, offsetBytes := 0 } 8
    v2026Step canaryRetagFnEntryMutSliceU8Body
        (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
          canaryRetagFnEntryMutSliceU8Body [sliceVal] memFrz []) =
      .fault (.fail .ub) ∧
    v2026Step canaryRetagFnEntrySliceU8Body
        (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
          canaryRetagFnEntrySliceU8Body [sliceVal] memDis []) =
      .fault (.fail .ub) ∧
    v2026Step canaryRetagFnEntryMutU8Body
        (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
          canaryRetagFnEntryMutU8Body [globPtr] memImmGlob []) =
      .fault (.fail .ub) :=
  ⟨rfl, rfl, rfl⟩

/-- Negative canary 6g: non-vacuity summary confirming that both
returning-frame dangling pointers and callee-only rodata pointers are provably
refuted by `ValueNoFrameDanglingPtrV2026` and `HasEscapingRodataPtrV2026`. -/
theorem canary_neg_confinement_refutations :
    (∃ mem : Memory, ∃ p : ProvenancePtr,
      ¬ ValueNoFrameDanglingPtrV2026 0 2 mem (.ptr p 8)) ∧
    (∃ cg : List CapturedAllocation, ∃ mem : Memory, ∃ p : ProvenancePtr,
      HasEscapingRodataPtrV2026 cg mem (.ptr p 8) = true) :=
  ⟨⟨{ emptyMemory with
      borrows :=
        [{ tag := 1, targetLocal := 1, targetProjection := [],
           perm := .frozen, targetFrameDepth := 0 }]
      nextTag := 2 },
    { allocId := 1, offsetBytes := 0 },
    neg_frame_dangling_ptr_refuted.1⟩,
   ⟨[],
    { emptyMemory with
      globals :=
        [{ allocId := 99, bytes := [some 42], relocations := [],
           align := ⟨1⟩, mutability := .not }] },
    { allocId := 99, offsetBytes := 0 },
    neg_escaping_rodata_ptr_refuted.1⟩⟩

end Anneal.MirSymExec.CutpointExecV2026
