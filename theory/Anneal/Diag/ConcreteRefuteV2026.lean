-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Trusted.Refinement
import Trusted.CoInd
import Trusted.Effect
import Trusted.ITree
import Trusted.Sequence
import Trusted.Layout
import Trusted.MirAst
import Trusted.MirSemantics
import Trusted.VerificationResult
import Anneal.SpecRealizability
import Anneal.Hybrid
import Anneal.Framework.AssuranceConservation

/-!
# Pass-1 Concrete Refutation, Dual-Polar Witnesses, and Spec Adequacy (`V2026_06_01`)

Strictly `0`-TCB concrete execution, non-vacuity, and dual-polar refutation
combinators for `Trusted.Rustc.V2026_06_01.MirSemantics` and
`Trusted.VerificationResult`:

1. **Deterministic concrete `V2026_06_01` executor (`ConcreteOutcome`,
   `execMirConcreteFromState`, `execMirConcrete`, `execMirConcreteWithCallees`)**:
   `@Nat.rec`-bounded, zero-`._unsafe_rec`, zero-`_sparseCasesOn` concrete
   execution of `stepMirState` / `stepMirFn` tracking exact `MirObsE` traces,
   normal returns, panics, aborts, operational faults, unresolved external calls,
   and fuel exhaustion.
2. **Pure `ApproxEq` + `ApproxCoalgebra` ITree bridge (`[]` / `["propext"]`)**:
   proves `ReachesRet`, `TreeSafe`, `Productive`, fault non-reachability,
   external-call stops, and deterministic outcome uniqueness directly over
   `ApproxEq` without calling `ITree.observe_cofix`, `CoInd.approx_eq`, `funext`,
   or `Classical.*`. Thin instantiation wrappers lift those pure theorems to
   `mirTree`, `mirCallTree`, `mirStatefulTreeWithCallees`, `Claim`,
   `StatefulClaim`, `ModularClaim`, and `TotalClaim`.
3. **Dual-polar witness combinators (`PreInhabited`, `StatefulPreInhabited`,
   `AllItemsAt`, `CratePreInhabited`, `ConcreteAdmitWitness`,
   `AmbientFrameRefuteWitness`, `ConcreteRefuteWitness`, `DualPolarWitness`)**:
   combines positive concrete specification instantiation (`Coins`), negative
   concrete mutant and ambient-perturbation refutation (`BMC-Agent`), and
   `CrateClaim` / `VerificationResult` refuters.
4. **Bridges to `Anneal.SpecRealizability` and
   `Anneal.Framework.AssuranceConservation`**:
   provides `v2026ConcreteExecModel`, `no_vacuous_precondition`,
   `spec_distinguishes_mutant`, `ambient_frame_non_vacuity`, `SpecClause` /
   `ConjoinClauses` (`kani#5238` dropped-clause adequacy gap), `veil#226`
   ambient-memory insensitivity refutations, and `VacuityClass` negative
   controls.
-/

namespace Anneal.Diag.ConcreteRefuteV2026

open Trusted.Refinement
open Trusted.CoInd
open Trusted.Effect
open Trusted.ITree
open Trusted.Sequence
open Trusted.Layout
open Trusted.MirAst
open Trusted.MirSemantics
open Trusted.VerificationResult
open Anneal.SpecRealizability
open Anneal.Hybrid
open Anneal.Framework.AssuranceConservation

/-! ## 1. Concrete `V2026_06_01` Step-Semantics Executor -/

/-- Terminal or frontier outcome produced by deterministic fuel-bounded
concrete execution of `stepMirState`. -/
inductive ConcreteOutcome : Type where
  /-- Normal return `(retVal, mem)` along emitted `MirObsE` trace `trace`. -/
  | returned (retVal : Value) (mem : Memory) (trace : List (Event MirEffect))
  /-- Defined unwinding panic along `trace`. -/
  | panicked (trace : List (Event MirEffect))
  /-- Defined immediate process abort along `trace`. -/
  | aborted (trace : List (Event MirEffect))
  /-- Operational fault (`FailureKind.ub`, `.unsupported`, or `.outOfFuel`) along `trace`. -/
  | faulted (fk : FailureKind) (trace : List (Event MirEffect))
  /-- Unresolved external call boundary `req` along `trace`. -/
  | externalCall (req : MirCallReq) (trace : List (Event MirEffect))
  /-- Step budget exhausted before reaching a terminal outcome or boundary. -/
  | outOfFuel

/-- Prepend a visible `MirObsE` event to any non-`outOfFuel` concrete outcome. -/
def ConcreteOutcome.prependEvent (ev : Event MirEffect) :
    ConcreteOutcome → ConcreteOutcome
  | .returned retVal mem tr => .returned retVal mem (ev :: tr)
  | .panicked tr => .panicked (ev :: tr)
  | .aborted tr => .aborted (ev :: tr)
  | .faulted fk tr => .faulted fk (ev :: tr)
  | .externalCall req tr => .externalCall req (ev :: tr)
  | .outOfFuel => .outOfFuel

/-- Deterministic fuel-bounded concrete executor for `stepMirState`, written
with `@Nat.rec` and exhaustive explicit matches (zero `._unsafe_rec`, zero
`_sparseCasesOn`). -/
def execMirConcreteFromState (fuel : Nat) (body : CapturedMir) :
    MirExecState → ConcreteOutcome :=
  @Nat.rec (fun _ => MirExecState → ConcreteOutcome)
    (fun _ => .outOfFuel)
    (fun _ ih st =>
      match stepMirState body st with
      | .ret out =>
        match out with
        | .normal p => .returned p.1 p.2 []
        | .panic => .panicked []
        | .abort => .aborted []
      | .tau st' => ih st'
      | .vis i k =>
        match i with
        | .inl reqFail =>
          match reqFail with
          | .fail fk => .faulted fk []
        | .inr rhs =>
          match rhs with
          | .inl reqObs =>
            ConcreteOutcome.prependEvent
              ⟨.inr (.inl reqObs), PUnit.unit⟩
              (ih (k PUnit.unit))
          | .inr reqCall =>
            match reqCall with
            | .call req => .externalCall req [])
    fuel

/-- Concrete execution from an active `MachineState`. -/
def execMirConcreteFromMachine (fuel : Nat) (body : CapturedMir)
    (s : MachineState) : ConcreteOutcome :=
  execMirConcreteFromState fuel body (.running s)

/-- Stateless concrete execution of `body` on `args` with no linked callees. -/
def execMirConcrete (fuel : Nat) (body : CapturedMir) (args : List Value) :
    ConcreteOutcome :=
  execMirConcreteFromMachine fuel body (initMachineState body args)

/-- Stateless concrete execution of `body` on `args` with linked `callees`. -/
def execMirConcreteStatelessWithCallees (fuel : Nat) (body : CapturedMir)
    (callees : List CapturedMir) (args : List Value) : ConcreteOutcome :=
  execMirConcreteFromMachine fuel body
    (initMachineStateWithCallees body args callees)

/-- Stateful concrete execution of `body` on `(args, mem)` with linked `callees`. -/
def execMirConcreteWithCallees (fuel : Nat) (body : CapturedMir)
    (callees : List CapturedMir) (args : List Value) (mem : Memory) :
    ConcreteOutcome :=
  execMirConcreteFromMachine fuel body
    (initMachineStateWithMemoryAndCallees body args mem callees)

/-- Default initial `Memory` constructed by `initMachineState body`. -/
def initMemoryOfBody (body : CapturedMir) : Memory where
  nextAllocId := Trusted.Sequence.length body.allocations
  globals := body.allocations
  borrows := []
  nextTag := 1
  callees := []
  callStack := []
  activeCallee := none
  traitImpls := body.traitImpls

/-- `initMachineStateWithCallees` agrees definitionally with
`initMachineStateWithMemoryAndCallees` at `initMemoryOfBody body`. -/
theorem initMachineStateWithCallees_eq_withMemory
    (body : CapturedMir) (args : List Value) (callees : List CapturedMir) :
    initMachineStateWithCallees body args callees =
      initMachineStateWithMemoryAndCallees body args (initMemoryOfBody body) callees := by
  cases callees with
  | nil => rfl
  | cons _ _ => rfl

/-- Stateless concrete execution equals stateful concrete execution at
`initMemoryOfBody body`. -/
theorem execMirConcreteStatelessWithCallees_eq_withCallees
    (fuel : Nat) (body : CapturedMir) (callees : List CapturedMir)
    (args : List Value) :
    execMirConcreteStatelessWithCallees fuel body callees args =
      execMirConcreteWithCallees fuel body callees args (initMemoryOfBody body) := by
  dsimp only [execMirConcreteStatelessWithCallees, execMirConcreteWithCallees]
  rw [initMachineStateWithCallees_eq_withMemory]

/-- Unfolding equation for `execMirConcreteFromState` at `fuel = 0`. -/
theorem execMirConcreteFromState_zero (body : CapturedMir) (st : MirExecState) :
    execMirConcreteFromState 0 body st = .outOfFuel := rfl

/-- Single-step `.tau` unfolding for `execMirConcreteFromState`, enabling
linear-time checkpointed kernel proofs of long looping `CapturedMir` traces. -/
theorem execMirConcreteFromState_step_tau {fuel : Nat} {body : CapturedMir}
    {s₁ s₂ : MirExecState} (h : stepMirState body s₁ = .tau s₂) :
    execMirConcreteFromState (fuel + 1) body s₁ =
      execMirConcreteFromState fuel body s₂ := by
  change (match stepMirState body s₁ with
    | .ret out =>
      match out with
      | .normal p => ConcreteOutcome.returned p.1 p.2 []
      | .panic => ConcreteOutcome.panicked []
      | .abort => ConcreteOutcome.aborted []
    | .tau st' => execMirConcreteFromState fuel body st'
    | .vis i k =>
      match i with
      | .inl reqFail =>
        match reqFail with
        | .fail fk => ConcreteOutcome.faulted fk []
      | .inr rhs =>
        match rhs with
        | .inl reqObs =>
          ConcreteOutcome.prependEvent
            ⟨.inr (.inl reqObs), PUnit.unit⟩
            (execMirConcreteFromState fuel body (k PUnit.unit))
        | .inr reqCall =>
          match reqCall with
          | .call req => ConcreteOutcome.externalCall req []) = _
  rw [h]

/-- Single-step `MirObsE` observation unfolding for `execMirConcreteFromState`. -/
theorem execMirConcreteFromState_step_obs {fuel : Nat} {body : CapturedMir}
    {s₁ : MirExecState} {reqObs : MirObsE.I} {k : PUnit → MirExecState}
    (h : stepMirState body s₁ = .vis (.inr (.inl reqObs)) k) :
    execMirConcreteFromState (fuel + 1) body s₁ =
      ConcreteOutcome.prependEvent ⟨.inr (.inl reqObs), PUnit.unit⟩
        (execMirConcreteFromState fuel body (k PUnit.unit)) := by
  change (match stepMirState body s₁ with
    | .ret out =>
      match out with
      | .normal p => ConcreteOutcome.returned p.1 p.2 []
      | .panic => ConcreteOutcome.panicked []
      | .abort => ConcreteOutcome.aborted []
    | .tau st' => execMirConcreteFromState fuel body st'
    | .vis i k =>
      match i with
      | .inl reqFail =>
        match reqFail with
        | .fail fk => ConcreteOutcome.faulted fk []
      | .inr rhs =>
        match rhs with
        | .inl reqObs =>
          ConcreteOutcome.prependEvent
            ⟨.inr (.inl reqObs), PUnit.unit⟩
            (execMirConcreteFromState fuel body (k PUnit.unit))
        | .inr reqCall =>
          match reqCall with
          | .call req => ConcreteOutcome.externalCall req []) = _
  rw [h]

/-- Execute exactly `k` silent `.tau` steps of `stepMirState body` using
`@Nat.rec` (zero `._unsafe_rec`, zero `_sparseCasesOn`). -/
def execMirConcreteTauSteps (k : Nat) (body : CapturedMir) :
    MirExecState → Option MirExecState :=
  @Nat.rec (fun _ => MirExecState → Option MirExecState)
    (fun s => some s)
    (fun _ ih s =>
      match stepMirState body s with
      | .tau s' => ih s'
      | .ret _ => none
      | .vis _ _ => none)
    k

/-- Chain `k` silent `.tau` steps into `execMirConcreteFromState (k + fuel)`,
allowing multi-iteration looping `CapturedMir` proofs to checkpoint concrete
loop-header states and verify in linear kernel time without `native_decide`. -/
theorem execMirConcreteFromState_of_tauSteps :
    ∀ {k fuel : Nat} {body : CapturedMir} {s₁ s₂ : MirExecState},
      execMirConcreteTauSteps k body s₁ = some s₂ →
      execMirConcreteFromState (k + fuel) body s₁ =
        execMirConcreteFromState fuel body s₂
  | 0, _, _, _, _, h => by
    injection h with hEq
    subst hEq
    rw [Nat.zero_add]
  | k + 1, fuel, body, s₁, s₂, h => by
    change (match stepMirState body s₁ with
      | .tau s' => execMirConcreteTauSteps k body s'
      | .ret _ => none
      | .vis _ _ => none) = some s₂ at h
    cases hS : stepMirState body s₁ with
    | ret _ => rw [hS] at h; cases h
    | vis _ _ => rw [hS] at h; cases h
    | tau s' =>
      rw [hS] at h
      rw [Nat.succ_add]
      exact (execMirConcreteFromState_step_tau hS).trans
        (execMirConcreteFromState_of_tauSteps h)

/-- Any non-`outOfFuel` concrete outcome is preserved under adding extra fuel. -/
theorem execMirConcreteFromState_fuel_mono :
    ∀ (fuel extra : Nat) (body : CapturedMir) (st : MirExecState)
      (out : ConcreteOutcome),
      out ≠ .outOfFuel →
      execMirConcreteFromState fuel body st = out →
      execMirConcreteFromState (fuel + extra) body st = out
  | 0, _, _, _, out, hNe, hExec =>
    False.elim (hNe hExec.symm)
  | fuel' + 1, extra, body, st, out, hNe, hExec => by
    have hStepEq :
        Nat.succ fuel' + extra = Nat.succ (fuel' + extra) :=
      Nat.succ_add fuel' extra
    rw [hStepEq]
    change
      (match stepMirState body st with
      | .ret r =>
        match r with
        | .normal p => .returned p.1 p.2 []
        | .panic => .panicked []
        | .abort => .aborted []
      | .tau st' => execMirConcreteFromState (fuel' + extra) body st'
      | .vis i k =>
        match i with
        | .inl reqFail =>
          match reqFail with
          | .fail fk => .faulted fk []
        | .inr rhs =>
          match rhs with
          | .inl reqObs =>
            ConcreteOutcome.prependEvent
              ⟨.inr (.inl reqObs), PUnit.unit⟩
              (execMirConcreteFromState (fuel' + extra) body (k PUnit.unit))
          | .inr reqCall =>
            match reqCall with
            | .call req => .externalCall req []) = out
    change
      (match stepMirState body st with
      | .ret r =>
        match r with
        | .normal p => .returned p.1 p.2 []
        | .panic => .panicked []
        | .abort => .aborted []
      | .tau st' => execMirConcreteFromState fuel' body st'
      | .vis i k =>
        match i with
        | .inl reqFail =>
          match reqFail with
          | .fail fk => .faulted fk []
        | .inr rhs =>
          match rhs with
          | .inl reqObs =>
            ConcreteOutcome.prependEvent
              ⟨.inr (.inl reqObs), PUnit.unit⟩
              (execMirConcreteFromState fuel' body (k PUnit.unit))
          | .inr reqCall =>
            match reqCall with
            | .call req => .externalCall req []) = out at hExec
    cases hStep : stepMirState body st with
    | ret r =>
      rw [hStep] at hExec
      exact hExec
    | tau st' =>
      rw [hStep] at hExec
      exact execMirConcreteFromState_fuel_mono fuel' extra body st' out hNe hExec
    | vis i k =>
      rw [hStep] at hExec
      cases i with
      | inl reqFail => exact hExec
      | inr rhs =>
        cases rhs with
        | inl reqObs =>
          dsimp only at hExec ⊢
          cases hSub : execMirConcreteFromState fuel' body (k PUnit.unit) with
          | outOfFuel =>
            rw [hSub] at hExec
            exact False.elim (hNe hExec.symm)
          | returned v m tr =>
            rw [hSub] at hExec
            have hSubMono :=
              execMirConcreteFromState_fuel_mono fuel' extra body (k PUnit.unit)
                (.returned v m tr) (fun h => ConcreteOutcome.noConfusion h) hSub
            rw [hSubMono]
            exact hExec
          | panicked tr =>
            rw [hSub] at hExec
            have hSubMono :=
              execMirConcreteFromState_fuel_mono fuel' extra body (k PUnit.unit)
                (.panicked tr) (fun h => ConcreteOutcome.noConfusion h) hSub
            rw [hSubMono]
            exact hExec
          | aborted tr =>
            rw [hSub] at hExec
            have hSubMono :=
              execMirConcreteFromState_fuel_mono fuel' extra body (k PUnit.unit)
                (.aborted tr) (fun h => ConcreteOutcome.noConfusion h) hSub
            rw [hSubMono]
            exact hExec
          | faulted fk tr =>
            rw [hSub] at hExec
            have hSubMono :=
              execMirConcreteFromState_fuel_mono fuel' extra body (k PUnit.unit)
                (.faulted fk tr) (fun h => ConcreteOutcome.noConfusion h) hSub
            rw [hSubMono]
            exact hExec
          | externalCall req tr =>
            rw [hSub] at hExec
            have hSubMono :=
              execMirConcreteFromState_fuel_mono fuel' extra body (k PUnit.unit)
                (.externalCall req tr) (fun h => ConcreteOutcome.noConfusion h) hSub
            rw [hSubMono]
            exact hExec
        | inr reqCall => exact hExec

/-- Two concrete runs from the same state that both avoid `.outOfFuel` must
produce the exact same `ConcreteOutcome`. -/
theorem execMirConcreteFromState_det_across_fuel
    {fuel₁ fuel₂ : Nat} {body : CapturedMir} {st : MirExecState}
    {out₁ out₂ : ConcreteOutcome}
    (hNe₁ : out₁ ≠ .outOfFuel) (hNe₂ : out₂ ≠ .outOfFuel)
    (h₁ : execMirConcreteFromState fuel₁ body st = out₁)
    (h₂ : execMirConcreteFromState fuel₂ body st = out₂) :
    out₁ = out₂ := by
  have h1' := execMirConcreteFromState_fuel_mono fuel₁ fuel₂ body st out₁ hNe₁ h₁
  have h2' := execMirConcreteFromState_fuel_mono fuel₂ fuel₁ body st out₂ hNe₂ h₂
  rw [Nat.add_comm fuel₂ fuel₁] at h2'
  exact h1'.symm.trans h2'

/-! ## 2. Zero-Axiom `ApproxEq` & `ApproxCoalgebra` ITree Engine -/

/-- Pointwise approximation equality on `CoInd P`, avoiding `CoInd.approx_eq`
and `funext` (`Quot.sound`). -/
def ApproxEq {P : PFunctor.{u}} (x y : CoInd P) : Prop :=
  ∀ n : Nat, x.approx n = y.approx n

theorem ApproxEq.refl {P : PFunctor.{u}} (x : CoInd P) : ApproxEq x x :=
  fun _ => rfl

theorem ApproxEq.symm {P : PFunctor.{u}} {x y : CoInd P}
    (h : ApproxEq x y) : ApproxEq y x :=
  fun n => (h n).symm

theorem ApproxEq.trans {P : PFunctor.{u}} {x y z : CoInd P}
    (h₁ : ApproxEq x y) (h₂ : ApproxEq y z) : ApproxEq x z :=
  fun n => (h₁ n).trans (h₂ n)

private theorem eq_rec_trans {α : Type u} {F : α → Type v} {a b c : α}
    (hab : a = b) (hbc : b = c) (x : F a) :
    hbc ▸ (hab ▸ x) = (hab.trans hbc) ▸ x := by
  cases hab
  cases hbc
  rfl

private theorem child_approx_eq_of_obj_eq {P : PFunctor.{u}} {n : Nat}
    {a₀ : P.A} {u v : P.Obj (Approx P n)}
    (huv : u = v) (hu : u.head = a₀) (hv : v.head = a₀) (b : P.B a₀) :
    u.child (hu.symm ▸ b) = v.child (hv.symm ▸ b) := by
  cases huv
  rfl

private theorem unfold_approxEq {P : PFunctor.{u}} {x y : CoInd P}
    (h : ApproxEq x y) :
    ∃ hHead : (CoInd.unfold x).head = (CoInd.unfold y).head,
      ∀ b : P.B (CoInd.unfold x).head,
        ApproxEq ((CoInd.unfold x).child b) ((CoInd.unfold y).child (hHead ▸ b)) := by
  refine ⟨show (x.approx 1).head = (y.approx 1).head from congrArg PFunctor.Obj.head (h 1),
    fun b n => ?_⟩
  cases n with
  | zero => rfl
  | succ k =>
    change
      (x.approx (k + 2)).child ((CoInd.head_eq x (k + 1)).symm ▸ b) =
      (y.approx (k + 2)).child
        ((CoInd.head_eq y (k + 1)).symm ▸ ((congrArg PFunctor.Obj.head (h 1)) ▸ b))
    have hHead1 : (x.approx 1).head = (y.approx 1).head := congrArg PFunctor.Obj.head (h 1)
    rw [eq_rec_trans hHead1 (CoInd.head_eq y (k + 1)).symm b]
    have hx : (x.approx (k + 2)).head = (x.approx 1).head := CoInd.head_eq x (k + 1)
    have hy : (y.approx (k + 2)).head = (x.approx 1).head :=
      (CoInd.head_eq y (k + 1)).trans hHead1.symm
    exact child_approx_eq_of_obj_eq (h (k + 2)) hx hy b

theorem observe_ret_of_approxEq {E : Effect.{u}} {R : Type u}
    {x y : ITree E R} (h : ApproxEq x y) {r : R}
    (hObs : x.observe = .ret r) : y.observe = .ret r := by
  rcases unfold_approxEq h with ⟨hHead, _⟩
  dsimp only [ITree.observe] at hObs ⊢
  generalize hUx : (CoInd.unfold x : (ITreeP E R).Obj (ITree E R)) = ux at hHead hObs
  generalize hUy : (CoInd.unfold y : (ITreeP E R).Obj (ITree E R)) = uy at hHead ⊢
  cases ux with
  | mk ax chx =>
    cases uy with
    | mk ay chy =>
      dsimp only at hHead
      cases hHead
      cases ax
      · exact hObs
      · cases hObs
      · cases hObs

theorem observe_tau_of_approxEq {E : Effect.{u}} {R : Type u}
    {x y : ITree E R} (h : ApproxEq x y)
    {u₁ : ITree E R} (hObs : x.observe = .tau u₁) :
    ∃ u₂, y.observe = .tau u₂ ∧ ApproxEq u₁ u₂ := by
  rcases unfold_approxEq h with ⟨hHead, hCh⟩
  dsimp only [ITree.observe] at hObs ⊢
  generalize hUx : (CoInd.unfold x : (ITreeP E R).Obj (ITree E R)) = ux at hHead hCh hObs
  generalize hUy : (CoInd.unfold y : (ITreeP E R).Obj (ITree E R)) = uy at hHead hCh ⊢
  cases ux with
  | mk ax chx =>
    cases uy with
    | mk ay chy =>
      dsimp only at hHead hCh
      cases hHead
      cases ax
      · cases hObs
      · injection hObs with hEq
        subst hEq
        exact ⟨chy PUnit.unit, rfl, hCh PUnit.unit⟩
      · cases hObs

theorem observe_vis_of_approxEq {E : Effect.{u}} {R : Type u}
    {x y : ITree E R} (h : ApproxEq x y)
    {i : E.I} {k₁ : E.O i → ITree E R} (hObs : x.observe = .vis i k₁) :
    ∃ k₂ : E.O i → ITree E R,
      y.observe = .vis i k₂ ∧ ∀ o : E.O i, ApproxEq (k₁ o) (k₂ o) := by
  rcases unfold_approxEq h with ⟨hHead, hCh⟩
  dsimp only [ITree.observe] at hObs ⊢
  generalize hUx : (CoInd.unfold x : (ITreeP E R).Obj (ITree E R)) = ux at hHead hCh hObs
  generalize hUy : (CoInd.unfold y : (ITreeP E R).Obj (ITree E R)) = uy at hHead hCh ⊢
  cases ux with
  | mk ax chx =>
    cases uy with
    | mk ay chy =>
      dsimp only at hHead hCh
      cases hHead
      cases ax
      · cases hObs
      · cases hObs
      · cases hObs
        exact ⟨chy, rfl, fun o => hCh o⟩

theorem tauStar_of_approxEq {E : Effect.{u}} {R : Type u}
    {x₁ u₁ : ITree E R} (hTau : TauStar x₁ u₁) :
    ∀ {x₂ : ITree E R}, ApproxEq x₁ x₂ →
      ∃ u₂, TauStar x₂ u₂ ∧ ApproxEq u₁ u₂ := by
  induction hTau with
  | refl _ =>
    intro x₂ hEq
    exact ⟨x₂, TauStar.refl x₂, hEq⟩
  | step hObs _ ih =>
    intro x₂ hEq
    rcases observe_tau_of_approxEq hEq hObs with ⟨t₂, hObs₂, hEq'⟩
    rcases ih hEq' with ⟨u₂, hTau₂, hEqEnd⟩
    exact ⟨u₂, TauStar.step hObs₂ hTau₂, hEqEnd⟩

theorem reaches_of_approxEq {E : Effect.{u}} {R : Type u} [FaultEffect E]
    {x₁ u₁ : ITree E R} {tr : List (Event E)} (hReach : Reaches x₁ tr u₁) :
    ∀ {x₂ : ITree E R}, ApproxEq x₁ x₂ →
      ∃ u₂, Reaches x₂ tr u₂ ∧ ApproxEq u₁ u₂ := by
  induction hReach with
  | refl _ =>
    intro x₂ hEq
    exact ⟨x₂, Reaches.refl x₂, hEq⟩
  | tau hObs _ ih =>
    intro x₂ hEq
    rcases observe_tau_of_approxEq hEq hObs with ⟨t₂, hObs₂, hEq'⟩
    rcases ih hEq' with ⟨u₂, hReach₂, hEqEnd⟩
    exact ⟨u₂, Reaches.tau hObs₂ hReach₂, hEqEnd⟩
  | vis hObs hNf o _ ih =>
    intro x₂ hEq
    rcases observe_vis_of_approxEq hEq hObs with ⟨k₂, hObs₂, hEqK⟩
    rcases ih (hEqK o) with ⟨u₂, hReach₂, hEqEnd⟩
    exact ⟨u₂, Reaches.vis hObs₂ hNf o hReach₂, hEqEnd⟩

theorem reachesRet_of_approxEq {E : Effect.{u}} {R : Type u} [FaultEffect E]
    {x₁ x₂ : ITree E R} {tr : List (Event E)} {r : R}
    (hEq : ApproxEq x₁ x₂) (hRet : ReachesRet x₁ tr r) :
    ReachesRet x₂ tr r := by
  rcases hRet with ⟨u₁, hReach₁, hObs₁⟩
  rcases reaches_of_approxEq hReach₁ hEq with ⟨u₂, hReach₂, hEqU⟩
  exact ⟨u₂, hReach₂, observe_ret_of_approxEq hEqU hObs₁⟩

theorem faultNow_of_approxEq {E : Effect.{u}} {R : Type u} [FaultEffect E]
    {x₁ x₂ : ITree E R} (hEq : ApproxEq x₁ x₂) (hFault : FaultNow x₁) :
    FaultNow x₂ := by
  rcases hFault with ⟨u₁, i, k₁, hTau₁, hObs₁, hIsF⟩
  rcases tauStar_of_approxEq hTau₁ hEq with ⟨u₂, hTau₂, hEqU⟩
  rcases observe_vis_of_approxEq hEqU hObs₁ with ⟨k₂, hObs₂, _⟩
  exact ⟨u₂, i, k₂, hTau₂, hObs₂, hIsF⟩

theorem treeSafe_of_approxEq {E : Effect.{u}} {R : Type u} [FaultEffect E]
    {x₁ x₂ : ITree E R} (hEq : ApproxEq x₁ x₂) (hSafe : TreeSafe x₁) :
    TreeSafe x₂ := by
  intro tr u₂ hReach₂ hFault₂
  rcases reaches_of_approxEq hReach₂ hEq.symm with ⟨u₁, hReach₁, hEqU⟩
  exact hSafe tr u₁ hReach₁ (faultNow_of_approxEq hEqU hFault₂)

/-- Coalgebra unfolding up to `ApproxEq`, parameterized over any realization
`realize : S → ITree E R` without naming `CoInd.cofix` or invoking `funext`. -/
def ApproxCoalgebra {E : Effect.{u}} {R S : Type u}
    (step : S → ITreeF E R S) (realize : S → ITree E R) : Prop :=
  ∀ s : S,
    match step s with
    | .ret r => (realize s).observe = .ret r
    | .tau s' => ∃ t', (realize s).observe = .tau t' ∧ ApproxEq t' (realize s')
    | .vis i k =>
      ∃ k', (realize s).observe = .vis i k' ∧ ∀ o, ApproxEq (k' o) (realize (k o))

/-! ### 2a. Pure `ApproxCoalgebra` Execution-to-ITree Theorems (`[propext]` ONLY) -/

private theorem not_faultNow_of_observe_ret {E : Effect.{u}} {R : Type u}
    [FaultEffect E] {t : ITree E R} {r : R}
    (hObs : t.observe = .ret r) : ¬ FaultNow t := by
  rintro ⟨u, i, k, hTau, hVis, _⟩
  cases hTau with
  | refl _ =>
    rw [hObs] at hVis
    cases hVis
  | step hT _ =>
    rw [hObs] at hT
    cases hT

private theorem not_faultNow_of_observe_vis_nonFault {E : Effect.{u}} {R : Type u}
    [FaultEffect E] {t : ITree E R} {i : E.I} {k : E.O i → ITree E R}
    (hObs : t.observe = .vis i k) (hNf : ¬ FaultEffect.isFault i) :
    ¬ FaultNow t := by
  rintro ⟨u, j, k', hTau, hVis, hIsF⟩
  cases hTau with
  | refl _ =>
    rw [hObs] at hVis
    cases hVis
    exact hNf hIsF
  | step hT _ =>
    rw [hObs] at hT
    cases hT

private theorem faultNow_of_observe_tau {E : Effect.{u}} {R : Type u}
    [FaultEffect E] {t t' : ITree E R}
    (hObs : t.observe = .tau t') (hFault : FaultNow t) : FaultNow t' := by
  rcases hFault with ⟨u, i, k, hTau, hVis, hIsF⟩
  cases hTau with
  | refl _ =>
    rw [hObs] at hVis
    cases hVis
  | step hT hRest =>
    rw [hObs] at hT
    injection hT with hEq
    subst hEq
    exact ⟨u, i, k, hRest, hVis, hIsF⟩

private theorem reaches_ret_eq {E : Effect.{u}} {R : Type u} [FaultEffect E]
    {t u : ITree E R} {tr : List (Event E)} {r : R}
    (hObs : t.observe = .ret r) (hReach : Reaches t tr u) :
    tr = [] ∧ u = t := by
  cases hReach with
  | refl _ => exact ⟨rfl, rfl⟩
  | tau hT _ =>
    rw [hObs] at hT
    cases hT
  | vis hV _ _ _ =>
    rw [hObs] at hV
    cases hV

private theorem reaches_tau_inv {E : Effect.{u}} {R : Type u} [FaultEffect E]
    {t t' u : ITree E R} {tr : List (Event E)}
    (hObs : t.observe = .tau t') (hReach : Reaches t tr u) :
    (tr = [] ∧ u = t) ∨ Reaches t' tr u := by
  cases hReach with
  | refl _ => exact Or.inl ⟨rfl, rfl⟩
  | tau hT hRest =>
    rw [hObs] at hT
    injection hT with hEq
    subst hEq
    exact Or.inr hRest
  | vis hV _ _ _ =>
    rw [hObs] at hV
    cases hV

private theorem reaches_obs_inv {t u : ITree MirEffect MirOutcome}
    {reqObs : ObsReq MirObs} {k : PUnit → ITree MirEffect MirOutcome}
    {tr : List (Event MirEffect)}
    (hObs : t.observe = .vis (.inr (.inl reqObs)) k)
    (hReach : Reaches t tr u) :
    (tr = [] ∧ u = t) ∨
      ∃ tr', tr = ⟨.inr (.inl reqObs), PUnit.unit⟩ :: tr' ∧
        Reaches (k PUnit.unit) tr' u := by
  cases hReach with
  | refl _ => exact Or.inl ⟨rfl, rfl⟩
  | tau hT _ =>
    rw [hObs] at hT
    cases hT
  | vis hV _ o hRest =>
    rw [hObs] at hV
    cases hV
    cases o
    exact Or.inr ⟨_, rfl, hRest⟩

private theorem reaches_fault_inv {t u : ITree MirEffect MirOutcome}
    {fk : FailureKind} {k : PEmpty → ITree MirEffect MirOutcome}
    {tr : List (Event MirEffect)}
    (hObs : t.observe = .vis (.inl (.fail fk)) k)
    (hReach : Reaches t tr u) :
    tr = [] ∧ u = t := by
  cases hReach with
  | refl _ => exact ⟨rfl, rfl⟩
  | tau hT _ =>
    rw [hObs] at hT
    cases hT
  | vis hV hNf _ _ =>
    rw [hObs] at hV
    cases hV
    exact False.elim (hNf True.intro)

private theorem prependEvent_eq_returned_inv {ev : Event MirEffect}
    {sub : ConcreteOutcome} {retVal : Value} {mem : Memory}
    {tr : List (Event MirEffect)}
    (h : ConcreteOutcome.prependEvent ev sub = .returned retVal mem tr) :
    ∃ tr', tr = ev :: tr' ∧ sub = .returned retVal mem tr' := by
  cases sub with
  | returned v m tr' =>
    injection h with hV hM hTr
    subst hV
    subst hM
    exact ⟨tr', hTr.symm, rfl⟩
  | panicked _ => cases h
  | aborted _ => cases h
  | faulted _ _ => cases h
  | externalCall _ _ => cases h
  | outOfFuel => cases h

private theorem prependEvent_eq_panicked_inv {ev : Event MirEffect}
    {sub : ConcreteOutcome} {tr : List (Event MirEffect)}
    (h : ConcreteOutcome.prependEvent ev sub = .panicked tr) :
    ∃ tr', tr = ev :: tr' ∧ sub = .panicked tr' := by
  cases sub with
  | returned _ _ _ => cases h
  | panicked tr' =>
    injection h with hTr
    exact ⟨tr', hTr.symm, rfl⟩
  | aborted _ => cases h
  | faulted _ _ => cases h
  | externalCall _ _ => cases h
  | outOfFuel => cases h

private theorem prependEvent_eq_aborted_inv {ev : Event MirEffect}
    {sub : ConcreteOutcome} {tr : List (Event MirEffect)}
    (h : ConcreteOutcome.prependEvent ev sub = .aborted tr) :
    ∃ tr', tr = ev :: tr' ∧ sub = .aborted tr' := by
  cases sub with
  | returned _ _ _ => cases h
  | panicked _ => cases h
  | aborted tr' =>
    injection h with hTr
    exact ⟨tr', hTr.symm, rfl⟩
  | faulted _ _ => cases h
  | externalCall _ _ => cases h
  | outOfFuel => cases h

private theorem prependEvent_eq_faulted_inv {ev : Event MirEffect}
    {sub : ConcreteOutcome} {fk : FailureKind} {tr : List (Event MirEffect)}
    (h : ConcreteOutcome.prependEvent ev sub = .faulted fk tr) :
    ∃ tr', tr = ev :: tr' ∧ sub = .faulted fk tr' := by
  cases sub with
  | returned _ _ _ => cases h
  | panicked _ => cases h
  | aborted _ => cases h
  | faulted fk' tr' =>
    injection h with hFk hTr
    subst hFk
    exact ⟨tr', hTr.symm, rfl⟩
  | externalCall _ _ => cases h
  | outOfFuel => cases h

private theorem prependEvent_eq_externalCall_inv {ev : Event MirEffect}
    {sub : ConcreteOutcome} {req : MirCallReq} {tr : List (Event MirEffect)}
    (h : ConcreteOutcome.prependEvent ev sub = .externalCall req tr) :
    ∃ tr', tr = ev :: tr' ∧ sub = .externalCall req tr' := by
  cases sub with
  | returned _ _ _ => cases h
  | panicked _ => cases h
  | aborted _ => cases h
  | faulted _ _ => cases h
  | externalCall req' tr' =>
    injection h with hReq hTr
    subst hReq
    exact ⟨tr', hTr.symm, rfl⟩
  | outOfFuel => cases h

/-- Core pure `[propext]` soundness & determinism bundle for `execMirConcreteFromState`
over any `ApproxCoalgebra` realization of `stepMirState body`. -/
def ConcreteOutcomeSound (t : ITree MirEffect MirOutcome) :
    ConcreteOutcome → Prop
  | .returned retVal mem tr =>
    ReachesRet t tr (.normal (retVal, mem)) ∧
    TreeSafe t ∧
    Productive t ∧
    ∀ tr' out', ReachesRet t tr' out' → tr' = tr ∧ out' = .normal (retVal, mem)
  | .panicked tr =>
    ReachesRet t tr .panic ∧
    TreeSafe t ∧
    Productive t ∧
    ∀ tr' out', ReachesRet t tr' out' → tr' = tr ∧ out' = .panic
  | .aborted tr =>
    ReachesRet t tr .abort ∧
    TreeSafe t ∧
    Productive t ∧
    ∀ tr' out', ReachesRet t tr' out' → tr' = tr ∧ out' = .abort
  | .faulted _ tr =>
    (∃ u, Reaches t tr u ∧ FaultNow u) ∧
    ¬ TreeSafe t ∧
    ∀ tr' out', ¬ ReachesRet t tr' out'
  | .externalCall req tr =>
    ∃ u k, Reaches t tr u ∧ u.observe = .vis (.inr (.inr (.call req))) k
  | .outOfFuel => True

private theorem concreteOutcomeSound_of_tau
    {t t' : ITree MirEffect MirOutcome} {out : ConcreteOutcome}
    (hObs : t.observe = .tau t') (hSub : ConcreteOutcomeSound t' out) :
    ConcreteOutcomeSound t out := by
  cases out with
  | returned retVal mem tr =>
    rcases hSub with ⟨⟨u, hR, hU⟩, hSafe, hProd, hUniq⟩
    refine ⟨⟨u, Reaches.tau hObs hR, hU⟩, ?_, ?_, ?_⟩
    · intro tr' w hRw hFw
      cases reaches_tau_inv hObs hRw with
      | inl hEq =>
        rcases hEq with ⟨_, rfl⟩
        exact hSafe [] t' (Reaches.refl t') (faultNow_of_observe_tau hObs hFw)
      | inr hRw' => exact hSafe tr' w hRw' hFw
    · intro tr' w hRw
      cases reaches_tau_inv hObs hRw with
      | inl hEq =>
        rcases hEq with ⟨_, rfl⟩
        rcases hProd [] t' (Reaches.refl t') with ⟨w', hTau, hNotTau⟩
        exact ⟨w', TauStar.step hObs hTau, hNotTau⟩
      | inr hRw' => exact hProd tr' w hRw'
    · intro tr' out' ⟨w, hRw, hW⟩
      cases reaches_tau_inv hObs hRw with
      | inl hEq =>
        rcases hEq with ⟨_, rfl⟩
        rw [hObs] at hW
        cases hW
      | inr hRw' => exact hUniq tr' out' ⟨w, hRw', hW⟩
  | panicked tr =>
    rcases hSub with ⟨⟨u, hR, hU⟩, hSafe, hProd, hUniq⟩
    refine ⟨⟨u, Reaches.tau hObs hR, hU⟩, ?_, ?_, ?_⟩
    · intro tr' w hRw hFw
      cases reaches_tau_inv hObs hRw with
      | inl hEq =>
        rcases hEq with ⟨_, rfl⟩
        exact hSafe [] t' (Reaches.refl t') (faultNow_of_observe_tau hObs hFw)
      | inr hRw' => exact hSafe tr' w hRw' hFw
    · intro tr' w hRw
      cases reaches_tau_inv hObs hRw with
      | inl hEq =>
        rcases hEq with ⟨_, rfl⟩
        rcases hProd [] t' (Reaches.refl t') with ⟨w', hTau, hNotTau⟩
        exact ⟨w', TauStar.step hObs hTau, hNotTau⟩
      | inr hRw' => exact hProd tr' w hRw'
    · intro tr' out' ⟨w, hRw, hW⟩
      cases reaches_tau_inv hObs hRw with
      | inl hEq =>
        rcases hEq with ⟨_, rfl⟩
        rw [hObs] at hW
        cases hW
      | inr hRw' => exact hUniq tr' out' ⟨w, hRw', hW⟩
  | aborted tr =>
    rcases hSub with ⟨⟨u, hR, hU⟩, hSafe, hProd, hUniq⟩
    refine ⟨⟨u, Reaches.tau hObs hR, hU⟩, ?_, ?_, ?_⟩
    · intro tr' w hRw hFw
      cases reaches_tau_inv hObs hRw with
      | inl hEq =>
        rcases hEq with ⟨_, rfl⟩
        exact hSafe [] t' (Reaches.refl t') (faultNow_of_observe_tau hObs hFw)
      | inr hRw' => exact hSafe tr' w hRw' hFw
    · intro tr' w hRw
      cases reaches_tau_inv hObs hRw with
      | inl hEq =>
        rcases hEq with ⟨_, rfl⟩
        rcases hProd [] t' (Reaches.refl t') with ⟨w', hTau, hNotTau⟩
        exact ⟨w', TauStar.step hObs hTau, hNotTau⟩
      | inr hRw' => exact hProd tr' w hRw'
    · intro tr' out' ⟨w, hRw, hW⟩
      cases reaches_tau_inv hObs hRw with
      | inl hEq =>
        rcases hEq with ⟨_, rfl⟩
        rw [hObs] at hW
        cases hW
      | inr hRw' => exact hUniq tr' out' ⟨w, hRw', hW⟩
  | faulted fk tr =>
    rcases hSub with ⟨⟨u, hR, hF⟩, hNSafe, hNoRet⟩
    refine ⟨⟨u, Reaches.tau hObs hR, hF⟩, ?_, ?_⟩
    · intro hSafe
      exact hNSafe (fun tr' w hRw => hSafe tr' w (Reaches.tau hObs hRw))
    · intro tr' out' ⟨w, hRw, hW⟩
      cases reaches_tau_inv hObs hRw with
      | inl hEq =>
        rcases hEq with ⟨_, rfl⟩
        rw [hObs] at hW
        cases hW
      | inr hRw' => exact hNoRet tr' out' ⟨w, hRw', hW⟩
  | externalCall req tr =>
    rcases hSub with ⟨u, k, hR, hU⟩
    exact ⟨u, k, Reaches.tau hObs hR, hU⟩
  | outOfFuel => exact True.intro

private theorem concreteOutcomeSound_of_obs
    {t : ITree MirEffect MirOutcome} {reqObs : ObsReq MirObs}
    {k : PUnit → ITree MirEffect MirOutcome} {sub : ConcreteOutcome}
    (hObs : t.observe = .vis (.inr (.inl reqObs)) k)
    (hSub : ConcreteOutcomeSound (k PUnit.unit) sub) :
    ConcreteOutcomeSound t
      (ConcreteOutcome.prependEvent ⟨.inr (.inl reqObs), PUnit.unit⟩ sub) := by
  have hNf : ¬ FaultEffect.isFault (E := MirEffect) (.inr (.inl reqObs)) := False.elim
  cases sub with
  | returned retVal mem tr =>
    rcases hSub with ⟨⟨u, hR, hU⟩, hSafe, hProd, hUniq⟩
    refine ⟨⟨u, Reaches.vis hObs hNf PUnit.unit hR, hU⟩, ?_, ?_, ?_⟩
    · intro tr' w hRw hFw
      cases reaches_obs_inv hObs hRw with
      | inl hEq =>
        rcases hEq with ⟨_, rfl⟩
        exact not_faultNow_of_observe_vis_nonFault hObs hNf hFw
      | inr hStep =>
        rcases hStep with ⟨tr'', rfl, hRw'⟩
        exact hSafe tr'' w hRw' hFw
    · intro tr' w hRw
      cases reaches_obs_inv hObs hRw with
      | inl hEq =>
        rcases hEq with ⟨_, hW⟩
        subst hW
        refine ⟨w, TauStar.refl w, fun w' hT => ?_⟩
        rw [hObs] at hT
        cases hT
      | inr hStep =>
        rcases hStep with ⟨tr'', rfl, hRw'⟩
        exact hProd tr'' w hRw'
    · intro tr' out' ⟨w, hRw, hW⟩
      cases reaches_obs_inv hObs hRw with
      | inl hEq =>
        rcases hEq with ⟨_, rfl⟩
        rw [hObs] at hW
        cases hW
      | inr hStep =>
        rcases hStep with ⟨tr'', rfl, hRw'⟩
        rcases hUniq tr'' out' ⟨w, hRw', hW⟩ with ⟨hTr, hOut⟩
        exact ⟨congrArg (List.cons ⟨.inr (.inl reqObs), PUnit.unit⟩) hTr, hOut⟩
  | panicked tr =>
    rcases hSub with ⟨⟨u, hR, hU⟩, hSafe, hProd, hUniq⟩
    refine ⟨⟨u, Reaches.vis hObs hNf PUnit.unit hR, hU⟩, ?_, ?_, ?_⟩
    · intro tr' w hRw hFw
      cases reaches_obs_inv hObs hRw with
      | inl hEq =>
        rcases hEq with ⟨_, rfl⟩
        exact not_faultNow_of_observe_vis_nonFault hObs hNf hFw
      | inr hStep =>
        rcases hStep with ⟨tr'', rfl, hRw'⟩
        exact hSafe tr'' w hRw' hFw
    · intro tr' w hRw
      cases reaches_obs_inv hObs hRw with
      | inl hEq =>
        rcases hEq with ⟨_, hW⟩
        subst hW
        refine ⟨w, TauStar.refl w, fun w' hT => ?_⟩
        rw [hObs] at hT
        cases hT
      | inr hStep =>
        rcases hStep with ⟨tr'', rfl, hRw'⟩
        exact hProd tr'' w hRw'
    · intro tr' out' ⟨w, hRw, hW⟩
      cases reaches_obs_inv hObs hRw with
      | inl hEq =>
        rcases hEq with ⟨_, rfl⟩
        rw [hObs] at hW
        cases hW
      | inr hStep =>
        rcases hStep with ⟨tr'', rfl, hRw'⟩
        rcases hUniq tr'' out' ⟨w, hRw', hW⟩ with ⟨hTr, hOut⟩
        exact ⟨congrArg (List.cons ⟨.inr (.inl reqObs), PUnit.unit⟩) hTr, hOut⟩
  | aborted tr =>
    rcases hSub with ⟨⟨u, hR, hU⟩, hSafe, hProd, hUniq⟩
    refine ⟨⟨u, Reaches.vis hObs hNf PUnit.unit hR, hU⟩, ?_, ?_, ?_⟩
    · intro tr' w hRw hFw
      cases reaches_obs_inv hObs hRw with
      | inl hEq =>
        rcases hEq with ⟨_, rfl⟩
        exact not_faultNow_of_observe_vis_nonFault hObs hNf hFw
      | inr hStep =>
        rcases hStep with ⟨tr'', rfl, hRw'⟩
        exact hSafe tr'' w hRw' hFw
    · intro tr' w hRw
      cases reaches_obs_inv hObs hRw with
      | inl hEq =>
        rcases hEq with ⟨_, hW⟩
        subst hW
        refine ⟨w, TauStar.refl w, fun w' hT => ?_⟩
        rw [hObs] at hT
        cases hT
      | inr hStep =>
        rcases hStep with ⟨tr'', rfl, hRw'⟩
        exact hProd tr'' w hRw'
    · intro tr' out' ⟨w, hRw, hW⟩
      cases reaches_obs_inv hObs hRw with
      | inl hEq =>
        rcases hEq with ⟨_, rfl⟩
        rw [hObs] at hW
        cases hW
      | inr hStep =>
        rcases hStep with ⟨tr'', rfl, hRw'⟩
        rcases hUniq tr'' out' ⟨w, hRw', hW⟩ with ⟨hTr, hOut⟩
        exact ⟨congrArg (List.cons ⟨.inr (.inl reqObs), PUnit.unit⟩) hTr, hOut⟩
  | faulted fk tr =>
    rcases hSub with ⟨⟨u, hR, hF⟩, hNSafe, hNoRet⟩
    refine ⟨⟨u, Reaches.vis hObs hNf PUnit.unit hR, hF⟩, ?_, ?_⟩
    · intro hSafe
      exact hNSafe (fun tr' w hRw =>
        hSafe (⟨.inr (.inl reqObs), PUnit.unit⟩ :: tr') w
          (Reaches.vis hObs hNf PUnit.unit hRw))
    · intro tr' out' ⟨w, hRw, hW⟩
      cases reaches_obs_inv hObs hRw with
      | inl hEq =>
        rcases hEq with ⟨_, rfl⟩
        rw [hObs] at hW
        cases hW
      | inr hStep =>
        rcases hStep with ⟨tr'', rfl, hRw'⟩
        exact hNoRet tr'' out' ⟨w, hRw', hW⟩
  | externalCall req tr =>
    rcases hSub with ⟨u, k', hR, hU⟩
    exact ⟨u, k', Reaches.vis hObs hNf PUnit.unit hR, hU⟩
  | outOfFuel => exact True.intro

private theorem concreteOutcomeSound_of_approxEq
    {t₁ t₂ : ITree MirEffect MirOutcome} {out : ConcreteOutcome}
    (hEq : ApproxEq t₁ t₂) (h : ConcreteOutcomeSound t₁ out) :
    ConcreteOutcomeSound t₂ out := by
  cases out with
  | returned retVal mem tr =>
    rcases h with ⟨hRet, hSafe, hProd, hUniq⟩
    refine ⟨reachesRet_of_approxEq hEq hRet, treeSafe_of_approxEq hEq hSafe, ?_, ?_⟩
    · intro tr' u₂ hR₂
      rcases reaches_of_approxEq hR₂ hEq.symm with ⟨u₁, hR₁, hEqU⟩
      rcases hProd tr' u₁ hR₁ with ⟨w₁, hTau₁, hNotTau₁⟩
      rcases tauStar_of_approxEq hTau₁ hEqU.symm with ⟨w₂, hTau₂, hEqW⟩
      refine ⟨w₂, hTau₂, fun z₂ hObs₂ => ?_⟩
      rcases observe_tau_of_approxEq hEqW.symm hObs₂ with ⟨z₁, hObs₁, _⟩
      exact hNotTau₁ z₁ hObs₁
    · intro tr' out' hRet₂
      exact hUniq tr' out' (reachesRet_of_approxEq hEq.symm hRet₂)
  | panicked tr =>
    rcases h with ⟨hRet, hSafe, hProd, hUniq⟩
    refine ⟨reachesRet_of_approxEq hEq hRet, treeSafe_of_approxEq hEq hSafe, ?_, ?_⟩
    · intro tr' u₂ hR₂
      rcases reaches_of_approxEq hR₂ hEq.symm with ⟨u₁, hR₁, hEqU⟩
      rcases hProd tr' u₁ hR₁ with ⟨w₁, hTau₁, hNotTau₁⟩
      rcases tauStar_of_approxEq hTau₁ hEqU.symm with ⟨w₂, hTau₂, hEqW⟩
      refine ⟨w₂, hTau₂, fun z₂ hObs₂ => ?_⟩
      rcases observe_tau_of_approxEq hEqW.symm hObs₂ with ⟨z₁, hObs₁, _⟩
      exact hNotTau₁ z₁ hObs₁
    · intro tr' out' hRet₂
      exact hUniq tr' out' (reachesRet_of_approxEq hEq.symm hRet₂)
  | aborted tr =>
    rcases h with ⟨hRet, hSafe, hProd, hUniq⟩
    refine ⟨reachesRet_of_approxEq hEq hRet, treeSafe_of_approxEq hEq hSafe, ?_, ?_⟩
    · intro tr' u₂ hR₂
      rcases reaches_of_approxEq hR₂ hEq.symm with ⟨u₁, hR₁, hEqU⟩
      rcases hProd tr' u₁ hR₁ with ⟨w₁, hTau₁, hNotTau₁⟩
      rcases tauStar_of_approxEq hTau₁ hEqU.symm with ⟨w₂, hTau₂, hEqW⟩
      refine ⟨w₂, hTau₂, fun z₂ hObs₂ => ?_⟩
      rcases observe_tau_of_approxEq hEqW.symm hObs₂ with ⟨z₁, hObs₁, _⟩
      exact hNotTau₁ z₁ hObs₁
    · intro tr' out' hRet₂
      exact hUniq tr' out' (reachesRet_of_approxEq hEq.symm hRet₂)
  | faulted fk tr =>
    rcases h with ⟨⟨u₁, hR₁, hF₁⟩, hNSafe, hNoRet⟩
    rcases reaches_of_approxEq hR₁ hEq with ⟨u₂, hR₂, hEqU⟩
    refine ⟨⟨u₂, hR₂, faultNow_of_approxEq hEqU hF₁⟩, ?_, ?_⟩
    · intro hSafe₂
      exact hNSafe (treeSafe_of_approxEq hEq.symm hSafe₂)
    · intro tr' out' hRet₂
      exact hNoRet tr' out' (reachesRet_of_approxEq hEq.symm hRet₂)
  | externalCall req tr =>
    rcases h with ⟨u₁, k₁, hR₁, hObs₁⟩
    rcases reaches_of_approxEq hR₁ hEq with ⟨u₂, hR₂, hEqU⟩
    rcases observe_vis_of_approxEq hEqU hObs₁ with ⟨k₂, hObs₂, _⟩
    exact ⟨u₂, k₂, hR₂, hObs₂⟩
  | outOfFuel => exact True.intro

private theorem concreteOutcomeSound_of_ret {t : ITree MirEffect MirOutcome}
    {out : MirOutcome} (hObs : t.observe = .ret out) :
    ConcreteOutcomeSound t
      (match out with
       | .normal p => .returned p.1 p.2 []
       | .panic => .panicked []
       | .abort => .aborted []) := by
  have hSafe : TreeSafe t := by
    intro tr' w hRw hFw
    rcases reaches_ret_eq hObs hRw with ⟨_, rfl⟩
    exact not_faultNow_of_observe_ret hObs hFw
  have hProd : Productive t := by
    intro tr' w hRw
    rcases reaches_ret_eq hObs hRw with ⟨_, hW⟩
    subst hW
    refine ⟨w, TauStar.refl w, fun z hT => ?_⟩
    rw [hObs] at hT
    cases hT
  have hUniq : ∀ tr' out', ReachesRet t tr' out' → tr' = [] ∧ out' = out := by
    intro tr' out' ⟨w, hRw, hW⟩
    rcases reaches_ret_eq hObs hRw with ⟨rfl, rfl⟩
    rw [hObs] at hW
    injection hW with hOut
    exact ⟨rfl, hOut.symm⟩
  cases out with
  | normal p =>
    exact ⟨⟨t, Reaches.refl t, hObs⟩, hSafe, hProd, hUniq⟩
  | panic =>
    exact ⟨⟨t, Reaches.refl t, hObs⟩, hSafe, hProd, hUniq⟩
  | abort =>
    exact ⟨⟨t, Reaches.refl t, hObs⟩, hSafe, hProd, hUniq⟩

/-- Master pure `[propext]` soundness and determinism theorem connecting
`execMirConcreteFromState` to any `ApproxCoalgebra` realization of
`stepMirState body` (ZERO `Quot.sound`, ZERO `Classical.choice`). -/
theorem execMirConcreteFromState_approx_sound :
    ∀ (fuel : Nat) (body : CapturedMir)
      (realize : MirExecState → ITree MirEffect MirOutcome),
      ApproxCoalgebra (stepMirState body) realize →
      ∀ (st : MirExecState),
      ConcreteOutcomeSound (realize st) (execMirConcreteFromState fuel body st)
  | 0, _, _, _, _ => True.intro
  | fuel' + 1, body, realize, hCoalg, st => by
    have hC := hCoalg st
    change ConcreteOutcomeSound (realize st)
      (match stepMirState body st with
      | .ret out =>
        match out with
        | .normal p => .returned p.1 p.2 []
        | .panic => .panicked []
        | .abort => .aborted []
      | .tau st' => execMirConcreteFromState fuel' body st'
      | .vis i k =>
        match i with
        | .inl reqFail =>
          match reqFail with
          | .fail fk => .faulted fk []
        | .inr rhs =>
          match rhs with
          | .inl reqObs =>
            ConcreteOutcome.prependEvent
              ⟨.inr (.inl reqObs), PUnit.unit⟩
              (execMirConcreteFromState fuel' body (k PUnit.unit))
          | .inr reqCall =>
            match reqCall with
            | .call req => .externalCall req [])
    cases hStep : stepMirState body st with
    | ret out =>
      rw [hStep] at hC
      cases out with
      | normal p => exact concreteOutcomeSound_of_ret hC
      | panic => exact concreteOutcomeSound_of_ret hC
      | abort => exact concreteOutcomeSound_of_ret hC
    | tau st' =>
      rw [hStep] at hC
      rcases hC with ⟨t', hObs, hEq⟩
      have hSub :=
        execMirConcreteFromState_approx_sound fuel' body realize hCoalg st'
      exact concreteOutcomeSound_of_tau hObs
        (concreteOutcomeSound_of_approxEq hEq.symm hSub)
    | vis i k =>
      rw [hStep] at hC
      rcases hC with ⟨k', hObs, hEqK⟩
      cases i with
      | inl reqFail =>
        cases reqFail with
        | fail fk =>
          dsimp only [ConcreteOutcomeSound]
          refine ⟨⟨realize st, Reaches.refl _,
            ⟨realize st, .inl (.fail fk), k', TauStar.refl _, hObs, True.intro⟩⟩,
            ?_, ?_⟩
          · intro hSafe
            exact hSafe [] (realize st) (Reaches.refl _)
              ⟨realize st, .inl (.fail fk), k', TauStar.refl _, hObs, True.intro⟩
          · intro tr' out' ⟨w, hRw, hW⟩
            rcases reaches_fault_inv hObs hRw with ⟨_, rfl⟩
            rw [hObs] at hW
            cases hW
      | inr rhs =>
        cases rhs with
        | inl reqObs =>
          have hSub :=
            execMirConcreteFromState_approx_sound fuel' body realize hCoalg
              (k PUnit.unit)
          exact concreteOutcomeSound_of_obs hObs
            (concreteOutcomeSound_of_approxEq (hEqK PUnit.unit).symm hSub)
        | inr reqCall =>
          cases reqCall with
          | call req =>
            exact ⟨realize st, k', Reaches.refl _, hObs⟩

/-- Pure `[propext]` projections from `execMirConcreteFromState_approx_sound`
for every concrete outcome class. -/
theorem execMirConcreteFromState_approx_reachesRet
    {fuel : Nat} {body : CapturedMir}
    {realize : MirExecState → ITree MirEffect MirOutcome}
    {st : MirExecState} {retVal : Value} {mem' : Memory}
    {tr : List (Event MirEffect)}
    (hCoalg : ApproxCoalgebra (stepMirState body) realize)
    (hExec : execMirConcreteFromState fuel body st = .returned retVal mem' tr) :
    ReachesRet (realize st) tr (.normal (retVal, mem')) := by
  have hS := execMirConcreteFromState_approx_sound fuel body realize hCoalg st
  rw [hExec] at hS
  exact hS.1

theorem execMirConcreteFromState_approx_reachesPanic
    {fuel : Nat} {body : CapturedMir}
    {realize : MirExecState → ITree MirEffect MirOutcome}
    {st : MirExecState} {tr : List (Event MirEffect)}
    (hCoalg : ApproxCoalgebra (stepMirState body) realize)
    (hExec : execMirConcreteFromState fuel body st = .panicked tr) :
    ReachesRet (realize st) tr .panic := by
  have hS := execMirConcreteFromState_approx_sound fuel body realize hCoalg st
  rw [hExec] at hS
  exact hS.1

theorem execMirConcreteFromState_approx_reachesAbort
    {fuel : Nat} {body : CapturedMir}
    {realize : MirExecState → ITree MirEffect MirOutcome}
    {st : MirExecState} {tr : List (Event MirEffect)}
    (hCoalg : ApproxCoalgebra (stepMirState body) realize)
    (hExec : execMirConcreteFromState fuel body st = .aborted tr) :
    ReachesRet (realize st) tr .abort := by
  have hS := execMirConcreteFromState_approx_sound fuel body realize hCoalg st
  rw [hExec] at hS
  exact hS.1

theorem execMirConcreteFromState_approx_reachesFault
    {fuel : Nat} {body : CapturedMir}
    {realize : MirExecState → ITree MirEffect MirOutcome}
    {st : MirExecState} {fk : FailureKind} {tr : List (Event MirEffect)}
    (hCoalg : ApproxCoalgebra (stepMirState body) realize)
    (hExec : execMirConcreteFromState fuel body st = .faulted fk tr) :
    (∃ u, Reaches (realize st) tr u ∧ FaultNow u) ∧ ¬ TreeSafe (realize st) := by
  have hS := execMirConcreteFromState_approx_sound fuel body realize hCoalg st
  rw [hExec] at hS
  exact ⟨hS.1, hS.2.1⟩

theorem execMirConcreteFromState_approx_reachesExternalCall
    {fuel : Nat} {body : CapturedMir}
    {realize : MirExecState → ITree MirEffect MirOutcome}
    {st : MirExecState} {req : MirCallReq} {tr : List (Event MirEffect)}
    (hCoalg : ApproxCoalgebra (stepMirState body) realize)
    (hExec : execMirConcreteFromState fuel body st = .externalCall req tr) :
    ∃ u k, Reaches (realize st) tr u ∧
      u.observe = .vis (.inr (.inr (.call req))) k := by
  have hS := execMirConcreteFromState_approx_sound fuel body realize hCoalg st
  rw [hExec] at hS
  exact hS

theorem execMirConcreteFromState_approx_reachesRet_unique
    {fuel : Nat} {body : CapturedMir}
    {realize : MirExecState → ITree MirEffect MirOutcome}
    {st : MirExecState} {retVal : Value} {mem' : Memory}
    {tr tr' : List (Event MirEffect)} {out' : MirOutcome}
    (hCoalg : ApproxCoalgebra (stepMirState body) realize)
    (hExec : execMirConcreteFromState fuel body st = .returned retVal mem' tr)
    (hRet' : ReachesRet (realize st) tr' out') :
    tr' = tr ∧ out' = .normal (retVal, mem') := by
  have hS := execMirConcreteFromState_approx_sound fuel body realize hCoalg st
  rw [hExec] at hS
  exact hS.2.2.2 tr' out' hRet'

/-! ### 2b. Thin `Trusted.CoInd.CoInd.cofix` / `mirTree` Bridge Wrappers -/

theorem elim_cofix_unfold {E : Effect.{u}} {R S : Type u}
    {g : S → (ITreeP E R).Obj S} {s : S}
    (Q : ITree E R → Prop)
    (h : ∀ (ch' : (ITreeP E R).B (g s).head → ITree E R),
      (∀ b, ApproxEq (ch' b) (CoInd.cofix g ((g s).child b))) →
      (CoInd.unfold (CoInd.cofix g s) : (ITreeP E R).Obj (ITree E R)) =
        ⟨(g s).head, ch'⟩ →
      Q (CoInd.cofix g s)) :
    Q (CoInd.cofix g s) :=
  h (CoInd.unfold (CoInd.cofix g s)).child
    (fun _ n => match n with | 0 => rfl | _ + 1 => rfl)
    rfl

/-- `ITree.cofix step` satisfies `ApproxCoalgebra step` without invoking
`ITree.observe_cofix`, `CoInd.unfold_cofix`, `CoInd.approx_eq`, or `funext`
in its proof (inheriting `Quot.sound` solely from `Trusted.CoInd.CoInd.cofix`
in the theorem statement). -/
theorem approxCoalgebra_cofix {E : Effect.{u}} {R S : Type u}
    (step : S → ITreeF E R S) :
    ApproxCoalgebra step (ITree.cofix step) := by
  intro s
  dsimp only [ITree.cofix]
  apply elim_cofix_unfold (Q := fun t =>
    match step s with
    | .ret r => t.observe = .ret r
    | .tau s' => ∃ t', t.observe = .tau t' ∧ ApproxEq t' (ITree.cofix step s')
    | .vis i k =>
      ∃ k', t.observe = .vis i k' ∧ ∀ o, ApproxEq (k' o) (ITree.cofix step (k o)))
  intro ch' hCh hUnf
  dsimp only [ITree.observe]
  rw [hUnf]
  generalize step s = cur at ch' hCh ⊢
  cases cur with
  | ret r => rfl
  | tau s' => exact ⟨ch' PUnit.unit, rfl, hCh PUnit.unit⟩
  | vis i k => exact ⟨ch', rfl, fun o => hCh o⟩

theorem execMirConcrete_reachesRet
    {fuel : Nat} {body : CapturedMir} {s₀ : MachineState}
    {retVal : Value} {mem' : Memory} {tr : List (Event MirEffect)}
    (hExec : execMirConcreteFromMachine fuel body s₀ = .returned retVal mem' tr) :
    ReachesRet (mirTree body s₀) tr (.normal (retVal, mem')) :=
  execMirConcreteFromState_approx_reachesRet
    (approxCoalgebra_cofix (stepMirState body)) hExec

theorem execMirConcrete_reachesPanic
    {fuel : Nat} {body : CapturedMir} {s₀ : MachineState}
    {tr : List (Event MirEffect)}
    (hExec : execMirConcreteFromMachine fuel body s₀ = .panicked tr) :
    ReachesRet (mirTree body s₀) tr .panic :=
  execMirConcreteFromState_approx_reachesPanic
    (approxCoalgebra_cofix (stepMirState body)) hExec

theorem execMirConcrete_reachesAbort
    {fuel : Nat} {body : CapturedMir} {s₀ : MachineState}
    {tr : List (Event MirEffect)}
    (hExec : execMirConcreteFromMachine fuel body s₀ = .aborted tr) :
    ReachesRet (mirTree body s₀) tr .abort :=
  execMirConcreteFromState_approx_reachesAbort
    (approxCoalgebra_cofix (stepMirState body)) hExec

theorem execMirConcrete_reachesFault
    {fuel : Nat} {body : CapturedMir} {s₀ : MachineState}
    {fk : FailureKind} {tr : List (Event MirEffect)}
    (hExec : execMirConcreteFromMachine fuel body s₀ = .faulted fk tr) :
    ∃ u, Reaches (mirTree body s₀) tr u ∧ FaultNow u :=
  (execMirConcreteFromState_approx_reachesFault
    (approxCoalgebra_cofix (stepMirState body)) hExec).1

theorem execMirConcrete_not_treeSafe
    {fuel : Nat} {body : CapturedMir} {s₀ : MachineState}
    {fk : FailureKind} {tr : List (Event MirEffect)}
    (hExec : execMirConcreteFromMachine fuel body s₀ = .faulted fk tr) :
    ¬ TreeSafe (mirTree body s₀) :=
  (execMirConcreteFromState_approx_reachesFault
    (approxCoalgebra_cofix (stepMirState body)) hExec).2

theorem execMirConcrete_reachesExternalCall
    {fuel : Nat} {body : CapturedMir} {s₀ : MachineState}
    {req : MirCallReq} {tr : List (Event MirEffect)}
    (hExec : execMirConcreteFromMachine fuel body s₀ = .externalCall req tr) :
    ∃ u k, Reaches (mirTree body s₀) tr u ∧
      u.observe = .vis (.inr (.inr (.call req))) k :=
  execMirConcreteFromState_approx_reachesExternalCall
    (approxCoalgebra_cofix (stepMirState body)) hExec

theorem execMirConcrete_treeSafe_of_returned
    {fuel : Nat} {body : CapturedMir} {s₀ : MachineState}
    {retVal : Value} {mem' : Memory} {tr : List (Event MirEffect)}
    (hExec : execMirConcreteFromMachine fuel body s₀ = .returned retVal mem' tr) :
    TreeSafe (mirTree body s₀) := by
  have hS := execMirConcreteFromState_approx_sound fuel body
    (ITree.cofix (stepMirState body)) (approxCoalgebra_cofix (stepMirState body))
    (.running s₀)
  dsimp only [execMirConcreteFromMachine] at hExec
  rw [hExec] at hS
  exact hS.2.1

theorem execMirConcrete_productive_of_returned
    {fuel : Nat} {body : CapturedMir} {s₀ : MachineState}
    {retVal : Value} {mem' : Memory} {tr : List (Event MirEffect)}
    (hExec : execMirConcreteFromMachine fuel body s₀ = .returned retVal mem' tr) :
    Productive (mirTree body s₀) := by
  have hS := execMirConcreteFromState_approx_sound fuel body
    (ITree.cofix (stepMirState body)) (approxCoalgebra_cofix (stepMirState body))
    (.running s₀)
  dsimp only [execMirConcreteFromMachine] at hExec
  rw [hExec] at hS
  exact hS.2.2.1

theorem reachesRet_unique_of_execMirConcrete
    {fuel : Nat} {body : CapturedMir} {s₀ : MachineState}
    {retVal : Value} {mem' : Memory} {tr tr' : List (Event MirEffect)}
    {out' : MirOutcome}
    (hExec : execMirConcreteFromMachine fuel body s₀ = .returned retVal mem' tr)
    (hRet' : ReachesRet (mirTree body s₀) tr' out') :
    tr' = tr ∧ out' = .normal (retVal, mem') :=
  execMirConcreteFromState_approx_reachesRet_unique
    (approxCoalgebra_cofix (stepMirState body)) hExec hRet'

theorem reachesRet_unique_of_execMirConcrete_panic
    {fuel : Nat} {body : CapturedMir} {s₀ : MachineState}
    {tr tr' : List (Event MirEffect)} {out' : MirOutcome}
    (hExec : execMirConcreteFromMachine fuel body s₀ = .panicked tr)
    (hRet' : ReachesRet (mirTree body s₀) tr' out') :
    tr' = tr ∧ out' = .panic := by
  have hS := execMirConcreteFromState_approx_sound fuel body
    (ITree.cofix (stepMirState body)) (approxCoalgebra_cofix (stepMirState body))
    (.running s₀)
  dsimp only [execMirConcreteFromMachine] at hExec
  rw [hExec] at hS
  exact hS.2.2.2 tr' out' hRet'

theorem reachesRet_unique_of_execMirConcrete_abort
    {fuel : Nat} {body : CapturedMir} {s₀ : MachineState}
    {tr tr' : List (Event MirEffect)} {out' : MirOutcome}
    (hExec : execMirConcreteFromMachine fuel body s₀ = .aborted tr)
    (hRet' : ReachesRet (mirTree body s₀) tr' out') :
    tr' = tr ∧ out' = .abort := by
  have hS := execMirConcreteFromState_approx_sound fuel body
    (ITree.cofix (stepMirState body)) (approxCoalgebra_cofix (stepMirState body))
    (.running s₀)
  dsimp only [execMirConcreteFromMachine] at hExec
  rw [hExec] at hS
  exact hS.2.2.2 tr' out' hRet'

theorem execMirConcrete_mirCallTree_reachesRet
    {fuel : Nat} {body : CapturedMir} {args : List Value}
    {retVal : Value} {mem' : Memory} {tr : List (Event MirEffect)}
    (hExec : execMirConcrete fuel body args = .returned retVal mem' tr) :
    ReachesRet (mirCallTree body args) tr (.normal (retVal, mem')) :=
  execMirConcrete_reachesRet hExec

theorem execMirConcrete_mirStatefulTreeWithCallees_reachesRet
    {fuel : Nat} {body : CapturedMir} {callees : List CapturedMir}
    {args : List Value} {mem₀ : Memory}
    {retVal : Value} {mem' : Memory} {tr : List (Event MirEffect)}
    (hExec : execMirConcreteWithCallees fuel body callees args mem₀ =
      .returned retVal mem' tr) :
    ReachesRet (mirStatefulTreeWithCallees body args mem₀ callees) tr
      (.normal (retVal, mem')) :=
  execMirConcrete_reachesRet hExec

/-! ## 3. Non-Vacuity & Dual-Polar Witness Combinators -/

/-- Stateless precondition inhabitation (`PreInhabited`). -/
def PreInhabited (pre : List Value → Prop) : Prop :=
  ∃ args : List Value, pre args

/-- Witness `PreInhabited pre` from explicit arguments `args`. -/
theorem preInhabited_of_witness {pre : List Value → Prop}
    (args : List Value) (h_pre : pre args) : PreInhabited pre :=
  ⟨args, h_pre⟩

/-- `PreInhabited` is definitionally equivalent to `NonVacuousPre`. -/
theorem preInhabited_iff_nonVacuousPre (pre : List Value → Prop) :
    PreInhabited pre ↔ NonVacuousPre pre :=
  Iff.rfl

/-- Stateful precondition inhabitation (`StatefulPreInhabited`). -/
def StatefulPreInhabited (pre : List Value → Memory → Prop) : Prop :=
  ∃ args : List Value, ∃ mem : Memory, pre args mem

/-- Witness `StatefulPreInhabited pre` from explicit `(args, mem)`. -/
theorem statefulPreInhabited_of_witness {pre : List Value → Memory → Prop}
    (args : List Value) (mem : Memory) (h_pre : pre args mem) :
    StatefulPreInhabited pre :=
  ⟨args, mem, h_pre⟩

/-- `StatefulPreInhabited` is definitionally equivalent to
`NonVacuousStatefulPre`. -/
theorem statefulPreInhabited_iff_nonVacuousStatefulPre
    (pre : List Value → Memory → Prop) :
    StatefulPreInhabited pre ↔ NonVacuousStatefulPre pre :=
  Iff.rfl

/-- Structural indexed-list universal quantifier over `CrateItemEntry` via
`@List.rec` (zero `._unsafe_rec`, no arithmetic index rewrites). -/
noncomputable def AllItemsAt (P : Nat → CrateItemEntry → Prop)
    (items : List CrateItemEntry) : Prop :=
  @List.rec CrateItemEntry (fun _ => (Nat → CrateItemEntry → Prop) → Prop)
    (fun _ => True)
    (fun item _ rest Q => Q 0 item ∧ rest (fun i x => Q (i + 1) x))
    items P

/-- Bridge `AllItemsAt` to indexed `Trusted.Sequence.get?` lookup. -/
theorem forall_get?_of_allItemsAt :
    ∀ (items : List CrateItemEntry) (P : Nat → CrateItemEntry → Prop)
      (idx : Nat) (item : CrateItemEntry),
      AllItemsAt P items →
      Trusted.Sequence.get? items idx = some item →
      P idx item
  | [], _, _, _, _, hGet => by cases hGet
  | _ :: _, _, 0, _, hAll, hGet => by
    injection hGet with hEq
    subst hEq
    exact hAll.1
  | _ :: rest, P, idx + 1, item, hAll, hGet =>
    forall_get?_of_allItemsAt rest (fun i x => P (i + 1) x) idx item hAll.2 hGet

/-- Structural indexed-list universal quantifier over `CapturedMir` bodies via
`@List.rec` (zero `._unsafe_rec`). -/
noncomputable def AllBodiesAt (P : Nat → CapturedMir → Prop)
    (bodies : List CapturedMir) : Prop :=
  @List.rec CapturedMir (fun _ => (Nat → CapturedMir → Prop) → Prop)
    (fun _ => True)
    (fun b _ rest Q => Q 0 b ∧ rest (fun i x => Q (i + 1) x))
    bodies P

/-- Bridge `AllBodiesAt` to indexed `Trusted.Sequence.get?` lookup. -/
theorem forall_get?_of_allBodiesAt :
    ∀ (bodies : List CapturedMir) (P : Nat → CapturedMir → Prop)
      (idx : Nat) (body : CapturedMir),
      AllBodiesAt P bodies →
      Trusted.Sequence.get? bodies idx = some body →
      P idx body
  | [], _, _, _, _, hGet => by cases hGet
  | _ :: _, _, 0, _, hAll, hGet => by
    injection hGet with hEq
    subst hEq
    exact hAll.1
  | _ :: rest, P, idx + 1, body, hAll, hGet =>
    forall_get?_of_allBodiesAt rest (fun i x => P (i + 1) x) idx body hAll.2 hGet

/-- Crate-level precondition non-vacuity across all items of `c : CrateClaim`. -/
noncomputable def CratePreInhabited (itemPreOk : CrateItemEntry → Prop)
    (c : CrateClaim) : Prop :=
  c.items ≠ [] ∧ AllItemsAt (fun _ item => itemPreOk item) c.items

/-- Root-frame memory admissibility: prevents smuggling a foreign `activeCallee`,
suspended `callStack`, or unclosed `activeProtectors` into a root `CapturedMir`
entry state. -/
def RootEntryMemory (mem : Memory) : Prop :=
  mem.activeCallee = none ∧ mem.callStack = [] ∧ mem.activeProtectors = []

/-- `Coins`-style positive concrete specification instantiation witness:
concrete structurally valid `(args, mem₀)` satisfies `pre` (with clean root
frame and type-valid arguments), real `V2026_06_01` execution reaches normal
return `(retVal, mem₁)` along `trace`, and `post` accepts
`(args, mem₀, retVal, mem₁)`. -/
structure ConcreteAdmitWitness
    (body : CapturedMir) (callees : List CapturedMir)
    (pre : List Value → Memory → Prop)
    (post : List Value → Memory → Value → Memory → Prop) : Type where
  fuel : Nat
  args : List Value
  mem₀ : Memory
  retVal : Value
  mem₁ : Memory
  trace : List (Event MirEffect)
  h_wf : body.wellFormed = true
  h_arity : Trusted.Sequence.length args = body.argCount
  h_args_ty : argsMatchCalleeParamTys body args
  h_root : RootEntryMemory mem₀
  h_pre : pre args mem₀
  h_exec : execMirConcreteWithCallees fuel body callees args mem₀ =
    .returned retVal mem₁ trace
  h_post : post args mem₀ retVal mem₁

/-- Construct a `ConcreteAdmitWitness` from a stateless `Claim`-style execution. -/
def ConcreteAdmitWitness.ofStateless
    {body : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Prop} {post : List Value → Value → Prop}
    (fuel : Nat) (args : List Value)
    (retVal : Value) (mem₁ : Memory) (trace : List (Event MirEffect))
    (h_wf : body.wellFormed = true)
    (h_arity : Trusted.Sequence.length args = body.argCount)
    (h_args_ty : argsMatchCalleeParamTys body args)
    (h_pre : pre args)
    (h_exec : execMirConcreteStatelessWithCallees fuel body callees args =
      .returned retVal mem₁ trace)
    (h_post : post args retVal) :
    ConcreteAdmitWitness body callees
      (fun a _ => pre a) (fun a _ r _ => post a r) where
  fuel := fuel
  args := args
  mem₀ := initMemoryOfBody body
  retVal := retVal
  mem₁ := mem₁
  trace := trace
  h_wf := h_wf
  h_arity := h_arity
  h_args_ty := h_args_ty
  h_root := ⟨rfl, rfl, rfl⟩
  h_pre := h_pre
  h_exec := (execMirConcreteStatelessWithCallees_eq_withCallees fuel body callees args).symm.trans h_exec
  h_post := h_post

/-- Weaken the postcondition of an existing `ConcreteAdmitWitness`. -/
def ConcreteAdmitWitness.weakenPost
    {body : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post₁ post₂ : List Value → Memory → Value → Memory → Prop}
    (w : ConcreteAdmitWitness body callees pre post₁)
    (hImp : ∀ a m r m', pre a m → post₁ a m r m' → post₂ a m r m') :
    ConcreteAdmitWitness body callees pre post₂ where
  fuel := w.fuel
  args := w.args
  mem₀ := w.mem₀
  retVal := w.retVal
  mem₁ := w.mem₁
  trace := w.trace
  h_wf := w.h_wf
  h_arity := w.h_arity
  h_args_ty := w.h_args_ty
  h_root := w.h_root
  h_pre := w.h_pre
  h_exec := w.h_exec
  h_post := hImp w.args w.mem₀ w.retVal w.mem₁ w.h_pre w.h_post

/-- Ambient-state perturbation witness (`veil#226`): holding valid `(args, mem₀)`
and return value `retVal` fixed, `post` accepts `mem₁` and rejects corrupted
ambient memory `mem₁' ≠ mem₁`. -/
structure AmbientFrameRefuteWitness
    (pre : List Value → Memory → Prop)
    (post : List Value → Memory → Value → Memory → Prop) : Type where
  args : List Value
  mem₀ : Memory
  retVal : Value
  mem₁ : Memory
  mem₁' : Memory
  h_pre : pre args mem₀
  h_ok : post args mem₀ retVal mem₁
  h_mem_ne : mem₁' ≠ mem₁
  h_bad : ¬ post args mem₀ retVal mem₁'

/-- Build an `AmbientFrameRefuteWitness` directly from a clean baseline
`ConcreteAdmitWitness` and an ambient-corrupting mutant returning the exact same
`retVal` with violating post-memory `mem₁'`. -/
def AmbientFrameRefuteWitness.ofMutantBodies
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (wGood : ConcreteAdmitWitness bodyGood callees pre post)
    {fuelMut : Nat} {mem₁' : Memory} {trMut : List (Event MirEffect)}
    (_hExecMut : execMirConcreteWithCallees fuelMut bodyMut callees wGood.args wGood.mem₀ =
      .returned wGood.retVal mem₁' trMut)
    (hBad : ¬ post wGood.args wGood.mem₀ wGood.retVal mem₁') :
    AmbientFrameRefuteWitness pre post where
  args := wGood.args
  mem₀ := wGood.mem₀
  retVal := wGood.retVal
  mem₁ := wGood.mem₁
  mem₁' := mem₁'
  h_pre := wGood.h_pre
  h_ok := wGood.h_post
  h_mem_ne := fun hEq => hBad (hEq ▸ wGood.h_post)
  h_bad := hBad

/-- `BMC-Agent`-style negative concrete counterexample witness against a locked
contract `(pre, post)` over a mutated/faulty `V2026_06_01` body or an ambient
memory perturbation. -/
inductive ConcreteRefuteWitness
    (bodyMut : CapturedMir) (callees : List CapturedMir)
    (pre : List Value → Memory → Prop)
    (post : List Value → Memory → Value → Memory → Prop) : Type where
  /-- Mutant concretely returns `(retVal', mem₁')` violating `post`. -/
  | execReturn
      (fuel : Nat) (args : List Value) (mem₀ : Memory)
      (retVal' : Value) (mem₁' : Memory) (trace : List (Event MirEffect))
      (h_wf : bodyMut.wellFormed = true)
      (h_arity : Trusted.Sequence.length args = bodyMut.argCount)
      (h_args_ty : argsMatchCalleeParamTys bodyMut args)
      (h_root : RootEntryMemory mem₀)
      (h_pre : pre args mem₀)
      (h_exec : execMirConcreteWithCallees fuel bodyMut callees args mem₀ =
        .returned retVal' mem₁' trace)
      (h_bad : ¬ post args mem₀ retVal' mem₁')
  /-- Mutant concretely hits an operational fault (`FailureKind.ub` / `.unsupported`). -/
  | execFault
      (fuel : Nat) (args : List Value) (mem₀ : Memory)
      (fk : FailureKind) (trace : List (Event MirEffect))
      (h_wf : bodyMut.wellFormed = true)
      (h_arity : Trusted.Sequence.length args = bodyMut.argCount)
      (h_args_ty : argsMatchCalleeParamTys bodyMut args)
      (h_root : RootEntryMemory mem₀)
      (h_pre : pre args mem₀)
      (h_exec : execMirConcreteWithCallees fuel bodyMut callees args mem₀ =
        .faulted fk trace)
  /-- Mutant concretely panics (violating total contracts and `noUnwind = true`). -/
  | execPanic
      (fuel : Nat) (args : List Value) (mem₀ : Memory)
      (trace : List (Event MirEffect))
      (h_wf : bodyMut.wellFormed = true)
      (h_arity : Trusted.Sequence.length args = bodyMut.argCount)
      (h_args_ty : argsMatchCalleeParamTys bodyMut args)
      (h_root : RootEntryMemory mem₀)
      (h_pre : pre args mem₀)
      (h_exec : execMirConcreteWithCallees fuel bodyMut callees args mem₀ =
        .panicked trace)
  /-- Mutant concretely aborts (violating total contracts and `noAbort = true`). -/
  | execAbort
      (fuel : Nat) (args : List Value) (mem₀ : Memory)
      (trace : List (Event MirEffect))
      (h_wf : bodyMut.wellFormed = true)
      (h_arity : Trusted.Sequence.length args = bodyMut.argCount)
      (h_args_ty : argsMatchCalleeParamTys bodyMut args)
      (h_root : RootEntryMemory mem₀)
      (h_pre : pre args mem₀)
      (h_exec : execMirConcreteWithCallees fuel bodyMut callees args mem₀ =
        .aborted trace)
  /-- Ambient-state perturbation witness holding `retVal` fixed. -/
  | ambientFrame (w : AmbientFrameRefuteWitness pre post)

/-- Dual-polar specification adequacy bundle pairing a positive `Coins` baseline
witness (`admitWitness`) with a negative `BMC-Agent` mutant/perturbation witness
(`refuteWitness`) against the exact same locked `(pre, post)`. -/
structure DualPolarWitness
    (bodyGood bodyMut : CapturedMir) (callees : List CapturedMir)
    (pre : List Value → Memory → Prop)
    (post : List Value → Memory → Value → Memory → Prop) : Type where
  admitWitness : ConcreteAdmitWitness bodyGood callees pre post
  refuteWitness : ConcreteRefuteWitness bodyMut callees pre post

/-! ## 4. Claim & `VerificationResult` Refutation Combinators -/

/-! ### 4a. Stateless `Claim` & Stateful `StatefulClaim` Refuters (`mirTreeQuotAllowed`) -/

/-- Refute stateless `c : Claim` when concrete execution returns a violating value. -/
theorem refute_claim_of_execReturn {c : Claim} {fuel : Nat}
    {args : List Value} {retVal : Value} {mem' : Memory}
    {tr : List (Event MirEffect)}
    (hPre : c.pre args)
    (hExec : execMirConcreteStatelessWithCallees fuel c.body c.callees args =
      .returned retVal mem' tr)
    (hBad : ¬ c.post args retVal) :
    ¬ c.holds := by
  intro hHolds
  rcases hHolds args hPre with ⟨_, hSub⟩
  have hRet : ReachesRet (mirCallTreeWithCallees c.body args c.callees)
      tr (.normal (retVal, mem')) :=
    execMirConcrete_reachesRet hExec
  exact hBad (hSub (tr, .normal (retVal, mem')) hRet hPre retVal mem' rfl)

/-- Refute stateless `c : Claim` when concrete execution hits a fault. -/
theorem refute_claim_of_execFault {c : Claim} {fuel : Nat}
    {args : List Value} {fk : FailureKind} {tr : List (Event MirEffect)}
    (hPre : c.pre args)
    (hExec : execMirConcreteStatelessWithCallees fuel c.body c.callees args =
      .faulted fk tr) :
    ¬ c.holds := by
  intro hHolds
  rcases hHolds args hPre with ⟨hSafe, _⟩
  exact execMirConcrete_not_treeSafe hExec hSafe

/-- Refute `c : StatefulClaim` when concrete execution returns a violating
`(retVal, mem')`. -/
theorem refute_statefulClaim_of_execReturn {c : StatefulClaim} {fuel : Nat}
    {args : List Value} {mem₀ : Memory} {retVal : Value} {mem' : Memory}
    {tr : List (Event MirEffect)}
    (hPre : c.pre args mem₀)
    (hExec : execMirConcreteWithCallees fuel c.body c.callees args mem₀ =
      .returned retVal mem' tr)
    (hBad : ¬ c.post args mem₀ retVal mem') :
    ¬ c.holds := by
  intro hHolds
  rcases hHolds args mem₀ hPre with ⟨_, hSub⟩
  have hRet : ReachesRet (mirStatefulTreeWithCallees c.body args mem₀ c.callees)
      tr (.normal (retVal, mem')) :=
    execMirConcrete_reachesRet hExec
  exact hBad (hSub (tr, .normal (retVal, mem')) hRet hPre retVal mem' rfl)

/-- Refute `c : StatefulClaim` when concrete execution hits a fault. -/
theorem refute_statefulClaim_of_execFault {c : StatefulClaim} {fuel : Nat}
    {args : List Value} {mem₀ : Memory} {fk : FailureKind}
    {tr : List (Event MirEffect)}
    (hPre : c.pre args mem₀)
    (hExec : execMirConcreteWithCallees fuel c.body c.callees args mem₀ =
      .faulted fk tr) :
    ¬ c.holds := by
  intro hHolds
  rcases hHolds args mem₀ hPre with ⟨hSafe, _⟩
  exact execMirConcrete_not_treeSafe hExec hSafe

/-- Refute `VerificationResult c` from `¬ c.holds`. -/
theorem refute_verificationResult_of_not_holds {c : Claim} (hNot : ¬ c.holds) :
    ¬ VerificationResult c :=
  fun hVer => hNot hVer.proof

/-- Refute `StatefulVerificationResult c` from `¬ c.holds`. -/
theorem refute_statefulVerificationResult_of_not_holds {c : StatefulClaim}
    (hNot : ¬ c.holds) :
    ¬ StatefulVerificationResult c :=
  fun hVer => hNot hVer.proof

/-- Refute `ModularVerificationResult c` from `¬ c.holds`. -/
theorem refute_modularVerificationResult_of_not_holds {c : ModularClaim}
    (hNot : ¬ c.holds) :
    ¬ ModularVerificationResult c :=
  fun hVer => hNot hVer.proof

theorem interp_reachesRet_of_tauStar_ret
    {E₁ E₂ : Effect.{u}} {R : Type u} [FaultEffect E₂]
    (h : (i : E₁.I) → ITree E₂ (E₁.O i))
    {t u : ITree E₁ R} {r : R}
    (hTau : TauStar t u) (hObs : u.observe = .ret r) :
    ReachesRet (ITree.interp h t) [] r := by
  induction hTau with
  | refl t₀ =>
    have hC := approxCoalgebra_cofix (ITree.interpStep h) (.inl t₀)
    dsimp only [ITree.interpStep] at hC
    rw [hObs] at hC
    exact ⟨ITree.interp h t₀, Reaches.refl _, hC⟩
  | @step t₀ _ _ hT _ ih =>
    have hC := approxCoalgebra_cofix (ITree.interpStep (R := R) h) (.inl t₀)
    dsimp only [ITree.interpStep] at hC
    rw [hT] at hC
    rcases hC with ⟨t', hObsI, hEq⟩
    have hSub : ReachesRet t' [] r :=
      reachesRet_of_approxEq hEq.symm (ih hObs)
    rcases hSub with ⟨w, hR, hW⟩
    exact ⟨w, Reaches.tau hObsI hR, hW⟩

private theorem tauStar_of_reaches_nil
    {E : Effect.{u}} {R : Type u} [FaultEffect E]
    {t u : ITree E R} {tr : List (Event E)}
    (hR : Reaches t tr u) (hNil : tr = []) : TauStar t u := by
  induction hR with
  | refl t₀ => exact TauStar.refl t₀
  | tau hObs _ ih => exact TauStar.step hObs (ih hNil)
  | vis _ _ _ _ _ => cases hNil

/-- Refute `c : ModularClaim` when `c.envAssumed` is inhabited and a silent
concrete execution (`tr = []`) returns a violating `(retVal, mem')`. -/
theorem refute_modularClaim_of_silentExecReturn {c : ModularClaim} {fuel : Nat}
    {args : List Value} {mem₀ : Memory} {retVal : Value} {mem' : Memory}
    (hEnv : ModularClaimEnvSatisfiable c)
    (hPre : c.pre args mem₀)
    (hExec : execMirConcreteWithCallees fuel c.body c.callees args mem₀ =
      .returned retVal mem' [])
    (hBad : ¬ c.post args mem₀ retVal mem') :
    ¬ c.holds := by
  intro hHolds
  rcases hEnv with ⟨h, hAssumed⟩
  rcases hHolds h hAssumed args mem₀ hPre with ⟨_, hSub⟩
  rcases execMirConcrete_reachesRet hExec with ⟨u, hR, hObs⟩
  have hTau : TauStar (mirStatefulTreeWithCallees c.body args mem₀ c.callees) u :=
    tauStar_of_reaches_nil hR rfl
  have hRetClosed :
      ReachesRet (mirHandledTreeWithCallees c.body args mem₀ c.callees h)
        [] (.normal (retVal, mem')) :=
    interp_reachesRet_of_tauStar_ret (handleMirExternalCalls h) hTau hObs
  exact hBad (hSub ([], .normal (retVal, mem')) hRetClosed hPre retVal mem' rfl)

/-! ### 4b. `TotalClaim` Refuters (`totalClaimClassicalAllowed`) -/

/-- Refute `c : TotalClaim` when concrete execution returns a violating
`(retVal, mem')`. -/
theorem refute_totalClaim_of_execReturn {c : TotalClaim} {fuel : Nat}
    {args : List Value} {mem₀ : Memory} {retVal : Value} {mem' : Memory}
    {tr : List (Event MirEffect)}
    (hPre : c.pre args mem₀)
    (hExec : execMirConcreteWithCallees fuel c.body c.callees args mem₀ =
      .returned retVal mem' tr)
    (hBad : ¬ c.post args mem₀ retVal mem') :
    ¬ c.holds := by
  intro hHolds
  have hRet : ReachesRet (mirStatefulTreeWithCallees c.body args mem₀ c.callees)
      tr (.normal (retVal, mem')) :=
    execMirConcrete_reachesRet hExec
  rcases (hHolds args mem₀ hPre).2.2.2 tr (.normal (retVal, mem')) hRet with
    ⟨v, m, hEq, hPost⟩
  injection hEq with hPair
  injection hPair with hV hM
  subst hV
  subst hM
  exact hBad hPost

/-- Refute `c : TotalClaim` when concrete execution hits an operational fault. -/
theorem refute_totalClaim_of_execFault {c : TotalClaim} {fuel : Nat}
    {args : List Value} {mem₀ : Memory} {fk : FailureKind}
    {tr : List (Event MirEffect)}
    (hPre : c.pre args mem₀)
    (hExec : execMirConcreteWithCallees fuel c.body c.callees args mem₀ =
      .faulted fk tr) :
    ¬ c.holds := by
  intro hHolds
  exact execMirConcrete_not_treeSafe hExec (hHolds args mem₀ hPre).1

/-- Refute `c : TotalClaim` when concrete execution panics. -/
theorem refute_totalClaim_of_execPanic {c : TotalClaim} {fuel : Nat}
    {args : List Value} {mem₀ : Memory} {tr : List (Event MirEffect)}
    (hPre : c.pre args mem₀)
    (hExec : execMirConcreteWithCallees fuel c.body c.callees args mem₀ =
      .panicked tr) :
    ¬ c.holds := by
  intro hHolds
  have hPanic : ReachesRet (mirStatefulTreeWithCallees c.body args mem₀ c.callees)
      tr .panic :=
    execMirConcrete_reachesPanic hExec
  rcases (hHolds args mem₀ hPre).2.2.2 tr .panic hPanic with ⟨_, _, hEq, _⟩
  cases hEq

/-- Refute `c : TotalClaim` when concrete execution aborts. -/
theorem refute_totalClaim_of_execAbort {c : TotalClaim} {fuel : Nat}
    {args : List Value} {mem₀ : Memory} {tr : List (Event MirEffect)}
    (hPre : c.pre args mem₀)
    (hExec : execMirConcreteWithCallees fuel c.body c.callees args mem₀ =
      .aborted tr) :
    ¬ c.holds := by
  intro hHolds
  have hAbort : ReachesRet (mirStatefulTreeWithCallees c.body args mem₀ c.callees)
      tr .abort :=
    execMirConcrete_reachesAbort hExec
  rcases (hHolds args mem₀ hPre).2.2.2 tr .abort hAbort with ⟨_, _, hEq, _⟩
  cases hEq

/-- Refute `TotalVerificationResult c` from `¬ c.holds`. -/
theorem refute_totalVerificationResult_of_not_holds {c : TotalClaim}
    (hNot : ¬ c.holds) :
    ¬ TotalVerificationResult c :=
  fun hVer => hNot hVer.proof

/-! ### 4c. Pure `CrateClaim` Refuters (`[]` Axioms) -/

/-- Refute `AllCrateItemsHold (item :: rest)` from the head entry. -/
theorem refute_allCrateItemsHold_head {item : CrateItemEntry}
    {rest : List CrateItemEntry} (hHead : ¬ item.certificate) :
    ¬ AllCrateItemsHold (item :: rest) :=
  fun h => hHead h.1

/-- Lift refutation of `AllCrateItemsHold rest` to `item :: rest`. -/
theorem refute_allCrateItemsHold_tail {item : CrateItemEntry}
    {rest : List CrateItemEntry} (hTail : ¬ AllCrateItemsHold rest) :
    ¬ AllCrateItemsHold (item :: rest) :=
  fun h => hTail h.2

/-- Refute `AllCrateItemsHold items` from any indexed entry whose certificate is
false. -/
theorem refute_allCrateItemsHold_of_get? :
    ∀ {items : List CrateItemEntry} {idx : Nat} {item : CrateItemEntry},
      Trusted.Sequence.get? items idx = some item →
      ¬ item.certificate →
      ¬ AllCrateItemsHold items
  | [], _, _, hGet, _ => by cases hGet
  | _ :: _, 0, _, hGet, hNot => by
    injection hGet with hEq
    subst hEq
    exact refute_allCrateItemsHold_head hNot
  | _ :: _, _ + 1, _, hGet, hNot =>
    refute_allCrateItemsHold_tail (refute_allCrateItemsHold_of_get? hGet hNot)

/-- Refute `c : CrateClaim` from an indexed item whose certificate fails. -/
theorem refute_crateClaim_of_not_item {c : CrateClaim} {idx : Nat}
    {item : CrateItemEntry}
    (hGet : Trusted.Sequence.get? c.items idx = some item)
    (hNot : ¬ item.certificate) :
    ¬ c.holds :=
  fun hHolds => refute_allCrateItemsHold_of_get? hGet hNot hHolds.2

/-- Refute `c : CrateClaim` when `c.items` is empty. -/
theorem refute_crateClaim_of_empty {c : CrateClaim} (hEmpty : c.items = []) :
    ¬ c.holds :=
  fun hHolds => hHolds.1 hEmpty

/-- Refute `CrateVerificationResult c` from `¬ c.holds`. -/
theorem refute_crateVerificationResult_of_not_holds {c : CrateClaim}
    (hNot : ¬ c.holds) :
    ¬ CrateVerificationResult c :=
  fun hVer => hNot hVer.proof

/-! ## 5. `V2026_06_01` Concrete `ExecutionModel` & `AssuranceConservation` Bridges -/

/-- Multi-body concrete `V2026_06_01` program carrier for
`v2026ConcreteExecModel`. -/
structure ConcreteMirProgram : Type where
  bodies : List CapturedMir
  callees : List CapturedMir := []
  entryIdx : Nat := 0
  isPartial : Bool := false

/-- Check that every body in `bs` satisfies `CapturedMir.wellFormed` via
`List.foldr` (zero `._unsafe_rec`). -/
def allBodiesWellFormed (bs : List CapturedMir) : Bool :=
  bs.foldr (fun b rest => b.wellFormed && rest) true

/-- Check whether `target` equals any `defPath` in `bs` via `List.foldr`. -/
def hasDefPath (target : String) (bs : List CapturedMir) : Bool :=
  bs.foldr (fun b rest => stringEq b.defPath target || rest) false

/-- Check whether `target` equals any string in `xs` via `List.foldr`. -/
def hasString (target : String) (xs : List String) : Bool :=
  xs.foldr (fun s rest => stringEq s target || rest) false

/-- Check pairwise-distinct non-empty `defPath`s across `bs` via `List.foldl`
(zero `._unsafe_rec`). -/
def uniqueBodyPaths (bs : List CapturedMir) : Bool :=
  (bs.foldl
    (fun (st : Bool × List String) (b : CapturedMir) =>
      let ok := st.1 && !(stringEq b.defPath "") && !(hasString b.defPath st.2)
      (ok, b.defPath :: st.2))
    (true, [])).1

/-- Honest, unbridged `Anneal.Hybrid.ExecutionModel` backed directly by
`execMirConcreteWithCallees` (`Trusted.Rustc.V2026_06_01.MirSemantics.stepMirState`),
with zero TCB changes, zero `Quot.sound`, and zero `Classical.choice`. -/
def v2026ConcreteExecModel :
    ExecutionModel ConcreteMirProgram CapturedMir Nat
      (List Value × Memory) Value Memory where
  profileId := "v2026_06_01_concrete_mir"
  oracleGrade := .unbridged "v2026_06_01_concrete_mir"
  programAdmitted prog :=
    match prog.bodies with
    | [] => false
    | _ :: _ => allBodiesWellFormed prog.bodies
  bodyAdmitted _ body := body.wellFormed
  isPartialScope prog := prog.isPartial
  bodyAt prog idx := Trusted.Sequence.get? prog.bodies idx
  uniqueIdentities prog := uniqueBodyPaths prog.bodies
  bodyIdentity body := body.defPath
  bodyIsUnsafe _ := false
  bodyIsExternal _ := false
  bodyMatchesSig body argCount := Nat.beq body.argCount argCount
  modelGaps := [.unbridgedSemantics "v2026_06_01_concrete_mir"]
  requiredGaps _ := []
  claimShapeGaps _ := []
  entryDom body q :=
    body.wellFormed = true ∧
    Trusted.Sequence.length q.1 = body.argCount ∧
    argsMatchCalleeParamTys body q.1 ∧
    RootEntryMemory q.2
  returnValid _ retVal _ := valueContainsUninit retVal = false
  memValid _ := True
  execForBody prog defId := { prog with entryIdx := defId }
  wellFormed prog q :=
    match Trusted.Sequence.get? prog.bodies prog.entryIdx with
    | none => False
    | some body =>
      ¬ ∃ fuel fk tr,
          execMirConcreteWithCallees fuel body prog.callees q.1 q.2 = .faulted fk tr
  produces prog q out :=
    match Trusted.Sequence.get? prog.bodies prog.entryIdx with
    | none => False
    | some body =>
      match out with
      | .returned r m =>
        ∃ fuel tr,
          execMirConcreteWithCallees fuel body prog.callees q.1 q.2 = .returned r m tr
      | .unwound m =>
        m = q.2 ∧
        ∃ fuel tr,
          execMirConcreteWithCallees fuel body prog.callees q.1 q.2 = .panicked tr
      | .aborted m =>
        m = q.2 ∧
        ∃ fuel tr,
          execMirConcreteWithCallees fuel body prog.callees q.1 q.2 = .aborted tr
  diverges prog q :=
    match Trusted.Sequence.get? prog.bodies prog.entryIdx with
    | none => False
    | some body =>
      ∀ fuel, execMirConcreteWithCallees fuel body prog.callees q.1 q.2 = .outOfFuel
  faultsUB prog q :=
    match Trusted.Sequence.get? prog.bodies prog.entryIdx with
    | none => True
    | some body =>
      ∃ fuel fk tr,
        execMirConcreteWithCallees fuel body prog.callees q.1 q.2 = .faulted fk tr

/-- Concrete `.faulted` execution establishes `BodyRefutesUB` on
`v2026ConcreteExecModel`. -/
theorem bodyRefutesUB_of_execFault
    {prog : ConcreteMirProgram} {defId : Nat} {gaps : List DisclosedGap}
    {body : CapturedMir} {r : RefutationEntry Nat (List Value × Memory)}
    {fuel : Nat} {args : List Value} {mem₀ : Memory}
    {fk : FailureKind} {tr : List (Event MirEffect)}
    (hGet : Trusted.Sequence.get? prog.bodies defId = some body)
    (hId : body.defPath = r.identity)
    (hSig : Nat.beq body.argCount r.sig = true)
    (hWf : body.wellFormed = true)
    (hArity : Trusted.Sequence.length args = body.argCount)
    (hArgsTy : argsMatchCalleeParamTys body args)
    (hRoot : RootEntryMemory mem₀)
    (hWitnessPre : r.witnessPre (args, mem₀))
    (hExec : execMirConcreteWithCallees fuel body prog.callees args mem₀ =
      .faulted fk tr) :
    BodyRefutesUB v2026ConcreteExecModel prog defId gaps body r := by
  refine ⟨rfl, hId, hSig, (fun _ hg => by cases hg), (args, mem₀),
    ⟨hWf, hArity, hArgsTy, hRoot⟩,
    (fun hU => Bool.noConfusion hU), hWitnessPre, ?_⟩
  dsimp only [v2026ConcreteExecModel]
  rw [hGet]
  exact ⟨fuel, fk, tr, hExec⟩

/-- Concrete violating return refutes `BodySatisfiesEntry` on
`v2026ConcreteExecModel`. -/
theorem refute_bodySatisfiesEntry_of_execReturn
    {prog : ConcreteMirProgram} {defId : Nat} {gaps : List DisclosedGap}
    {body : CapturedMir}
    {e : VerifiedEntry Nat (List Value × Memory) Value Memory}
    {fuel : Nat} {args : List Value} {mem₀ : Memory}
    {retVal' : Value} {mem₁' : Memory} {tr : List (Event MirEffect)}
    (hGet : Trusted.Sequence.get? prog.bodies defId = some body)
    (hWf : body.wellFormed = true)
    (hArity : Trusted.Sequence.length args = body.argCount)
    (hArgsTy : argsMatchCalleeParamTys body args)
    (hRoot : RootEntryMemory mem₀)
    (hBehPre : e.contract.behaviorPre (args, mem₀))
    (hExec : execMirConcreteWithCallees fuel body prog.callees args mem₀ =
      .returned retVal' mem₁' tr)
    (hBad : ¬ e.contract.postReturn (args, mem₀) retVal' mem₁') :
    ¬ BodySatisfiesEntry v2026ConcreteExecModel prog defId gaps body e := by
  intro hSat
  have hEffPre : e.contract.effectiveBehaviorPre false (args, mem₀) :=
    ⟨fun h => Bool.noConfusion h, hBehPre⟩
  have hProd :
      v2026ConcreteExecModel.produces
        (v2026ConcreteExecModel.execForBody prog defId)
        (args, mem₀) (.returned retVal' mem₁') := by
    dsimp only [v2026ConcreteExecModel]
    rw [hGet]
    exact ⟨fuel, tr, hExec⟩
  exact hBad ((hSat.2.2.2.2.2.1 (args, mem₀) ⟨hWf, hArity, hArgsTy, hRoot⟩ hEffPre).2.1
    retVal' mem₁' hProd).2

/-- Concrete `.faulted` execution refutes `BodySatisfiesEntry` on
`v2026ConcreteExecModel`. -/
theorem refute_bodySatisfiesEntry_of_execFault
    {prog : ConcreteMirProgram} {defId : Nat} {gaps : List DisclosedGap}
    {body : CapturedMir}
    {e : VerifiedEntry Nat (List Value × Memory) Value Memory}
    {fuel : Nat} {args : List Value} {mem₀ : Memory}
    {fk : FailureKind} {tr : List (Event MirEffect)}
    (hGet : Trusted.Sequence.get? prog.bodies defId = some body)
    (hWf : body.wellFormed = true)
    (hArity : Trusted.Sequence.length args = body.argCount)
    (hArgsTy : argsMatchCalleeParamTys body args)
    (hRoot : RootEntryMemory mem₀)
    (hExec : execMirConcreteWithCallees fuel body prog.callees args mem₀ =
      .faulted fk tr) :
    ¬ BodySatisfiesEntry v2026ConcreteExecModel prog defId gaps body e := by
  intro hSat
  have hSafe :
      v2026ConcreteExecModel.wellFormed
        (v2026ConcreteExecModel.execForBody prog defId) (args, mem₀) :=
    hSat.2.2.2.2.1 (args, mem₀) ⟨hWf, hArity, hArgsTy, hRoot⟩ (fun h => Bool.noConfusion h)
  dsimp only [v2026ConcreteExecModel] at hSafe
  rw [hGet] at hSafe
  exact hSafe ⟨fuel, fk, tr, hExec⟩

/-- Concrete `.panicked` execution refutes `BodySatisfiesEntry` when
`e.contract.effects.noUnwind = true`. -/
theorem refute_bodySatisfiesEntry_of_execPanic
    {prog : ConcreteMirProgram} {defId : Nat} {gaps : List DisclosedGap}
    {body : CapturedMir}
    {e : VerifiedEntry Nat (List Value × Memory) Value Memory}
    {fuel : Nat} {args : List Value} {mem₀ : Memory}
    {tr : List (Event MirEffect)}
    (hGet : Trusted.Sequence.get? prog.bodies defId = some body)
    (hWf : body.wellFormed = true)
    (hArity : Trusted.Sequence.length args = body.argCount)
    (hArgsTy : argsMatchCalleeParamTys body args)
    (hRoot : RootEntryMemory mem₀)
    (hBehPre : e.contract.behaviorPre (args, mem₀))
    (hNoUnwind : e.contract.effects.noUnwind = true)
    (hExec : execMirConcreteWithCallees fuel body prog.callees args mem₀ =
      .panicked tr) :
    ¬ BodySatisfiesEntry v2026ConcreteExecModel prog defId gaps body e := by
  intro hSat
  have hEffPre : e.contract.effectiveBehaviorPre false (args, mem₀) :=
    ⟨fun h => Bool.noConfusion h, hBehPre⟩
  have hProd :
      v2026ConcreteExecModel.produces
        (v2026ConcreteExecModel.execForBody prog defId)
        (args, mem₀) (.unwound mem₀) := by
    dsimp only [v2026ConcreteExecModel]
    rw [hGet]
    exact ⟨rfl, fuel, tr, hExec⟩
  have hUnw := (hSat.2.2.2.2.2.1 (args, mem₀) ⟨hWf, hArity, hArgsTy, hRoot⟩ hEffPre).2.2.1
    mem₀ hProd
  rw [hNoUnwind] at hUnw
  cases hUnw.2.1

/-- Concrete `.aborted` execution refutes `BodySatisfiesEntry` when
`e.contract.effects.noAbort = true`. -/
theorem refute_bodySatisfiesEntry_of_execAbort
    {prog : ConcreteMirProgram} {defId : Nat} {gaps : List DisclosedGap}
    {body : CapturedMir}
    {e : VerifiedEntry Nat (List Value × Memory) Value Memory}
    {fuel : Nat} {args : List Value} {mem₀ : Memory}
    {tr : List (Event MirEffect)}
    (hGet : Trusted.Sequence.get? prog.bodies defId = some body)
    (hWf : body.wellFormed = true)
    (hArity : Trusted.Sequence.length args = body.argCount)
    (hArgsTy : argsMatchCalleeParamTys body args)
    (hRoot : RootEntryMemory mem₀)
    (hBehPre : e.contract.behaviorPre (args, mem₀))
    (hNoAbort : e.contract.effects.noAbort = true)
    (hExec : execMirConcreteWithCallees fuel body prog.callees args mem₀ =
      .aborted tr) :
    ¬ BodySatisfiesEntry v2026ConcreteExecModel prog defId gaps body e := by
  intro hSat
  have hEffPre : e.contract.effectiveBehaviorPre false (args, mem₀) :=
    ⟨fun h => Bool.noConfusion h, hBehPre⟩
  have hProd :
      v2026ConcreteExecModel.produces
        (v2026ConcreteExecModel.execForBody prog defId)
        (args, mem₀) (.aborted mem₀) := by
    dsimp only [v2026ConcreteExecModel]
    rw [hGet]
    exact ⟨rfl, fuel, tr, hExec⟩
  have hAb := (hSat.2.2.2.2.2.1 (args, mem₀) ⟨hWf, hArity, hArgsTy, hRoot⟩ hEffPre).2.2.2
    mem₀ hProd
  rw [hNoAbort] at hAb
  cases hAb.2.1

/-- Refute a structured `EnvelopeTheorem` on `v2026ConcreteExecModel` whenever
some declared entry `e ∈ entries` cannot be satisfied by any body in `prog`. -/
theorem refute_envelopeTheorem_of_no_bodySatisfiesEntry
    {prog : ConcreteMirProgram}
    {entries : List (VerifiedEntry Nat (List Value × Memory) Value Memory)}
    {stubs : List (AssumedStub Nat (List Value × Memory) Value Memory)}
    {refs : List (RefutationEntry Nat (List Value × Memory))}
    {shapes : List ClaimShape} {gaps : List DisclosedGap}
    {e : VerifiedEntry Nat (List Value × Memory) Value Memory}
    (hMem : e ∈ entries)
    (hAllFail : AllBodiesAt
      (fun idx body =>
        ¬ BodySatisfiesEntry v2026ConcreteExecModel prog idx gaps body e)
      prog.bodies) :
    ¬ EnvelopeTheorem
        (mkEnvelope v2026ConcreteExecModel prog entries stubs refs shapes gaps) := by
  intro hEnv
  rcases hEnv.2.2.2.1 e hMem with ⟨defId, body, hAt, hSat⟩
  exact forall_get?_of_allBodiesAt prog.bodies _ defId body hAllFail hAt hSat

/-- Specialized single-body `EnvelopeTheorem` refutation on
`v2026ConcreteExecModel`. -/
theorem refute_singleBody_envelopeTheorem
    {body : CapturedMir} {callees : List CapturedMir}
    {entries : List (VerifiedEntry Nat (List Value × Memory) Value Memory)}
    {stubs : List (AssumedStub Nat (List Value × Memory) Value Memory)}
    {refs : List (RefutationEntry Nat (List Value × Memory))}
    {shapes : List ClaimShape} {gaps : List DisclosedGap}
    {e : VerifiedEntry Nat (List Value × Memory) Value Memory}
    (hMem : e ∈ entries)
    (hNotSat : ¬ BodySatisfiesEntry v2026ConcreteExecModel
      { bodies := [body], callees := callees } 0 gaps body e) :
    ¬ EnvelopeTheorem
        (mkEnvelope v2026ConcreteExecModel
          { bodies := [body], callees := callees }
          entries stubs refs shapes gaps) :=
  refute_envelopeTheorem_of_no_bodySatisfiesEntry hMem ⟨hNotSat, True.intro⟩

/-! ## 6. Mandatory `SpecRealizability` & `AssuranceConservation` Bridges -/

/-! ### 6a. `no_vacuous_precondition` (and Typed Variants) -/

/-- From a `ConcreteAdmitWitness`, constructively establish
`PreconditionSatisfiable`, `NonVacuousStatefulPre`, and `ContractRealizable`. -/
theorem no_vacuous_precondition
    {body : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (w : ConcreteAdmitWitness body callees pre post) :
    PreconditionSatisfiable (fun p : List Value × Memory => pre p.1 p.2) ∧
    NonVacuousStatefulPre pre ∧
    ContractRealizable
      (fun p : List Value × Memory => pre p.1 p.2)
      (fun (p : List Value × Memory) (q : Value × Memory) =>
        post p.1 p.2 q.1 q.2) :=
  ⟨⟨(w.args, w.mem₀), w.h_pre⟩,
   ⟨w.args, w.mem₀, w.h_pre⟩,
   ⟨(w.args, w.mem₀), w.h_pre, (w.retVal, w.mem₁), w.h_post⟩⟩

/-- Typed `StatefulClaim` non-vacuity and realizability bridge. -/
theorem no_vacuous_precondition_statefulClaim
    {c : StatefulClaim}
    (w : ConcreteAdmitWitness c.body c.callees c.pre c.post) :
    StatefulClaimPreSatisfiable c ∧
    StatefulClaimRealizable c ∧
    NonVacuousStatefulPre c.pre :=
  ⟨⟨(w.args, w.mem₀), w.h_pre⟩,
   ⟨(w.args, w.mem₀), w.h_pre, (w.retVal, w.mem₁), w.h_post⟩,
   ⟨w.args, w.mem₀, w.h_pre⟩⟩

/-- Typed `TotalClaim` non-vacuity and realizability bridge. -/
theorem no_vacuous_precondition_totalClaim
    {c : TotalClaim}
    (w : ConcreteAdmitWitness c.body c.callees c.pre c.post) :
    TotalClaimPreSatisfiable c ∧
    TotalClaimRealizable c ∧
    NonVacuousStatefulPre c.pre :=
  ⟨⟨(w.args, w.mem₀), w.h_pre⟩,
   ⟨(w.args, w.mem₀), w.h_pre, (w.retVal, w.mem₁), w.h_post⟩,
   ⟨w.args, w.mem₀, w.h_pre⟩⟩

/-- Typed `ModularClaim` non-vacuity and realizability bridge. -/
theorem no_vacuous_precondition_modularClaim
    {c : ModularClaim}
    (w : ConcreteAdmitWitness c.body c.callees c.pre c.post)
    (hEnv : ModularClaimEnvSatisfiable c) :
    ModularClaimPreSatisfiable c ∧
    ModularClaimEnvSatisfiable c ∧
    ModularClaimRealizable c ∧
    NonVacuousStatefulPre c.pre :=
  ⟨⟨(w.args, w.mem₀), w.h_pre⟩,
   hEnv,
   ⟨(w.args, w.mem₀), w.h_pre, (w.retVal, w.mem₁), w.h_post⟩,
   ⟨w.args, w.mem₀, w.h_pre⟩⟩

/-- Typed stateless `Claim` non-vacuity and realizability bridge. -/
theorem no_vacuous_precondition_claim
    {c : Claim}
    (w : ConcreteAdmitWitness c.body c.callees
      (fun a _ => c.pre a) (fun a _ r _ => c.post a r)) :
    ClaimPreSatisfiable c ∧
    ClaimRealizable c ∧
    NonVacuousPre c.pre :=
  ⟨⟨w.args, w.h_pre⟩,
   ⟨w.args, w.h_pre, w.retVal, w.h_post⟩,
   ⟨w.args, w.h_pre⟩⟩

/-- Constructive `AssuranceConservation.NonVacuousEntry` bridge on any
`ExecutionModel` admitting `(w.args, w.mem₀)`. -/
theorem no_vacuous_precondition_entry
    {Prog Sig Ret Mem : Type}
    {M : ExecutionModel Prog CapturedMir Sig (List Value × Memory) Ret Mem}
    {body : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (w : ConcreteAdmitWitness body callees pre post)
    (hDom : M.entryDom body (w.args, w.mem₀)) :
    NonVacuousEntry M body (fun q => pre q.1 q.2) :=
  Or.inl ⟨(w.args, w.mem₀), hDom, w.h_pre⟩

/-- Specialized `NonVacuousEntry` on `v2026ConcreteExecModel`, discharging
`entryDom` automatically from `w.h_wf`, `w.h_arity`, `w.h_args_ty`, and `w.h_root`. -/
theorem no_vacuous_precondition_v2026
    {body : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (w : ConcreteAdmitWitness body callees pre post) :
    NonVacuousEntry v2026ConcreteExecModel body (fun q => pre q.1 q.2) :=
  no_vacuous_precondition_entry w ⟨w.h_wf, w.h_arity, w.h_args_ty, w.h_root⟩

/-! ### 6b. `spec_distinguishes_mutant` -/

/-- Pure `[propext]` mutant-discrimination bridge: from a positive
`ConcreteAdmitWitness` on `bodyGood` and a concrete violating mutant return on
`bodyMut` sharing `(wGood.args, wGood.mem₀)`, constructively proves
`MutantKilledBySpec`, `PostconditionDichotomy`, `StatefulClaimDichotomy`,
behavior separation `(retVal', mem₁') ≠ (wGood.retVal, wGood.mem₁)`, and
refutation of `BodySatisfiesEntry` on `v2026ConcreteExecModel`. -/
theorem spec_distinguishes_mutant
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (wGood : ConcreteAdmitWitness bodyGood callees pre post)
    {fuelMut : Nat} {retVal' : Value} {mem₁' : Memory}
    {trMut : List (Event MirEffect)}
    (hWfMut : bodyMut.wellFormed = true)
    (hArityMut : Trusted.Sequence.length wGood.args = bodyMut.argCount)
    (hArgsTyMut : argsMatchCalleeParamTys bodyMut wGood.args)
    (hExecMut : execMirConcreteWithCallees fuelMut bodyMut callees
      wGood.args wGood.mem₀ = .returned retVal' mem₁' trMut)
    (hBad : ¬ post wGood.args wGood.mem₀ retVal' mem₁') :
    MutantKilledBySpec
      (fun p : List Value × Memory => pre p.1 p.2)
      (fun (p : List Value × Memory) (q : Value × Memory) =>
        post p.1 p.2 q.1 q.2)
      (wGood.args, wGood.mem₀) (wGood.retVal, wGood.mem₁) (retVal', mem₁') ∧
    Anneal.SpecRealizability.PostconditionDichotomy
      (fun p : List Value × Memory => pre p.1 p.2)
      (fun (p : List Value × Memory) (q : Value × Memory) =>
        post p.1 p.2 q.1 q.2) ∧
    StatefulClaimDichotomy
      { body := bodyGood, pre := pre, post := post, callees := callees } ∧
    (retVal', mem₁') ≠ (wGood.retVal, wGood.mem₁) ∧
    (∀ (prog : ConcreteMirProgram) (defId : Nat) (gaps : List DisclosedGap)
       (e : VerifiedEntry Nat (List Value × Memory) Value Memory),
      prog.callees = callees →
      Trusted.Sequence.get? prog.bodies defId = some bodyMut →
      (∀ q, pre q.1 q.2 → e.contract.behaviorPre q) →
      (∀ q r m, e.contract.postReturn q r m → post q.1 q.2 r m) →
      ¬ BodySatisfiesEntry v2026ConcreteExecModel prog defId gaps bodyMut e) := by
  have hNe : (retVal', mem₁') ≠ (wGood.retVal, wGood.mem₁) := by
    intro hEq
    injection hEq with hV hM
    subst hV
    subst hM
    exact hBad wGood.h_post
  refine ⟨⟨wGood.h_pre, hNe, wGood.h_post, hBad⟩,
    ⟨(wGood.args, wGood.mem₀), wGood.h_pre,
      ⟨(wGood.retVal, wGood.mem₁), wGood.h_post⟩,
      ⟨(retVal', mem₁'), hBad⟩⟩,
    ⟨(wGood.args, wGood.mem₀), wGood.h_pre,
      ⟨(wGood.retVal, wGood.mem₁), wGood.h_post⟩,
      ⟨(retVal', mem₁'), hBad⟩⟩,
    hNe, ?_⟩
  intro prog defId gaps e hCallees hGet hPreImp hPostImp
  have hExecProg :
      execMirConcreteWithCallees fuelMut bodyMut prog.callees
        wGood.args wGood.mem₀ = .returned retVal' mem₁' trMut := by
    rw [hCallees]
    exact hExecMut
  exact refute_bodySatisfiesEntry_of_execReturn hGet hWfMut hArityMut
    hArgsTyMut wGood.h_root
    (hPreImp (wGood.args, wGood.mem₀) wGood.h_pre) hExecProg
    (fun hEPost => hBad (hPostImp (wGood.args, wGood.mem₀) retVal' mem₁' hEPost))

/-- When the baseline and violating mutant agree on post-memory (`mem₁' = mem₁`),
`spec_distinguishes_mutant` also yields `StatefulClaimReturnDichotomy` and
strict return-value separation `retVal' ≠ wGood.retVal`. -/
theorem spec_distinguishes_mutant_returnDichotomy
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (wGood : ConcreteAdmitWitness bodyGood callees pre post)
    {fuelMut : Nat} {retVal' : Value} {trMut : List (Event MirEffect)}
    (_hExecMut : execMirConcreteWithCallees fuelMut bodyMut callees
      wGood.args wGood.mem₀ = .returned retVal' wGood.mem₁ trMut)
    (hBad : ¬ post wGood.args wGood.mem₀ retVal' wGood.mem₁) :
    retVal' ≠ wGood.retVal ∧
    StatefulClaimReturnDichotomy
      { body := bodyGood, pre := pre, post := post, callees := callees } :=
  ⟨fun hEq => hBad (hEq ▸ wGood.h_post),
   ⟨wGood.args, wGood.mem₀, wGood.mem₁, wGood.retVal, retVal',
    wGood.h_pre, wGood.h_post, hBad⟩⟩

/-- Corollary: `spec_distinguishes_mutant` refutes any single-body
`EnvelopeTheorem` on `v2026ConcreteExecModel` containing an entry for
`bodyMut`. -/
theorem spec_distinguishes_mutant_not_envelope
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (wGood : ConcreteAdmitWitness bodyGood callees pre post)
    {fuelMut : Nat} {retVal' : Value} {mem₁' : Memory}
    {trMut : List (Event MirEffect)}
    (hWfMut : bodyMut.wellFormed = true)
    (hArityMut : Trusted.Sequence.length wGood.args = bodyMut.argCount)
    (hArgsTyMut : argsMatchCalleeParamTys bodyMut wGood.args)
    (hExecMut : execMirConcreteWithCallees fuelMut bodyMut callees
      wGood.args wGood.mem₀ = .returned retVal' mem₁' trMut)
    (hBad : ¬ post wGood.args wGood.mem₀ retVal' mem₁')
    {entries : List (VerifiedEntry Nat (List Value × Memory) Value Memory)}
    {stubs : List (AssumedStub Nat (List Value × Memory) Value Memory)}
    {refs : List (RefutationEntry Nat (List Value × Memory))}
    {shapes : List ClaimShape} {gaps : List DisclosedGap}
    {e : VerifiedEntry Nat (List Value × Memory) Value Memory}
    (hMem : e ∈ entries)
    (hPreImp : ∀ q, pre q.1 q.2 → e.contract.behaviorPre q)
    (hPostImp : ∀ q r m, e.contract.postReturn q r m → post q.1 q.2 r m) :
    ¬ EnvelopeTheorem
        (mkEnvelope v2026ConcreteExecModel
          { bodies := [bodyMut], callees := callees }
          entries stubs refs shapes gaps) :=
  refute_singleBody_envelopeTheorem hMem
    ((spec_distinguishes_mutant wGood hWfMut hArityMut hArgsTyMut hExecMut hBad).2.2.2.2
      { bodies := [bodyMut], callees := callees } 0 gaps e rfl rfl hPreImp hPostImp)

/-- Thin `StatefulClaim` refutation companion to `spec_distinguishes_mutant`
(`mirTreeQuotAllowed`). -/
theorem spec_distinguishes_mutant_refutes_statefulClaim
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (wGood : ConcreteAdmitWitness bodyGood callees pre post)
    {fuelMut : Nat} {retVal' : Value} {mem₁' : Memory}
    {trMut : List (Event MirEffect)}
    (hExecMut : execMirConcreteWithCallees fuelMut bodyMut callees
      wGood.args wGood.mem₀ = .returned retVal' mem₁' trMut)
    (hBad : ¬ post wGood.args wGood.mem₀ retVal' mem₁') :
    ¬ ({ body := bodyMut, pre := pre, post := post, callees := callees } :
        StatefulClaim).holds :=
  refute_statefulClaim_of_execReturn wGood.h_pre hExecMut hBad

/-- Thin `TotalClaim` refutation companion to `spec_distinguishes_mutant`
(`totalClaimClassicalAllowed`). -/
theorem spec_distinguishes_mutant_refutes_totalClaim
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (wGood : ConcreteAdmitWitness bodyGood callees pre post)
    {fuelMut : Nat} {retVal' : Value} {mem₁' : Memory}
    {trMut : List (Event MirEffect)}
    (hExecMut : execMirConcreteWithCallees fuelMut bodyMut callees
      wGood.args wGood.mem₀ = .returned retVal' mem₁' trMut)
    (hBad : ¬ post wGood.args wGood.mem₀ retVal' mem₁') :
    ¬ ({ body := bodyMut, pre := pre, post := post, callees := callees } :
        TotalClaim).holds :=
  refute_totalClaim_of_execReturn wGood.h_pre hExecMut hBad

/-! ### 6c. `veil#226` Ambient-Memory Insensitivity & `ambient_frame_non_vacuity` -/

/-- A stateful postcondition is ambient-memory-insensitive (`veil#226` failure
mode) if, holding `(args, mem₀)` and return value `retVal` fixed, accepting one
post-memory `mem₁` forces accepting every post-memory `mem₁'`. -/
def AmbientMemoryInsensitive
    (pre : List Value → Memory → Prop)
    (post : List Value → Memory → Value → Memory → Prop) : Prop :=
  ∀ args mem₀ retVal mem₁ mem₁',
    pre args mem₀ → post args mem₀ retVal mem₁ → post args mem₀ retVal mem₁'

/-- Any `AmbientMemoryInsensitive` postcondition fails return-value-fixed
memory dichotomy (`DichotomyModuloObservation` on `q.1`). -/
theorem not_returnFixed_dichotomy_of_ambientMemoryInsensitive
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (hInsens : AmbientMemoryInsensitive pre post) :
    ¬ Anneal.SpecRealizability.DichotomyModuloObservation
        (fun (_ : List Value × Memory) (q : Value × Memory) => q.1)
        (fun p : List Value × Memory => pre p.1 p.2)
        (fun (p : List Value × Memory) (q : Value × Memory) =>
          post p.1 p.2 q.1 q.2) := by
  rintro ⟨⟨args, mem₀⟩, hPre, ⟨vOk, mOk⟩, ⟨vBad, mBad⟩, hValEq, hOk, hBad⟩
  dsimp only at hValEq
  subst hValEq
  exact hBad (hInsens args mem₀ vOk mOk mBad hPre hOk)

/-- Any `AmbientFrameRefuteWitness` refutes `AmbientMemoryInsensitive` and
establishes return-value-fixed memory dichotomy (`DichotomyModuloObservation`
on `q.1`). -/
theorem ambient_frame_non_vacuity
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (w : AmbientFrameRefuteWitness pre post) :
    w.mem₁' ≠ w.mem₁ ∧
    Anneal.SpecRealizability.DichotomyModuloObservation
      (fun (_ : List Value × Memory) (q : Value × Memory) => q.1)
      (fun p : List Value × Memory => pre p.1 p.2)
      (fun (p : List Value × Memory) (q : Value × Memory) =>
        post p.1 p.2 q.1 q.2) ∧
    ¬ AmbientMemoryInsensitive pre post :=
  ⟨w.h_mem_ne,
   ⟨(w.args, w.mem₀), w.h_pre, (w.retVal, w.mem₁), (w.retVal, w.mem₁'),
    rfl, w.h_ok, w.h_bad⟩,
   fun hInsens =>
     hInsens w.args w.mem₀ w.retVal w.mem₁ w.mem₁' w.h_pre w.h_ok |> w.h_bad⟩

/-- Full MIR-backed `ambient_frame_non_vacuity` over a clean baseline
`ConcreteAdmitWitness` and an ambient-corrupting mutant returning the EXACT
SAME `wGood.retVal` with violating post-memory `mem₁'`: proves memory
separation, return-value-fixed dichotomy, refutation of
`AmbientMemoryInsensitive`, and refutation of `BodySatisfiesEntry` on
`v2026ConcreteExecModel`. -/
theorem ambient_frame_non_vacuity_of_mutant
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (wGood : ConcreteAdmitWitness bodyGood callees pre post)
    {fuelMut : Nat} {mem₁' : Memory} {trMut : List (Event MirEffect)}
    (hWfMut : bodyMut.wellFormed = true)
    (hArityMut : Trusted.Sequence.length wGood.args = bodyMut.argCount)
    (hArgsTyMut : argsMatchCalleeParamTys bodyMut wGood.args)
    (hExecMut : execMirConcreteWithCallees fuelMut bodyMut callees
      wGood.args wGood.mem₀ = .returned wGood.retVal mem₁' trMut)
    (hBad : ¬ post wGood.args wGood.mem₀ wGood.retVal mem₁') :
    mem₁' ≠ wGood.mem₁ ∧
    Anneal.SpecRealizability.DichotomyModuloObservation
      (fun (_ : List Value × Memory) (q : Value × Memory) => q.1)
      (fun p : List Value × Memory => pre p.1 p.2)
      (fun (p : List Value × Memory) (q : Value × Memory) =>
        post p.1 p.2 q.1 q.2) ∧
    ¬ AmbientMemoryInsensitive pre post ∧
    (∀ (prog : ConcreteMirProgram) (defId : Nat) (gaps : List DisclosedGap)
       (e : VerifiedEntry Nat (List Value × Memory) Value Memory),
      prog.callees = callees →
      Trusted.Sequence.get? prog.bodies defId = some bodyMut →
      (∀ q, pre q.1 q.2 → e.contract.behaviorPre q) →
      (∀ q r m, e.contract.postReturn q r m → post q.1 q.2 r m) →
      ¬ BodySatisfiesEntry v2026ConcreteExecModel prog defId gaps bodyMut e) := by
  let wAmb := AmbientFrameRefuteWitness.ofMutantBodies wGood hExecMut hBad
  have hBase := ambient_frame_non_vacuity wAmb
  have hDist := spec_distinguishes_mutant wGood hWfMut hArityMut hArgsTyMut hExecMut hBad
  exact ⟨hBase.1, hBase.2.1, hBase.2.2, hDist.2.2.2.2⟩

/-! ### 6d. `kani#5238` Dropped-Clause / Loop-Invariant Adequacy Combinators -/

/-- A named contract postcondition or loop-invariant clause (`kani#5238`). -/
structure SpecClause : Type 1 where
  name : String
  holds : List Value → Memory → Value → Memory → Prop

/-- Structural conjunction of a list of contract clauses via `@List.rec`
(zero `._unsafe_rec`). -/
noncomputable def ConjoinClauses (clauses : List SpecClause)
    (args : List Value) (mem₀ : Memory) (retVal : Value) (mem₁ : Memory) : Prop :=
  @List.rec SpecClause (fun _ => Prop) True
    (fun cl _ rest => cl.holds args mem₀ retVal mem₁ ∧ rest)
    clauses

/-- Membership projection out of `ConjoinClauses`. -/
theorem conjoinClauses_mem :
    ∀ {clauses : List SpecClause} {cl : SpecClause}
      {args : List Value} {mem₀ : Memory} {retVal : Value} {mem₁ : Memory},
      cl ∈ clauses →
      ConjoinClauses clauses args mem₀ retVal mem₁ →
      cl.holds args mem₀ retVal mem₁
  | [], _, _, _, _, _, hMem, _ => by cases hMem
  | _ :: _, _, _, _, _, _, hMem, hConj => by
    cases hMem with
    | head _ => exact hConj.1
    | tail _ hTl => exact conjoinClauses_mem hTl hConj.2

/-- Weakening `ConjoinClauses` when every lowered clause is declared. -/
theorem conjoinClauses_subset :
    ∀ {declared lowered : List SpecClause}
      {args : List Value} {mem₀ : Memory} {retVal : Value} {mem₁ : Memory},
      (∀ cl, cl ∈ lowered → cl ∈ declared) →
      ConjoinClauses declared args mem₀ retVal mem₁ →
      ConjoinClauses lowered args mem₀ retVal mem₁
  | _, [], _, _, _, _, _, _ => True.intro
  | _, cl :: _rest, _, _, _, _, hSub, hDecl =>
    ⟨conjoinClauses_mem (hSub cl (List.Mem.head _)) hDecl,
     conjoinClauses_subset (fun c hc => hSub c (List.Mem.tail _ hc)) hDecl⟩

/-- Certify the `kani#5238` dropped-clause adequacy gap: when `bodyMut`
concretely satisfies the weakened lowered clauses `lowered` yet violates a
dropped clause `dropped ∈ declared` while `bodyGood` satisfies all `declared`
clauses on the same input `(wGood.args, wGood.mem₀)`, the lowered obligation
constructively ADMITS `bodyMut` (`ConcreteAdmitWitness`), the full declared
specification REFUTES `bodyMut` (`ConcreteRefuteWitness.execReturn`), and the
two specifications are strictly separated. -/
def kani5238_dropped_clause_admit_and_refute
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {declared lowered : List SpecClause} {dropped : SpecClause}
    (wGood : ConcreteAdmitWitness bodyGood callees pre (ConjoinClauses declared))
    (hDroppedMem : dropped ∈ declared)
    {fuelMut : Nat} {retVal' : Value} {mem₁' : Memory}
    {trMut : List (Event MirEffect)}
    (hWfMut : bodyMut.wellFormed = true)
    (hArityMut : Trusted.Sequence.length wGood.args = bodyMut.argCount)
    (hArgsTyMut : argsMatchCalleeParamTys bodyMut wGood.args)
    (hExecMut : execMirConcreteWithCallees fuelMut bodyMut callees
      wGood.args wGood.mem₀ = .returned retVal' mem₁' trMut)
    (hLoweredOk : ConjoinClauses lowered wGood.args wGood.mem₀ retVal' mem₁')
    (hDroppedBad : ¬ dropped.holds wGood.args wGood.mem₀ retVal' mem₁') :
    ConcreteAdmitWitness bodyMut callees pre (ConjoinClauses lowered) ×
    ConcreteRefuteWitness bodyMut callees pre (ConjoinClauses declared) :=
  ({ fuel := fuelMut
     args := wGood.args
     mem₀ := wGood.mem₀
     retVal := retVal'
     mem₁ := mem₁'
     trace := trMut
     h_wf := hWfMut
     h_arity := hArityMut
     h_args_ty := hArgsTyMut
     h_root := wGood.h_root
     h_pre := wGood.h_pre
     h_exec := hExecMut
     h_post := hLoweredOk },
   ConcreteRefuteWitness.execReturn
     fuelMut wGood.args wGood.mem₀ retVal' mem₁' trMut
     hWfMut hArityMut hArgsTyMut wGood.h_root wGood.h_pre hExecMut
     (fun hDecl => hDroppedBad (conjoinClauses_mem hDroppedMem hDecl)))

/-- Propositional certification of the `kani#5238` dropped-clause soundness gap:
proves mutant-kill, dichotomy on `ConjoinClauses declared`, non-entailment
between `ConjoinClauses lowered` and `ConjoinClauses declared`, and refutation
of `BodySatisfiesEntry` on `v2026ConcreteExecModel`. -/
theorem kani5238_dropped_clause_adequacy_gap
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {declared lowered : List SpecClause} {dropped : SpecClause}
    (wGood : ConcreteAdmitWitness bodyGood callees pre (ConjoinClauses declared))
    (hDroppedMem : dropped ∈ declared)
    {fuelMut : Nat} {retVal' : Value} {mem₁' : Memory}
    {trMut : List (Event MirEffect)}
    (hWfMut : bodyMut.wellFormed = true)
    (hArityMut : Trusted.Sequence.length wGood.args = bodyMut.argCount)
    (hArgsTyMut : argsMatchCalleeParamTys bodyMut wGood.args)
    (hExecMut : execMirConcreteWithCallees fuelMut bodyMut callees
      wGood.args wGood.mem₀ = .returned retVal' mem₁' trMut)
    (hLoweredOk : ConjoinClauses lowered wGood.args wGood.mem₀ retVal' mem₁')
    (hDroppedBad : ¬ dropped.holds wGood.args wGood.mem₀ retVal' mem₁') :
    MutantKilledBySpec
      (fun p : List Value × Memory => pre p.1 p.2)
      (fun (p : List Value × Memory) (q : Value × Memory) =>
        ConjoinClauses declared p.1 p.2 q.1 q.2)
      (wGood.args, wGood.mem₀) (wGood.retVal, wGood.mem₁) (retVal', mem₁') ∧
    Anneal.SpecRealizability.PostconditionDichotomy
      (fun p : List Value × Memory => pre p.1 p.2)
      (fun (p : List Value × Memory) (q : Value × Memory) =>
        ConjoinClauses declared p.1 p.2 q.1 q.2) ∧
    ¬ (∀ a m r m', pre a m →
        ConjoinClauses lowered a m r m' → ConjoinClauses declared a m r m') ∧
    (∀ (prog : ConcreteMirProgram) (defId : Nat) (gaps : List DisclosedGap)
       (e : VerifiedEntry Nat (List Value × Memory) Value Memory),
      prog.callees = callees →
      Trusted.Sequence.get? prog.bodies defId = some bodyMut →
      (∀ q, pre q.1 q.2 → e.contract.behaviorPre q) →
      (∀ q r m, e.contract.postReturn q r m →
        ConjoinClauses declared q.1 q.2 r m) →
      ¬ BodySatisfiesEntry v2026ConcreteExecModel prog defId gaps bodyMut e) := by
  have hDeclBad : ¬ ConjoinClauses declared wGood.args wGood.mem₀ retVal' mem₁' :=
    fun hDecl => hDroppedBad (conjoinClauses_mem hDroppedMem hDecl)
  have hDist := spec_distinguishes_mutant wGood hWfMut hArityMut hArgsTyMut hExecMut hDeclBad
  refine ⟨hDist.1, hDist.2.1, ?_, hDist.2.2.2.2⟩
  intro hImp
  exact hDeclBad (hImp wGood.args wGood.mem₀ retVal' mem₁' wGood.h_pre hLoweredOk)

/-! ### 6e. Vacuity Negative Controls & `VacuityClass` Connections -/

/-- Unsatisfiable precondition makes `ConcreteAdmitWitness` uninhabited
(`VacuityClass.deadPrecondition`). -/
theorem not_concreteAdmitWitness_of_unsat_pre
    {body : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (hUnsat : ¬ PreconditionSatisfiable (fun p : List Value × Memory => pre p.1 p.2))
    (w : ConcreteAdmitWitness body callees pre post) : False :=
  hUnsat ⟨(w.args, w.mem₀), w.h_pre⟩

/-- Unsatisfiable postcondition makes `ConcreteAdmitWitness` uninhabited
(`VacuityClass.specViolation`). -/
theorem not_concreteAdmitWitness_of_unsat_post
    {body : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (hImp : ∀ a m r m', pre a m → ¬ post a m r m')
    (w : ConcreteAdmitWitness body callees pre post) : False :=
  hImp w.args w.mem₀ w.retVal w.mem₁ w.h_pre w.h_post

/-- Tautological postcondition makes return-violating mutant refutation
impossible (`VacuityClass.trivialPostcondition`). -/
theorem not_execReturn_refute_of_trivial_post
    {bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (hTriv : ∀ a m r m', pre a m → post a m r m')
    {fuel : Nat} {args : List Value} {mem₀ : Memory}
    {retVal' : Value} {mem₁' : Memory} {tr : List (Event MirEffect)}
    (hPre : pre args mem₀)
    (_hExec : execMirConcreteWithCallees fuel bodyMut callees args mem₀ =
      .returned retVal' mem₁' tr)
    (hBad : ¬ post args mem₀ retVal' mem₁') : False :=
  hBad (hTriv args mem₀ retVal' mem₁' hPre)

/-- `AmbientMemoryInsensitive` makes `AmbientFrameRefuteWitness` uninhabited
(`veil#226`). -/
theorem not_ambientFrameRefute_of_ambientInsensitive
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (hInsens : AmbientMemoryInsensitive pre post)
    (w : AmbientFrameRefuteWitness pre post) : False :=
  (ambient_frame_non_vacuity w).2.2 hInsens

/-- Concrete vacuity tag pairing a vacuous-spec failure mode with its canonical
`Anneal.SpecRealizability.VacuityClass`. -/
def vacuityClassTag_deadPrecondition : VacuityClass := .deadPrecondition
def vacuityClassTag_specViolation : VacuityClass := .specViolation
def vacuityClassTag_trivialPostcondition : VacuityClass := .trivialPostcondition
def vacuityClassTag_unboundReturnOutput : VacuityClass := .unboundReturnOutput
def vacuityClassTag_survivedAllMutants : VacuityClass := .survivedAllMutants

/-- Dead precondition (`¬ PreconditionSatisfiable`) refutes both
`ContractRealizable` and `PostconditionDichotomy` and tags
`VacuityClass.deadPrecondition`. -/
theorem vacuity_deadPrecondition_sound
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (hUnsat : ¬ PreconditionSatisfiable (fun p : List Value × Memory => pre p.1 p.2)) :
    vacuityClassTag_deadPrecondition = .deadPrecondition ∧
    ¬ ContractRealizable
        (fun p : List Value × Memory => pre p.1 p.2)
        (fun (p : List Value × Memory) (q : Value × Memory) =>
          post p.1 p.2 q.1 q.2) ∧
    ¬ Anneal.SpecRealizability.PostconditionDichotomy
        (fun p : List Value × Memory => pre p.1 p.2)
        (fun (p : List Value × Memory) (q : Value × Memory) =>
          post p.1 p.2 q.1 q.2) :=
  ⟨rfl,
   fun ⟨p, hPre, _⟩ => hUnsat ⟨p, hPre⟩,
   fun ⟨p, hPre, _, _⟩ => hUnsat ⟨p, hPre⟩⟩

/-- Trivial postcondition (`∀ a m r m', pre a m → post a m r m'`) refutes
`PostconditionDichotomy`, implies `ForwardOutputInsensitive` and
`AmbientMemoryInsensitive`, and tags `VacuityClass.trivialPostcondition`. -/
theorem vacuity_trivialPostcondition_sound
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (hTriv : ∀ a m r m', pre a m → post a m r m') :
    vacuityClassTag_trivialPostcondition = .trivialPostcondition ∧
    ForwardOutputInsensitive
      (fun p : List Value × Memory => pre p.1 p.2)
      (fun (p : List Value × Memory) (q : Value × Memory) =>
        post p.1 p.2 q.1 q.2) ∧
    AmbientMemoryInsensitive pre post ∧
    ¬ Anneal.SpecRealizability.PostconditionDichotomy
        (fun p : List Value × Memory => pre p.1 p.2)
        (fun (p : List Value × Memory) (q : Value × Memory) =>
          post p.1 p.2 q.1 q.2) :=
  ⟨rfl,
   fun p hPre _ q₂ _ => hTriv p.1 p.2 q₂.1 q₂.2 hPre,
   fun a m r _ m' hPre _ => hTriv a m r m' hPre,
   fun ⟨p, hPre, _, ⟨qBad, hNot⟩⟩ => hNot (hTriv p.1 p.2 qBad.1 qBad.2 hPre)⟩

end Anneal.Diag.ConcreteRefuteV2026
