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
5. **Fail-closed adequacy hardening**:
   - `v2026ConcreteExecModelWithUnsafe` / `v2026ConcreteExecModel` reject
     malformed `prog.callees`, duplicate or split-brain `defPath`s across
     `prog.bodies ++ prog.callees`, unlinked/uncovered callee static
     allocations (`allCalleeStaticsCovered prog.bodies prog.effectiveCallees`),
     and unresolved external calls (while supporting self-recursive and
     mutually-linked verified crates via `linkCrateBodies := true` /
     `prog.effectiveCallees`); enforce `retMatchesCalleeReturnTy` in
     `returnValid`; require per-item `unsafeFnClassificationGapFor body.defPath`
     disclosure for `unsafe fn` items (blocking cross-body safe-to-unsafe
     laundering) and full `WithUnsafe` refutation parity; report only genuine
     `FailureKind.ub` of an existing body as `faultsUB`; and treat unwind/abort
     memories as unobservable;
   - `RootEntryMemory`, `RootEntryMemoryFor body mem`, and
     `RootEntryMemoryForProgram body callees mem` forbid undeclared callees,
     `rootUnwindCeiling = false` (preventing safe panics from turning into fake
     UB), smuggled `fnPtrs`/`traitImpls`/`exposedAllocIds`, zero
     `nextTag`/`nextProtector`, colliding/zero borrow tags, phantom future
     borrow protectors (`p = 0` or `p ≥ nextProtector`, while admitting
     historical returned-call protectors `0 < p < nextProtector`), cyclic/future/
     dangling `parentTag` (enforcing strict creation-order DAG `0 < p < b.tag`),
     pre-existing borrows of root locals, colliding global allocation IDs,
     tampered immutable statics, corrupted mutable-static metadata
     (`mutability`, `bytes.length`, `align`), and tampered/missing linked-callee
     statics (`AllStaticsIntact`);
   - `ConcreteRefuteWitness` (including `.execDiverge`) with `.PostDiscriminatingAt`,
     `.MutantBacked`, `.GenuineFault`, and `DualPolarWitness.StronglyPostAdequate`
     closes the `.ambientFrame` same-body / ill-formed-body bypass and guarantees
     `bodyMut.wellFormed = true ∧ bodyMut ≠ bodyGood`;
   - `AmbientFrameExactOn` and `AmbientFrameNonVacuousExactOn` certify
     universal observable-frame exactness while blocking vacuous `pre := False`,
     `post := False`, constant `obs`, and return-value-blind frame specs
     (`veil#226`);
   - `ConcreteRun`, `collectHeadsSteps` / `collectHeadsToEnd`, `LoopInvClause`,
     `LoopHeadVisited`, `LoopHeadVisitedTwice`, `LoopInvMaintained`,
     `LoopInvNonVacuouslyMaintained`, `ConjoinLoopInvs`, and `LoopInvViolation`
     model genuine, non-vacuous loop-head invariants over reachable
     intermediate root-frame machine states (`kani#5238`);
   - `ConcreteDivergeWitness` & `ConcreteSilentDivergeWitness` bridge lasso
     non-termination directly to pure-`ApproxEq` ITree `¬ ReachesRet`,
     `TreeSafe`, `Productive` (observable cycles), `¬ Productive` (silent
     `.tau` cycles), vacuous `StatefulClaim` admission (`post := False`),
     `TotalClaim` refutation (`refute_totalClaim_of_silentDiverges`), and
     `v2026ConcreteExecModelWithUnsafe` termination refutation;
   - `execMirConcrete_handled_reachesRet` / `execMirConcrete_handled_not_treeSafe`
     and `refute_modularClaim_of_execReturn` / `refute_modularClaim_of_execFault`
     refute `ModularClaim` on arbitrary branching/looping (observable `MirObsE`)
     and faulting bodies using only `elim_fold_unfold` + `ApproxCoalgebra`
     (zero `funext`, zero `Classical.choice`).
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

/-- Prepend a whole `MirObsE` trace prefix to a concrete outcome. -/
def ConcreteOutcome.prependTrace (tr : List (Event MirEffect))
    (out : ConcreteOutcome) : ConcreteOutcome :=
  tr.foldr ConcreteOutcome.prependEvent out

/-- Execute exactly `k` non-terminal steps of `stepMirState body` (silent `.tau`
steps AND visible `MirObsE` steps), returning the reached state and the emitted
trace. Returns `none` if a `.ret`, fault, or unresolved external call is hit
before `k` steps. Written with `@Nat.rec` (zero `._unsafe_rec`). -/
def execMirConcreteRunSteps (k : Nat) (body : CapturedMir) :
    MirExecState → Option (MirExecState × List (Event MirEffect)) :=
  @Nat.rec (fun _ => MirExecState → Option (MirExecState × List (Event MirEffect)))
    (fun s => some (s, []))
    (fun _ ih s =>
      match stepMirState body s with
      | .ret _ => none
      | .tau s' => ih s'
      | .vis i kk =>
        match i with
        | .inl _ => none
        | .inr rhs =>
          match rhs with
          | .inl reqObs =>
            match ih (kk PUnit.unit) with
            | none => none
            | some r => some (r.1, ⟨.inr (.inl reqObs), PUnit.unit⟩ :: r.2)
          | .inr _ => none)
    k

/-- Chain a `k`-step checkpoint segment (through `.tau` AND `MirObsE` steps)
into `execMirConcreteFromState (k + fuel)`: whole loop iterations (including
their `SwitchInt` branch observations) become one kernel-checked checkpoint. -/
theorem execMirConcreteFromState_of_runSteps :
    ∀ {k fuel : Nat} {body : CapturedMir} {s₁ s₂ : MirExecState}
      {tr : List (Event MirEffect)},
      execMirConcreteRunSteps k body s₁ = some (s₂, tr) →
      execMirConcreteFromState (k + fuel) body s₁ =
        ConcreteOutcome.prependTrace tr (execMirConcreteFromState fuel body s₂)
  | 0, _, _, _, _, _, h => by
    injection h with hEq
    injection hEq with hS hT
    subst hS
    subst hT
    rw [Nat.zero_add]
    rfl
  | k + 1, fuel, body, s₁, s₂, tr, h => by
    change (match stepMirState body s₁ with
      | .ret _ => none
      | .tau s' => execMirConcreteRunSteps k body s'
      | .vis i kk =>
        match i with
        | .inl _ => none
        | .inr rhs =>
          match rhs with
          | .inl reqObs =>
            match execMirConcreteRunSteps k body (kk PUnit.unit) with
            | none => none
            | some r => some (r.1, ⟨.inr (.inl reqObs), PUnit.unit⟩ :: r.2)
          | .inr _ => none) = some (s₂, tr) at h
    cases hS : stepMirState body s₁ with
    | ret _ => rw [hS] at h; cases h
    | tau s' =>
      rw [hS] at h
      rw [Nat.succ_add]
      exact (execMirConcreteFromState_step_tau hS).trans
        (execMirConcreteFromState_of_runSteps h)
    | vis i kk =>
      rw [hS] at h
      cases i with
      | inl reqFail => cases h
      | inr rhs =>
        cases rhs with
        | inr reqCall => cases h
        | inl reqObs =>
          have h' : (match execMirConcreteRunSteps k body (kk PUnit.unit) with
            | none => none
            | some r => some (r.1, ⟨.inr (.inl reqObs), PUnit.unit⟩ :: r.2)) =
              some (s₂, tr) := h
          cases hSub : execMirConcreteRunSteps k body (kk PUnit.unit) with
          | none => rw [hSub] at h'; cases h'
          | some r =>
            rw [hSub] at h'
            cases r with
            | mk sE trE =>
              injection h' with hEq
              injection hEq with hSE hTE
              subst hSE
              subst hTE
              rw [Nat.succ_add]
              rw [execMirConcreteFromState_step_obs hS]
              rw [execMirConcreteFromState_of_runSteps hSub]
              rfl

/-- Prepending any trace prefix to `.outOfFuel` is still `.outOfFuel`. -/
theorem ConcreteOutcome.prependTrace_outOfFuel :
    ∀ (tr : List (Event MirEffect)),
      ConcreteOutcome.prependTrace tr .outOfFuel = .outOfFuel
  | [] => rfl
  | ev :: tr => by
    change ConcreteOutcome.prependEvent ev
      (ConcreteOutcome.prependTrace tr .outOfFuel) = .outOfFuel
    rw [ConcreteOutcome.prependTrace_outOfFuel tr]
    rfl

/-- Insufficient fuel is exactly `.outOfFuel`: if `n` non-terminal steps are
possible from `s`, every run with fewer than `n` fuel reports `.outOfFuel`
(never a fabricated terminal outcome). -/
theorem execMirConcreteFromState_outOfFuel_of_runSteps :
    ∀ {n : Nat} {body : CapturedMir} {s s' : MirExecState}
      {tr : List (Event MirEffect)},
      execMirConcreteRunSteps n body s = some (s', tr) →
      ∀ fuel, fuel < n → execMirConcreteFromState fuel body s = .outOfFuel
  | _, _, _, _, _, _, 0, _ => rfl
  | 0, _, _, _, _, _, _ + 1, hLt => absurd hLt (Nat.not_lt_zero _)
  | n + 1, body, s, s', tr, h, fuel + 1, hLt => by
    have hLt' : fuel < n := Nat.lt_of_succ_lt_succ hLt
    change (match stepMirState body s with
      | .ret _ => none
      | .tau s₁ => execMirConcreteRunSteps n body s₁
      | .vis i kk =>
        match i with
        | .inl _ => none
        | .inr rhs =>
          match rhs with
          | .inl reqObs =>
            match execMirConcreteRunSteps n body (kk PUnit.unit) with
            | none => none
            | some r => some (r.1, ⟨.inr (.inl reqObs), PUnit.unit⟩ :: r.2)
          | .inr _ => none) = some (s', tr) at h
    cases hS : stepMirState body s with
    | ret _ => rw [hS] at h; cases h
    | tau s₁ =>
      rw [hS] at h
      rw [execMirConcreteFromState_step_tau hS]
      exact execMirConcreteFromState_outOfFuel_of_runSteps h fuel hLt'
    | vis i kk =>
      rw [hS] at h
      cases i with
      | inl reqFail => cases h
      | inr rhs =>
        cases rhs with
        | inr reqCall => cases h
        | inl reqObs =>
          have h' : (match execMirConcreteRunSteps n body (kk PUnit.unit) with
            | none => none
            | some r => some (r.1, ⟨.inr (.inl reqObs), PUnit.unit⟩ :: r.2)) =
              some (s', tr) := h
          cases hSub : execMirConcreteRunSteps n body (kk PUnit.unit) with
          | none => rw [hSub] at h'; cases h'
          | some r =>
            cases r with
            | mk sE trE =>
              rw [execMirConcreteFromState_step_obs hS]
              rw [execMirConcreteFromState_outOfFuel_of_runSteps hSub fuel hLt']
              rfl

/-- Lasso divergence: if state `s` returns to ITSELF after `k + 1` non-terminal
steps, then EVERY fuel is exhausted from `s`. This is what distinguishes genuine
non-termination from a run that merely needs more fuel. -/
theorem execMirConcreteFromState_outOfFuel_of_cycle
    {k : Nat} {body : CapturedMir} {s : MirExecState}
    {tr : List (Event MirEffect)}
    (hCycle : execMirConcreteRunSteps (k + 1) body s = some (s, tr)) :
    ∀ fuel, execMirConcreteFromState fuel body s = .outOfFuel := by
  have hRounds : ∀ m fuel, fuel < (m + 1) * (k + 1) →
      execMirConcreteFromState fuel body s = .outOfFuel := by
    intro m
    induction m with
    | zero =>
      intro fuel hLt
      rw [Nat.zero_add, Nat.one_mul] at hLt
      exact execMirConcreteFromState_outOfFuel_of_runSteps hCycle fuel hLt
    | succ m ih =>
      intro fuel hLt
      cases Nat.lt_or_ge fuel (k + 1) with
      | inl hSmall =>
        exact execMirConcreteFromState_outOfFuel_of_runSteps hCycle fuel hSmall
      | inr hBig =>
        rcases Nat.exists_eq_add_of_le hBig with ⟨f', hEq⟩
        subst hEq
        have hE : (m + 1 + 1) * (k + 1) = (k + 1) + (m + 1) * (k + 1) :=
          (Nat.succ_mul (m + 1) (k + 1)).trans (Nat.add_comm _ _)
        rw [hE] at hLt
        have hLt' : f' < (m + 1) * (k + 1) := Nat.lt_of_add_lt_add_left hLt
        rw [execMirConcreteFromState_of_runSteps hCycle, ih f' hLt']
        exact ConcreteOutcome.prependTrace_outOfFuel tr
  intro fuel
  have hBound : fuel + 1 ≤ (fuel + 1) * (k + 1) := by
    rw [Nat.mul_succ]
    exact Nat.le_add_left _ _
  exact hRounds fuel fuel (Nat.lt_of_lt_of_le (Nat.lt_succ_self fuel) hBound)

/-- Inversion of `ConcreteOutcome.prependEvent` yielding `.outOfFuel`. -/
theorem ConcreteOutcome.prependEvent_eq_outOfFuel_inv
    {ev : Event MirEffect} {out : ConcreteOutcome}
    (h : ConcreteOutcome.prependEvent ev out = .outOfFuel) :
    out = .outOfFuel := by
  cases out with
  | returned _ _ _ => cases h
  | panicked _ => cases h
  | aborted _ => cases h
  | faulted _ _ => cases h
  | externalCall _ _ => cases h
  | outOfFuel => rfl

/-- Composition of consecutive `execMirConcreteRunSteps` segments. -/
theorem execMirConcreteRunSteps_add :
    ∀ {a b : Nat} {body : CapturedMir} {s s₁ s₂ : MirExecState}
      {tr₁ tr₂ : List (Event MirEffect)},
      execMirConcreteRunSteps a body s = some (s₁, tr₁) →
      execMirConcreteRunSteps b body s₁ = some (s₂, tr₂) →
      execMirConcreteRunSteps (a + b) body s = some (s₂, tr₁ ++ tr₂)
  | 0, _, _, _, _, _, _, _, h₁, h₂ => by
    injection h₁ with hEq
    injection hEq with hS hTr
    subst hS
    subst hTr
    rw [Nat.zero_add]
    exact h₂
  | a + 1, b, body, s, s₁, s₂, tr₁, tr₂, h₁, h₂ => by
    rw [Nat.succ_add]
    change (match stepMirState body s with
      | .ret _ => none
      | .tau st' => execMirConcreteRunSteps a body st'
      | .vis i kk =>
        match i with
        | .inl _ => none
        | .inr rhs =>
          match rhs with
          | .inl reqObs =>
            match execMirConcreteRunSteps a body (kk PUnit.unit) with
            | none => none
            | some r => some (r.1, ⟨.inr (.inl reqObs), PUnit.unit⟩ :: r.2)
          | .inr _ => none) = some (s₁, tr₁) at h₁
    change (match stepMirState body s with
      | .ret _ => none
      | .tau st' => execMirConcreteRunSteps (a + b) body st'
      | .vis i kk =>
        match i with
        | .inl _ => none
        | .inr rhs =>
          match rhs with
          | .inl reqObs =>
            match execMirConcreteRunSteps (a + b) body (kk PUnit.unit) with
            | none => none
            | some r => some (r.1, ⟨.inr (.inl reqObs), PUnit.unit⟩ :: r.2)
          | .inr _ => none) = some (s₂, tr₁ ++ tr₂)
    cases hS : stepMirState body s with
    | ret _ => rw [hS] at h₁; cases h₁
    | tau st' =>
      rw [hS] at h₁
      exact execMirConcreteRunSteps_add h₁ h₂
    | vis i kk =>
      rw [hS] at h₁
      cases i with
      | inl _ => cases h₁
      | inr rhs =>
        cases rhs with
        | inr _ => cases h₁
        | inl reqObs =>
          have h₁' : (match execMirConcreteRunSteps a body (kk PUnit.unit) with
            | none => none
            | some r => some (r.1, ⟨.inr (.inl reqObs), PUnit.unit⟩ :: r.2)) =
              some (s₁, tr₁) := h₁
          cases hSub : execMirConcreteRunSteps a body (kk PUnit.unit) with
          | none => rw [hSub] at h₁'; cases h₁'
          | some r =>
            rw [hSub] at h₁'
            cases r with
            | mk sE trE =>
              injection h₁' with hEq
              injection hEq with hSE hTrE
              subst hSE
              subst hTrE
              change (match execMirConcreteRunSteps (a + b) body (kk PUnit.unit) with
                | none => none
                | some r => some (r.1, (⟨.inr (.inl reqObs), PUnit.unit⟩ : Event MirEffect) :: r.2)) = _
              rw [execMirConcreteRunSteps_add hSub h₂]
              rfl

/-- Split an `(a + b)`-step `execMirConcreteRunSteps` segment into prefix `a`
and suffix `b`. -/
theorem execMirConcreteRunSteps_split :
    ∀ {a b : Nat} {body : CapturedMir} {s s₂ : MirExecState}
      {tr : List (Event MirEffect)},
      execMirConcreteRunSteps (a + b) body s = some (s₂, tr) →
      ∃ s₁ tr₁ tr₂,
        execMirConcreteRunSteps a body s = some (s₁, tr₁) ∧
        execMirConcreteRunSteps b body s₁ = some (s₂, tr₂) ∧
        tr = tr₁ ++ tr₂
  | 0, _, _, s, s₂, tr, h => by
    rw [Nat.zero_add] at h
    exact ⟨s, [], tr, rfl, h, rfl⟩
  | a + 1, b, body, s, s₂, tr, h => by
    rw [Nat.succ_add] at h
    change (match stepMirState body s with
      | .ret _ => none
      | .tau st' => execMirConcreteRunSteps (a + b) body st'
      | .vis i kk =>
        match i with
        | .inl _ => none
        | .inr rhs =>
          match rhs with
          | .inl reqObs =>
            match execMirConcreteRunSteps (a + b) body (kk PUnit.unit) with
            | none => none
            | some r => some (r.1, ⟨.inr (.inl reqObs), PUnit.unit⟩ :: r.2)
          | .inr _ => none) = some (s₂, tr) at h
    cases hS : stepMirState body s with
    | ret _ => rw [hS] at h; cases h
    | tau st' =>
      rw [hS] at h
      rcases execMirConcreteRunSteps_split h with ⟨s₁, tr₁, tr₂, hA, hB, hTr⟩
      refine ⟨s₁, tr₁, tr₂, ?_, hB, hTr⟩
      change (match stepMirState body s with
        | .ret _ => none
        | .tau st' => execMirConcreteRunSteps a body st'
        | .vis i kk =>
          match i with
          | .inl _ => none
          | .inr rhs =>
            match rhs with
            | .inl reqObs =>
              match execMirConcreteRunSteps a body (kk PUnit.unit) with
              | none => none
              | some r => some (r.1, ⟨.inr (.inl reqObs), PUnit.unit⟩ :: r.2)
            | .inr _ => none) = some (s₁, tr₁)
      rw [hS]
      exact hA
    | vis i kk =>
      rw [hS] at h
      cases i with
      | inl _ => cases h
      | inr rhs =>
        cases rhs with
        | inr _ => cases h
        | inl reqObs =>
          have h' : (match execMirConcreteRunSteps (a + b) body (kk PUnit.unit) with
            | none => none
            | some r => some (r.1, ⟨.inr (.inl reqObs), PUnit.unit⟩ :: r.2)) =
              some (s₂, tr) := h
          cases hSub : execMirConcreteRunSteps (a + b) body (kk PUnit.unit) with
          | none => rw [hSub] at h'; cases h'
          | some r =>
            rw [hSub] at h'
            cases r with
            | mk sE trE =>
              injection h' with hEq
              injection hEq with hSE hTrE
              subst hSE
              subst hTrE
              rcases execMirConcreteRunSteps_split hSub with ⟨s₁, tr₁, tr₂, hA, hB, hTr⟩
              refine ⟨s₁, (⟨.inr (.inl reqObs), PUnit.unit⟩ : Event MirEffect) :: tr₁, tr₂, ?_, hB, ?_⟩
              · change (match stepMirState body s with
                  | .ret _ => none
                  | .tau st' => execMirConcreteRunSteps a body st'
                  | .vis i kk =>
                    match i with
                    | .inl _ => none
                    | .inr rhs =>
                      match rhs with
                      | .inl reqObs =>
                        match execMirConcreteRunSteps a body (kk PUnit.unit) with
                        | none => none
                        | some r => some (r.1, (⟨.inr (.inl reqObs), PUnit.unit⟩ : Event MirEffect) :: r.2)
                      | .inr _ => none) =
                    some (s₁, (⟨.inr (.inl reqObs), PUnit.unit⟩ : Event MirEffect) :: tr₁)
                rw [hS]
                change (match execMirConcreteRunSteps a body (kk PUnit.unit) with
                  | none => none
                  | some r => some (r.1, (⟨.inr (.inl reqObs), PUnit.unit⟩ : Event MirEffect) :: r.2)) = _
                rw [hA]
              · rw [hTr]
                rfl

/-- Composition of silent `execMirConcreteTauSteps` segments. -/
theorem execMirConcreteTauSteps_add :
    ∀ {a b : Nat} {body : CapturedMir} {s s₁ s₂ : MirExecState},
      execMirConcreteTauSteps a body s = some s₁ →
      execMirConcreteTauSteps b body s₁ = some s₂ →
      execMirConcreteTauSteps (a + b) body s = some s₂
  | 0, _, _, _, _, _, h₁, h₂ => by
    injection h₁ with hEq
    subst hEq
    rw [Nat.zero_add]
    exact h₂
  | a + 1, b, body, s, s₁, s₂, h₁, h₂ => by
    rw [Nat.succ_add]
    change (match stepMirState body s with
      | .tau st' => execMirConcreteTauSteps a body st'
      | .ret _ => none
      | .vis _ _ => none) = some s₁ at h₁
    change (match stepMirState body s with
      | .tau st' => execMirConcreteTauSteps (a + b) body st'
      | .ret _ => none
      | .vis _ _ => none) = some s₂
    cases hS : stepMirState body s with
    | ret _ => rw [hS] at h₁; cases h₁
    | vis _ _ => rw [hS] at h₁; cases h₁
    | tau st' =>
      rw [hS] at h₁
      exact execMirConcreteTauSteps_add h₁ h₂

/-- Prefix extraction out of `execMirConcreteTauSteps (a + b)`. -/
theorem execMirConcreteTauSteps_prefix :
    ∀ {a b : Nat} {body : CapturedMir} {s s' : MirExecState},
      execMirConcreteTauSteps (a + b) body s = some s' →
      ∃ sm, execMirConcreteTauSteps a body s = some sm
  | 0, _, _, s, _, _ => ⟨s, rfl⟩
  | a + 1, b, body, s, s', h => by
    rw [Nat.succ_add] at h
    change (match stepMirState body s with
      | .tau st' => execMirConcreteTauSteps (a + b) body st'
      | .ret _ => none
      | .vis _ _ => none) = some s' at h
    cases hS : stepMirState body s with
    | ret _ => rw [hS] at h; cases h
    | vis _ _ => rw [hS] at h; cases h
    | tau st' =>
      rw [hS] at h
      rcases execMirConcreteTauSteps_prefix h with ⟨sm, hSm⟩
      refine ⟨sm, ?_⟩
      change (match stepMirState body s with
        | .tau st' => execMirConcreteTauSteps a body st'
        | .ret _ => none
        | .vis _ _ => none) = some sm
      rw [hS]
      exact hSm

/-- Every silent `execMirConcreteTauSteps` segment is a zero-trace
`execMirConcreteRunSteps` segment. -/
theorem execMirConcreteTauSteps_to_runSteps :
    ∀ {n : Nat} {body : CapturedMir} {s s' : MirExecState},
      execMirConcreteTauSteps n body s = some s' →
      execMirConcreteRunSteps n body s = some (s', [])
  | 0, _, _, _, h => by
    injection h with hEq
    subst hEq
    rfl
  | n + 1, body, s, s', h => by
    change (match stepMirState body s with
      | .tau st' => execMirConcreteTauSteps n body st'
      | .ret _ => none
      | .vis _ _ => none) = some s' at h
    change (match stepMirState body s with
      | .ret _ => none
      | .tau st' => execMirConcreteRunSteps n body st'
      | .vis i kk =>
        match i with
        | .inl _ => none
        | .inr rhs =>
          match rhs with
          | .inl reqObs =>
            match execMirConcreteRunSteps n body (kk PUnit.unit) with
            | none => none
            | some r => some (r.1, ⟨.inr (.inl reqObs), PUnit.unit⟩ :: r.2)
          | .inr _ => none) = some (s', [])
    cases hS : stepMirState body s with
    | ret _ => rw [hS] at h; cases h
    | vis _ _ => rw [hS] at h; cases h
    | tau st' =>
      rw [hS] at h
      exact execMirConcreteTauSteps_to_runSteps h

/-- A silent `.tau` cycle of length `k + 1` supports arbitrarily many silent
`.tau` steps from `s`. -/
theorem execMirConcreteTauSteps_all_of_cycle
    {k : Nat} {body : CapturedMir} {s : MirExecState}
    (hCycle : execMirConcreteTauSteps (k + 1) body s = some s) :
    ∀ n, ∃ s', execMirConcreteTauSteps n body s = some s' := by
  have hRounds : ∀ m n, n < (m + 1) * (k + 1) →
      ∃ s', execMirConcreteTauSteps n body s = some s' := by
    intro m
    induction m with
    | zero =>
      intro n hLt
      rw [Nat.zero_add, Nat.one_mul] at hLt
      rcases Nat.exists_eq_add_of_le (Nat.le_of_lt hLt) with ⟨d, hEq⟩
      exact execMirConcreteTauSteps_prefix (hEq ▸ hCycle)
    | succ m ih =>
      intro n hLt
      cases Nat.lt_or_ge n (k + 1) with
      | inl hSmall =>
        rcases Nat.exists_eq_add_of_le (Nat.le_of_lt hSmall) with ⟨d, hEq⟩
        exact execMirConcreteTauSteps_prefix (hEq ▸ hCycle)
      | inr hBig =>
        rcases Nat.exists_eq_add_of_le hBig with ⟨n', hEq⟩
        subst hEq
        have hE : (m + 1 + 1) * (k + 1) = (k + 1) + (m + 1) * (k + 1) :=
          (Nat.succ_mul (m + 1) (k + 1)).trans (Nat.add_comm _ _)
        rw [hE] at hLt
        rcases ih n' (Nat.lt_of_add_lt_add_left hLt) with ⟨sm, hSm⟩
        exact ⟨sm, execMirConcreteTauSteps_add hCycle hSm⟩
  intro n
  have hBound : n + 1 ≤ (n + 1) * (k + 1) := by
    rw [Nat.mul_succ]
    exact Nat.le_add_left _ _
  exact hRounds n n (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hBound)

/-- A silent `.tau` cycle exhausts EVERY fuel. -/
theorem execMirConcreteFromState_outOfFuel_of_tauCycle
    {k : Nat} {body : CapturedMir} {s : MirExecState}
    (hCycle : execMirConcreteTauSteps (k + 1) body s = some s) :
    ∀ fuel, execMirConcreteFromState fuel body s = .outOfFuel :=
  execMirConcreteFromState_outOfFuel_of_cycle
    (execMirConcreteTauSteps_to_runSteps hCycle)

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

/-- Two `execMirConcreteWithCallees` runs on the same `(body, callees, args, mem)`
that both avoid `.outOfFuel` produce the exact same `ConcreteOutcome`, whatever
fuel either run was given. -/
theorem execMirConcreteWithCallees_det
    {fuel₁ fuel₂ : Nat} {body : CapturedMir} {callees : List CapturedMir}
    {args : List Value} {mem : Memory} {out₁ out₂ : ConcreteOutcome}
    (hNe₁ : out₁ ≠ .outOfFuel) (hNe₂ : out₂ ≠ .outOfFuel)
    (h₁ : execMirConcreteWithCallees fuel₁ body callees args mem = out₁)
    (h₂ : execMirConcreteWithCallees fuel₂ body callees args mem = out₂) :
    out₁ = out₂ :=
  execMirConcreteFromState_det_across_fuel hNe₁ hNe₂ h₁ h₂

/-- Concrete execution separates bodies: if `bodyGood` and `bodyMut` reach two
different non-`outOfFuel` outcomes from the same `(callees, args, mem)`, they
are different `CapturedMir` bodies (a "mutant" can never be the baseline body
itself). -/
theorem bodyMut_ne_bodyGood_of_outcome_ne
    {fuel₁ fuel₂ : Nat} {bodyGood bodyMut : CapturedMir}
    {callees : List CapturedMir} {args : List Value} {mem : Memory}
    {out₁ out₂ : ConcreteOutcome}
    (hNe₁ : out₁ ≠ .outOfFuel) (hNe₂ : out₂ ≠ .outOfFuel)
    (h₁ : execMirConcreteWithCallees fuel₁ bodyGood callees args mem = out₁)
    (h₂ : execMirConcreteWithCallees fuel₂ bodyMut callees args mem = out₂)
    (hDiff : out₂ ≠ out₁) :
    bodyMut ≠ bodyGood := by
  intro hEq
  subst hEq
  exact hDiff (execMirConcreteWithCallees_det hNe₂ hNe₁ h₂ h₁)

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

/-! ### 2c. Pure `ApproxEq` ITree Divergence, Safety & Productivity Engine (`[propext]`) -/

/-- Pure `[propext]` bridge: every `execMirConcreteRunSteps` segment corresponds
to a genuine `Trusted.ITree.Reaches` derivation up to `ApproxEq`. -/
theorem execMirConcreteRunSteps_approx_reaches :
    ∀ {n : Nat} {body : CapturedMir}
      {realize : MirExecState → ITree MirEffect MirOutcome}
      (_hCoalg : ApproxCoalgebra (stepMirState body) realize)
      {s s' : MirExecState} {tr : List (Event MirEffect)},
      execMirConcreteRunSteps n body s = some (s', tr) →
      ∃ u, Reaches (realize s) tr u ∧ ApproxEq u (realize s')
  | 0, _, realize, _, s, _, _, h => by
    injection h with hEq
    injection hEq with hS hTr
    subst hS
    subst hTr
    exact ⟨realize s, Reaches.refl _, ApproxEq.refl _⟩
  | n + 1, body, realize, hCoalg, s, s', tr, h => by
    change (match stepMirState body s with
      | .ret _ => none
      | .tau st' => execMirConcreteRunSteps n body st'
      | .vis i kk =>
        match i with
        | .inl _ => none
        | .inr rhs =>
          match rhs with
          | .inl reqObs =>
            match execMirConcreteRunSteps n body (kk PUnit.unit) with
            | none => none
            | some r => some (r.1, ⟨.inr (.inl reqObs), PUnit.unit⟩ :: r.2)
          | .inr _ => none) = some (s', tr) at h
    have hC := hCoalg s
    cases hS : stepMirState body s with
    | ret _ => rw [hS] at h; cases h
    | tau st' =>
      rw [hS] at h hC
      rcases hC with ⟨t', hObs, hEq⟩
      rcases execMirConcreteRunSteps_approx_reaches hCoalg h with ⟨u, hR, hEqU⟩
      rcases reaches_of_approxEq hR hEq.symm with ⟨u₂, hR₂, hEqU₂⟩
      exact ⟨u₂, Reaches.tau hObs hR₂, hEqU₂.symm.trans hEqU⟩
    | vis i kk =>
      rw [hS] at h hC
      cases i with
      | inl _ => cases h
      | inr rhs =>
        cases rhs with
        | inr _ => cases h
        | inl reqObs =>
          have h' : (match execMirConcreteRunSteps n body (kk PUnit.unit) with
            | none => none
            | some r => some (r.1, ⟨.inr (.inl reqObs), PUnit.unit⟩ :: r.2)) =
              some (s', tr) := h
          cases hSub : execMirConcreteRunSteps n body (kk PUnit.unit) with
          | none => rw [hSub] at h'; cases h'
          | some r =>
            rw [hSub] at h'
            cases r with
            | mk sE trE =>
              injection h' with hEqP
              injection hEqP with hSE hTrE
              subst hSE
              subst hTrE
              rcases hC with ⟨k', hObs, hEqK⟩
              rcases execMirConcreteRunSteps_approx_reaches hCoalg hSub with ⟨u, hR, hEqU⟩
              rcases reaches_of_approxEq hR (hEqK PUnit.unit).symm with ⟨u₂, hR₂, hEqU₂⟩
              exact ⟨u₂,
                Reaches.vis hObs
                  (show ¬ FaultEffect.isFault (E := MirEffect) (.inr (.inl reqObs)) from
                    False.elim)
                  PUnit.unit hR₂,
                hEqU₂.symm.trans hEqU⟩

/-- Pure `[propext]` helper: along any run that exhausts every fuel, every
`Reaches` residual `v` corresponds to an exact finite `execMirConcreteRunSteps`
prefix whose remaining run still exhausts every fuel. -/
theorem approx_reaches_steps_of_all_outOfFuel
    {body : CapturedMir}
    {realize : MirExecState → ITree MirEffect MirOutcome}
    (hCoalg : ApproxCoalgebra (stepMirState body) realize)
    {u v : ITree MirEffect MirOutcome} {tr : List (Event MirEffect)}
    (hR : Reaches u tr v) :
    ∀ {s : MirExecState},
      ApproxEq u (realize s) →
      (∀ fuel, execMirConcreteFromState fuel body s = .outOfFuel) →
      ∃ m s_v,
        execMirConcreteRunSteps m body s = some (s_v, tr) ∧
        ApproxEq v (realize s_v) ∧
        (∀ fuel, execMirConcreteFromState fuel body s_v = .outOfFuel) := by
  induction hR with
  | refl u₀ =>
    intro s hEq hAll
    exact ⟨0, s, rfl, hEq, hAll⟩
  | @tau u₀ u₁ v₀ tr₀ hObs _ ih =>
    intro s hEq hAll
    have hC := hCoalg s
    rcases observe_tau_of_approxEq hEq hObs with ⟨t', hObsR, hEqT⟩
    cases hS : stepMirState body s with
    | ret _ => rw [hS] at hC; rw [hObsR] at hC; cases hC
    | vis _ _ =>
      rw [hS] at hC
      rcases hC with ⟨_, hObsV, _⟩
      rw [hObsR] at hObsV
      cases hObsV
    | tau s₁ =>
      rw [hS] at hC
      rcases hC with ⟨t₁, hObs₁, hEq₁⟩
      rw [hObsR] at hObs₁
      injection hObs₁ with hEqT1
      subst hEqT1
      have hAll₁ : ∀ fuel, execMirConcreteFromState fuel body s₁ = .outOfFuel := by
        intro fuel
        have hF := hAll (fuel + 1)
        rw [execMirConcreteFromState_step_tau hS] at hF
        exact hF
      rcases ih (hEqT.trans hEq₁) hAll₁ with ⟨m, s_v, hSteps, hEqV, hAllV⟩
      refine ⟨m + 1, s_v, ?_, hEqV, hAllV⟩
      change (match stepMirState body s with
        | .ret _ => none
        | .tau st' => execMirConcreteRunSteps m body st'
        | .vis i kk =>
          match i with
          | .inl _ => none
          | .inr rhs =>
            match rhs with
            | .inl reqObs =>
              match execMirConcreteRunSteps m body (kk PUnit.unit) with
              | none => none
              | some r => some (r.1, ⟨.inr (.inl reqObs), PUnit.unit⟩ :: r.2)
            | .inr _ => none) = some (s_v, tr₀)
      rw [hS]
      exact hSteps
  | @vis u₀ v₀ i k tr₀ hObs hNotFault o _ ih =>
    intro s hEq hAll
    have hC := hCoalg s
    rcases observe_vis_of_approxEq hEq hObs with ⟨k', hObsR, hEqK⟩
    cases hS : stepMirState body s with
    | ret _ => rw [hS] at hC; rw [hObsR] at hC; cases hC
    | tau _ =>
      rw [hS] at hC
      rcases hC with ⟨_, hObsT, _⟩
      rw [hObsR] at hObsT
      cases hObsT
    | vis i₂ kk =>
      rw [hS] at hC
      rcases hC with ⟨k₂, hObs₂, hEq₂⟩
      rw [hObsR] at hObs₂
      injection hObs₂ with hIEq hKEq
      subst hIEq
      cases i with
      | inl reqFail => exact False.elim (hNotFault True.intro)
      | inr rhs =>
        cases rhs with
        | inr reqCall =>
          have h1 := hAll 1
          change (match stepMirState body s with
            | .ret r =>
              match r with
              | .normal p => ConcreteOutcome.returned p.1 p.2 []
              | .panic => ConcreteOutcome.panicked []
              | .abort => ConcreteOutcome.aborted []
            | .tau st' => execMirConcreteFromState 0 body st'
            | .vis j k_ =>
              match j with
              | .inl reqFail =>
                match reqFail with
                | .fail fk => ConcreteOutcome.faulted fk []
              | .inr rhs_ =>
                match rhs_ with
                | .inl reqObs =>
                  ConcreteOutcome.prependEvent ⟨.inr (.inl reqObs), PUnit.unit⟩
                    (execMirConcreteFromState 0 body (k_ PUnit.unit))
                | .inr reqCall_ =>
                  match reqCall_ with
                  | .call req => ConcreteOutcome.externalCall req []) = .outOfFuel at h1
          rw [hS] at h1
          cases reqCall with
          | call _ => cases h1
        | inl reqObs =>
          cases o
          have hEqSub : ApproxEq (k PUnit.unit) (realize (kk PUnit.unit)) := by
            have hK1 := hEqK PUnit.unit
            have hK2 := hEq₂ PUnit.unit
            have hCast : k' PUnit.unit = k₂ PUnit.unit := by
              have hF : k' = k₂ := eq_of_heq hKEq
              rw [hF]
            rw [hCast] at hK1
            exact hK1.trans hK2
          have hAll₁ : ∀ fuel, execMirConcreteFromState fuel body (kk PUnit.unit) = .outOfFuel := by
            intro fuel
            have hF := hAll (fuel + 1)
            rw [execMirConcreteFromState_step_obs hS] at hF
            exact ConcreteOutcome.prependEvent_eq_outOfFuel_inv hF
          rcases ih hEqSub hAll₁ with ⟨m, s_v, hSteps, hEqV, hAllV⟩
          refine ⟨m + 1, s_v, ?_, hEqV, hAllV⟩
          change (match stepMirState body s with
            | .ret _ => none
            | .tau st' => execMirConcreteRunSteps m body st'
            | .vis i_ kk_ =>
              match i_ with
              | .inl _ => none
              | .inr rhs_ =>
                match rhs_ with
                | .inl reqObs_ =>
                  match execMirConcreteRunSteps m body (kk_ PUnit.unit) with
                  | none => none
                  | some r => some (r.1, ⟨.inr (.inl reqObs_), PUnit.unit⟩ :: r.2)
                | .inr _ => none) =
              some (s_v, (⟨.inr (.inl reqObs), PUnit.unit⟩ : Event MirEffect) :: tr₀)
          rw [hS]
          change (match execMirConcreteRunSteps m body (kk PUnit.unit) with
            | none => none
            | some r => some (r.1, (⟨.inr (.inl reqObs), PUnit.unit⟩ : Event MirEffect) :: r.2)) = _
          rw [hSteps]

/-- Pure `[propext]` ITree non-termination theorem: if concrete execution
exhausts every fuel (`∀ fuel, .outOfFuel`), NO `ReachesRet` outcome is ever
reachable in any `ApproxCoalgebra` realization. -/
theorem approx_not_reachesRet_of_all_outOfFuel
    {body : CapturedMir}
    {realize : MirExecState → ITree MirEffect MirOutcome}
    (hCoalg : ApproxCoalgebra (stepMirState body) realize)
    {s : MirExecState}
    (hAll : ∀ fuel, execMirConcreteFromState fuel body s = .outOfFuel) :
    ∀ tr out, ¬ ReachesRet (realize s) tr out := by
  intro tr out ⟨v, hR, hRet⟩
  rcases approx_reaches_steps_of_all_outOfFuel hCoalg hR (ApproxEq.refl _) hAll with
    ⟨_, s_v, _, hEqV, hAllV⟩
  have hObsR := observe_ret_of_approxEq hEqV hRet
  have hC := hCoalg s_v
  cases hS : stepMirState body s_v with
  | tau _ =>
    rw [hS] at hC
    rcases hC with ⟨_, hObsT, _⟩
    rw [hObsR] at hObsT
    cases hObsT
  | vis _ _ =>
    rw [hS] at hC
    rcases hC with ⟨_, hObsV, _⟩
    rw [hObsR] at hObsV
    cases hObsV
  | ret r =>
    have h1 := hAllV 1
    change (match stepMirState body s_v with
      | .ret r_ =>
        match r_ with
        | .normal p => ConcreteOutcome.returned p.1 p.2 []
        | .panic => ConcreteOutcome.panicked []
        | .abort => ConcreteOutcome.aborted []
      | .tau st' => execMirConcreteFromState 0 body st'
      | .vis j k_ =>
        match j with
        | .inl reqFail =>
          match reqFail with
          | .fail fk => ConcreteOutcome.faulted fk []
        | .inr rhs_ =>
          match rhs_ with
          | .inl reqObs =>
            ConcreteOutcome.prependEvent ⟨.inr (.inl reqObs), PUnit.unit⟩
              (execMirConcreteFromState 0 body (k_ PUnit.unit))
          | .inr reqCall_ =>
            match reqCall_ with
            | .call req => ConcreteOutcome.externalCall req []) = .outOfFuel at h1
    rw [hS] at h1
    cases r with
    | normal _ => cases h1
    | panic => cases h1
    | abort => cases h1

/-- Pure `[propext]` ITree safety theorem: if concrete execution exhausts every
fuel (`∀ fuel, .outOfFuel`), no reachable residual ever faults (`TreeSafe`). -/
theorem approx_treeSafe_of_all_outOfFuel
    {body : CapturedMir}
    {realize : MirExecState → ITree MirEffect MirOutcome}
    (hCoalg : ApproxCoalgebra (stepMirState body) realize)
    {s : MirExecState}
    (hAll : ∀ fuel, execMirConcreteFromState fuel body s = .outOfFuel) :
    TreeSafe (realize s) := by
  have hNoFaultNow : ∀ {u : ITree MirEffect MirOutcome} {st : MirExecState},
      ApproxEq u (realize st) →
      (∀ fuel, execMirConcreteFromState fuel body st = .outOfFuel) →
      ¬ FaultNow u := by
    intro u st hEq hAllSt ⟨u', i, k, hTau, hObsF, hIsFault⟩
    have hTauReach : ∀ {a b : ITree MirEffect MirOutcome},
        TauStar a b → Reaches a [] b := by
      intro a b hT
      induction hT with
      | refl _ => exact Reaches.refl _
      | step hO _ ih => exact Reaches.tau hO ih
    rcases approx_reaches_steps_of_all_outOfFuel hCoalg (hTauReach hTau) hEq hAllSt with
      ⟨_, s_f, _, hEqF, hAllF⟩
    rcases observe_vis_of_approxEq hEqF hObsF with ⟨_, hObsR, _⟩
    have hC := hCoalg s_f
    cases hS : stepMirState body s_f with
    | ret _ => rw [hS] at hC; rw [hObsR] at hC; cases hC
    | tau _ =>
      rw [hS] at hC
      rcases hC with ⟨_, hObsT, _⟩
      rw [hObsR] at hObsT
      cases hObsT
    | vis i₂ _ =>
      rw [hS] at hC
      rcases hC with ⟨_, hObs₂, _⟩
      rw [hObsR] at hObs₂
      injection hObs₂ with hIEq _
      subst hIEq
      cases i with
      | inr rhs =>
        cases rhs with
        | inl _ => exact hIsFault
        | inr _ => exact hIsFault
      | inl reqFail =>
        have h1 := hAllF 1
        change (match stepMirState body s_f with
          | .ret r_ =>
            match r_ with
            | .normal p => ConcreteOutcome.returned p.1 p.2 []
            | .panic => ConcreteOutcome.panicked []
            | .abort => ConcreteOutcome.aborted []
          | .tau st' => execMirConcreteFromState 0 body st'
          | .vis j k_ =>
            match j with
            | .inl reqFail_ =>
              match reqFail_ with
              | .fail fk => ConcreteOutcome.faulted fk []
            | .inr rhs_ =>
              match rhs_ with
              | .inl reqObs =>
                ConcreteOutcome.prependEvent ⟨.inr (.inl reqObs), PUnit.unit⟩
                  (execMirConcreteFromState 0 body (k_ PUnit.unit))
              | .inr reqCall_ =>
                match reqCall_ with
                | .call req => ConcreteOutcome.externalCall req []) = .outOfFuel at h1
        rw [hS] at h1
        cases reqFail with
        | fail _ => cases h1
  intro tr u hR
  rcases approx_reaches_steps_of_all_outOfFuel hCoalg hR (ApproxEq.refl _) hAll with
    ⟨_, s_u, _, hEqU, hAllU⟩
  exact hNoFaultNow hEqU hAllU

/-- Pure `[propext]` helper: along any `TauStar` chain starting from a state
that can take arbitrarily many silent `.tau` steps, the target state still can. -/
theorem approx_tauStar_preserves_infTau
    {body : CapturedMir}
    {realize : MirExecState → ITree MirEffect MirOutcome}
    (hCoalg : ApproxCoalgebra (stepMirState body) realize)
    {u v : ITree MirEffect MirOutcome} (hTau : TauStar u v) :
    ∀ {s : MirExecState},
      ApproxEq u (realize s) →
      (∀ n, ∃ s', execMirConcreteTauSteps n body s = some s') →
      ∃ s_v, ApproxEq v (realize s_v) ∧
        (∀ n, ∃ s', execMirConcreteTauSteps n body s_v = some s') := by
  induction hTau with
  | refl _ =>
    intro s hEq hInf
    exact ⟨s, hEq, hInf⟩
  | @step u₀ u₁ v₀ hObs _ ih =>
    intro s hEq hInf
    rcases hInf 1 with ⟨s₁, hOne⟩
    change (match stepMirState body s with
      | .tau st' => some st'
      | .ret _ => none
      | .vis _ _ => none) = some s₁ at hOne
    cases hS : stepMirState body s with
    | ret _ => rw [hS] at hOne; cases hOne
    | vis _ _ => rw [hS] at hOne; cases hOne
    | tau st' =>
      rw [hS] at hOne
      injection hOne with hEqS
      subst hEqS
      have hC := hCoalg s
      rw [hS] at hC
      rcases hC with ⟨t', hObsR, hEqR⟩
      rcases observe_tau_of_approxEq hEq hObs with ⟨t₁, hObsR₁, hEqT₁⟩
      rw [hObsR] at hObsR₁
      injection hObsR₁ with hTEq
      subst hTEq
      have hInf₁ : ∀ n, ∃ s', execMirConcreteTauSteps n body st' = some s' := by
        intro n
        rcases hInf (n + 1) with ⟨sm, hN⟩
        change (match stepMirState body s with
          | .tau st' => execMirConcreteTauSteps n body st'
          | .ret _ => none
          | .vis _ _ => none) = some sm at hN
        rw [hS] at hN
        exact ⟨sm, hN⟩
      exact ih (hEqT₁.trans hEqR) hInf₁

/-- Pure `[propext]` ITree non-productivity theorem (ZERO `Classical.choice`!):
a silent `.tau` lasso (`execMirConcreteRunSteps` stem followed by a non-empty
`execMirConcreteTauSteps` cycle) constructively refutes `Productive (realize s₀)`. -/
theorem approx_not_productive_of_tauCycle
    {body : CapturedMir}
    {realize : MirExecState → ITree MirEffect MirOutcome}
    (hCoalg : ApproxCoalgebra (stepMirState body) realize)
    {stemSteps k : Nat} {s₀ sLoop : MirExecState}
    {stemTr : List (Event MirEffect)}
    (hStem : execMirConcreteRunSteps stemSteps body s₀ = some (sLoop, stemTr))
    (hCycle : execMirConcreteTauSteps (k + 1) body sLoop = some sLoop) :
    ¬ Productive (realize s₀) := by
  intro hProd
  rcases execMirConcreteRunSteps_approx_reaches hCoalg hStem with ⟨uLoop, hRLoop, hEqLoop⟩
  rcases hProd stemTr uLoop hRLoop with ⟨u', hTau, hNoTau⟩
  rcases approx_tauStar_preserves_infTau hCoalg hTau hEqLoop
      (execMirConcreteTauSteps_all_of_cycle hCycle) with ⟨s', hEq', hInf'⟩
  rcases hInf' 1 with ⟨s₁, hOne⟩
  change (match stepMirState body s' with
    | .tau st' => some st'
    | .ret _ => none
    | .vis _ _ => none) = some s₁ at hOne
  cases hS : stepMirState body s' with
  | ret _ => rw [hS] at hOne; cases hOne
  | vis _ _ => rw [hS] at hOne; cases hOne
  | tau st' =>
    have hC := hCoalg s'
    rw [hS] at hC
    rcases hC with ⟨t', hObsR, _⟩
    rcases observe_tau_of_approxEq hEq'.symm hObsR with ⟨w, hObsU, _⟩
    exact hNoTau w hObsU

/-- Pure `[propext]` helper: any `execMirConcreteRunSteps` segment emitting a
non-empty trace reaches a `.vis` node via `TauStar`. -/
theorem approx_tauStar_stabilizes_of_runSteps_nonEmpty :
    ∀ {n : Nat} {body : CapturedMir}
      {realize : MirExecState → ITree MirEffect MirOutcome}
      (_hCoalg : ApproxCoalgebra (stepMirState body) realize)
      {u : ITree MirEffect MirOutcome} {s s' : MirExecState}
      {tr : List (Event MirEffect)},
      ApproxEq u (realize s) →
      execMirConcreteRunSteps n body s = some (s', tr) →
      tr ≠ [] →
      ∃ u', TauStar u u' ∧ ∀ w, u'.observe ≠ .tau w
  | 0, _, _, _, _, _, _, _, _, h, hNe => by
    injection h with hEq
    injection hEq with _ hTr
    exact False.elim (hNe hTr.symm)
  | n + 1, body, realize, hCoalg, u, s, s', tr, hEq, h, hNe => by
    change (match stepMirState body s with
      | .ret _ => none
      | .tau st' => execMirConcreteRunSteps n body st'
      | .vis i kk =>
        match i with
        | .inl _ => none
        | .inr rhs =>
          match rhs with
          | .inl reqObs =>
            match execMirConcreteRunSteps n body (kk PUnit.unit) with
            | none => none
            | some r => some (r.1, ⟨.inr (.inl reqObs), PUnit.unit⟩ :: r.2)
          | .inr _ => none) = some (s', tr) at h
    have hC := hCoalg s
    cases hS : stepMirState body s with
    | ret _ => rw [hS] at h; cases h
    | tau st' =>
      rw [hS] at h hC
      rcases hC with ⟨t', hObsR, hEqR⟩
      rcases observe_tau_of_approxEq hEq.symm hObsR with ⟨u₁, hObsU, hEqU⟩
      rcases approx_tauStar_stabilizes_of_runSteps_nonEmpty hCoalg
          (hEqU.symm.trans hEqR) h hNe with ⟨u', hTau, hStab⟩
      exact ⟨u', TauStar.step hObsU hTau, hStab⟩
    | vis i kk =>
      rw [hS] at h hC
      cases i with
      | inl _ => cases h
      | inr rhs =>
        cases rhs with
        | inr _ => cases h
        | inl reqObs =>
          rcases hC with ⟨k', hObsR, _⟩
          rcases observe_vis_of_approxEq hEq.symm hObsR with ⟨kU, hObsU, _⟩
          exact ⟨u, TauStar.refl u, fun _ hT => by rw [hObsU] at hT; cases hT⟩

private theorem list_append_ne_nil_of_right {α : Type} {xs ys : List α}
    (h : ys ≠ []) : xs ++ ys ≠ [] := by
  cases xs with
  | nil => exact h
  | cons _ _ => intro hEq; cases hEq

/-- Pure `[propext]` reactive-productivity theorem: an OBSERVABLE lasso whose
cycle emits at least one `MirObsE` event (`cycleTr ≠ []`) IS `Productive` in
every `ApproxCoalgebra` realization (formally separating reactive productivity
from finite termination). -/
theorem approx_productive_of_obsCycle
    {body : CapturedMir}
    {realize : MirExecState → ITree MirEffect MirOutcome}
    (hCoalg : ApproxCoalgebra (stepMirState body) realize)
    {stemSteps k : Nat} {s₀ sLoop : MirExecState}
    {stemTr cycleTr : List (Event MirEffect)}
    (hStem : execMirConcreteRunSteps stemSteps body s₀ = some (sLoop, stemTr))
    (hCycle : execMirConcreteRunSteps (k + 1) body sLoop = some (sLoop, cycleTr))
    (hObs : cycleTr ≠ []) :
    Productive (realize s₀) := by
  have hAllOut : ∀ fuel, execMirConcreteFromState fuel body s₀ = .outOfFuel := by
    intro fuel
    cases Nat.lt_or_ge fuel stemSteps with
    | inl hSmall => exact execMirConcreteFromState_outOfFuel_of_runSteps hStem fuel hSmall
    | inr hBig =>
      rcases Nat.exists_eq_add_of_le hBig with ⟨f', hEq⟩
      subst hEq
      rw [execMirConcreteFromState_of_runSteps hStem,
        execMirConcreteFromState_outOfFuel_of_cycle hCycle f']
      exact ConcreteOutcome.prependTrace_outOfFuel _
  have hIter : ∀ r : Nat, ∃ trR,
      execMirConcreteRunSteps (r * (k + 1)) body sLoop = some (sLoop, trR) := by
    intro r
    induction r with
    | zero =>
      rw [Nat.zero_mul]
      exact ⟨[], rfl⟩
    | succ r ih =>
      rcases ih with ⟨trR, hR⟩
      have hMul : (r + 1) * (k + 1) = r * (k + 1) + (k + 1) := Nat.succ_mul r (k + 1)
      rw [hMul]
      exact ⟨trR ++ cycleTr, execMirConcreteRunSteps_add hR hCycle⟩
  intro tr u hReach
  rcases approx_reaches_steps_of_all_outOfFuel hCoalg hReach (ApproxEq.refl _) hAllOut with
    ⟨m, s_u, hPref, hEqU, _⟩
  rcases hIter m with ⟨trM, hM⟩
  have hTotal : execMirConcreteRunSteps (stemSteps + m * (k + 1)) body s₀ =
      some (sLoop, stemTr ++ trM) :=
    execMirConcreteRunSteps_add hStem hM
  have hLe : m ≤ stemSteps + m * (k + 1) := by
    have hMLe : m ≤ m * (k + 1) := by
      rw [Nat.mul_succ]
      exact Nat.le_add_left _ _
    exact Nat.le_trans hMLe (Nat.le_add_left _ _)
  rcases Nat.exists_eq_add_of_le hLe with ⟨d, hEqN⟩
  rw [hEqN] at hTotal
  rcases execMirConcreteRunSteps_split hTotal with ⟨s₁, tr₁, tr₂, hM₁, hD, _⟩
  rw [hPref] at hM₁
  injection hM₁ with hPair
  injection hPair with hS1 _
  subst hS1
  have hNext : execMirConcreteRunSteps (d + (k + 1)) body s_u =
      some (sLoop, tr₂ ++ cycleTr) :=
    execMirConcreteRunSteps_add hD hCycle
  exact approx_tauStar_stabilizes_of_runSteps_nonEmpty hCoalg hEqU hNext
    (list_append_ne_nil_of_right hObs)

/-! ### 2d. Thin `mirTree` Divergence Wrappers (`mirTreeQuotAllowed`) -/

/-- Thin `mirTree` wrapper (`mirTreeQuotAllowed`): any run that exhausts every
fuel never reaches `.ret` in `mirStatefulTreeWithCallees`. -/
theorem execMirConcrete_not_reachesRet_of_all_outOfFuel
    {body : CapturedMir} {callees : List CapturedMir}
    {args : List Value} {mem₀ : Memory}
    (hAll : ∀ fuel, execMirConcreteWithCallees fuel body callees args mem₀ = .outOfFuel) :
    ∀ tr out, ¬ ReachesRet (mirStatefulTreeWithCallees body args mem₀ callees) tr out :=
  approx_not_reachesRet_of_all_outOfFuel (approxCoalgebra_cofix (stepMirState body)) hAll

/-- Thin `mirTree` wrapper (`mirTreeQuotAllowed`): any run that exhausts every
fuel is `TreeSafe` in `mirStatefulTreeWithCallees`. -/
theorem execMirConcrete_treeSafe_of_all_outOfFuel
    {body : CapturedMir} {callees : List CapturedMir}
    {args : List Value} {mem₀ : Memory}
    (hAll : ∀ fuel, execMirConcreteWithCallees fuel body callees args mem₀ = .outOfFuel) :
    TreeSafe (mirStatefulTreeWithCallees body args mem₀ callees) :=
  approx_treeSafe_of_all_outOfFuel (approxCoalgebra_cofix (stepMirState body)) hAll

/-- Thin `mirTree` wrapper (`mirTreeQuotAllowed`): a silent `.tau` lasso
refutes `Productive (mirStatefulTreeWithCallees ...)` (ZERO `Classical.choice`). -/
theorem execMirConcrete_not_productive_of_tauCycle
    {body : CapturedMir} {callees : List CapturedMir}
    {args : List Value} {mem₀ : Memory}
    {stemSteps k : Nat} {sLoop : MirExecState}
    {stemTr : List (Event MirEffect)}
    (hStem : execMirConcreteRunSteps stemSteps body
      (.running (initMachineStateWithMemoryAndCallees body args mem₀ callees)) =
      some (sLoop, stemTr))
    (hCycle : execMirConcreteTauSteps (k + 1) body sLoop = some sLoop) :
    ¬ Productive (mirStatefulTreeWithCallees body args mem₀ callees) :=
  approx_not_productive_of_tauCycle (approxCoalgebra_cofix (stepMirState body)) hStem hCycle

/-- Thin `mirTree` wrapper (`mirTreeQuotAllowed`): an observable lasso emitting
at least one `MirObsE` event per cycle IS `Productive`. -/
theorem execMirConcrete_productive_of_obsCycle
    {body : CapturedMir} {callees : List CapturedMir}
    {args : List Value} {mem₀ : Memory}
    {stemSteps k : Nat} {sLoop : MirExecState}
    {stemTr cycleTr : List (Event MirEffect)}
    (hStem : execMirConcreteRunSteps stemSteps body
      (.running (initMachineStateWithMemoryAndCallees body args mem₀ callees)) =
      some (sLoop, stemTr))
    (hCycle : execMirConcreteRunSteps (k + 1) body sLoop = some (sLoop, cycleTr))
    (hObs : cycleTr ≠ []) :
    Productive (mirStatefulTreeWithCallees body args mem₀ callees) :=
  approx_productive_of_obsCycle (approxCoalgebra_cofix (stepMirState body))
    hStem hCycle hObs

/-! ### 2e. General `ModularClaim` `ApproxEq` Interpreter Bridge (Branching/Observable & Faulting Bodies) -/

/-- Project a concrete `MirEffect` observation trace into `MirClosedEffect`
via `List.foldr` with exhaustive explicit matches (zero `._unsafe_rec`,
zero `_sparseCasesOn`), mapping every `MirObsE` event `.inr (.inl reqObs)`
to `.inr reqObs`. -/
def closeMirObsTrace (tr : List (Event MirEffect)) :
    List (Event MirClosedEffect) :=
  tr.foldr
    (fun ev rest =>
      match ev.1 with
      | .inl _ => rest
      | .inr rhs =>
        match rhs with
        | .inl reqObs => ⟨.inr reqObs, PUnit.unit⟩ :: rest
        | .inr _ => rest)
    []

/-- Pure `[propext]` interpreter bridge for arbitrary branching/looping concrete
runs: if `execMirConcreteFromState` returns `(retVal, mem', tr)` (which emits
only `.tau` and `MirObsE` events, never `MirCallE`), then ANY `ApproxCoalgebra`
realization of `ITree.interpStep h` reaches `.normal (retVal, mem')` along
`closeMirObsTrace tr` whenever `h` maps every `MirObsE` request to a visible
closed-effect observation followed by `.ret PUnit.unit`. -/
theorem approx_interp_reachesRet_of_execReturn
    {body : CapturedMir}
    {h : (i : MirEffect.I) → ITree MirClosedEffect (MirEffect.O i)}
    {realize : MirExecState → ITree MirEffect MirOutcome}
    {realizeI : ITree.InterpCarrier MirEffect MirClosedEffect MirOutcome →
      ITree MirClosedEffect MirOutcome}
    (hCoalg : ApproxCoalgebra (stepMirState body) realize)
    (hCoalgI : ApproxCoalgebra (ITree.interpStep h) realizeI)
    (hEmit : ∀ reqObs : MirObsE.I,
      ∃ k₂ : PUnit → ITree MirClosedEffect PUnit,
        (h (.inr (.inl reqObs))).observe = .vis (.inr reqObs) k₂ ∧
        (k₂ PUnit.unit).observe = .ret PUnit.unit) :
    ∀ {fuel : Nat} {st : MirExecState} {t : ITree MirEffect MirOutcome}
      {retVal : Value} {mem' : Memory} {tr : List (Event MirEffect)},
      ApproxEq t (realize st) →
      execMirConcreteFromState fuel body st = .returned retVal mem' tr →
      ReachesRet (realizeI (.inl t)) (closeMirObsTrace tr)
        (.normal (retVal, mem'))
  | 0, _, _, _, _, _, _, hExec => by cases hExec
  | fuel' + 1, st, t, retVal, mem', tr, hEqT, hExec => by
    change (match stepMirState body st with
      | .ret out =>
        match out with
        | .normal p => ConcreteOutcome.returned p.1 p.2 []
        | .panic => ConcreteOutcome.panicked []
        | .abort => ConcreteOutcome.aborted []
      | .tau st' => execMirConcreteFromState fuel' body st'
      | .vis i kk =>
        match i with
        | .inl reqFail =>
          match reqFail with
          | .fail fk => ConcreteOutcome.faulted fk []
        | .inr rhs =>
          match rhs with
          | .inl reqObs =>
            ConcreteOutcome.prependEvent
              (⟨.inr (.inl reqObs), PUnit.unit⟩ : Event MirEffect)
              (execMirConcreteFromState fuel' body (kk PUnit.unit))
          | .inr reqCall =>
            match reqCall with
            | .call req => ConcreteOutcome.externalCall req []) = .returned retVal mem' tr at hExec
    have hC := hCoalg st
    have hCI := hCoalgI (.inl t)
    dsimp only [ITree.interpStep] at hCI
    cases hStep : stepMirState body st with
    | ret out =>
      rw [hStep] at hExec hC
      cases out with
      | normal p =>
        injection hExec with hV hM hTr
        subst hV; subst hM; subst hTr
        have hObsT : t.observe = .ret (.normal (p.1, p.2)) :=
          observe_ret_of_approxEq hEqT.symm hC
        rw [hObsT] at hCI
        exact ⟨realizeI (.inl t), Reaches.refl _, hCI⟩
      | panic => cases hExec
      | abort => cases hExec
    | tau st' =>
      rw [hStep] at hExec hC
      rcases hC with ⟨tR, hObsR, hEqR⟩
      rcases observe_tau_of_approxEq hEqT.symm hObsR with ⟨t', hObsT, hEqT'⟩
      rw [hObsT] at hCI
      rcases hCI with ⟨uI, hObsI, hEqI⟩
      have hSub :=
        approx_interp_reachesRet_of_execReturn hCoalg hCoalgI hEmit
          (hEqT'.symm.trans hEqR) hExec
      rcases reachesRet_of_approxEq hEqI.symm hSub with ⟨w, hR, hW⟩
      exact ⟨w, Reaches.tau hObsI hR, hW⟩
    | vis i kk =>
      rw [hStep] at hExec hC
      cases i with
      | inl reqFail =>
        cases reqFail with
        | fail _ => cases hExec
      | inr rhs =>
        cases rhs with
        | inr reqCall =>
          cases reqCall with
          | call _ => cases hExec
        | inl reqObs =>
          dsimp only at hExec
          rcases hC with ⟨kR, hObsR, hEqKR⟩
          rcases observe_vis_of_approxEq hEqT.symm hObsR with ⟨kT, hObsT, hEqKT⟩
          cases hSubExec : execMirConcreteFromState fuel' body (kk PUnit.unit) with
          | returned rv' m' tr' =>
            rw [hSubExec] at hExec
            injection hExec with hV hM hTr
            subst hV; subst hM; subst hTr
            rcases hEmit reqObs with ⟨k₂, hObsH, hObsK2⟩
            rw [hObsT] at hCI
            dsimp only at hCI
            rw [hObsH] at hCI
            dsimp only at hCI
            rcases hCI with ⟨kI, hObsI, hEqKI⟩
            let reqI : MirEffect.I := Sum.inr (Sum.inl reqObs : (SumE MirObsE MirCallE).I)
            have hCI2 := hCoalgI (.inr ⟨reqI, k₂ PUnit.unit, kT⟩)
            dsimp only [ITree.interpStep] at hCI2
            have hObsK2' :
                @ITree.observe MirClosedEffect (MirEffect.O reqI) (k₂ PUnit.unit) =
                  @ITreeF.ret MirClosedEffect (MirEffect.O reqI)
                    (ITree MirClosedEffect (MirEffect.O reqI)) PUnit.unit := hObsK2
            rw [hObsK2'] at hCI2
            dsimp only at hCI2
            rcases hCI2 with ⟨u2, hObs2, hEq2⟩
            have hSub :=
              approx_interp_reachesRet_of_execReturn hCoalg hCoalgI hEmit
                ((hEqKT PUnit.unit).symm.trans (hEqKR PUnit.unit)) hSubExec
            have hRetFrom2 : ReachesRet u2 (closeMirObsTrace tr')
                (.normal (rv', m')) :=
              reachesRet_of_approxEq hEq2.symm hSub
            have hRetFromInr :
                ReachesRet (realizeI (.inr ⟨reqI, k₂ PUnit.unit, kT⟩))
                  (closeMirObsTrace tr') (.normal (rv', m')) := by
              rcases hRetFrom2 with ⟨w, hRw, hW⟩
              exact ⟨w, Reaches.tau hObs2 hRw, hW⟩
            rcases reachesRet_of_approxEq (hEqKI PUnit.unit).symm hRetFromInr with
              ⟨w', hRw', hW'⟩
            exact ⟨w', Reaches.vis hObsI (fun hF => hF) PUnit.unit hRw', hW'⟩
          | panicked _ => rw [hSubExec] at hExec; cases hExec
          | aborted _ => rw [hSubExec] at hExec; cases hExec
          | faulted _ _ => rw [hSubExec] at hExec; cases hExec
          | externalCall _ _ => rw [hSubExec] at hExec; cases hExec
          | outOfFuel => rw [hSubExec] at hExec; cases hExec

/-- Pure `[propext]` interpreter bridge for operational faults: if
`execMirConcreteFromState` faults with `.faulted fk tr`, then ANY
`ApproxCoalgebra` realization of `ITree.interpStep h` reaches a `MirFailE`
fault (hence `¬ TreeSafe`) whenever `h` preserves `MirObsE` and `MirFailE`. -/
theorem approx_interp_not_treeSafe_of_execFault
    {body : CapturedMir}
    {h : (i : MirEffect.I) → ITree MirClosedEffect (MirEffect.O i)}
    {realize : MirExecState → ITree MirEffect MirOutcome}
    {realizeI : ITree.InterpCarrier MirEffect MirClosedEffect MirOutcome →
      ITree MirClosedEffect MirOutcome}
    (hCoalg : ApproxCoalgebra (stepMirState body) realize)
    (hCoalgI : ApproxCoalgebra (ITree.interpStep h) realizeI)
    (hFail : ∀ fk : FailureKind,
      ∃ k₂ : PEmpty → ITree MirClosedEffect PEmpty,
        (h (.inl (.fail fk))).observe = .vis (.inl (.fail fk)) k₂)
    (hEmit : ∀ reqObs : MirObsE.I,
      ∃ k₂ : PUnit → ITree MirClosedEffect PUnit,
        (h (.inr (.inl reqObs))).observe = .vis (.inr reqObs) k₂ ∧
        (k₂ PUnit.unit).observe = .ret PUnit.unit) :
    ∀ {fuel : Nat} {st : MirExecState} {t : ITree MirEffect MirOutcome}
      {fk : FailureKind} {tr : List (Event MirEffect)},
      ApproxEq t (realize st) →
      execMirConcreteFromState fuel body st = .faulted fk tr →
      ¬ TreeSafe (realizeI (.inl t))
  | 0, _, _, _, _, _, hExec => by cases hExec
  | fuel' + 1, st, t, fk, tr, hEqT, hExec => by
    change (match stepMirState body st with
      | .ret out =>
        match out with
        | .normal p => ConcreteOutcome.returned p.1 p.2 []
        | .panic => ConcreteOutcome.panicked []
        | .abort => ConcreteOutcome.aborted []
      | .tau st' => execMirConcreteFromState fuel' body st'
      | .vis i kk =>
        match i with
        | .inl reqFail =>
          match reqFail with
          | .fail fk' => ConcreteOutcome.faulted fk' []
        | .inr rhs =>
          match rhs with
          | .inl reqObs =>
            ConcreteOutcome.prependEvent
              (⟨.inr (.inl reqObs), PUnit.unit⟩ : Event MirEffect)
              (execMirConcreteFromState fuel' body (kk PUnit.unit))
          | .inr reqCall =>
            match reqCall with
            | .call req => ConcreteOutcome.externalCall req []) = .faulted fk tr at hExec
    have hC := hCoalg st
    have hCI := hCoalgI (.inl t)
    dsimp only [ITree.interpStep] at hCI
    cases hStep : stepMirState body st with
    | ret out =>
      rw [hStep] at hExec
      cases out <;> cases hExec
    | tau st' =>
      rw [hStep] at hExec hC
      rcases hC with ⟨tR, hObsR, hEqR⟩
      rcases observe_tau_of_approxEq hEqT.symm hObsR with ⟨t', hObsT, hEqT'⟩
      rw [hObsT] at hCI
      rcases hCI with ⟨uI, hObsI, hEqI⟩
      have hSub :=
        approx_interp_not_treeSafe_of_execFault hCoalg hCoalgI hFail hEmit
          (hEqT'.symm.trans hEqR) hExec
      intro hSafe
      apply hSub
      refine treeSafe_of_approxEq hEqI ?_
      intro tr' u' hR'
      exact hSafe tr' u' (Reaches.tau hObsI hR')
    | vis i kk =>
      rw [hStep] at hExec hC
      cases i with
      | inl reqFail =>
        cases reqFail with
        | fail fk' =>
          injection hExec with hFk _
          subst hFk
          rcases hC with ⟨_, hObsR, _⟩
          rcases observe_vis_of_approxEq hEqT.symm hObsR with ⟨kT, hObsT, _⟩
          rcases hFail fk' with ⟨k₂, hObsH⟩
          rw [hObsT] at hCI
          dsimp only at hCI
          rw [hObsH] at hCI
          dsimp only at hCI
          rcases hCI with ⟨kI, hObsI, _⟩
          intro hSafe
          exact hSafe [] (realizeI (.inl t)) (Reaches.refl _)
            ⟨realizeI (.inl t), .inl (.fail fk'), kI, TauStar.refl _, hObsI, True.intro⟩
      | inr rhs =>
        cases rhs with
        | inr reqCall =>
          cases reqCall with
          | call _ => cases hExec
        | inl reqObs =>
          dsimp only at hExec
          rcases hC with ⟨kR, hObsR, hEqKR⟩
          rcases observe_vis_of_approxEq hEqT.symm hObsR with ⟨kT, hObsT, hEqKT⟩
          cases hSubExec : execMirConcreteFromState fuel' body (kk PUnit.unit) with
          | faulted fk' tr' =>
            rw [hSubExec] at hExec
            injection hExec with hFk _
            subst hFk
            rcases hEmit reqObs with ⟨k₂, hObsH, hObsK2⟩
            rw [hObsT] at hCI
            dsimp only at hCI
            rw [hObsH] at hCI
            dsimp only at hCI
            rcases hCI with ⟨kI, hObsI, hEqKI⟩
            let reqI : MirEffect.I := Sum.inr (Sum.inl reqObs : (SumE MirObsE MirCallE).I)
            have hCI2 := hCoalgI (.inr ⟨reqI, k₂ PUnit.unit, kT⟩)
            dsimp only [ITree.interpStep] at hCI2
            have hObsK2' :
                @ITree.observe MirClosedEffect (MirEffect.O reqI) (k₂ PUnit.unit) =
                  @ITreeF.ret MirClosedEffect (MirEffect.O reqI)
                    (ITree MirClosedEffect (MirEffect.O reqI)) PUnit.unit := hObsK2
            rw [hObsK2'] at hCI2
            dsimp only at hCI2
            rcases hCI2 with ⟨u2, hObs2, hEq2⟩
            have hSub :=
              approx_interp_not_treeSafe_of_execFault hCoalg hCoalgI hFail hEmit
                ((hEqKT PUnit.unit).symm.trans (hEqKR PUnit.unit)) hSubExec
            intro hSafe
            apply hSub
            refine treeSafe_of_approxEq hEq2 ?_
            intro tr' u' hR'
            have hSafeInr : TreeSafe (realizeI (.inr ⟨reqI, k₂ PUnit.unit, kT⟩)) := by
              refine treeSafe_of_approxEq (hEqKI PUnit.unit) ?_
              intro tr'' u'' hR''
              exact hSafe (⟨.inr reqObs, PUnit.unit⟩ :: tr'') u''
                (Reaches.vis hObsI (fun hF => hF) PUnit.unit hR'')
            exact hSafeInr tr' u' (Reaches.tau hObs2 hR')
          | returned _ _ _ => rw [hSubExec] at hExec; cases hExec
          | panicked _ => rw [hSubExec] at hExec; cases hExec
          | aborted _ => rw [hSubExec] at hExec; cases hExec
          | externalCall _ _ => rw [hSubExec] at hExec; cases hExec
          | outOfFuel => rw [hSubExec] at hExec; cases hExec

/-- Eliminator for one unfolded layer of `CoInd.fold` without calling
`CoInd.unfold_fold`, `CoInd.approx_eq`, or `funext` (thin `CoInd.fold` wrapper
parallel to `elim_cofix_unfold`). -/
theorem elim_fold_unfold {E : Effect.{u}} {R : Type u}
    {v : (ITreeP E R).Obj (ITree E R)}
    (Q : ITree E R → Prop)
    (h : ∀ (ch' : (ITreeP E R).B v.head → ITree E R),
      (∀ b, ApproxEq (ch' b) (v.child b)) →
      (CoInd.unfold (CoInd.fold v) : (ITreeP E R).Obj (ITree E R)) =
        ⟨v.head, ch'⟩ →
      Q (CoInd.fold v)) :
    Q (CoInd.fold v) :=
  h (CoInd.unfold (CoInd.fold v)).child
    (fun _ n => match n with | 0 => rfl | _ + 1 => rfl)
    rfl

/-- Thin `mirHandledTreeWithCallees` wrapper (`mirTreeQuotAllowed` +
`modularFoldOnly`): any concrete normal return (including branching/looping
runs with non-empty `MirObsE` traces!) reaches `.normal (retVal, mem')` under
EVERY `ExternalCallHandler h` (ZERO `funext`, ZERO `Classical.choice`). -/
theorem execMirConcrete_handled_reachesRet
    {fuel : Nat} {body : CapturedMir} {callees : List CapturedMir}
    {args : List Value} {mem₀ : Memory} {retVal : Value} {mem' : Memory}
    {tr : List (Event MirEffect)} (h : ExternalCallHandler)
    (hExec : execMirConcreteWithCallees fuel body callees args mem₀ =
      .returned retVal mem' tr) :
    ReachesRet (mirHandledTreeWithCallees body args mem₀ callees h)
      (closeMirObsTrace tr) (.normal (retVal, mem')) := by
  have hEmit : ∀ reqObs : MirObsE.I,
      ∃ k₂ : PUnit → ITree MirClosedEffect PUnit,
        (handleMirExternalCalls h (.inr (.inl reqObs))).observe = .vis (.inr reqObs) k₂ ∧
        (k₂ PUnit.unit).observe = .ret PUnit.unit := by
    intro reqObs
    cases reqObs with
    | emit obs =>
      dsimp only [handleMirExternalCalls, ITree.emit, ITree.triggerSub, ITree.vis, ITree.fold]
      apply elim_fold_unfold (E := MirClosedEffect) (R := PUnit) (Q := fun t =>
        ∃ k₂ : PUnit → ITree MirClosedEffect PUnit,
          t.observe = .vis (Sum.inr (.emit obs)) k₂ ∧
          (k₂ PUnit.unit).observe = .ret PUnit.unit)
      intro ch' hCh hUnf
      refine ⟨ch', ?_, ?_⟩
      · dsimp only [ITree.observe]; rw [hUnf]; rfl
      · exact observe_ret_of_approxEq (hCh PUnit.unit).symm rfl
  exact approx_interp_reachesRet_of_execReturn
    (approxCoalgebra_cofix (stepMirState body))
    (approxCoalgebra_cofix (ITree.interpStep (handleMirExternalCalls h)))
    hEmit (ApproxEq.refl _) hExec

/-- Thin `mirHandledTreeWithCallees` wrapper (`mirTreeQuotAllowed` +
`modularFoldOnly`): any concrete operational fault refutes `TreeSafe` of
`mirHandledTreeWithCallees` under EVERY `ExternalCallHandler h` (ZERO `funext`,
ZERO `Classical.choice`). -/
theorem execMirConcrete_handled_not_treeSafe
    {fuel : Nat} {body : CapturedMir} {callees : List CapturedMir}
    {args : List Value} {mem₀ : Memory} {fk : FailureKind}
    {tr : List (Event MirEffect)} (h : ExternalCallHandler)
    (hExec : execMirConcreteWithCallees fuel body callees args mem₀ =
      .faulted fk tr) :
    ¬ TreeSafe (mirHandledTreeWithCallees body args mem₀ callees h) := by
  have hEmit : ∀ reqObs : MirObsE.I,
      ∃ k₂ : PUnit → ITree MirClosedEffect PUnit,
        (handleMirExternalCalls h (.inr (.inl reqObs))).observe = .vis (.inr reqObs) k₂ ∧
        (k₂ PUnit.unit).observe = .ret PUnit.unit := by
    intro reqObs
    cases reqObs with
    | emit obs =>
      dsimp only [handleMirExternalCalls, ITree.emit, ITree.triggerSub, ITree.vis, ITree.fold]
      apply elim_fold_unfold (E := MirClosedEffect) (R := PUnit) (Q := fun t =>
        ∃ k₂ : PUnit → ITree MirClosedEffect PUnit,
          t.observe = .vis (Sum.inr (.emit obs)) k₂ ∧
          (k₂ PUnit.unit).observe = .ret PUnit.unit)
      intro ch' hCh hUnf
      refine ⟨ch', ?_, ?_⟩
      · dsimp only [ITree.observe]; rw [hUnf]; rfl
      · exact observe_ret_of_approxEq (hCh PUnit.unit).symm rfl
  have hFail : ∀ fk' : FailureKind,
      ∃ k₂ : PEmpty → ITree MirClosedEffect PEmpty,
        (handleMirExternalCalls h (.inl (.fail fk'))).observe = .vis (.inl (.fail fk')) k₂ := by
    intro fk'
    have hBindVis : ∀ {R S : Type} {t : ITree MirClosedEffect R}
        {k : R → ITree MirClosedEffect S} {i : MirClosedEffect.I}
        {c : MirClosedEffect.O i → ITree MirClosedEffect R},
        t.observe = .vis i c →
        ∃ k₂ : MirClosedEffect.O i → ITree MirClosedEffect S,
          (ITree.bind t k).observe = .vis i k₂ := by
      intro R S t k i c hObs
      dsimp only [ITree.bind, ITree.cofix]
      apply elim_cofix_unfold (E := MirClosedEffect) (R := S) (Q := fun u =>
        ∃ k₂ : MirClosedEffect.O i → ITree MirClosedEffect S, u.observe = .vis i k₂)
      intro ch' hCh hUnf
      generalize hW : CoInd.cofix _ (Sum.inl t) = w at hUnf ⊢
      dsimp only [ITree.observe]
      rw [hUnf]
      clear hW hUnf hCh
      dsimp only at ch' ⊢
      generalize hT : t.observe = ot at ch' hObs ⊢
      subst hObs
      exact ⟨ch', rfl⟩
    let failReq : (FailE FailureKind).I := FailReq.fail fk'
    have hTrig : ∃ kT : MirClosedEffect.O (.inl (.fail fk')) → ITree MirClosedEffect ((FailE FailureKind).O failReq),
        (ITree.triggerSub (Sub := FailE FailureKind) (E := MirClosedEffect) failReq).observe =
          .vis (.inl (.fail fk')) kT := by
      dsimp only [ITree.triggerSub, ITree.vis, ITree.fold]
      apply elim_fold_unfold (E := MirClosedEffect) (R := (FailE FailureKind).O failReq)
        (Q := fun t =>
          ∃ kT : MirClosedEffect.O (.inl (.fail fk')) → ITree MirClosedEffect ((FailE FailureKind).O failReq),
            t.observe = .vis (Sum.inl (.fail fk')) kT)
      intro ch' _ hUnf
      exact ⟨ch', by dsimp only [ITree.observe]; rw [hUnf]; rfl⟩
    rcases hTrig with ⟨kT, hObsTrig⟩
    dsimp only [handleMirExternalCalls, ITree.fail, Bind.bind, Monad.toBind]
    exact hBindVis hObsTrig
  exact approx_interp_not_treeSafe_of_execFault
    (approxCoalgebra_cofix (stepMirState body))
    (approxCoalgebra_cofix (ITree.interpStep (handleMirExternalCalls h)))
    hFail hEmit (ApproxEq.refl _) hExec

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

/-- Check that every body in `bs` satisfies `CapturedMir.wellFormed` via
`List.foldr` (zero `._unsafe_rec`). -/
def allBodiesWellFormed (bs : List CapturedMir) : Bool :=
  bs.foldr (fun b rest => b.wellFormed && rest) true

/-- Check whether `target` equals any `Nat` in `xs` via `List.foldr`. -/
def hasNat (target : Nat) (xs : List Nat) : Bool :=
  xs.foldr (fun x rest => Nat.beq x target || rest) false

/-- Check whether `target` equals any `BorrowEntry.tag` in `borrows` via
`List.foldr` (zero `._unsafe_rec`). -/
def hasBorrowTag (target : Nat) (borrows : List BorrowEntry) : Bool :=
  borrows.foldr (fun b rest => Nat.beq b.tag target || rest) false

/-- Check whether `target` equals any `CapturedAllocation.allocId` in `globals`
via `List.foldr` (zero `._unsafe_rec`). -/
def hasGlobalAllocId (target : Nat) (globals : List CapturedAllocation) : Bool :=
  globals.foldr (fun g rest => Nat.beq g.allocId target || rest) false

/-- Root-entry Tree Borrows table consistency via `List.foldl` (zero
`._unsafe_rec`): every entry has `0 < tag < nextTag` (preventing reserved-tag
and fresh-tag collisions when the body creates references), sits at root frame
depth `0` (since `callStack = []`), carries only historical returned-call
protectors `0 < p < nextProtector` if any (preventing phantom protectors
`p ≥ nextProtector` from colliding with future `RetagKind.fnEntry` allocations
without over-restricting historical returned-call borrows), obeys the strict
creation-order DAG invariant `0 < parentTag < tag` pointing to an existing
entry in `borrows` (ruling out self-loops, multi-node cycles, future parents,
and dangling parents), and carries a pairwise-distinct tag. -/
def borrowsWellFormed (borrows : List BorrowEntry)
    (nextTag nextProtector : Nat) : Bool :=
  (borrows.foldl
    (fun (st : Bool × List Nat) (b : BorrowEntry) =>
      let protOk :=
        match b.protector with
        | .none => true
        | .some p => Nat.blt 0 p && Nat.blt p nextProtector
      let parentOk :=
        match b.parentTag with
        | .none => true
        | .some p =>
          Nat.blt 0 p && Nat.blt p b.tag && hasBorrowTag p borrows
      let ok := st.1 &&
        Nat.blt 0 b.tag &&
        Nat.blt b.tag nextTag &&
        Nat.beq b.targetFrameDepth 0 &&
        protOk &&
        parentOk &&
        !(hasNat b.tag st.2)
      (ok, b.tag :: st.2))
    (true, [])).1

/-- Root-frame borrow disjointness: caller-owned referent slots live at
`targetLocal ≥ nLocals` (matching `Memory.callerLocals` indexing), preventing
an entry `Memory` from smuggling pre-existing borrows targeting the root
function's own unallocated stack locals `0 .. nLocals - 1`. -/
def borrowsDisjointFromRootLocals (borrows : List BorrowEntry) (nLocals : Nat) : Bool :=
  borrows.foldr (fun b rest => Nat.ble nLocals b.targetLocal && rest) true

/-- Root-entry global allocation table consistency via `List.foldl` (zero
`._unsafe_rec`): every allocation has `allocId < nextAllocId` and pairwise
distinct `allocId`s. -/
def globalsWellFormed (globals : List CapturedAllocation) (nextAllocId : Nat) : Bool :=
  (globals.foldl
    (fun (st : Bool × List Nat) (g : CapturedAllocation) =>
      let ok := st.1 && Nat.blt g.allocId nextAllocId && !(hasNat g.allocId st.2)
      (ok, g.allocId :: st.2))
    (true, [])).1

/-- Root-entry exposed-provenance consistency via `List.foldr` (zero
`._unsafe_rec`): every pre-entry `id ∈ exposedAllocIds` must refer to a genuine
existing caller borrow tag in `borrows` or an existing global allocation in
`globals` (including `allocId = 0` when present in `globals`), blocking
smuggled/future IDs that would otherwise fabricate pointer provenance under
`CastKind.pointerWithExposedProvenance`. -/
def exposedAllocIdsWellFormed (exposed : List Nat)
    (borrows : List BorrowEntry) (globals : List CapturedAllocation) : Bool :=
  exposed.foldr
    (fun id rest =>
      (hasBorrowTag id borrows || hasGlobalAllocId id globals) && rest)
    true

/-- Root-frame memory admissibility: prevents smuggling a foreign `activeCallee`,
suspended `callStack`, unclosed `activeProtectors`, an undeclared `callees`
table, a cleared `rootUnwindCeiling` (which turns defined root panics into
spurious `.faulted .ub`!), pre-seeded `fnPtrs`, zero `nextTag`/`nextProtector`,
phantom-protector / cyclic-or-future-parent / colliding `borrows`, colliding
`globals`/`nextAllocId`, or fabricated `exposedAllocIds` into a root
`CapturedMir` entry state, while preserving every operationally reachable
root-call state (including historical returned-call protectors `0 < p < nextProtector`
and legitimately exposed global `allocId = 0`). -/
def RootEntryMemory (mem : Memory) : Prop :=
  mem.activeCallee = none ∧
  mem.callStack = [] ∧
  mem.activeProtectors = [] ∧
  mem.callees = [] ∧
  mem.rootUnwindCeiling = true ∧
  mem.fnPtrs = [] ∧
  Nat.blt 0 mem.nextTag = true ∧
  Nat.blt 0 mem.nextProtector = true ∧
  borrowsWellFormed mem.borrows mem.nextTag mem.nextProtector = true ∧
  globalsWellFormed mem.globals mem.nextAllocId = true ∧
  exposedAllocIdsWellFormed mem.exposedAllocIds mem.borrows mem.globals = true

/-- Program static image intactness (`BMC-Agent` counterexample realism): every
IMMUTABLE captured allocation of the body (`Mutability.not`: a `static` or
promoted constant without interior mutability) is present in the entry
`globals` byte-for-byte, and every MUTABLE one (`static mut`, or a `static`
with interior mutability) is present with intact `mutability = .mut`,
allocation byte-length (`length g.bytes = length a.bytes`), and `align`
(while allowing arbitrary mutated byte contents). Structural via `@List.rec`
(zero `._unsafe_rec`), so it reduces to `True` for bodies without statics.

Without immutable-byte intactness, tampering a `static` makes a correct body
return the wrong value; without mutable-static metadata intactness, flipping
`.mut` to `.not` or truncating `bytes` makes a correct body holding `&mut STAT`
fault with `.faulted .ub` on `StatementKind.retag` or place dereference. -/
noncomputable def StaticsIntact (allocs globals : List CapturedAllocation) : Prop :=
  @List.rec CapturedAllocation (fun _ => Prop) True
    (fun a _ rest =>
      (match a.mutability with
       | .not => lookupGlobalAlloc globals a.allocId = some a
       | .mut =>
         match lookupGlobalAlloc globals a.allocId with
         | none => False
         | some g =>
           g.mutability = .mut ∧
           Trusted.Sequence.length g.bytes = Trusted.Sequence.length a.bytes ∧
           g.align = a.align) ∧ rest)
    allocs

/-- Interprocedural static image intactness across a list of `CapturedMir`
bodies (`@List.rec`, zero `._unsafe_rec`): every body's static allocations
satisfy `StaticsIntact` in `globals`. Reduces to `True` when `bodies = []`. -/
noncomputable def AllStaticsIntact (bodies : List CapturedMir)
    (globals : List CapturedAllocation) : Prop :=
  @List.rec CapturedMir (fun _ => Prop) True
    (fun b _ rest => StaticsIntact b.allocations globals ∧ rest)
    bodies

/-- Body-relative root-frame memory admissibility: extends `RootEntryMemory`
with exact `traitImpls` matching `body.traitImpls` (preventing smuggled trait
impls when `callees = []`), caller-local disjointness
(`targetLocal ≥ body.localDecls.length`), and `StaticsIntact body.allocations`. -/
def RootEntryMemoryFor (body : CapturedMir) (mem : Memory) : Prop :=
  RootEntryMemory mem ∧
  mem.traitImpls = body.traitImpls ∧
  borrowsDisjointFromRootLocals mem.borrows
    (Trusted.Sequence.length body.localDecls) = true ∧
  StaticsIntact body.allocations mem.globals

/-- Program-relative root-frame memory admissibility: extends
`RootEntryMemoryFor body mem` with `AllStaticsIntact callees mem.globals`,
preventing an entry memory from omitting or tampering a linked callee's static
allocations. Reduces to `RootEntryMemoryFor body mem ∧ True` when `callees = []`. -/
def RootEntryMemoryForProgram (body : CapturedMir) (callees : List CapturedMir)
    (mem : Memory) : Prop :=
  RootEntryMemoryFor body mem ∧ AllStaticsIntact callees mem.globals

/-- Lift `RootEntryMemoryFor body mem` to `RootEntryMemoryForProgram body [] mem`. -/
theorem rootEntryMemoryForProgram_nil {body : CapturedMir} {mem : Memory}
    (h : RootEntryMemoryFor body mem) :
    RootEntryMemoryForProgram body [] mem :=
  ⟨h, True.intro⟩

/-- Under `RootEntryMemory`, the callee code table of the initial machine state
is exactly the declared `callees` list. -/
theorem rootEntryMemory_effective_callees
    {body : CapturedMir} {callees : List CapturedMir} {args : List Value}
    {mem : Memory} (hRoot : RootEntryMemory mem) :
    (initMachineStateWithMemoryAndCallees body args mem callees).memory.callees =
      callees := by
  cases callees with
  | nil => exact hRoot.2.2.2.1
  | cons _ _ => rfl

/-- Under `RootEntryMemoryFor body`, the trait-impl table of the initial machine
state is always `body.traitImpls` regardless of whether `callees` is empty. -/
theorem rootEntryMemoryFor_effective_traitImpls
    {body : CapturedMir} {callees : List CapturedMir} {args : List Value}
    {mem : Memory} (hRoot : RootEntryMemoryFor body mem) :
    (initMachineStateWithMemoryAndCallees body args mem callees).memory.traitImpls =
      body.traitImpls := by
  cases callees with
  | nil => exact hRoot.2.1
  | cons _ _ => rfl

/-- `initMemoryOfBody body` satisfies `RootEntryMemoryFor body` whenever
`body.allocations` has well-formed unique `allocId`s below its length and
intact static entries. -/
theorem rootEntryMemoryFor_initMemoryOfBody
    {body : CapturedMir}
    (hGlobals : globalsWellFormed body.allocations
      (Trusted.Sequence.length body.allocations) = true)
    (hStatics : StaticsIntact body.allocations body.allocations) :
    RootEntryMemoryFor body (initMemoryOfBody body) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hGlobals, rfl⟩, rfl, rfl, hStatics⟩

/-- An entry memory whose immutable static image differs from the body's
captured allocation is NOT a valid root entry for that body. -/
theorem not_rootEntryMemoryFor_of_tampered_static
    {body : CapturedMir} {mem : Memory} {a : CapturedAllocation}
    {rest : List CapturedAllocation}
    (hAllocs : body.allocations = a :: rest)
    (hImm : a.mutability = .not)
    (hTampered : lookupGlobalAlloc mem.globals a.allocId ≠ some a) :
    ¬ RootEntryMemoryFor body mem := by
  intro hRoot
  have hS : StaticsIntact (a :: rest) mem.globals := hAllocs ▸ hRoot.2.2.2
  have hHead := hS.1
  rw [hImm] at hHead
  exact hTampered hHead

/-- An entry memory that corrupts a mutable static's mutability, byte-length,
or alignment (or omits it) is NOT a valid root entry for that body. -/
theorem not_rootEntryMemoryFor_of_corrupt_mut_static
    {body : CapturedMir} {mem : Memory} {a : CapturedAllocation}
    {rest : List CapturedAllocation}
    (hAllocs : body.allocations = a :: rest)
    (hMut : a.mutability = .mut)
    (hCorrupt :
      match lookupGlobalAlloc mem.globals a.allocId with
      | none => True
      | some g =>
        ¬ (g.mutability = .mut ∧
           Trusted.Sequence.length g.bytes = Trusted.Sequence.length a.bytes ∧
           g.align = a.align)) :
    ¬ RootEntryMemoryFor body mem := by
  intro hRoot
  have hS : StaticsIntact (a :: rest) mem.globals := hAllocs ▸ hRoot.2.2.2
  have hHead := hS.1
  rw [hMut] at hHead
  cases hLk : lookupGlobalAlloc mem.globals a.allocId with
  | none =>
    rw [hLk] at hHead
    exact hHead
  | some g =>
    rw [hLk] at hHead hCorrupt
    exact hCorrupt hHead

/-- An entry memory whose globals omit or tamper a linked callee's immutable
static is NOT a valid program root entry for `(body, callees)`. -/
theorem not_rootEntryMemoryForProgram_of_tampered_callee_static
    {body c : CapturedMir} {callees restCallees : List CapturedMir}
    {mem : Memory} {a : CapturedAllocation} {restAllocs : List CapturedAllocation}
    (hCallees : callees = c :: restCallees)
    (hAllocs : c.allocations = a :: restAllocs)
    (hImm : a.mutability = .not)
    (hTampered : lookupGlobalAlloc mem.globals a.allocId ≠ some a) :
    ¬ RootEntryMemoryForProgram body callees mem := by
  intro hRootP
  have hAll : AllStaticsIntact (c :: restCallees) mem.globals := hCallees ▸ hRootP.2
  have hS : StaticsIntact (a :: restAllocs) mem.globals := hAllocs ▸ hAll.1
  have hHead := hS.1
  rw [hImm] at hHead
  exact hTampered hHead

/-- `Coins`-style positive concrete specification instantiation witness:
concrete structurally valid `(args, mem₀)` satisfies `pre` (with well-formed
`body` and `callees`, program-admissible root frame including linked-callee
statics, and type-valid arguments), real `V2026_06_01` execution reaches normal
return `(retVal, mem₁)` along `trace`, and `post` accepts `(args, mem₀, retVal, mem₁)`. -/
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
  h_callees_wf : allBodiesWellFormed callees = true
  h_arity : Trusted.Sequence.length args = body.argCount
  h_args_ty : argsMatchCalleeParamTys body args
  h_root : RootEntryMemoryForProgram body callees mem₀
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
    (h_callees_wf : allBodiesWellFormed callees = true)
    (h_globals_wf : globalsWellFormed body.allocations
      (Trusted.Sequence.length body.allocations) = true)
    (h_arity : Trusted.Sequence.length args = body.argCount)
    (h_args_ty : argsMatchCalleeParamTys body args)
    (h_pre : pre args)
    (h_exec : execMirConcreteStatelessWithCallees fuel body callees args =
      .returned retVal mem₁ trace)
    (h_post : post args retVal)
    (h_statics : StaticsIntact body.allocations body.allocations)
    (h_callee_statics : AllStaticsIntact callees body.allocations) :
    ConcreteAdmitWitness body callees
      (fun a _ => pre a) (fun a _ r _ => post a r) where
  fuel := fuel
  args := args
  mem₀ := initMemoryOfBody body
  retVal := retVal
  mem₁ := mem₁
  trace := trace
  h_wf := h_wf
  h_callees_wf := h_callees_wf
  h_arity := h_arity
  h_args_ty := h_args_ty
  h_root := ⟨rootEntryMemoryFor_initMemoryOfBody h_globals_wf h_statics, h_callee_statics⟩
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
  h_callees_wf := w.h_callees_wf
  h_arity := w.h_arity
  h_args_ty := w.h_args_ty
  h_root := w.h_root
  h_pre := w.h_pre
  h_exec := w.h_exec
  h_post := hImp w.args w.mem₀ w.retVal w.mem₁ w.h_pre w.h_post

/-- Ambient-state perturbation witness (`veil#226`): holding root-admissible
`(args, mem₀)` and return value `retVal` fixed, `post` accepts `mem₁` and
rejects corrupted ambient memory `mem₁' ≠ mem₁`. -/
structure AmbientFrameRefuteWitness
    (pre : List Value → Memory → Prop)
    (post : List Value → Memory → Value → Memory → Prop) : Type where
  args : List Value
  mem₀ : Memory
  retVal : Value
  mem₁ : Memory
  mem₁' : Memory
  h_root : RootEntryMemory mem₀
  h_pre : pre args mem₀
  h_ok : post args mem₀ retVal mem₁
  h_mem_ne : mem₁' ≠ mem₁
  h_bad : ¬ post args mem₀ retVal mem₁'

/-- Build an `AmbientFrameRefuteWitness` directly from a clean baseline
`ConcreteAdmitWitness` and a well-formed ambient-corrupting mutant returning
the exact same `retVal` with violating post-memory `mem₁'`. -/
def AmbientFrameRefuteWitness.ofMutantBodies
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (wGood : ConcreteAdmitWitness bodyGood callees pre post)
    {fuelMut : Nat} {mem₁' : Memory} {trMut : List (Event MirEffect)}
    (_hWfMut : bodyMut.wellFormed = true)
    (_hArityMut : Trusted.Sequence.length wGood.args = bodyMut.argCount)
    (_hArgsTyMut : argsMatchCalleeParamTys bodyMut wGood.args)
    (_hRootMut : RootEntryMemoryFor bodyMut wGood.mem₀)
    (_hExecMut : execMirConcreteWithCallees fuelMut bodyMut callees wGood.args wGood.mem₀ =
      .returned wGood.retVal mem₁' trMut)
    (hBad : ¬ post wGood.args wGood.mem₀ wGood.retVal mem₁') :
    AmbientFrameRefuteWitness pre post where
  args := wGood.args
  mem₀ := wGood.mem₀
  retVal := wGood.retVal
  mem₁ := wGood.mem₁
  mem₁' := mem₁'
  h_root := wGood.h_root.1.1
  h_pre := wGood.h_pre
  h_ok := wGood.h_post
  h_mem_ne := fun hEq => hBad (hEq ▸ wGood.h_post)
  h_bad := hBad

/-- Concrete lasso divergence witness: from a valid `(args, mem₀)` satisfying
`pre`, `stemSteps` non-terminal steps reach `loopState`, which returns to ITSELF
after `cycleSteps + 1` further non-terminal steps (possibly emitting `MirObsE`
observations along `cycleTrace`). -/
structure ConcreteDivergeWitness
    (body : CapturedMir) (callees : List CapturedMir)
    (pre : List Value → Memory → Prop) : Type where
  args : List Value
  mem₀ : Memory
  stemSteps : Nat
  cycleSteps : Nat
  loopState : MirExecState
  stemTrace : List (Event MirEffect)
  cycleTrace : List (Event MirEffect)
  h_wf : body.wellFormed = true
  h_callees_wf : allBodiesWellFormed callees = true
  h_arity : Trusted.Sequence.length args = body.argCount
  h_args_ty : argsMatchCalleeParamTys body args
  h_root : RootEntryMemoryForProgram body callees mem₀
  h_pre : pre args mem₀
  h_stem : execMirConcreteRunSteps stemSteps body
    (.running (initMachineStateWithMemoryAndCallees body args mem₀ callees)) =
      some (loopState, stemTrace)
  h_cycle : execMirConcreteRunSteps (cycleSteps + 1) body loopState =
    some (loopState, cycleTrace)

/-- A lasso exhausts EVERY fuel: the execution genuinely diverges. -/
theorem ConcreteDivergeWitness.outOfFuel
    {body : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    (w : ConcreteDivergeWitness body callees pre) :
    ∀ fuel, execMirConcreteWithCallees fuel body callees w.args w.mem₀ =
      .outOfFuel := by
  intro fuel
  cases Nat.lt_or_ge fuel w.stemSteps with
  | inl hSmall =>
    exact execMirConcreteFromState_outOfFuel_of_runSteps w.h_stem fuel hSmall
  | inr hBig =>
    rcases Nat.exists_eq_add_of_le hBig with ⟨f', hEq⟩
    subst hEq
    change execMirConcreteFromState (w.stemSteps + f') body
      (.running (initMachineStateWithMemoryAndCallees body w.args w.mem₀ callees)) = _
    rw [execMirConcreteFromState_of_runSteps w.h_stem,
      execMirConcreteFromState_outOfFuel_of_cycle w.h_cycle f']
    exact ConcreteOutcome.prependTrace_outOfFuel _

/-- Concrete SILENT (`.tau`-only) lasso divergence witness: `cycleSteps + 1`
pure `.tau` steps return `loopState` to itself with zero visible events.
Unlike observable-event infinite loops (which remain `Productive`), a silent
lasso constructively refutes `Productive` and `TotalClaim.holds`. -/
structure ConcreteSilentDivergeWitness
    (body : CapturedMir) (callees : List CapturedMir)
    (pre : List Value → Memory → Prop) : Type where
  args : List Value
  mem₀ : Memory
  stemSteps : Nat
  cycleSteps : Nat
  loopState : MirExecState
  stemTrace : List (Event MirEffect)
  h_wf : body.wellFormed = true
  h_callees_wf : allBodiesWellFormed callees = true
  h_arity : Trusted.Sequence.length args = body.argCount
  h_args_ty : argsMatchCalleeParamTys body args
  h_root : RootEntryMemoryForProgram body callees mem₀
  h_pre : pre args mem₀
  h_stem : execMirConcreteRunSteps stemSteps body
    (.running (initMachineStateWithMemoryAndCallees body args mem₀ callees)) =
      some (loopState, stemTrace)
  h_cycle : execMirConcreteTauSteps (cycleSteps + 1) body loopState = some loopState

/-- Forget silence to obtain a general `ConcreteDivergeWitness`. -/
def ConcreteSilentDivergeWitness.toDivergeWitness
    {body : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    (w : ConcreteSilentDivergeWitness body callees pre) :
    ConcreteDivergeWitness body callees pre where
  args := w.args
  mem₀ := w.mem₀
  stemSteps := w.stemSteps
  cycleSteps := w.cycleSteps
  loopState := w.loopState
  stemTrace := w.stemTrace
  cycleTrace := []
  h_wf := w.h_wf
  h_callees_wf := w.h_callees_wf
  h_arity := w.h_arity
  h_args_ty := w.h_args_ty
  h_root := w.h_root
  h_pre := w.h_pre
  h_stem := w.h_stem
  h_cycle := execMirConcreteTauSteps_to_runSteps w.h_cycle

/-- A terminating baseline (`ConcreteAdmitWitness`) and a diverging mutant
(`ConcreteDivergeWitness`) on the same entry input are genuinely distinct bodies. -/
theorem bodyMut_ne_bodyGood_of_diverges
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre pre' : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (wGood : ConcreteAdmitWitness bodyGood callees pre post)
    (wDiv : ConcreteDivergeWitness bodyMut callees pre')
    (hArgs : wDiv.args = wGood.args) (hMem : wDiv.mem₀ = wGood.mem₀) :
    bodyMut ≠ bodyGood := by
  intro hEq
  subst hEq
  have hOut := wDiv.outOfFuel wGood.fuel
  rw [hArgs, hMem, wGood.h_exec] at hOut
  cases hOut

/-- `BMC-Agent`-style negative concrete counterexample witness against a locked
contract `(pre, post)` over a well-formed mutated/faulty/diverging `V2026_06_01`
body or an abstract ambient-memory perturbation. -/
inductive ConcreteRefuteWitness
    (bodyMut : CapturedMir) (callees : List CapturedMir)
    (pre : List Value → Memory → Prop)
    (post : List Value → Memory → Value → Memory → Prop) : Type where
  /-- Mutant concretely returns `(retVal', mem₁')` violating `post`. -/
  | execReturn
      (fuel : Nat) (args : List Value) (mem₀ : Memory)
      (retVal' : Value) (mem₁' : Memory) (trace : List (Event MirEffect))
      (h_wf : bodyMut.wellFormed = true)
      (h_callees_wf : allBodiesWellFormed callees = true)
      (h_arity : Trusted.Sequence.length args = bodyMut.argCount)
      (h_args_ty : argsMatchCalleeParamTys bodyMut args)
      (h_root : RootEntryMemoryForProgram bodyMut callees mem₀)
      (h_pre : pre args mem₀)
      (h_exec : execMirConcreteWithCallees fuel bodyMut callees args mem₀ =
        .returned retVal' mem₁' trace)
      (h_bad : ¬ post args mem₀ retVal' mem₁')
  /-- Mutant concretely hits an operational fault (`FailureKind.ub` / `.unsupported`). -/
  | execFault
      (fuel : Nat) (args : List Value) (mem₀ : Memory)
      (fk : FailureKind) (trace : List (Event MirEffect))
      (h_wf : bodyMut.wellFormed = true)
      (h_callees_wf : allBodiesWellFormed callees = true)
      (h_arity : Trusted.Sequence.length args = bodyMut.argCount)
      (h_args_ty : argsMatchCalleeParamTys bodyMut args)
      (h_root : RootEntryMemoryForProgram bodyMut callees mem₀)
      (h_pre : pre args mem₀)
      (h_exec : execMirConcreteWithCallees fuel bodyMut callees args mem₀ =
        .faulted fk trace)
  /-- Mutant concretely panics (violating total contracts and `noUnwind = true`). -/
  | execPanic
      (fuel : Nat) (args : List Value) (mem₀ : Memory)
      (trace : List (Event MirEffect))
      (h_wf : bodyMut.wellFormed = true)
      (h_callees_wf : allBodiesWellFormed callees = true)
      (h_arity : Trusted.Sequence.length args = bodyMut.argCount)
      (h_args_ty : argsMatchCalleeParamTys bodyMut args)
      (h_root : RootEntryMemoryForProgram bodyMut callees mem₀)
      (h_pre : pre args mem₀)
      (h_exec : execMirConcreteWithCallees fuel bodyMut callees args mem₀ =
        .panicked trace)
  /-- Mutant concretely aborts (violating total contracts and `noAbort = true`). -/
  | execAbort
      (fuel : Nat) (args : List Value) (mem₀ : Memory)
      (trace : List (Event MirEffect))
      (h_wf : bodyMut.wellFormed = true)
      (h_callees_wf : allBodiesWellFormed callees = true)
      (h_arity : Trusted.Sequence.length args = bodyMut.argCount)
      (h_args_ty : argsMatchCalleeParamTys bodyMut args)
      (h_root : RootEntryMemoryForProgram bodyMut callees mem₀)
      (h_pre : pre args mem₀)
      (h_exec : execMirConcreteWithCallees fuel bodyMut callees args mem₀ =
        .aborted trace)
  /-- Mutant concretely diverges via a kernel-checked lasso (violating
  termination `effects.terminates = true`, and silent lassos violating
  `TotalClaim`). -/
  | execDiverge (w : ConcreteDivergeWitness bodyMut callees pre)
  /-- Abstract ambient-state perturbation witness holding `retVal` fixed
  (not backed by a `bodyMut` MIR run; see `ConcreteRefuteWitness.MutantBacked`). -/
  | ambientFrame (w : AmbientFrameRefuteWitness pre post)

/-- Build a mutant-backed `.execReturn` `ConcreteRefuteWitness` from a clean
baseline `ConcreteAdmitWitness` and a well-formed ambient-corrupting mutant
returning the exact same `wGood.retVal` with violating post-memory `mem₁'`. -/
def ConcreteRefuteWitness.ofAmbientMutant
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (wGood : ConcreteAdmitWitness bodyGood callees pre post)
    {fuelMut : Nat} {mem₁' : Memory} {trMut : List (Event MirEffect)}
    (hWfMut : bodyMut.wellFormed = true)
    (hArityMut : Trusted.Sequence.length wGood.args = bodyMut.argCount)
    (hArgsTyMut : argsMatchCalleeParamTys bodyMut wGood.args)
    (hRootMut : RootEntryMemoryFor bodyMut wGood.mem₀)
    (hExecMut : execMirConcreteWithCallees fuelMut bodyMut callees
      wGood.args wGood.mem₀ = .returned wGood.retVal mem₁' trMut)
    (hBad : ¬ post wGood.args wGood.mem₀ wGood.retVal mem₁') :
    ConcreteRefuteWitness bodyMut callees pre post :=
  .execReturn fuelMut wGood.args wGood.mem₀ wGood.retVal mem₁' trMut
    hWfMut wGood.h_callees_wf hArityMut hArgsTyMut ⟨hRootMut, wGood.h_root.2⟩ wGood.h_pre
    hExecMut hBad

/-- Dual-polar specification adequacy bundle pairing a positive `Coins` baseline
witness (`admitWitness`) with a negative `BMC-Agent` mutant/perturbation witness
(`refuteWitness`) against the exact same locked `(pre, post)`. -/
structure DualPolarWitness
    (bodyGood bodyMut : CapturedMir) (callees : List CapturedMir)
    (pre : List Value → Memory → Prop)
    (post : List Value → Memory → Value → Memory → Prop) : Type where
  admitWitness : ConcreteAdmitWitness bodyGood callees pre post
  refuteWitness : ConcreteRefuteWitness bodyMut callees pre post

/-! ### 3a. Witness Classification & Post-Adequacy of Dual-Polar Bundles

A bare `DualPolarWitness` only says "some input is admitted on `bodyGood`" and
"some input is refuted on `bodyMut`". That is NOT yet evidence that `post`
discriminates anything or that `bodyMut` is a real distinct mutant:

- a fault / panic / abort refutation never mentions `post`, so it exists even
  for `post := True`;
- an `.execReturn` refutation on a DIFFERENT input than the admission exists
  even for an output-blind `post` (one that only inspects `args`), and even
  with `bodyMut := bodyGood`;
- a bare abstract `.ambientFrame` perturbation never executes `bodyMut`, so it
  can be paired with `bodyMut := bodyGood` or even an ill-formed `bodyMut`.

`ConcreteRefuteWitness.PostDiscriminatingAt` (requiring the SAME input `x` on
both `.execReturn` and `.ambientFrame`), `ConcreteRefuteWitness.MutantBacked`
(excluding unbacked `.ambientFrame`), `ConcreteRefuteWitness.GenuineFault`,
and `DualPolarWitness.StronglyPostAdequate` (`PostAdequate ∧ MutantBacked ∧
Realistic`) cleanly separate these levels and guarantee `bodyMut.wellFormed =
true` and `bodyMut ≠ bodyGood`. -/

/-- Entry input `(args, mem₀)` on which a `ConcreteRefuteWitness` refutes. -/
def ConcreteRefuteWitness.input
    {bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop} :
    ConcreteRefuteWitness bodyMut callees pre post → List Value × Memory
  | .execReturn _ args mem₀ _ _ _ _ _ _ _ _ _ _ _ => (args, mem₀)
  | .execFault _ args mem₀ _ _ _ _ _ _ _ _ _ => (args, mem₀)
  | .execPanic _ args mem₀ _ _ _ _ _ _ _ _ => (args, mem₀)
  | .execAbort _ args mem₀ _ _ _ _ _ _ _ _ => (args, mem₀)
  | .execDiverge w => (w.args, w.mem₀)
  | .ambientFrame w => (w.args, w.mem₀)

/-- Every `ConcreteRefuteWitness` refutes on an input satisfying `pre`. -/
theorem ConcreteRefuteWitness.input_pre
    {bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop} :
    ∀ (r : ConcreteRefuteWitness bodyMut callees pre post),
      pre r.input.1 r.input.2
  | .execReturn _ _ _ _ _ _ _ _ _ _ _ hPre _ _ => hPre
  | .execFault _ _ _ _ _ _ _ _ _ _ hPre _ => hPre
  | .execPanic _ _ _ _ _ _ _ _ _ hPre _ => hPre
  | .execAbort _ _ _ _ _ _ _ _ _ hPre _ => hPre
  | .execDiverge w => w.h_pre
  | .ambientFrame w => w.h_pre

/-- The refutation discriminates on the POSTCONDITION at entry input `x`: it is
either a violating return on `x` or an ambient-frame perturbation on `x`.
Fault, panic, abort, and divergence refutations never mention `post` and are
therefore not post-discriminating. -/
def ConcreteRefuteWitness.PostDiscriminatingAt
    {bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (x : List Value × Memory) :
    ConcreteRefuteWitness bodyMut callees pre post → Prop
  | .execReturn _ args mem₀ _ _ _ _ _ _ _ _ _ _ _ => (args, mem₀) = x
  | .execFault _ _ _ _ _ _ _ _ _ _ _ _ => False
  | .execPanic _ _ _ _ _ _ _ _ _ _ _ => False
  | .execAbort _ _ _ _ _ _ _ _ _ _ _ => False
  | .execDiverge _ => False
  | .ambientFrame w => (w.args, w.mem₀) = x

/-- Whether the refutation is backed by a concrete well-formed `V2026_06_01`
execution of `bodyMut` (false for abstract unbacked `.ambientFrame`
perturbations). -/
def ConcreteRefuteWitness.MutantBacked
    {bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop} :
    ConcreteRefuteWitness bodyMut callees pre post → Prop
  | .execReturn _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True
  | .execFault _ _ _ _ _ _ _ _ _ _ _ _ => True
  | .execPanic _ _ _ _ _ _ _ _ _ _ _ => True
  | .execAbort _ _ _ _ _ _ _ _ _ _ _ => True
  | .execDiverge _ => True
  | .ambientFrame _ => False

/-- Every mutant-backed refutation carries a well-formed `bodyMut` and
well-formed `callees`. -/
theorem ConcreteRefuteWitness.wellFormed_of_mutantBacked
    {bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop} :
    ∀ (r : ConcreteRefuteWitness bodyMut callees pre post),
      r.MutantBacked →
      bodyMut.wellFormed = true ∧ allBodiesWellFormed callees = true
  | .execReturn _ _ _ _ _ _ hWf hCWf _ _ _ _ _ _, _ => ⟨hWf, hCWf⟩
  | .execFault _ _ _ _ _ hWf hCWf _ _ _ _ _, _ => ⟨hWf, hCWf⟩
  | .execPanic _ _ _ _ hWf hCWf _ _ _ _ _, _ => ⟨hWf, hCWf⟩
  | .execAbort _ _ _ _ hWf hCWf _ _ _ _ _, _ => ⟨hWf, hCWf⟩
  | .execDiverge w, _ => ⟨w.h_wf, w.h_callees_wf⟩
  | .ambientFrame _, hM => False.elim hM

/-- A fault-backed refutation is genuine undefined behavior (`FailureKind.ub`),
not a semantic gap (`FailureKind.unsupported`: unmodeled construct;
`FailureKind.outOfFuel`: bounded sub-evaluation budget). Non-fault refutations
(including concrete lasso divergence) are trivially genuine. -/
def ConcreteRefuteWitness.GenuineFault
    {bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop} :
    ConcreteRefuteWitness bodyMut callees pre post → Prop
  | .execReturn _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True
  | .execFault _ _ _ fk _ _ _ _ _ _ _ _ => fk = .ub
  | .execPanic _ _ _ _ _ _ _ _ _ _ _ => True
  | .execAbort _ _ _ _ _ _ _ _ _ _ _ => True
  | .execDiverge _ => True
  | .ambientFrame _ => True

/-- A post-discriminating refutation at an admitted input `(args, mem₀)`
constructively yields `PostconditionDichotomy`. -/
theorem ConcreteRefuteWitness.postconditionDichotomy_of_postDiscriminatingAt
    {bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    {args : List Value} {mem₀ : Memory} {retVal : Value} {mem₁ : Memory}
    (hPre : pre args mem₀) (hOk : post args mem₀ retVal mem₁) :
    ∀ (r : ConcreteRefuteWitness bodyMut callees pre post),
      r.PostDiscriminatingAt (args, mem₀) →
      Anneal.SpecRealizability.PostconditionDichotomy
        (fun p : List Value × Memory => pre p.1 p.2)
        (fun (p : List Value × Memory) (q : Value × Memory) =>
          post p.1 p.2 q.1 q.2)
  | .execReturn _ a m r' m' _ _ _ _ _ _ _ _ hBad, hAt => by
    have hEq : (a, m) = (args, mem₀) := hAt
    injection hEq with hA hM
    subst hA
    subst hM
    exact ⟨(a, m), hPre, ⟨(retVal, mem₁), hOk⟩, ⟨(r', m'), hBad⟩⟩
  | .execFault _ _ _ _ _ _ _ _ _ _ _ _, hAt => False.elim hAt
  | .execPanic _ _ _ _ _ _ _ _ _ _ _, hAt => False.elim hAt
  | .execAbort _ _ _ _ _ _ _ _ _ _ _, hAt => False.elim hAt
  | .execDiverge _, hAt => False.elim hAt
  | .ambientFrame w, _ =>
    ⟨(w.args, w.mem₀), w.h_pre, ⟨(w.retVal, w.mem₁), w.h_ok⟩,
      ⟨(w.retVal, w.mem₁'), w.h_bad⟩⟩

/-- An output-blind postcondition (`ForwardOutputInsensitive`: tautological
`ensures`, or an `ensures` that only inspects the inputs) admits NO
post-discriminating refutation at any admitted input. -/
theorem ConcreteRefuteWitness.not_postDiscriminatingAt_of_forwardOutputInsensitive
    {bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (hIns : ForwardOutputInsensitive
      (fun p : List Value × Memory => pre p.1 p.2)
      (fun (p : List Value × Memory) (q : Value × Memory) =>
        post p.1 p.2 q.1 q.2))
    {args : List Value} {mem₀ : Memory} {retVal : Value} {mem₁ : Memory}
    (hPre : pre args mem₀) (hOk : post args mem₀ retVal mem₁)
    (r : ConcreteRefuteWitness bodyMut callees pre post) :
    ¬ r.PostDiscriminatingAt (args, mem₀) := by
  intro hAt
  rcases ConcreteRefuteWitness.postconditionDichotomy_of_postDiscriminatingAt
    hPre hOk r hAt with ⟨x, hPreX, ⟨yOk, hOkX⟩, ⟨yBad, hBadX⟩⟩
  exact hBadX (hIns x hPreX yOk yBad hOkX)

/-- A `DualPolarWitness` certifies POSTCONDITION adequacy only when its
refutation is post-discriminating on the SAME entry input the baseline was
admitted on. -/
def DualPolarWitness.PostAdequate
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (w : DualPolarWitness bodyGood bodyMut callees pre post) : Prop :=
  w.refuteWitness.PostDiscriminatingAt (w.admitWitness.args, w.admitWitness.mem₀)

/-- Whether the refutation leg of a `DualPolarWitness` is genuinely backed by a
concrete well-formed `V2026_06_01` execution of `bodyMut` (not an unbacked
abstract perturbation). -/
def DualPolarWitness.MutantBacked
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (w : DualPolarWitness bodyGood bodyMut callees pre post) : Prop :=
  w.refuteWitness.MutantBacked

/-- A `DualPolarWitness` is counterexample-realistic when its refutation is not
a semantic-gap fault. -/
def DualPolarWitness.Realistic
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (w : DualPolarWitness bodyGood bodyMut callees pre post) : Prop :=
  w.refuteWitness.GenuineFault

/-- Strong dual-polar adequacy: post-discriminating on the baseline's own entry
input, genuinely backed by well-formed `V2026_06_01` mutant execution, and
counterexample-realistic. -/
def DualPolarWitness.StronglyPostAdequate
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (w : DualPolarWitness bodyGood bodyMut callees pre post) : Prop :=
  w.PostAdequate ∧ w.MutantBacked ∧ w.Realistic

/-- A `StronglyPostAdequate` `DualPolarWitness` constructively guarantees that
`bodyMut` is well-formed AND strictly distinct from `bodyGood` (`bodyMut ≠
bodyGood`), closing the `.ambientFrame` same-body / garbage-body bypass. -/
theorem DualPolarWitness.bodies_ne_and_wf_of_stronglyPostAdequate
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (w : DualPolarWitness bodyGood bodyMut callees pre post)
    (hStrong : w.StronglyPostAdequate) :
    bodyMut.wellFormed = true ∧ bodyMut ≠ bodyGood := by
  rcases hStrong with ⟨hPostAd, hBacked, _⟩
  dsimp only [DualPolarWitness.PostAdequate, DualPolarWitness.MutantBacked] at hPostAd hBacked
  cases hRef : w.refuteWitness with
  | execReturn fuelM argsM memM retM memM' trM hWfM _ _ _ _ _ hExecM hBadM =>
    rw [hRef] at hPostAd
    have hEq : (argsM, memM) = (w.admitWitness.args, w.admitWitness.mem₀) := hPostAd
    injection hEq with hA hM
    subst hA
    subst hM
    refine ⟨hWfM, bodyMut_ne_bodyGood_of_outcome_ne
      (fun h => ConcreteOutcome.noConfusion h)
      (fun h => ConcreteOutcome.noConfusion h)
      w.admitWitness.h_exec hExecM ?_⟩
    intro hOutEq
    injection hOutEq with hV hMem _
    subst hV
    subst hMem
    exact hBadM w.admitWitness.h_post
  | execFault _ _ _ _ _ _ _ _ _ _ _ _ => rw [hRef] at hPostAd; exact False.elim hPostAd
  | execPanic _ _ _ _ _ _ _ _ _ _ _ => rw [hRef] at hPostAd; exact False.elim hPostAd
  | execAbort _ _ _ _ _ _ _ _ _ _ _ => rw [hRef] at hPostAd; exact False.elim hPostAd
  | execDiverge _ => rw [hRef] at hPostAd; exact False.elim hPostAd
  | ambientFrame _ => rw [hRef] at hBacked; exact False.elim hBacked

/-- A post-adequate `DualPolarWitness` constructively proves
`PostconditionDichotomy`. -/
theorem DualPolarWitness.postconditionDichotomy_of_postAdequate
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (w : DualPolarWitness bodyGood bodyMut callees pre post)
    (hAdequate : w.PostAdequate) :
    Anneal.SpecRealizability.PostconditionDichotomy
      (fun p : List Value × Memory => pre p.1 p.2)
      (fun (p : List Value × Memory) (q : Value × Memory) =>
        post p.1 p.2 q.1 q.2) :=
  ConcreteRefuteWitness.postconditionDichotomy_of_postDiscriminatingAt
    w.admitWitness.h_pre w.admitWitness.h_post w.refuteWitness hAdequate

/-- No `DualPolarWitness` against an output-blind postcondition is
post-adequate, however the bundle was assembled (fault mutant, different-input
return, or the baseline body reused as its own "mutant"). -/
theorem DualPolarWitness.not_postAdequate_of_forwardOutputInsensitive
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (hIns : ForwardOutputInsensitive
      (fun p : List Value × Memory => pre p.1 p.2)
      (fun (p : List Value × Memory) (q : Value × Memory) =>
        post p.1 p.2 q.1 q.2))
    (w : DualPolarWitness bodyGood bodyMut callees pre post) :
    ¬ w.PostAdequate :=
  ConcreteRefuteWitness.not_postDiscriminatingAt_of_forwardOutputInsensitive
    hIns w.admitWitness.h_pre w.admitWitness.h_post w.refuteWitness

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

/-- Refute `c : ModularClaim` when `c.envAssumed` is inhabited and ANY concrete
execution (including branching/looping bodies emitting `MirObsE` events!)
returns a violating `(retVal, mem')`. -/
theorem refute_modularClaim_of_execReturn {c : ModularClaim} {fuel : Nat}
    {args : List Value} {mem₀ : Memory} {retVal : Value} {mem' : Memory}
    {tr : List (Event MirEffect)}
    (hEnv : ModularClaimEnvSatisfiable c)
    (hPre : c.pre args mem₀)
    (hExec : execMirConcreteWithCallees fuel c.body c.callees args mem₀ =
      .returned retVal mem' tr)
    (hBad : ¬ c.post args mem₀ retVal mem') :
    ¬ c.holds := by
  intro hHolds
  rcases hEnv with ⟨h, hAssumed⟩
  rcases hHolds h hAssumed args mem₀ hPre with ⟨_, hSub⟩
  have hRetClosed :
      ReachesRet (mirHandledTreeWithCallees c.body args mem₀ c.callees h)
        (closeMirObsTrace tr) (.normal (retVal, mem')) :=
    execMirConcrete_handled_reachesRet h hExec
  exact hBad (hSub (closeMirObsTrace tr, .normal (retVal, mem')) hRetClosed hPre retVal mem' rfl)

/-- Refute `c : ModularClaim` when `c.envAssumed` is inhabited and a concrete
execution hits an operational fault (`FailureKind.ub` / `.unsupported`). -/
theorem refute_modularClaim_of_execFault {c : ModularClaim} {fuel : Nat}
    {args : List Value} {mem₀ : Memory} {fk : FailureKind}
    {tr : List (Event MirEffect)}
    (hEnv : ModularClaimEnvSatisfiable c)
    (hPre : c.pre args mem₀)
    (hExec : execMirConcreteWithCallees fuel c.body c.callees args mem₀ =
      .faulted fk tr) :
    ¬ c.holds := by
  intro hHolds
  rcases hEnv with ⟨h, hAssumed⟩
  rcases hHolds h hAssumed args mem₀ hPre with ⟨hSafe, _⟩
  exact execMirConcrete_handled_not_treeSafe h hExec hSafe

/-- Refute `c : ModularClaim` when `c.envAssumed` is inhabited and a silent
concrete execution (`tr = []`) returns a violating `(retVal, mem')`. -/
theorem refute_modularClaim_of_silentExecReturn {c : ModularClaim} {fuel : Nat}
    {args : List Value} {mem₀ : Memory} {retVal : Value} {mem' : Memory}
    (hEnv : ModularClaimEnvSatisfiable c)
    (hPre : c.pre args mem₀)
    (hExec : execMirConcreteWithCallees fuel c.body c.callees args mem₀ =
      .returned retVal mem' [])
    (hBad : ¬ c.post args mem₀ retVal mem') :
    ¬ c.holds :=
  refute_modularClaim_of_execReturn hEnv hPre hExec hBad

/-- Partial-correctness vacuity bridge (`mirTreeQuotAllowed`): ANY diverging
body (`ConcreteDivergeWitness`) VACUOUSLY satisfies `StatefulClaim.holds` for
ANY postcondition (even `post := fun _ _ _ _ => False`!) on inputs pinned to
`(w.args, w.mem₀)`, because a diverging lasso is `TreeSafe` and never reaches
`.ret` (`¬ ReachesRet`). -/
theorem statefulClaim_holds_vacuously_of_diverges
    {body : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (w : ConcreteDivergeWitness body callees pre)
    (hPin : ∀ args mem, pre args mem → args = w.args ∧ mem = w.mem₀) :
    ({ body := body, pre := pre, post := post, callees := callees } :
      StatefulClaim).holds := by
  intro args mem hPre
  rcases hPin args mem hPre with ⟨hA, hM⟩
  subst hA
  subst hM
  refine ⟨execMirConcrete_treeSafe_of_all_outOfFuel w.outOfFuel, ?_⟩
  intro ⟨tr, out⟩ hRet
  exact False.elim (execMirConcrete_not_reachesRet_of_all_outOfFuel w.outOfFuel tr out hRet)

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

/-- Refute `c : TotalClaim` when a concrete SILENT (`.tau`-only) lasso
diverges on an input satisfying `c.pre`. Proved constructively via
`¬ Productive` (zero `Classical.choice` in the proof; `Classical.choice` is
inherited strictly from `TotalClaim.holds`'s statement type). -/
theorem refute_totalClaim_of_silentDiverges {c : TotalClaim}
    (w : ConcreteSilentDivergeWitness c.body c.callees c.pre) :
    ¬ c.holds := by
  intro hHolds
  exact execMirConcrete_not_productive_of_tauCycle w.h_stem w.h_cycle
    (hHolds w.args w.mem₀ w.h_pre).2.1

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
`v2026ConcreteExecModel` / `v2026ConcreteExecModelWithUnsafe`.

Setting `linkCrateBodies := true` exposes `prog.bodies ++ prog.callees` as the
inline callee table (`prog.effectiveCallees`), enabling self-recursive functions
and mutually-linked multi-body verified crates without duplicating bodies into
`prog.callees` and while preserving `uniqueBodyPaths (prog.bodies ++ prog.callees)`
anti-spoofing. When `linkCrateBodies := false` (default), `effectiveCallees`
reduces definitionally to `prog.callees`. -/
structure ConcreteMirProgram : Type where
  bodies : List CapturedMir
  callees : List CapturedMir := []
  entryIdx : Nat := 0
  isPartial : Bool := false
  linkCrateBodies : Bool := false

/-- Effective inline callee table of `prog`: `prog.bodies ++ prog.callees` when
`linkCrateBodies = true` (supporting self-recursion and multi-body crate calls
with zero split-brain duplication), or `prog.callees` otherwise. -/
@[reducible]
def ConcreteMirProgram.effectiveCallees (prog : ConcreteMirProgram) :
    List CapturedMir :=
  match prog.linkCrateBodies with
  | true => prog.bodies ++ prog.callees
  | false => prog.callees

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

/-- Structural `Bool` equality on `Option UInt8` (zero `._unsafe_rec`, zero axioms). -/
def optionUInt8Eq (a b : Option UInt8) : Bool :=
  match a with
  | none =>
    match b with
    | none => true
    | some _ => false
  | some x =>
    match b with
    | none => false
    | some y => Nat.beq x.toNat y.toNat

/-- Structural `Bool` equality on `List (Option UInt8)` via `List.foldr`
(computable, zero `._unsafe_rec`). -/
def listOptionUInt8Eq (xs ys : List (Option UInt8)) : Bool :=
  xs.foldr
    (fun x rest ys' =>
      match ys' with
      | [] => false
      | y :: ys'' => optionUInt8Eq x y && rest ys'')
    (fun ys' => match ys' with | [] => true | _ :: _ => false)
    ys

/-- Structural `Bool` equality on `ProvenancePtr` (zero `._unsafe_rec`). -/
def provenancePtrEq (a b : ProvenancePtr) : Bool :=
  Nat.beq a.allocId b.allocId && Nat.beq a.offsetBytes b.offsetBytes

/-- Structural `Bool` equality on relocation tables via `List.foldr`
(computable, zero `._unsafe_rec`). -/
def relocListEq (xs ys : List (Nat × ProvenancePtr)) : Bool :=
  xs.foldr
    (fun p rest ys' =>
      match ys' with
      | [] => false
      | q :: ys'' =>
        Nat.beq p.1 q.1 && provenancePtrEq p.2 q.2 && rest ys'')
    (fun ys' => match ys' with | [] => true | _ :: _ => false)
    ys

/-- Structural `Bool` equality on `Mutability` (zero `._unsafe_rec`, zero axioms). -/
def mutabilityBoolEq (a b : Mutability) : Bool :=
  match a with
  | .not =>
    match b with
    | .not => true
    | .mut => false
  | .mut =>
    match b with
    | .not => false
    | .mut => true

/-- Structural `Bool` equality on `CapturedAllocation` (zero `._unsafe_rec`). -/
def capturedAllocationEq (a b : CapturedAllocation) : Bool :=
  Nat.beq a.allocId b.allocId &&
  listOptionUInt8Eq a.bytes b.bytes &&
  relocListEq a.relocations b.relocations &&
  Nat.beq a.align.bytes b.align.bytes &&
  mutabilityBoolEq a.mutability b.mutability

/-- Check that a callee static allocation `a` is covered by a root body's
`bodyAllocs` table (exact equality for immutable `.not` statics; matching
`.mut`, byte-length, and alignment for mutable `.mut` statics). -/
def staticAllocCoveredBy (a : CapturedAllocation)
    (bodyAllocs : List CapturedAllocation) : Bool :=
  match lookupGlobalAlloc bodyAllocs a.allocId with
  | none => false
  | some b =>
    match a.mutability with
    | .not =>
      match b.mutability with
      | .not => capturedAllocationEq a b
      | .mut => false
    | .mut =>
      match b.mutability with
      | .not => false
      | .mut =>
        Nat.beq (Trusted.Sequence.length b.bytes) (Trusted.Sequence.length a.bytes) &&
        Nat.beq b.align.bytes a.align.bytes

/-- Check that every allocation in `calleeAllocs` is covered by `bodyAllocs`. -/
def allocsCoveredBy (calleeAllocs bodyAllocs : List CapturedAllocation) : Bool :=
  calleeAllocs.foldr (fun a rest => staticAllocCoveredBy a bodyAllocs && rest) true

/-- Check that every callee in `callees` has its static allocations covered by
`body.allocations`. -/
def calleesStaticsCoveredByBody (callees : List CapturedMir)
    (body : CapturedMir) : Bool :=
  callees.foldr (fun c rest => allocsCoveredBy c.allocations body.allocations && rest) true

/-- Check that every root body in `bodies` covers every linked callee's static
allocations (so `entryDom body q` automatically guarantees
`AllStaticsIntact prog.callees q.2.globals` for every admitted program). -/
def allCalleeStaticsCovered (bodies callees : List CapturedMir) : Bool :=
  bodies.foldr (fun b rest => calleesStaticsCoveredByBody callees b && rest) true

private theorem bool_and_eq_true {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

private theorem uint8_eq_of_toNat_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  cases a with
  | ofBitVec av =>
    cases b with
    | ofBitVec bv =>
      cases av with
      | ofFin af =>
        cases bv with
        | ofFin bf =>
          cases af with
          | mk an aLt =>
            cases bf with
            | mk bn bLt =>
              have hN : an = bn := h
              subst hN
              rfl

private theorem optionUInt8Eq_sound {a b : Option UInt8}
    (h : optionUInt8Eq a b = true) : a = b := by
  cases a with
  | none => cases b with | none => rfl | some _ => cases h
  | some x =>
    cases b with
    | none => cases h
    | some y => exact congrArg some (uint8_eq_of_toNat_eq (Nat.eq_of_beq_eq_true h))

private theorem listOptionUInt8Eq_sound :
    ∀ {xs ys : List (Option UInt8)}, listOptionUInt8Eq xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    have hPair := bool_and_eq_true h
    rw [optionUInt8Eq_sound hPair.1, listOptionUInt8Eq_sound hPair.2]

private theorem provenancePtrEq_sound {a b : ProvenancePtr}
    (h : provenancePtrEq a b = true) : a = b := by
  cases a with
  | mk id1 off1 =>
    cases b with
    | mk id2 off2 =>
      dsimp only [provenancePtrEq] at h
      have hPair := bool_and_eq_true h
      rw [Nat.eq_of_beq_eq_true hPair.1, Nat.eq_of_beq_eq_true hPair.2]

private theorem relocListEq_sound :
    ∀ {xs ys : List (Nat × ProvenancePtr)}, relocListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | (o₁, p₁) :: xs, (o₂, p₂) :: ys, h => by
    dsimp only [relocListEq] at h
    have h1 := bool_and_eq_true h
    have h2 := bool_and_eq_true h1.1
    dsimp only at h2
    rw [Nat.eq_of_beq_eq_true h2.1, provenancePtrEq_sound h2.2, relocListEq_sound h1.2]

private theorem mutabilityBoolEq_sound {a b : Mutability}
    (h : mutabilityBoolEq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem capturedAllocationEq_sound {a b : CapturedAllocation}
    (h : capturedAllocationEq a b = true) : a = b := by
  cases a with
  | mk id1 bs1 rs1 al1 m1 =>
    cases b with
    | mk id2 bs2 rs2 al2 m2 =>
      cases al1 with
      | mk al1b =>
        cases al2 with
        | mk al2b =>
          dsimp only [capturedAllocationEq] at h
          have h1 := bool_and_eq_true h
          have h2 := bool_and_eq_true h1.1
          have h3 := bool_and_eq_true h2.1
          have h4 := bool_and_eq_true h3.1
          rw [Nat.eq_of_beq_eq_true h4.1, listOptionUInt8Eq_sound h4.2,
            relocListEq_sound h3.2, Nat.eq_of_beq_eq_true h2.2,
            mutabilityBoolEq_sound h1.2]

private theorem lookupGlobalAlloc_mem :
    ∀ {xs : List CapturedAllocation} {id : AllocId} {b : CapturedAllocation},
      lookupGlobalAlloc xs id = some b → b ∈ xs ∧ b.allocId = id
  | [], _, _, h => by cases h
  | x :: rest, id, b, h => by
    change (match Nat.beq x.allocId id with
      | true => some x
      | false => lookupGlobalAlloc rest id) = some b at h
    cases hEq : Nat.beq x.allocId id with
    | true =>
      rw [hEq] at h
      injection h with hXb
      subst hXb
      exact ⟨List.Mem.head _, Nat.eq_of_beq_eq_true hEq⟩
    | false =>
      rw [hEq] at h
      rcases lookupGlobalAlloc_mem h with ⟨hMem, hId⟩
      exact ⟨List.Mem.tail _ hMem, hId⟩

private theorem staticsIntact_of_mem :
    ∀ {allocs globals : List CapturedAllocation} {b : CapturedAllocation},
      StaticsIntact allocs globals → b ∈ allocs →
      match b.mutability with
      | .not => lookupGlobalAlloc globals b.allocId = some b
      | .mut =>
        match lookupGlobalAlloc globals b.allocId with
        | none => False
        | some g =>
          g.mutability = .mut ∧
          Trusted.Sequence.length g.bytes = Trusted.Sequence.length b.bytes ∧
          g.align = b.align
  | [], _, _, _, hMem => by cases hMem
  | a :: rest, globals, b, hIntact, hMem => by
    cases hMem with
    | head _ => exact hIntact.1
    | tail _ hTl => exact staticsIntact_of_mem hIntact.2 hTl

private theorem staticsIntact_of_allocsCoveredBy :
    ∀ {calleeAllocs bodyAllocs globals : List CapturedAllocation},
      allocsCoveredBy calleeAllocs bodyAllocs = true →
      StaticsIntact bodyAllocs globals →
      StaticsIntact calleeAllocs globals
  | [], _, _, _, _ => True.intro
  | a :: rest, bodyAllocs, globals, hCov, hBody => by
    have hPair := bool_and_eq_true hCov
    refine ⟨?_, staticsIntact_of_allocsCoveredBy hPair.2 hBody⟩
    have hA := hPair.1
    dsimp only [staticAllocCoveredBy] at hA
    cases hLk : lookupGlobalAlloc bodyAllocs a.allocId with
    | none => rw [hLk] at hA; cases hA
    | some b =>
      rw [hLk] at hA
      dsimp only at hA
      rcases lookupGlobalAlloc_mem hLk with ⟨hMemB, hIdB⟩
      have hIntactB := staticsIntact_of_mem hBody hMemB
      cases hMa : a.mutability with
      | not =>
        dsimp only
        cases hMb : b.mutability with
        | «mut» => rw [hMa, hMb] at hA; cases hA
        | not =>
          rw [hMa, hMb] at hA
          rw [hMb] at hIntactB
          dsimp only at hA hIntactB
          have hEqAB : a = b := capturedAllocationEq_sound hA
          rw [hEqAB]
          exact hIntactB
      | «mut» =>
        dsimp only
        cases hMb : b.mutability with
        | not => rw [hMa, hMb] at hA; cases hA
        | «mut» =>
          rw [hMa, hMb] at hA
          rw [hMb] at hIntactB
          dsimp only at hA hIntactB
          have hLenAl := bool_and_eq_true hA
          rw [hIdB] at hIntactB
          cases hLg : lookupGlobalAlloc globals a.allocId with
          | none => rw [hLg] at hIntactB; exact hIntactB
          | some g =>
            rw [hLg] at hIntactB
            refine ⟨hIntactB.1,
              hIntactB.2.1.trans (Nat.eq_of_beq_eq_true hLenAl.1), ?_⟩
            have hAlEq : b.align = a.align := by
              cases hBa : b.align with
              | mk bb =>
                cases hAa : a.align with
                | mk ab =>
                  have hB := hLenAl.2
                  rw [hBa, hAa] at hB
                  have hEqN := Nat.eq_of_beq_eq_true hB
                  subst hEqN
                  rfl
            exact hIntactB.2.2.trans hAlEq

private theorem allStaticsIntact_of_calleesStaticsCoveredByBody :
    ∀ {callees : List CapturedMir} {body : CapturedMir}
      {globals : List CapturedAllocation},
      calleesStaticsCoveredByBody callees body = true →
      StaticsIntact body.allocations globals →
      AllStaticsIntact callees globals
  | [], _, _, _, _ => True.intro
  | c :: rest, body, globals, hCov, hBody => by
    have hPair := bool_and_eq_true hCov
    exact ⟨staticsIntact_of_allocsCoveredBy hPair.1 hBody,
      allStaticsIntact_of_calleesStaticsCoveredByBody hPair.2 hBody⟩

/-- Project `allCalleeStaticsCovered` to any indexed body in `bodies`. -/
theorem calleesStaticsCoveredByBody_of_get? :
    ∀ {bodies callees : List CapturedMir} {idx : Nat} {body : CapturedMir},
      allCalleeStaticsCovered bodies callees = true →
      Trusted.Sequence.get? bodies idx = some body →
      calleesStaticsCoveredByBody callees body = true
  | [], _, _, _, _, hGet => by cases hGet
  | b :: rest, callees, 0, body, hCov, hGet => by
    injection hGet with hEq
    subst hEq
    exact (bool_and_eq_true hCov).1
  | _ :: rest, callees, idx + 1, body, hCov, hGet =>
    calleesStaticsCoveredByBody_of_get? (bool_and_eq_true hCov).2 hGet

/-- Per-item disclosed gap required whenever body `defPath` is CLASSIFIED
`unsafe`. `CapturedMir` records no `unsafe fn` qualifier, so `isUnsafe` is an
unverified, specification-supplied assumption. Scoping the gap to `defPath`
prevents cross-body laundering: disclosing one legitimate `unsafe fn` in a
crate NEVER authorizes classifying any other safe function in the same crate
as `unsafe` to hide its UB behind a `safetyPre`. -/
def unsafeFnClassificationGapFor (defPath : DefPath) : DisclosedGap :=
  .unverifiedDownstream ("unsafe_fn_classification:" ++ defPath)

/-- Parameterized honest, unbridged `Anneal.Hybrid.ExecutionModel` backed
directly by `execMirConcreteWithCallees` (`Trusted.Rustc.V2026_06_01.MirSemantics.stepMirState`),
with zero TCB changes, zero `Quot.sound`, and zero `Classical.choice`.

`isUnsafe` classifies `unsafe fn` items (since `CapturedMir` itself does not
carry an unsafety bit), enabling `AssuranceConservation.BodySatisfiesEntry`
and `BodyRefutesUB` to enforce `safetyPre` on `unsafe fn` items instead of
reporting caller misuse as UB or rejecting sound `unsafe fn` contracts.

Fail-closed modeling choices (each closes a vacuous-certification hole):

- **Program admission checks BOTH `prog.bodies` AND `prog.callees`, requires
  `uniqueBodyPaths (prog.bodies ++ prog.callees)`** (forbidding duplicate/empty
  `defPath`s and split-brain callee spoofing), **AND requires
  `allCalleeStaticsCovered prog.bodies prog.callees`** (so `entryDom body q`
  automatically enforces `AllStaticsIntact prog.callees q.2.globals` for every
  admitted program while preserving `Body = CapturedMir` and `ModelTotal`).
- **Per-item `unsafe fn` classification disclosure** (`unsafeFnClassificationGapFor
  body.defPath`) prevents one `unsafe fn` gap from laundering other safe items.
- **Entry domain enforces `RootEntryMemoryFor body q.2`** (blocking cleared
  `rootUnwindCeiling`, smuggled `callees`/`traitImpls`/`fnPtrs`/`exposedAllocIds`,
  phantom borrow protectors, invalid `parentTag`, zero `nextTag`/`nextProtector`,
  colliding borrow/global IDs, root-local borrow overlap, tampered immutable
  statics, and corrupted mutable-static metadata).
- **Return validity enforces `retMatchesCalleeReturnTy body retVal`** in
  addition to `valueContainsUninit retVal = false`.
- **Unresolved external calls are not well-formed.**
- **`faultsUB` means genuine undefined behavior (`FailureKind.ub`) of a body
  that exists.**
- **Unwind and abort memories are unobservable.** -/
def v2026ConcreteExecModelWithUnsafe (isUnsafe : CapturedMir → Bool) :
    ExecutionModel ConcreteMirProgram CapturedMir Nat
      (List Value × Memory) Value Memory where
  profileId := "v2026_06_01_concrete_mir"
  oracleGrade := .unbridged "v2026_06_01_concrete_mir"
  programAdmitted prog :=
    match prog.bodies with
    | [] => false
    | _ :: _ =>
      allBodiesWellFormed prog.bodies &&
      allBodiesWellFormed prog.callees &&
      uniqueBodyPaths (prog.bodies ++ prog.callees) &&
      allCalleeStaticsCovered prog.bodies prog.effectiveCallees
  bodyAdmitted _ body := body.wellFormed
  isPartialScope prog := prog.isPartial
  bodyAt prog idx := Trusted.Sequence.get? prog.bodies idx
  uniqueIdentities prog := uniqueBodyPaths (prog.bodies ++ prog.callees)
  bodyIdentity body := body.defPath
  bodyIsUnsafe := isUnsafe
  bodyIsExternal _ := false
  bodyMatchesSig body argCount := Nat.beq body.argCount argCount
  modelGaps := [.unbridgedSemantics "v2026_06_01_concrete_mir"]
  requiredGaps body :=
    match isUnsafe body with
    | true => [unsafeFnClassificationGapFor body.defPath]
    | false => []
  claimShapeGaps _ := []
  entryDom body q :=
    body.wellFormed = true ∧
    Trusted.Sequence.length q.1 = body.argCount ∧
    argsMatchCalleeParamTys body q.1 ∧
    RootEntryMemoryFor body q.2
  returnValid body retVal _ :=
    retMatchesCalleeReturnTy body retVal ∧ valueContainsUninit retVal = false
  memValid _ := True
  execForBody prog defId := { prog with entryIdx := defId }
  wellFormed prog q :=
    match Trusted.Sequence.get? prog.bodies prog.entryIdx with
    | none => False
    | some body =>
      (¬ ∃ fuel fk tr,
          execMirConcreteWithCallees fuel body prog.effectiveCallees q.1 q.2 = .faulted fk tr) ∧
      (¬ ∃ fuel req tr,
          execMirConcreteWithCallees fuel body prog.effectiveCallees q.1 q.2 =
            .externalCall req tr)
  produces prog q out :=
    match Trusted.Sequence.get? prog.bodies prog.entryIdx with
    | none => False
    | some body =>
      match out with
      | .returned r m =>
        ∃ fuel tr,
          execMirConcreteWithCallees fuel body prog.effectiveCallees q.1 q.2 = .returned r m tr
      | .unwound _ =>
        ∃ fuel tr,
          execMirConcreteWithCallees fuel body prog.effectiveCallees q.1 q.2 = .panicked tr
      | .aborted _ =>
        ∃ fuel tr,
          execMirConcreteWithCallees fuel body prog.effectiveCallees q.1 q.2 = .aborted tr
  diverges prog q :=
    match Trusted.Sequence.get? prog.bodies prog.entryIdx with
    | none => False
    | some body =>
      ∀ fuel, execMirConcreteWithCallees fuel body prog.effectiveCallees q.1 q.2 = .outOfFuel
  faultsUB prog q :=
    match Trusted.Sequence.get? prog.bodies prog.entryIdx with
    | none => False
    | some body =>
      ∃ fuel tr,
        execMirConcreteWithCallees fuel body prog.effectiveCallees q.1 q.2 = .faulted .ub tr

/-- Default all-safe instantiation of `v2026ConcreteExecModelWithUnsafe`. -/
def v2026ConcreteExecModel :
    ExecutionModel ConcreteMirProgram CapturedMir Nat
      (List Value × Memory) Value Memory :=
  v2026ConcreteExecModelWithUnsafe (fun _ => false)

/-- Interprocedural static-intactness bridge for `v2026ConcreteExecModelWithUnsafe`:
for EVERY admitted `ConcreteMirProgram` (whether `linkCrateBodies` is `false` or
`true`), any valid entry state `q` of any body `body` in `prog.bodies`
(`entryDom body q`) automatically satisfies
`RootEntryMemoryForProgram body prog.effectiveCallees q.2` (so NO admitted
program can suffer spurious counterexamples from tampered or omitted
linked-callee statics). -/
theorem allStaticsIntact_of_programAdmitted_and_entryDom
    {isUnsafe : CapturedMir → Bool}
    {prog : ConcreteMirProgram} {defId : Nat} {body : CapturedMir}
    {q : List Value × Memory}
    (hAdm : (v2026ConcreteExecModelWithUnsafe isUnsafe).programAdmitted prog = true)
    (hGet : Trusted.Sequence.get? prog.bodies defId = some body)
    (hDom : (v2026ConcreteExecModelWithUnsafe isUnsafe).entryDom body q) :
    RootEntryMemoryForProgram body prog.effectiveCallees q.2 := by
  cases hBs : prog.bodies with
  | nil =>
    rw [hBs] at hGet
    cases hGet
  | cons b0 rest =>
    have hAdm' :
        (allBodiesWellFormed (b0 :: rest) &&
          allBodiesWellFormed prog.callees &&
          uniqueBodyPaths ((b0 :: rest) ++ prog.callees) &&
          allCalleeStaticsCovered (b0 :: rest) prog.effectiveCallees) = true := by
      dsimp only [v2026ConcreteExecModelWithUnsafe] at hAdm
      rw [hBs] at hAdm
      exact hAdm
    have hAllCov : allCalleeStaticsCovered prog.bodies prog.effectiveCallees = true := by
      rw [hBs]
      exact (bool_and_eq_true hAdm').2
    have hBodyCov := calleesStaticsCoveredByBody_of_get? hAllCov hGet
    exact ⟨hDom.2.2.2,
      allStaticsIntact_of_calleesStaticsCoveredByBody hBodyCov hDom.2.2.2.2.2.2⟩

/-- Concrete genuine-UB (`.faulted .ub`) execution establishes `BodyRefutesUB`
on `v2026ConcreteExecModelWithUnsafe isUnsafe` whenever `safetyPre` holds for
unsafe bodies (`isUnsafe body = true → r.safetyPre (args, mem₀)`). -/
theorem bodyRefutesUB_of_execFault_withUnsafe
    {isUnsafe : CapturedMir → Bool}
    {prog : ConcreteMirProgram} {defId : Nat} {gaps : List DisclosedGap}
    {body : CapturedMir} {r : RefutationEntry Nat (List Value × Memory)}
    {fuel : Nat} {args : List Value} {mem₀ : Memory}
    {tr : List (Event MirEffect)}
    (hGet : Trusted.Sequence.get? prog.bodies defId = some body)
    (hId : body.defPath = r.identity)
    (hSig : Nat.beq body.argCount r.sig = true)
    (hWf : body.wellFormed = true)
    (hArity : Trusted.Sequence.length args = body.argCount)
    (hArgsTy : argsMatchCalleeParamTys body args)
    (hRoot : RootEntryMemoryFor body mem₀)
    (hDisclosed : isUnsafe body = true → unsafeFnClassificationGapFor body.defPath ∈ gaps)
    (hSafetyPre : isUnsafe body = true → r.safetyPre (args, mem₀))
    (hWitnessPre : r.witnessPre (args, mem₀))
    (hExec : execMirConcreteWithCallees fuel body prog.effectiveCallees args mem₀ =
      .faulted .ub tr) :
    BodyRefutesUB (v2026ConcreteExecModelWithUnsafe isUnsafe) prog defId gaps body r := by
  have hReq : ∀ g,
      g ∈ (v2026ConcreteExecModelWithUnsafe isUnsafe).requiredGaps body → g ∈ gaps := by
    intro g hg
    dsimp only [v2026ConcreteExecModelWithUnsafe] at hg
    cases hU : isUnsafe body with
    | false =>
      rw [hU] at hg
      have hg' : g ∈ ([] : List DisclosedGap) := hg
      cases hg'
    | true =>
      rw [hU] at hg
      have hg' : g ∈ [unsafeFnClassificationGapFor body.defPath] := hg
      cases hg' with
      | head _ => exact hDisclosed hU
      | tail _ hTl => cases hTl
  refine ⟨rfl, hId, hSig, hReq, (args, mem₀),
    ⟨hWf, hArity, hArgsTy, hRoot⟩,
    hSafetyPre, hWitnessPre, ?_⟩
  dsimp only [v2026ConcreteExecModelWithUnsafe]
  rw [hGet]
  exact ⟨fuel, tr, hExec⟩

/-- Safe-body specialization of `bodyRefutesUB_of_execFault_withUnsafe`. -/
theorem bodyRefutesUB_of_execFault
    {prog : ConcreteMirProgram} {defId : Nat} {gaps : List DisclosedGap}
    {body : CapturedMir} {r : RefutationEntry Nat (List Value × Memory)}
    {fuel : Nat} {args : List Value} {mem₀ : Memory}
    {tr : List (Event MirEffect)}
    (hGet : Trusted.Sequence.get? prog.bodies defId = some body)
    (hId : body.defPath = r.identity)
    (hSig : Nat.beq body.argCount r.sig = true)
    (hWf : body.wellFormed = true)
    (hArity : Trusted.Sequence.length args = body.argCount)
    (hArgsTy : argsMatchCalleeParamTys body args)
    (hRoot : RootEntryMemoryFor body mem₀)
    (hWitnessPre : r.witnessPre (args, mem₀))
    (hExec : execMirConcreteWithCallees fuel body prog.effectiveCallees args mem₀ =
      .faulted .ub tr) :
    BodyRefutesUB v2026ConcreteExecModel prog defId gaps body r :=
  bodyRefutesUB_of_execFault_withUnsafe (isUnsafe := fun _ => false)
    hGet hId hSig hWf hArity hArgsTy hRoot
    (fun hU => Bool.noConfusion hU)
    (fun hU => Bool.noConfusion hU) hWitnessPre hExec

/-- An `unsafe` classification for `body.defPath` that is NOT disclosed in
`gaps` certifies nothing: no `VerifiedEntry` can be satisfied for `body`, even
if some OTHER item's `unsafe` gap is present in `gaps`. -/
theorem not_bodySatisfiesEntry_of_undisclosed_unsafe
    {isUnsafe : CapturedMir → Bool}
    {prog : ConcreteMirProgram} {defId : Nat} {gaps : List DisclosedGap}
    {body : CapturedMir}
    {e : VerifiedEntry Nat (List Value × Memory) Value Memory}
    (hUnsafe : isUnsafe body = true)
    (hUndisclosed : ¬ unsafeFnClassificationGapFor body.defPath ∈ gaps) :
    ¬ BodySatisfiesEntry (v2026ConcreteExecModelWithUnsafe isUnsafe)
        prog defId gaps body e := by
  intro hSat
  have hReq := hSat.2.2.2.1
  dsimp only [v2026ConcreteExecModelWithUnsafe] at hReq
  rw [hUnsafe] at hReq
  exact hUndisclosed (hReq (unsafeFnClassificationGapFor body.defPath) (List.Mem.head _))

/-- An undisclosed per-item `unsafe` classification cannot back `BodyRefutesUB`
either. -/
theorem not_bodyRefutesUB_of_undisclosed_unsafe
    {isUnsafe : CapturedMir → Bool}
    {prog : ConcreteMirProgram} {defId : Nat} {gaps : List DisclosedGap}
    {body : CapturedMir} {r : RefutationEntry Nat (List Value × Memory)}
    (hUnsafe : isUnsafe body = true)
    (hUndisclosed : ¬ unsafeFnClassificationGapFor body.defPath ∈ gaps) :
    ¬ BodyRefutesUB (v2026ConcreteExecModelWithUnsafe isUnsafe)
        prog defId gaps body r := by
  intro hRef
  have hReq := hRef.2.2.2.1
  dsimp only [v2026ConcreteExecModelWithUnsafe] at hReq
  rw [hUnsafe] at hReq
  exact hUndisclosed (hReq (unsafeFnClassificationGapFor body.defPath) (List.Mem.head _))

/-- When `isUnsafe body = true`, caller misuse violating `r.safetyPre` can
NEVER establish `BodyRefutesUB`: if every `entryDom` input satisfying
`r.safetyPre ∧ r.witnessPre` avoids `faultsUB`, then `¬ BodyRefutesUB`. -/
theorem not_bodyRefutesUB_of_unsafe_safetyPre_blocks
    {isUnsafe : CapturedMir → Bool}
    {prog : ConcreteMirProgram} {defId : Nat} {gaps : List DisclosedGap}
    {body : CapturedMir} {r : RefutationEntry Nat (List Value × Memory)}
    (hUnsafe : isUnsafe body = true)
    (hNoUbUnderSafety : ∀ q,
      (v2026ConcreteExecModelWithUnsafe isUnsafe).entryDom body q →
      r.safetyPre q →
      r.witnessPre q →
      ¬ (v2026ConcreteExecModelWithUnsafe isUnsafe).faultsUB
          ((v2026ConcreteExecModelWithUnsafe isUnsafe).execForBody prog defId) q) :
    ¬ BodyRefutesUB (v2026ConcreteExecModelWithUnsafe isUnsafe) prog defId gaps body r := by
  intro hRef
  rcases hRef with ⟨_, _, _, _, q, hDom, hSafeImp, hWit, hUb⟩
  exact hNoUbUnderSafety q hDom (hSafeImp hUnsafe) hWit hUb

/-- `v2026ConcreteExecModelWithUnsafe.faultsUB` is never satisfied by a concrete
run whose terminal outcome is anything other than genuine `FailureKind.ub`. -/
theorem not_faultsUB_of_exec_withUnsafe
    {isUnsafe : CapturedMir → Bool}
    {prog : ConcreteMirProgram} {defId : Nat} {body : CapturedMir}
    {fuel : Nat} {args : List Value} {mem₀ : Memory} {out : ConcreteOutcome}
    (hGet : Trusted.Sequence.get? prog.bodies defId = some body)
    (hExec : execMirConcreteWithCallees fuel body prog.effectiveCallees args mem₀ = out)
    (hNe : out ≠ .outOfFuel)
    (hNotUb : ∀ tr, out ≠ .faulted .ub tr) :
    ¬ (v2026ConcreteExecModelWithUnsafe isUnsafe).faultsUB
        ((v2026ConcreteExecModelWithUnsafe isUnsafe).execForBody prog defId)
        (args, mem₀) := by
  intro hUb
  dsimp only [v2026ConcreteExecModelWithUnsafe] at hUb
  rw [hGet] at hUb
  rcases hUb with ⟨fuel', tr, hFault⟩
  exact hNotUb tr
    (execMirConcreteWithCallees_det hNe (fun h => ConcreteOutcome.noConfusion h)
      hExec hFault)

/-- Safe-model specialization of `not_faultsUB_of_exec_withUnsafe`. -/
theorem not_faultsUB_of_exec
    {prog : ConcreteMirProgram} {defId : Nat} {body : CapturedMir}
    {fuel : Nat} {args : List Value} {mem₀ : Memory} {out : ConcreteOutcome}
    (hGet : Trusted.Sequence.get? prog.bodies defId = some body)
    (hExec : execMirConcreteWithCallees fuel body prog.effectiveCallees args mem₀ = out)
    (hNe : out ≠ .outOfFuel)
    (hNotUb : ∀ tr, out ≠ .faulted .ub tr) :
    ¬ v2026ConcreteExecModel.faultsUB
        (v2026ConcreteExecModel.execForBody prog defId) (args, mem₀) :=
  not_faultsUB_of_exec_withUnsafe (isUnsafe := fun _ => false) hGet hExec hNe hNotUb

/-- A missing body index can never back a UB refutation on
`v2026ConcreteExecModel`. -/
theorem not_faultsUB_of_missing_body
    {prog : ConcreteMirProgram} {defId : Nat} {q : List Value × Memory}
    (hGet : Trusted.Sequence.get? prog.bodies defId = none) :
    ¬ v2026ConcreteExecModel.faultsUB
        (v2026ConcreteExecModel.execForBody prog defId) q := by
  intro hUb
  dsimp only [v2026ConcreteExecModel, v2026ConcreteExecModelWithUnsafe] at hUb
  rw [hGet] at hUb
  exact hUb

/-- Concrete violating return refutes `BodySatisfiesEntry` on
`v2026ConcreteExecModelWithUnsafe isUnsafe`. -/
theorem refute_bodySatisfiesEntry_of_execReturn_withUnsafe
    {isUnsafe : CapturedMir → Bool}
    {prog : ConcreteMirProgram} {defId : Nat} {gaps : List DisclosedGap}
    {body : CapturedMir}
    {e : VerifiedEntry Nat (List Value × Memory) Value Memory}
    {fuel : Nat} {args : List Value} {mem₀ : Memory}
    {retVal' : Value} {mem₁' : Memory} {tr : List (Event MirEffect)}
    (hGet : Trusted.Sequence.get? prog.bodies defId = some body)
    (hWf : body.wellFormed = true)
    (hArity : Trusted.Sequence.length args = body.argCount)
    (hArgsTy : argsMatchCalleeParamTys body args)
    (hRoot : RootEntryMemoryFor body mem₀)
    (hSafePre : isUnsafe body = true → e.contract.safetyPre (args, mem₀))
    (hBehPre : e.contract.behaviorPre (args, mem₀))
    (hExec : execMirConcreteWithCallees fuel body prog.effectiveCallees args mem₀ =
      .returned retVal' mem₁' tr)
    (hBad : ¬ e.contract.postReturn (args, mem₀) retVal' mem₁') :
    ¬ BodySatisfiesEntry (v2026ConcreteExecModelWithUnsafe isUnsafe)
        prog defId gaps body e := by
  intro hSat
  have hEffPre : e.contract.effectiveBehaviorPre (isUnsafe body) (args, mem₀) :=
    ⟨hSafePre, hBehPre⟩
  have hProd :
      (v2026ConcreteExecModelWithUnsafe isUnsafe).produces
        ((v2026ConcreteExecModelWithUnsafe isUnsafe).execForBody prog defId)
        (args, mem₀) (.returned retVal' mem₁') := by
    dsimp only [v2026ConcreteExecModelWithUnsafe]
    rw [hGet]
    exact ⟨fuel, tr, hExec⟩
  exact hBad ((hSat.2.2.2.2.2.1 (args, mem₀) ⟨hWf, hArity, hArgsTy, hRoot⟩ hEffPre).2.1
    retVal' mem₁' hProd).2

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
    (hRoot : RootEntryMemoryFor body mem₀)
    (hBehPre : e.contract.behaviorPre (args, mem₀))
    (hExec : execMirConcreteWithCallees fuel body prog.effectiveCallees args mem₀ =
      .returned retVal' mem₁' tr)
    (hBad : ¬ e.contract.postReturn (args, mem₀) retVal' mem₁') :
    ¬ BodySatisfiesEntry v2026ConcreteExecModel prog defId gaps body e :=
  refute_bodySatisfiesEntry_of_execReturn_withUnsafe (isUnsafe := fun _ => false)
    hGet hWf hArity hArgsTy hRoot (fun h => Bool.noConfusion h) hBehPre hExec hBad

/-- Concrete `.faulted` execution inside `safetyPre` refutes
`BodySatisfiesEntry` on `v2026ConcreteExecModelWithUnsafe isUnsafe`. -/
theorem refute_bodySatisfiesEntry_of_execFault_withUnsafe
    {isUnsafe : CapturedMir → Bool}
    {prog : ConcreteMirProgram} {defId : Nat} {gaps : List DisclosedGap}
    {body : CapturedMir}
    {e : VerifiedEntry Nat (List Value × Memory) Value Memory}
    {fuel : Nat} {args : List Value} {mem₀ : Memory}
    {fk : FailureKind} {tr : List (Event MirEffect)}
    (hGet : Trusted.Sequence.get? prog.bodies defId = some body)
    (hWf : body.wellFormed = true)
    (hArity : Trusted.Sequence.length args = body.argCount)
    (hArgsTy : argsMatchCalleeParamTys body args)
    (hRoot : RootEntryMemoryFor body mem₀)
    (hSafePre : isUnsafe body = true → e.contract.safetyPre (args, mem₀))
    (hExec : execMirConcreteWithCallees fuel body prog.effectiveCallees args mem₀ =
      .faulted fk tr) :
    ¬ BodySatisfiesEntry (v2026ConcreteExecModelWithUnsafe isUnsafe)
        prog defId gaps body e := by
  intro hSat
  have hSafe :
      (v2026ConcreteExecModelWithUnsafe isUnsafe).wellFormed
        ((v2026ConcreteExecModelWithUnsafe isUnsafe).execForBody prog defId)
        (args, mem₀) :=
    hSat.2.2.2.2.1 (args, mem₀) ⟨hWf, hArity, hArgsTy, hRoot⟩ hSafePre
  dsimp only [v2026ConcreteExecModelWithUnsafe] at hSafe
  rw [hGet] at hSafe
  exact hSafe.1 ⟨fuel, fk, tr, hExec⟩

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
    (hRoot : RootEntryMemoryFor body mem₀)
    (hExec : execMirConcreteWithCallees fuel body prog.effectiveCallees args mem₀ =
      .faulted fk tr) :
    ¬ BodySatisfiesEntry v2026ConcreteExecModel prog defId gaps body e :=
  refute_bodySatisfiesEntry_of_execFault_withUnsafe (isUnsafe := fun _ => false)
    hGet hWf hArity hArgsTy hRoot (fun h => Bool.noConfusion h) hExec

/-- A concrete run stopping at an unresolved external call inside `safetyPre`
refutes `BodySatisfiesEntry` on `v2026ConcreteExecModelWithUnsafe isUnsafe`. -/
theorem refute_bodySatisfiesEntry_of_execExternalCall_withUnsafe
    {isUnsafe : CapturedMir → Bool}
    {prog : ConcreteMirProgram} {defId : Nat} {gaps : List DisclosedGap}
    {body : CapturedMir}
    {e : VerifiedEntry Nat (List Value × Memory) Value Memory}
    {fuel : Nat} {args : List Value} {mem₀ : Memory}
    {req : MirCallReq} {tr : List (Event MirEffect)}
    (hGet : Trusted.Sequence.get? prog.bodies defId = some body)
    (hWf : body.wellFormed = true)
    (hArity : Trusted.Sequence.length args = body.argCount)
    (hArgsTy : argsMatchCalleeParamTys body args)
    (hRoot : RootEntryMemoryFor body mem₀)
    (hSafePre : isUnsafe body = true → e.contract.safetyPre (args, mem₀))
    (hExec : execMirConcreteWithCallees fuel body prog.effectiveCallees args mem₀ =
      .externalCall req tr) :
    ¬ BodySatisfiesEntry (v2026ConcreteExecModelWithUnsafe isUnsafe)
        prog defId gaps body e := by
  intro hSat
  have hSafe :
      (v2026ConcreteExecModelWithUnsafe isUnsafe).wellFormed
        ((v2026ConcreteExecModelWithUnsafe isUnsafe).execForBody prog defId)
        (args, mem₀) :=
    hSat.2.2.2.2.1 (args, mem₀) ⟨hWf, hArity, hArgsTy, hRoot⟩ hSafePre
  dsimp only [v2026ConcreteExecModelWithUnsafe] at hSafe
  rw [hGet] at hSafe
  exact hSafe.2 ⟨fuel, req, tr, hExec⟩

/-- A concrete run stopping at an unresolved external call refutes
`BodySatisfiesEntry` on `v2026ConcreteExecModel` (fail-closed: an unlinked
callee can never be vacuously certified, whatever the contract says). -/
theorem refute_bodySatisfiesEntry_of_execExternalCall
    {prog : ConcreteMirProgram} {defId : Nat} {gaps : List DisclosedGap}
    {body : CapturedMir}
    {e : VerifiedEntry Nat (List Value × Memory) Value Memory}
    {fuel : Nat} {args : List Value} {mem₀ : Memory}
    {req : MirCallReq} {tr : List (Event MirEffect)}
    (hGet : Trusted.Sequence.get? prog.bodies defId = some body)
    (hWf : body.wellFormed = true)
    (hArity : Trusted.Sequence.length args = body.argCount)
    (hArgsTy : argsMatchCalleeParamTys body args)
    (hRoot : RootEntryMemoryFor body mem₀)
    (hExec : execMirConcreteWithCallees fuel body prog.effectiveCallees args mem₀ =
      .externalCall req tr) :
    ¬ BodySatisfiesEntry v2026ConcreteExecModel prog defId gaps body e :=
  refute_bodySatisfiesEntry_of_execExternalCall_withUnsafe (isUnsafe := fun _ => false)
    hGet hWf hArity hArgsTy hRoot (fun h => Bool.noConfusion h) hExec

/-- Concrete `.panicked` execution refutes `BodySatisfiesEntry` on
`v2026ConcreteExecModelWithUnsafe isUnsafe` when `noUnwind = true`. -/
theorem refute_bodySatisfiesEntry_of_execPanic_withUnsafe
    {isUnsafe : CapturedMir → Bool}
    {prog : ConcreteMirProgram} {defId : Nat} {gaps : List DisclosedGap}
    {body : CapturedMir}
    {e : VerifiedEntry Nat (List Value × Memory) Value Memory}
    {fuel : Nat} {args : List Value} {mem₀ : Memory}
    {tr : List (Event MirEffect)}
    (hGet : Trusted.Sequence.get? prog.bodies defId = some body)
    (hWf : body.wellFormed = true)
    (hArity : Trusted.Sequence.length args = body.argCount)
    (hArgsTy : argsMatchCalleeParamTys body args)
    (hRoot : RootEntryMemoryFor body mem₀)
    (hSafePre : isUnsafe body = true → e.contract.safetyPre (args, mem₀))
    (hBehPre : e.contract.behaviorPre (args, mem₀))
    (hNoUnwind : e.contract.effects.noUnwind = true)
    (hExec : execMirConcreteWithCallees fuel body prog.effectiveCallees args mem₀ =
      .panicked tr) :
    ¬ BodySatisfiesEntry (v2026ConcreteExecModelWithUnsafe isUnsafe)
        prog defId gaps body e := by
  intro hSat
  have hEffPre : e.contract.effectiveBehaviorPre (isUnsafe body) (args, mem₀) :=
    ⟨hSafePre, hBehPre⟩
  have hProd :
      (v2026ConcreteExecModelWithUnsafe isUnsafe).produces
        ((v2026ConcreteExecModelWithUnsafe isUnsafe).execForBody prog defId)
        (args, mem₀) (.unwound mem₀) := by
    dsimp only [v2026ConcreteExecModelWithUnsafe]
    rw [hGet]
    exact ⟨fuel, tr, hExec⟩
  have hUnw := (hSat.2.2.2.2.2.1 (args, mem₀) ⟨hWf, hArity, hArgsTy, hRoot⟩ hEffPre).2.2.1
    mem₀ hProd
  rw [hNoUnwind] at hUnw
  cases hUnw.2.1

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
    (hRoot : RootEntryMemoryFor body mem₀)
    (hBehPre : e.contract.behaviorPre (args, mem₀))
    (hNoUnwind : e.contract.effects.noUnwind = true)
    (hExec : execMirConcreteWithCallees fuel body prog.effectiveCallees args mem₀ =
      .panicked tr) :
    ¬ BodySatisfiesEntry v2026ConcreteExecModel prog defId gaps body e :=
  refute_bodySatisfiesEntry_of_execPanic_withUnsafe (isUnsafe := fun _ => false)
    hGet hWf hArity hArgsTy hRoot (fun h => Bool.noConfusion h) hBehPre hNoUnwind hExec

/-- Concrete `.panicked` execution refutes `BodySatisfiesEntry` on
`v2026ConcreteExecModelWithUnsafe isUnsafe` whenever `postUnwind` rejects SOME
memory `mBad`, even with `noUnwind = false`. -/
theorem refute_bodySatisfiesEntry_of_execPanic_postUnwind_withUnsafe
    {isUnsafe : CapturedMir → Bool}
    {prog : ConcreteMirProgram} {defId : Nat} {gaps : List DisclosedGap}
    {body : CapturedMir}
    {e : VerifiedEntry Nat (List Value × Memory) Value Memory}
    {fuel : Nat} {args : List Value} {mem₀ mBad : Memory}
    {tr : List (Event MirEffect)}
    (hGet : Trusted.Sequence.get? prog.bodies defId = some body)
    (hWf : body.wellFormed = true)
    (hArity : Trusted.Sequence.length args = body.argCount)
    (hArgsTy : argsMatchCalleeParamTys body args)
    (hRoot : RootEntryMemoryFor body mem₀)
    (hSafePre : isUnsafe body = true → e.contract.safetyPre (args, mem₀))
    (hBehPre : e.contract.behaviorPre (args, mem₀))
    (hExec : execMirConcreteWithCallees fuel body prog.effectiveCallees args mem₀ =
      .panicked tr)
    (hBad : ¬ e.contract.postUnwind (args, mem₀) mBad) :
    ¬ BodySatisfiesEntry (v2026ConcreteExecModelWithUnsafe isUnsafe)
        prog defId gaps body e := by
  intro hSat
  have hEffPre : e.contract.effectiveBehaviorPre (isUnsafe body) (args, mem₀) :=
    ⟨hSafePre, hBehPre⟩
  have hProd :
      (v2026ConcreteExecModelWithUnsafe isUnsafe).produces
        ((v2026ConcreteExecModelWithUnsafe isUnsafe).execForBody prog defId)
        (args, mem₀) (.unwound mBad) := by
    dsimp only [v2026ConcreteExecModelWithUnsafe]
    rw [hGet]
    exact ⟨fuel, tr, hExec⟩
  exact hBad ((hSat.2.2.2.2.2.1 (args, mem₀) ⟨hWf, hArity, hArgsTy, hRoot⟩ hEffPre).2.2.1
    mBad hProd).2.2

/-- Concrete `.panicked` execution refutes `BodySatisfiesEntry` whenever the
entry's `postUnwind` rejects SOME memory `mBad`, even with `noUnwind = false`. -/
theorem refute_bodySatisfiesEntry_of_execPanic_postUnwind
    {prog : ConcreteMirProgram} {defId : Nat} {gaps : List DisclosedGap}
    {body : CapturedMir}
    {e : VerifiedEntry Nat (List Value × Memory) Value Memory}
    {fuel : Nat} {args : List Value} {mem₀ mBad : Memory}
    {tr : List (Event MirEffect)}
    (hGet : Trusted.Sequence.get? prog.bodies defId = some body)
    (hWf : body.wellFormed = true)
    (hArity : Trusted.Sequence.length args = body.argCount)
    (hArgsTy : argsMatchCalleeParamTys body args)
    (hRoot : RootEntryMemoryFor body mem₀)
    (hBehPre : e.contract.behaviorPre (args, mem₀))
    (hExec : execMirConcreteWithCallees fuel body prog.effectiveCallees args mem₀ =
      .panicked tr)
    (hBad : ¬ e.contract.postUnwind (args, mem₀) mBad) :
    ¬ BodySatisfiesEntry v2026ConcreteExecModel prog defId gaps body e :=
  refute_bodySatisfiesEntry_of_execPanic_postUnwind_withUnsafe (isUnsafe := fun _ => false)
    hGet hWf hArity hArgsTy hRoot (fun h => Bool.noConfusion h) hBehPre hExec hBad

/-- Concrete `.aborted` execution refutes `BodySatisfiesEntry` on
`v2026ConcreteExecModelWithUnsafe isUnsafe` when `noAbort = true`. -/
theorem refute_bodySatisfiesEntry_of_execAbort_withUnsafe
    {isUnsafe : CapturedMir → Bool}
    {prog : ConcreteMirProgram} {defId : Nat} {gaps : List DisclosedGap}
    {body : CapturedMir}
    {e : VerifiedEntry Nat (List Value × Memory) Value Memory}
    {fuel : Nat} {args : List Value} {mem₀ : Memory}
    {tr : List (Event MirEffect)}
    (hGet : Trusted.Sequence.get? prog.bodies defId = some body)
    (hWf : body.wellFormed = true)
    (hArity : Trusted.Sequence.length args = body.argCount)
    (hArgsTy : argsMatchCalleeParamTys body args)
    (hRoot : RootEntryMemoryFor body mem₀)
    (hSafePre : isUnsafe body = true → e.contract.safetyPre (args, mem₀))
    (hBehPre : e.contract.behaviorPre (args, mem₀))
    (hNoAbort : e.contract.effects.noAbort = true)
    (hExec : execMirConcreteWithCallees fuel body prog.effectiveCallees args mem₀ =
      .aborted tr) :
    ¬ BodySatisfiesEntry (v2026ConcreteExecModelWithUnsafe isUnsafe)
        prog defId gaps body e := by
  intro hSat
  have hEffPre : e.contract.effectiveBehaviorPre (isUnsafe body) (args, mem₀) :=
    ⟨hSafePre, hBehPre⟩
  have hProd :
      (v2026ConcreteExecModelWithUnsafe isUnsafe).produces
        ((v2026ConcreteExecModelWithUnsafe isUnsafe).execForBody prog defId)
        (args, mem₀) (.aborted mem₀) := by
    dsimp only [v2026ConcreteExecModelWithUnsafe]
    rw [hGet]
    exact ⟨fuel, tr, hExec⟩
  have hAb := (hSat.2.2.2.2.2.1 (args, mem₀) ⟨hWf, hArity, hArgsTy, hRoot⟩ hEffPre).2.2.2
    mem₀ hProd
  rw [hNoAbort] at hAb
  cases hAb.2.1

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
    (hRoot : RootEntryMemoryFor body mem₀)
    (hBehPre : e.contract.behaviorPre (args, mem₀))
    (hNoAbort : e.contract.effects.noAbort = true)
    (hExec : execMirConcreteWithCallees fuel body prog.effectiveCallees args mem₀ =
      .aborted tr) :
    ¬ BodySatisfiesEntry v2026ConcreteExecModel prog defId gaps body e :=
  refute_bodySatisfiesEntry_of_execAbort_withUnsafe (isUnsafe := fun _ => false)
    hGet hWf hArity hArgsTy hRoot (fun h => Bool.noConfusion h) hBehPre hNoAbort hExec

/-- Concrete `.aborted` execution refutes `BodySatisfiesEntry` on
`v2026ConcreteExecModelWithUnsafe isUnsafe` whenever `postAbort` rejects SOME
memory `mBad`, even with `noAbort = false`. -/
theorem refute_bodySatisfiesEntry_of_execAbort_postAbort_withUnsafe
    {isUnsafe : CapturedMir → Bool}
    {prog : ConcreteMirProgram} {defId : Nat} {gaps : List DisclosedGap}
    {body : CapturedMir}
    {e : VerifiedEntry Nat (List Value × Memory) Value Memory}
    {fuel : Nat} {args : List Value} {mem₀ mBad : Memory}
    {tr : List (Event MirEffect)}
    (hGet : Trusted.Sequence.get? prog.bodies defId = some body)
    (hWf : body.wellFormed = true)
    (hArity : Trusted.Sequence.length args = body.argCount)
    (hArgsTy : argsMatchCalleeParamTys body args)
    (hRoot : RootEntryMemoryFor body mem₀)
    (hSafePre : isUnsafe body = true → e.contract.safetyPre (args, mem₀))
    (hBehPre : e.contract.behaviorPre (args, mem₀))
    (hExec : execMirConcreteWithCallees fuel body prog.effectiveCallees args mem₀ =
      .aborted tr)
    (hBad : ¬ e.contract.postAbort (args, mem₀) mBad) :
    ¬ BodySatisfiesEntry (v2026ConcreteExecModelWithUnsafe isUnsafe)
        prog defId gaps body e := by
  intro hSat
  have hEffPre : e.contract.effectiveBehaviorPre (isUnsafe body) (args, mem₀) :=
    ⟨hSafePre, hBehPre⟩
  have hProd :
      (v2026ConcreteExecModelWithUnsafe isUnsafe).produces
        ((v2026ConcreteExecModelWithUnsafe isUnsafe).execForBody prog defId)
        (args, mem₀) (.aborted mBad) := by
    dsimp only [v2026ConcreteExecModelWithUnsafe]
    rw [hGet]
    exact ⟨fuel, tr, hExec⟩
  exact hBad ((hSat.2.2.2.2.2.1 (args, mem₀) ⟨hWf, hArity, hArgsTy, hRoot⟩ hEffPre).2.2.2
    mBad hProd).2.2

/-- Concrete `.aborted` execution refutes `BodySatisfiesEntry` whenever the
entry's `postAbort` rejects SOME memory `mBad`, even with `noAbort = false`. -/
theorem refute_bodySatisfiesEntry_of_execAbort_postAbort
    {prog : ConcreteMirProgram} {defId : Nat} {gaps : List DisclosedGap}
    {body : CapturedMir}
    {e : VerifiedEntry Nat (List Value × Memory) Value Memory}
    {fuel : Nat} {args : List Value} {mem₀ mBad : Memory}
    {tr : List (Event MirEffect)}
    (hGet : Trusted.Sequence.get? prog.bodies defId = some body)
    (hWf : body.wellFormed = true)
    (hArity : Trusted.Sequence.length args = body.argCount)
    (hArgsTy : argsMatchCalleeParamTys body args)
    (hRoot : RootEntryMemoryFor body mem₀)
    (hBehPre : e.contract.behaviorPre (args, mem₀))
    (hExec : execMirConcreteWithCallees fuel body prog.effectiveCallees args mem₀ =
      .aborted tr)
    (hBad : ¬ e.contract.postAbort (args, mem₀) mBad) :
    ¬ BodySatisfiesEntry v2026ConcreteExecModel prog defId gaps body e :=
  refute_bodySatisfiesEntry_of_execAbort_postAbort_withUnsafe (isUnsafe := fun _ => false)
    hGet hWf hArity hArgsTy hRoot (fun h => Bool.noConfusion h) hBehPre hExec hBad

/-- A program rejected by `programAdmitted` (e.g. malformed callees, duplicate
callee `defPath`s, or split-brain callee spoofing where `prog.callees` shadows
a `defPath` in `prog.bodies`) can NEVER satisfy `EnvelopeTheorem`. -/
theorem not_envelopeTheorem_of_programAdmitted_false
    {isUnsafe : CapturedMir → Bool}
    {prog : ConcreteMirProgram}
    {entries : List (VerifiedEntry Nat (List Value × Memory) Value Memory)}
    {stubs : List (AssumedStub Nat (List Value × Memory) Value Memory)}
    {refs : List (RefutationEntry Nat (List Value × Memory))}
    {shapes : List ClaimShape} {gaps : List DisclosedGap}
    (hNotAdm : (v2026ConcreteExecModelWithUnsafe isUnsafe).programAdmitted prog = false) :
    ¬ EnvelopeTheorem
        (mkEnvelope (v2026ConcreteExecModelWithUnsafe isUnsafe)
          prog entries stubs refs shapes gaps) := by
  intro hEnv
  have hAdm : (v2026ConcreteExecModelWithUnsafe isUnsafe).programAdmitted prog = true :=
    hEnv.1.2.1
  rw [hNotAdm] at hAdm
  cases hAdm

/-- Refute a structured `EnvelopeTheorem` on
`v2026ConcreteExecModelWithUnsafe isUnsafe` whenever some declared entry
`e ∈ entries` cannot be satisfied by any body in `prog`. -/
theorem refute_envelopeTheorem_of_no_bodySatisfiesEntry_withUnsafe
    {isUnsafe : CapturedMir → Bool}
    {prog : ConcreteMirProgram}
    {entries : List (VerifiedEntry Nat (List Value × Memory) Value Memory)}
    {stubs : List (AssumedStub Nat (List Value × Memory) Value Memory)}
    {refs : List (RefutationEntry Nat (List Value × Memory))}
    {shapes : List ClaimShape} {gaps : List DisclosedGap}
    {e : VerifiedEntry Nat (List Value × Memory) Value Memory}
    (hMem : e ∈ entries)
    (hAllFail : AllBodiesAt
      (fun idx body =>
        ¬ BodySatisfiesEntry (v2026ConcreteExecModelWithUnsafe isUnsafe)
            prog idx gaps body e)
      prog.bodies) :
    ¬ EnvelopeTheorem
        (mkEnvelope (v2026ConcreteExecModelWithUnsafe isUnsafe)
          prog entries stubs refs shapes gaps) := by
  intro hEnv
  rcases hEnv.2.2.2.1 e hMem with ⟨defId, body, hAt, hSat⟩
  exact forall_get?_of_allBodiesAt prog.bodies _ defId body hAllFail hAt hSat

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
        (mkEnvelope v2026ConcreteExecModel prog entries stubs refs shapes gaps) :=
  refute_envelopeTheorem_of_no_bodySatisfiesEntry_withUnsafe
    (isUnsafe := fun _ => false) hMem hAllFail

/-- Specialized single-body `EnvelopeTheorem` refutation on
`v2026ConcreteExecModelWithUnsafe isUnsafe`. -/
theorem refute_singleBody_envelopeTheorem_withUnsafe
    {isUnsafe : CapturedMir → Bool}
    {body : CapturedMir} {callees : List CapturedMir}
    {entries : List (VerifiedEntry Nat (List Value × Memory) Value Memory)}
    {stubs : List (AssumedStub Nat (List Value × Memory) Value Memory)}
    {refs : List (RefutationEntry Nat (List Value × Memory))}
    {shapes : List ClaimShape} {gaps : List DisclosedGap}
    {e : VerifiedEntry Nat (List Value × Memory) Value Memory}
    (hMem : e ∈ entries)
    (hNotSat : ¬ BodySatisfiesEntry (v2026ConcreteExecModelWithUnsafe isUnsafe)
      { bodies := [body], callees := callees } 0 gaps body e) :
    ¬ EnvelopeTheorem
        (mkEnvelope (v2026ConcreteExecModelWithUnsafe isUnsafe)
          { bodies := [body], callees := callees }
          entries stubs refs shapes gaps) :=
  refute_envelopeTheorem_of_no_bodySatisfiesEntry_withUnsafe hMem ⟨hNotSat, True.intro⟩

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
  refute_singleBody_envelopeTheorem_withUnsafe (isUnsafe := fun _ => false) hMem hNotSat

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
  no_vacuous_precondition_entry w ⟨w.h_wf, w.h_arity, w.h_args_ty, w.h_root.1⟩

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
    (hRootMut : RootEntryMemoryFor bodyMut wGood.mem₀)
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
      prog.effectiveCallees = callees →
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
      execMirConcreteWithCallees fuelMut bodyMut prog.effectiveCallees
        wGood.args wGood.mem₀ = .returned retVal' mem₁' trMut := by
    rw [hCallees]
    exact hExecMut
  exact refute_bodySatisfiesEntry_of_execReturn hGet hWfMut hArityMut
    hArgsTyMut hRootMut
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

/-- A violating mutant return on the baseline's own input proves the mutant is
a genuinely different `CapturedMir` body: by determinism of
`execMirConcreteWithCallees`, `bodyMut = bodyGood` would force the mutant to
return the accepted `(wGood.retVal, wGood.mem₁)`. -/
theorem spec_distinguishes_mutant_bodies_ne
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (wGood : ConcreteAdmitWitness bodyGood callees pre post)
    {fuelMut : Nat} {retVal' : Value} {mem₁' : Memory}
    {trMut : List (Event MirEffect)}
    (hExecMut : execMirConcreteWithCallees fuelMut bodyMut callees
      wGood.args wGood.mem₀ = .returned retVal' mem₁' trMut)
    (hBad : ¬ post wGood.args wGood.mem₀ retVal' mem₁') :
    bodyMut ≠ bodyGood := by
  refine bodyMut_ne_bodyGood_of_outcome_ne
    (fun h => ConcreteOutcome.noConfusion h)
    (fun h => ConcreteOutcome.noConfusion h) wGood.h_exec hExecMut ?_
  intro hEq
  injection hEq with hV hM _
  subst hV
  subst hM
  exact hBad wGood.h_post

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
    (hRootMut : RootEntryMemoryFor bodyMut wGood.mem₀)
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
    ((spec_distinguishes_mutant wGood hWfMut hArityMut hArgsTyMut hRootMut
      hExecMut hBad).2.2.2.2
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
    (hRootMut : RootEntryMemoryFor bodyMut wGood.mem₀)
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
      prog.effectiveCallees = callees →
      Trusted.Sequence.get? prog.bodies defId = some bodyMut →
      (∀ q, pre q.1 q.2 → e.contract.behaviorPre q) →
      (∀ q r m, e.contract.postReturn q r m → post q.1 q.2 r m) →
      ¬ BodySatisfiesEntry v2026ConcreteExecModel prog defId gaps bodyMut e) := by
  let wAmb := AmbientFrameRefuteWitness.ofMutantBodies wGood hWfMut hArityMut
    hArgsTyMut hRootMut hExecMut hBad
  have hBase := ambient_frame_non_vacuity wAmb
  have hDist := spec_distinguishes_mutant wGood hWfMut hArityMut hArgsTyMut
    hRootMut hExecMut hBad
  exact ⟨hBase.1, hBase.2.1, hBase.2.2, hDist.2.2.2.2⟩

/-- Ambient frame exactness on observation `obs` (`veil#226` hardening): holding
`(args, mem₀)` and the return value `retVal` fixed, every post-memory accepted
by `post` exposes the same `obs`. `AmbientFrameRefuteWitness` /
`ambient_frame_non_vacuity` only show that `post` rejects ONE perturbation, so a
subtly weakened frame predicate (one that pins a single ambient slot and
forgets the rest) still passes them; `AmbientFrameExactOn obs` is the universal
statement that EVERY `obs`-visible ambient corruption is rejected. -/
def AmbientFrameExactOn {α : Type}
    (obs : Memory → α)
    (pre : List Value → Memory → Prop)
    (post : List Value → Memory → Value → Memory → Prop) : Prop :=
  ∀ args mem₀ retVal mem₁ mem₁',
    pre args mem₀ → post args mem₀ retVal mem₁ → post args mem₀ retVal mem₁' →
    obs mem₁' = obs mem₁

/-- An `obs`-exact frame postcondition rejects EVERY post-memory whose `obs`
differs from the baseline's, for the baseline return value. -/
theorem ambientFrameExactOn_rejects_corruption {α : Type}
    {obs : Memory → α}
    {bodyGood : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (hExact : AmbientFrameExactOn obs pre post)
    (wGood : ConcreteAdmitWitness bodyGood callees pre post)
    {mem₁' : Memory} (hObsNe : obs mem₁' ≠ obs wGood.mem₁) :
    ¬ post wGood.args wGood.mem₀ wGood.retVal mem₁' :=
  fun hPost =>
    hObsNe (hExact wGood.args wGood.mem₀ wGood.retVal wGood.mem₁ mem₁'
      wGood.h_pre wGood.h_post hPost)

/-- Subtly-weakened-frame detector: if the SAME `(pre, post)` admits a baseline
and a mutant on the same input with the same return value but `obs`-different
post-memories, `post` is NOT `obs`-exact, even if it passes
`ambient_frame_non_vacuity` against some other perturbation. -/
theorem not_ambientFrameExactOn_of_admits_both {α : Type}
    {obs : Memory → α}
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (wGood : ConcreteAdmitWitness bodyGood callees pre post)
    (wMut : ConcreteAdmitWitness bodyMut callees pre post)
    (hArgs : wMut.args = wGood.args) (hMem : wMut.mem₀ = wGood.mem₀)
    (hRet : wMut.retVal = wGood.retVal)
    (hObsNe : obs wMut.mem₁ ≠ obs wGood.mem₁) :
    ¬ AmbientFrameExactOn obs pre post := by
  intro hExact
  have hPostMut : post wGood.args wGood.mem₀ wGood.retVal wMut.mem₁ := by
    have h := wMut.h_post
    rw [hArgs, hMem, hRet] at h
    exact h
  exact ambientFrameExactOn_rejects_corruption hExact wGood hObsNe hPostMut

/-- An `AmbientMemoryInsensitive` postcondition is never `obs`-exact for any
observation that distinguishes two memories. -/
theorem not_ambientFrameExactOn_of_ambientMemoryInsensitive {α : Type}
    {obs : Memory → α}
    {bodyGood : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (hInsens : AmbientMemoryInsensitive pre post)
    (wGood : ConcreteAdmitWitness bodyGood callees pre post)
    {mem₁' : Memory} (hObsNe : obs mem₁' ≠ obs wGood.mem₁) :
    ¬ AmbientFrameExactOn obs pre post :=
  fun hExact =>
    ambientFrameExactOn_rejects_corruption hExact wGood hObsNe
      (hInsens wGood.args wGood.mem₀ wGood.retVal wGood.mem₁ mem₁'
        wGood.h_pre wGood.h_post)

/-- Universal mutant kill for `obs`-exact frame postconditions: ANY mutant body
that returns the baseline's return value from the baseline's input while
changing `obs` of the post-memory is refuted (memory separation,
return-value-fixed dichotomy, `¬ AmbientMemoryInsensitive`, genuine body
separation, and `¬ BodySatisfiesEntry` on `v2026ConcreteExecModel`), with no
per-mutant postcondition reasoning. -/
theorem ambient_frame_exact_kills_mutant {α : Type}
    {obs : Memory → α}
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (hExact : AmbientFrameExactOn obs pre post)
    (wGood : ConcreteAdmitWitness bodyGood callees pre post)
    {fuelMut : Nat} {mem₁' : Memory} {trMut : List (Event MirEffect)}
    (hWfMut : bodyMut.wellFormed = true)
    (hArityMut : Trusted.Sequence.length wGood.args = bodyMut.argCount)
    (hArgsTyMut : argsMatchCalleeParamTys bodyMut wGood.args)
    (hRootMut : RootEntryMemoryFor bodyMut wGood.mem₀)
    (hExecMut : execMirConcreteWithCallees fuelMut bodyMut callees
      wGood.args wGood.mem₀ = .returned wGood.retVal mem₁' trMut)
    (hObsNe : obs mem₁' ≠ obs wGood.mem₁) :
    mem₁' ≠ wGood.mem₁ ∧
    Anneal.SpecRealizability.DichotomyModuloObservation
      (fun (_ : List Value × Memory) (q : Value × Memory) => q.1)
      (fun p : List Value × Memory => pre p.1 p.2)
      (fun (p : List Value × Memory) (q : Value × Memory) =>
        post p.1 p.2 q.1 q.2) ∧
    ¬ AmbientMemoryInsensitive pre post ∧
    bodyMut ≠ bodyGood ∧
    (∀ (prog : ConcreteMirProgram) (defId : Nat) (gaps : List DisclosedGap)
       (e : VerifiedEntry Nat (List Value × Memory) Value Memory),
      prog.effectiveCallees = callees →
      Trusted.Sequence.get? prog.bodies defId = some bodyMut →
      (∀ q, pre q.1 q.2 → e.contract.behaviorPre q) →
      (∀ q r m, e.contract.postReturn q r m → post q.1 q.2 r m) →
      ¬ BodySatisfiesEntry v2026ConcreteExecModel prog defId gaps bodyMut e) := by
  have hBad : ¬ post wGood.args wGood.mem₀ wGood.retVal mem₁' :=
    ambientFrameExactOn_rejects_corruption hExact wGood hObsNe
  have hAmb := ambient_frame_non_vacuity_of_mutant wGood hWfMut hArityMut
    hArgsTyMut hRootMut hExecMut hBad
  exact ⟨hAmb.1, hAmb.2.1, hAmb.2.2.1,
    spec_distinguishes_mutant_bodies_ne wGood hExecMut hBad, hAmb.2.2.2⟩

/-- Non-vacuous ambient-frame exactness (`veil#226` + vacuity hardening):
raw `AmbientFrameExactOn obs pre post` holds vacuously whenever `pre` is
unsatisfiable, `post` is unsatisfiable, `obs` is constant, or `post` ignores
the return value. `AmbientFrameNonVacuousExactOn` rules out all four:
1. universal exactness `AmbientFrameExactOn obs pre post`;
2. realizability paired with an `obs`-distinct memory (so `pre` and `post` are
   jointly inhabited and `obs` is non-constant); and
3. return-value sensitivity at a realized `(args, mem₀, mem₁)` (so `post`
   cannot be a return-value-blind frame predicate). -/
def AmbientFrameNonVacuousExactOn {α : Type}
    (obs : Memory → α)
    (pre : List Value → Memory → Prop)
    (post : List Value → Memory → Value → Memory → Prop) : Prop :=
  AmbientFrameExactOn obs pre post ∧
  (∃ args mem₀ retVal mem₁ mem₁',
    pre args mem₀ ∧ post args mem₀ retVal mem₁ ∧ obs mem₁' ≠ obs mem₁) ∧
  (∃ args mem₀ mem₁ rOk rBad,
    pre args mem₀ ∧ post args mem₀ rOk mem₁ ∧ ¬ post args mem₀ rBad mem₁)

/-- `AmbientFrameNonVacuousExactOn` constructively yields `ContractRealizable`,
`PostconditionDichotomy`, return-value-fixed `DichotomyModuloObservation`,
`¬ AmbientMemoryInsensitive`, and `¬ ForwardOutputInsensitive`. -/
theorem ambientFrameNonVacuousExactOn_implies_adequacy {α : Type}
    {obs : Memory → α}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (hNV : AmbientFrameNonVacuousExactOn obs pre post) :
    ContractRealizable
      (fun p : List Value × Memory => pre p.1 p.2)
      (fun (p : List Value × Memory) (q : Value × Memory) =>
        post p.1 p.2 q.1 q.2) ∧
    Anneal.SpecRealizability.PostconditionDichotomy
      (fun p : List Value × Memory => pre p.1 p.2)
      (fun (p : List Value × Memory) (q : Value × Memory) =>
        post p.1 p.2 q.1 q.2) ∧
    Anneal.SpecRealizability.DichotomyModuloObservation
      (fun (_ : List Value × Memory) (q : Value × Memory) => q.1)
      (fun p : List Value × Memory => pre p.1 p.2)
      (fun (p : List Value × Memory) (q : Value × Memory) =>
        post p.1 p.2 q.1 q.2) ∧
    ¬ AmbientMemoryInsensitive pre post ∧
    ¬ ForwardOutputInsensitive
        (fun p : List Value × Memory => pre p.1 p.2)
        (fun (p : List Value × Memory) (q : Value × Memory) =>
          post p.1 p.2 q.1 q.2) := by
  rcases hNV with ⟨hExact, ⟨a, m₀, r, m₁, m₁', hPre, hOk, hObsNe⟩,
    ⟨aR, m₀R, m₁R, rOk, rBad, hPreR, hOkR, hBadR⟩⟩
  have hBadMem : ¬ post a m₀ r m₁' :=
    fun hPost' => hObsNe (hExact a m₀ r m₁ m₁' hPre hOk hPost')
  exact ⟨⟨(a, m₀), hPre, (r, m₁), hOk⟩,
    ⟨(aR, m₀R), hPreR, ⟨(rOk, m₁R), hOkR⟩, ⟨(rBad, m₁R), hBadR⟩⟩,
    ⟨(a, m₀), hPre, (r, m₁), (r, m₁'), rfl, hOk, hBadMem⟩,
    fun hInsens => hBadMem (hInsens a m₀ r m₁ m₁' hPre hOk),
    fun hOutIns => hBadR (hOutIns (aR, m₀R) hPreR (rOk, m₁R) (rBad, m₁R) hOkR)⟩

/-- Negative control: an unsatisfiable `pre` never satisfies
`AmbientFrameNonVacuousExactOn`. -/
theorem not_ambientFrameNonVacuousExactOn_of_unsat_pre {α : Type}
    {obs : Memory → α}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (hUnsat : ¬ PreconditionSatisfiable (fun p : List Value × Memory => pre p.1 p.2)) :
    ¬ AmbientFrameNonVacuousExactOn obs pre post := by
  rintro ⟨_, ⟨a, m₀, _, _, _, hPre, _, _⟩, _⟩
  exact hUnsat ⟨(a, m₀), hPre⟩

/-- Negative control: an unsatisfiable `post` never satisfies
`AmbientFrameNonVacuousExactOn`. -/
theorem not_ambientFrameNonVacuousExactOn_of_unsat_post {α : Type}
    {obs : Memory → α}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (hUnsat : ∀ a m r m', pre a m → ¬ post a m r m') :
    ¬ AmbientFrameNonVacuousExactOn obs pre post := by
  rintro ⟨_, ⟨a, m₀, r, m₁, _, hPre, hOk, _⟩, _⟩
  exact hUnsat a m₀ r m₁ hPre hOk

/-- Negative control: a constant observation `obs` never satisfies
`AmbientFrameNonVacuousExactOn`. -/
theorem not_ambientFrameNonVacuousExactOn_of_const_obs {α : Type}
    {obs : Memory → α}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (hConst : ∀ m₁ m₂, obs m₁ = obs m₂) :
    ¬ AmbientFrameNonVacuousExactOn obs pre post := by
  rintro ⟨_, ⟨_, _, _, m₁, m₁', _, _, hObsNe⟩, _⟩
  exact hObsNe (hConst m₁' m₁)

/-- Negative control: a return-value-blind frame postcondition never satisfies
`AmbientFrameNonVacuousExactOn`. -/
theorem not_ambientFrameNonVacuousExactOn_of_returnBlind {α : Type}
    {obs : Memory → α}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (hBlind : ∀ a m r₁ r₂ m', pre a m → post a m r₁ m' → post a m r₂ m') :
    ¬ AmbientFrameNonVacuousExactOn obs pre post := by
  rintro ⟨_, _, ⟨a, m₀, m₁, rOk, rBad, hPre, hOk, hBad⟩⟩
  exact hBad (hBlind a m₀ rOk rBad m₁ hPre hOk)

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

/-- Certify the `kani#5238` dropped-clause adequacy gap: when the lowered
obligation `lowered` is a genuine sub-list of the declared clauses
(`hLoweredSub`: lowering only DROPS clauses, it never invents new ones),
`bodyMut` concretely satisfies `lowered` yet violates a dropped clause
`dropped ∈ declared`, and `bodyGood` satisfies all `declared` clauses on the
same input `(wGood.args, wGood.mem₀)`, then the lowered obligation
constructively ADMITS BOTH `bodyGood` and `bodyMut` (`ConcreteAdmitWitness`),
the full declared specification REFUTES `bodyMut`
(`ConcreteRefuteWitness.execReturn`), and the two specifications are strictly
separated. -/
def kani5238_dropped_clause_admit_and_refute
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {declared lowered : List SpecClause} {dropped : SpecClause}
    (wGood : ConcreteAdmitWitness bodyGood callees pre (ConjoinClauses declared))
    (hDroppedMem : dropped ∈ declared)
    (hLoweredSub : ∀ cl, cl ∈ lowered → cl ∈ declared)
    {fuelMut : Nat} {retVal' : Value} {mem₁' : Memory}
    {trMut : List (Event MirEffect)}
    (hWfMut : bodyMut.wellFormed = true)
    (hArityMut : Trusted.Sequence.length wGood.args = bodyMut.argCount)
    (hArgsTyMut : argsMatchCalleeParamTys bodyMut wGood.args)
    (hRootMut : RootEntryMemoryFor bodyMut wGood.mem₀)
    (hExecMut : execMirConcreteWithCallees fuelMut bodyMut callees
      wGood.args wGood.mem₀ = .returned retVal' mem₁' trMut)
    (hLoweredOk : ConjoinClauses lowered wGood.args wGood.mem₀ retVal' mem₁')
    (hDroppedBad : ¬ dropped.holds wGood.args wGood.mem₀ retVal' mem₁') :
    ConcreteAdmitWitness bodyGood callees pre (ConjoinClauses lowered) ×
    ConcreteAdmitWitness bodyMut callees pre (ConjoinClauses lowered) ×
    ConcreteRefuteWitness bodyMut callees pre (ConjoinClauses declared) :=
  (wGood.weakenPost (fun _ _ _ _ _ h => conjoinClauses_subset hLoweredSub h),
   { fuel := fuelMut
     args := wGood.args
     mem₀ := wGood.mem₀
     retVal := retVal'
     mem₁ := mem₁'
     trace := trMut
     h_wf := hWfMut
     h_callees_wf := wGood.h_callees_wf
     h_arity := hArityMut
     h_args_ty := hArgsTyMut
     h_root := ⟨hRootMut, wGood.h_root.2⟩
     h_pre := wGood.h_pre
     h_exec := hExecMut
     h_post := hLoweredOk },
   ConcreteRefuteWitness.execReturn
     fuelMut wGood.args wGood.mem₀ retVal' mem₁' trMut
     hWfMut wGood.h_callees_wf hArityMut hArgsTyMut ⟨hRootMut, wGood.h_root.2⟩ wGood.h_pre hExecMut
     (fun hDecl => hDroppedBad (conjoinClauses_mem hDroppedMem hDecl)))

/-- Propositional certification of the `kani#5238` dropped-clause soundness gap
for a genuine lowering (`hLoweredSub : lowered ⊆ declared`). Proves:

1. mutant-kill and dichotomy on `ConjoinClauses declared`;
2. `declared` entails `lowered` (lowering is a WEAKENING), while `lowered`
   does NOT entail `declared` (the weakening is STRICT);
3. the violated clause really was dropped (`dropped ∉ lowered`);
4. the lowered obligation accepts BOTH the baseline output and the mutant
   output, so the mutant SURVIVES the lowered spec
   (`¬ MutantKilledBySpec` on `ConjoinClauses lowered`);
5. the mutant is a genuinely different body; and
6. refutation of `BodySatisfiesEntry` on `v2026ConcreteExecModel`. -/
theorem kani5238_dropped_clause_adequacy_gap
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {declared lowered : List SpecClause} {dropped : SpecClause}
    (wGood : ConcreteAdmitWitness bodyGood callees pre (ConjoinClauses declared))
    (hDroppedMem : dropped ∈ declared)
    (hLoweredSub : ∀ cl, cl ∈ lowered → cl ∈ declared)
    {fuelMut : Nat} {retVal' : Value} {mem₁' : Memory}
    {trMut : List (Event MirEffect)}
    (hWfMut : bodyMut.wellFormed = true)
    (hArityMut : Trusted.Sequence.length wGood.args = bodyMut.argCount)
    (hArgsTyMut : argsMatchCalleeParamTys bodyMut wGood.args)
    (hRootMut : RootEntryMemoryFor bodyMut wGood.mem₀)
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
    (∀ a m r m',
        ConjoinClauses declared a m r m' → ConjoinClauses lowered a m r m') ∧
    ¬ (∀ a m r m', pre a m →
        ConjoinClauses lowered a m r m' → ConjoinClauses declared a m r m') ∧
    ¬ dropped ∈ lowered ∧
    ¬ MutantKilledBySpec
        (fun p : List Value × Memory => pre p.1 p.2)
        (fun (p : List Value × Memory) (q : Value × Memory) =>
          ConjoinClauses lowered p.1 p.2 q.1 q.2)
        (wGood.args, wGood.mem₀) (wGood.retVal, wGood.mem₁) (retVal', mem₁') ∧
    bodyMut ≠ bodyGood ∧
    (∀ (prog : ConcreteMirProgram) (defId : Nat) (gaps : List DisclosedGap)
       (e : VerifiedEntry Nat (List Value × Memory) Value Memory),
      prog.effectiveCallees = callees →
      Trusted.Sequence.get? prog.bodies defId = some bodyMut →
      (∀ q, pre q.1 q.2 → e.contract.behaviorPre q) →
      (∀ q r m, e.contract.postReturn q r m →
        ConjoinClauses declared q.1 q.2 r m) →
      ¬ BodySatisfiesEntry v2026ConcreteExecModel prog defId gaps bodyMut e) := by
  have hDeclBad : ¬ ConjoinClauses declared wGood.args wGood.mem₀ retVal' mem₁' :=
    fun hDecl => hDroppedBad (conjoinClauses_mem hDroppedMem hDecl)
  have hDist := spec_distinguishes_mutant wGood hWfMut hArityMut hArgsTyMut
    hRootMut hExecMut hDeclBad
  refine ⟨hDist.1, hDist.2.1,
    (fun _ _ _ _ hDecl => conjoinClauses_subset hLoweredSub hDecl), ?_, ?_, ?_,
    spec_distinguishes_mutant_bodies_ne wGood hExecMut hDeclBad, hDist.2.2.2.2⟩
  · intro hImp
    exact hDeclBad (hImp wGood.args wGood.mem₀ retVal' mem₁' wGood.h_pre hLoweredOk)
  · intro hIn
    exact hDroppedBad (conjoinClauses_mem hIn hLoweredOk)
  · intro hKilled
    exact hKilled.2.2.2 hLoweredOk

/-! ### 6d-bis. Genuine Loop-Head Invariants (`kani#5238` Intermediate-State Model)

`SpecClause` / `ConjoinClauses` only constrain the FINAL `(retVal, mem₁)`. A
real loop invariant constrains every INTERMEDIATE loop-head state, and
`kani#5238` is precisely the failure where such an invariant is silently
dropped: a mutant can then break the invariant in the middle of the loop while
still returning the exact same final outcome as the baseline, which no
final-state clause can ever observe. This section models loop-head invariants
over genuinely reachable `V2026_06_01` machine states and certifies that gap. -/

/-- Successor state of one non-terminal step of `stepMirState body`: a silent
`.tau` step or a visible `MirObsE` step. `none` at `.ret`, at any fault, and at
an unresolved external call. -/
def concreteNextState (body : CapturedMir) (s : MirExecState) :
    Option MirExecState :=
  match stepMirState body s with
  | .ret _ => none
  | .tau s' => some s'
  | .vis i kk =>
    match i with
    | .inl _ => none
    | .inr rhs =>
      match rhs with
      | .inl _ => some (kk PUnit.unit)
      | .inr _ => none

/-- Inversion of `concreteNextState`: a successor is either a silent `.tau`
step or a visible `MirObsE` step of `stepMirState body`. -/
theorem concreteNextState_some_inv {body : CapturedMir} {s s' : MirExecState}
    (h : concreteNextState body s = some s') :
    stepMirState body s = .tau s' ∨
    ∃ (reqObs : MirObsE.I) (k : PUnit → MirExecState),
      stepMirState body s = .vis (.inr (.inl reqObs)) k ∧ k PUnit.unit = s' := by
  dsimp only [concreteNextState] at h
  cases hS : stepMirState body s with
  | ret out => rw [hS] at h; cases h
  | tau s₁ =>
    rw [hS] at h
    injection h with hEq
    subst hEq
    exact Or.inl rfl
  | vis i kk =>
    rw [hS] at h
    cases i with
    | inl reqFail => cases h
    | inr rhs =>
      cases rhs with
      | inl reqObs =>
        injection h with hEq
        exact Or.inr ⟨reqObs, kk, rfl, hEq⟩
      | inr reqCall => cases h

/-- Concrete multi-step reachability of `stepMirState body` through silent and
`MirObsE` steps (deterministic: `concreteNextState` is a function). -/
inductive ConcreteRun (body : CapturedMir) : MirExecState → MirExecState → Prop where
  | refl (s : MirExecState) : ConcreteRun body s s
  | step {s s' s'' : MirExecState}
      (hStep : concreteNextState body s = some s')
      (hRest : ConcreteRun body s' s'') : ConcreteRun body s s''

/-- `ConcreteRun` is transitive. -/
theorem ConcreteRun.trans {body : CapturedMir} {s₁ s₂ s₃ : MirExecState}
    (h₁ : ConcreteRun body s₁ s₂) (h₂ : ConcreteRun body s₂ s₃) :
    ConcreteRun body s₁ s₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hStep _ ih => exact ConcreteRun.step hStep (ih h₂)

/-- Pure `[propext]` bridge: every `ConcreteRun` state is genuinely reachable
(`Trusted.ITree.Reaches`, up to `ApproxEq`) in any `ApproxCoalgebra` realization
of `stepMirState body`. -/
theorem concreteRun_approx_reaches
    {body : CapturedMir}
    {realize : MirExecState → ITree MirEffect MirOutcome}
    (hCoalg : ApproxCoalgebra (stepMirState body) realize)
    {s s' : MirExecState} (hRun : ConcreteRun body s s') :
    ∃ tr u, Reaches (realize s) tr u ∧ ApproxEq u (realize s') := by
  induction hRun with
  | refl s₀ => exact ⟨[], realize s₀, Reaches.refl _, ApproxEq.refl _⟩
  | @step s₀ s₁ s₂ hStep _ ih =>
    rcases ih with ⟨tr, u, hR, hEqU⟩
    have hC := hCoalg s₀
    cases concreteNextState_some_inv hStep with
    | inl hTau =>
      rw [hTau] at hC
      rcases hC with ⟨t', hObs, hEq⟩
      rcases reaches_of_approxEq hR hEq.symm with ⟨u₂, hR₂, hEqU₂⟩
      exact ⟨tr, u₂, Reaches.tau hObs hR₂, hEqU₂.symm.trans hEqU⟩
    | inr hVis =>
      rcases hVis with ⟨reqObs, k, hVisEq, hK⟩
      rw [hVisEq] at hC
      rcases hC with ⟨k', hObs, hEqK⟩
      have hEqS : ApproxEq (k' PUnit.unit) (realize s₁) := by
        have hE := hEqK PUnit.unit
        rw [hK] at hE
        exact hE
      rcases reaches_of_approxEq hR hEqS.symm with ⟨u₂, hR₂, hEqU₂⟩
      exact ⟨⟨.inr (.inl reqObs), PUnit.unit⟩ :: tr, u₂,
        Reaches.vis hObs
          (show ¬ FaultEffect.isFault (E := MirEffect) (.inr (.inl reqObs)) from
            False.elim)
          PUnit.unit hR₂,
        hEqU₂.symm.trans hEqU⟩

/-- Structural conjunction of a state predicate over a list of states via
`@List.rec` (zero `._unsafe_rec`). -/
noncomputable def AllStates (Q : MirExecState → Prop)
    (hs : List MirExecState) : Prop :=
  @List.rec MirExecState (fun _ => Prop) True (fun st _ rest => Q st ∧ rest) hs

/-- `Q` holds at every `isHead` state reachable from `s` by `ConcreteRun`. -/
def HeadInvOnRun (body : CapturedMir) (isHead : MirExecState → Bool)
    (Q : MirExecState → Prop) (s : MirExecState) : Prop :=
  ∀ s', ConcreteRun body s s' → isHead s' = true → Q s'

/-- Run exactly `k` non-terminal steps from a state, collecting (in visit
order) every stepped-from state satisfying `isHead`. Returns the state reached
after `k` steps and the collected head states. -/
def collectHeadsSteps (k : Nat) (body : CapturedMir)
    (isHead : MirExecState → Bool) :
    MirExecState → Option (MirExecState × List MirExecState) :=
  @Nat.rec (fun _ => MirExecState → Option (MirExecState × List MirExecState))
    (fun s => some (s, []))
    (fun _ ih s =>
      match concreteNextState body s with
      | none => none
      | some s' =>
        match ih s' with
        | none => none
        | some r =>
          some (r.1, match isHead s with
                     | true => s :: r.2
                     | false => r.2))
    k

/-- Run to the end of the concrete execution (first state with no
`concreteNextState`) within `fuel` steps, collecting every visited `isHead`
state. Returns `none` if `fuel` is exhausted first. -/
def collectHeadsToEnd (fuel : Nat) (body : CapturedMir)
    (isHead : MirExecState → Bool) :
    MirExecState → Option (List MirExecState) :=
  @Nat.rec (fun _ => MirExecState → Option (List MirExecState))
    (fun _ => none)
    (fun _ ih s =>
      match concreteNextState body s with
      | none =>
        some (match isHead s with
              | true => [s]
              | false => [])
      | some s' =>
        match ih s' with
        | none => none
        | some hs =>
          some (match isHead s with
                | true => s :: hs
                | false => hs))
    fuel

private theorem allStates_headCons {Q : MirExecState → Prop}
    {isHead : MirExecState → Bool} {s : MirExecState} {hs : List MirExecState}
    (hAll : AllStates Q (match isHead s with
                         | true => s :: hs
                         | false => hs)) :
    (isHead s = true → Q s) ∧ AllStates Q hs := by
  cases hH : isHead s with
  | false =>
    rw [hH] at hAll
    exact ⟨fun h => Bool.noConfusion h, hAll⟩
  | true =>
    rw [hH] at hAll
    have hAll' : Q s ∧ AllStates Q hs := hAll
    exact ⟨fun _ => hAll'.1, hAll'.2⟩

/-- Checkpoint composition: if the `k`-step segment from `s` reaches `sEnd`
collecting head states `hs`, `Q` holds on `hs`, and `Q` is a head invariant of
the run from `sEnd`, then `Q` is a head invariant of the run from `s`. -/
theorem headInvOnRun_of_collectHeadsSteps :
    ∀ {k : Nat} {body : CapturedMir} {isHead : MirExecState → Bool}
      {Q : MirExecState → Prop} {s sEnd : MirExecState}
      {hs : List MirExecState},
      collectHeadsSteps k body isHead s = some (sEnd, hs) →
      AllStates Q hs →
      HeadInvOnRun body isHead Q sEnd →
      HeadInvOnRun body isHead Q s
  | 0, _, _, _, _, _, _, h, _, hEnd => by
    injection h with hEq
    injection hEq with hS _
    subst hS
    exact hEnd
  | k + 1, body, isHead, Q, s, sEnd, hs, h, hAll, hEnd => by
    change (match concreteNextState body s with
      | none => none
      | some s' =>
        match collectHeadsSteps k body isHead s' with
        | none => none
        | some r =>
          some (r.1, match isHead s with
                     | true => s :: r.2
                     | false => r.2)) = some (sEnd, hs) at h
    cases hN : concreteNextState body s with
    | none => rw [hN] at h; cases h
    | some s₁ =>
      rw [hN] at h
      have h' : (match collectHeadsSteps k body isHead s₁ with
        | none => none
        | some r =>
          some (r.1, match isHead s with
                     | true => s :: r.2
                     | false => r.2)) = some (sEnd, hs) := h
      cases hSub : collectHeadsSteps k body isHead s₁ with
      | none => rw [hSub] at h'; cases h'
      | some r =>
        rw [hSub] at h'
        cases r with
        | mk sE hs₁ =>
          injection h' with hEq
          injection hEq with hS hL
          subst hS
          subst hL
          have hSplit := allStates_headCons hAll
          have hRec := headInvOnRun_of_collectHeadsSteps hSub hSplit.2 hEnd
          intro s' hRun hIsHead
          cases hRun with
          | refl _ => exact hSplit.1 hIsHead
          | step hStep hRest =>
            rw [hN] at hStep
            injection hStep with hEq2
            subst hEq2
            exact hRec _ hRest hIsHead

/-- Terminal checkpoint: if the run from `s` ends within `fuel` steps collecting
head states `hs` and `Q` holds on `hs`, then `Q` is a head invariant of the
whole run from `s`. -/
theorem headInvOnRun_of_collectHeadsToEnd :
    ∀ {fuel : Nat} {body : CapturedMir} {isHead : MirExecState → Bool}
      {Q : MirExecState → Prop} {s : MirExecState} {hs : List MirExecState},
      collectHeadsToEnd fuel body isHead s = some hs →
      AllStates Q hs →
      HeadInvOnRun body isHead Q s
  | 0, _, _, _, _, hs, h, _ => by
    have h' : (none : Option (List MirExecState)) = some hs := h
    cases h'
  | fuel + 1, body, isHead, Q, s, hs, h, hAll => by
    change (match concreteNextState body s with
      | none =>
        some (match isHead s with
              | true => [s]
              | false => [])
      | some s' =>
        match collectHeadsToEnd fuel body isHead s' with
        | none => none
        | some hs' =>
          some (match isHead s with
                | true => s :: hs'
                | false => hs')) = some hs at h
    cases hN : concreteNextState body s with
    | none =>
      rw [hN] at h
      injection h with hL
      subst hL
      have hSplit := allStates_headCons hAll
      intro s' hRun hIsHead
      cases hRun with
      | refl _ => exact hSplit.1 hIsHead
      | step hStep _ =>
        rw [hN] at hStep
        cases hStep
    | some s₁ =>
      rw [hN] at h
      have h' : (match collectHeadsToEnd fuel body isHead s₁ with
        | none => none
        | some hs' =>
          some (match isHead s with
                | true => s :: hs'
                | false => hs')) = some hs := h
      cases hSub : collectHeadsToEnd fuel body isHead s₁ with
      | none => rw [hSub] at h'; cases h'
      | some hs₁ =>
        rw [hSub] at h'
        injection h' with hL
        subst hL
        have hSplit := allStates_headCons hAll
        have hRec := headInvOnRun_of_collectHeadsToEnd hSub hSplit.2
        intro s' hRun hIsHead
        cases hRun with
        | refl _ => exact hSplit.1 hIsHead
        | step hStep hRest =>
          rw [hN] at hStep
          injection hStep with hEq2
          subst hEq2
          exact hRec _ hRest hIsHead

/-- A `k`-step `collectHeadsSteps` segment is a `ConcreteRun`. -/
theorem concreteRun_of_collectHeadsSteps :
    ∀ {k : Nat} {body : CapturedMir} {isHead : MirExecState → Bool}
      {s sEnd : MirExecState} {hs : List MirExecState},
      collectHeadsSteps k body isHead s = some (sEnd, hs) →
      ConcreteRun body s sEnd
  | 0, _, _, _, _, _, h => by
    injection h with hEq
    injection hEq with hS _
    subst hS
    exact ConcreteRun.refl _
  | k + 1, body, isHead, s, sEnd, hs, h => by
    change (match concreteNextState body s with
      | none => none
      | some s' =>
        match collectHeadsSteps k body isHead s' with
        | none => none
        | some r =>
          some (r.1, match isHead s with
                     | true => s :: r.2
                     | false => r.2)) = some (sEnd, hs) at h
    cases hN : concreteNextState body s with
    | none => rw [hN] at h; cases h
    | some s₁ =>
      rw [hN] at h
      have h' : (match collectHeadsSteps k body isHead s₁ with
        | none => none
        | some r =>
          some (r.1, match isHead s with
                     | true => s :: r.2
                     | false => r.2)) = some (sEnd, hs) := h
      cases hSub : collectHeadsSteps k body isHead s₁ with
      | none => rw [hSub] at h'; cases h'
      | some r =>
        rw [hSub] at h'
        cases r with
        | mk sE hs₁ =>
          injection h' with hEq
          injection hEq with hS _
          subst hS
          exact ConcreteRun.step hN (concreteRun_of_collectHeadsSteps hSub)

/-- Every state collected by `collectHeadsSteps` is genuinely reachable along
the segment and satisfies `isHead`. -/
theorem mem_collectHeadsSteps_reaches :
    ∀ {k : Nat} {body : CapturedMir} {isHead : MirExecState → Bool}
      {s sEnd st : MirExecState} {hs : List MirExecState},
      collectHeadsSteps k body isHead s = some (sEnd, hs) →
      st ∈ hs →
      ConcreteRun body s st ∧ isHead st = true
  | 0, _, _, _, _, _, _, h, hMem => by
    injection h with hEq
    injection hEq with _ hL
    subst hL
    cases hMem
  | k + 1, body, isHead, s, sEnd, st, hs, h, hMem => by
    change (match concreteNextState body s with
      | none => none
      | some s' =>
        match collectHeadsSteps k body isHead s' with
        | none => none
        | some r =>
          some (r.1, match isHead s with
                     | true => s :: r.2
                     | false => r.2)) = some (sEnd, hs) at h
    cases hN : concreteNextState body s with
    | none => rw [hN] at h; cases h
    | some s₁ =>
      rw [hN] at h
      have h' : (match collectHeadsSteps k body isHead s₁ with
        | none => none
        | some r =>
          some (r.1, match isHead s with
                     | true => s :: r.2
                     | false => r.2)) = some (sEnd, hs) := h
      cases hSub : collectHeadsSteps k body isHead s₁ with
      | none => rw [hSub] at h'; cases h'
      | some r =>
        rw [hSub] at h'
        cases r with
        | mk sE hs₁ =>
          injection h' with hEq
          injection hEq with _ hL
          subst hL
          cases hH : isHead s with
          | false =>
            rw [hH] at hMem
            have hRec := mem_collectHeadsSteps_reaches hSub hMem
            exact ⟨ConcreteRun.step hN hRec.1, hRec.2⟩
          | true =>
            rw [hH] at hMem
            cases hMem with
            | head _ => exact ⟨ConcreteRun.refl s, hH⟩
            | tail _ hTl =>
              have hRec := mem_collectHeadsSteps_reaches hSub hTl
              exact ⟨ConcreteRun.step hN hRec.1, hRec.2⟩

/-- Every state collected by `collectHeadsToEnd` is genuinely reachable from `s`
and satisfies `isHead`. -/
theorem mem_collectHeadsToEnd_reaches :
    ∀ {fuel : Nat} {body : CapturedMir} {isHead : MirExecState → Bool}
      {s st : MirExecState} {hs : List MirExecState},
      collectHeadsToEnd fuel body isHead s = some hs →
      st ∈ hs →
      ConcreteRun body s st ∧ isHead st = true
  | 0, _, _, _, _, hs, h, _ => by
    have h' : (none : Option (List MirExecState)) = some hs := h
    cases h'
  | fuel + 1, body, isHead, s, st, hs, h, hMem => by
    change (match concreteNextState body s with
      | none =>
        some (match isHead s with
              | true => [s]
              | false => [])
      | some s' =>
        match collectHeadsToEnd fuel body isHead s' with
        | none => none
        | some hs' =>
          some (match isHead s with
                | true => s :: hs'
                | false => hs')) = some hs at h
    cases hN : concreteNextState body s with
    | none =>
      rw [hN] at h
      injection h with hL
      subst hL
      cases hH : isHead s with
      | false => rw [hH] at hMem; cases hMem
      | true =>
        rw [hH] at hMem
        cases hMem with
        | head _ => exact ⟨ConcreteRun.refl s, hH⟩
        | tail _ hTl => cases hTl
    | some s₁ =>
      rw [hN] at h
      have h' : (match collectHeadsToEnd fuel body isHead s₁ with
        | none => none
        | some hs' =>
          some (match isHead s with
                | true => s :: hs'
                | false => hs')) = some hs := h
      cases hSub : collectHeadsToEnd fuel body isHead s₁ with
      | none => rw [hSub] at h'; cases h'
      | some hs₁ =>
        rw [hSub] at h'
        injection h' with hL
        subst hL
        cases hH : isHead s with
        | false =>
          rw [hH] at hMem
          have hRec := mem_collectHeadsToEnd_reaches hSub hMem
          exact ⟨ConcreteRun.step hN hRec.1, hRec.2⟩
        | true =>
          rw [hH] at hMem
          cases hMem with
          | head _ => exact ⟨ConcreteRun.refl s, hH⟩
          | tail _ hTl =>
            have hRec := mem_collectHeadsToEnd_reaches hSub hTl
            exact ⟨ConcreteRun.step hN hRec.1, hRec.2⟩

/-- Decidable loop-head test: an active ROOT-frame state (`callStack = []`)
positioned at the first statement of basic block `head`. Note that in
`V2026_06_01`, returning from a linked callee restores `callStack = []` while
setting `activeCallee := some callerBody`, so checking `callStack = []` (rather
than `activeCallee = none`) correctly keeps tracking root loop-head visits
after interprocedural calls while excluding nested callee frames. -/
def isLoopHead (head : Nat) : MirExecState → Bool
  | .running s =>
    Nat.beq s.frame.blockIdx head && Nat.beq s.frame.stmtIdx 0 &&
      (match s.memory.callStack with
       | [] => true
       | _ :: _ => false)
  | .halted _ => false
  | .faulted _ => false

/-- A named loop-invariant clause attached to loop-head basic block
`headBlock` of the root body, constraining the INTERMEDIATE `MachineState` at
every loop-head visit. -/
structure LoopInvClause : Type where
  name : String
  headBlock : Nat
  inv : MachineState → Prop

/-- Lift `cl.inv` to `MirExecState` (trivially true off active states). -/
def LoopInvClause.onState (cl : LoopInvClause) : MirExecState → Prop
  | .running s => cl.inv s
  | .halted _ => True
  | .faulted _ => True

/-- The concrete `V2026_06_01` run of `body` from `(args, mem₀)` maintains loop
invariant `cl`: `cl.inv` holds at EVERY reachable loop-head state. -/
def LoopInvMaintained (body : CapturedMir) (callees : List CapturedMir)
    (cl : LoopInvClause) (args : List Value) (mem₀ : Memory) : Prop :=
  HeadInvOnRun body (isLoopHead cl.headBlock) cl.onState
    (.running (initMachineStateWithMemoryAndCallees body args mem₀ callees))

/-- Concrete evidence that the run of `body` from `(args, mem₀)` genuinely
reaches the root loop head `headBlock` at least once. -/
def LoopHeadVisited (body : CapturedMir) (callees : List CapturedMir)
    (headBlock : Nat) (args : List Value) (mem₀ : Memory) : Prop :=
  ∃ s : MachineState,
    ConcreteRun body
      (.running (initMachineStateWithMemoryAndCallees body args mem₀ callees))
      (.running s) ∧
    isLoopHead headBlock (.running s) = true

/-- Non-trivial multi-iteration loop witness: the run visits `headBlock` at two
strictly distinct intermediate machine states (e.g., loop entry and back-edge),
ruling out degenerate 0-iteration or straight-line paths. -/
def LoopHeadVisitedTwice (body : CapturedMir) (callees : List CapturedMir)
    (headBlock : Nat) (args : List Value) (mem₀ : Memory) : Prop :=
  ∃ s₁ s₂ : MachineState,
    ConcreteRun body
      (.running (initMachineStateWithMemoryAndCallees body args mem₀ callees))
      (.running s₁) ∧
    isLoopHead headBlock (.running s₁) = true ∧
    ConcreteRun body (.running s₁) (.running s₂) ∧
    isLoopHead headBlock (.running s₂) = true ∧
    s₁ ≠ s₂

/-- Non-vacuous loop-invariant maintenance (`kani#5238` hardening): raw
`LoopInvMaintained` holds vacuously for `inv := fun _ => False` whenever the
loop head is dead/unreachable, or when execution aborts into `.faulted` (UB) or
stops at `.externalCall` before entering the loop.
`LoopInvNonVacuouslyMaintained` requires:
1. well-formed root body, well-formed `callees`, valid entry arity/types, and
   `RootEntryMemoryFor body mem₀`;
2. concrete execution terminates normally in `.returned`;
3. the root loop head `cl.headBlock` is genuinely visited (`LoopHeadVisited`);
4. `cl.inv` holds at every reachable loop-head state (`LoopInvMaintained`). -/
def LoopInvNonVacuouslyMaintained
    (body : CapturedMir) (callees : List CapturedMir)
    (cl : LoopInvClause) (args : List Value) (mem₀ : Memory) : Prop :=
  body.wellFormed = true ∧
  allBodiesWellFormed callees = true ∧
  Trusted.Sequence.length args = body.argCount ∧
  argsMatchCalleeParamTys body args ∧
  RootEntryMemoryForProgram body callees mem₀ ∧
  (∃ fuel retVal mem₁ tr,
    execMirConcreteWithCallees fuel body callees args mem₀ =
      .returned retVal mem₁ tr) ∧
  LoopHeadVisited body callees cl.headBlock args mem₀ ∧
  LoopInvMaintained body callees cl args mem₀

/-- Negative control: an unsatisfiable invariant (`∀ s, ¬ cl.inv s`) can NEVER
satisfy `LoopInvNonVacuouslyMaintained` (not on UB bodies, not on external-call
bodies, and not on dead loop heads). -/
theorem not_loopInvNonVacuouslyMaintained_of_false_inv
    {body : CapturedMir} {callees : List CapturedMir} {cl : LoopInvClause}
    {args : List Value} {mem₀ : Memory}
    (hFalse : ∀ s, ¬ cl.inv s) :
    ¬ LoopInvNonVacuouslyMaintained body callees cl args mem₀ := by
  rintro ⟨_, _, _, _, _, _, ⟨s, hReach, hHead⟩, hMaint⟩
  exact hFalse s (hMaint (.running s) hReach hHead)

/-- Negative control: a body whose concrete run faults (`FailureKind.ub`, etc.)
never satisfies `LoopInvNonVacuouslyMaintained` (even for `inv := True`). -/
theorem not_loopInvNonVacuouslyMaintained_of_execFault
    {body : CapturedMir} {callees : List CapturedMir} {cl : LoopInvClause}
    {fuel : Nat} {args : List Value} {mem₀ : Memory}
    {fk : FailureKind} {tr : List (Event MirEffect)}
    (hExec : execMirConcreteWithCallees fuel body callees args mem₀ =
      .faulted fk tr) :
    ¬ LoopInvNonVacuouslyMaintained body callees cl args mem₀ := by
  rintro ⟨_, _, _, _, _, ⟨fuelR, retVal, mem₁, trR, hRet⟩, _, _⟩
  have hEq := execMirConcreteWithCallees_det
    (fun h => ConcreteOutcome.noConfusion h)
    (fun h => ConcreteOutcome.noConfusion h) hExec hRet
  cases hEq

/-- Negative control: a body whose concrete run stops at an unresolved external
call never satisfies `LoopInvNonVacuouslyMaintained` (even for `inv := True`). -/
theorem not_loopInvNonVacuouslyMaintained_of_execExternalCall
    {body : CapturedMir} {callees : List CapturedMir} {cl : LoopInvClause}
    {fuel : Nat} {args : List Value} {mem₀ : Memory}
    {req : MirCallReq} {tr : List (Event MirEffect)}
    (hExec : execMirConcreteWithCallees fuel body callees args mem₀ =
      .externalCall req tr) :
    ¬ LoopInvNonVacuouslyMaintained body callees cl args mem₀ := by
  rintro ⟨_, _, _, _, _, ⟨fuelR, retVal, mem₁, trR, hRet⟩, _, _⟩
  have hEq := execMirConcreteWithCallees_det
    (fun h => ConcreteOutcome.noConfusion h)
    (fun h => ConcreteOutcome.noConfusion h) hExec hRet
  cases hEq

/-- Negative control: a dead/unvisited loop head never satisfies
`LoopInvNonVacuouslyMaintained`. -/
theorem not_loopInvNonVacuouslyMaintained_of_unvisited_head
    {body : CapturedMir} {callees : List CapturedMir} {cl : LoopInvClause}
    {args : List Value} {mem₀ : Memory}
    (hNoVisit : ¬ LoopHeadVisited body callees cl.headBlock args mem₀) :
    ¬ LoopInvNonVacuouslyMaintained body callees cl args mem₀ := by
  rintro ⟨_, _, _, _, _, _, hVis, _⟩
  exact hNoVisit hVis

/-- Extract `LoopHeadVisited` whenever `collectHeadsSteps` collects a `.running`
state in `hs`. -/
theorem loopHeadVisited_of_collectHeadsSteps
    {k : Nat} {body : CapturedMir} {callees : List CapturedMir}
    {headBlock : Nat} {args : List Value} {mem₀ : Memory}
    {sEnd : MirExecState} {s : MachineState} {hs : List MirExecState}
    (hSeg : collectHeadsSteps k body (isLoopHead headBlock)
      (.running (initMachineStateWithMemoryAndCallees body args mem₀ callees)) =
      some (sEnd, hs))
    (hMem : (.running s) ∈ hs) :
    LoopHeadVisited body callees headBlock args mem₀ :=
  ⟨s, mem_collectHeadsSteps_reaches hSeg hMem⟩

/-- Extract `LoopHeadVisited` whenever `collectHeadsToEnd` collects a `.running`
state in `hs`. -/
theorem loopHeadVisited_of_collectHeadsToEnd
    {fuel : Nat} {body : CapturedMir} {callees : List CapturedMir}
    {headBlock : Nat} {args : List Value} {mem₀ : Memory}
    {s : MachineState} {hs : List MirExecState}
    (hEnd : collectHeadsToEnd fuel body (isLoopHead headBlock)
      (.running (initMachineStateWithMemoryAndCallees body args mem₀ callees)) =
      some hs)
    (hMem : (.running s) ∈ hs) :
    LoopHeadVisited body callees headBlock args mem₀ :=
  ⟨s, mem_collectHeadsToEnd_reaches hEnd hMem⟩

/-- Structural conjunction of a list of loop-invariant clauses via `@List.rec`
(zero `._unsafe_rec`). -/
noncomputable def ConjoinLoopInvs (body : CapturedMir) (callees : List CapturedMir)
    (invs : List LoopInvClause) (args : List Value) (mem₀ : Memory) : Prop :=
  @List.rec LoopInvClause (fun _ => Prop) True
    (fun cl _ rest => LoopInvMaintained body callees cl args mem₀ ∧ rest)
    invs

/-- Membership projection out of `ConjoinLoopInvs`. -/
theorem conjoinLoopInvs_mem :
    ∀ {body : CapturedMir} {callees : List CapturedMir}
      {invs : List LoopInvClause} {cl : LoopInvClause}
      {args : List Value} {mem₀ : Memory},
      cl ∈ invs →
      ConjoinLoopInvs body callees invs args mem₀ →
      LoopInvMaintained body callees cl args mem₀
  | _, _, [], _, _, _, hMem, _ => by cases hMem
  | _, _, _ :: _, _, _, _, hMem, hConj => by
    cases hMem with
    | head _ => exact hConj.1
    | tail _ hTl => exact conjoinLoopInvs_mem hTl hConj.2

/-- Weakening `ConjoinLoopInvs` when every lowered loop invariant is declared. -/
theorem conjoinLoopInvs_subset :
    ∀ {body : CapturedMir} {callees : List CapturedMir}
      {declared lowered : List LoopInvClause}
      {args : List Value} {mem₀ : Memory},
      (∀ cl, cl ∈ lowered → cl ∈ declared) →
      ConjoinLoopInvs body callees declared args mem₀ →
      ConjoinLoopInvs body callees lowered args mem₀
  | _, _, _, [], _, _, _, _ => True.intro
  | _, _, _, cl :: _rest, _, _, hSub, hDecl =>
    ⟨conjoinLoopInvs_mem (hSub cl (List.Mem.head _)) hDecl,
     conjoinLoopInvs_subset (fun c hc => hSub c (List.Mem.tail _ hc)) hDecl⟩

/-- Concrete loop-invariant violation witness: a loop-head `MachineState`
genuinely reachable from a well-formed root entry `(args, mem₀)` at which
`cl.inv` fails. -/
structure LoopInvViolation (body : CapturedMir) (callees : List CapturedMir)
    (cl : LoopInvClause) (args : List Value) (mem₀ : Memory) : Type where
  state : MachineState
  h_wf : body.wellFormed = true
  h_callees_wf : allBodiesWellFormed callees = true
  h_arity : Trusted.Sequence.length args = body.argCount
  h_args_ty : argsMatchCalleeParamTys body args
  h_root : RootEntryMemoryForProgram body callees mem₀
  h_reach : ConcreteRun body
    (.running (initMachineStateWithMemoryAndCallees body args mem₀ callees))
    (.running state)
  h_head : isLoopHead cl.headBlock (.running state) = true
  h_bad : ¬ cl.inv state

/-- A `LoopInvViolation` refutes `LoopInvMaintained`. -/
theorem not_loopInvMaintained_of_violation
    {body : CapturedMir} {callees : List CapturedMir} {cl : LoopInvClause}
    {args : List Value} {mem₀ : Memory}
    (v : LoopInvViolation body callees cl args mem₀) :
    ¬ LoopInvMaintained body callees cl args mem₀ :=
  fun hInv => v.h_bad (hInv (.running v.state) v.h_reach v.h_head)

/-- Thin `mirTree` wrapper (`mirTreeQuotAllowed`): the violating loop-head state
of a `LoopInvViolation` is genuinely reachable in the trusted interaction tree
`mirStatefulTreeWithCallees body args mem₀ callees`. -/
theorem loopInvViolation_reaches_mirTree
    {body : CapturedMir} {callees : List CapturedMir} {cl : LoopInvClause}
    {args : List Value} {mem₀ : Memory}
    (v : LoopInvViolation body callees cl args mem₀) :
    ∃ tr u,
      Reaches (mirStatefulTreeWithCallees body args mem₀ callees) tr u ∧
      ApproxEq u (mirTree body v.state) :=
  concreteRun_approx_reaches (approxCoalgebra_cofix (stepMirState body)) v.h_reach

/-- `kani#5238` dropped LOOP-INVARIANT adequacy gap (intermediate-state model).

The lowered obligation keeps only the final-state contract `(pre, post)`; the
declared specification additionally requires loop invariant `cl`. If `bodyGood`
is admitted, visits `cl.headBlock`, and maintains `cl`, while `bodyMut` is ALSO
admitted by `(pre, post)` on the same input yet violates `cl` at a reachable
loop head, then:

1. the lowered obligation accepts both bodies' final outcomes (it cannot see
   the bug, even when the two outcomes are identical);
2. the declared loop invariant holds NON-VACUOUSLY on `bodyGood` and fails on
   `bodyMut`;
3. `bodyMut` is a genuinely different body. -/
theorem kani5238_dropped_loop_invariant_gap
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    {cl : LoopInvClause}
    (wGood : ConcreteAdmitWitness bodyGood callees pre post)
    (hVisited : LoopHeadVisited bodyGood callees cl.headBlock wGood.args wGood.mem₀)
    (hGoodInv : LoopInvMaintained bodyGood callees cl wGood.args wGood.mem₀)
    (wMut : ConcreteAdmitWitness bodyMut callees pre post)
    (hArgs : wMut.args = wGood.args) (hMem : wMut.mem₀ = wGood.mem₀)
    (v : LoopInvViolation bodyMut callees cl wMut.args wMut.mem₀) :
    (post wGood.args wGood.mem₀ wGood.retVal wGood.mem₁ ∧
      post wGood.args wGood.mem₀ wMut.retVal wMut.mem₁) ∧
    LoopInvNonVacuouslyMaintained bodyGood callees cl wGood.args wGood.mem₀ ∧
    ¬ LoopInvMaintained bodyMut callees cl wGood.args wGood.mem₀ ∧
    bodyMut ≠ bodyGood := by
  have hPostMut : post wGood.args wGood.mem₀ wMut.retVal wMut.mem₁ := by
    have h := wMut.h_post
    rw [hArgs, hMem] at h
    exact h
  have hNotMut : ¬ LoopInvMaintained bodyMut callees cl wGood.args wGood.mem₀ := by
    have h := not_loopInvMaintained_of_violation v
    rw [hArgs, hMem] at h
    exact h
  have hGoodNV :
      LoopInvNonVacuouslyMaintained bodyGood callees cl wGood.args wGood.mem₀ :=
    ⟨wGood.h_wf, wGood.h_callees_wf, wGood.h_arity, wGood.h_args_ty,
     wGood.h_root, ⟨wGood.fuel, wGood.retVal, wGood.mem₁, wGood.trace, wGood.h_exec⟩,
     hVisited, hGoodInv⟩
  refine ⟨⟨wGood.h_post, hPostMut⟩, hGoodNV, hNotMut, ?_⟩
  intro hEq
  subst hEq
  exact hNotMut hGoodInv

/-- Multi-clause `kani#5238` dropped loop-invariant list gap: when lowering
retains `lowered ⊆ declared` loop invariants and drops `dropped ∈ declared`,
and `bodyGood` maintains all `declared` (with `dropped.headBlock` visited)
while `bodyMut` satisfies `(pre, post)` and all `lowered` loop invariants yet
violates `dropped`, then `dropped ∉ lowered`, lowering is a strict weakening,
`bodyGood` non-vacuously maintains `dropped`, `bodyMut` fails `declared`, and
`bodyMut ≠ bodyGood`. -/
theorem kani5238_dropped_loop_invariant_list_gap
    {bodyGood bodyMut : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    {declared lowered : List LoopInvClause} {dropped : LoopInvClause}
    (wGood : ConcreteAdmitWitness bodyGood callees pre post)
    (hDroppedMem : dropped ∈ declared)
    (hLoweredSub : ∀ cl, cl ∈ lowered → cl ∈ declared)
    (hVisited : LoopHeadVisited bodyGood callees dropped.headBlock wGood.args wGood.mem₀)
    (hGoodDecl : ConjoinLoopInvs bodyGood callees declared wGood.args wGood.mem₀)
    (wMut : ConcreteAdmitWitness bodyMut callees pre post)
    (hArgs : wMut.args = wGood.args) (hMem : wMut.mem₀ = wGood.mem₀)
    (hMutLowered : ConjoinLoopInvs bodyMut callees lowered wGood.args wGood.mem₀)
    (v : LoopInvViolation bodyMut callees dropped wMut.args wMut.mem₀) :
    (post wGood.args wGood.mem₀ wGood.retVal wGood.mem₁ ∧
      post wGood.args wGood.mem₀ wMut.retVal wMut.mem₁) ∧
    ConjoinLoopInvs bodyGood callees lowered wGood.args wGood.mem₀ ∧
    ConjoinLoopInvs bodyMut callees lowered wGood.args wGood.mem₀ ∧
    LoopInvNonVacuouslyMaintained bodyGood callees dropped wGood.args wGood.mem₀ ∧
    ¬ ConjoinLoopInvs bodyMut callees declared wGood.args wGood.mem₀ ∧
    ¬ dropped ∈ lowered ∧
    bodyMut ≠ bodyGood := by
  have hPostMut : post wGood.args wGood.mem₀ wMut.retVal wMut.mem₁ := by
    have h := wMut.h_post
    rw [hArgs, hMem] at h
    exact h
  have hNotDropped : ¬ LoopInvMaintained bodyMut callees dropped wGood.args wGood.mem₀ := by
    have h := not_loopInvMaintained_of_violation v
    rw [hArgs, hMem] at h
    exact h
  have hGoodDropped : LoopInvMaintained bodyGood callees dropped wGood.args wGood.mem₀ :=
    conjoinLoopInvs_mem hDroppedMem hGoodDecl
  have hGoodNV :
      LoopInvNonVacuouslyMaintained bodyGood callees dropped wGood.args wGood.mem₀ :=
    ⟨wGood.h_wf, wGood.h_callees_wf, wGood.h_arity, wGood.h_args_ty,
     wGood.h_root, ⟨wGood.fuel, wGood.retVal, wGood.mem₁, wGood.trace, wGood.h_exec⟩,
     hVisited, hGoodDropped⟩
  refine ⟨⟨wGood.h_post, hPostMut⟩,
    conjoinLoopInvs_subset hLoweredSub hGoodDecl,
    hMutLowered, hGoodNV,
    (fun hDecl => hNotDropped (conjoinLoopInvs_mem hDroppedMem hDecl)),
    (fun hIn => hNotDropped (conjoinLoopInvs_mem hIn hMutLowered)), ?_⟩
  intro hEq
  subst hEq
  exact hNotDropped hGoodDropped

/-! ### 6d-ter. Concrete Divergence (Lasso) Bridges & Negative Controls

`.outOfFuel` at one fuel value says nothing: the run may simply need more
fuel. A non-terminating mutant, however, is admitted vacuously by every
partial-correctness contract (even `ensures False`). `ConcreteDivergeWitness`
and `ConcreteSilentDivergeWitness` (defined in Section 3) provide
kernel-checkable lasso evidence of genuine divergence. -/

/-- Negative control: a diverging body (`ConcreteDivergeWitness`) NEVER
satisfies `LoopInvNonVacuouslyMaintained` (even for `inv := True` and even
when `headBlock` is visited infinitely often). -/
theorem not_loopInvNonVacuouslyMaintained_of_diverges
    {body : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop} {cl : LoopInvClause}
    (w : ConcreteDivergeWitness body callees pre) :
    ¬ LoopInvNonVacuouslyMaintained body callees cl w.args w.mem₀ := by
  rintro ⟨_, _, _, _, _, ⟨fuelR, retVal, mem₁, trR, hRet⟩, _, _⟩
  have hOut := w.outOfFuel fuelR
  rw [hRet] at hOut
  cases hOut

/-- No positive `ConcreteAdmitWitness` exists on a diverging input, for ANY
postcondition: a diverging mutant can never be passed off as "tested". -/
theorem not_concreteAdmitWitness_of_diverges
    {body : CapturedMir} {callees : List CapturedMir}
    {pre pre' : List Value → Memory → Prop}
    {post : List Value → Memory → Value → Memory → Prop}
    (w : ConcreteDivergeWitness body callees pre)
    (a : ConcreteAdmitWitness body callees pre' post)
    (hArgs : a.args = w.args) (hMem : a.mem₀ = w.mem₀) : False := by
  have hExec := a.h_exec
  rw [hArgs, hMem, w.outOfFuel a.fuel] at hExec
  cases hExec

/-- A lasso refutes every termination-claiming entry on
`v2026ConcreteExecModelWithUnsafe isUnsafe` (`effects.terminates = true`),
whatever its postconditions say. -/
theorem refute_bodySatisfiesEntry_of_diverges_withUnsafe
    {isUnsafe : CapturedMir → Bool}
    {prog : ConcreteMirProgram} {defId : Nat} {gaps : List DisclosedGap}
    {body : CapturedMir}
    {pre : List Value → Memory → Prop}
    {e : VerifiedEntry Nat (List Value × Memory) Value Memory}
    (w : ConcreteDivergeWitness body prog.effectiveCallees pre)
    (hGet : Trusted.Sequence.get? prog.bodies defId = some body)
    (hSafePre : isUnsafe body = true → e.contract.safetyPre (w.args, w.mem₀))
    (hBehPre : e.contract.behaviorPre (w.args, w.mem₀))
    (hTerm : e.contract.effects.terminates = true) :
    ¬ BodySatisfiesEntry (v2026ConcreteExecModelWithUnsafe isUnsafe)
        prog defId gaps body e := by
  intro hSat
  have hEffPre : e.contract.effectiveBehaviorPre (isUnsafe body) (w.args, w.mem₀) :=
    ⟨hSafePre, hBehPre⟩
  have hNoDiv := (hSat.2.2.2.2.2.1 (w.args, w.mem₀)
    ⟨w.h_wf, w.h_arity, w.h_args_ty, w.h_root.1⟩ hEffPre).1 hTerm
  apply hNoDiv
  dsimp only [v2026ConcreteExecModelWithUnsafe]
  rw [hGet]
  exact w.outOfFuel

/-- A lasso refutes every termination-claiming entry on
`v2026ConcreteExecModel` (`effects.terminates = true`), whatever its
postconditions say. -/
theorem refute_bodySatisfiesEntry_of_diverges
    {prog : ConcreteMirProgram} {defId : Nat} {gaps : List DisclosedGap}
    {body : CapturedMir}
    {pre : List Value → Memory → Prop}
    {e : VerifiedEntry Nat (List Value × Memory) Value Memory}
    (w : ConcreteDivergeWitness body prog.effectiveCallees pre)
    (hGet : Trusted.Sequence.get? prog.bodies defId = some body)
    (hBehPre : e.contract.behaviorPre (w.args, w.mem₀))
    (hTerm : e.contract.effects.terminates = true) :
    ¬ BodySatisfiesEntry v2026ConcreteExecModel prog defId gaps body e :=
  refute_bodySatisfiesEntry_of_diverges_withUnsafe (isUnsafe := fun _ => false)
    w hGet (fun h => Bool.noConfusion h) hBehPre hTerm

/-- Single-body `EnvelopeTheorem` refutation on
`v2026ConcreteExecModelWithUnsafe isUnsafe` from a concrete lasso. -/
theorem refute_singleBody_envelopeTheorem_of_diverges_withUnsafe
    {isUnsafe : CapturedMir → Bool}
    {body : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {entries : List (VerifiedEntry Nat (List Value × Memory) Value Memory)}
    {stubs : List (AssumedStub Nat (List Value × Memory) Value Memory)}
    {refs : List (RefutationEntry Nat (List Value × Memory))}
    {shapes : List ClaimShape} {gaps : List DisclosedGap}
    {e : VerifiedEntry Nat (List Value × Memory) Value Memory}
    (w : ConcreteDivergeWitness body callees pre)
    (hMem : e ∈ entries)
    (hSafePre : isUnsafe body = true → e.contract.safetyPre (w.args, w.mem₀))
    (hBehPre : e.contract.behaviorPre (w.args, w.mem₀))
    (hTerm : e.contract.effects.terminates = true) :
    ¬ EnvelopeTheorem
        (mkEnvelope (v2026ConcreteExecModelWithUnsafe isUnsafe)
          { bodies := [body], callees := callees }
          entries stubs refs shapes gaps) :=
  refute_singleBody_envelopeTheorem_withUnsafe hMem
    (refute_bodySatisfiesEntry_of_diverges_withUnsafe
      (prog := { bodies := [body], callees := callees })
      w rfl hSafePre hBehPre hTerm)

/-- Single-body `EnvelopeTheorem` refutation on `v2026ConcreteExecModel` from a
concrete lasso. -/
theorem refute_singleBody_envelopeTheorem_of_diverges
    {body : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {entries : List (VerifiedEntry Nat (List Value × Memory) Value Memory)}
    {stubs : List (AssumedStub Nat (List Value × Memory) Value Memory)}
    {refs : List (RefutationEntry Nat (List Value × Memory))}
    {shapes : List ClaimShape} {gaps : List DisclosedGap}
    {e : VerifiedEntry Nat (List Value × Memory) Value Memory}
    (w : ConcreteDivergeWitness body callees pre)
    (hMem : e ∈ entries)
    (hBehPre : e.contract.behaviorPre (w.args, w.mem₀))
    (hTerm : e.contract.effects.terminates = true) :
    ¬ EnvelopeTheorem
        (mkEnvelope v2026ConcreteExecModel
          { bodies := [body], callees := callees }
          entries stubs refs shapes gaps) :=
  refute_singleBody_envelopeTheorem_of_diverges_withUnsafe
    (isUnsafe := fun _ => false) w hMem (fun h => Bool.noConfusion h) hBehPre hTerm

/-- `.outOfFuel` at a single fuel is NOT divergence: any input with a terminal
(non-`outOfFuel`) outcome at some fuel admits no `ConcreteDivergeWitness`. -/
theorem not_concreteDivergeWitness_of_terminal
    {body : CapturedMir} {callees : List CapturedMir}
    {pre : List Value → Memory → Prop}
    {fuel : Nat} {args : List Value} {mem₀ : Memory} {out : ConcreteOutcome}
    (hExec : execMirConcreteWithCallees fuel body callees args mem₀ = out)
    (hNe : out ≠ .outOfFuel)
    (w : ConcreteDivergeWitness body callees pre)
    (hArgs : w.args = args) (hMem : w.mem₀ = mem₀) : False := by
  have hOut := w.outOfFuel fuel
  rw [hArgs, hMem, hExec] at hOut
  exact hNe hOut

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
