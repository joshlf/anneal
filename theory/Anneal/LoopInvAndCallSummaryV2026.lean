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
import Init.Data.Nat.Div.Basic
import Init.Data.List.Basic
import Init.WF
import Trusted
import Anneal.Firewall
import Anneal.Framework.StepWp
import Anneal.ConjunctiveWp.WlpV2026
import Anneal.StepBound.StepBoundV2026
import Anneal.MirSymExec.SymTreeV2026
import Anneal.MirWp.ReturnMemAndLeBytesV2026

/-!
# `V2026_06_01` Loop Invariants, Modular Call Summaries & Partial-Correctness Steps

Converges `google/zerocopy#4742` (`LoopInvV2`, `CallSummaryV2`, `WlpStepV2`)
directly onto unmodified `Trusted.Rustc.V2026_06_01.MirSemantics` atop
`Anneal.Framework.StepWp`, `Anneal.ConjunctiveWp.WlpV2026`,
`Anneal.StepBound.StepBoundV2026`, `Anneal.MirSymExec.SymTreeV2026`, and
`Anneal.MirWp.ReturnMemAndLeBytesV2026`:

1. **Part I — Checkpoint WP & Loop-Invariant Combinators (`LoopInvV2`):**
   - `wpUntilV2026`, `execUntilV2026`, `wpUntilOkV2026`, `wpReachV2026`, and
     `LoopHeadV2026` built directly over `StepWp` and `v2026Step`, with
     equivalences to `SymTreeV2026.ReachesOrCutWithinV2026` and
     `StepBoundV2026.BoundedReachV2026` and adequacy into `RunsV2026`,
     `ExecWithinStepsV2026`, `MirWpConverges`, and `VerificationResult`.
   - Constructive loop-invariant induction rules (`⊆ [propext]`, zero
     `Classical.choice`): `wpLoopV2026_nat`, `wpLoopV2026_nat_exists`,
     `wpLoopV2026_nat_var` (variable rank-dependent step budget via
     `SymTreeV2026.natSumBelow`), `wpLoopV2026_countdown`, `wpLoopV2026_list`,
     `wpLoopV2026_list_split`, `wpLoopV2026_acc`, `wpLoopV2026_nat_or_done`,
     and `wpLoopV2026_state_exists`.
   - Direct bridges from `SymTreeV2026` checkpointed symbolic path trees
     (`symProgExecTreeUntil`, `symProgExecTreeAt`) into `wpUntilOkV2026` and
     `wpLoopV2026_*`.
2. **Part II — Three-Phase Modular Call Summaries (`CallSummaryV2`):**
   - `calleeFrameV2026`, `stepMirFn_call_ok`, `stepMirFn_returnToCaller_ok`,
     `CalleeReturnsV2026`, `CallSummaryV2026`, `CallSummaryBoundedV2026`.
   - Compositional call rules `wpUntilV2026_call`,
     `wpUntilV2026_call_of_summary`, and `wpUntilV2026_call_framed` (integrating
     `FramedMemV2026` writable-allocation framing and `ReturnMemV2026`
     caller-frame/stack/borrow isolation).
   - Bidirectional bridges with `SymTreeV2026.SymDepCalleeContract` and
     `SymTreeV2026.SymCalleeContract`.
3. **Part III — Partial-Correctness `WlpV2026` & Conjunctive WLP+Safety
   (`WlpStepV2`):**
   - `wlpUntilV2026`, `execWlpUntilV2026`, `WlpV2026`, variant-free
     `wlpLoopV2026`, `CalleeAtReturnV2026`, `CallSummaryWlpV2026`, and
     `CallSummaryAtV2026`.
   - Inversion step rules above arbitrary caller stacks (`WlpV2026.of_step`,
     `assign`, `assign_local`, `assign_deref`, `storageLive`, `storageDead`,
     `nop`, `goto`, `switchInt`, `assert`, `return_top`, `callTerm`, `returnTo`,
     `returnToAt`, `call`, `call_of_summary`, `call_of_summaryAt`).
   - Conjunctive `WlpV2026 + safety -> total wpUntilOkV2026 /
     ReachesDoneWithinV2026 / ExecWithinStepsV2026 / MirWpConverges` lifting
     via `Anneal.ConjunctiveWp.WlpV2026`.
-/

namespace Anneal.LoopInvAndCallSummaryV2026

open Trusted.Sequence
open Trusted.VerificationResult
open Trusted.Rustc.V2026_06_01.Layout
open Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics
open Anneal.MirFuelFree
open Anneal.Rustc.V2026_06_01.SymbolicEval (mirNormalPost)
open Anneal.Framework.StepWp
open Anneal.ConjunctiveWp
open Anneal.StepBound
open Anneal.MirSymExec.ChunkedCallV2026
open Anneal.MirSymExec.SymTreeV2026
open Anneal.MirWp

/-! ## Part I: Checkpoint WP & Loop-Invariant Combinators (`#4742` `LoopInvV2`) -/

/-- Singleton choice predicate for deterministic `V2026_06_01` stepping. -/
abbrev ValidChoiceV2026 (_ : MachineState) (c : Unit) : Prop :=
  c = ()

/-- Choice-indexed wrapper around `v2026Step body`. -/
abbrev v2026StepChoice (body : CapturedMir) (_ : Unit) (s : MachineState) :
    StepResult MachineState MirOutcome V2026StepFault :=
  v2026Step body s

theorem validChoiceV2026_iff :
    ∀ (s : MachineState) (c : Unit), ValidChoiceV2026 s c ↔ c = () :=
  fun _ _ => Iff.rfl

/-- Fuel-bounded weakest precondition of `V2026_06_01` execution up to a
checkpoint `stop`: within `fuel` transitions of `v2026Step body`, `s` reaches
`stop`, terminates with an outcome satisfying `onDone`, or faults with a fault
satisfying `onFault`. -/
def wpUntilV2026 (body : CapturedMir) (stop : MachineState → Prop)
    (onDone : MirOutcome → Prop) (onFault : V2026StepFault → Prop)
    (fuel : Nat) (s : MachineState) : Prop :=
  wpUntilPred ValidChoiceV2026 (v2026StepChoice body) stop (fun _ => onDone)
    (fun _ => onFault) fuel s

/-- Checkpoint weakest precondition forbidding every fault. -/
abbrev wpUntilOkV2026 (body : CapturedMir) (stop : MachineState → Prop)
    (onDone : MirOutcome → Prop) (fuel : Nat) (s : MachineState) : Prop :=
  wpUntilV2026 body stop onDone (fun _ => False) fuel s

/-- Checkpoint weakest precondition forbidding both early termination and
faults. -/
abbrev wpReachV2026 (body : CapturedMir) (stop : MachineState → Prop)
    (fuel : Nat) (s : MachineState) : Prop :=
  wpUntilV2026 body stop (fun _ => False) (fun _ => False) fuel s

/-- Deterministic counterpart of `wpUntilV2026` directly over `v2026Step body`. -/
def execUntilV2026 (body : CapturedMir) (stop : MachineState → Prop)
    (onDone : MirOutcome → Prop) (onFault : V2026StepFault → Prop)
    (fuel : Nat) (s : MachineState) : Prop :=
  execUntilPred (v2026Step body) stop (fun _ => onDone) (fun _ => onFault) fuel s

/-- Unfold `wpUntilV2026` at fuel `0`. -/
theorem wpUntilV2026_zero_iff {body : CapturedMir} {stop : MachineState → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop}
    {s : MachineState} :
    wpUntilV2026 body stop onDone onFault 0 s ↔ stop s :=
  Iff.rfl

/-- Unfold `execUntilV2026` at fuel `0`. -/
theorem execUntilV2026_zero_iff {body : CapturedMir} {stop : MachineState → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop}
    {s : MachineState} :
    execUntilV2026 body stop onDone onFault 0 s ↔ stop s :=
  Iff.rfl

/-- Unfold `execUntilV2026` at fuel `fuel + 1`. -/
theorem execUntilV2026_succ_iff {body : CapturedMir} {stop : MachineState → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop}
    {fuel : Nat} {s : MachineState} :
    execUntilV2026 body stop onDone onFault (fuel + 1) s ↔
      (stop s ∨
        match v2026Step body s with
        | .step s' => execUntilV2026 body stop onDone onFault fuel s'
        | .done out => onDone out
        | .fault k => onFault k) := by
  unfold execUntilV2026
  rw [execUntilPred_succ_iff]
  cases v2026Step body s <;> exact Iff.rfl

/-- Exact equivalence between `wpUntilV2026` and deterministic `execUntilV2026`. -/
theorem wpUntilV2026_iff_execUntilV2026 {body : CapturedMir}
    {stop : MachineState → Prop} {onDone : MirOutcome → Prop}
    {onFault : V2026StepFault → Prop} {fuel : Nat} {s : MachineState} :
    wpUntilV2026 body stop onDone onFault fuel s ↔
      execUntilV2026 body stop onDone onFault fuel s :=
  wpUntilPred_iff_execUntilPred (validChoice := ValidChoiceV2026) (c₀ := ())
    validChoiceV2026_iff

/-- Unfold `wpUntilV2026` at fuel `fuel + 1`. -/
theorem wpUntilV2026_succ_iff {body : CapturedMir} {stop : MachineState → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop}
    {fuel : Nat} {s : MachineState} :
    wpUntilV2026 body stop onDone onFault (fuel + 1) s ↔
      (stop s ∨
        match v2026Step body s with
        | .step s' => wpUntilV2026 body stop onDone onFault fuel s'
        | .done out => onDone out
        | .fault k => onFault k) := by
  rw [wpUntilV2026_iff_execUntilV2026, execUntilV2026_succ_iff]
  cases v2026Step body s with
  | step s' =>
    exact ⟨fun h => match h with
      | Or.inl hs => Or.inl hs
      | Or.inr hr => Or.inr (wpUntilV2026_iff_execUntilV2026.mpr hr),
      fun h => match h with
      | Or.inl hs => Or.inl hs
      | Or.inr hr => Or.inr (wpUntilV2026_iff_execUntilV2026.mp hr)⟩
  | done _ => exact Iff.rfl
  | fault _ => exact Iff.rfl

/-- Lift deterministic `execUntilV2026` into `wpUntilV2026`. -/
theorem wpUntilV2026_of_execUntilV2026 {body : CapturedMir}
    {stop : MachineState → Prop} {onDone : MirOutcome → Prop}
    {onFault : V2026StepFault → Prop} {fuel : Nat} {s : MachineState}
    (h : execUntilV2026 body stop onDone onFault fuel s) :
    wpUntilV2026 body stop onDone onFault fuel s :=
  wpUntilV2026_iff_execUntilV2026.mpr h

/-- Project `wpUntilV2026` to deterministic `execUntilV2026`. -/
theorem execUntilV2026_of_wpUntilV2026 {body : CapturedMir}
    {stop : MachineState → Prop} {onDone : MirOutcome → Prop}
    {onFault : V2026StepFault → Prop} {fuel : Nat} {s : MachineState}
    (h : wpUntilV2026 body stop onDone onFault fuel s) :
    execUntilV2026 body stop onDone onFault fuel s :=
  wpUntilV2026_iff_execUntilV2026.mp h

/-- Transport `wpUntilV2026` along an equality of fuel budgets. -/
theorem wpUntilV2026_fuel_cast {body : CapturedMir} {stop : MachineState → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop}
    {a b : Nat} {s : MachineState} (hEq : a = b)
    (h : wpUntilV2026 body stop onDone onFault a s) :
    wpUntilV2026 body stop onDone onFault b s :=
  wpUntilPred_fuel_cast hEq h

/-- A state satisfying `stop` satisfies `wpUntilV2026` at any fuel. -/
theorem wpUntilV2026_stop {body : CapturedMir} {stop : MachineState → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop}
    {fuel : Nat} {s : MachineState} (h : stop s) :
    wpUntilV2026 body stop onDone onFault fuel s :=
  wpUntilPred_stop h

/-- Single-step introduction rule for `wpUntilV2026`. -/
theorem wpUntilV2026_step {body : CapturedMir} {stop : MachineState → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop}
    {fuel : Nat} {s : MachineState}
    (h : match v2026Step body s with
      | .step s' => wpUntilV2026 body stop onDone onFault fuel s'
      | .done out => onDone out
      | .fault k => onFault k) :
    wpUntilV2026 body stop onDone onFault (fuel + 1) s :=
  wpUntilV2026_succ_iff.mpr (Or.inr h)

/-- Extend `wpUntilV2026` backwards across `v2026Step body s = .step s'`. -/
theorem wpUntilV2026_step_eq {body : CapturedMir} {stop : MachineState → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop}
    {fuel : Nat} {s s' : MachineState}
    (hStep : v2026Step body s = .step s')
    (h : wpUntilV2026 body stop onDone onFault fuel s') :
    wpUntilV2026 body stop onDone onFault (fuel + 1) s := by
  refine wpUntilV2026_step ?_
  rw [hStep]
  exact h

/-- Extend `wpUntilV2026` backwards across an opaque `StepShieldV2026`. -/
theorem wpUntilV2026_of_stepShield {body : CapturedMir}
    {stop : MachineState → Prop} {onDone : MirOutcome → Prop}
    {onFault : V2026StepFault → Prop} {fuel : Nat} {s s' : MachineState}
    (hShield : StepShieldV2026 body s (.step s'))
    (h : wpUntilV2026 body stop onDone onFault fuel s') :
    wpUntilV2026 body stop onDone onFault (fuel + 1) s :=
  wpUntilV2026_step_eq (StepShieldV2026.unseal hShield) h

/-- A terminal step satisfying `onDone` satisfies `wpUntilV2026`. -/
theorem wpUntilV2026_done_eq {body : CapturedMir} {stop : MachineState → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop}
    {fuel : Nat} {s : MachineState} {out : MirOutcome}
    (hDone : v2026Step body s = .done out) (h : onDone out) :
    wpUntilV2026 body stop onDone onFault (fuel + 1) s := by
  refine wpUntilV2026_step ?_
  rw [hDone]
  exact h

/-- A faulting step satisfying `onFault` satisfies `wpUntilV2026`. -/
theorem wpUntilV2026_fault_eq {body : CapturedMir} {stop : MachineState → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop}
    {fuel : Nat} {s : MachineState} {k : V2026StepFault}
    (hFault : v2026Step body s = .fault k) (h : onFault k) :
    wpUntilV2026 body stop onDone onFault (fuel + 1) s := by
  refine wpUntilV2026_step ?_
  rw [hFault]
  exact h

/-- Rule of consequence for `wpUntilV2026`. -/
theorem wpUntilV2026_mono {body : CapturedMir}
    {stop₁ stop₂ : MachineState → Prop}
    {onDone₁ onDone₂ : MirOutcome → Prop}
    {onFault₁ onFault₂ : V2026StepFault → Prop}
    (hStop : ∀ s, stop₁ s → stop₂ s)
    (hDone : ∀ out, onDone₁ out → onDone₂ out)
    (hFault : ∀ k, onFault₁ k → onFault₂ k)
    {fuel : Nat} {s : MachineState}
    (h : wpUntilV2026 body stop₁ onDone₁ onFault₁ fuel s) :
    wpUntilV2026 body stop₂ onDone₂ onFault₂ fuel s :=
  wpUntilPred_mono hStop (fun _ => hDone) (fun _ => hFault) h

/-- Fuel monotonicity `fuel₁ ≤ fuel₂` for `wpUntilV2026`. -/
theorem wpUntilV2026_fuel_mono {body : CapturedMir}
    {stop : MachineState → Prop} {onDone : MirOutcome → Prop}
    {onFault : V2026StepFault → Prop} {fuel₁ fuel₂ : Nat} {s : MachineState}
    (hLe : fuel₁ ≤ fuel₂)
    (h : wpUntilV2026 body stop onDone onFault fuel₁ s) :
    wpUntilV2026 body stop onDone onFault fuel₂ s :=
  wpUntilPred_fuel_mono hLe h

/-- Sequential composition of checkpoints with explicit budget `f₁ + f₂`. -/
theorem wpUntilV2026_bind {body : CapturedMir} {mid stop : MachineState → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop}
    {f₁ f₂ : Nat} {s : MachineState}
    (h : wpUntilV2026 body mid onDone onFault f₁ s)
    (hK : ∀ s', mid s' → wpUntilV2026 body stop onDone onFault f₂ s') :
    wpUntilV2026 body stop onDone onFault (f₁ + f₂) s :=
  wpUntilPred_bind h hK

/-- Sequential composition of checkpoints with existential fuel. -/
theorem wpUntilV2026_bind_exists {body : CapturedMir}
    {mid stop : MachineState → Prop} {onDone : MirOutcome → Prop}
    {onFault : V2026StepFault → Prop} {s : MachineState}
    (h : ∃ f₁, wpUntilV2026 body mid onDone onFault f₁ s)
    (hK : ∀ s', mid s' → ∃ f₂, wpUntilV2026 body stop onDone onFault f₂ s') :
    ∃ F, wpUntilV2026 body stop onDone onFault F s :=
  wpUntilPred_bind_exists (validChoice := ValidChoiceV2026) (c₀ := ())
    validChoiceV2026_iff h hK

/-- Prepend a sealed `StepStageCut` onto `wpUntilV2026`. -/
theorem wpUntilV2026_of_stepStageCut {body : CapturedMir}
    {stop : MachineState → Prop} {onDone : MirOutcome → Prop}
    {onFault : V2026StepFault → Prop} {f₁ f₂ : Nat} {s₀ s₁ : MachineState}
    (hCut : StepStageCut (v2026Step body) f₁ s₀ s₁)
    (hCont : wpUntilV2026 body stop onDone onFault f₂ s₁) :
    wpUntilV2026 body stop onDone onFault (f₁ + f₂) s₀ :=
  wpUntilPred_of_stepStageCut (validChoice := ValidChoiceV2026) (c₀ := ())
    validChoiceV2026_iff hCut hCont

/-- Prepend a `StepsToV2026` trace onto `wpUntilV2026`. -/
theorem wpUntilV2026_of_stepsTo {body : CapturedMir}
    {stop : MachineState → Prop} {onDone : MirOutcome → Prop}
    {onFault : V2026StepFault → Prop} {f₁ f₂ : Nat} {s₀ s₁ : MachineState}
    (hSteps : StepsToV2026 body f₁ s₀ s₁)
    (hCont : wpUntilV2026 body stop onDone onFault f₂ s₁) :
    wpUntilV2026 body stop onDone onFault (f₁ + f₂) s₀ :=
  wpUntilV2026_of_stepStageCut hSteps.to_stepStageCut hCont

/-! ### Exact Equivalences & Adequacy Bridges -/

/-- Exact equivalence between `wpUntilOkV2026` and
`SymTreeV2026.ReachesOrCutWithinV2026`. -/
theorem wpUntilOkV2026_iff_reachesOrCutWithinV2026 {body : CapturedMir}
    {stop : MachineState → Prop} {post : MirOutcome → Prop}
    {fuel : Nat} {s : MachineState} :
    wpUntilOkV2026 body stop post fuel s ↔
      ReachesOrCutWithinV2026 body post stop fuel s :=
  wpUntilV2026_iff_execUntilV2026.trans reachesOrCut_iff_execUntil.symm

/-- Exact equivalence between `wpReachV2026` and
`StepBoundV2026.BoundedReachV2026`. -/
theorem wpReachV2026_iff_boundedReachV2026 {body : CapturedMir}
    {stop : MachineState → Prop} {fuel : Nat} {s : MachineState} :
    wpReachV2026 body stop fuel s ↔ BoundedReachV2026 body stop fuel s :=
  wpUntilOkV2026_iff_reachesOrCutWithinV2026.trans
    reachesOrCut_false_post_iff_boundedReach

/-- Exact equivalence between `wpUntilOkV2026 body (fun _ => False)` and
`ReachesDoneWithinV2026`. -/
theorem wpUntilOkV2026_false_iff_reachesDoneWithinV2026 {body : CapturedMir}
    {post : MirOutcome → Prop} {fuel : Nat} {s : MachineState} :
    wpUntilOkV2026 body (fun _ => False) post fuel s ↔
      ReachesDoneWithinV2026 body post fuel s :=
  wpUntilOkV2026_iff_reachesOrCutWithinV2026.trans reachesOrCut_false_iff

/-- Hand a fault-free checkpoint proof over to `ReachesDoneWithinV2026` with
explicit budget `f₁ + f₂`. -/
theorem wpUntilOkV2026_to_reachesDoneWithinV2026 {body : CapturedMir}
    {stop : MachineState → Prop} {post : MirOutcome → Prop}
    {f₁ f₂ : Nat} {s : MachineState}
    (h : wpUntilOkV2026 body stop post f₁ s)
    (hK : ∀ s', stop s' → ReachesDoneWithinV2026 body post f₂ s') :
    ReachesDoneWithinV2026 body post (f₁ + f₂) s :=
  wpUntilOkV2026_false_iff_reachesDoneWithinV2026.mp
    (wpUntilV2026_bind h (fun s' hs' =>
      wpUntilOkV2026_false_iff_reachesDoneWithinV2026.mpr (hK s' hs')))

/-- Hand a fault-free checkpoint proof over to `ReachesDoneWithinV2026` with
existential fuel. -/
theorem wpUntilOkV2026_to_reachesDoneWithinV2026_exists {body : CapturedMir}
    {stop : MachineState → Prop} {post : MirOutcome → Prop} {s : MachineState}
    (h : ∃ f₁, wpUntilOkV2026 body stop post f₁ s)
    (hK : ∀ s', stop s' → ∃ f₂, ReachesDoneWithinV2026 body post f₂ s') :
    ∃ F, ReachesDoneWithinV2026 body post F s :=
  let ⟨F, hF⟩ := wpUntilV2026_bind_exists h (fun s' hs' =>
    let ⟨f₂, h₂⟩ := hK s' hs'
    ⟨f₂, wpUntilOkV2026_false_iff_reachesDoneWithinV2026.mpr h₂⟩)
  ⟨F, wpUntilOkV2026_false_iff_reachesDoneWithinV2026.mp hF⟩

/-- Hand a fault-free checkpoint proof over to opaque fuel-hiding `RunsV2026`. -/
theorem wpUntilV2026_to_runsV2026 {body : CapturedMir}
    {stop : MachineState → Prop} {post : MirOutcome → Prop} {s : MachineState}
    (h : ∃ f₁, wpUntilOkV2026 body stop post f₁ s)
    (hK : ∀ s', stop s' → RunsV2026 body post s') :
    RunsV2026 body post s :=
  let ⟨_, hF⟩ := wpUntilOkV2026_to_reachesDoneWithinV2026_exists h
    (fun s' hs' => RunsV2026.to_reachesDone (hK s' hs'))
  RunsV2026.of_reachesDone hF

/-- Whole-function adequacy into `ExecWithinStepsV2026` with explicit budget. -/
theorem wpUntilOkV2026_to_execWithinStepsV2026 {body : CapturedMir}
    {args : List Value} {callees : List CapturedMir}
    {stop : MachineState → Prop} {post : MirOutcome → Prop} {f₁ f₂ : Nat}
    (h : wpUntilOkV2026 body stop post f₁
      (initMachineStateWithCallees body args callees))
    (hK : ∀ s', stop s' → ReachesDoneWithinV2026 body post f₂ s') :
    ExecWithinStepsV2026 body args callees post (f₁ + f₂) :=
  wpUntilOkV2026_to_reachesDoneWithinV2026 h hK

/-- Stateful adequacy into `ExecStatefulWithinStepsV2026`. -/
theorem wpUntilOkV2026_to_execStatefulWithinStepsV2026 {body : CapturedMir}
    {args : List Value} {mem : Memory} {callees : List CapturedMir}
    {stop : MachineState → Prop} {post : MirOutcome → Prop} {f₁ f₂ : Nat}
    (h : wpUntilOkV2026 body stop post f₁
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        body args mem callees))
    (hK : ∀ s', stop s' → ReachesDoneWithinV2026 body post f₂ s') :
    ExecStatefulWithinStepsV2026 body args mem callees post (f₁ + f₂) :=
  wpUntilOkV2026_to_reachesDoneWithinV2026 h hK

/-- Fuel-free convergence adequacy into `MirWpConverges` (`⊆ [propext]`). -/
theorem wpUntilOkV2026_to_mirWpConverges {body : CapturedMir}
    {stop : MachineState → Prop} {post : MirOutcome → Prop} {s : MachineState}
    (h : ∃ f₁, wpUntilOkV2026 body stop post f₁ s)
    (hK : ∀ s', stop s' → ∃ f₂, ReachesDoneWithinV2026 body post f₂ s') :
    MirWpConverges body s post :=
  let ⟨_, hF⟩ := wpUntilOkV2026_to_reachesDoneWithinV2026_exists h hK
  mirWpConverges_of_reachesDoneWithinV2026 hF

/-- Non-divergence adequacy (`¬ DivergesV2026`, `⊆ [propext]`). -/
theorem wpUntilOkV2026_to_not_divergesV2026 {body : CapturedMir}
    {stop : MachineState → Prop} {post : MirOutcome → Prop} {s : MachineState}
    (h : ∃ f₁, wpUntilOkV2026 body stop post f₁ s)
    (hK : ∀ s', stop s' → ∃ f₂, ReachesDoneWithinV2026 body post f₂ s') :
    ¬ DivergesV2026 body s :=
  let ⟨_, hF⟩ := wpUntilOkV2026_to_reachesDoneWithinV2026_exists h hK
  not_divergesV2026_of_reachesDoneWithinV2026 hF

/-- Allow-listed `VerificationResult` bridge from `wpUntilOkV2026` (inherits
`Quot.sound` from `verifyMirNoPanic_of_execWithinStepsV2026`). -/
theorem verifyMirNoPanic_of_wpUntilOkV2026 (c : Claim)
    (stop : List Value → MachineState → Prop)
    (hPre : ∀ args, c.pre args →
      ∃ f₁, wpUntilOkV2026 c.body (stop args)
        (mirNormalPost (fun r _ => c.post args r)) f₁
        (initMachineStateWithCallees c.body args c.callees))
    (hCont : ∀ args, c.pre args → ∀ s', stop args s' →
      ∃ f₂, ReachesDoneWithinV2026 c.body
        (mirNormalPost (fun r _ => c.post args r)) f₂ s') :
    VerificationResult c :=
  verifyMirNoPanic_of_execWithinStepsV2026 c (fun args hArgs =>
    wpUntilOkV2026_to_reachesDoneWithinV2026_exists (hPre args hArgs)
      (hCont args hArgs))

/-- Allow-listed `StatefulVerificationResult` bridge from `wpUntilOkV2026`
(inherits `Quot.sound` from
`verifyStatefulMirNoPanic_of_execWithinStepsV2026`). -/
theorem verifyStatefulMirNoPanic_of_wpUntilOkV2026 (c : StatefulClaim)
    (stop : List Value → Memory → MachineState → Prop)
    (hPre : ∀ args mem, c.pre args mem →
      ∃ f₁, wpUntilOkV2026 c.body (stop args mem)
        (mirNormalPost (c.post args mem)) f₁
        (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
          c.body args mem c.callees))
    (hCont : ∀ args mem, c.pre args mem → ∀ s', stop args mem s' →
      ∃ f₂, ReachesDoneWithinV2026 c.body
        (mirNormalPost (c.post args mem)) f₂ s') :
    StatefulVerificationResult c :=
  verifyStatefulMirNoPanic_of_execWithinStepsV2026 c (fun args mem hArgs =>
    wpUntilOkV2026_to_reachesDoneWithinV2026_exists (hPre args mem hArgs)
      (hCont args mem hArgs))

/-! ### Constructive Loop-Invariant Induction Combinators (`⊆ [propext]`) -/

/-- Bounded `Nat`-variant loop rule with fixed per-iteration budget `stepFuel`. -/
theorem wpLoopV2026_nat_le {body : CapturedMir}
    {Inv Exit : MachineState → Prop} {onDone : MirOutcome → Prop}
    {onFault : V2026StepFault → Prop} {rank : MachineState → Nat}
    {stepFuel : Nat}
    (hStep : ∀ s, Inv s →
      Exit s ∨ (0 < rank s ∧
        wpUntilV2026 body (fun s' => (Inv s' ∧ rank s' < rank s) ∨ Exit s')
          onDone onFault stepFuel s))
    (n : Nat) (s : MachineState) (hInv : Inv s) (hLe : rank s ≤ n) :
    wpUntilV2026 body Exit onDone onFault (n * stepFuel) s :=
  wpLoop_nat_le hStep n s hInv hLe

/-- Fixed-budget `Nat`-variant loop rule (`rank s * stepFuel`). -/
theorem wpLoopV2026_nat {body : CapturedMir}
    {Inv Exit : MachineState → Prop} {onDone : MirOutcome → Prop}
    {onFault : V2026StepFault → Prop} {rank : MachineState → Nat}
    {stepFuel : Nat}
    (hStep : ∀ s, Inv s →
      Exit s ∨ (0 < rank s ∧
        wpUntilV2026 body (fun s' => (Inv s' ∧ rank s' < rank s) ∨ Exit s')
          onDone onFault stepFuel s))
    (s : MachineState) (hInv : Inv s) :
    wpUntilV2026 body Exit onDone onFault (rank s * stepFuel) s :=
  wpLoop_nat hStep s hInv

/-- Variable-budget `Nat`-variant loop rule yielding existential total fuel. -/
theorem wpLoopV2026_nat_exists {body : CapturedMir}
    {Inv Exit : MachineState → Prop} {onDone : MirOutcome → Prop}
    {onFault : V2026StepFault → Prop} {rank : MachineState → Nat}
    (hStep : ∀ s, Inv s →
      Exit s ∨ (0 < rank s ∧ ∃ f,
        wpUntilV2026 body (fun s' => (Inv s' ∧ rank s' < rank s) ∨ Exit s')
          onDone onFault f s))
    (s : MachineState) (hInv : Inv s) :
    ∃ F, wpUntilV2026 body Exit onDone onFault F s :=
  wpLoop_nat_exists (validChoice := ValidChoiceV2026) (c₀ := ())
    validChoiceV2026_iff hStep s hInv

private theorem wpLoopV2026_nat_var_le {body : CapturedMir}
    {Inv : Nat → MachineState → Prop} {Exit : MachineState → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop}
    (stepFuel : Nat → Nat)
    (hStep : ∀ r s, Inv r s →
      Exit s ∨
        wpUntilV2026 body
          (fun s' => (∃ r', r' < r ∧ Inv r' s') ∨ Exit s')
          onDone onFault (stepFuel r) s) :
    ∀ (cap r : Nat) (s : MachineState), r ≤ cap → Inv r s →
      wpUntilV2026 body Exit onDone onFault (natSumBelow stepFuel (cap + 1)) s
  | 0, r, s, hLe, hInv => by
    have hZ : r = 0 := Nat.eq_zero_of_le_zero hLe
    subst hZ
    cases hStep 0 s hInv with
    | inl hExit => exact wpUntilV2026_stop hExit
    | inr hIter =>
      have hSum : natSumBelow stepFuel 1 = stepFuel 0 := by
        show 0 + stepFuel 0 = stepFuel 0
        exact Nat.zero_add (stepFuel 0)
      rw [hSum]
      refine wpUntilV2026_mono (fun s' hMid => ?_) (fun _ h => h)
        (fun _ h => h) hIter
      cases hMid with
      | inl hLt =>
        let ⟨r', hLt0, _⟩ := hLt
        exact False.elim (Nat.not_lt_zero r' hLt0)
      | inr hExit => exact hExit
  | cap + 1, r, s, hLe, hInv => by
    cases Nat.lt_or_ge r (cap + 1) with
    | inl hLt =>
      have hSub := wpLoopV2026_nat_var_le stepFuel hStep cap r s
        (Nat.le_of_lt_succ hLt) hInv
      exact wpUntilV2026_fuel_mono (Nat.le_add_right _ (stepFuel (cap + 1))) hSub
    | inr hGe =>
      have hEq : r = cap + 1 := Nat.le_antisymm hLe hGe
      subst hEq
      cases hStep (cap + 1) s hInv with
      | inl hExit => exact wpUntilV2026_stop hExit
      | inr hIter =>
        have hCont : ∀ s', ((∃ r', r' < cap + 1 ∧ Inv r' s') ∨ Exit s') →
            wpUntilV2026 body Exit onDone onFault
              (natSumBelow stepFuel (cap + 1)) s' := by
          intro s' hMid
          cases hMid with
          | inl hNext =>
            let ⟨r', hLt', hInv'⟩ := hNext
            exact wpLoopV2026_nat_var_le stepFuel hStep cap r' s'
              (Nat.le_of_lt_succ hLt') hInv'
          | inr hExit' => exact wpUntilV2026_stop hExit'
        have hSum :
            stepFuel (cap + 1) + natSumBelow stepFuel (cap + 1) =
              natSumBelow stepFuel (cap + 1 + 1) :=
          Nat.add_comm (stepFuel (cap + 1)) (natSumBelow stepFuel (cap + 1))
        exact wpUntilV2026_fuel_cast hSum (wpUntilV2026_bind hIter hCont)

/-- **Explicit variable rank-dependent step-budget loop rule**
(`wpLoopV2026_nat_var`): when iteration at rank `r` uses at most `stepFuel r`
steps, the whole loop finishes in at most `natSumBelow stepFuel (k + 1) =
∑_{r ≤ k} stepFuel r` steps (preserving exact polynomial/quadratic bounds
for nested loops without losing them to an existential). -/
theorem wpLoopV2026_nat_var {body : CapturedMir}
    {Inv : Nat → MachineState → Prop} {Exit : MachineState → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop}
    (stepFuel : Nat → Nat)
    (hStep : ∀ r s, Inv r s →
      Exit s ∨
        wpUntilV2026 body
          (fun s' => (∃ r', r' < r ∧ Inv r' s') ∨ Exit s')
          onDone onFault (stepFuel r) s)
    (k : Nat) (s : MachineState) (hInv : Inv k s) :
    wpUntilV2026 body Exit onDone onFault (natSumBelow stepFuel (k + 1)) s :=
  wpLoopV2026_nat_var_le stepFuel hStep k k s (Nat.le_refl k) hInv

/-- Exact countdown loop rule with variable per-iteration budget. -/
theorem wpLoopV2026_countdown {body : CapturedMir}
    {Inv : Nat → MachineState → Prop} {Exit : MachineState → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop}
    (hBase : ∀ s, Inv 0 s → Exit s)
    (hStep : ∀ n s, Inv (n + 1) s →
      ∃ f, wpUntilV2026 body (fun s' => Inv n s' ∨ Exit s') onDone onFault f s)
    (n : Nat) (s : MachineState) (hInv : Inv n s) :
    ∃ F, wpUntilV2026 body Exit onDone onFault F s :=
  wpLoop_countdown (validChoice := ValidChoiceV2026) (c₀ := ())
    validChoiceV2026_iff hBase hStep n s hInv

/-- Exact countdown loop rule with fixed per-iteration budget `stepFuel`. -/
theorem wpLoopV2026_countdown_fuel {body : CapturedMir}
    {Inv : Nat → MachineState → Prop} {Exit : MachineState → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop}
    {stepFuel : Nat}
    (hBase : ∀ s, Inv 0 s → Exit s)
    (hStep : ∀ n s, Inv (n + 1) s →
      wpUntilV2026 body (fun s' => Inv n s' ∨ Exit s') onDone onFault stepFuel s)
    (n : Nat) (s : MachineState) (hInv : Inv n s) :
    wpUntilV2026 body Exit onDone onFault (n * stepFuel) s :=
  wpLoop_countdown_fuel hBase hStep n s hInv

/-- Structural list-traversal loop rule. -/
theorem wpLoopV2026_list {α : Type} {body : CapturedMir}
    {Inv : List α → MachineState → Prop} {Exit : MachineState → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop}
    (hBase : ∀ s, Inv [] s → Exit s)
    (hStep : ∀ x xs s, Inv (x :: xs) s →
      ∃ f, wpUntilV2026 body (fun s' => Inv xs s' ∨ Exit s') onDone onFault f s)
    (xs : List α) (s : MachineState) (hInv : Inv xs s) :
    ∃ F, wpUntilV2026 body Exit onDone onFault F s :=
  wpLoop_list (validChoice := ValidChoiceV2026) (c₀ := ())
    validChoiceV2026_iff hBase hStep xs s hInv

/-- List-length-measure loop rule. -/
theorem wpLoopV2026_list_measure {α : Type} {body : CapturedMir}
    {Inv : List α → MachineState → Prop} {Exit : MachineState → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop}
    (hBase : ∀ s, Inv [] s → Exit s)
    (hStep : ∀ xs s, Inv xs s → xs ≠ [] →
      ∃ f, wpUntilV2026 body
        (fun s' => (∃ ys, ys.length < xs.length ∧ Inv ys s') ∨ Exit s')
        onDone onFault f s)
    (xs : List α) (s : MachineState) (hInv : Inv xs s) :
    ∃ F, wpUntilV2026 body Exit onDone onFault F s :=
  wpLoop_list_measure (validChoice := ValidChoiceV2026) (c₀ := ())
    validChoiceV2026_iff hBase hStep xs s hInv

/-- Chunked list-splitting loop rule (each iteration consumes a non-empty
prefix `pre`). -/
theorem wpLoopV2026_list_split {α : Type} {body : CapturedMir}
    {Inv : List α → MachineState → Prop} {Exit : MachineState → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop}
    (hBase : ∀ s, Inv [] s → Exit s)
    (hStep : ∀ xs s, Inv xs s → xs ≠ [] →
      ∃ f, wpUntilV2026 body
        (fun s' =>
          (∃ pre rest, xs = pre ++ rest ∧ pre ≠ [] ∧ Inv rest s') ∨ Exit s')
        onDone onFault f s)
    (xs : List α) (s : MachineState) (hInv : Inv xs s) :
    ∃ F, wpUntilV2026 body Exit onDone onFault F s :=
  wpLoop_list_split (validChoice := ValidChoiceV2026) (c₀ := ())
    validChoiceV2026_iff hBase hStep xs s hInv

/-- Arbitrary well-founded / accessible (`Acc R a`) loop rule (`0` choice). -/
theorem wpLoopV2026_acc {α : Type} {body : CapturedMir}
    {R : α → α → Prop} {Inv : α → MachineState → Prop}
    {Exit : MachineState → Prop} {onDone : MirOutcome → Prop}
    {onFault : V2026StepFault → Prop}
    (hStep : ∀ a s, Inv a s →
      Exit s ∨ ∃ f, wpUntilV2026 body
        (fun s' => (∃ a', R a' a ∧ Inv a' s') ∨ Exit s')
        onDone onFault f s)
    {a : α} (hAcc : Acc R a) (s : MachineState) (hInv : Inv a s) :
    ∃ F, wpUntilV2026 body Exit onDone onFault F s :=
  wpLoop_acc_exists (validChoice := ValidChoiceV2026) (c₀ := ())
    validChoiceV2026_iff hStep hAcc s hInv

/-- Breakable `Nat`-variant loop rule handing exit states directly to
`ReachesDoneWithinV2026`. -/
theorem wpLoopV2026_nat_or_done {body : CapturedMir}
    {Inv Exit : MachineState → Prop} {post : MirOutcome → Prop}
    {rank : MachineState → Nat}
    (hStep : ∀ s, Inv s →
      Exit s ∨ (0 < rank s ∧ ∃ f,
        wpUntilOkV2026 body
          (fun s' => (Inv s' ∧ rank s' < rank s) ∨ Exit s') post f s))
    (hExit : ∀ s, Exit s → ∃ f, ReachesDoneWithinV2026 body post f s)
    (s : MachineState) (hInv : Inv s) :
    ∃ F, ReachesDoneWithinV2026 body post F s :=
  wpUntilOkV2026_to_reachesDoneWithinV2026_exists
    (wpLoopV2026_nat_exists hStep s hInv) hExit

/-- Existential-rank state-invariant loop rule (`∃ n, Inv n s`). -/
theorem wpLoopV2026_state_exists {body : CapturedMir}
    {Inv : Nat → MachineState → Prop} {Exit : MachineState → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop}
    (hStep : ∀ n s, Inv n s →
      Exit s ∨ ∃ f, wpUntilV2026 body
        (fun s' => (∃ n', n' < n ∧ Inv n' s') ∨ Exit s')
        onDone onFault f s)
    {n : Nat} {s : MachineState} (hInv : Inv n s) :
    ∃ F, wpUntilV2026 body Exit onDone onFault F s :=
  wpLoopV2026_acc (R := fun a b : Nat => a < b) hStep (natLt_acc n) s hInv

/-! ### Structural Loop Head Predicate & `SymTreeV2026` Bridges -/

/-- Structural loop-head checkpoint: active block is `bb` at statement `0`,
active callee equals `act`, call stack equals `callers`, and `P locals mem`
holds. -/
def LoopHeadV2026 (callers : List SavedCallerFrame)
    (act : Option CapturedMir) (bb : BasicBlockIdx)
    (P : List LocalSlot → Memory → Prop) (s : MachineState) : Prop :=
  s.frame.blockIdx = bb ∧
    s.frame.stmtIdx = 0 ∧
    s.memory.callStack = callers ∧
    s.memory.activeCallee = act ∧
    P s.frame.locals s.memory

theorem LoopHeadV2026.intro {callers : List SavedCallerFrame}
    {act : Option CapturedMir} {bb : BasicBlockIdx}
    {P : List LocalSlot → Memory → Prop} {locals : List LocalSlot}
    {mem : Memory} (hStk : mem.callStack = callers)
    (hAct : mem.activeCallee = act) (hP : P locals mem) :
    LoopHeadV2026 callers act bb P (stateV2026 (headFrameV2026 bb locals) mem) :=
  ⟨rfl, rfl, hStk, hAct, hP⟩

theorem LoopHeadV2026.elim {callers : List SavedCallerFrame}
    {act : Option CapturedMir} {bb : BasicBlockIdx}
    {P : List LocalSlot → Memory → Prop} {s : MachineState}
    (h : LoopHeadV2026 callers act bb P s) :
    ∃ (locals : List LocalSlot) (mem : Memory),
      s = stateV2026 (headFrameV2026 bb locals) mem ∧
        mem.callStack = callers ∧ mem.activeCallee = act ∧ P locals mem := by
  obtain ⟨hBlk, hStmt, hStk, hAct, hP⟩ := h
  refine ⟨s.frame.locals, s.memory, ?_, hStk, hAct, hP⟩
  cases s with
  | mk fr mem =>
    cases fr with
    | mk b st ls =>
      dsimp only at hBlk hStmt
      subst hBlk hStmt
      rfl

theorem loopHeadV2026_stateV2026_iff {callers : List SavedCallerFrame}
    {act : Option CapturedMir} {bb : BasicBlockIdx}
    {P : List LocalSlot → Memory → Prop} {locals : List LocalSlot}
    {mem : Memory} :
    LoopHeadV2026 callers act bb P (stateV2026 (headFrameV2026 bb locals) mem) ↔
      (mem.callStack = callers ∧ mem.activeCallee = act ∧ P locals mem) :=
  ⟨fun ⟨_, _, h1, h2, h3⟩ => ⟨h1, h2, h3⟩,
   fun ⟨h1, h2, h3⟩ => ⟨rfl, rfl, h1, h2, h3⟩⟩

/-- Direct bridge: lift a discharged `SymTreeV2026.symProgExecTreeUntil`
checkpointed symbolic tree directly into `wpUntilOkV2026`. -/
theorem wpUntilOkV2026_of_symProgExecTreeUntil {cfg : SymConfig}
    {base : Memory} (hMem : SymMemCompat cfg base)
    {cuts : List SymCallCut} {stop : SymProg → Bool} {fuel : Nat}
    {p : SymProg} {tree : SymPathTree} {env : SymEnv}
    {post : MirOutcome → Prop} {Q : MachineState → Prop}
    (hTree : symProgExecTreeUntil cfg cuts stop fuel p = tree)
    (hHolds : SymTreeHolds cfg base post Q env tree) :
    wpUntilOkV2026 cfg.body Q post (fuel + tree.maxCutSteps)
      (p.toMachineStateOver base env) :=
  wpUntilOkV2026_iff_reachesOrCutWithinV2026.mpr
    (symTreeHolds_sound hMem hTree hHolds)

/-- Direct bridge: lift a discharged site-aware `SymTreeV2026.symProgExecTreeAt`
tree directly into `wpUntilOkV2026`. -/
theorem wpUntilOkV2026_of_symProgExecTreeAt {cfg : SymConfig}
    {base : Memory} (hMem : SymMemCompat cfg base)
    {cutsAt : SymProg → List SymCallCut} {stop : SymProg → Bool} {fuel : Nat}
    {p : SymProg} {tree : SymPathTree} {env : SymEnv}
    {post : MirOutcome → Prop} {Q : MachineState → Prop}
    (hTree : symProgExecTreeAt cfg cutsAt stop fuel p = tree)
    (hHolds : SymTreeHolds cfg base post Q env tree) :
    wpUntilOkV2026 cfg.body Q post (fuel + tree.maxCutSteps)
      (p.toMachineStateOver base env) :=
  wpUntilOkV2026_iff_reachesOrCutWithinV2026.mpr
    (symProgExecTreeAt_sound hMem hTree hHolds)

/-- Direct loop bridge: compose `symProgExecTreeUntil` per-iteration trees with
`wpLoopV2026_nat_var` to discharge a ranked loop with variable step budget
directly into `wpUntilOkV2026`. -/
theorem wpLoopV2026_of_symProgExecTreeUntil_var {cfg : SymConfig}
    {base : Memory} (hMem : SymMemCompat cfg base) (stop : SymProg → Bool)
    {Inv : Nat → MachineState → Prop} {Exit : MachineState → Prop}
    {post : MirOutcome → Prop} (stepFuel : Nat → Nat)
    (hIter : ∀ r s, Inv r s →
      Exit s ∨
        ∃ (cuts : List SymCallCut) (fuel : Nat) (p : SymProg) (env : SymEnv),
          s = p.toMachineStateOver base env ∧
          fuel + (symProgExecTreeUntil cfg cuts stop fuel p).maxCutSteps ≤
            stepFuel r ∧
          SymTreeHolds cfg base post
            (fun s' => (∃ r', r' < r ∧ Inv r' s') ∨ Exit s') env
            (symProgExecTreeUntil cfg cuts stop fuel p))
    (k : Nat) (s : MachineState) (hInv : Inv k s) :
    wpUntilOkV2026 cfg.body Exit post (natSumBelow stepFuel (k + 1)) s := by
  refine wpLoopV2026_nat_var stepFuel (fun r st hR => ?_) k s hInv
  cases hIter r st hR with
  | inl hEx => exact Or.inl hEx
  | inr hRun =>
    obtain ⟨cuts, fuel, p, env, hEq, hLe, hHolds⟩ := hRun
    subst hEq
    exact Or.inr (wpUntilV2026_fuel_mono hLe
      (wpUntilOkV2026_of_symProgExecTreeUntil hMem rfl hHolds))

/-! ## Part II: Three-Phase Modular Call Summaries (`#4742` `CallSummaryV2`) -/

/-- Entry frame of a callee body invoked with evaluated arguments `argVals`. -/
abbrev calleeFrameV2026 (calleeBody : CapturedMir) (argVals : List Value) :
    StackFrame :=
  frameV2026 0 0 (initLocals calleeBody argVals)

/-- Saved caller frame constructed by `pushCalleeFrame` for a normal
returning `.call` terminator (`isDiverging := false`). -/
abbrev savedCallerV2026 (callerBody : CapturedMir) (callerFrame : StackFrame)
    (localsAfterArgs : List LocalSlot) (dst : Place) (targetBb : BasicBlockIdx)
    (protectors : List Nat) (unwind : UnwindAction := .continue_) :
    SavedCallerFrame :=
  { callerBody := callerBody
    frame := { callerFrame with locals := localsAfterArgs }
    destination := dst
    returnTarget := targetBb
    calleeProtectors := protectors
    returnUnwind := unwind
    isDiverging := false }

/-- Callee entry `MachineState` built directly from a `SavedCallerFrame`
`caller`, rest stack `restStack`, and caller memory `callerMem`. -/
abbrev calleeEntryFromSavedV2026 (calleeBody : CapturedMir)
    (argVals : List Value) (caller : SavedCallerFrame)
    (restStack : List SavedCallerFrame) (callerMem : Memory) : MachineState :=
  stateV2026 (calleeFrameV2026 calleeBody argVals)
    { callerMem with
      callStack := caller :: restStack
      activeCallee := some calleeBody }

/-- Definitional bridge: `pushCalleeFrame` equals `calleeEntryFromSavedV2026`
with `savedCallerV2026`. -/
theorem pushCalleeFrame_eq_calleeEntryFromSavedV2026 (s : MachineState)
    (callerBody : CapturedMir) (localsAfterArgs : List LocalSlot)
    (dst : Place) (targetBb : BasicBlockIdx) (calleeBody : CapturedMir)
    (argVals : List Value) (unwind : UnwindAction := .continue_) :
    pushCalleeFrame s callerBody localsAfterArgs dst targetBb calleeBody
        argVals unwind =
      calleeEntryFromSavedV2026 calleeBody argVals
        (savedCallerV2026 callerBody s.frame localsAfterArgs dst targetBb
          s.memory.activeProtectors unwind)
        s.memory.callStack s.memory :=
  rfl

/-- Phase 1 (`stepMirFn`): a returning `.call` terminator to a linked callee
pushes the callee entry frame (`pushCalleeFrame`). -/
theorem stepMirFn_call_ok {rootBody curBody calleeBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {func : Operand}
    {argOps : List Operand} {dst : Place} {targetBb : BasicBlockIdx}
    {unwind : UnwindAction} {target : ResolvedCallTarget}
    {localsAfterFunc localsAfterArgs : List LocalSlot} {argVals : List Value}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = none)
    (hEnd : Nat.beq s.frame.stmtIdx (length bb.statements) = true)
    (hTerm : bb.terminator.kind = .call func argOps dst (some targetBb) unwind)
    (hRes : resolveCallTarget s func (length argOps) curBody.localDecls
      curBody.layouts = .ok target localsAfterFunc)
    (hArgs : evalOperandsWithBodyCast localsAfterFunc argOps s.memory.borrows
      s.memory.globals curBody.layouts s.memory.callerLocals curBody.localDecls
      s.memory.callStack = .ok argVals localsAfterArgs)
    (hCallee : lookupCallee s.memory.callees curBody.layouts target.defPath
      target.typeArgs s.memory.traitImpls = some calleeBody)
    (hCompat : checkCalleeTargetCompatible target calleeBody (length argVals) =
      true) :
    stepMirFn rootBody s =
      MirStepNode.step
        (pushCalleeFrame s curBody localsAfterArgs dst targetBb calleeBody
          argVals unwind) := by
  rw [stepMirFn_term hCur hPhase hBB hStmt hEnd]
  unfold evalTerminator
  rw [hTerm]
  dsimp only [bodyLocalDeclsOf]
  rw [hRes]
  dsimp only
  rw [hArgs]
  dsimp only
  rw [hCallee]
  dsimp only
  rw [hCompat]

/-- Phase 1 (`v2026Step`): returning `.call` terminator pushes
`pushCalleeFrame`. -/
theorem v2026Step_call_ok {rootBody curBody calleeBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {func : Operand}
    {argOps : List Operand} {dst : Place} {targetBb : BasicBlockIdx}
    {unwind : UnwindAction} {target : ResolvedCallTarget}
    {localsAfterFunc localsAfterArgs : List LocalSlot} {argVals : List Value}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = none)
    (hEnd : Nat.beq s.frame.stmtIdx (length bb.statements) = true)
    (hTerm : bb.terminator.kind = .call func argOps dst (some targetBb) unwind)
    (hRes : resolveCallTarget s func (length argOps) curBody.localDecls
      curBody.layouts = .ok target localsAfterFunc)
    (hArgs : evalOperandsWithBodyCast localsAfterFunc argOps s.memory.borrows
      s.memory.globals curBody.layouts s.memory.callerLocals curBody.localDecls
      s.memory.callStack = .ok argVals localsAfterArgs)
    (hCallee : lookupCallee s.memory.callees curBody.layouts target.defPath
      target.typeArgs s.memory.traitImpls = some calleeBody)
    (hCompat : checkCalleeTargetCompatible target calleeBody (length argVals) =
      true) :
    v2026Step rootBody s =
      .step (pushCalleeFrame s curBody localsAfterArgs dst targetBb calleeBody
        argVals unwind) := by
  unfold v2026Step
  rw [stepMirFn_call_ok hCur hPhase hBB hStmt hEnd hTerm hRes hArgs hCallee
    hCompat]
  rfl

/-- Phase 3 (`stepMirFn`): a callee frame at `.return_` above
`caller :: restStack` pops the callee frame into `popCalleeFrameV2026` and
dispatches `writeReturnDestination` (leaving write failures as a `match`). -/
theorem stepMirFn_returnToCaller {rootBody calleeBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {retVal : Value}
    (hAct : s.memory.activeCallee = some calleeBody)
    (hPhase : isSupportedPhaseV2026 calleeBody.phase = true)
    (hBB : get? calleeBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = none)
    (hEnd : Nat.beq s.frame.stmtIdx (length bb.statements) = true)
    (hTerm : bb.terminator.kind = .return_)
    (hStack : s.memory.callStack = caller :: restStack)
    (hNonDiv : caller.isDiverging = false)
    (hRet : get? s.frame.locals 0 = some (.init retVal))
    (hProt : hasFrameDeallocProtectorConflict s.memory.borrows
      s.memory.activeProtectors (length (caller :: restStack))
      (length s.frame.locals) = false)
    (hInit : valueContainsUninit retVal = false) :
    stepMirFn rootBody s =
      match writeReturnDestination caller.frame.locals
          (popCalleeFrameV2026 s caller restStack) caller.destination retVal
          caller.callerBody.localDecls caller.callerBody.layouts with
      | .ok updatedCallerLocals mem' =>
        MirStepNode.step
          (stateV2026
            (headFrameV2026 caller.returnTarget updatedCallerLocals) mem')
      | .ub => MirStepNode.fail .ub
      | .unsupported => MirStepNode.unsupported := by
  have hCur : activeBodyV2026 rootBody s = calleeBody := by
    change s.memory.activeCallee.getD rootBody = calleeBody
    rw [hAct]
    rfl
  rw [stepMirFn_term hCur hPhase hBB hStmt hEnd]
  unfold evalTerminator
  rw [hTerm]
  dsimp only
  rw [hRet]
  dsimp only
  rw [hStack]
  dsimp only
  rw [hProt]
  dsimp only
  rw [hNonDiv]
  dsimp only
  rw [hInit]
  dsimp only [popCalleeFrameV2026, stateV2026, headFrameV2026]
  cases writeReturnDestination caller.frame.locals
      { s.memory with
        borrows := disableFrameBorrows s.memory.borrows
          (length (caller :: restStack)) (length s.frame.locals)
        callStack := restStack
        activeCallee := some caller.callerBody
        activeProtectors := restoreCallerProtectors caller }
      caller.destination retVal caller.callerBody.localDecls
      caller.callerBody.layouts with
  | ok _ _ => rfl
  | ub => rfl
  | unsupported => rfl

/-- Phase 3 (`v2026Step`): callee `.return_` with `writeReturnDestination`
left as a `match`. -/
theorem v2026Step_returnToCaller {rootBody calleeBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {retVal : Value}
    (hAct : s.memory.activeCallee = some calleeBody)
    (hPhase : isSupportedPhaseV2026 calleeBody.phase = true)
    (hBB : get? calleeBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = none)
    (hEnd : Nat.beq s.frame.stmtIdx (length bb.statements) = true)
    (hTerm : bb.terminator.kind = .return_)
    (hStack : s.memory.callStack = caller :: restStack)
    (hNonDiv : caller.isDiverging = false)
    (hRet : get? s.frame.locals 0 = some (.init retVal))
    (hProt : hasFrameDeallocProtectorConflict s.memory.borrows
      s.memory.activeProtectors (length (caller :: restStack))
      (length s.frame.locals) = false)
    (hInit : valueContainsUninit retVal = false) :
    v2026Step rootBody s =
      match writeReturnDestination caller.frame.locals
          (popCalleeFrameV2026 s caller restStack) caller.destination retVal
          caller.callerBody.localDecls caller.callerBody.layouts with
      | .ok updatedCallerLocals mem' =>
        .step (stateV2026
          (headFrameV2026 caller.returnTarget updatedCallerLocals) mem')
      | .ub => .fault (.fail .ub)
      | .unsupported => .fault (.fail .unsupported) := by
  unfold v2026Step
  rw [stepMirFn_returnToCaller hAct hPhase hBB hStmt hEnd hTerm hStack hNonDiv
    hRet hProt hInit]
  cases writeReturnDestination caller.frame.locals
      (popCalleeFrameV2026 s caller restStack) caller.destination retVal
      caller.callerBody.localDecls caller.callerBody.layouts with
  | ok _ _ => rfl
  | ub => rfl
  | unsupported => rfl

/-- Phase 3 (`stepMirFn`, successful return): callee `.return_` pops the frame,
writes `retVal` to `caller.destination`, and resumes `caller` at
`caller.returnTarget`. -/
theorem stepMirFn_returnToCaller_ok {rootBody calleeBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {retVal : Value}
    {updatedCallerLocals : List LocalSlot} {mem' : Memory}
    (hAct : s.memory.activeCallee = some calleeBody)
    (hPhase : isSupportedPhaseV2026 calleeBody.phase = true)
    (hBB : get? calleeBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = none)
    (hEnd : Nat.beq s.frame.stmtIdx (length bb.statements) = true)
    (hTerm : bb.terminator.kind = .return_)
    (hStack : s.memory.callStack = caller :: restStack)
    (hNonDiv : caller.isDiverging = false)
    (hRet : get? s.frame.locals 0 = some (.init retVal))
    (hProt : hasFrameDeallocProtectorConflict s.memory.borrows
      s.memory.activeProtectors (length (caller :: restStack))
      (length s.frame.locals) = false)
    (hInit : valueContainsUninit retVal = false)
    (hWrite : writeReturnDestination caller.frame.locals
      (popCalleeFrameV2026 s caller restStack) caller.destination retVal
      caller.callerBody.localDecls caller.callerBody.layouts =
      .ok updatedCallerLocals mem') :
    stepMirFn rootBody s =
      MirStepNode.step
        (stateV2026
          (headFrameV2026 caller.returnTarget updatedCallerLocals) mem') := by
  rw [stepMirFn_returnToCaller hAct hPhase hBB hStmt hEnd hTerm hStack hNonDiv
    hRet hProt hInit, hWrite]

/-- Phase 3 (`v2026Step`, successful return). -/
theorem v2026Step_returnToCaller_ok {rootBody calleeBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {retVal : Value}
    {updatedCallerLocals : List LocalSlot} {mem' : Memory}
    (hAct : s.memory.activeCallee = some calleeBody)
    (hPhase : isSupportedPhaseV2026 calleeBody.phase = true)
    (hBB : get? calleeBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = none)
    (hEnd : Nat.beq s.frame.stmtIdx (length bb.statements) = true)
    (hTerm : bb.terminator.kind = .return_)
    (hStack : s.memory.callStack = caller :: restStack)
    (hNonDiv : caller.isDiverging = false)
    (hRet : get? s.frame.locals 0 = some (.init retVal))
    (hProt : hasFrameDeallocProtectorConflict s.memory.borrows
      s.memory.activeProtectors (length (caller :: restStack))
      (length s.frame.locals) = false)
    (hInit : valueContainsUninit retVal = false)
    (hWrite : writeReturnDestination caller.frame.locals
      (popCalleeFrameV2026 s caller restStack) caller.destination retVal
      caller.callerBody.localDecls caller.callerBody.layouts =
      .ok updatedCallerLocals mem') :
    v2026Step rootBody s =
      .step (stateV2026
        (headFrameV2026 caller.returnTarget updatedCallerLocals) mem') := by
  rw [v2026Step_returnToCaller hAct hPhase hBB hStmt hEnd hTerm hStack hNonDiv
    hRet hProt hInit, hWrite]

/-! ### Callee Return Checkpoints & Summaries (`CalleeReturnsV2026`, `CallSummaryV2026`) -/

/-- Checkpoint immediately before `calleeBody` executes `.return_` into
`caller :: restStack`: `_0` holds initialized `retVal`, teardown protector
checks pass, and `R retVal (popCalleeFrameV2026 s caller restStack)` holds. -/
def CalleeReturnsV2026 (calleeBody : CapturedMir) (caller : SavedCallerFrame)
    (restStack : List SavedCallerFrame) (R : Value → Memory → Prop)
    (s : MachineState) : Prop :=
  ∃ (bb : BasicBlockData) (retVal : Value),
    s.memory.activeCallee = some calleeBody ∧
    isSupportedPhaseV2026 calleeBody.phase = true ∧
    s.memory.callStack = caller :: restStack ∧
    caller.isDiverging = false ∧
    get? calleeBody.basicBlocks s.frame.blockIdx = some bb ∧
    get? bb.statements s.frame.stmtIdx = none ∧
    Nat.beq s.frame.stmtIdx (length bb.statements) = true ∧
    bb.terminator.kind = .return_ ∧
    get? s.frame.locals 0 = some (.init retVal) ∧
    hasFrameDeallocProtectorConflict s.memory.borrows
      s.memory.activeProtectors (length (caller :: restStack))
      (length s.frame.locals) = false ∧
    valueContainsUninit retVal = false ∧
    R retVal (popCalleeFrameV2026 s caller restStack)

theorem CalleeReturnsV2026.mono {calleeBody : CapturedMir}
    {caller : SavedCallerFrame} {restStack : List SavedCallerFrame}
    {R₁ R₂ : Value → Memory → Prop}
    (hImp : ∀ r m, R₁ r m → R₂ r m) {s : MachineState}
    (h : CalleeReturnsV2026 calleeBody caller restStack R₁ s) :
    CalleeReturnsV2026 calleeBody caller restStack R₂ s :=
  let ⟨bb, r, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hR⟩ := h
  ⟨bb, r, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hImp r _ hR⟩

/-- Modular total-correctness callee summary: from any callee entry state
matching precondition `P args callerMem` above any non-diverging saved caller
`caller` and stack `restStack`, `calleeBody` reaches `CalleeReturnsV2026` with
post-relation `Q args callerMem` (unless it terminates early with `onDone` or
faults with `onFault`). -/
def CallSummaryV2026 (rootBody calleeBody : CapturedMir)
    (P : List Value → Memory → Prop)
    (Q : List Value → Memory → Value → Memory → Prop)
    (onDone : MirOutcome → Prop) (onFault : V2026StepFault → Prop) : Prop :=
  ∀ (args : List Value) (callerMem : Memory) (caller : SavedCallerFrame)
    (restStack : List SavedCallerFrame),
    P args callerMem →
    caller.isDiverging = false →
    callerMem.callStack = restStack →
    ∃ f, wpUntilV2026 rootBody
      (CalleeReturnsV2026 calleeBody caller restStack (Q args callerMem))
      onDone onFault f
      (calleeEntryFromSavedV2026 calleeBody args caller restStack callerMem)

/-- Explicit step-bounded variant of `CallSummaryV2026` (`steps args mem`
steps before the callee's `.return_`), enabling zero-loss step-bound transfer
into `SymTreeV2026.SymDepCalleeContract`. -/
def CallSummaryBoundedV2026 (rootBody calleeBody : CapturedMir)
    (P : List Value → Memory → Prop)
    (Q : List Value → Memory → Value → Memory → Prop)
    (onDone : MirOutcome → Prop) (onFault : V2026StepFault → Prop)
    (steps : List Value → Memory → Nat) : Prop :=
  ∀ (args : List Value) (callerMem : Memory) (caller : SavedCallerFrame)
    (restStack : List SavedCallerFrame),
    P args callerMem →
    caller.isDiverging = false →
    callerMem.callStack = restStack →
    wpUntilV2026 rootBody
      (CalleeReturnsV2026 calleeBody caller restStack (Q args callerMem))
      onDone onFault (steps args callerMem)
      (calleeEntryFromSavedV2026 calleeBody args caller restStack callerMem)

theorem CallSummaryBoundedV2026.to_summary {rootBody calleeBody : CapturedMir}
    {P : List Value → Memory → Prop}
    {Q : List Value → Memory → Value → Memory → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop}
    {steps : List Value → Memory → Nat}
    (h : CallSummaryBoundedV2026 rootBody calleeBody P Q onDone onFault steps) :
    CallSummaryV2026 rootBody calleeBody P Q onDone onFault :=
  fun args mem caller rest hP hDiv hStk =>
    ⟨steps args mem, h args mem caller rest hP hDiv hStk⟩

theorem CallSummaryV2026.mono {rootBody calleeBody : CapturedMir}
    {P₁ P₂ : List Value → Memory → Prop}
    {Q₁ Q₂ : List Value → Memory → Value → Memory → Prop}
    {onDone₁ onDone₂ : MirOutcome → Prop}
    {onFault₁ onFault₂ : V2026StepFault → Prop}
    (hP : ∀ args m, P₂ args m → P₁ args m)
    (hQ : ∀ args m r m', P₂ args m → Q₁ args m r m' → Q₂ args m r m')
    (hDone : ∀ o, onDone₁ o → onDone₂ o)
    (hFault : ∀ k, onFault₁ k → onFault₂ k)
    (h : CallSummaryV2026 rootBody calleeBody P₁ Q₁ onDone₁ onFault₁) :
    CallSummaryV2026 rootBody calleeBody P₂ Q₂ onDone₂ onFault₂ := by
  intro args m caller rest hP2 hDiv hStk
  obtain ⟨f, hf⟩ := h args m caller rest (hP args m hP2) hDiv hStk
  exact ⟨f, wpUntilV2026_mono
    (fun _ hs => hs.mono (fun r m' hq => hQ args m r m' hP2 hq))
    hDone hFault hf⟩

/-! ### Three-Phase Compositional Call Rules -/

/-- Post-pop caller-frame metadata invariant guaranteed on
`memD = popCalleeFrameV2026 sRet caller restStack` across every returning call:
`callStack`, `activeCallee`, and `activeProtectors` are restored to `caller`. -/
def PoppedCallerMemV2026 (caller : SavedCallerFrame)
    (restStack : List SavedCallerFrame) (memD : Memory) : Prop :=
  memD.callStack = restStack ∧
    memD.activeCallee = some caller.callerBody ∧
    memD.activeProtectors = restoreCallerProtectors caller

theorem poppedCallerMemV2026_popCalleeFrame (sRet : MachineState)
    (caller : SavedCallerFrame) (restStack : List SavedCallerFrame) :
    PoppedCallerMemV2026 caller restStack
      (popCalleeFrameV2026 sRet caller restStack) :=
  ⟨rfl, rfl, rfl⟩

/-- Three-phase call composition: combines Phase 1 (`hCall` pushing the callee
entry frame), Phase 2 (`hSum` reaching `CalleeReturnsV2026`), and Phase 3
(`hCont` writing `retVal` to `caller.destination` and running the caller
continuation from `caller.returnTarget`, with `PoppedCallerMemV2026` supplied
for free). -/
theorem wpUntilV2026_call {rootBody calleeBody : CapturedMir}
    {s : MachineState} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {callerMem : Memory}
    {argVals : List Value} {R : Value → Memory → Prop}
    {stop : MachineState → Prop} {onDone : MirOutcome → Prop}
    {onFault : V2026StepFault → Prop}
    (hCall : v2026Step rootBody s =
      .step (calleeEntryFromSavedV2026 calleeBody argVals caller restStack
        callerMem))
    (hSum : ∃ f, wpUntilV2026 rootBody
      (CalleeReturnsV2026 calleeBody caller restStack R) onDone onFault f
      (calleeEntryFromSavedV2026 calleeBody argVals caller restStack callerMem))
    (hCont : ∀ retVal memD,
      R retVal memD →
      PoppedCallerMemV2026 caller restStack memD →
      ∃ locals2 mem2,
        writeReturnDestination caller.frame.locals memD caller.destination
          retVal caller.callerBody.localDecls caller.callerBody.layouts =
          .ok locals2 mem2 ∧
        ∃ f, wpUntilV2026 rootBody stop onDone onFault f
          (stateV2026 (headFrameV2026 caller.returnTarget locals2) mem2)) :
    ∃ F, wpUntilV2026 rootBody stop onDone onFault F s := by
  have ⟨F, hF⟩ := wpUntilV2026_bind_exists (stop := stop) hSum (fun sRet hs => by
    obtain ⟨bb, retVal, hAct, hPh, hStk, hDiv, hBB, hSt, hEnd, hTerm, hRet,
      hProt, hInit, hR⟩ := hs
    obtain ⟨locals2, mem2, hWrite, f, hf⟩ :=
      hCont retVal _ hR (poppedCallerMemV2026_popCalleeFrame sRet caller restStack)
    exact ⟨f + 1, wpUntilV2026_step_eq
      (v2026Step_returnToCaller_ok hAct hPh hBB hSt hEnd hTerm hStk hDiv hRet
        hProt hInit hWrite) hf⟩)
  exact ⟨F + 1, wpUntilV2026_step_eq hCall hF⟩

/-- Three-phase call composition directly from a `CallSummaryV2026`. -/
theorem wpUntilV2026_call_of_summary {rootBody calleeBody : CapturedMir}
    {s : MachineState} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {callerMem : Memory}
    {argVals : List Value} {P : List Value → Memory → Prop}
    {Q : List Value → Memory → Value → Memory → Prop}
    {stop : MachineState → Prop} {onDone : MirOutcome → Prop}
    {onFault : V2026StepFault → Prop}
    (hSummary : CallSummaryV2026 rootBody calleeBody P Q onDone onFault)
    (hPre : P argVals callerMem)
    (hNonDiv : caller.isDiverging = false)
    (hStk : callerMem.callStack = restStack)
    (hCall : v2026Step rootBody s =
      .step (calleeEntryFromSavedV2026 calleeBody argVals caller restStack
        callerMem))
    (hCont : ∀ retVal memD,
      Q argVals callerMem retVal memD →
      PoppedCallerMemV2026 caller restStack memD →
      ∃ locals2 mem2,
        writeReturnDestination caller.frame.locals memD caller.destination
          retVal caller.callerBody.localDecls caller.callerBody.layouts =
          .ok locals2 mem2 ∧
        ∃ f, wpUntilV2026 rootBody stop onDone onFault f
          (stateV2026 (headFrameV2026 caller.returnTarget locals2) mem2)) :
    ∃ F, wpUntilV2026 rootBody stop onDone onFault F s :=
  wpUntilV2026_call hCall
    (hSummary argVals callerMem caller restStack hPre hNonDiv hStk) hCont

/-- Framed three-phase call composition (`wpUntilV2026_call_framed`):
specializes `wpUntilV2026_call` to an unprojected live caller local destination
`dst = ⟨lid, []⟩` and a callee summary satisfying writable-allocation framing
`FramedMemV2026 W callerMem memD`. Guarantees to the caller continuation that:
- `FramedMemV2026 W callerMem mem2` holds (every untouched global allocation
  outside `W` is preserved verbatim),
- `ReturnMemV2026 W caller restStack lid callerMem mem2` holds (caller stack,
  active callee, restored protectors, and disjoint caller borrows are isolated),
- destination local `lid` holds `.init retVal` (`seqGet?_set?_eq`), and
- every sibling local `j ≠ lid` is unchanged (`seqGet?_set?_ne`). -/
theorem wpUntilV2026_call_framed {rootBody calleeBody : CapturedMir}
    {s : MachineState} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {callerMem : Memory}
    {argVals : List Value} {lid : Local} {oldSlot : LocalSlot}
    {W : AllocId → Prop} {R : Value → Memory → Prop}
    {stop : MachineState → Prop} {onDone : MirOutcome → Prop}
    {onFault : V2026StepFault → Prop}
    (hCall : v2026Step rootBody s =
      .step (calleeEntryFromSavedV2026 calleeBody argVals caller restStack
        callerMem))
    (hDst : caller.destination = { local_ := lid, projection := [] })
    (hDstSlot : get? caller.frame.locals lid = some oldSlot)
    (hDstLive : oldSlot ≠ .dead)
    (hSum : ∃ f, wpUntilV2026 rootBody
      (CalleeReturnsV2026 calleeBody caller restStack R) onDone onFault f
      (calleeEntryFromSavedV2026 calleeBody argVals caller restStack callerMem))
    (hFramed : ∀ retVal memD, R retVal memD →
      FramedMemV2026 W callerMem memD ∧
      hasProtectedWriteConflict memD.borrows (restoreCallerProtectors caller)
        lid .none .nil 0 0 (length restStack) = false)
    (hCont : ∀ retVal memBefore memD locals2 mem2,
      R retVal memD →
      mem2 = { memD with
        borrows := invalidateConflictingBorrows memD.borrows lid .none
          (length restStack) } →
      FramedMemV2026 W callerMem mem2 →
      ReturnMemV2026 caller restStack retVal memBefore mem2 locals2 →
      set? caller.frame.locals lid (.init retVal) = some locals2 →
      get? locals2 lid = some (.init retVal) →
      (∀ j, j ≠ lid → get? locals2 j = get? caller.frame.locals j) →
      ∃ f, wpUntilV2026 rootBody stop onDone onFault f
        (stateV2026 (headFrameV2026 caller.returnTarget locals2) mem2)) :
    ∃ F, wpUntilV2026 rootBody stop onDone onFault F s := by
  have ⟨F, hF⟩ := wpUntilV2026_bind_exists (stop := stop) hSum (fun sRet hs => by
    obtain ⟨bb, retVal, hAct, hPh, hStk, hDiv, hBB, hSt, hEnd, hTerm, hRet,
      hProt, hInit, hR⟩ := hs
    obtain ⟨hFrD, hNoConf⟩ := hFramed retVal _ hR
    obtain ⟨locals2, hSet⟩ := seqSet?_some_of_get? (.init retVal) hDstSlot
    have hCur : activeBodyV2026 rootBody sRet = calleeBody := by
      change sRet.memory.activeCallee.getD rootBody = calleeBody
      rw [hAct]
      rfl
    have hDstProj : caller.destination.projection = [] := by rw [hDst]
    have hDstLoc : caller.destination.local_ = lid := by rw [hDst]
    have hDstSlot' : get? caller.frame.locals caller.destination.local_ =
        some oldSlot := by
      rw [hDstLoc]; exact hDstSlot
    have hNoConf' :
        hasProtectedWriteConflict
          (popCalleeFrameV2026 sRet caller restStack).borrows
          (restoreCallerProtectors caller) caller.destination.local_ .none
          .nil 0 0 (length restStack) = false := by
      rw [hDstLoc]; exact hNoConf
    have hSet' : set? caller.frame.locals caller.destination.local_
        (.init retVal) = some locals2 := by
      rw [hDstLoc]; exact hSet
    have ⟨hStepRet, hRetMem⟩ := v2026Step_return_caller_local_ok
      (rootBody := rootBody) hCur hPh hBB hSt hEnd hTerm hStk hDiv hRet
      hProt hInit hDstProj hDstSlot' hDstLive hNoConf' hSet'
    let popMem := popCalleeFrameV2026 sRet caller restStack
    let mem2 : Memory :=
      { popMem with
        borrows := invalidateConflictingBorrows popMem.borrows
          caller.destination.local_ .none (length restStack) }
    have hMem2Eq :
        mem2 = { popMem with
          borrows := invalidateConflictingBorrows popMem.borrows lid .none
            (length restStack) } := by
      dsimp only [mem2]; rw [hDstLoc]
    have hFr2 : FramedMemV2026 W callerMem mem2 :=
      hFrD.trans (FramedMemV2026.of_borrows_update W popMem _)
    have hGetEq : get? locals2 lid = some (.init retVal) :=
      seqGet?_set?_eq hSet
    have hGetNe : ∀ j, j ≠ lid → get? locals2 j = get? caller.frame.locals j :=
      fun j hNe => seqGet?_set?_ne hSet hNe
    obtain ⟨f, hf⟩ :=
      hCont retVal sRet.memory popMem locals2 mem2 hR hMem2Eq hFr2 hRetMem
        hSet hGetEq hGetNe
    exact ⟨f + 1, wpUntilV2026_step_eq hStepRet hf⟩)
  exact ⟨F + 1, wpUntilV2026_step_eq hCall hF⟩

/-! ### `&mut`-Argument-Aware Call Summaries (`[adv Ep2-B2]`)

In `V2026_06_01`, caller locals live in the saved caller frames of
`Memory.callStack` (and root referents in `Memory.callerLocals`), NOT in
allocations: a callee writing through a `&mut` argument commits the updated
slot list into `callStack[idx]` via `commitForeignFrameLocals`. Hence
`CalleeReturnsV2026 calleeBody caller restStack R`, which pins
`callStack = caller :: restStack` to the call-time saved frame, can NEVER be
reached by a callee that writes through a `&mut` argument into a caller local
(proven on a real MIR callee by the test
`callSummary_mut_arg_callee_refutes_pinned_checkpoint`). The `#4742`
reference instead frames such writes with `FramedV2 (mutArgAllocV2 ..)`. The
faithful `V2026_06_01` analogue is a writable caller-LOCAL set `WL`
(`SavedFrameFramedV2026`) over a checkpoint exposing the CURRENT saved caller
frame (`CalleeReturnsMutV2026`). -/

/-- `&mut`-aware callee return checkpoint: like `CalleeReturnsV2026`, but the
relation `R caller' rest' retVal memD` receives the CURRENT saved caller frame
`caller'` and rest stack `rest'`, which the callee may have mutated through
`&mut` arguments. -/
def CalleeReturnsMutV2026 (calleeBody : CapturedMir)
    (R : SavedCallerFrame → List SavedCallerFrame → Value → Memory → Prop)
    (s : MachineState) : Prop :=
  ∃ (bb : BasicBlockData) (retVal : Value) (caller' : SavedCallerFrame)
    (rest' : List SavedCallerFrame),
    s.memory.activeCallee = some calleeBody ∧
    isSupportedPhaseV2026 calleeBody.phase = true ∧
    s.memory.callStack = caller' :: rest' ∧
    caller'.isDiverging = false ∧
    get? calleeBody.basicBlocks s.frame.blockIdx = some bb ∧
    get? bb.statements s.frame.stmtIdx = none ∧
    Nat.beq s.frame.stmtIdx (length bb.statements) = true ∧
    bb.terminator.kind = .return_ ∧
    get? s.frame.locals 0 = some (.init retVal) ∧
    hasFrameDeallocProtectorConflict s.memory.borrows
      s.memory.activeProtectors (length (caller' :: rest'))
      (length s.frame.locals) = false ∧
    valueContainsUninit retVal = false ∧
    R caller' rest' retVal (popCalleeFrameV2026 s caller' rest')

/-- Every pinned checkpoint is a `&mut`-aware checkpoint. -/
theorem CalleeReturnsV2026.to_mut {calleeBody : CapturedMir}
    {caller : SavedCallerFrame} {restStack : List SavedCallerFrame}
    {R : Value → Memory → Prop} {s : MachineState}
    (h : CalleeReturnsV2026 calleeBody caller restStack R s) :
    CalleeReturnsMutV2026 calleeBody
      (fun c' r' v m => c' = caller ∧ r' = restStack ∧ R v m) s :=
  let ⟨bb, r, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hR⟩ := h
  ⟨bb, r, caller, restStack, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    rfl, rfl, hR⟩

/-- Writable caller-LOCAL framing (the `V2026_06_01` analogue of the
reference `FramedV2 (mutArgAllocV2 ..)`): `caller'` differs from `caller` at
most in the slots of `frame.locals` named by `WL` (same body, destination,
return target, protectors, unwind action, statement position, and locals
length). -/
def SavedFrameFramedV2026 (WL : Local → Prop)
    (caller caller' : SavedCallerFrame) : Prop :=
  caller' = { caller with frame := { caller.frame with locals := caller'.frame.locals } } ∧
    length caller'.frame.locals = length caller.frame.locals ∧
    ∀ j, ¬ WL j → get? caller'.frame.locals j = get? caller.frame.locals j

theorem SavedFrameFramedV2026.refl (WL : Local → Prop)
    (caller : SavedCallerFrame) : SavedFrameFramedV2026 WL caller caller :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

theorem SavedFrameFramedV2026.weaken {WL₁ WL₂ : Local → Prop}
    {caller caller' : SavedCallerFrame} (hSub : ∀ j, WL₁ j → WL₂ j)
    (h : SavedFrameFramedV2026 WL₁ caller caller') :
    SavedFrameFramedV2026 WL₂ caller caller' :=
  ⟨h.1, h.2.1, fun j hj => h.2.2 j (fun h1 => hj (hSub j h1))⟩

theorem SavedFrameFramedV2026.trans {WL : Local → Prop}
    {c₁ c₂ c₃ : SavedCallerFrame}
    (h12 : SavedFrameFramedV2026 WL c₁ c₂)
    (h23 : SavedFrameFramedV2026 WL c₂ c₃) :
    SavedFrameFramedV2026 WL c₁ c₃ := by
  refine ⟨?_, h23.2.1.trans h12.2.1, fun j hj => (h23.2.2 j hj).trans (h12.2.2 j hj)⟩
  have hEq : c₃ = { c₂ with frame := { c₂.frame with locals := c₃.frame.locals } } := h23.1
  rw [hEq, h12.1]

/-- Updating a single slot `loc ∈ WL` of `caller.frame.locals` via `set?`
satisfies `SavedFrameFramedV2026 WL` (`[adv Ep2-A2]`). -/
theorem SavedFrameFramedV2026.of_set? {WL : Local → Prop}
    {caller : SavedCallerFrame} {loc : Local} {slot : LocalSlot}
    {locals' : List LocalSlot}
    (hSet : set? caller.frame.locals loc slot = some locals')
    (hWL : WL loc) :
    SavedFrameFramedV2026 WL caller
      { caller with frame := { caller.frame with locals := locals' } } :=
  ⟨rfl, seqLength_set? hSet,
   fun _ hj => seqGet?_set?_ne hSet (fun hEq => hj (hEq ▸ hWL))⟩

/-- `&mut`-aware modular callee summary: `P args caller callerMem` may depend
on the saved caller frame (e.g. where the `&mut` arguments point), and
`Q args caller callerMem caller' rest' retVal memD` relates the call-time
caller frame to the CURRENT one at the callee's `.return_`. -/
def CallSummaryMutV2026 (rootBody calleeBody : CapturedMir)
    (P : List Value → SavedCallerFrame → Memory → Prop)
    (Q : List Value → SavedCallerFrame → Memory →
      SavedCallerFrame → List SavedCallerFrame → Value → Memory → Prop)
    (onDone : MirOutcome → Prop) (onFault : V2026StepFault → Prop) : Prop :=
  ∀ (args : List Value) (callerMem : Memory) (caller : SavedCallerFrame)
    (restStack : List SavedCallerFrame),
    P args caller callerMem →
    caller.isDiverging = false →
    callerMem.callStack = restStack →
    ∃ f, wpUntilV2026 rootBody
      (CalleeReturnsMutV2026 calleeBody (Q args caller callerMem))
      onDone onFault f
      (calleeEntryFromSavedV2026 calleeBody args caller restStack callerMem)

/-- Explicit-fuel `&mut`-aware modular callee summary (`[adv Ep2-A2]`). -/
def CallSummaryMutBoundedV2026 (rootBody calleeBody : CapturedMir)
    (P : List Value → SavedCallerFrame → Memory → Prop)
    (Q : List Value → SavedCallerFrame → Memory →
      SavedCallerFrame → List SavedCallerFrame → Value → Memory → Prop)
    (onDone : MirOutcome → Prop) (onFault : V2026StepFault → Prop)
    (fuelFn : List Value → SavedCallerFrame → Memory → Nat) : Prop :=
  ∀ (args : List Value) (callerMem : Memory) (caller : SavedCallerFrame)
    (restStack : List SavedCallerFrame),
    P args caller callerMem →
    caller.isDiverging = false →
    callerMem.callStack = restStack →
    wpUntilV2026 rootBody
      (CalleeReturnsMutV2026 calleeBody (Q args caller callerMem))
      onDone onFault (fuelFn args caller callerMem)
      (calleeEntryFromSavedV2026 calleeBody args caller restStack callerMem)

theorem CallSummaryMutBoundedV2026.to_summary {rootBody calleeBody : CapturedMir}
    {P : List Value → SavedCallerFrame → Memory → Prop}
    {Q : List Value → SavedCallerFrame → Memory →
      SavedCallerFrame → List SavedCallerFrame → Value → Memory → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop}
    {fuelFn : List Value → SavedCallerFrame → Memory → Nat}
    (h : CallSummaryMutBoundedV2026 rootBody calleeBody P Q onDone onFault fuelFn) :
    CallSummaryMutV2026 rootBody calleeBody P Q onDone onFault :=
  fun args m caller rest hP hDiv hStk =>
    ⟨fuelFn args caller m, h args m caller rest hP hDiv hStk⟩

theorem CallSummaryMutV2026.mono {rootBody calleeBody : CapturedMir}
    {P : List Value → SavedCallerFrame → Memory → Prop}
    {Q₁ Q₂ : List Value → SavedCallerFrame → Memory →
      SavedCallerFrame → List SavedCallerFrame → Value → Memory → Prop}
    {onDone₁ onDone₂ : MirOutcome → Prop}
    {onFault₁ onFault₂ : V2026StepFault → Prop}
    (h : CallSummaryMutV2026 rootBody calleeBody P Q₁ onDone₁ onFault₁)
    (hQ : ∀ args c m c' r' v m', Q₁ args c m c' r' v m' → Q₂ args c m c' r' v m')
    (hD : ∀ o, onDone₁ o → onDone₂ o)
    (hF : ∀ e, onFault₁ e → onFault₂ e) :
    CallSummaryMutV2026 rootBody calleeBody P Q₂ onDone₂ onFault₂ := by
  intro args m caller rest hP hDiv hStk
  obtain ⟨f, hf⟩ := h args m caller rest hP hDiv hStk
  refine ⟨f, wpUntilV2026_mono (fun _ hs => ?_) hD hF hf⟩
  obtain ⟨bb, rv, c', r', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hR⟩ := hs
  exact ⟨bb, rv, c', r', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    hQ args caller m c' r' rv _ hR⟩

/-- Every pinned `CallSummaryV2026` is a `&mut`-aware summary that leaves the
caller frame and stack untouched. -/
theorem CallSummaryV2026.to_mut {rootBody calleeBody : CapturedMir}
    {P : List Value → Memory → Prop}
    {Q : List Value → Memory → Value → Memory → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop}
    (h : CallSummaryV2026 rootBody calleeBody P Q onDone onFault) :
    CallSummaryMutV2026 rootBody calleeBody (fun a _ m => P a m)
      (fun a c m c' r' v m' => c' = c ∧ r' = m.callStack ∧ Q a m v m')
      onDone onFault := by
  intro args m caller rest hP hDiv hStk
  obtain ⟨f, hf⟩ := h args m caller rest hP hDiv hStk
  subst hStk
  exact ⟨f, wpUntilV2026_mono (fun _ hs => hs.to_mut) (fun _ h => h)
    (fun _ h => h) hf⟩

/-- Three-phase `&mut`-aware call composition: Phase 3 writes `retVal` into
the CURRENT saved caller frame `caller'` exposed by the checkpoint. -/
theorem wpUntilV2026_call_mut {rootBody calleeBody : CapturedMir}
    {s : MachineState} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {callerMem : Memory}
    {argVals : List Value}
    {R : SavedCallerFrame → List SavedCallerFrame → Value → Memory → Prop}
    {stop : MachineState → Prop} {onDone : MirOutcome → Prop}
    {onFault : V2026StepFault → Prop}
    (hCall : v2026Step rootBody s =
      .step (calleeEntryFromSavedV2026 calleeBody argVals caller restStack
        callerMem))
    (hSum : ∃ f, wpUntilV2026 rootBody (CalleeReturnsMutV2026 calleeBody R)
      onDone onFault f
      (calleeEntryFromSavedV2026 calleeBody argVals caller restStack callerMem))
    (hCont : ∀ caller' rest' retVal memD,
      R caller' rest' retVal memD →
      PoppedCallerMemV2026 caller' rest' memD →
      ∃ locals2 mem2,
        writeReturnDestination caller'.frame.locals memD caller'.destination
          retVal caller'.callerBody.localDecls caller'.callerBody.layouts =
          .ok locals2 mem2 ∧
        ∃ f, wpUntilV2026 rootBody stop onDone onFault f
          (stateV2026 (headFrameV2026 caller'.returnTarget locals2) mem2)) :
    ∃ F, wpUntilV2026 rootBody stop onDone onFault F s := by
  have ⟨F, hF⟩ := wpUntilV2026_bind_exists (stop := stop) hSum (fun sRet hs => by
    obtain ⟨bb, retVal, c', r', hAct, hPh, hStk, hDiv, hBB, hSt, hEnd, hTerm,
      hRet, hProt, hInit, hR⟩ := hs
    obtain ⟨locals2, mem2, hWrite, f, hf⟩ :=
      hCont c' r' retVal _ hR (poppedCallerMemV2026_popCalleeFrame sRet c' r')
    exact ⟨f + 1, wpUntilV2026_step_eq
      (v2026Step_returnToCaller_ok hAct hPh hBB hSt hEnd hTerm hStk hDiv hRet
        hProt hInit hWrite) hf⟩)
  exact ⟨F + 1, wpUntilV2026_step_eq hCall hF⟩

/-- Three-phase `&mut`-aware call composition from a `CallSummaryMutV2026`. -/
theorem wpUntilV2026_call_of_summaryMut {rootBody calleeBody : CapturedMir}
    {s : MachineState} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {callerMem : Memory}
    {argVals : List Value} {P : List Value → SavedCallerFrame → Memory → Prop}
    {Q : List Value → SavedCallerFrame → Memory →
      SavedCallerFrame → List SavedCallerFrame → Value → Memory → Prop}
    {stop : MachineState → Prop} {onDone : MirOutcome → Prop}
    {onFault : V2026StepFault → Prop}
    (hSummary : CallSummaryMutV2026 rootBody calleeBody P Q onDone onFault)
    (hPre : P argVals caller callerMem)
    (hNonDiv : caller.isDiverging = false)
    (hStk : callerMem.callStack = restStack)
    (hCall : v2026Step rootBody s =
      .step (calleeEntryFromSavedV2026 calleeBody argVals caller restStack
        callerMem))
    (hCont : ∀ caller' rest' retVal memD,
      Q argVals caller callerMem caller' rest' retVal memD →
      PoppedCallerMemV2026 caller' rest' memD →
      ∃ locals2 mem2,
        writeReturnDestination caller'.frame.locals memD caller'.destination
          retVal caller'.callerBody.localDecls caller'.callerBody.layouts =
          .ok locals2 mem2 ∧
        ∃ f, wpUntilV2026 rootBody stop onDone onFault f
          (stateV2026 (headFrameV2026 caller'.returnTarget locals2) mem2)) :
    ∃ F, wpUntilV2026 rootBody stop onDone onFault F s :=
  wpUntilV2026_call_mut hCall
    (hSummary argVals callerMem caller restStack hPre hNonDiv hStk) hCont

/-- **Framed `&mut`-aware call composition** (`wpUntilV2026_call_mut_framed`):
for an unprojected live destination `lid` outside the writable caller-local
set `WL`, the continuation learns that `lid` holds `retVal`, every caller
local outside `WL ∪ {lid}` is EXACTLY its call-time value, every `WL` local
holds the callee-written value of the current frame `caller'`, the return
target is the call-time one, and untouched allocations outside `W` are
preserved (`FramedMemV2026`). -/
theorem wpUntilV2026_call_mut_framed {rootBody calleeBody : CapturedMir}
    {s : MachineState} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {callerMem : Memory}
    {argVals : List Value} {lid : Local} {oldSlot : LocalSlot}
    {W : AllocId → Prop} {WL : Local → Prop}
    {R : SavedCallerFrame → List SavedCallerFrame → Value → Memory → Prop}
    {stop : MachineState → Prop} {onDone : MirOutcome → Prop}
    {onFault : V2026StepFault → Prop}
    (hCall : v2026Step rootBody s =
      .step (calleeEntryFromSavedV2026 calleeBody argVals caller restStack
        callerMem))
    (hDst : caller.destination = { local_ := lid, projection := [] })
    (hDstSlot : get? caller.frame.locals lid = some oldSlot)
    (hDstLive : oldSlot ≠ .dead)
    (hDstNotWL : ¬ WL lid)
    (hSum : ∃ f, wpUntilV2026 rootBody (CalleeReturnsMutV2026 calleeBody R)
      onDone onFault f
      (calleeEntryFromSavedV2026 calleeBody argVals caller restStack callerMem))
    (hFramed : ∀ c' r' retVal memD, R c' r' retVal memD →
      r' = restStack ∧ SavedFrameFramedV2026 WL caller c' ∧
      FramedMemV2026 W callerMem memD ∧
      hasProtectedWriteConflict memD.borrows (restoreCallerProtectors caller)
        lid .none .nil 0 0 (length restStack) = false)
    (hCont : ∀ c' retVal memBefore memD locals2 mem2,
      R c' restStack retVal memD →
      SavedFrameFramedV2026 WL caller c' →
      mem2 = { memD with
        borrows := invalidateConflictingBorrows memD.borrows lid .none
          (length restStack) } →
      FramedMemV2026 W callerMem mem2 →
      ReturnMemV2026 c' restStack retVal memBefore mem2 locals2 →
      PoppedCallerMemV2026 caller restStack mem2 →
      set? c'.frame.locals lid (.init retVal) = some locals2 →
      get? locals2 lid = some (.init retVal) →
      (∀ j, j ≠ lid → get? locals2 j = get? c'.frame.locals j) →
      (∀ j, j ≠ lid → ¬ WL j → get? locals2 j = get? caller.frame.locals j) →
      ∃ f, wpUntilV2026 rootBody stop onDone onFault f
        (stateV2026 (headFrameV2026 caller.returnTarget locals2) mem2)) :
    ∃ F, wpUntilV2026 rootBody stop onDone onFault F s := by
  have ⟨F, hF⟩ := wpUntilV2026_bind_exists (stop := stop) hSum (fun sRet hs => by
    obtain ⟨bb, retVal, c', r', hAct, hPh, hStk, hDiv, hBB, hSt, hEnd, hTerm,
      hRet, hProt, hInit, hR⟩ := hs
    obtain ⟨hr', hSF, hFrD, hNoConf⟩ := hFramed c' r' retVal _ hR
    subst r'
    have hDstC : c'.destination = caller.destination := by
      have h := congrArg SavedCallerFrame.destination hSF.1; exact h
    have hRT : c'.returnTarget = caller.returnTarget := by
      have h := congrArg SavedCallerFrame.returnTarget hSF.1; exact h
    have hBodyC : c'.callerBody = caller.callerBody := by
      have h := congrArg SavedCallerFrame.callerBody hSF.1; exact h
    have hRP : restoreCallerProtectors c' = restoreCallerProtectors caller := by
      rw [hSF.1]; rfl
    have hSlotC : get? c'.frame.locals lid = some oldSlot := by
      rw [hSF.2.2 lid hDstNotWL]; exact hDstSlot
    obtain ⟨locals2, hSet⟩ := seqSet?_some_of_get? (.init retVal) hSlotC
    have hCur : activeBodyV2026 rootBody sRet = calleeBody := by
      change sRet.memory.activeCallee.getD rootBody = calleeBody
      rw [hAct]
      rfl
    have hDstProj : c'.destination.projection = [] := by rw [hDstC, hDst]
    have hDstLoc : c'.destination.local_ = lid := by rw [hDstC, hDst]
    have hDstSlot' : get? c'.frame.locals c'.destination.local_ = some oldSlot := by
      rw [hDstLoc]; exact hSlotC
    have hNoConf' :
        hasProtectedWriteConflict
          (popCalleeFrameV2026 sRet c' restStack).borrows
          (restoreCallerProtectors c') c'.destination.local_ .none
          .nil 0 0 (length restStack) = false := by
      rw [hDstLoc, hRP]; exact hNoConf
    have hSet' : set? c'.frame.locals c'.destination.local_ (.init retVal) =
        some locals2 := by
      rw [hDstLoc]; exact hSet
    have ⟨hStepRet, hRetMem⟩ := v2026Step_return_caller_local_ok
      (rootBody := rootBody) hCur hPh hBB hSt hEnd hTerm hStk hDiv hRet
      hProt hInit hDstProj hDstSlot' hDstLive hNoConf' hSet'
    let popMem := popCalleeFrameV2026 sRet c' restStack
    let mem2 : Memory :=
      { popMem with
        borrows := invalidateConflictingBorrows popMem.borrows
          c'.destination.local_ .none (length restStack) }
    have hMem2Eq :
        mem2 = { popMem with
          borrows := invalidateConflictingBorrows popMem.borrows lid .none
            (length restStack) } := by
      dsimp only [mem2]; rw [hDstLoc]
    have hFr2 : FramedMemV2026 W callerMem mem2 :=
      hFrD.trans (FramedMemV2026.of_borrows_update W popMem _)
    have hPop2 : PoppedCallerMemV2026 caller restStack mem2 :=
      ⟨hRetMem.stackRestored,
       hRetMem.activeRestored.trans (congrArg some hBodyC),
       hRetMem.protectorsRestored.trans hRP⟩
    have hGetEq : get? locals2 lid = some (.init retVal) := seqGet?_set?_eq hSet
    have hGetNe : ∀ j, j ≠ lid → get? locals2 j = get? c'.frame.locals j :=
      fun j hNe => seqGet?_set?_ne hSet hNe
    have hGetFr : ∀ j, j ≠ lid → ¬ WL j →
        get? locals2 j = get? caller.frame.locals j :=
      fun j hNe hNW => (hGetNe j hNe).trans (hSF.2.2 j hNW)
    obtain ⟨f, hf⟩ :=
      hCont c' retVal sRet.memory popMem locals2 mem2 hR hSF hMem2Eq hFr2
        hRetMem hPop2 hSet hGetEq hGetNe hGetFr
    rw [← hRT] at hf
    exact ⟨f + 1, wpUntilV2026_step_eq hStepRet hf⟩)
  exact ⟨F + 1, wpUntilV2026_step_eq hCall hF⟩

/-! ### Whole-Stack `&mut` Framing for Deeper Caller Frames (`[adv Ep2-B4]`)

`SavedFrameFramedV2026` frames only the IMMEDIATE caller, and
`wpUntilV2026_call_mut_framed` demands `rest' = restStack`. But a callee can
write through a `&mut` that was passed down from a GRANDPARENT (the pointer's
borrow has `targetFrameDepth < length restStack`), which `V2026_06_01`
commits into a deeper saved frame of `rest'`. `StackFramedV2026 WS` frames
the whole rest stack by depth, and `wpUntilV2026_call_mut_stack_framed`
composes such calls. -/

/-- Whole-stack writable-local framing: `rest'` has exactly the shape of
`rest`, and the saved frame at depth `d` (the length of the stack below it,
matching `BorrowEntry.targetFrameDepth`) differs from the original only in the
locals named by `WS d` (`@List.rec` + exhaustive matches: zero `._unsafe_rec`,
zero `_sparseCasesOn`). -/
def StackFramedV2026 (WS : Nat → Local → Prop) (rest : List SavedCallerFrame) :
    List SavedCallerFrame → Prop :=
  @List.rec SavedCallerFrame (fun _ => List SavedCallerFrame → Prop)
    (fun rest' =>
      match rest' with
      | [] => True
      | _ :: _ => False)
    (fun c cs ih rest' =>
      match rest' with
      | [] => False
      | c' :: cs' => SavedFrameFramedV2026 (WS (length cs)) c c' ∧ ih cs')
    rest

theorem StackFramedV2026.refl (WS : Nat → Local → Prop) :
    ∀ rest : List SavedCallerFrame, StackFramedV2026 WS rest rest
  | [] => trivial
  | c :: cs => ⟨SavedFrameFramedV2026.refl _ c, StackFramedV2026.refl WS cs⟩

theorem StackFramedV2026.length_eq {WS : Nat → Local → Prop} :
    ∀ {rest rest' : List SavedCallerFrame},
      StackFramedV2026 WS rest rest' → length rest' = length rest
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: _, _ :: _, h => congrArg (· + 1) (StackFramedV2026.length_eq h.2)

/-- With an empty writable set, whole-stack framing is stack equality. -/
theorem StackFramedV2026.eq_of_empty {WS : Nat → Local → Prop}
    (hNone : ∀ d j, ¬ WS d j) :
    ∀ {rest rest' : List SavedCallerFrame},
      StackFramedV2026 WS rest rest' → rest' = rest
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | c :: _, c' :: _, h => by
    have hLoc : c'.frame.locals = c.frame.locals :=
      seqGet?_ext (fun j => h.1.2.2 j (hNone _ j))
    have hc : c' = c := by
      rw [h.1.1, hLoc]
    rw [hc, StackFramedV2026.eq_of_empty hNone h.2]

theorem StackFramedV2026.weaken {WS₁ WS₂ : Nat → Local → Prop}
    (hSub : ∀ d j, WS₁ d j → WS₂ d j) :
    ∀ {rest rest' : List SavedCallerFrame},
      StackFramedV2026 WS₁ rest rest' → StackFramedV2026 WS₂ rest rest'
  | [], [], _ => trivial
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: cs, _ :: _, h =>
    ⟨h.1.weaken (hSub (length cs)), StackFramedV2026.weaken hSub h.2⟩

theorem StackFramedV2026.trans {WS : Nat → Local → Prop} :
    ∀ {r₁ r₂ r₃ : List SavedCallerFrame},
      StackFramedV2026 WS r₁ r₂ → StackFramedV2026 WS r₂ r₃ →
      StackFramedV2026 WS r₁ r₃
  | [], r₂, r₃, h12, h23 => by
    cases r₂ with
    | cons _ _ => exact False.elim h12
    | nil =>
      cases r₃ with
      | cons _ _ => exact False.elim h23
      | nil => exact trivial
  | _ :: cs₁, r₂, r₃, h12, h23 => by
    cases r₂ with
    | nil => exact False.elim h12
    | cons _ cs₂ =>
      cases r₃ with
      | nil => exact False.elim h23
      | cons _ _ =>
        have hLen : length cs₂ = length cs₁ := StackFramedV2026.length_eq h12.2
        exact ⟨h12.1.trans (hLen ▸ h23.1), StackFramedV2026.trans h12.2 h23.2⟩

/-- **Whole-stack framed `&mut`-aware call composition**: like
`wpUntilV2026_call_mut_framed`, but the callee may ALSO write caller locals
of deeper frames (named by `WS depth`) through `&mut` pointers passed down
from grandparents; the continuation runs over the CURRENT rest stack `rest'`
with `StackFramedV2026 WS restStack rest'` (every deeper local outside `WS` is
exactly its call-time value). -/
theorem wpUntilV2026_call_mut_stack_framed {rootBody calleeBody : CapturedMir}
    {s : MachineState} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {callerMem : Memory}
    {argVals : List Value} {lid : Local} {oldSlot : LocalSlot}
    {W : AllocId → Prop} {WL : Local → Prop} {WS : Nat → Local → Prop}
    {R : SavedCallerFrame → List SavedCallerFrame → Value → Memory → Prop}
    {stop : MachineState → Prop} {onDone : MirOutcome → Prop}
    {onFault : V2026StepFault → Prop}
    (hCall : v2026Step rootBody s =
      .step (calleeEntryFromSavedV2026 calleeBody argVals caller restStack
        callerMem))
    (hDst : caller.destination = { local_ := lid, projection := [] })
    (hDstSlot : get? caller.frame.locals lid = some oldSlot)
    (hDstLive : oldSlot ≠ .dead)
    (hDstNotWL : ¬ WL lid)
    (hSum : ∃ f, wpUntilV2026 rootBody (CalleeReturnsMutV2026 calleeBody R)
      onDone onFault f
      (calleeEntryFromSavedV2026 calleeBody argVals caller restStack callerMem))
    (hFramed : ∀ c' r' retVal memD, R c' r' retVal memD →
      StackFramedV2026 WS restStack r' ∧ SavedFrameFramedV2026 WL caller c' ∧
      FramedMemV2026 W callerMem memD ∧
      hasProtectedWriteConflict memD.borrows (restoreCallerProtectors caller)
        lid .none .nil 0 0 (length restStack) = false)
    (hCont : ∀ c' r' retVal memBefore memD locals2 mem2,
      R c' r' retVal memD →
      StackFramedV2026 WS restStack r' →
      SavedFrameFramedV2026 WL caller c' →
      mem2 = { memD with
        borrows := invalidateConflictingBorrows memD.borrows lid .none
          (length restStack) } →
      FramedMemV2026 W callerMem mem2 →
      ReturnMemV2026 c' r' retVal memBefore mem2 locals2 →
      mem2.callStack = r' →
      set? c'.frame.locals lid (.init retVal) = some locals2 →
      get? locals2 lid = some (.init retVal) →
      (∀ j, j ≠ lid → get? locals2 j = get? c'.frame.locals j) →
      (∀ j, j ≠ lid → ¬ WL j → get? locals2 j = get? caller.frame.locals j) →
      ∃ f, wpUntilV2026 rootBody stop onDone onFault f
        (stateV2026 (headFrameV2026 caller.returnTarget locals2) mem2)) :
    ∃ F, wpUntilV2026 rootBody stop onDone onFault F s := by
  have ⟨F, hF⟩ := wpUntilV2026_bind_exists (stop := stop) hSum (fun sRet hs => by
    obtain ⟨bb, retVal, c', r', hAct, hPh, hStk, hDiv, hBB, hSt, hEnd, hTerm,
      hRet, hProt, hInit, hR⟩ := hs
    obtain ⟨hStkF, hSF, hFrD, hNoConf⟩ := hFramed c' r' retVal _ hR
    have hLenR : length r' = length restStack := hStkF.length_eq
    have hDstC : c'.destination = caller.destination := by
      have h := congrArg SavedCallerFrame.destination hSF.1; exact h
    have hRT : c'.returnTarget = caller.returnTarget := by
      have h := congrArg SavedCallerFrame.returnTarget hSF.1; exact h
    have hRP : restoreCallerProtectors c' = restoreCallerProtectors caller := by
      rw [hSF.1]; rfl
    have hSlotC : get? c'.frame.locals lid = some oldSlot := by
      rw [hSF.2.2 lid hDstNotWL]; exact hDstSlot
    obtain ⟨locals2, hSet⟩ := seqSet?_some_of_get? (.init retVal) hSlotC
    have hCur : activeBodyV2026 rootBody sRet = calleeBody := by
      change sRet.memory.activeCallee.getD rootBody = calleeBody
      rw [hAct]
      rfl
    have hDstProj : c'.destination.projection = [] := by rw [hDstC, hDst]
    have hDstLoc : c'.destination.local_ = lid := by rw [hDstC, hDst]
    have hDstSlot' : get? c'.frame.locals c'.destination.local_ = some oldSlot := by
      rw [hDstLoc]; exact hSlotC
    have hNoConf' :
        hasProtectedWriteConflict
          (popCalleeFrameV2026 sRet c' r').borrows
          (restoreCallerProtectors c') c'.destination.local_ .none
          .nil 0 0 (length r') = false := by
      rw [hDstLoc, hRP, hLenR]; exact hNoConf
    have hSet' : set? c'.frame.locals c'.destination.local_ (.init retVal) =
        some locals2 := by
      rw [hDstLoc]; exact hSet
    have ⟨hStepRet, hRetMem⟩ := v2026Step_return_caller_local_ok
      (rootBody := rootBody) hCur hPh hBB hSt hEnd hTerm hStk hDiv hRet
      hProt hInit hDstProj hDstSlot' hDstLive hNoConf' hSet'
    let popMem := popCalleeFrameV2026 sRet c' r'
    let mem2 : Memory :=
      { popMem with
        borrows := invalidateConflictingBorrows popMem.borrows
          c'.destination.local_ .none (length r') }
    have hMem2Eq :
        mem2 = { popMem with
          borrows := invalidateConflictingBorrows popMem.borrows lid .none
            (length restStack) } := by
      dsimp only [mem2]; rw [hDstLoc, hLenR]
    have hFr2 : FramedMemV2026 W callerMem mem2 :=
      hFrD.trans (FramedMemV2026.of_borrows_update W popMem _)
    have hGetEq : get? locals2 lid = some (.init retVal) := seqGet?_set?_eq hSet
    have hGetNe : ∀ j, j ≠ lid → get? locals2 j = get? c'.frame.locals j :=
      fun j hNe => seqGet?_set?_ne hSet hNe
    have hGetFr : ∀ j, j ≠ lid → ¬ WL j →
        get? locals2 j = get? caller.frame.locals j :=
      fun j hNe hNW => (hGetNe j hNe).trans (hSF.2.2 j hNW)
    obtain ⟨f, hf⟩ :=
      hCont c' r' retVal sRet.memory popMem locals2 mem2 hR hStkF hSF hMem2Eq hFr2
        hRetMem hRetMem.stackRestored hSet hGetEq hGetNe hGetFr
    rw [← hRT] at hf
    exact ⟨f + 1, wpUntilV2026_step_eq hStepRet hf⟩)
  exact ⟨F + 1, wpUntilV2026_step_eq hCall hF⟩

/-- Whole-stack framed `&mut`-aware call composition directly from a reusable
`CallSummaryMutV2026`, also supplying `PoppedCallerMemV2026 caller r' mem2`
(`[adv Ep2-A4]`). -/
theorem wpUntilV2026_call_of_summaryMut_stack_framed
    {rootBody calleeBody : CapturedMir} {s : MachineState}
    {caller : SavedCallerFrame} {restStack : List SavedCallerFrame}
    {callerMem : Memory} {argVals : List Value} {lid : Local}
    {oldSlot : LocalSlot} {W : AllocId → Prop} {WL : Local → Prop}
    {WS : Nat → Local → Prop}
    {P : List Value → SavedCallerFrame → Memory → Prop}
    {Q : List Value → SavedCallerFrame → Memory →
      SavedCallerFrame → List SavedCallerFrame → Value → Memory → Prop}
    {stop : MachineState → Prop} {onDone : MirOutcome → Prop}
    {onFault : V2026StepFault → Prop}
    (hSummary : CallSummaryMutV2026 rootBody calleeBody P Q onDone onFault)
    (hPre : P argVals caller callerMem)
    (hNonDiv : caller.isDiverging = false)
    (hStk : callerMem.callStack = restStack)
    (hCall : v2026Step rootBody s =
      .step (calleeEntryFromSavedV2026 calleeBody argVals caller restStack
        callerMem))
    (hDst : caller.destination = { local_ := lid, projection := [] })
    (hDstSlot : get? caller.frame.locals lid = some oldSlot)
    (hDstLive : oldSlot ≠ .dead)
    (hDstNotWL : ¬ WL lid)
    (hFramed : ∀ c' r' retVal memD, Q argVals caller callerMem c' r' retVal memD →
      StackFramedV2026 WS restStack r' ∧ SavedFrameFramedV2026 WL caller c' ∧
      FramedMemV2026 W callerMem memD ∧
      hasProtectedWriteConflict memD.borrows (restoreCallerProtectors caller)
        lid .none .nil 0 0 (length restStack) = false)
    (hCont : ∀ c' r' retVal memBefore memD locals2 mem2,
      Q argVals caller callerMem c' r' retVal memD →
      StackFramedV2026 WS restStack r' →
      SavedFrameFramedV2026 WL caller c' →
      mem2 = { memD with
        borrows := invalidateConflictingBorrows memD.borrows lid .none
          (length restStack) } →
      FramedMemV2026 W callerMem mem2 →
      ReturnMemV2026 c' r' retVal memBefore mem2 locals2 →
      PoppedCallerMemV2026 caller r' mem2 →
      set? c'.frame.locals lid (.init retVal) = some locals2 →
      get? locals2 lid = some (.init retVal) →
      (∀ j, j ≠ lid → get? locals2 j = get? c'.frame.locals j) →
      (∀ j, j ≠ lid → ¬ WL j → get? locals2 j = get? caller.frame.locals j) →
      ∃ f, wpUntilV2026 rootBody stop onDone onFault f
        (stateV2026 (headFrameV2026 caller.returnTarget locals2) mem2)) :
    ∃ F, wpUntilV2026 rootBody stop onDone onFault F s :=
  wpUntilV2026_call_mut_stack_framed hCall hDst hDstSlot hDstLive hDstNotWL
    (hSummary argVals callerMem caller restStack hPre hNonDiv hStk) hFramed
    (fun c' r' retVal memBefore memD locals2 mem2 hQ hStkF hSF hMem2 hFr2 hRetMem
        _ hSet hGetEq hGetNe hGetFr =>
      have hBodyC : c'.callerBody = caller.callerBody := by
        have h := congrArg SavedCallerFrame.callerBody hSF.1; exact h
      have hRP : restoreCallerProtectors c' = restoreCallerProtectors caller := by
        rw [hSF.1]; rfl
      have hPop2 : PoppedCallerMemV2026 caller r' mem2 :=
        ⟨hRetMem.stackRestored,
         hRetMem.activeRestored.trans (congrArg some hBodyC),
         hRetMem.protectorsRestored.trans hRP⟩
      hCont c' r' retVal memBefore memD locals2 mem2 hQ hStkF hSF hMem2 hFr2
        hRetMem hPop2 hSet hGetEq hGetNe hGetFr)

/-- Framed `&mut`-aware call composition directly from a reusable
`CallSummaryMutV2026` (`[adv Ep2-A2]`). -/
theorem wpUntilV2026_call_of_summaryMut_framed {rootBody calleeBody : CapturedMir}
    {s : MachineState} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {callerMem : Memory}
    {argVals : List Value} {lid : Local} {oldSlot : LocalSlot}
    {W : AllocId → Prop} {WL : Local → Prop}
    {P : List Value → SavedCallerFrame → Memory → Prop}
    {Q : List Value → SavedCallerFrame → Memory →
      SavedCallerFrame → List SavedCallerFrame → Value → Memory → Prop}
    {stop : MachineState → Prop} {onDone : MirOutcome → Prop}
    {onFault : V2026StepFault → Prop}
    (hSummary : CallSummaryMutV2026 rootBody calleeBody P Q onDone onFault)
    (hPre : P argVals caller callerMem)
    (hNonDiv : caller.isDiverging = false)
    (hStk : callerMem.callStack = restStack)
    (hCall : v2026Step rootBody s =
      .step (calleeEntryFromSavedV2026 calleeBody argVals caller restStack
        callerMem))
    (hDst : caller.destination = { local_ := lid, projection := [] })
    (hDstSlot : get? caller.frame.locals lid = some oldSlot)
    (hDstLive : oldSlot ≠ .dead)
    (hDstNotWL : ¬ WL lid)
    (hFramed : ∀ c' r' retVal memD, Q argVals caller callerMem c' r' retVal memD →
      r' = restStack ∧ SavedFrameFramedV2026 WL caller c' ∧
      FramedMemV2026 W callerMem memD ∧
      hasProtectedWriteConflict memD.borrows (restoreCallerProtectors caller)
        lid .none .nil 0 0 (length restStack) = false)
    (hCont : ∀ c' retVal memBefore memD locals2 mem2,
      Q argVals caller callerMem c' restStack retVal memD →
      SavedFrameFramedV2026 WL caller c' →
      mem2 = { memD with
        borrows := invalidateConflictingBorrows memD.borrows lid .none
          (length restStack) } →
      FramedMemV2026 W callerMem mem2 →
      ReturnMemV2026 c' restStack retVal memBefore mem2 locals2 →
      PoppedCallerMemV2026 caller restStack mem2 →
      set? c'.frame.locals lid (.init retVal) = some locals2 →
      get? locals2 lid = some (.init retVal) →
      (∀ j, j ≠ lid → get? locals2 j = get? c'.frame.locals j) →
      (∀ j, j ≠ lid → ¬ WL j → get? locals2 j = get? caller.frame.locals j) →
      ∃ f, wpUntilV2026 rootBody stop onDone onFault f
        (stateV2026 (headFrameV2026 caller.returnTarget locals2) mem2)) :
    ∃ F, wpUntilV2026 rootBody stop onDone onFault F s :=
  wpUntilV2026_call_mut_framed hCall hDst hDstSlot hDstLive hDstNotWL
    (hSummary argVals callerMem caller restStack hPre hNonDiv hStk)
    hFramed hCont

/-- **Framed call composition for a projected field destination**
(`caller.destination = ⟨lid, [.field fIdx fTy]⟩`, `[adv Ep2-A2]`): discharges
Phase 3 via `v2026Step_return_caller_proj_field_ok`, handing `hCont` the
unguarded `ReturnMemFieldV2026` contract (exact updated field, sibling-field
preservation, sibling-local preservation, global framing, and disjoint caller
borrow preservation). -/
theorem wpUntilV2026_call_framed_field {rootBody calleeBody : CapturedMir}
    {s : MachineState} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {callerMem : Memory}
    {argVals : List Value} {lid : Local} {vIdx : VariantIdx}
    {oldFields : List Value} {fIdx : FieldIdx} {fTy : Ty}
    {oldFieldVal : Value} {W : AllocId → Prop}
    {R : Value → Memory → Prop} {stop : MachineState → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop}
    (hCall : v2026Step rootBody s =
      .step (calleeEntryFromSavedV2026 calleeBody argVals caller restStack
        callerMem))
    (hDst : caller.destination = { local_ := lid, projection := [.field fIdx fTy] })
    (hNoUnion :
      placeTouchesUnion caller.callerBody.localDecls caller.callerBody.layouts
        { local_ := lid, projection := [.field fIdx fTy] } = false)
    (hAgg : get? caller.frame.locals lid = some (.init (.aggregate vIdx oldFields)))
    (hOldField : get? oldFields fIdx = some oldFieldVal)
    (hSum : ∃ f, wpUntilV2026 rootBody
      (CalleeReturnsV2026 calleeBody caller restStack R) onDone onFault f
      (calleeEntryFromSavedV2026 calleeBody argVals caller restStack callerMem))
    (hFramed : ∀ retVal memD, R retVal memD →
      FramedMemV2026 W callerMem memD ∧
      hasProtectedWriteConflict memD.borrows (restoreCallerProtectors caller)
        lid .none [.field fIdx fTy] 0 0 (length restStack) = false)
    (hCont : ∀ retVal memBefore memD newFields locals2 mem2,
      R retVal memD →
      mem2 = { memD with
        borrows := invalidateConflictingBorrowsAtProj memD.borrows lid .none
          [.field fIdx fTy] 0 0 (length restStack) } →
      FramedMemV2026 W callerMem mem2 →
      ReturnMemFieldV2026 caller restStack vIdx oldFields newFields fIdx fTy
        retVal memBefore mem2 locals2 →
      PoppedCallerMemV2026 caller restStack mem2 →
      set? oldFields fIdx retVal = some newFields →
      set? caller.frame.locals lid (.init (.aggregate vIdx newFields)) =
        some locals2 →
      ∃ f, wpUntilV2026 rootBody stop onDone onFault f
        (stateV2026 (headFrameV2026 caller.returnTarget locals2) mem2)) :
    ∃ F, wpUntilV2026 rootBody stop onDone onFault F s := by
  have ⟨F, hF⟩ := wpUntilV2026_bind_exists (stop := stop) hSum (fun sRet hs => by
    obtain ⟨bb, retVal, hAct, hPh, hStk, hDiv, hBB, hSt, hEnd, hTerm, hRet,
      hProt, hInit, hR⟩ := hs
    obtain ⟨hFrD, hNoConf⟩ := hFramed retVal _ hR
    obtain ⟨newFields, hSetF⟩ := seqSet?_some_of_get? retVal hOldField
    obtain ⟨locals2, hSetL⟩ :=
      seqSet?_some_of_get? (.init (.aggregate vIdx newFields)) hAgg
    have hCur : activeBodyV2026 rootBody sRet = calleeBody := by
      change sRet.memory.activeCallee.getD rootBody = calleeBody
      rw [hAct]
      rfl
    have hDstProj : caller.destination.projection = [.field fIdx fTy] := by
      rw [hDst]
    have hDstLoc : caller.destination.local_ = lid := by rw [hDst]
    have hNoUnion' :
        placeTouchesUnion caller.callerBody.localDecls caller.callerBody.layouts
          { local_ := caller.destination.local_,
            projection := [.field fIdx fTy] } = false := by
      rw [hDstLoc]; exact hNoUnion
    have hAgg' :
        get? caller.frame.locals caller.destination.local_ =
          some (.init (.aggregate vIdx oldFields)) := by
      rw [hDstLoc]; exact hAgg
    have hNoConf' :
        hasProtectedWriteConflict
          (popCalleeFrameV2026 sRet caller restStack).borrows
          (restoreCallerProtectors caller) caller.destination.local_ .none
          [.field fIdx fTy] 0 0 (length restStack) = false := by
      rw [hDstLoc]; exact hNoConf
    have hSetL' :
        set? caller.frame.locals caller.destination.local_
            (.init (.aggregate vIdx newFields)) = some locals2 := by
      rw [hDstLoc]; exact hSetL
    have ⟨hStepRet, hRetField⟩ := v2026Step_return_caller_proj_field_ok
      (rootBody := rootBody) hCur hPh hBB hSt hEnd hTerm hStk hDiv hRet
      hProt hInit hDstProj hNoUnion' hNoConf' hAgg' hOldField hSetF hSetL'
    let popMem := popCalleeFrameV2026 sRet caller restStack
    let mem2 : Memory :=
      { popMem with
        borrows := invalidateConflictingBorrowsAtProj popMem.borrows
          caller.destination.local_ .none [.field fIdx fTy] 0 0
          (length restStack) }
    have hMem2Eq :
        mem2 = { popMem with
          borrows := invalidateConflictingBorrowsAtProj popMem.borrows lid .none
            [.field fIdx fTy] 0 0 (length restStack) } := by
      dsimp only [mem2]; rw [hDstLoc]
    have hFr2 : FramedMemV2026 W callerMem mem2 :=
      hFrD.trans (FramedMemV2026.of_borrows_update W popMem _)
    have hPop2 : PoppedCallerMemV2026 caller restStack mem2 :=
      ⟨hRetField.stackRestored, hRetField.activeRestored,
       hRetField.protectorsRestored⟩
    obtain ⟨f, hf⟩ :=
      hCont retVal sRet.memory popMem newFields locals2 mem2 hR hMem2Eq hFr2
        hRetField hPop2 hSetF hSetL
    exact ⟨f + 1, wpUntilV2026_step_eq hStepRet hf⟩)
  exact ⟨F + 1, wpUntilV2026_step_eq hCall hF⟩

/-! ### Bridges Between `CallSummaryV2026` and `SymTreeV2026` Callee Contracts -/

/-- Use a `SymTreeV2026.SymDepCalleeContract` directly inside a `wpUntilV2026`
caller proof (combining Phase 1 `hCall` with `SymCallExec` into the caller
continuation). -/
theorem wpUntilV2026_call_of_symDepCalleeContract {cfg : SymConfig}
    {base : Memory} {calleeBody : CapturedMir} {args : List SymVal}
    {semPre : SymEnv → Prop} {ret : SymVal} {steps : SymEnv → Nat}
    {env : SymEnv} {caller : SymSaved} {rest : List SymSaved}
    {cont : SymProg} {s : MachineState} {stop : MachineState → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop} {fCont : Nat}
    (hContract : SymDepCalleeContract cfg base calleeBody args semPre ret steps)
    (hPre : semPre env)
    (hInto : symReturnInto ret caller rest = .step cont [])
    (hCall : v2026Step cfg.body s =
      .step ((symCalleeEntry calleeBody args (caller :: rest)).toMachineStateOver
        base env))
    (hCont : wpUntilV2026 cfg.body stop onDone onFault fCont
      (cont.toMachineStateOver base env)) :
    wpUntilV2026 cfg.body stop onDone onFault (1 + (steps env + fCont)) s := by
  obtain ⟨j, hj, hSteps⟩ := hContract env caller rest cont hPre hInto
  have hAfterCall :
      wpUntilV2026 cfg.body stop onDone onFault (steps env + fCont)
        ((symCalleeEntry calleeBody args (caller :: rest)).toMachineStateOver
          base env) :=
    wpUntilV2026_fuel_mono (Nat.add_le_add_right hj fCont)
      (wpUntilV2026_of_stepsTo hSteps hCont)
  exact wpUntilV2026_fuel_cast (Nat.add_comm (steps env + fCont) 1)
    (wpUntilV2026_step_eq hCall hAfterCall)

/-- Use a `SymTreeV2026.SymCalleeContract` directly inside a `wpUntilV2026`
caller proof. -/
theorem wpUntilV2026_call_of_symCalleeContract {cfg : SymConfig}
    {base : Memory} {calleeBody : CapturedMir} {args : List SymVal}
    {pre : List SymCond} {ret : SymVal} {steps : Nat} {env : SymEnv}
    {caller : SymSaved} {rest : List SymSaved} {cont : SymProg}
    {s : MachineState} {stop : MachineState → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop} {fCont : Nat}
    (hContract : SymCalleeContract cfg base calleeBody args pre ret steps)
    (hPre : condsHold env pre)
    (hInto : symReturnInto ret caller rest = .step cont [])
    (hCall : v2026Step cfg.body s =
      .step ((symCalleeEntry calleeBody args (caller :: rest)).toMachineStateOver
        base env))
    (hCont : wpUntilV2026 cfg.body stop onDone onFault fCont
      (cont.toMachineStateOver base env)) :
    wpUntilV2026 cfg.body stop onDone onFault (1 + (steps + fCont)) s :=
  wpUntilV2026_call_of_symDepCalleeContract hContract.to_depContract hPre hInto
    hCall hCont

private theorem stepsTo_of_wpReach {body : CapturedMir}
    {target : MachineState} :
    ∀ {fuel : Nat} {s : MachineState},
      wpReachV2026 body (fun st => st = target) fuel s →
      ∃ j, j ≤ fuel ∧ StepsToV2026 body j s target
  | 0, s, h => by
    have hEq : s = target := h
    subst hEq
    exact ⟨0, Nat.le_refl 0, .refl s⟩
  | fuel + 1, s, h => by
    unfold wpReachV2026 at h
    rw [wpUntilV2026_succ_iff] at h
    cases h with
    | inl hEq =>
      subst hEq
      exact ⟨0, Nat.zero_le (fuel + 1), .refl s⟩
    | inr hSt =>
      cases hEv : v2026Step body s with
      | step s' =>
        rw [hEv] at hSt
        obtain ⟨j, hj, hRest⟩ := stepsTo_of_wpReach (fuel := fuel) hSt
        exact ⟨j + 1, Nat.succ_le_succ hj, .step hEv hRest⟩
      | done _ => rw [hEv] at hSt; exact False.elim hSt
      | fault _ => rw [hEv] at hSt; exact False.elim hSt

private theorem symCalleeEntry_toMachineStateOver_eq (base : Memory)
    (env : SymEnv) (calleeBody : CapturedMir) (args : List SymVal)
    (caller : SymSaved) (rest : List SymSaved) :
    (symCalleeEntry calleeBody args (caller :: rest)).toMachineStateOver base
        env =
      calleeEntryFromSavedV2026 calleeBody (symValsEval env args)
        (caller.eval env) (symStackEval env rest)
        { base with callStack := symStackEval env rest } := by
  unfold symCalleeEntry SymProg.toMachineStateOver SymProg.toMemoryOver
    SymFrame.eval calleeEntryFromSavedV2026 calleeFrameV2026 stateV2026
    frameV2026 initLocals
  dsimp only [symStackEval, List.map]
  rw [symSlotsEval_symInitLocalsAux env 0 calleeBody.localDecls args]

private theorem writeReturnDestination_of_symReturnInto {base : Memory}
    {env : SymEnv} {ret : SymVal} {caller : SymSaved} {rest : List SymSaved}
    {cont : SymProg} (hBor : base.borrows = [])
    (hInto : symReturnInto ret caller rest = .step cont []) :
    let callerM : Memory :=
      { base with
        callStack := symStackEval env rest
        activeCallee := some caller.callerBody
        activeProtectors := restoreCallerProtectors (caller.eval env) }
    writeReturnDestination (caller.eval env).frame.locals callerM
      (caller.eval env).destination (ret.eval env)
      (caller.eval env).callerBody.localDecls
      (caller.eval env).callerBody.layouts =
      .ok (symSlotsEval env cont.frame.locals) callerM ∧
    cont.toMachineStateOver base env =
      stateV2026
        (headFrameV2026 (caller.eval env).returnTarget
          (symSlotsEval env cont.frame.locals))
        { callerM with activeProtectors := base.activeProtectors } := by
  unfold symReturnInto at hInto
  cases hProj : caller.destination.projection with
  | cons _ _ => rw [hProj] at hInto; cases hInto
  | nil =>
    rw [hProj] at hInto
    dsimp only at hInto
    cases hGet : symGet? caller.frame.locals caller.destination.local_ with
    | none => rw [hGet] at hInto; cases hInto
    | some sl =>
      rw [hGet] at hInto
      dsimp only at hInto
      cases hDead : symSlotIsDead sl with
      | true => rw [hDead] at hInto; cases hInto
      | false =>
        rw [hDead] at hInto
        dsimp only at hInto
        rw [symSet?_eq] at hInto
        cases hSet : set? caller.frame.locals caller.destination.local_
            (.init ret) with
        | none => rw [hSet] at hInto; cases hInto
        | some locals' =>
          rw [hSet] at hInto
          injection hInto with hContEq _
          subst hContEq
          have hLive : sl.eval env ≠ .dead := by
            cases sl with
            | dead => cases hDead
            | uninit => intro h; cases h
            | init _ => intro h; cases h
          have hGetEval :
              get? (symSlotsEval env caller.frame.locals)
                caller.destination.local_ = some (sl.eval env) := by
            rw [get?_symSlotsEval, ← symGet?_eq, hGet]
            rfl
          have hSetEval :
              set? (symSlotsEval env caller.frame.locals)
                caller.destination.local_ (.init (ret.eval env)) =
                some (symSlotsEval env locals') := by
            change set? (symSlotsEval env caller.frame.locals)
              caller.destination.local_ (SymSlot.eval env (.init ret)) = _
            rw [set?_symSlotsEval, hSet]
            rfl
          have hDstEq : (caller.eval env).destination =
              { local_ := caller.destination.local_, projection := [] } := by
            unfold SymSaved.eval
            cases hD : caller.destination with
            | mk loc pr =>
              rw [hD] at hProj
              dsimp only at hProj
              subst hProj
              rfl
          have hNoConf :
              hasProtectedWriteConflict base.borrows
                (restoreCallerProtectors (caller.eval env))
                caller.destination.local_ .none .nil 0 0
                (length (symStackEval env rest)) = false := by
            rw [hBor]; rfl
          have hInvEq :
              invalidateConflictingBorrows base.borrows
                caller.destination.local_ .none
                (length (symStackEval env rest)) = base.borrows := by
            rw [hBor]; rfl
          have hWrite :
              writeReturnDestination (caller.eval env).frame.locals
                { base with
                  callStack := symStackEval env rest
                  activeCallee := some caller.callerBody
                  activeProtectors := restoreCallerProtectors (caller.eval env) }
                (caller.eval env).destination (ret.eval env)
                (caller.eval env).callerBody.localDecls
                (caller.eval env).callerBody.layouts =
                .ok (symSlotsEval env locals')
                  { base with
                    callStack := symStackEval env rest
                    activeCallee := some caller.callerBody
                    activeProtectors :=
                      restoreCallerProtectors (caller.eval env) } := by
            rw [hDstEq]
            have h := writeReturnDestination_local_ok
              (callerLocals := (caller.eval env).frame.locals)
              (mem := { base with
                callStack := symStackEval env rest
                activeCallee := some caller.callerBody
                activeProtectors := restoreCallerProtectors (caller.eval env) })
              (lid := caller.destination.local_) (retVal := ret.eval env)
              (slot := sl.eval env) (locals' := symSlotsEval env locals')
              (decls := (caller.eval env).callerBody.localDecls)
              (layouts := (caller.eval env).callerBody.layouts)
              hGetEval hLive hNoConf hSetEval
            dsimp only at h
            rw [hInvEq] at h
            exact h
          refine ⟨hWrite, ?_⟩
          rfl

/-- Reverse bridge: lift a bounded pure-memory `CallSummaryBoundedV2026`
directly into a stack-generic `SymTreeV2026.SymDepCalleeContract`, so callees
verified via `CallSummaryV2026` + `wpLoopV2026_*` plug straight into
`SymTreeV2026.SymCallCut`! -/
theorem symDepCalleeContract_of_callSummaryBoundedV2026 {cfg : SymConfig}
    {base : Memory} {calleeBody : CapturedMir} {args : List SymVal}
    {semPre : SymEnv → Prop} {ret : SymVal} {steps : SymEnv → Nat}
    {P : List Value → Memory → Prop}
    {Q : List Value → Memory → Value → Memory → Prop}
    {bound : List Value → Memory → Nat}
    (hBor : base.borrows = []) (hProt : base.activeProtectors = [])
    (hSummary : CallSummaryBoundedV2026 cfg.body calleeBody P Q
      (fun _ => False) (fun _ => False) bound)
    (hPre : ∀ env rest, semPre env →
      P (symValsEval env args)
        { base with callStack := symStackEval env rest })
    (hPost : ∀ env rest r memD, semPre env →
      Q (symValsEval env args)
        { base with callStack := symStackEval env rest } r memD →
      r = ret.eval env ∧
      memD = { base with
        callStack := memD.callStack
        activeCallee := memD.activeCallee
        activeProtectors := memD.activeProtectors })
    (hBound : ∀ env rest, semPre env →
      bound (symValsEval env args)
        { base with callStack := symStackEval env rest } + 1 ≤ steps env) :
    SymDepCalleeContract cfg base calleeBody args semPre ret steps := by
  intro env caller rest cont hSemPre hInto
  let baseRest : Memory := { base with callStack := symStackEval env rest }
  have hNonDiv : (caller.eval env).isDiverging = false := rfl
  have hRun := hSummary (symValsEval env args) baseRest (caller.eval env)
    (symStackEval env rest) (hPre env rest hSemPre) hNonDiv rfl
  have hReachCont :
      wpReachV2026 cfg.body (fun st => st = cont.toMachineStateOver base env)
        (bound (symValsEval env args) baseRest + 1)
        (calleeEntryFromSavedV2026 calleeBody (symValsEval env args)
          (caller.eval env) (symStackEval env rest) baseRest) := by
    refine wpUntilV2026_bind hRun (fun sRet hs => ?_)
    obtain ⟨bb, retVal, hAct, hPh, hStk, hDiv, hBB, hSt, hEnd, hTerm, hRet,
      hPr, hInit, hQ⟩ := hs
    obtain ⟨hRetEq, hMemDEq⟩ := hPost env rest retVal _ hSemPre hQ
    have hMemDEq' :
        popCalleeFrameV2026 sRet (caller.eval env) (symStackEval env rest) =
          { base with
            callStack := symStackEval env rest
            activeCallee := some caller.callerBody
            activeProtectors := restoreCallerProtectors (caller.eval env) } :=
      hMemDEq
    obtain ⟨hWrite, hContEq⟩ :=
      writeReturnDestination_of_symReturnInto (base := base) (env := env)
        hBor hInto
    have hProtRestore : restoreCallerProtectors (caller.eval env) =
        base.activeProtectors := by
      rw [hProt]; rfl
    have hWrite' :
        writeReturnDestination (caller.eval env).frame.locals
          (popCalleeFrameV2026 sRet (caller.eval env) (symStackEval env rest))
          (caller.eval env).destination retVal
          (caller.eval env).callerBody.localDecls
          (caller.eval env).callerBody.layouts =
          .ok (symSlotsEval env cont.frame.locals)
            { base with
              callStack := symStackEval env rest
              activeCallee := some caller.callerBody
              activeProtectors := base.activeProtectors } := by
      rw [hMemDEq', hRetEq, hProtRestore]
      rw [hProtRestore] at hWrite
      exact hWrite
    refine wpUntilV2026_step_eq
      (v2026Step_returnToCaller_ok hAct hPh hBB hSt hEnd hTerm hStk hDiv hRet
        hPr hInit hWrite') ?_
    exact wpUntilV2026_stop hContEq.symm
  obtain ⟨j, hj, hSteps⟩ := stepsTo_of_wpReach hReachCont
  refine ⟨j, Nat.le_trans hj (hBound env rest hSemPre), ?_⟩
  rw [symCalleeEntry_toMachineStateOver_eq base env calleeBody args caller rest]
  exact hSteps

/-- Reverse bridge for non-dependent `SymTreeV2026.SymCalleeContract`. -/
theorem symCalleeContract_of_callSummaryBoundedV2026 {cfg : SymConfig}
    {base : Memory} {calleeBody : CapturedMir} {args : List SymVal}
    {pre : List SymCond} {ret : SymVal} {steps : Nat}
    {P : List Value → Memory → Prop}
    {Q : List Value → Memory → Value → Memory → Prop}
    {bound : List Value → Memory → Nat}
    (hBor : base.borrows = []) (hProt : base.activeProtectors = [])
    (hSummary : CallSummaryBoundedV2026 cfg.body calleeBody P Q
      (fun _ => False) (fun _ => False) bound)
    (hPre : ∀ env rest, condsHold env pre →
      P (symValsEval env args)
        { base with callStack := symStackEval env rest })
    (hPost : ∀ env rest r memD, condsHold env pre →
      Q (symValsEval env args)
        { base with callStack := symStackEval env rest } r memD →
      r = ret.eval env ∧
      memD = { base with
        callStack := memD.callStack
        activeCallee := memD.activeCallee
        activeProtectors := memD.activeProtectors })
    (hBound : ∀ env rest, condsHold env pre →
      bound (symValsEval env args)
        { base with callStack := symStackEval env rest } + 1 ≤ steps) :
    SymCalleeContract cfg base calleeBody args pre ret steps :=
  symDepCalleeContract_of_callSummaryBoundedV2026 hBor hProt hSummary hPre hPost
    hBound

/-! ### Forward Bridge: `SymTreeV2026` / `symProgRunSteps` → `CallSummaryV2026` (`[adv Ep2-A1]`)

An opaque `SymDepCalleeContract` cannot in general satisfy `CallSummaryV2026`
because `SymDepCalleeContract` permits a `.tailCall` to a distinct body
`tailTarget ≠ calleeBody`, violating `CalleeReturnsV2026 calleeBody`'s
`activeCallee = some calleeBody` invariant (proven by the negative canary
`symDepCalleeContract_tailCall_not_calleeReturns`). However, every straight-line
`symProgRunSteps` and branching `symProgExecTree` callee executes solely within
the tail-call-free symbolic fragment whose statement, terminator, and intrinsic
soundness theorems are parametric in an arbitrary concrete caller stack `below`,
lifting directly into `CallSummaryBoundedV2026` / `CallSummaryV2026` with
`FramedMemV2026 (fun _ => False)`. -/

/-- Caller-memory compatibility for lifting `SymTreeV2026` / `symProgRunSteps`
callees into `CallSummaryV2026` above arbitrary caller stacks (`callerMem` may
have non-empty `callStack` and any `activeCallee`). -/
def SymCallMemCompatV2026 (cfg : SymConfig) (m : Memory) : Prop :=
  m.globals = cfg.body.allocations ∧
    m.borrows = [] ∧
    m.activeProtectors = [] ∧
    m.callees = cfg.callees ∧
    m.traitImpls = cfg.body.traitImpls

/-- Denotation of a symbolic program `p` mounted above an arbitrary concrete
caller stack `below : List SavedCallerFrame` over `base : Memory`. -/
def symProgStateAboveV2026 (base : Memory) (below : List SavedCallerFrame)
    (env : SymEnv) (p : SymProg) : MachineState :=
  { frame := p.frame.eval env
    memory :=
      { base with
        callStack := symStackEval env p.stack ++ below
        activeCallee := p.active } }

/-- Bottommost MIR body in `p`'s symbolic call stack (`List.foldr`, zero
`._unsafe_rec`): invariant across inline calls and returns inside a callee. -/
def symBottomBodyV2026 (p : SymProg) : Option CapturedMir :=
  match p.stack.foldr
      (fun sf ih => match ih with | some b => some b | none => some sf.callerBody)
      none with
  | some b => some b
  | none => p.active

private theorem symStack_foldr_callerBody_cons (sf : SymSaved)
    (rest : List SymSaved) :
    ∃ b, (sf :: rest).foldr
      (fun s ih => match ih with | some x => some x | none => some s.callerBody)
      none = some b := by
  induction rest generalizing sf with
  | nil => exact ⟨sf.callerBody, rfl⟩
  | cons s' tl ih =>
    obtain ⟨b, hb⟩ := ih s'
    exact ⟨b, by change (match (s' :: tl).foldr _ none with
      | some x => some x | none => some sf.callerBody) = some b; rw [hb]⟩

private theorem symBottomBodyV2026_frame (p : SymProg) (f' : SymFrame) :
    symBottomBodyV2026 { p with frame := f' } = symBottomBodyV2026 p := rfl

private theorem symBottomBodyV2026_push {f₁ f₂ : SymFrame} {sf : SymSaved}
    {stk : List SymSaved} {act₁ act₂ : Option CapturedMir}
    (hNil : stk = [] → act₁ = some sf.callerBody) :
    symBottomBodyV2026 ⟨f₂, sf :: stk, act₂⟩ =
      symBottomBodyV2026 ⟨f₁, stk, act₁⟩ := by
  unfold symBottomBodyV2026
  cases stk with
  | nil => exact (hNil rfl).symm
  | cons s0 tl =>
    obtain ⟨b, hb⟩ := symStack_foldr_callerBody_cons s0 tl
    change (match (match (s0 :: tl).foldr _ none with
        | some x => some x | none => some sf.callerBody) with
      | some b => some b | none => act₂) =
      (match (s0 :: tl).foldr _ none with | some b => some b | none => act₁)
    rw [hb]

private theorem symStmt_assign_sound_above_stack {cfg : SymConfig} {base : Memory}
    (hMem : SymCallMemCompatV2026 cfg base) (below : List SavedCallerFrame)
    {p : SymProg} {body : CapturedMir} {dst : Place} {rv : Rvalue} {span : String}
    {f' : SymFrame} {cs : List SymCond}
    (h : symStmt cfg.body.allocations body p.frame
      { kind := .assign dst rv, span := span } = some (f', cs))
    (env : SymEnv) (hc : condsHold env cs) :
    evalStmt (symProgStateAboveV2026 base below env p)
        { kind := .assign dst rv, span := span } body.localDecls body.layouts =
      MirStepNode.step
        (symProgStateAboveV2026 base below env { p with frame := f' }) := by
  obtain ⟨hGl, hBor, hProt, _, _⟩ := hMem
  cases base with
  | mk na gl bo nt ca ti cs0 ac ap np cl fp ex ru =>
    dsimp only at hGl hBor hProt
    subst hGl; subst hBor; subst hProt
    obtain ⟨dloc, dproj⟩ := dst
    cases dproj with
    | cons _ _ => nomatch h
    | nil =>
      unfold symStmt at h; dsimp only at h
      cases hr : symRvalue cfg.body.allocations body.layouts body.localDecls
          p.frame.locals rv with
      | none => rw [hr] at h; nomatch h
      | some r =>
        obtain ⟨v, locals₁, cs'⟩ := r
        rw [hr] at h; dsimp only at h; rw [symGet?_eq] at h
        cases hg : get? locals₁ dloc with
        | none => rw [hg] at h; nomatch h
        | some sl =>
          rw [hg] at h
          cases sl with
          | dead => nomatch h
          | uninit =>
            dsimp only at h; rw [symSet?_eq] at h
            cases hs : set? locals₁ dloc (.init v) with
            | none => rw [hs] at h; nomatch h
            | some l₂ =>
              rw [hs] at h; injection h with h; injection h with h1 hcs
              subst h1; subst hcs
              let m0 : Memory :=
                ⟨na, cfg.body.allocations, [], nt, ca, ti,
                  symStackEval env p.stack ++ below, p.active, [], np, cl, fp, ex, ru⟩
              have hEval := symRvalue_sound hr env hc m0 rfl rfl
              unfold evalStmt
              dsimp only [symProgStateAboveV2026, SymFrame.eval]
              change (match evalRvalue (symSlotsEval env p.frame.locals) rv m0
                  body.localDecls body.layouts with
                | .ok val locals' mem' => _ | .ub => _ | .unsupported => _) = _
              rw [hEval]; dsimp only
              rw [get?_symSlotsEval, hg]
              dsimp only [Option.map, SymSlot.eval]
              rw [set?_symSlotsEval_init, hs]
              rfl
          | init _ =>
            dsimp only at h; rw [symSet?_eq] at h
            cases hs : set? locals₁ dloc (.init v) with
            | none => rw [hs] at h; nomatch h
            | some l₂ =>
              rw [hs] at h; injection h with h; injection h with h1 hcs
              subst h1; subst hcs
              let m0 : Memory :=
                ⟨na, cfg.body.allocations, [], nt, ca, ti,
                  symStackEval env p.stack ++ below, p.active, [], np, cl, fp, ex, ru⟩
              have hEval := symRvalue_sound hr env hc m0 rfl rfl
              unfold evalStmt
              dsimp only [symProgStateAboveV2026, SymFrame.eval]
              change (match evalRvalue (symSlotsEval env p.frame.locals) rv m0
                  body.localDecls body.layouts with
                | .ok val locals' mem' => _ | .ub => _ | .unsupported => _) = _
              rw [hEval]; dsimp only
              rw [get?_symSlotsEval, hg]
              dsimp only [Option.map, SymSlot.eval]
              rw [set?_symSlotsEval_init, hs]
              rfl

private theorem symStmt_deinit_sound_above_stack {cfg : SymConfig} {base : Memory}
    (hMem : SymCallMemCompatV2026 cfg base) (below : List SavedCallerFrame)
    {p : SymProg} {body : CapturedMir} {dst : Place} {span : String}
    {f' : SymFrame} {cs : List SymCond}
    (h : symStmt cfg.body.allocations body p.frame
      { kind := .deinit dst, span := span } = some (f', cs))
    (env : SymEnv) :
    evalStmt (symProgStateAboveV2026 base below env p)
        { kind := .deinit dst, span := span } body.localDecls body.layouts =
      MirStepNode.step
        (symProgStateAboveV2026 base below env { p with frame := f' }) := by
  obtain ⟨hGl, hBor, hProt, _, _⟩ := hMem
  cases base with
  | mk na gl bo nt ca ti cs0 ac ap np cl fp ex ru =>
    dsimp only at hGl hBor hProt
    subst hGl; subst hBor; subst hProt
    obtain ⟨dloc, dproj⟩ := dst
    cases dproj with
    | cons _ _ => nomatch h
    | nil =>
      unfold symStmt at h; dsimp only at h; rw [symGet?_eq] at h
      unfold evalStmt
      dsimp only [symProgStateAboveV2026, SymFrame.eval]
      rw [get?_symSlotsEval]
      cases hg : get? p.frame.locals dloc with
      | none => rw [hg] at h; nomatch h
      | some sl =>
        rw [hg] at h
        cases sl with
        | dead => nomatch h
        | uninit =>
          dsimp only at h; dsimp only [Option.map, SymSlot.eval]
          rw [set?_symSlotsEval_uninit]; rw [symSet?_eq] at h
          cases hs : set? p.frame.locals dloc .uninit with
          | none => rw [hs] at h; nomatch h
          | some l' =>
            rw [hs] at h; injection h with h; injection h with h1 _; subst h1; rfl
        | init _ =>
          dsimp only at h; dsimp only [Option.map, SymSlot.eval]
          rw [set?_symSlotsEval_uninit]; rw [symSet?_eq] at h
          cases hs : set? p.frame.locals dloc .uninit with
          | none => rw [hs] at h; nomatch h
          | some l' =>
            rw [hs] at h; injection h with h; injection h with h1 _; subst h1; rfl

private theorem symStmt_sound_above_stack {cfg : SymConfig} {base : Memory}
    (hMem : SymCallMemCompatV2026 cfg base) (below : List SavedCallerFrame)
    {p : SymProg} {body : CapturedMir} {stmt : Statement} {f' : SymFrame}
    {cs : List SymCond}
    (h : symStmt cfg.body.allocations body p.frame stmt = some (f', cs))
    (env : SymEnv) (hc : condsHold env cs) :
    evalStmt (symProgStateAboveV2026 base below env p) stmt
        body.localDecls body.layouts =
      MirStepNode.step
        (symProgStateAboveV2026 base below env { p with frame := f' }) := by
  obtain ⟨kind, span⟩ := stmt
  cases kind with
  | assign dst rv => exact symStmt_assign_sound_above_stack hMem below h env hc
  | nop =>
    unfold symStmt at h; dsimp only at h
    injection h with h; injection h with h1 _; subst h1; rfl
  | coverage =>
    unfold symStmt at h; dsimp only at h
    injection h with h; injection h with h1 _; subst h1; rfl
  | constEvalCounter =>
    unfold symStmt at h; dsimp only at h
    injection h with h; injection h with h1 _; subst h1; rfl
  | backwardIncompatibleDropHint _ =>
    unfold symStmt at h; dsimp only at h
    injection h with h; injection h with h1 _; subst h1; rfl
  | storageLive loc =>
    obtain ⟨hGl, hBor, hProt, _, _⟩ := hMem
    cases base with
    | mk na gl bo nt ca ti cs0 ac ap np cl fp ex ru =>
      dsimp only at hGl hBor hProt
      subst hGl; subst hBor; subst hProt
      unfold symStmt at h; dsimp only at h; rw [symGet?_eq] at h
      unfold evalStmt
      dsimp only [symProgStateAboveV2026, SymFrame.eval]
      rw [get?_symSlotsEval]
      cases hg : get? p.frame.locals loc with
      | none => rw [hg] at h; nomatch h
      | some sl =>
        rw [hg] at h; dsimp only at h; dsimp only [Option.map]
        rw [set?_symSlotsEval_uninit]; rw [symSet?_eq] at h
        cases hs : set? p.frame.locals loc .uninit with
        | none => rw [hs] at h; nomatch h
        | some l' =>
          rw [hs] at h; injection h with h; injection h with h1 _; subst h1; rfl
  | storageDead loc =>
    obtain ⟨hGl, hBor, hProt, _, _⟩ := hMem
    cases base with
    | mk na gl bo nt ca ti cs0 ac ap np cl fp ex ru =>
      dsimp only at hGl hBor hProt
      subst hGl; subst hBor; subst hProt
      unfold symStmt at h; dsimp only at h; rw [symGet?_eq] at h
      unfold evalStmt
      dsimp only [symProgStateAboveV2026, SymFrame.eval]
      rw [get?_symSlotsEval]
      cases hg : get? p.frame.locals loc with
      | none => rw [hg] at h; nomatch h
      | some sl =>
        rw [hg] at h; dsimp only at h; dsimp only [Option.map]
        rw [set?_symSlotsEval_dead]; rw [symSet?_eq] at h
        cases hs : set? p.frame.locals loc .dead with
        | none => rw [hs] at h; nomatch h
        | some l' =>
          rw [hs] at h; injection h with h; injection h with h1 _; subst h1; rfl
  | deinit dst => exact symStmt_deinit_sound_above_stack hMem below h env
  | setDiscriminant _ _ => nomatch h
  | retag _ _ => nomatch h
  | placeMention _ => nomatch h
  | intrinsic _ => nomatch h

private theorem symTerm_return_step_above_stack {cfg : SymConfig} {base : Memory}
    (hMem : SymCallMemCompatV2026 cfg base) (below : List SavedCallerFrame)
    {p : SymProg} {body : CapturedMir} {span : String} {p' : SymProg}
    {cs : List SymCond}
    (h : symTerm cfg p body { kind := .return_, span := span } = .step p' cs)
    (env : SymEnv) :
    symBottomBodyV2026 p' = symBottomBodyV2026 p ∧
    ∃ obs, evalTerminator (symProgStateAboveV2026 base below env p)
        { kind := .return_, span := span } (some body) =
      MirStepNode.emitStep obs (symProgStateAboveV2026 base below env p') := by
  obtain ⟨hGl, hBor, hProt, hCal, hTr⟩ := hMem
  cases base with
  | mk na gl bo nt ca ti cs0 ac ap np cl fp ex ru =>
    dsimp only at hGl hBor hProt hCal hTr
    subst hGl; subst hBor; subst hProt; subst hCal; subst hTr
    unfold symTerm at h; dsimp only at h; rw [symGet?_eq] at h
    cases hg : get? p.frame.locals 0 with
    | none => rw [hg] at h; nomatch h
    | some sl =>
      rw [hg] at h
      cases sl with
      | dead => nomatch h
      | uninit => nomatch h
      | init v =>
        dsimp only at h
        cases hu : v.containsUninit with
        | true => rw [hu] at h; nomatch h
        | false =>
          rw [hu] at h; dsimp only at h
          cases hs : p.stack with
          | nil => rw [hs] at h; nomatch h
          | cons caller rest =>
            rw [hs] at h
            obtain ⟨cb, cf, ⟨dloc, dproj⟩, rt, ru2⟩ := caller
            cases dproj with
            | cons _ _ => nomatch h
            | nil =>
              dsimp only at h; rw [symGet?_eq] at h
              cases hg2 : get? cf.locals dloc with
              | none => rw [hg2] at h; nomatch h
              | some sl2 =>
                rw [hg2] at h
                have hBody :
                    (match sl2 with | .dead => false | .uninit => true | .init _ => true) =
                      true →
                    (match symSet? cf.locals dloc (.init v) with
                      | some l' => SymStepRes.step
                          { frame := ⟨rt, 0, l'⟩, stack := rest, active := some cb } []
                      | none => .stuck) = .step p' cs →
                    symBottomBodyV2026 p' = symBottomBodyV2026 p ∧
                    ∃ obs, evalTerminator
                        (symProgStateAboveV2026
                          ⟨na, cfg.body.allocations, [], nt, cfg.callees,
                            cfg.body.traitImpls, cs0, ac, [], np, cl, fp, ex, ru⟩
                          below env p)
                        { kind := .return_, span := span } (some body) =
                      MirStepNode.emitStep obs
                        (symProgStateAboveV2026
                          ⟨na, cfg.body.allocations, [], nt, cfg.callees,
                            cfg.body.traitImpls, cs0, ac, [], np, cl, fp, ex, ru⟩
                          below env p') := by
                  intro hLive hSw
                  rw [symSet?_eq] at hSw
                  cases hw : set? cf.locals dloc (.init v) with
                  | none => rw [hw] at hSw; nomatch hSw
                  | some l' =>
                    rw [hw] at hSw; injection hSw with h1 _; subst h1
                    have hBot : symBottomBodyV2026
                        { frame := ⟨rt, 0, l'⟩, stack := rest, active := some cb } =
                        symBottomBodyV2026 p := by
                      cases p with
                      | mk pf pstk pact =>
                        dsimp only at hs; subst hs
                        exact (symBottomBodyV2026_push (f₁ := ⟨rt, 0, l'⟩)
                          (f₂ := pf)
                          (sf := ⟨cb, cf, ⟨dloc, []⟩, rt, ru2⟩)
                          (stk := rest) (act₁ := some cb) (act₂ := pact)
                          (fun _ => rfl)).symm
                    refine ⟨hBot, .silent, ?_⟩
                    unfold evalTerminator
                    dsimp only [symProgStateAboveV2026, SymFrame.eval]
                    rw [get?_symSlotsEval, hg]
                    dsimp only [Option.map, SymSlot.eval]
                    rw [hs, symStackEval_cons, List.cons_append]
                    dsimp only [SymSaved.eval, hasFrameDeallocProtectorConflict,
                      disableFrameBorrows, restoreCallerProtectors]
                    rw [valueContainsUninit_symVal, hu]
                    dsimp only
                    unfold writeReturnDestination
                    dsimp only [stripLeadingOpaqueCast, SymFrame.eval]
                    rw [get?_symSlotsEval, hg2]
                    dsimp only [Option.map, SymSlot.eval]
                    cases sl2 with
                    | dead => cases hLive
                    | uninit =>
                      dsimp only [hasProtectedWriteConflict]
                      rw [set?_symSlotsEval_init, hw]
                      rfl
                    | init _ =>
                      dsimp only [hasProtectedWriteConflict]
                      rw [set?_symSlotsEval_init, hw]
                      rfl
                cases sl2 with
                | dead => nomatch h
                | uninit => exact hBody rfl h
                | init _ => exact hBody rfl h

private theorem symTerm_call_intrinsic_above_stack {cfg : SymConfig}
    {base : Memory} (hMem : SymCallMemCompatV2026 cfg base)
    (below : List SavedCallerFrame) {p : SymProg} {body : CapturedMir}
    {func : Operand} {argOps : List Operand} {dloc : Local}
    {targetBb : BasicBlockIdx} {unwind : UnwindAction} {span : String}
    {defPath : DefPath} {args : List SymVal} {locals' l₂ : List SymSlot}
    {kind : RustIntrinsicKind} {res : SymScalar} {cs' : List SymCond}
    {sl : SymSlot} (env : SymEnv) (hc : condsHold env cs')
    (hf : extractCalleeDefPath? func = some defPath)
    (ho : symOperands cfg.body.allocations body.layouts body.localDecls
      p.frame.locals argOps = some (args, locals'))
    (hl : lookupCallee cfg.callees body.layouts defPath
      (extractCalleeTypeArgs func) cfg.body.traitImpls = none)
    (hx : isDirectExactDivTarget
      { defPath := defPath, typeArgs := extractCalleeTypeArgs func
        fnSig := none, isIndirect := false } = false)
    (hk : classifyRustIntrinsic? defPath = some kind)
    (hi : symIntrinsic kind
      { defPath := defPath, typeArgs := extractCalleeTypeArgs func
        fnSig := none, isIndirect := false }
      body.localDecls body.layouts argOps args = some (res, cs'))
    (hg : get? locals' dloc = some sl) (hLive : sl ≠ .dead)
    (hw : set? locals' dloc (.init (.scalar res)) = some l₂) :
    evalTerminator (symProgStateAboveV2026 base below env p)
        { kind := .call func argOps { local_ := dloc, projection := [] }
            (some targetBb) unwind
          span := span } (some body) =
      MirStepNode.emitStep .silent
        (symProgStateAboveV2026 base below env (p.jump targetBb l₂)) := by
  obtain ⟨hGl, hBor, hProt, hCal, hTr⟩ := hMem
  cases base with
  | mk na gl bo nt ca ti cs0 ac ap np cl fp ex ru =>
    dsimp only at hGl hBor hProt hCal hTr
    subst hGl; subst hBor; subst hProt; subst hCal; subst hTr
    unfold evalTerminator
    dsimp only [symProgStateAboveV2026, SymFrame.eval, bodyLocalDeclsOf]
    unfold resolveCallTarget
    dsimp only
    rw [hf]
    dsimp only
    rw [symOperands_sound env _ _ _ ho]
    dsimp only
    rw [hl]
    dsimp only
    rw [hx]
    dsimp only
    rw [evalDirectRustIntrinsic?_of_sym hk hi]
    dsimp only
    rw [symIntrinsic_sound hi env hc]
    unfold writeIntrinsicReturn writePlaceValue
    dsimp only [stripLeadingOpaqueCast]
    rw [get?_symSlotsEval, hg]
    dsimp only [Option.map, SymSlot.eval]
    cases sl with
    | dead => exact False.elim (hLive rfl)
    | uninit =>
      dsimp only
      rw [show LocalSlot.init (Value.scalar (res.eval env)) =
        SymSlot.eval env (.init (.scalar res)) from rfl,
        set?_symSlotsEval, hw]
      rfl
    | init _ =>
      dsimp only
      rw [show LocalSlot.init (Value.scalar (res.eval env)) =
        SymSlot.eval env (.init (.scalar res)) from rfl,
        set?_symSlotsEval, hw]
      rfl

private theorem symTerm_call_step_above_stack {cfg : SymConfig} {base : Memory}
    (hMem : SymCallMemCompatV2026 cfg base) (below : List SavedCallerFrame)
    {p : SymProg} {body : CapturedMir} {func : Operand}
    {argOps : List Operand} {destination : Place}
    {target : Option BasicBlockIdx} {unwind : UnwindAction} {span : String}
    {p' : SymProg} {cs : List SymCond}
    (h : symTerm cfg p body
      { kind := .call func argOps destination target unwind, span := span } =
      .step p' cs) (env : SymEnv) (hc : condsHold env cs)
    (hScope : p.active = some body ∨ p.stack ≠ []) :
    symBottomBodyV2026 p' = symBottomBodyV2026 p ∧
    ∃ obs, evalTerminator (symProgStateAboveV2026 base below env p)
        { kind := .call func argOps destination target unwind, span := span }
        (some body) =
      MirStepNode.emitStep obs (symProgStateAboveV2026 base below env p') := by
  cases target with
  | none => nomatch h
  | some targetBb =>
    unfold symTerm at h; dsimp only at h
    cases hf : extractCalleeDefPath? func with
    | none => rw [hf] at h; nomatch h
    | some defPath =>
      rw [hf] at h; dsimp only at h
      cases ho : symOperands cfg.body.allocations body.layouts
          body.localDecls p.frame.locals argOps with
      | none => rw [ho] at h; nomatch h
      | some r =>
        obtain ⟨args, locals'⟩ := r; rw [ho] at h; dsimp only at h
        cases hl : lookupCallee cfg.callees body.layouts defPath
            (extractCalleeTypeArgs func) cfg.body.traitImpls with
        | some calleeBody =>
          rw [hl] at h; injection h with h1 _; subst h1
          have hBot : symBottomBodyV2026
              { frame := ⟨0, 0, symInitLocalsAux 0 calleeBody.localDecls args⟩
                stack :=
                  { callerBody := body
                    frame := { p.frame with locals := locals' }
                    destination := destination
                    returnTarget := targetBb
                    returnUnwind := unwind } :: p.stack
                active := some calleeBody } = symBottomBodyV2026 p := by
            cases p with
            | mk pf pstk pact =>
              exact symBottomBodyV2026_push
                (f₁ := pf)
                (f₂ := ⟨0, 0, symInitLocalsAux 0 calleeBody.localDecls args⟩)
                (sf := ⟨body, { pf with locals := locals' }, destination,
                  targetBb, unwind⟩)
                (stk := pstk) (act₁ := pact) (act₂ := some calleeBody)
                (fun hNil => by
                  cases hScope with
                  | inl hEq => exact hEq
                  | inr hNe => exact False.elim (hNe hNil))
          refine ⟨hBot, .silent, ?_⟩
          obtain ⟨hGl, hBor, hProt, hCal, hTr⟩ := hMem
          cases base with
          | mk na gl bo nt ca ti cs0 ac ap np cl fp ex ru =>
            dsimp only at hGl hBor hProt hCal hTr
            subst hGl; subst hBor; subst hProt; subst hCal; subst hTr
            unfold evalTerminator
            dsimp only [symProgStateAboveV2026, SymFrame.eval, bodyLocalDeclsOf]
            unfold resolveCallTarget
            dsimp only
            rw [hf]
            dsimp only
            rw [symOperands_sound env _ _ _ ho]
            dsimp only
            rw [hl]
            dsimp only
            rw [checkCalleeTargetCompatible_direct]
            dsimp only [pushCalleeFrame, initLocals]
            rw [← symSlotsEval_symInitLocalsAux]
            cases p with | mk f stk act => cases f; rfl
        | none =>
          rw [hl] at h; dsimp only at h
          cases hx : isDirectExactDivTarget
              { defPath := defPath, typeArgs := extractCalleeTypeArgs func
                fnSig := none, isIndirect := false } with
          | true => rw [hx] at h; nomatch h
          | false =>
            rw [hx] at h; dsimp only at h
            cases hk : classifyRustIntrinsic? defPath with
            | none => rw [hk] at h; nomatch h
            | some kind =>
              rw [hk] at h; dsimp only at h
              cases hi : symIntrinsic kind
                  { defPath := defPath, typeArgs := extractCalleeTypeArgs func
                    fnSig := none, isIndirect := false }
                  body.localDecls body.layouts argOps args with
              | none => rw [hi] at h; nomatch h
              | some rr =>
                obtain ⟨res, cs'⟩ := rr; rw [hi] at h; dsimp only at h
                obtain ⟨dloc, dproj⟩ := destination
                cases dproj with
                | cons _ _ => nomatch h
                | nil =>
                  dsimp only at h; rw [symGet?_eq] at h
                  cases hg : get? locals' dloc with
                  | none => rw [hg] at h; nomatch h
                  | some sl =>
                    rw [hg] at h
                    cases sl with
                    | dead => nomatch h
                    | uninit =>
                      dsimp only at h; rw [symSet?_eq] at h
                      cases hw : set? locals' dloc (.init (.scalar res)) with
                      | none => rw [hw] at h; nomatch h
                      | some l₂ =>
                        rw [hw] at h; injection h with h1 h2; subst h1; subst h2
                        exact ⟨rfl, .silent, symTerm_call_intrinsic_above_stack
                          hMem below env hc hf ho hl hx hk hi hg
                          (fun h => by cases h) hw⟩
                    | init _ =>
                      dsimp only at h; rw [symSet?_eq] at h
                      cases hw : set? locals' dloc (.init (.scalar res)) with
                      | none => rw [hw] at h; nomatch h
                      | some l₂ =>
                        rw [hw] at h; injection h with h1 h2; subst h1; subst h2
                        exact ⟨rfl, .silent, symTerm_call_intrinsic_above_stack
                          hMem below env hc hf ho hl hx hk hi hg
                          (fun h => by cases h) hw⟩

private theorem symTerm_step_sound_above_stack {cfg : SymConfig} {base : Memory}
    (hMem : SymCallMemCompatV2026 cfg base) (below : List SavedCallerFrame)
    {p : SymProg} {body : CapturedMir} {term : Terminator} {p' : SymProg}
    {cs : List SymCond} (_hAct : p.active.getD cfg.body = body)
    (h : symTerm cfg p body term = .step p' cs) (env : SymEnv)
    (hc : condsHold env cs) :
    (p.active = some body ∨ p.stack ≠ []) →
    symBottomBodyV2026 p' = symBottomBodyV2026 p ∧
    ∃ obs, evalTerminator (symProgStateAboveV2026 base below env p) term
        (some body) =
      MirStepNode.emitStep obs (symProgStateAboveV2026 base below env p') := by
  intro hScope
  obtain ⟨kind, span⟩ := term
  cases kind with
  | return_ => exact symTerm_return_step_above_stack hMem below h env
  | call func argOps destination target unwind =>
    exact symTerm_call_step_above_stack hMem below h env hc hScope
  | goto t =>
    unfold symTerm at h; dsimp only at h; injection h with h1 _; subst h1
    cases p with | mk f stk act => cases f; exact ⟨rfl, .silent, rfl⟩
  | switchInt discr targets =>
    obtain ⟨hGl, hBor, hProt, hCal, hTr⟩ := hMem
    cases base with
    | mk na gl bo nt ca ti cs0 ac ap np cl fp ex ru =>
      dsimp only at hGl hBor hProt hCal hTr
      subst hGl; subst hBor; subst hProt; subst hCal; subst hTr
      unfold symTerm at h; dsimp only at h
      cases ho : symOperand cfg.body.allocations body.layouts body.localDecls
          p.frame.locals discr with
      | none => rw [ho] at h; nomatch h
      | some r =>
        obtain ⟨v, locals'⟩ := r; rw [ho] at h; dsimp only at h
        cases ha : v.asScalar? with
        | none => rw [ha] at h; nomatch h
        | some a =>
          rw [ha] at h; dsimp only at h
          cases hk : a.asConst? with
          | none => rw [hk] at h; nomatch h
          | some sc =>
            rw [hk] at h; injection h with h1 _; subst h1
            refine ⟨rfl, .event (a.eval env).bits, ?_⟩
            unfold evalTerminator
            dsimp only [symProgStateAboveV2026, SymFrame.eval, bodyLocalDeclsOf]
            rw [symOperand_bodyCast_sound ho env, symVal_eval_of_asScalar ha env,
              symScalar_eval_of_asConst hk env, symLookupSwitchTarget_eq]
            rfl
  | assert cond expected target unwind =>
    obtain ⟨hGl, hBor, hProt, hCal, hTr⟩ := hMem
    cases base with
    | mk na gl bo nt ca ti cs0 ac ap np cl fp ex ru =>
      dsimp only at hGl hBor hProt hCal hTr
      subst hGl; subst hBor; subst hProt; subst hCal; subst hTr
      unfold symTerm at h; dsimp only at h
      cases ho : symOperand cfg.body.allocations body.layouts body.localDecls
          p.frame.locals cond with
      | none => rw [ho] at h; nomatch h
      | some r =>
        obtain ⟨v, locals'⟩ := r; rw [ho] at h; dsimp only at h
        cases ha : v.asScalar? with
        | none => rw [ha] at h; nomatch h
        | some c =>
          rw [ha] at h; injection h with h1 h2; subst h1; subst h2
          refine ⟨rfl, .silent, ?_⟩
          unfold evalTerminator
          dsimp only [symProgStateAboveV2026, SymFrame.eval, bodyLocalDeclsOf]
          rw [symOperand_bodyCast_sound ho env, symVal_eval_of_asScalar ha env]
          cases expected with
          | true =>
            have h1 : (c.eval env).bits = 1 := hc.1
            dsimp only; rw [nat_beq_true_of_eq h1]; rfl
          | false =>
            have h1 : (c.eval env).bits = 0 := hc.1
            dsimp only; rw [nat_beq_true_of_eq h1]; rfl
  | drop place target unwind =>
    obtain ⟨hGl, hBor, hProt, hCal, hTr⟩ := hMem
    cases base with
    | mk na gl bo nt ca ti cs0 ac ap np cl fp ex ru =>
      dsimp only at hGl hBor hProt hCal hTr
      subst hGl; subst hBor; subst hProt; subst hCal; subst hTr
      obtain ⟨dloc, dproj⟩ := place
      cases dproj with
      | cons _ _ => nomatch h
      | nil =>
        unfold symTerm at h; dsimp only at h; rw [symGet?_eq] at h
        cases hg : get? p.frame.locals dloc with
        | none => rw [hg] at h; nomatch h
        | some sl =>
          rw [hg] at h
          cases sl with
          | dead => nomatch h
          | uninit =>
            dsimp only at h; rw [symSet?_eq] at h
            cases hw : set? p.frame.locals dloc .uninit with
            | none => rw [hw] at h; nomatch h
            | some l' =>
              rw [hw] at h; injection h with h1 _; subst h1
              refine ⟨rfl, .silent, ?_⟩
              unfold evalTerminator
              dsimp only [symProgStateAboveV2026, SymFrame.eval]
              rw [get?_symSlotsEval, hg]
              dsimp only [Option.map, SymSlot.eval]
              rw [set?_symSlotsEval_uninit, hw]
              rfl
          | init _ =>
            dsimp only at h; rw [symSet?_eq] at h
            cases hw : set? p.frame.locals dloc .uninit with
            | none => rw [hw] at h; nomatch h
            | some l' =>
              rw [hw] at h; injection h with h1 _; subst h1
              refine ⟨rfl, .silent, ?_⟩
              unfold evalTerminator
              dsimp only [symProgStateAboveV2026, SymFrame.eval]
              rw [get?_symSlotsEval, hg]
              dsimp only [Option.map, SymSlot.eval]
              rw [set?_symSlotsEval_uninit, hw]
              rfl
  | unwindResume => nomatch h
  | unwindTerminate => nomatch h
  | unreachable => nomatch h
  | tailCall _ _ => nomatch h
  | inlineAsm _ _ _ => nomatch h

private theorem symTerm_branch_sound_above_stack {cfg : SymConfig}
    {base : Memory} (hMem : SymCallMemCompatV2026 cfg base)
    (below : List SavedCallerFrame) {p : SymProg} {body : CapturedMir}
    {term : Terminator} {alts : List (SymCond × SymProg)} {cs : List SymCond}
    (h : symTerm cfg p body term = .branch alts cs) (env : SymEnv) :
    cs = [] ∧ ∀ c q, (c, q) ∈ alts → c.holds env →
      symBottomBodyV2026 q = symBottomBodyV2026 p ∧
      ∃ obs, evalTerminator (symProgStateAboveV2026 base below env p) term
          (some body) =
        MirStepNode.emitStep obs (symProgStateAboveV2026 base below env q) := by
  obtain ⟨hGl, hBor, hProt, hCal, hTr⟩ := hMem
  cases base with
  | mk na gl bo nt ca ti cs0 ac ap np cl fp ex ru =>
    dsimp only at hGl hBor hProt hCal hTr
    subst hGl; subst hBor; subst hProt; subst hCal; subst hTr
    obtain ⟨kind, span⟩ := term
    cases kind with
    | switchInt discr targets =>
      unfold symTerm at h; dsimp only at h
      cases ho : symOperand cfg.body.allocations body.layouts body.localDecls
          p.frame.locals discr with
      | none => rw [ho] at h; nomatch h
      | some r =>
        obtain ⟨v, locals'⟩ := r; rw [ho] at h; dsimp only at h
        cases ha : v.asScalar? with
        | none => rw [ha] at h; nomatch h
        | some a =>
          rw [ha] at h; dsimp only at h
          cases hk : a.asConst? with
          | some sc => rw [hk] at h; nomatch h
          | none =>
            rw [hk] at h; injection h with h1 h2; subst h1; subst h2
            refine ⟨rfl, fun c q hm hh => ?_⟩
            obtain ⟨_, hq⟩ :=
              symSwitchAlts_sound p a locals' targets.otherwise env [] _ c q hm hh
            subst hq
            refine ⟨rfl, .event (a.eval env).bits, ?_⟩
            unfold evalTerminator
            dsimp only [symProgStateAboveV2026, SymFrame.eval, bodyLocalDeclsOf]
            rw [symOperand_bodyCast_sound ho env, symVal_eval_of_asScalar ha env]
            rfl
    | goto _ => nomatch h
    | return_ =>
      unfold symTerm at h; dsimp only at h
      cases h1 : symGet? p.frame.locals 0 with
      | none => rw [h1] at h; cases h
      | some sl =>
        rw [h1] at h
        cases sl with
        | dead => cases h
        | uninit => cases h
        | init w =>
          dsimp only at h
          cases h2 : w.containsUninit with
          | true => rw [h2] at h; cases h
          | false =>
            rw [h2] at h; dsimp only at h
            cases h3 : p.stack with
            | nil => rw [h3] at h; cases h
            | cons c r =>
              rw [h3] at h; dsimp only at h
              cases h4 : c.destination.projection with
              | cons _ _ => rw [h4] at h; cases h
              | nil =>
                rw [h4] at h; dsimp only at h
                cases h5 : symGet? c.frame.locals c.destination.local_ with
                | none => rw [h5] at h; cases h
                | some sl2 =>
                  rw [h5] at h
                  cases sl2 with
                  | dead => cases h
                  | uninit =>
                    dsimp only at h
                    cases h6 : symSet? c.frame.locals c.destination.local_ (.init w) with
                    | none => rw [h6] at h; cases h
                    | some _ => rw [h6] at h; cases h
                  | init _ =>
                    dsimp only at h
                    cases h6 : symSet? c.frame.locals c.destination.local_ (.init w) with
                    | none => rw [h6] at h; cases h
                    | some _ => rw [h6] at h; cases h
    | assert cond _ _ _ =>
      unfold symTerm at h; dsimp only at h
      cases h1 : symOperand cfg.body.allocations body.layouts body.localDecls
          p.frame.locals cond with
      | none => rw [h1] at h; cases h
      | some r =>
        rw [h1] at h; dsimp only at h
        cases h2 : r.1.asScalar? with
        | none => rw [h2] at h; cases h
        | some _ => rw [h2] at h; cases h
    | drop place _ _ =>
      obtain ⟨dloc, dproj⟩ := place
      cases dproj with
      | cons _ _ => nomatch h
      | nil =>
        unfold symTerm at h; dsimp only at h
        cases h1 : symGet? p.frame.locals dloc with
        | none => rw [h1] at h; cases h
        | some sl =>
          rw [h1] at h
          cases sl with
          | dead => cases h
          | uninit =>
            dsimp only at h
            cases h2 : symSet? p.frame.locals dloc .uninit with
            | none => rw [h2] at h; cases h
            | some _ => rw [h2] at h; cases h
          | init _ =>
            dsimp only at h
            cases h2 : symSet? p.frame.locals dloc .uninit with
            | none => rw [h2] at h; cases h
            | some _ => rw [h2] at h; cases h
    | call func argOps dst target _ =>
      cases target with
      | none => nomatch h
      | some _ =>
        unfold symTerm at h; dsimp only at h
        cases h1 : extractCalleeDefPath? func with
        | none => rw [h1] at h; cases h
        | some dp =>
          rw [h1] at h; dsimp only at h
          cases h2 : symOperands cfg.body.allocations body.layouts body.localDecls
              p.frame.locals argOps with
          | none => rw [h2] at h; cases h
          | some r =>
            rw [h2] at h; dsimp only at h
            cases h3 : lookupCallee cfg.callees body.layouts dp
                (extractCalleeTypeArgs func) cfg.body.traitImpls with
            | some _ => rw [h3] at h; cases h
            | none =>
              rw [h3] at h; dsimp only at h
              cases h4 : isDirectExactDivTarget
                  { defPath := dp, typeArgs := extractCalleeTypeArgs func
                    fnSig := none, isIndirect := false } with
              | true => rw [h4] at h; cases h
              | false =>
                rw [h4] at h; dsimp only at h
                cases h5 : classifyRustIntrinsic? dp with
                | none => rw [h5] at h; cases h
                | some k =>
                  rw [h5] at h; dsimp only at h
                  cases h6 : symIntrinsic k
                      { defPath := dp, typeArgs := extractCalleeTypeArgs func
                        fnSig := none, isIndirect := false }
                      body.localDecls body.layouts argOps r.1 with
                  | none => rw [h6] at h; cases h
                  | some rr =>
                    rw [h6] at h; dsimp only at h
                    obtain ⟨dloc, dproj⟩ := dst
                    cases dproj with
                    | cons _ _ => cases h
                    | nil =>
                      dsimp only at h
                      cases h7 : symGet? r.2 dloc with
                      | none => rw [h7] at h; cases h
                      | some sl =>
                        rw [h7] at h
                        cases sl with
                        | dead => cases h
                        | uninit =>
                          dsimp only at h
                          cases h8 : symSet? r.2 dloc (.init (.scalar rr.1)) with
                          | none => rw [h8] at h; cases h
                          | some _ => rw [h8] at h; cases h
                        | init _ =>
                          dsimp only at h
                          cases h8 : symSet? r.2 dloc (.init (.scalar rr.1)) with
                          | none => rw [h8] at h; cases h
                          | some _ => rw [h8] at h; cases h
    | unwindResume => nomatch h
    | unwindTerminate => nomatch h
    | unreachable => nomatch h
    | tailCall _ _ => nomatch h
    | inlineAsm _ _ _ => nomatch h

private theorem symTerm_ret_info {cfg : SymConfig} {p : SymProg}
    {body : CapturedMir} {term : Terminator} {v : SymVal} {fin : SymProg}
    {cs : List SymCond} (h : symTerm cfg p body term = .ret v fin cs) :
    fin = p ∧ cs = [] ∧ term.kind = .return_ ∧ p.stack = [] ∧
      get? p.frame.locals 0 = some (.init v) ∧ v.containsUninit = false := by
  obtain ⟨kind, span⟩ := term
  cases kind with
  | return_ =>
    unfold symTerm at h; dsimp only at h; rw [symGet?_eq] at h
    cases hg : get? p.frame.locals 0 with
    | none => rw [hg] at h; nomatch h
    | some sl =>
      rw [hg] at h
      cases sl with
      | dead => nomatch h
      | uninit => nomatch h
      | init w =>
        dsimp only at h
        cases hu : w.containsUninit with
        | true => rw [hu] at h; nomatch h
        | false =>
          rw [hu] at h; dsimp only at h
          cases hs : p.stack with
          | nil =>
            rw [hs] at h; injection h with h1 h2 h3; subst h1; subst h2; subst h3
            exact ⟨rfl, rfl, rfl, rfl, rfl, hu⟩
          | cons c r =>
            rw [hs] at h; dsimp only at h
            cases h4 : c.destination.projection with
            | cons _ _ => rw [h4] at h; cases h
            | nil =>
              rw [h4] at h; dsimp only at h
              cases h5 : symGet? c.frame.locals c.destination.local_ with
              | none => rw [h5] at h; cases h
              | some sl2 =>
                rw [h5] at h
                cases sl2 with
                | dead => cases h
                | uninit =>
                  dsimp only at h
                  cases h6 : symSet? c.frame.locals c.destination.local_ (.init w) with
                  | none => rw [h6] at h; cases h
                  | some _ => rw [h6] at h; cases h
                | init _ =>
                  dsimp only at h
                  cases h6 : symSet? c.frame.locals c.destination.local_ (.init w) with
                  | none => rw [h6] at h; cases h
                  | some _ => rw [h6] at h; cases h
  | goto _ => nomatch h
  | switchInt discr _ =>
    unfold symTerm at h; dsimp only at h
    cases h1 : symOperand cfg.body.allocations body.layouts body.localDecls
        p.frame.locals discr with
    | none => rw [h1] at h; cases h
    | some r =>
      rw [h1] at h; dsimp only at h
      cases h2 : r.1.asScalar? with
      | none => rw [h2] at h; cases h
      | some a =>
        rw [h2] at h; dsimp only at h
        cases h3 : a.asConst? with
        | none => rw [h3] at h; cases h
        | some _ => rw [h3] at h; cases h
  | assert cond _ _ _ =>
    unfold symTerm at h; dsimp only at h
    cases h1 : symOperand cfg.body.allocations body.layouts body.localDecls
        p.frame.locals cond with
    | none => rw [h1] at h; cases h
    | some r =>
      rw [h1] at h; dsimp only at h
      cases h2 : r.1.asScalar? with
      | none => rw [h2] at h; cases h
      | some _ => rw [h2] at h; cases h
  | drop place _ _ =>
    obtain ⟨dloc, dproj⟩ := place
    cases dproj with
    | cons _ _ => nomatch h
    | nil =>
      unfold symTerm at h; dsimp only at h
      cases h1 : symGet? p.frame.locals dloc with
      | none => rw [h1] at h; cases h
      | some sl =>
        rw [h1] at h
        cases sl with
        | dead => cases h
        | uninit =>
          dsimp only at h
          cases h2 : symSet? p.frame.locals dloc .uninit with
          | none => rw [h2] at h; cases h
          | some _ => rw [h2] at h; cases h
        | init _ =>
          dsimp only at h
          cases h2 : symSet? p.frame.locals dloc .uninit with
          | none => rw [h2] at h; cases h
          | some _ => rw [h2] at h; cases h
  | call func argOps dst target _ =>
    cases target with
    | none => nomatch h
    | some _ =>
      unfold symTerm at h; dsimp only at h
      cases h1 : extractCalleeDefPath? func with
      | none => rw [h1] at h; cases h
      | some dp =>
        rw [h1] at h; dsimp only at h
        cases h2 : symOperands cfg.body.allocations body.layouts body.localDecls
            p.frame.locals argOps with
        | none => rw [h2] at h; cases h
        | some r =>
          rw [h2] at h; dsimp only at h
          cases h3 : lookupCallee cfg.callees body.layouts dp
              (extractCalleeTypeArgs func) cfg.body.traitImpls with
          | some _ => rw [h3] at h; cases h
          | none =>
            rw [h3] at h; dsimp only at h
            cases h4 : isDirectExactDivTarget
                { defPath := dp, typeArgs := extractCalleeTypeArgs func
                  fnSig := none, isIndirect := false } with
            | true => rw [h4] at h; cases h
            | false =>
              rw [h4] at h; dsimp only at h
              cases h5 : classifyRustIntrinsic? dp with
              | none => rw [h5] at h; cases h
              | some k =>
                rw [h5] at h; dsimp only at h
                cases h6 : symIntrinsic k
                    { defPath := dp, typeArgs := extractCalleeTypeArgs func
                      fnSig := none, isIndirect := false }
                    body.localDecls body.layouts argOps r.1 with
                | none => rw [h6] at h; cases h
                | some rr =>
                  rw [h6] at h; dsimp only at h
                  obtain ⟨dloc, dproj⟩ := dst
                  cases dproj with
                  | cons _ _ => cases h
                  | nil =>
                    dsimp only at h
                    cases h7 : symGet? r.2 dloc with
                    | none => rw [h7] at h; cases h
                    | some sl =>
                      rw [h7] at h
                      cases sl with
                      | dead => cases h
                      | uninit =>
                        dsimp only at h
                        cases h8 : symSet? r.2 dloc (.init (.scalar rr.1)) with
                        | none => rw [h8] at h; cases h
                        | some _ => rw [h8] at h; cases h
                      | init _ =>
                        dsimp only at h
                        cases h8 : symSet? r.2 dloc (.init (.scalar rr.1)) with
                        | none => rw [h8] at h; cases h
                        | some _ => rw [h8] at h; cases h
  | unwindResume => nomatch h
  | unwindTerminate => nomatch h
  | unreachable => nomatch h
  | tailCall _ _ => nomatch h
  | inlineAsm _ _ _ => nomatch h

private theorem symProgStep_dispatch_above_stack {cfg : SymConfig}
    (base : Memory) (below : List SavedCallerFrame) {p : SymProg}
    {r : SymStepRes} (h : symProgStep cfg p = r) (hr : r ≠ .stuck)
    (env : SymEnv) :
    ∃ bb, isSupportedPhaseV2026 (p.active.getD cfg.body).phase = true ∧
      get? (p.active.getD cfg.body).basicBlocks p.frame.blockIdx = some bb ∧
      ((∃ stmt f' cs, get? bb.statements p.frame.stmtIdx = some stmt ∧
          symStmt cfg.body.allocations (p.active.getD cfg.body) p.frame stmt =
            some (f', cs) ∧
          r = .step { p with frame := f' } cs ∧
          stepMirFn cfg.body (symProgStateAboveV2026 base below env p) =
            evalStmt (symProgStateAboveV2026 base below env p) stmt
              (p.active.getD cfg.body).localDecls
              (p.active.getD cfg.body).layouts) ∨
        (get? bb.statements p.frame.stmtIdx = none ∧
          Nat.beq p.frame.stmtIdx (length bb.statements) = true ∧
          symTerm cfg p (p.active.getD cfg.body) bb.terminator = r ∧
          stepMirFn cfg.body (symProgStateAboveV2026 base below env p) =
            evalTerminator (symProgStateAboveV2026 base below env p)
              bb.terminator (some (p.active.getD cfg.body)))) := by
  have hStepEq : symProgStep cfg p =
      match (p.active.getD cfg.body).phase with
      | .other _ => .stuck
      | .runtimePostCleanup =>
        match get? (p.active.getD cfg.body).basicBlocks p.frame.blockIdx with
        | none => .stuck
        | some bb =>
          match get? bb.statements p.frame.stmtIdx with
          | some stmt =>
            match symStmt cfg.body.allocations (p.active.getD cfg.body) p.frame stmt with
            | some (f', cs) => .step { p with frame := f' } cs
            | none => .stuck
          | none =>
            if p.frame.stmtIdx == forceLength bb.statements then
              symTerm cfg p (p.active.getD cfg.body) bb.terminator
            else .stuck
      | .runtimeOptimized =>
        match get? (p.active.getD cfg.body).basicBlocks p.frame.blockIdx with
        | none => .stuck
        | some bb =>
          match get? bb.statements p.frame.stmtIdx with
          | some stmt =>
            match symStmt cfg.body.allocations (p.active.getD cfg.body) p.frame stmt with
            | some (f', cs) => .step { p with frame := f' } cs
            | none => .stuck
          | none =>
            if p.frame.stmtIdx == forceLength bb.statements then
              symTerm cfg p (p.active.getD cfg.body) bb.terminator
            else .stuck := by
    unfold symProgStep symProgStepWith
    cases p with
    | mk fr stk act =>
      cases act with
      | none =>
        dsimp only [Option.getD]; rw [forceNatHead_eq, symGet?_eq]
        cases cfg.body.phase with
        | other _ => rfl
        | runtimePostCleanup =>
          cases get? cfg.body.basicBlocks fr.blockIdx with
          | none => rfl
          | some bb => dsimp only; rw [forceNatHead_eq, symGet?_eq]; rfl
        | runtimeOptimized =>
          cases get? cfg.body.basicBlocks fr.blockIdx with
          | none => rfl
          | some bb => dsimp only; rw [forceNatHead_eq, symGet?_eq]; rfl
      | some ab =>
        dsimp only [Option.getD]; rw [forceNatHead_eq, symGet?_eq]
        cases ab.phase with
        | other _ => rfl
        | runtimePostCleanup =>
          cases get? ab.basicBlocks fr.blockIdx with
          | none => rfl
          | some bb => dsimp only; rw [forceNatHead_eq, symGet?_eq]; rfl
        | runtimeOptimized =>
          cases get? ab.basicBlocks fr.blockIdx with
          | none => rfl
          | some bb => dsimp only; rw [forceNatHead_eq, symGet?_eq]; rfl
  rw [hStepEq] at h
  cases hph : (p.active.getD cfg.body).phase with
  | other _ => rw [hph] at h; exact absurd h.symm hr
  | runtimePostCleanup =>
    rw [hph] at h; dsimp only at h
    have hSup : isSupportedPhaseV2026 (p.active.getD cfg.body).phase = true := by
      rw [hph]; rfl
    cases hb : get? (p.active.getD cfg.body).basicBlocks p.frame.blockIdx with
    | none => rw [hb] at h; exact absurd h.symm hr
    | some bb =>
      rw [hb] at h; dsimp only at h
      refine ⟨bb, rfl, rfl, ?_⟩
      cases hs : get? bb.statements p.frame.stmtIdx with
      | some stmt =>
        rw [hs] at h; dsimp only at h
        cases hst : symStmt cfg.body.allocations (p.active.getD cfg.body) p.frame stmt with
        | none => rw [hst] at h; exact absurd h.symm hr
        | some fc =>
          obtain ⟨f', cs⟩ := fc; rw [hst] at h
          exact Or.inl ⟨stmt, f', cs, rfl, hst, h.symm,
            stepMirFn_stmt rfl hSup hb hs⟩
      | none =>
        rw [hs] at h; dsimp only at h; rw [forceLength_eq] at h
        revert h
        refine Anneal.Firewall.ite_eq_elim_imp (fun hLen hTerm => ?_)
          (fun _ hStuck => absurd hStuck.symm hr)
        have hEnd : Nat.beq p.frame.stmtIdx (length bb.statements) = true := by
          have hEq : p.frame.stmtIdx = length bb.statements :=
            of_decide_eq_true hLen
          exact nat_beq_true_of_eq hEq
        exact Or.inr ⟨rfl, hEnd, hTerm, stepMirFn_term rfl hSup hb hs hEnd⟩
  | runtimeOptimized =>
    rw [hph] at h; dsimp only at h
    have hSup : isSupportedPhaseV2026 (p.active.getD cfg.body).phase = true := by
      rw [hph]; rfl
    cases hb : get? (p.active.getD cfg.body).basicBlocks p.frame.blockIdx with
    | none => rw [hb] at h; exact absurd h.symm hr
    | some bb =>
      rw [hb] at h; dsimp only at h
      refine ⟨bb, rfl, rfl, ?_⟩
      cases hs : get? bb.statements p.frame.stmtIdx with
      | some stmt =>
        rw [hs] at h; dsimp only at h
        cases hst : symStmt cfg.body.allocations (p.active.getD cfg.body) p.frame stmt with
        | none => rw [hst] at h; exact absurd h.symm hr
        | some fc =>
          obtain ⟨f', cs⟩ := fc; rw [hst] at h
          exact Or.inl ⟨stmt, f', cs, rfl, hst, h.symm,
            stepMirFn_stmt rfl hSup hb hs⟩
      | none =>
        rw [hs] at h; dsimp only at h; rw [forceLength_eq] at h
        revert h
        refine Anneal.Firewall.ite_eq_elim_imp (fun hLen hTerm => ?_)
          (fun _ hStuck => absurd hStuck.symm hr)
        have hEnd : Nat.beq p.frame.stmtIdx (length bb.statements) = true := by
          have hEq : p.frame.stmtIdx = length bb.statements :=
            of_decide_eq_true hLen
          exact nat_beq_true_of_eq hEq
        exact Or.inr ⟨rfl, hEnd, hTerm, stepMirFn_term rfl hSup hb hs hEnd⟩

/-- Single-step soundness of `symProgStep` above any concrete caller stack
`below`, preserving `symBottomBodyV2026`. -/
theorem symProgStep_v2026_sound_above_stack {cfg : SymConfig} {base : Memory}
    (hMem : SymCallMemCompatV2026 cfg base) (below : List SavedCallerFrame)
    {calleeBody : CapturedMir} {p p' : SymProg} {cs : List SymCond}
    (hBot : symBottomBodyV2026 p = some calleeBody)
    (h : symProgStep cfg p = .step p' cs) (env : SymEnv)
    (hc : condsHold env cs) :
    symBottomBodyV2026 p' = some calleeBody ∧
    v2026Step cfg.body (symProgStateAboveV2026 base below env p) =
      .step (symProgStateAboveV2026 base below env p') := by
  obtain ⟨bb, _, _, hcase⟩ := symProgStep_dispatch_above_stack base below h
    (fun h' => SymStepRes.noConfusion h') env
  rcases hcase with ⟨stmt, f', cs', _, hst, hr, hstep⟩ | ⟨_, _, ht, hstep⟩
  · injection hr with h1 h2; subst h1; subst h2
    refine ⟨hBot, ?_⟩
    unfold v2026Step; rw [hstep, symStmt_sound_above_stack hMem below hst env hc]
    rfl
  · have hScope : p.active = some (p.active.getD cfg.body) ∨ p.stack ≠ [] := by
      cases hStk : p.stack with
      | cons _ _ => exact Or.inr (fun hNil => by cases hNil)
      | nil =>
        refine Or.inl ?_
        unfold symBottomBodyV2026 at hBot
        rw [hStk] at hBot
        dsimp only [List.foldr] at hBot
        rw [hBot]; rfl
    obtain ⟨hBot', obs, hEv⟩ :=
      symTerm_step_sound_above_stack hMem below rfl ht env hc hScope
    refine ⟨hBot'.trans hBot, ?_⟩
    unfold v2026Step; rw [hstep, hEv]
    exact ofV2026MirStepNode_emitStep obs _

/-- Branching step soundness of `symProgStep` above any concrete caller stack
`below`, preserving `symBottomBodyV2026`. -/
theorem symProgStep_branch_sound_above_stack {cfg : SymConfig} {base : Memory}
    (hMem : SymCallMemCompatV2026 cfg base) (below : List SavedCallerFrame)
    {calleeBody : CapturedMir} {p : SymProg} {alts : List (SymCond × SymProg)}
    {cs : List SymCond} (hBot : symBottomBodyV2026 p = some calleeBody)
    (h : symProgStep cfg p = .branch alts cs) (env : SymEnv) :
    cs = [] ∧ ∀ c q, (c, q) ∈ alts → c.holds env →
      symBottomBodyV2026 q = some calleeBody ∧
      v2026Step cfg.body (symProgStateAboveV2026 base below env p) =
        .step (symProgStateAboveV2026 base below env q) := by
  obtain ⟨bb, _, _, hcase⟩ := symProgStep_dispatch_above_stack base below h
    (fun h' => SymStepRes.noConfusion h') env
  rcases hcase with ⟨_, _, _, _, _, hr, _⟩ | ⟨_, _, ht, hstep⟩
  · nomatch hr
  · obtain ⟨hcs, halts⟩ := symTerm_branch_sound_above_stack hMem below ht env
    refine ⟨hcs, fun c q hm hh => ?_⟩
    obtain ⟨hBot', obs, hEv⟩ := halts c q hm hh
    refine ⟨hBot'.trans hBot, ?_⟩
    unfold v2026Step; rw [hstep, hEv]
    exact ofV2026MirStepNode_emitStep obs _

/-- Symbolic `.ret` leaf mounted above `(caller :: restStack)` establishes
`CalleeReturnsV2026 calleeBody caller restStack` with `FramedMemV2026 (fun _ => False)`. -/
theorem symProgStep_calleeReturns_above_stack {cfg : SymConfig}
    {callerMem : Memory} (hMem : SymCallMemCompatV2026 cfg callerMem)
    {calleeBody : CapturedMir} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {p fin : SymProg} {v : SymVal}
    {cs : List SymCond} (hDiv : caller.isDiverging = false)
    (hBot : symBottomBodyV2026 p = some calleeBody)
    (h : symProgStep cfg p = .ret v fin cs) (env : SymEnv) :
    fin = p ∧ cs = [] ∧
      CalleeReturnsV2026 calleeBody caller restStack
        (fun r memD =>
          r = v.eval env ∧ FramedMemV2026 (fun _ => False) callerMem memD ∧
          memD.borrows = [] ∧
          memD = { callerMem with
            callStack := memD.callStack
            activeCallee := memD.activeCallee
            activeProtectors := memD.activeProtectors })
        (symProgStateAboveV2026 callerMem (caller :: restStack) env p) := by
  obtain ⟨bb, hSup, hBB, hcase⟩ :=
    symProgStep_dispatch_above_stack callerMem (caller :: restStack) h
      (fun h' => SymStepRes.noConfusion h') env
  rcases hcase with ⟨_, _, _, _, _, hr, _⟩ | ⟨hSt, hEnd, ht, _⟩
  · nomatch hr
  · obtain ⟨hFin, hCs, hTerm, hStk, hRet, hUninit⟩ := symTerm_ret_info ht
    have hAct : p.active = some calleeBody := by
      unfold symBottomBodyV2026 at hBot
      rw [hStk] at hBot
      exact hBot
    have hCurEq : p.active.getD cfg.body = calleeBody := by rw [hAct]; rfl
    rw [hCurEq] at hSup hBB
    have hBor : callerMem.borrows = [] := hMem.2.1
    have hProt : callerMem.activeProtectors = [] := hMem.2.2.1
    refine ⟨hFin, hCs, bb, v.eval env, hAct, hSup, ?_, hDiv, hBB, hSt, hEnd,
      hTerm, ?_, ?_, ?_, ?_⟩
    · dsimp only [symProgStateAboveV2026]; rw [hStk]; rfl
    · dsimp only [symProgStateAboveV2026, SymFrame.eval]
      rw [get?_symSlotsEval, hRet]; rfl
    · dsimp only [symProgStateAboveV2026]; rw [hBor, hProt]; rfl
    · exact (valueContainsUninit_symVal env v).trans hUninit
    · have hBorPop :
          disableFrameBorrows callerMem.borrows (length (caller :: restStack))
            (length (symSlotsEval env p.frame.locals)) = [] := by
        rw [hBor]; rfl
      refine ⟨rfl,
        FramedMemV2026.of_stack_update (fun _ => False) callerMem _ restStack
          (some caller.callerBody) (restoreCallerProtectors caller),
        hBorPop, ?_⟩
      dsimp only [popCalleeFrameV2026, symProgStateAboveV2026]
      rw [hBor]; rfl

private theorem wpUntilOkV2026_of_symProgRunSteps_calleeReturns
    {cfg : SymConfig} {callerMem : Memory}
    (hMem : SymCallMemCompatV2026 cfg callerMem)
    {calleeBody : CapturedMir} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} (hDiv : caller.isDiverging = false)
    (env : SymEnv) :
    ∀ (k : Nat) {p : SymProg} {v : SymVal} {fin : SymProg} {cs : List SymCond},
      symBottomBodyV2026 p = some calleeBody →
      symProgRunSteps cfg k p = .ret v fin cs →
      condsHold env cs →
      wpUntilOkV2026 cfg.body
        (CalleeReturnsV2026 calleeBody caller restStack
          (fun r memD =>
            r = v.eval env ∧ FramedMemV2026 (fun _ => False) callerMem memD ∧
            memD.borrows = [] ∧
            memD = { callerMem with
              callStack := memD.callStack
              activeCallee := memD.activeCallee
              activeProtectors := memD.activeProtectors }))
        (fun _ => False) k
        (symProgStateAboveV2026 callerMem (caller :: restStack) env p)
  | 0, _, _, _, _, _, hRun, _ => by rw [symProgRunSteps_zero] at hRun; nomatch hRun
  | k + 1, p, v, fin, cs, hBot, hRun, hc => by
    rw [symProgRunSteps_succ] at hRun
    cases hs : symProgStep cfg p with
    | step p₁ cs₁ =>
      rw [hs] at hRun
      obtain ⟨cs₂, h₂, hcs⟩ := addConds_eq_ret hRun
      subst hcs
      have hc' := (condsHold_append env cs₁ cs₂).mp hc
      obtain ⟨hBot₁, hStep⟩ := symProgStep_v2026_sound_above_stack hMem
        (caller :: restStack) hBot hs env hc'.1
      exact wpUntilV2026_step_eq hStep
        (wpUntilOkV2026_of_symProgRunSteps_calleeReturns hMem hDiv env k hBot₁ h₂
          hc'.2)
    | ret v' fin' cs' =>
      rw [hs] at hRun
      injection hRun with h1 h2 h3; subst h1; subst h2; subst h3
      obtain ⟨_, _, hRet⟩ := symProgStep_calleeReturns_above_stack hMem hDiv hBot
        hs env
      exact wpUntilV2026_stop hRet
    | branch _ _ => rw [hs] at hRun; nomatch hRun
    | stuck => rw [hs] at hRun; nomatch hRun

/-- **Forward bridge (straight-line `symProgRunSteps` → `CallSummaryBoundedV2026`)**:
lifts any straight-line symbolic callee execution (`symProgRunSteps cfg k
(symCalleeEntry calleeBody symArgs []) = .ret retVal fin cs`) directly into a
full `CallSummaryBoundedV2026` above EVERY concrete caller frame and rest stack,
with `FramedMemV2026 (fun _ => False)` (`[adv Ep2-A1]`). -/
theorem callSummaryBounded_of_symProgRunStepsV2026 {cfg : SymConfig}
    {calleeBody : CapturedMir} {symArgs : List SymVal} {k : Nat}
    {retVal : SymVal} {fin : SymProg} {cs : List SymCond}
    (hRun : symProgRunSteps cfg k (symCalleeEntry calleeBody symArgs []) =
      .ret retVal fin cs) :
    CallSummaryBoundedV2026 cfg.body calleeBody
      (fun args m =>
        SymCallMemCompatV2026 cfg m ∧
        ∃ env : SymEnv, args = symValsEval env symArgs ∧ condsHold env cs)
      (fun args m r memD =>
        (∃ env', args = symValsEval env' symArgs ∧ condsHold env' cs ∧
          r = retVal.eval env') ∧
        FramedMemV2026 (fun _ => False) m memD ∧
        memD.borrows = [] ∧
        memD = { m with
          callStack := memD.callStack
          activeCallee := memD.activeCallee
          activeProtectors := memD.activeProtectors })
      (fun _ => False) (fun _ => False) (fun _ _ => k) := by
  intro args callerMem caller restStack ⟨hMem, env, hArgs, hc⟩ hDiv _
  subst hArgs
  have hEntry :
      calleeEntryFromSavedV2026 calleeBody (symValsEval env symArgs) caller
        restStack callerMem =
      symProgStateAboveV2026 callerMem (caller :: restStack) env
        (symCalleeEntry calleeBody symArgs []) := by
    unfold calleeEntryFromSavedV2026 calleeFrameV2026 stateV2026 frameV2026
      initLocals symProgStateAboveV2026 symCalleeEntry SymFrame.eval
    rw [symStackEval_nil, List.nil_append,
      symSlotsEval_symInitLocalsAux env 0 calleeBody.localDecls symArgs]
  rw [hEntry]
  have hWp := wpUntilOkV2026_of_symProgRunSteps_calleeReturns
    (restStack := restStack) hMem hDiv env k rfl hRun hc
  exact wpUntilV2026_mono
    (fun _ hs => hs.mono (fun r memD ⟨hR, hFr, hB, hEq⟩ =>
      ⟨⟨env, rfl, hc, hR⟩, hFr, hB, hEq⟩))
    (fun _ h => h) (fun _ h => h) hWp

/-- Forward bridge (straight-line `symProgRunSteps` → `CallSummaryV2026`,
custom relational postcondition `Qret env r`). -/
theorem callSummary_of_symProgRunStepsV2026 {cfg : SymConfig}
    {calleeBody : CapturedMir} {symArgs : List SymVal} {k : Nat}
    {retVal : SymVal} {fin : SymProg} {cs : List SymCond}
    {Pargs : List Value → SymEnv → Prop} {Qret : List Value → Value → Prop}
    (hRun : symProgRunSteps cfg k (symCalleeEntry calleeBody symArgs []) =
      .ret retVal fin cs)
    (hQ : ∀ args env, Pargs args env → args = symValsEval env symArgs →
      condsHold env cs → Qret args (retVal.eval env)) :
    CallSummaryV2026 cfg.body calleeBody
      (fun args m =>
        SymCallMemCompatV2026 cfg m ∧
        ∃ env : SymEnv, Pargs args env ∧ args = symValsEval env symArgs ∧
          condsHold env cs)
      (fun args m r memD =>
        Qret args r ∧ FramedMemV2026 (fun _ => False) m memD ∧
        memD.borrows = [] ∧
        memD = { m with
          callStack := memD.callStack
          activeCallee := memD.activeCallee
          activeProtectors := memD.activeProtectors })
      (fun _ => False) (fun _ => False) := by
  intro args callerMem caller restStack ⟨hMem, env, hP, hArgs, hc⟩ hDiv _
  subst hArgs
  have hEntry :
      calleeEntryFromSavedV2026 calleeBody (symValsEval env symArgs) caller
        restStack callerMem =
      symProgStateAboveV2026 callerMem (caller :: restStack) env
        (symCalleeEntry calleeBody symArgs []) := by
    unfold calleeEntryFromSavedV2026 calleeFrameV2026 stateV2026 frameV2026
      initLocals symProgStateAboveV2026 symCalleeEntry SymFrame.eval
    rw [symStackEval_nil, List.nil_append,
      symSlotsEval_symInitLocalsAux env 0 calleeBody.localDecls symArgs]
  rw [hEntry]
  have hWp := wpUntilOkV2026_of_symProgRunSteps_calleeReturns
    (restStack := restStack) hMem hDiv env k rfl hRun hc
  exact ⟨k, wpUntilV2026_mono
    (fun _ hs => hs.mono (fun r memD ⟨hR, hFr, hB, hEq⟩ =>
      ⟨hR ▸ hQ _ env hP rfl hc, hFr, hB, hEq⟩))
    (fun _ h => h) (fun _ h => h) hWp⟩

/-- Stage-B discharge predicate for lifting a cut-free branching `SymPathTree`
callee (produced by `symProgExecTree cfg [] fuel`) into `CallSummaryV2026`
(`ret` leaves discharge `Qret`; `branch` nodes discharge every enabled edge,
allowing infeasible edges to be pruned via `False.elim`). -/
inductive SymPathTreeRetHoldsV2026 (env : SymEnv) (Qret : Value → Prop) :
    SymPathTree → Prop where
  | ret {v : SymVal} {fin : SymProg} {cs : List SymCond} :
      condsHold env cs → Qret (v.eval env) →
      SymPathTreeRetHoldsV2026 env Qret (.ret v fin cs)
  | branch {alts : List (SymCond × SymPathTree)} {cs : List SymCond} :
      condsHold env cs →
      (∀ c t, (c, t) ∈ alts → c.holds env → SymPathTreeRetHoldsV2026 env Qret t) →
      SymPathTreeRetHoldsV2026 env Qret (.branch alts cs)

theorem SymPathTreeRetHoldsV2026.of_false {env : SymEnv}
    {Qret : Value → Prop} {t : SymPathTree} (h : False) :
    SymPathTreeRetHoldsV2026 env Qret t :=
  False.elim h

private theorem symCallCutOracle_nil (cfg : SymConfig)
    (rootLook : Nat → Option BasicBlockData) (p q : SymProg) :
    symCallCutOracle cfg rootLook [] p q = none := rfl

private theorem symTreeCore_retHolds_pre {cfg : SymConfig} {env : SymEnv}
    {Qret : Value → Prop} :
    ∀ (fuel : Nat) (acc : List SymCond → List SymCond)
      (pre : List SymCond) (p : SymProg),
      (∀ tl, acc tl = pre ++ tl) →
      SymPathTreeRetHoldsV2026 env Qret
        (symTreeCore (symProgStep cfg)
          (symCallCutOracle cfg (symRootLook cfg) []) symNoStop fuel acc p) →
      condsHold env pre
  | 0, _, _, _, _, hHold => by rw [symTreeCore_zero] at hHold; cases hHold
  | fuel + 1, acc, pre, p, hAcc, hHold => by
    rw [symTreeCore_succ] at hHold
    cases hs : symProgStep cfg p with
    | step q cs =>
      rw [hs] at hHold
      dsimp only at hHold
      rw [symCallCutOracle_nil] at hHold
      dsimp only [symNoStop] at hHold
      have hPreCs := symTreeCore_retHolds_pre fuel (fun tl => acc (cs ++ tl))
        (pre ++ cs) q
        (fun tl => (hAcc (cs ++ tl)).trans (List.append_assoc pre cs tl).symm)
        hHold
      exact ((condsHold_append env pre cs).mp hPreCs).1
    | ret v fin cs =>
      rw [hs] at hHold
      dsimp only at hHold
      cases hHold with
      | ret hAccCs _ =>
        rw [hAcc cs] at hAccCs
        exact ((condsHold_append env pre cs).mp hAccCs).1
    | branch alts cs =>
      rw [hs] at hHold
      dsimp only at hHold
      cases hHold with
      | branch hAccCs _ =>
        rw [hAcc cs] at hAccCs
        exact ((condsHold_append env pre cs).mp hAccCs).1
    | stuck => rw [hs] at hHold; dsimp only at hHold; cases hHold

private theorem wpUntilOkV2026_of_symTreeCore_calleeReturns
    {cfg : SymConfig} {callerMem : Memory}
    (hMem : SymCallMemCompatV2026 cfg callerMem)
    {calleeBody : CapturedMir} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} (hDiv : caller.isDiverging = false)
    (env : SymEnv) {Qret : Value → Prop} :
    ∀ (fuel : Nat) (acc : List SymCond → List SymCond)
      (pre : List SymCond) (p : SymProg),
      (∀ tl, acc tl = pre ++ tl) →
      symBottomBodyV2026 p = some calleeBody →
      SymPathTreeRetHoldsV2026 env Qret
        (symTreeCore (symProgStep cfg)
          (symCallCutOracle cfg (symRootLook cfg) []) symNoStop fuel acc p) →
      wpUntilOkV2026 cfg.body
        (CalleeReturnsV2026 calleeBody caller restStack
          (fun r memD =>
            Qret r ∧ FramedMemV2026 (fun _ => False) callerMem memD ∧
            memD.borrows = [] ∧
            memD = { callerMem with
              callStack := memD.callStack
              activeCallee := memD.activeCallee
              activeProtectors := memD.activeProtectors }))
        (fun _ => False) fuel
        (symProgStateAboveV2026 callerMem (caller :: restStack) env p)
  | 0, _, _, _, _, _, hHold => by
    rw [symTreeCore_zero] at hHold
    cases hHold
  | fuel + 1, acc, pre, p, hAcc, hBot, hHold => by
    rw [symTreeCore_succ] at hHold
    cases hs : symProgStep cfg p with
    | step q cs =>
      rw [hs] at hHold
      dsimp only at hHold
      rw [symCallCutOracle_nil] at hHold
      dsimp only [symNoStop] at hHold
      have hPreCs := symTreeCore_retHolds_pre fuel (fun tl => acc (cs ++ tl))
        (pre ++ cs) q
        (fun tl => (hAcc (cs ++ tl)).trans (List.append_assoc pre cs tl).symm)
        hHold
      have hc : condsHold env cs := ((condsHold_append env pre cs).mp hPreCs).2
      obtain ⟨hBotQ, hStepQ⟩ := symProgStep_v2026_sound_above_stack hMem
        (caller :: restStack) hBot hs env hc
      exact wpUntilV2026_step_eq hStepQ
        (wpUntilOkV2026_of_symTreeCore_calleeReturns hMem hDiv env fuel
          (fun tl => acc (cs ++ tl)) (pre ++ cs) q
          (fun tl => (hAcc (cs ++ tl)).trans (List.append_assoc pre cs tl).symm)
          hBotQ hHold)
    | ret v fin cs =>
      rw [hs] at hHold
      dsimp only at hHold
      cases hHold with
      | ret _ hQ =>
        obtain ⟨_, _, hRet⟩ := symProgStep_calleeReturns_above_stack hMem hDiv
          hBot hs env
        exact wpUntilV2026_stop (hRet.mono (fun r memD ⟨hR, hFr, hB, hEq⟩ =>
          ⟨hR ▸ hQ, hFr, hB, hEq⟩))
    | branch alts cs =>
      rw [hs] at hHold
      dsimp only at hHold
      cases hHold with
      | branch _ hAlts =>
        obtain ⟨c, q, hMemAlt, hc⟩ := symProgStep_branch_exhaustive hs env
        obtain ⟨_, hBr⟩ := symProgStep_branch_sound_above_stack hMem
          (caller :: restStack) hBot hs env
        obtain ⟨hBotQ, hStepQ⟩ := hBr c q hMemAlt hc
        have hInTree :
            (c, symTreeResume symNoStop
              (symTreeCore (symProgStep cfg)
                (symCallCutOracle cfg (symRootLook cfg) []) symNoStop fuel
                (fun tl => tl)) q) ∈
              symTreeAlts (symTreeResume symNoStop
                (symTreeCore (symProgStep cfg)
                  (symCallCutOracle cfg (symRootLook cfg) []) symNoStop fuel
                  (fun tl => tl))) alts :=
          symTreeAlts_mem _ hMemAlt
        have hHoldQ := hAlts c _ hInTree hc
        dsimp only [symTreeResume, symNoStop] at hHoldQ
        exact wpUntilV2026_step_eq hStepQ
          (wpUntilOkV2026_of_symTreeCore_calleeReturns hMem hDiv env fuel
            (fun tl => tl) [] q (fun _ => rfl) hBotQ hHoldQ)
    | stuck =>
      rw [hs] at hHold
      dsimp only at hHold
      cases hHold

/-- **Forward bridge (branching `SymTreeV2026` → `CallSummaryBoundedV2026`)**:
lifts ANY cut-free branching `SymPathTree` callee built by
`symProgExecTree cfg [] fuel (symCalleeEntry calleeBody symArgs [])` and
discharged by `SymPathTreeRetHoldsV2026` directly into a full
`CallSummaryBoundedV2026` above EVERY concrete caller frame and rest stack,
with `FramedMemV2026 (fun _ => False)` (`[adv Ep2-A1]`). -/
theorem callSummaryBounded_of_symPathTreeV2026 {cfg : SymConfig}
    {calleeBody : CapturedMir} {symArgs : List SymVal} {fuel : Nat}
    {Pargs : List Value → SymEnv → Prop} {Qret : List Value → Value → Prop}
    (hTree : ∀ args env, Pargs args env → args = symValsEval env symArgs →
      SymPathTreeRetHoldsV2026 env (Qret args)
        (symProgExecTree cfg [] fuel (symCalleeEntry calleeBody symArgs []))) :
    CallSummaryBoundedV2026 cfg.body calleeBody
      (fun args m =>
        SymCallMemCompatV2026 cfg m ∧
        ∃ env : SymEnv, Pargs args env ∧ args = symValsEval env symArgs)
      (fun args m r memD =>
        Qret args r ∧ FramedMemV2026 (fun _ => False) m memD ∧
        memD.borrows = [] ∧
        memD = { m with
          callStack := memD.callStack
          activeCallee := memD.activeCallee
          activeProtectors := memD.activeProtectors })
      (fun _ => False) (fun _ => False) (fun _ _ => fuel) := by
  intro args callerMem caller restStack ⟨hMem, env, hP, hArgs⟩ hDiv _
  subst hArgs
  have hEntry :
      calleeEntryFromSavedV2026 calleeBody (symValsEval env symArgs) caller
        restStack callerMem =
      symProgStateAboveV2026 callerMem (caller :: restStack) env
        (symCalleeEntry calleeBody symArgs []) := by
    unfold calleeEntryFromSavedV2026 calleeFrameV2026 stateV2026 frameV2026
      initLocals symProgStateAboveV2026 symCalleeEntry SymFrame.eval
    rw [symStackEval_nil, List.nil_append,
      symSlotsEval_symInitLocalsAux env 0 calleeBody.localDecls symArgs]
  rw [hEntry]
  exact wpUntilOkV2026_of_symTreeCore_calleeReturns hMem hDiv env fuel
    (fun tl => tl) [] (symCalleeEntry calleeBody symArgs []) (fun _ => rfl) rfl
    (hTree _ env hP rfl)

/-- Forward bridge (branching `SymTreeV2026` → `CallSummaryV2026`). -/
theorem callSummary_of_symPathTreeV2026 {cfg : SymConfig}
    {calleeBody : CapturedMir} {symArgs : List SymVal} {fuel : Nat}
    {Pargs : List Value → SymEnv → Prop} {Qret : List Value → Value → Prop}
    (hTree : ∀ args env, Pargs args env → args = symValsEval env symArgs →
      SymPathTreeRetHoldsV2026 env (Qret args)
        (symProgExecTree cfg [] fuel (symCalleeEntry calleeBody symArgs []))) :
    CallSummaryV2026 cfg.body calleeBody
      (fun args m =>
        SymCallMemCompatV2026 cfg m ∧
        ∃ env : SymEnv, Pargs args env ∧ args = symValsEval env symArgs)
      (fun args m r memD =>
        Qret args r ∧ FramedMemV2026 (fun _ => False) m memD ∧
        memD.borrows = [] ∧
        memD = { m with
          callStack := memD.callStack
          activeCallee := memD.activeCallee
          activeProtectors := memD.activeProtectors })
      (fun _ => False) (fun _ => False) :=
  (callSummaryBounded_of_symPathTreeV2026 hTree).to_summary

/-! ### `MarkerCrateV2026` Bodies as Modular Callees (`[adv Ep2-B1]` / `[adv Ep2-A1]`) -/

/-- `[adv Ep2-A1]` Live-borrow & live-protector modular summary for any body
accepted by `isCanonicalZeroArgUnitBodyV2026`: works above ANY caller holding
arbitrary live protected borrows at depths disjoint from the callee's frame
depth `length m.callStack + 1` (e.g., all caller depths `≤ length m.callStack`)
and ANY `activeProtectors`, preserving `m.borrows` verbatim and establishing
`FramedMemV2026 (fun _ => False)`. -/
theorem callSummaryBounded_of_canonicalUnitMarker_with_borrowsV2026
    (rootBody : CapturedMir) {body : CapturedMir} {expectedPath : DefPath}
    {expectedCanUnwind : Bool}
    (hChk : MarkerCrateV2026.isCanonicalZeroArgUnitBodyV2026 body expectedPath
      expectedCanUnwind = true) :
    CallSummaryBoundedV2026 rootBody body
      (fun args m =>
        args = [] ∧
        BorrowsDisjointFromDepthV2026 (length m.callStack + 1) m.borrows)
      (fun _ m r memD =>
        r = .unit ∧ FramedMemV2026 (fun _ => False) m memD ∧
        memD.borrows = m.borrows ∧
        memD = { m with
          callStack := memD.callStack
          activeCallee := memD.activeCallee
          activeProtectors := memD.activeProtectors })
      (fun _ => False) (fun _ => False) (fun _ _ => 1) := by
  intro args callerMem caller restStack ⟨hArgs, hBor⟩ hDiv hStk
  subst hArgs
  obtain ⟨_, bb₀, _, _, hLocs, hBBsEq, hStsEq, _, _, hTerm, hPhEq⟩ :=
    MarkerCrateV2026.canonicalZeroArgUnit_shape_v2026 hChk
  let memE : Memory :=
    { callerMem with
      callStack := caller :: restStack
      activeCallee := some body }
  have hDepthEq : length memE.callStack = length callerMem.callStack + 1 := by
    dsimp only [memE]
    rw [hStk]
    rfl
  have hBorE : BorrowsDisjointFromDepthV2026 (length memE.callStack) memE.borrows := by
    rw [hDepthEq]
    exact hBor
  have hEntry : calleeEntryFromSavedV2026 body [] caller restStack callerMem =
      stateV2026 (frameV2026 0 0 [.uninit]) memE := by
    show stateV2026 (frameV2026 0 0 (initLocalsAux 0 body.localDecls [])) memE = _
    rw [hLocs]
    rfl
  have hStep0 :=
    MarkerCrateV2026.canonical_zeroArgUnit_assign_step_with_borrows_v2026
      (rootBody := rootBody) hChk memE rfl hBorE
  rw [hEntry]
  refine wpUntilV2026_step_eq hStep0 (wpUntilV2026_stop ?_)
  have hBorPop :
      disableFrameBorrows callerMem.borrows (length (caller :: restStack))
        (length ([.init .unit] : List LocalSlot)) = callerMem.borrows :=
    disableFrameBorrows_eq_of_disjointDepth hBorE
  refine ⟨bb₀, .unit, rfl, by rw [hPhEq]; rfl, rfl, hDiv, by rw [hBBsEq]; rfl,
    by rw [hStsEq]; rfl, by rw [hStsEq]; rfl, hTerm, rfl,
    hasFrameDeallocProtectorConflict_eq_false_of_disjointDepth hBorE, rfl, ?_⟩
  refine ⟨rfl,
    FramedMemV2026.of_stack_update (fun _ => False) callerMem _ restStack
      (some caller.callerBody) (restoreCallerProtectors caller),
    hBorPop, ?_⟩
  dsimp only [popCalleeFrameV2026, stateV2026]
  rw [hBorPop]

/-- `[adv Ep2-B1]` Borrow-free specialization of
`callSummaryBounded_of_canonicalUnitMarker_with_borrowsV2026`. -/
theorem callSummaryBounded_of_canonicalUnitMarkerV2026 (rootBody : CapturedMir)
    {body : CapturedMir} {expectedPath : DefPath} {expectedCanUnwind : Bool}
    (hChk : MarkerCrateV2026.isCanonicalZeroArgUnitBodyV2026 body expectedPath
      expectedCanUnwind = true) :
    CallSummaryBoundedV2026 rootBody body
      (fun args m => args = [] ∧ m.borrows = [] ∧ m.activeProtectors = [])
      (fun _ m r memD =>
        r = .unit ∧ FramedMemV2026 (fun _ => False) m memD ∧
        memD.borrows = [] ∧
        memD = { m with
          callStack := memD.callStack
          activeCallee := memD.activeCallee
          activeProtectors := memD.activeProtectors })
      (fun _ => False) (fun _ => False) (fun _ _ => 1) := by
  intro args callerMem caller restStack ⟨hArgs, hBor, _⟩ hDiv hStk
  have h := callSummaryBounded_of_canonicalUnitMarker_with_borrowsV2026
    rootBody hChk args callerMem caller restStack
    ⟨hArgs, fun _ he => by rw [hBor] at he; cases he⟩ hDiv hStk
  exact wpUntilV2026_mono
    (fun _ hs => hs.mono (fun r memD ⟨hR, hFr, hB, hEq⟩ =>
      ⟨hR, hFr, hB.trans hBor, hEq⟩))
    (fun _ h => h) (fun _ h => h) h

/-! ## Part III: Partial-Correctness `WlpV2026` & Conjunctive WLP+Safety (`#4742` `WlpStepV2`) -/

/-- Fuel-bounded weakest liberal precondition up to a checkpoint `stop` over
`v2026Step body`: running out of fuel or faulting satisfies `wlpUntilV2026`
outright, while every terminal outcome reached before `stop` must satisfy
`post`. Defined via `@Nat.rec` (zero `._unsafe_rec`). -/
def wlpUntilV2026 (body : CapturedMir) (stop : MachineState → Prop)
    (post : MirOutcome → Prop) (fuel : Nat) (s : MachineState) : Prop :=
  @Nat.rec (fun _ => MachineState → Prop)
    (fun _ => True)
    (fun _ ih st =>
      stop st ∨
      match v2026Step body st with
      | .step st' => ih st'
      | .done out => post out
      | .fault _ => True)
    fuel s

/-- Deterministic alias matching `execUntilV2026`. -/
abbrev execWlpUntilV2026 := wlpUntilV2026

/-- Partial correctness up to checkpoint `stop`: `wlpUntilV2026` at every fuel. -/
def WlpV2026 (body : CapturedMir) (stop : MachineState → Prop)
    (post : MirOutcome → Prop) (s : MachineState) : Prop :=
  ∀ fuel : Nat, wlpUntilV2026 body stop post fuel s

theorem wlpUntilV2026_zero_iff {body : CapturedMir}
    {stop : MachineState → Prop} {post : MirOutcome → Prop}
    {s : MachineState} :
    wlpUntilV2026 body stop post 0 s ↔ True :=
  Iff.rfl

theorem wlpUntilV2026_succ_iff {body : CapturedMir}
    {stop : MachineState → Prop} {post : MirOutcome → Prop}
    {fuel : Nat} {s : MachineState} :
    wlpUntilV2026 body stop post (fuel + 1) s ↔
      (stop s ∨
        match v2026Step body s with
        | .step st' => wlpUntilV2026 body stop post fuel st'
        | .done out => post out
        | .fault _ => True) :=
  Iff.rfl

theorem WlpV2026.stop {body : CapturedMir} {stop : MachineState → Prop}
    {post : MirOutcome → Prop} {s : MachineState} (h : stop s) :
    WlpV2026 body stop post s
  | 0 => trivial
  | _ + 1 => Or.inl h

theorem WlpV2026.step_eq {body : CapturedMir} {stop : MachineState → Prop}
    {post : MirOutcome → Prop} {s s' : MachineState}
    (hStep : v2026Step body s = .step s') (h : WlpV2026 body stop post s') :
    WlpV2026 body stop post s
  | 0 => trivial
  | fuel + 1 => by
    refine Or.inr ?_
    rw [hStep]
    exact h fuel

theorem WlpV2026.done_eq {body : CapturedMir} {stop : MachineState → Prop}
    {post : MirOutcome → Prop} {s : MachineState} {out : MirOutcome}
    (hDone : v2026Step body s = .done out) (h : post out) :
    WlpV2026 body stop post s
  | 0 => trivial
  | _ + 1 => by
    refine Or.inr ?_
    rw [hDone]
    exact h

theorem WlpV2026.fault_eq {body : CapturedMir} {stop : MachineState → Prop}
    {post : MirOutcome → Prop} {s : MachineState} {k : V2026StepFault}
    (hFault : v2026Step body s = .fault k) :
    WlpV2026 body stop post s
  | 0 => trivial
  | _ + 1 => by
    refine Or.inr ?_
    rw [hFault]
    exact True.intro

theorem WlpV2026.true_post {body : CapturedMir} {stop : MachineState → Prop}
    {s : MachineState} : WlpV2026 body stop (fun _ => True) s := by
  intro fuel
  induction fuel generalizing s with
  | zero => exact True.intro
  | succ _ ih =>
    refine Or.inr ?_
    cases v2026Step body s with
    | step s' => exact ih
    | done _ => exact True.intro
    | fault _ => exact True.intro

/-- Single-step inversion intro rule for `WlpV2026`: faults satisfy `WlpV2026`
outright. -/
theorem WlpV2026.of_step {body : CapturedMir} {stop : MachineState → Prop}
    {post : MirOutcome → Prop} {s : MachineState}
    (h : match v2026Step body s with
      | .step s' => WlpV2026 body stop post s'
      | .done out => post out
      | .fault _ => True) :
    WlpV2026 body stop post s := by
  revert h
  cases hEv : v2026Step body s with
  | step s' => exact WlpV2026.step_eq hEv
  | done out => exact WlpV2026.done_eq hEv
  | fault k => exact fun _ => WlpV2026.fault_eq hEv

theorem wlpUntilV2026_mono {body : CapturedMir}
    {stop₁ stop₂ : MachineState → Prop} {post₁ post₂ : MirOutcome → Prop}
    (hStop : ∀ s, stop₁ s → stop₂ s) (hPost : ∀ out, post₁ out → post₂ out) :
    ∀ {fuel : Nat} {s : MachineState},
      wlpUntilV2026 body stop₁ post₁ fuel s →
      wlpUntilV2026 body stop₂ post₂ fuel s
  | 0, _, _ => trivial
  | fuel + 1, s, h => by
    cases h with
    | inl hs => exact Or.inl (hStop s hs)
    | inr hr =>
      refine Or.inr ?_
      revert hr
      cases v2026Step body s with
      | step s' => exact wlpUntilV2026_mono hStop hPost
      | done out => exact hPost out
      | fault _ => exact fun _ => trivial

theorem WlpV2026.mono {body : CapturedMir}
    {stop₁ stop₂ : MachineState → Prop} {post₁ post₂ : MirOutcome → Prop}
    (hStop : ∀ s, stop₁ s → stop₂ s) (hPost : ∀ out, post₁ out → post₂ out)
    {s : MachineState} (h : WlpV2026 body stop₁ post₁ s) :
    WlpV2026 body stop₂ post₂ s :=
  fun fuel => wlpUntilV2026_mono hStop hPost (h fuel)

private theorem wlpUntilV2026_bind_aux {body : CapturedMir}
    {mid stop : MachineState → Prop} {post : MirOutcome → Prop}
    (hK : ∀ s', mid s' → WlpV2026 body stop post s') :
    ∀ {fuel : Nat} {s : MachineState},
      wlpUntilV2026 body mid post fuel s → wlpUntilV2026 body stop post fuel s
  | 0, _, _ => trivial
  | fuel + 1, s, h => by
    cases h with
    | inl hm => exact hK s hm (fuel + 1)
    | inr hr =>
      refine Or.inr ?_
      revert hr
      cases v2026Step body s with
      | step s' => exact wlpUntilV2026_bind_aux hK
      | done _ => exact fun h => h
      | fault _ => exact fun _ => trivial

theorem WlpV2026.bind {body : CapturedMir} {mid stop : MachineState → Prop}
    {post : MirOutcome → Prop} {s : MachineState}
    (h : WlpV2026 body mid post s)
    (hK : ∀ s', mid s' → WlpV2026 body stop post s') :
    WlpV2026 body stop post s :=
  fun fuel => wlpUntilV2026_bind_aux hK (h fuel)

private theorem wlpUntilV2026_conj {body : CapturedMir}
    {stop : MachineState → Prop} {post₁ post₂ : MirOutcome → Prop} :
    ∀ {fuel : Nat} {s : MachineState},
      wlpUntilV2026 body stop post₁ fuel s →
      wlpUntilV2026 body stop post₂ fuel s →
      wlpUntilV2026 body stop (fun o => post₁ o ∧ post₂ o) fuel s
  | 0, _, _, _ => trivial
  | fuel + 1, s, h₁, h₂ => by
    cases h₁ with
    | inl hs => exact Or.inl hs
    | inr hr₁ =>
      cases h₂ with
      | inl hs => exact Or.inl hs
      | inr hr₂ =>
        refine Or.inr ?_
        revert hr₁ hr₂
        cases v2026Step body s with
        | step s' => exact wlpUntilV2026_conj
        | done _ => exact fun a b => ⟨a, b⟩
        | fault _ => exact fun _ _ => trivial

theorem WlpV2026.conj {body : CapturedMir} {stop : MachineState → Prop}
    {post₁ post₂ : MirOutcome → Prop} {s : MachineState}
    (h₁ : WlpV2026 body stop post₁ s) (h₂ : WlpV2026 body stop post₂ s) :
    WlpV2026 body stop (fun o => post₁ o ∧ post₂ o) s :=
  fun fuel => wlpUntilV2026_conj (h₁ fuel) (h₂ fuel)

private theorem wlpUntilV2026_loop_aux {body : CapturedMir}
    {Inv Exit : MachineState → Prop} {post : MirOutcome → Prop} (n : Nat)
    (hP : ∀ m, m ≤ n → ∀ s, Inv s → wlpUntilV2026 body Exit post m s) :
    ∀ {fuel : Nat} {s : MachineState}, fuel ≤ n →
      wlpUntilV2026 body (fun s' => Inv s' ∨ Exit s') post fuel s →
      wlpUntilV2026 body Exit post fuel s
  | 0, _, _, _ => trivial
  | fuel + 1, s, hLe, h => by
    cases h with
    | inl hie =>
      cases hie with
      | inl hInv => exact hP (fuel + 1) hLe s hInv
      | inr hExit => exact Or.inl hExit
    | inr hr =>
      refine Or.inr ?_
      revert hr
      cases v2026Step body s with
      | step s' =>
        exact wlpUntilV2026_loop_aux n hP (Nat.le_trans (Nat.le_succ fuel) hLe)
      | done _ => exact fun h => h
      | fault _ => exact fun _ => trivial

/-- Variant-free partial-correctness loop rule (`wlpLoopV2026`): every
non-`Exit` `Inv` state must take at least one productive `v2026Step` before
re-establishing `Inv ∨ Exit` (preventing vacuous 0-step stutters!). -/
theorem wlpLoopV2026 {body : CapturedMir} {Inv Exit : MachineState → Prop}
    {post : MirOutcome → Prop}
    (hStep : ∀ s, Inv s → Exit s ∨
      ∀ fuel, match v2026Step body s with
        | .step s' =>
          wlpUntilV2026 body (fun s'' => Inv s'' ∨ Exit s'') post fuel s'
        | .done out => post out
        | .fault _ => True)
    {s : MachineState} (hInv : Inv s) : WlpV2026 body Exit post s := by
  have hAll : ∀ n, ∀ m, m ≤ n → ∀ s, Inv s →
      wlpUntilV2026 body Exit post m s := by
    intro n
    induction n with
    | zero =>
      intro m hm _ _
      rw [Nat.eq_zero_of_le_zero hm]
      exact True.intro
    | succ n ih =>
      intro m hm s hInv
      cases Nat.lt_or_ge m (n + 1) with
      | inl hLt => exact ih m (Nat.le_of_lt_succ hLt) s hInv
      | inr hGe =>
        have hEq : m = n + 1 := Nat.le_antisymm hm hGe
        subst hEq
        cases hStep s hInv with
        | inl hExit => exact Or.inl hExit
        | inr hNext =>
          refine Or.inr ?_
          have h := hNext n
          revert h
          cases v2026Step body s with
          | step s' => exact wlpUntilV2026_loop_aux n ih (Nat.le_refl n)
          | done _ => exact fun h => h
          | fault _ => exact fun _ => trivial
  exact fun fuel => hAll fuel fuel (Nat.le_refl fuel) s hInv

/-! ### Partial-Correctness Inversion Step Rules Above Arbitrary Caller Stacks -/

/-- Inversion rule for unprojected local assignment `_lid = rv`: all UB,
unsupported, dead-slot, and protector-conflict branches fault and satisfy
`WlpV2026` outright. -/
theorem WlpV2026.assign_local {rootBody curBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {stmt : Statement} {lid : Local}
    {rv : Rvalue} {stop : MachineState → Prop} {post : MirOutcome → Prop}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = some stmt)
    (hKind : stmt.kind = .assign { local_ := lid, projection := [] } rv)
    (hK : ∀ val locals₁ mem₁ locals₂,
      evalRvalue s.frame.locals rv s.memory curBody.localDecls curBody.layouts =
        .ok val locals₁ mem₁ →
      set? locals₁ lid (.init val) = some locals₂ →
      WlpV2026 rootBody stop post
        (advanceStmt s locals₂
          { mem₁ with
            borrows := invalidateConflictingBorrows mem₁.borrows lid .none
              (length mem₁.callStack) })) :
    WlpV2026 rootBody stop post s := by
  refine WlpV2026.of_step ?_
  rw [v2026Step_stmt hCur hPhase hBB hStmt]
  unfold evalStmt
  rw [hKind]
  dsimp only
  cases hRv : evalRvalue s.frame.locals rv s.memory curBody.localDecls
      curBody.layouts with
  | ub => exact True.intro
  | unsupported => exact True.intro
  | ok val locals₁ mem₁ =>
    dsimp only
    cases hGet : get? locals₁ lid with
    | none => exact True.intro
    | some sl =>
      cases sl with
      | dead => exact True.intro
      | uninit =>
        dsimp only
        cases hSet : set? locals₁ lid (.init val) with
        | none => exact True.intro
        | some locals₂ =>
          dsimp only
          cases hP : mem₁.activeProtectors with
          | nil =>
            dsimp only [ofV2026MirStepNode, MirStepNode.step]
            have hK' := hK val locals₁ mem₁ locals₂ hRv hSet
            rw [hP] at hK'
            exact hK'
          | cons ph pt =>
            dsimp only
            cases hasProtectedWriteConflict mem₁.borrows (ph :: pt) lid .none
                .nil 0 0 (length mem₁.callStack) with
            | true => exact True.intro
            | false =>
              dsimp only [ofV2026MirStepNode, MirStepNode.step]
              have hK' := hK val locals₁ mem₁ locals₂ hRv hSet
              rw [hP] at hK'
              exact hK'
      | init _ =>
        dsimp only
        cases hSet : set? locals₁ lid (.init val) with
        | none => exact True.intro
        | some locals₂ =>
          dsimp only
          cases hP : mem₁.activeProtectors with
          | nil =>
            dsimp only [ofV2026MirStepNode, MirStepNode.step]
            have hK' := hK val locals₁ mem₁ locals₂ hRv hSet
            rw [hP] at hK'
            exact hK'
          | cons ph pt =>
            dsimp only
            cases hasProtectedWriteConflict mem₁.borrows (ph :: pt) lid .none
                .nil 0 0 (length mem₁.callStack) with
            | true => exact True.intro
            | false =>
              dsimp only [ofV2026MirStepNode, MirStepNode.step]
              have hK' := hK val locals₁ mem₁ locals₂ hRv hSet
              rw [hP] at hK'
              exact hK'

private theorem evalStmt_assign_unproj_ne_done {s : MachineState}
    {locals₁ : List LocalSlot} {mem₁ : Memory} {lid : Local} {val : Value}
    {out : MirOutcome} :
    ofV2026MirStepNode
      (match set? locals₁ lid (.init val) with
       | .some locals₂ =>
         match mem₁.activeProtectors with
         | .nil =>
           MirStepNode.step (advanceStmt s locals₂
             { mem₁ with
               borrows := invalidateConflictingBorrows mem₁.borrows lid .none
                 (length mem₁.callStack) })
         | ph :: pt =>
           match hasProtectedWriteConflict mem₁.borrows (ph :: pt)
               lid .none .nil 0 0 (length mem₁.callStack) with
           | true => MirStepNode.fail .ub
           | false =>
             MirStepNode.step (advanceStmt s locals₂
               { mem₁ with
                 borrows := invalidateConflictingBorrows mem₁.borrows lid .none
                   (length mem₁.callStack) })
       | .none => MirStepNode.fail .ub) = .done out → False := by
  cases set? locals₁ lid (.init val) with
  | none => intro h; cases h
  | some _ =>
    cases mem₁.activeProtectors with
    | nil => intro h; cases h
    | cons ph pt =>
      dsimp only
      cases hasProtectedWriteConflict mem₁.borrows (ph :: pt)
          lid .none .nil 0 0 (length mem₁.callStack) with
      | true => intro h; cases h
      | false => intro h; cases h

private theorem evalStmt_assign_proj_ne_done {s : MachineState}
    {decls : List LocalDecl} {layouts : LayoutTable} {locals₁ : List LocalSlot}
    {mem₁ : Memory} {lid : Local} {val : Value} {out : MirOutcome}
    (p' : ProjectionElem) (r' : List ProjectionElem) :
    ofV2026MirStepNode
      (let decls' :=
        eraseLeadingOpaqueCastDecls decls layouts lid (p' :: r')
       match get? locals₁ lid with
       | .some (.init rootVal) =>
         match ensureNestedFieldShells rootVal (p' :: r') decls' layouts
             (placeTy decls' layouts { local_ := lid, projection := .nil }) with
         | .none => MirStepNode.fail .ub
         | .some shelledRoot =>
           match writeProjectedForLocal locals₁ decls' layouts
               lid shelledRoot (p' :: r') val with
           | .ok rootVal' =>
             match set? locals₁ lid (.init rootVal') with
             | .some locals₂ =>
               let rlp := resolveBorrowWriteLocalProj decls' layouts
                 locals₁ lid (p' :: r')
               match mem₁.activeProtectors with
               | .nil =>
                 MirStepNode.step (advanceStmt s locals₂
                   { mem₁ with
                     borrows := invalidateConflictingBorrowsAtProj
                       mem₁.borrows lid .none rlp 0 0 (length mem₁.callStack) })
               | ph :: pt =>
                 match hasProtectedWriteConflict mem₁.borrows (ph :: pt)
                     lid .none rlp 0 0 (length mem₁.callStack) with
                 | true => MirStepNode.fail .ub
                 | false =>
                   MirStepNode.step (advanceStmt s locals₂
                     { mem₁ with
                       borrows := invalidateConflictingBorrowsAtProj
                         mem₁.borrows lid .none rlp 0 0 (length mem₁.callStack) })
             | .none => MirStepNode.fail .ub
           | .ub => MirStepNode.fail .ub
           | .unsupported => MirStepNode.unsupported
       | .some .uninit =>
         match uninitFieldWriteShell? decls layouts lid p' r' with
         | .some rootVal =>
           match writeProjectedForLocal locals₁ decls' layouts
               lid rootVal (p' :: r') val with
           | .ok rootVal' =>
             match set? locals₁ lid (.init rootVal') with
             | .some locals₂ =>
               let rlp := resolveBorrowWriteLocalProj decls' layouts
                 locals₁ lid (p' :: r')
               match mem₁.activeProtectors with
               | .nil =>
                 MirStepNode.step (advanceStmt s locals₂
                   { mem₁ with
                     borrows := invalidateConflictingBorrowsAtProj
                       mem₁.borrows lid .none rlp 0 0 (length mem₁.callStack) })
               | ph :: pt =>
                 match hasProtectedWriteConflict mem₁.borrows (ph :: pt)
                     lid .none rlp 0 0 (length mem₁.callStack) with
                 | true => MirStepNode.fail .ub
                 | false =>
                   MirStepNode.step (advanceStmt s locals₂
                     { mem₁ with
                       borrows := invalidateConflictingBorrowsAtProj
                         mem₁.borrows lid .none rlp 0 0 (length mem₁.callStack) })
             | .none => MirStepNode.fail .ub
           | .ub => MirStepNode.fail .ub
           | .unsupported => MirStepNode.unsupported
         | .none => MirStepNode.fail .ub
       | .some .dead => MirStepNode.fail .ub
       | .none => MirStepNode.fail .ub) = .done out → False := by
  dsimp only
  cases get? locals₁ lid with
  | none => intro h; cases h
  | some sl =>
    cases sl with
    | dead => intro h; cases h
    | init rootVal =>
      dsimp only
      cases ensureNestedFieldShells rootVal (p' :: r')
          (eraseLeadingOpaqueCastDecls decls layouts lid (p' :: r'))
          layouts
          (placeTy (eraseLeadingOpaqueCastDecls decls layouts lid (p' :: r'))
            layouts { local_ := lid, projection := .nil }) with
      | none => intro h; cases h
      | some shelled =>
        dsimp only
        cases writeProjectedForLocal locals₁
            (eraseLeadingOpaqueCastDecls decls layouts lid (p' :: r'))
            layouts lid shelled (p' :: r') val with
        | ub => intro h; cases h
        | unsupported => intro h; cases h
        | ok rv' =>
          dsimp only
          cases set? locals₁ lid (.init rv') with
          | none => intro h; cases h
          | some _ =>
            dsimp only
            cases mem₁.activeProtectors with
            | nil => intro h; cases h
            | cons ph pt =>
              dsimp only
              cases hasProtectedWriteConflict mem₁.borrows (ph :: pt)
                  lid .none
                  (resolveBorrowWriteLocalProj
                    (eraseLeadingOpaqueCastDecls decls layouts lid (p' :: r'))
                    layouts locals₁ lid (p' :: r'))
                  0 0 (length mem₁.callStack) with
              | true => intro h; cases h
              | false => intro h; cases h
    | uninit =>
      dsimp only
      cases uninitFieldWriteShell? decls layouts lid p' r' with
      | none => intro h; cases h
      | some rootVal =>
        dsimp only
        cases writeProjectedForLocal locals₁
            (eraseLeadingOpaqueCastDecls decls layouts lid (p' :: r'))
            layouts lid rootVal (p' :: r') val with
        | ub => intro h; cases h
        | unsupported => intro h; cases h
        | ok rv' =>
          dsimp only
          cases set? locals₁ lid (.init rv') with
          | none => intro h; cases h
          | some _ =>
            dsimp only
            cases mem₁.activeProtectors with
            | nil => intro h; cases h
            | cons ph pt =>
              dsimp only
              cases hasProtectedWriteConflict mem₁.borrows (ph :: pt)
                  lid .none
                  (resolveBorrowWriteLocalProj
                    (eraseLeadingOpaqueCastDecls decls layouts lid (p' :: r'))
                    layouts locals₁ lid (p' :: r'))
                  0 0 (length mem₁.callStack) with
              | true => intro h; cases h
              | false => intro h; cases h

private theorem evalStmt_assign_ne_done {s : MachineState} {stmt : Statement}
    {decls : List LocalDecl} {layouts : LayoutTable} {dst : Place}
    {rv : Rvalue} {out : MirOutcome} (hKind : stmt.kind = .assign dst rv)
    (hDone : ofV2026MirStepNode (evalStmt s stmt decls layouts) = .done out) :
    False := by
  unfold evalStmt at hDone
  rw [hKind] at hDone
  dsimp only at hDone
  revert hDone
  cases evalRvalue s.frame.locals rv s.memory decls layouts with
  | ub => intro h; cases h
  | unsupported => intro h; cases h
  | ok val locals₁ mem₁ =>
    dsimp only
    cases hP : dst.projection with
    | nil =>
      dsimp only
      cases get? locals₁ dst.local_ with
      | none => intro h; cases h
      | some sl =>
        cases sl with
        | dead => intro h; cases h
        | uninit => exact evalStmt_assign_unproj_ne_done
        | init _ => exact evalStmt_assign_unproj_ne_done
    | cons p rest =>
      cases p with
      | deref =>
        dsimp only
        cases evalPlaceWrite locals₁ mem₁.borrows dst val mem₁.activeProtectors
            decls layouts mem₁.callStack with
        | ok _ =>
          dsimp only
          cases Bool.or (derefWriteTreeUB locals₁ mem₁.borrows dst)
              (derefWriteUnionProtectorUB decls layouts locals₁ mem₁.borrows
                mem₁.activeProtectors dst rest mem₁.callStack) with
          | true => intro h; cases h
          | false => intro h; cases h
        | unsupported => intro h; cases h
        | ub =>
          dsimp only
          cases mem₁.callStack with
          | nil =>
            dsimp only
            cases mem₁.callerLocals with
            | nil => intro h; cases h
            | cons ch ct =>
              cases evalCallerPlaceWrite locals₁ (ch :: ct) mem₁.borrows
                  dst val mem₁.activeProtectors with
              | ok _ =>
                dsimp only
                cases derefWriteTreeUB locals₁ mem₁.borrows dst with
                | true => intro h; cases h
                | false => intro h; cases h
              | ub => intro h; cases h
              | unsupported => intro h; cases h
          | cons _ _ =>
            dsimp only
            unfold evalForeignFrameDerefWrite
            cases foreignFrameDerefWrite locals₁ mem₁ dst rest val decls layouts with
            | ok _ _ => intro h; cases h
            | ub => intro h; cases h
            | unsupported => intro h; cases h
      | opaqueCast ty =>
        cases stripLeadingOpaqueCast (.opaqueCast ty :: rest) with
        | nil =>
          dsimp only
          cases get? locals₁ dst.local_ with
          | none => intro h; cases h
          | some sl =>
            cases sl with
            | dead => intro h; cases h
            | uninit => exact evalStmt_assign_unproj_ne_done
            | init _ => exact evalStmt_assign_unproj_ne_done
        | cons _ _ => exact evalStmt_assign_proj_ne_done (.opaqueCast ty) rest
      | field fIdx fTy => exact evalStmt_assign_proj_ne_done (.field fIdx fTy) rest
      | index idxLoc => exact evalStmt_assign_proj_ne_done (.index idxLoc) rest
      | constantIndex off minLen fromEnd =>
        exact evalStmt_assign_proj_ne_done (.constantIndex off minLen fromEnd) rest
      | subslice fromIdx toIdx fromEnd =>
        exact evalStmt_assign_proj_ne_done (.subslice fromIdx toIdx fromEnd) rest
      | downcast sym varIdx =>
        exact evalStmt_assign_proj_ne_done (.downcast sym varIdx) rest
      | unwrapUnsafeBinder ty =>
        exact evalStmt_assign_proj_ne_done (.unwrapUnsafeBinder ty) rest

/-- General inversion rule for `.assign dst rv` across all `Place` forms. -/
theorem WlpV2026.assign {rootBody curBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {stmt : Statement} {dst : Place}
    {rv : Rvalue} {stop : MachineState → Prop} {post : MirOutcome → Prop}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = some stmt)
    (hKind : stmt.kind = .assign dst rv)
    (hK : ∀ val locals₁ mem₁ s',
      evalRvalue s.frame.locals rv s.memory curBody.localDecls curBody.layouts =
        .ok val locals₁ mem₁ →
      v2026Step rootBody s = .step s' →
      WlpV2026 rootBody stop post s') :
    WlpV2026 rootBody stop post s := by
  have hStepEq := v2026Step_stmt hCur hPhase hBB hStmt
  cases hRv : evalRvalue s.frame.locals rv s.memory curBody.localDecls
      curBody.layouts with
  | ub =>
    refine WlpV2026.of_step ?_
    rw [hStepEq]; unfold evalStmt; rw [hKind]; dsimp only; rw [hRv]
    exact True.intro
  | unsupported =>
    refine WlpV2026.of_step ?_
    rw [hStepEq]; unfold evalStmt; rw [hKind]; dsimp only; rw [hRv]
    exact True.intro
  | ok val locals₁ mem₁ =>
    cases hStep : v2026Step rootBody s with
    | step s' => exact WlpV2026.step_eq hStep (hK val locals₁ mem₁ s' hRv hStep)
    | fault k => exact WlpV2026.fault_eq hStep
    | done out =>
      rw [hStepEq] at hStep
      exact False.elim (evalStmt_assign_ne_done hKind hStep)

/-- Inversion rule for dereferencing assignment `(*_lid).restProj = rv` in
either the active frame or foreign caller frame: every faulting branch
satisfies `WlpV2026` outright. -/
theorem WlpV2026.assign_deref {rootBody curBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {stmt : Statement} {lid : Local}
    {restProj : List ProjectionElem} {rv : Rvalue}
    {stop : MachineState → Prop} {post : MirOutcome → Prop}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = some stmt)
    (hKind : stmt.kind =
      .assign { local_ := lid, projection := .deref :: restProj } rv)
    (hK : ∀ val locals₁ mem₁ s',
      evalRvalue s.frame.locals rv s.memory curBody.localDecls curBody.layouts =
        .ok val locals₁ mem₁ →
      v2026Step rootBody s = .step s' →
      WlpV2026 rootBody stop post s') :
    WlpV2026 rootBody stop post s :=
  WlpV2026.assign hCur hPhase hBB hStmt hKind hK

/-- Inversion rule for `.storageLive lid` above any caller stack. -/
theorem WlpV2026.storageLive {rootBody curBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {stmt : Statement} {lid : Local}
    {stop : MachineState → Prop} {post : MirOutcome → Prop}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = some stmt)
    (hKind : stmt.kind = .storageLive lid)
    (hK : ∀ locals',
      set? s.frame.locals lid .uninit = some locals' →
      WlpV2026 rootBody stop post
        (advanceStmt s locals'
          { s.memory with
            borrows := disableLocalBorrows s.memory.borrows lid
              (length s.memory.callStack) })) :
    WlpV2026 rootBody stop post s := by
  refine WlpV2026.of_step ?_
  rw [v2026Step_stmt hCur hPhase hBB hStmt]
  unfold evalStmt
  rw [hKind]
  dsimp only
  cases get? s.frame.locals lid with
  | none => exact True.intro
  | some _ =>
    cases hSet : set? s.frame.locals lid .uninit with
    | none => exact True.intro
    | some locals' =>
      dsimp only
      cases hP : s.memory.activeProtectors with
      | nil =>
        dsimp only [ofV2026MirStepNode, MirStepNode.step]
        have hK' := hK locals' hSet
        dsimp only at hK'
        rw [hP] at hK'
        exact hK'
      | cons ph pt =>
        dsimp only
        cases hasProtectedLocalBorrow s.memory.borrows (ph :: pt) lid
            (length s.memory.callStack) with
        | true => exact True.intro
        | false =>
          dsimp only [ofV2026MirStepNode, MirStepNode.step]
          have hK' := hK locals' hSet
          dsimp only at hK'
          rw [hP] at hK'
          exact hK'

/-- Inversion rule for `.storageDead lid` above any caller stack. -/
theorem WlpV2026.storageDead {rootBody curBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {stmt : Statement} {lid : Local}
    {stop : MachineState → Prop} {post : MirOutcome → Prop}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = some stmt)
    (hKind : stmt.kind = .storageDead lid)
    (hK : ∀ locals',
      set? s.frame.locals lid .dead = some locals' →
      WlpV2026 rootBody stop post
        (advanceStmt s locals'
          { s.memory with
            borrows := disableLocalBorrows s.memory.borrows lid
              (length s.memory.callStack) })) :
    WlpV2026 rootBody stop post s := by
  refine WlpV2026.of_step ?_
  rw [v2026Step_stmt hCur hPhase hBB hStmt]
  unfold evalStmt
  rw [hKind]
  dsimp only
  cases get? s.frame.locals lid with
  | none => exact True.intro
  | some _ =>
    cases hSet : set? s.frame.locals lid .dead with
    | none => exact True.intro
    | some locals' =>
      dsimp only
      cases hP : s.memory.activeProtectors with
      | nil =>
        dsimp only [ofV2026MirStepNode, MirStepNode.step]
        have hK' := hK locals' hSet
        dsimp only at hK'
        rw [hP] at hK'
        exact hK'
      | cons ph pt =>
        dsimp only
        cases hasProtectedLocalBorrow s.memory.borrows (ph :: pt) lid
            (length s.memory.callStack) with
        | true => exact True.intro
        | false =>
          dsimp only [ofV2026MirStepNode, MirStepNode.step]
          have hK' := hK locals' hSet
          dsimp only at hK'
          rw [hP] at hK'
          exact hK'

/-- Inversion rule for `.nop` above any caller stack. -/
theorem WlpV2026.nop {rootBody curBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {stmt : Statement}
    {stop : MachineState → Prop} {post : MirOutcome → Prop}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = some stmt)
    (hKind : stmt.kind = .nop)
    (hK : WlpV2026 rootBody stop post (advanceStmt s s.frame.locals)) :
    WlpV2026 rootBody stop post s :=
  WlpV2026.step_eq (v2026Step_nop hCur hPhase hBB hStmt hKind) hK

/-- Inversion rule for `.goto target` above any caller stack. -/
theorem WlpV2026.goto {rootBody curBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {target : BasicBlockIdx}
    {stop : MachineState → Prop} {post : MirOutcome → Prop}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = none)
    (hEnd : Nat.beq s.frame.stmtIdx (length bb.statements) = true)
    (hTerm : bb.terminator.kind = .goto target)
    (hK : WlpV2026 rootBody stop post
      (stateV2026 (headFrameV2026 target s.frame.locals) s.memory)) :
    WlpV2026 rootBody stop post s :=
  WlpV2026.step_eq (v2026Step_goto hCur hPhase hBB hStmt hEnd hTerm) hK

/-- Inversion rule for `.switchInt discr targets` above any caller stack:
non-scalar / faulting discriminant reads satisfy `WlpV2026` outright. -/
theorem WlpV2026.switchInt {rootBody curBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {discr : Operand}
    {targets : SwitchTargets} {stop : MachineState → Prop}
    {post : MirOutcome → Prop}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = none)
    (hEnd : Nat.beq s.frame.stmtIdx (length bb.statements) = true)
    (hTerm : bb.terminator.kind = .switchInt discr targets)
    (hK : ∀ sc locals',
      evalOperandWithBodyCast s.frame.locals discr s.memory.borrows
        s.memory.globals curBody.layouts s.memory.callerLocals
        curBody.localDecls s.memory.callStack = .ok (.scalar sc) locals' →
      WlpV2026 rootBody stop post
        (stateV2026
          (headFrameV2026
            (lookupSwitchTarget sc.bits targets.branches targets.otherwise)
            locals')
          s.memory)) :
    WlpV2026 rootBody stop post s := by
  refine WlpV2026.of_step ?_
  rw [v2026Step_term hCur hPhase hBB hStmt hEnd]
  unfold evalTerminator
  rw [hTerm]
  dsimp only [bodyLocalDeclsOf]
  cases hD : evalOperandWithBodyCast s.frame.locals discr s.memory.borrows
      s.memory.globals curBody.layouts s.memory.callerLocals curBody.localDecls
      s.memory.callStack with
  | ub => exact True.intro
  | unsupported => exact True.intro
  | ok v locals' =>
    cases v with
    | scalar sc => exact hK sc locals' hD
    | unit => exact True.intro
    | ptr _ _ => exact True.intro
    | aggregate _ _ => exact True.intro
    | uninit => exact True.intro

/-- Inversion rule for `.assert cond expected target unwind` above any caller
stack: faulting condition reads satisfy `WlpV2026` outright, matching branch
requires `hK`, and failing assertion unwind requires `hFail` (for non-faulting
unwind actions). -/
theorem WlpV2026.assert {rootBody curBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {cond : Operand}
    {expected : Bool} {target : BasicBlockIdx} {unwind : UnwindAction}
    {stop : MachineState → Prop} {post : MirOutcome → Prop}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = none)
    (hEnd : Nat.beq s.frame.stmtIdx (length bb.statements) = true)
    (hTerm : bb.terminator.kind = .assert cond expected target unwind)
    (hK : ∀ sc locals',
      evalOperandWithBodyCast s.frame.locals cond s.memory.borrows
        s.memory.globals curBody.layouts s.memory.callerLocals
        curBody.localDecls s.memory.callStack = .ok (.scalar sc) locals' →
      Nat.beq sc.bits (match expected with | Bool.true => 1 | Bool.false => 0) =
        true →
      WlpV2026 rootBody stop post
        (stateV2026 (headFrameV2026 target locals') s.memory))
    (hFail : ∀ sc locals',
      evalOperandWithBodyCast s.frame.locals cond s.memory.borrows
        s.memory.globals curBody.layouts s.memory.callerLocals
        curBody.localDecls s.memory.callStack = .ok (.scalar sc) locals' →
      Nat.beq sc.bits (match expected with | Bool.true => 1 | Bool.false => 0) =
        false →
      match applyUnwindAction s locals' s.memory unwind with
      | .running nextState => WlpV2026 rootBody stop post nextState
      | .halted out => post out
      | .faulted _ => True) :
    WlpV2026 rootBody stop post s := by
  refine WlpV2026.of_step ?_
  rw [v2026Step_term hCur hPhase hBB hStmt hEnd]
  unfold evalTerminator
  rw [hTerm]
  dsimp only [bodyLocalDeclsOf]
  cases hC : evalOperandWithBodyCast s.frame.locals cond s.memory.borrows
      s.memory.globals curBody.layouts s.memory.callerLocals curBody.localDecls
      s.memory.callStack with
  | ub => exact True.intro
  | unsupported => exact True.intro
  | ok v locals' =>
    cases v with
    | unit => exact True.intro
    | ptr _ _ => exact True.intro
    | aggregate _ _ => exact True.intro
    | uninit => exact True.intro
    | scalar sc =>
      cases expected with
      | true =>
        dsimp only at hK hFail ⊢
        cases hB : Nat.beq sc.bits 1 with
        | true => exact hK sc locals' hC hB
        | false =>
          have hF := hFail sc locals' hC hB
          revert hF
          cases applyUnwindAction s locals' s.memory unwind with
          | running nextState => exact fun h => h
          | halted out => exact fun h => h
          | faulted _ => exact fun _ => True.intro
      | false =>
        dsimp only at hK hFail ⊢
        cases hB : Nat.beq sc.bits 0 with
        | true => exact hK sc locals' hC hB
        | false =>
          have hF := hFail sc locals' hC hB
          revert hF
          cases applyUnwindAction s locals' s.memory unwind with
          | running nextState => exact fun h => h
          | halted out => exact fun h => h
          | faulted _ => exact fun _ => True.intro

/-- Inversion rule for root-frame `.return_` (`s.memory.callStack = []`):
dealloc-conflict and uninit-value faults satisfy `WlpV2026` outright, while the
normal return exposes the EXACT returned memory with root-frame borrows
disabled (`[adv Ep2-A1]`, enabling stateful `post` predicates on globals,
`callerLocals`, and preserved root referent borrows). -/
theorem WlpV2026.return_top {rootBody curBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {retVal : Value}
    {stop : MachineState → Prop} {post : MirOutcome → Prop}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = none)
    (hEnd : Nat.beq s.frame.stmtIdx (length bb.statements) = true)
    (hTerm : bb.terminator.kind = .return_)
    (hStack : s.memory.callStack = [])
    (hRet : get? s.frame.locals 0 = some (.init retVal))
    (hPost : post (.normal (retVal,
      { s.memory with
        borrows := disableFrameBorrows s.memory.borrows 0
          (length s.frame.locals) }))) :
    WlpV2026 rootBody stop post s := by
  refine WlpV2026.of_step ?_
  rw [v2026Step_term hCur hPhase hBB hStmt hEnd]
  unfold evalTerminator
  rw [hTerm]
  dsimp only
  rw [hRet]
  dsimp only
  rw [hStack]
  dsimp only
  cases hasFrameDeallocProtectorConflict s.memory.borrows
      s.memory.activeProtectors (length ([] : List SavedCallerFrame))
      (length s.frame.locals) with
  | true => exact True.intro
  | false =>
    cases valueContainsUninit retVal with
    | true => exact True.intro
    | false =>
      dsimp only [ofV2026MirStepNode, MirStepNode.retNormal]
      have hMemEq :
          ({ nextAllocId := s.memory.nextAllocId
             globals := s.memory.globals
             borrows := disableFrameBorrows s.memory.borrows
               (length ([] : List SavedCallerFrame)) (length s.frame.locals)
             nextTag := s.memory.nextTag
             callees := s.memory.callees
             traitImpls := s.memory.traitImpls
             callStack := []
             activeCallee := s.memory.activeCallee
             activeProtectors := s.memory.activeProtectors
             nextProtector := s.memory.nextProtector
             callerLocals := s.memory.callerLocals
             fnPtrs := s.memory.fnPtrs
             exposedAllocIds := s.memory.exposedAllocIds
             rootUnwindCeiling := s.memory.rootUnwindCeiling } : Memory) =
          { s.memory with
            borrows := disableFrameBorrows s.memory.borrows 0
              (length s.frame.locals) } := by
        cases hM : s.memory with
        | mk na gl bo nt ca ti cs ac ap np cl fp ex ru =>
          rw [hM] at hStack
          dsimp only at hStack ⊢
          subst hStack
          rfl
      rw [hMemEq]
      exact hPost

/-- Inversion rule for a linked `.call` terminator: every failing resolution,
argument evaluation, or compatibility check faults and satisfies `WlpV2026`
outright, while the linked callee entry frame requires `hK`. -/
theorem WlpV2026.callTerm {rootBody curBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {func : Operand}
    {argOps : List Operand} {dst : Place} {targetBb : BasicBlockIdx}
    {unwind : UnwindAction} {stop : MachineState → Prop}
    {post : MirOutcome → Prop}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = none)
    (hEnd : Nat.beq s.frame.stmtIdx (length bb.statements) = true)
    (hTerm : bb.terminator.kind = .call func argOps dst (some targetBb) unwind)
    (hLinked : ∀ target localsAfterFunc argVals localsAfterArgs,
      resolveCallTarget s func (length argOps) curBody.localDecls
        curBody.layouts = .ok target localsAfterFunc →
      evalOperandsWithBodyCast localsAfterFunc argOps s.memory.borrows
        s.memory.globals curBody.layouts s.memory.callerLocals
        curBody.localDecls s.memory.callStack = .ok argVals localsAfterArgs →
      ∃ calleeBody,
        lookupCallee s.memory.callees curBody.layouts target.defPath
          target.typeArgs s.memory.traitImpls = some calleeBody)
    (hK : ∀ target calleeBody localsAfterFunc argVals localsAfterArgs,
      resolveCallTarget s func (length argOps) curBody.localDecls
        curBody.layouts = .ok target localsAfterFunc →
      evalOperandsWithBodyCast localsAfterFunc argOps s.memory.borrows
        s.memory.globals curBody.layouts s.memory.callerLocals
        curBody.localDecls s.memory.callStack = .ok argVals localsAfterArgs →
      lookupCallee s.memory.callees curBody.layouts target.defPath
        target.typeArgs s.memory.traitImpls = some calleeBody →
      checkCalleeTargetCompatible target calleeBody (length argVals) = true →
      WlpV2026 rootBody stop post
        (pushCalleeFrame s curBody localsAfterArgs dst targetBb calleeBody
          argVals unwind)) :
    WlpV2026 rootBody stop post s := by
  refine WlpV2026.of_step ?_
  rw [v2026Step_term hCur hPhase hBB hStmt hEnd]
  unfold evalTerminator
  rw [hTerm]
  dsimp only [bodyLocalDeclsOf]
  cases hRes : resolveCallTarget s func (length argOps) curBody.localDecls
      curBody.layouts with
  | ub => exact True.intro
  | unsupported => exact True.intro
  | ok target localsAfterFunc =>
    dsimp only
    cases hArgs : evalOperandsWithBodyCast localsAfterFunc argOps
        s.memory.borrows s.memory.globals curBody.layouts s.memory.callerLocals
        curBody.localDecls s.memory.callStack with
    | ub => exact True.intro
    | unsupported => exact True.intro
    | ok argVals localsAfterArgs =>
      dsimp only
      obtain ⟨calleeBody, hCallee⟩ :=
        hLinked target localsAfterFunc argVals localsAfterArgs hRes hArgs
      rw [hCallee]
      dsimp only
      cases hCompat :
          checkCalleeTargetCompatible target calleeBody (length argVals) with
      | false => exact True.intro
      | true =>
        exact hK target calleeBody localsAfterFunc argVals localsAfterArgs
          hRes hArgs hCallee hCompat

/-! ### Partial-Correctness Call Summaries & Return Rules (`CalleeAtReturnV2026`) -/

/-- Partial-correctness callee return checkpoint (`CalleeAtReturnV2026`):
holds when `calleeBody` stands at `.return_` with `_0 = .init retVal`, and `R`
holds whenever deallocation protector and uninit checks pass (without requiring
those checks to pass, since failing checks fault and satisfy `WlpV2026`). -/
def CalleeAtReturnV2026 (calleeBody : CapturedMir) (caller : SavedCallerFrame)
    (restStack : List SavedCallerFrame) (R : Value → Memory → Prop)
    (s : MachineState) : Prop :=
  ∃ (bb : BasicBlockData) (retVal : Value),
    s.memory.activeCallee = some calleeBody ∧
    isSupportedPhaseV2026 calleeBody.phase = true ∧
    s.memory.callStack = caller :: restStack ∧
    get? calleeBody.basicBlocks s.frame.blockIdx = some bb ∧
    get? bb.statements s.frame.stmtIdx = none ∧
    Nat.beq s.frame.stmtIdx (length bb.statements) = true ∧
    bb.terminator.kind = .return_ ∧
    get? s.frame.locals 0 = some (.init retVal) ∧
    (caller.isDiverging = false →
      hasFrameDeallocProtectorConflict s.memory.borrows
        s.memory.activeProtectors (length (caller :: restStack))
        (length s.frame.locals) = false →
      valueContainsUninit retVal = false →
      R retVal (popCalleeFrameV2026 s caller restStack))

/-- Partial-correctness callee summary using `CalleeReturnsV2026`. -/
def CallSummaryWlpV2026 (rootBody calleeBody : CapturedMir)
    (P : List Value → Memory → Prop)
    (Q : List Value → Memory → Value → Memory → Prop)
    (post : MirOutcome → Prop) : Prop :=
  ∀ (args : List Value) (callerMem : Memory) (caller : SavedCallerFrame)
    (restStack : List SavedCallerFrame),
    P args callerMem →
    caller.isDiverging = false →
    callerMem.callStack = restStack →
    WlpV2026 rootBody
      (CalleeReturnsV2026 calleeBody caller restStack (Q args callerMem)) post
      (calleeEntryFromSavedV2026 calleeBody args caller restStack callerMem)

/-- Partial-correctness callee summary using `CalleeAtReturnV2026`. -/
def CallSummaryAtV2026 (rootBody calleeBody : CapturedMir)
    (P : List Value → Memory → Prop)
    (Q : List Value → Memory → Value → Memory → Prop)
    (post : MirOutcome → Prop) : Prop :=
  ∀ (args : List Value) (callerMem : Memory) (caller : SavedCallerFrame)
    (restStack : List SavedCallerFrame),
    P args callerMem →
    callerMem.callStack = restStack →
    WlpV2026 rootBody
      (CalleeAtReturnV2026 calleeBody caller restStack (Q args callerMem)) post
      (calleeEntryFromSavedV2026 calleeBody args caller restStack callerMem)

theorem CallSummaryAtV2026.mono {rootBody calleeBody : CapturedMir}
    {P : List Value → Memory → Prop}
    {Q : List Value → Memory → Value → Memory → Prop}
    {post post' : MirOutcome → Prop}
    (h : CallSummaryAtV2026 rootBody calleeBody P Q post)
    (hPost : ∀ o, post o → post' o) :
    CallSummaryAtV2026 rootBody calleeBody P Q post' :=
  fun args m caller rest hP hStk =>
    WlpV2026.mono (fun _ hs => hs) hPost (h args m caller rest hP hStk)

/-- Return half of a partial-correctness call (`CalleeReturnsV2026`): a
destination write that faults satisfies `WlpV2026` outright. -/
theorem WlpV2026.returnTo {rootBody calleeBody : CapturedMir}
    {caller : SavedCallerFrame} {restStack : List SavedCallerFrame}
    {R : Value → Memory → Prop} {stop : MachineState → Prop}
    {post : MirOutcome → Prop} {s : MachineState}
    (hSum : WlpV2026 rootBody
      (CalleeReturnsV2026 calleeBody caller restStack R) post s)
    (hCont : ∀ retVal memD locals2 mem2,
      R retVal memD →
      PoppedCallerMemV2026 caller restStack memD →
      writeReturnDestination caller.frame.locals memD caller.destination retVal
        caller.callerBody.localDecls caller.callerBody.layouts =
        .ok locals2 mem2 →
      WlpV2026 rootBody stop post
        (stateV2026 (headFrameV2026 caller.returnTarget locals2) mem2)) :
    WlpV2026 rootBody stop post s := by
  refine WlpV2026.bind hSum (fun sRet hs => ?_)
  obtain ⟨bb, retVal, hAct, hPh, hStk, hDiv, hBB, hSt, hEnd, hTerm, hRet,
    hProt, hInit, hR⟩ := hs
  have hStep := v2026Step_returnToCaller (rootBody := rootBody) hAct hPh hBB
    hSt hEnd hTerm hStk hDiv hRet hProt hInit
  cases hW : writeReturnDestination caller.frame.locals
      (popCalleeFrameV2026 sRet caller restStack) caller.destination retVal
      caller.callerBody.localDecls caller.callerBody.layouts with
  | ok locals2 mem2 =>
    rw [hW] at hStep
    exact WlpV2026.step_eq hStep
      (hCont retVal _ locals2 mem2 hR
        (poppedCallerMemV2026_popCalleeFrame sRet caller restStack) hW)
  | ub =>
    rw [hW] at hStep
    exact WlpV2026.fault_eq hStep
  | unsupported =>
    rw [hW] at hStep
    exact WlpV2026.fault_eq hStep

/-- Return half of a partial-correctness call (`CalleeAtReturnV2026`):
protector conflicts, diverging callers, uninit returns, and failing destination
writes all fault and satisfy `WlpV2026` outright. -/
theorem WlpV2026.returnToAt {rootBody calleeBody : CapturedMir}
    {caller : SavedCallerFrame} {restStack : List SavedCallerFrame}
    {R : Value → Memory → Prop} {stop : MachineState → Prop}
    {post : MirOutcome → Prop} {s : MachineState}
    (hSum : WlpV2026 rootBody
      (CalleeAtReturnV2026 calleeBody caller restStack R) post s)
    (hCont : ∀ retVal memD locals2 mem2,
      R retVal memD →
      PoppedCallerMemV2026 caller restStack memD →
      writeReturnDestination caller.frame.locals memD caller.destination retVal
        caller.callerBody.localDecls caller.callerBody.layouts =
        .ok locals2 mem2 →
      WlpV2026 rootBody stop post
        (stateV2026 (headFrameV2026 caller.returnTarget locals2) mem2)) :
    WlpV2026 rootBody stop post s := by
  refine WlpV2026.bind hSum (fun sRet hs => ?_)
  obtain ⟨bb, retVal, hAct, hPh, hStk, hBB, hSt, hEnd, hTerm, hRet, hR⟩ := hs
  have hCur : activeBodyV2026 rootBody sRet = calleeBody := by
    change sRet.memory.activeCallee.getD rootBody = calleeBody
    rw [hAct]
    rfl
  refine WlpV2026.of_step ?_
  rw [v2026Step_term hCur hPh hBB hSt hEnd]
  unfold evalTerminator
  rw [hTerm]
  dsimp only
  rw [hRet]
  dsimp only
  rw [hStk]
  dsimp only
  cases hProt : hasFrameDeallocProtectorConflict sRet.memory.borrows
      sRet.memory.activeProtectors (length (caller :: restStack))
      (length sRet.frame.locals) with
  | true => exact True.intro
  | false =>
    dsimp only
    cases hDiv : caller.isDiverging with
    | true => exact True.intro
    | false =>
      dsimp only
      cases hInit : valueContainsUninit retVal with
      | true => exact True.intro
      | false =>
        dsimp only
        cases hW : writeReturnDestination caller.frame.locals
            { sRet.memory with
              borrows := disableFrameBorrows sRet.memory.borrows
                (length (caller :: restStack)) (length sRet.frame.locals)
              callStack := restStack
              activeCallee := some caller.callerBody
              activeProtectors := restoreCallerProtectors caller }
            caller.destination retVal caller.callerBody.localDecls
            caller.callerBody.layouts with
        | ub => exact True.intro
        | unsupported => exact True.intro
        | ok locals2 mem2 =>
          exact hCont retVal (popCalleeFrameV2026 sRet caller restStack)
            locals2 mem2 (hR hDiv hProt hInit)
            (poppedCallerMemV2026_popCalleeFrame sRet caller restStack) hW

/-- Full partial-correctness call composition (`WlpV2026.call`). -/
theorem WlpV2026.call {rootBody calleeBody : CapturedMir}
    {s : MachineState} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {callerMem : Memory}
    {argVals : List Value} {R : Value → Memory → Prop}
    {stop : MachineState → Prop} {post : MirOutcome → Prop}
    (hCall : v2026Step rootBody s =
      .step (calleeEntryFromSavedV2026 calleeBody argVals caller restStack
        callerMem))
    (hSum : WlpV2026 rootBody
      (CalleeReturnsV2026 calleeBody caller restStack R) post
      (calleeEntryFromSavedV2026 calleeBody argVals caller restStack callerMem))
    (hCont : ∀ retVal memD locals2 mem2,
      R retVal memD →
      PoppedCallerMemV2026 caller restStack memD →
      writeReturnDestination caller.frame.locals memD caller.destination retVal
        caller.callerBody.localDecls caller.callerBody.layouts =
        .ok locals2 mem2 →
      WlpV2026 rootBody stop post
        (stateV2026 (headFrameV2026 caller.returnTarget locals2) mem2)) :
    WlpV2026 rootBody stop post s :=
  WlpV2026.step_eq hCall (WlpV2026.returnTo hSum hCont)

/-- Full partial-correctness call composition from `CallSummaryWlpV2026`. -/
theorem WlpV2026.call_of_summary {rootBody calleeBody : CapturedMir}
    {s : MachineState} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {callerMem : Memory}
    {argVals : List Value} {P : List Value → Memory → Prop}
    {Q : List Value → Memory → Value → Memory → Prop}
    {stop : MachineState → Prop} {post : MirOutcome → Prop}
    (hSummary : CallSummaryWlpV2026 rootBody calleeBody P Q post)
    (hPre : P argVals callerMem)
    (hNonDiv : caller.isDiverging = false)
    (hStk : callerMem.callStack = restStack)
    (hCall : v2026Step rootBody s =
      .step (calleeEntryFromSavedV2026 calleeBody argVals caller restStack
        callerMem))
    (hCont : ∀ retVal memD locals2 mem2,
      Q argVals callerMem retVal memD →
      PoppedCallerMemV2026 caller restStack memD →
      writeReturnDestination caller.frame.locals memD caller.destination retVal
        caller.callerBody.localDecls caller.callerBody.layouts =
        .ok locals2 mem2 →
      WlpV2026 rootBody stop post
        (stateV2026 (headFrameV2026 caller.returnTarget locals2) mem2)) :
    WlpV2026 rootBody stop post s :=
  WlpV2026.call hCall
    (hSummary argVals callerMem caller restStack hPre hNonDiv hStk) hCont

/-- Full partial-correctness call composition from `CallSummaryAtV2026`. -/
theorem WlpV2026.call_of_summaryAt {rootBody calleeBody : CapturedMir}
    {s : MachineState} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {callerMem : Memory}
    {argVals : List Value} {P : List Value → Memory → Prop}
    {Q : List Value → Memory → Value → Memory → Prop}
    {stop : MachineState → Prop} {post : MirOutcome → Prop}
    (hSummary : CallSummaryAtV2026 rootBody calleeBody P Q post)
    (hPre : P argVals callerMem)
    (hStk : callerMem.callStack = restStack)
    (hCall : v2026Step rootBody s =
      .step (calleeEntryFromSavedV2026 calleeBody argVals caller restStack
        callerMem))
    (hCont : ∀ retVal memD locals2 mem2,
      Q argVals callerMem retVal memD →
      PoppedCallerMemV2026 caller restStack memD →
      writeReturnDestination caller.frame.locals memD caller.destination retVal
        caller.callerBody.localDecls caller.callerBody.layouts =
        .ok locals2 mem2 →
      WlpV2026 rootBody stop post
        (stateV2026 (headFrameV2026 caller.returnTarget locals2) mem2)) :
    WlpV2026 rootBody stop post s :=
  WlpV2026.step_eq hCall
    (WlpV2026.returnToAt (hSummary argVals callerMem caller restStack hPre hStk)
      hCont)

/-! ### `&mut`-Argument-Aware Partial-Correctness Call Summaries (`[adv Ep2-A2]`) -/

/-- Partial-correctness `&mut`-aware callee return checkpoint: exposes the
CURRENT saved caller frame `caller'` and rest stack `rest'` at `.return_`,
requiring `R` only when diverging/protector/uninit checks pass (faulting
checks satisfy `WlpV2026` outright). -/
def CalleeAtReturnMutV2026 (calleeBody : CapturedMir)
    (R : SavedCallerFrame → List SavedCallerFrame → Value → Memory → Prop)
    (s : MachineState) : Prop :=
  ∃ (bb : BasicBlockData) (retVal : Value) (caller' : SavedCallerFrame)
    (rest' : List SavedCallerFrame),
    s.memory.activeCallee = some calleeBody ∧
    isSupportedPhaseV2026 calleeBody.phase = true ∧
    s.memory.callStack = caller' :: rest' ∧
    get? calleeBody.basicBlocks s.frame.blockIdx = some bb ∧
    get? bb.statements s.frame.stmtIdx = none ∧
    Nat.beq s.frame.stmtIdx (length bb.statements) = true ∧
    bb.terminator.kind = .return_ ∧
    get? s.frame.locals 0 = some (.init retVal) ∧
    (caller'.isDiverging = false →
      hasFrameDeallocProtectorConflict s.memory.borrows
        s.memory.activeProtectors (length (caller' :: rest'))
        (length s.frame.locals) = false →
      valueContainsUninit retVal = false →
      R caller' rest' retVal (popCalleeFrameV2026 s caller' rest'))

/-- Every pinned `CalleeAtReturnV2026` checkpoint is a `&mut`-aware checkpoint. -/
theorem CalleeAtReturnV2026.to_mut {calleeBody : CapturedMir}
    {caller : SavedCallerFrame} {restStack : List SavedCallerFrame}
    {R : Value → Memory → Prop} {s : MachineState}
    (h : CalleeAtReturnV2026 calleeBody caller restStack R s) :
    CalleeAtReturnMutV2026 calleeBody
      (fun c' r' v m => c' = caller ∧ r' = restStack ∧ R v m) s :=
  let ⟨bb, r, h1, h2, h3, h4, h5, h6, h7, h8, hR⟩ := h
  ⟨bb, r, caller, restStack, h1, h2, h3, h4, h5, h6, h7, h8,
    fun hDiv hProt hInit => ⟨rfl, rfl, hR hDiv hProt hInit⟩⟩

/-- Partial-correctness `&mut`-aware callee summary using `CalleeReturnsMutV2026`. -/
def CallSummaryWlpMutV2026 (rootBody calleeBody : CapturedMir)
    (P : List Value → SavedCallerFrame → Memory → Prop)
    (Q : List Value → SavedCallerFrame → Memory →
      SavedCallerFrame → List SavedCallerFrame → Value → Memory → Prop)
    (post : MirOutcome → Prop) : Prop :=
  ∀ (args : List Value) (callerMem : Memory) (caller : SavedCallerFrame)
    (restStack : List SavedCallerFrame),
    P args caller callerMem →
    caller.isDiverging = false →
    callerMem.callStack = restStack →
    WlpV2026 rootBody
      (CalleeReturnsMutV2026 calleeBody (Q args caller callerMem)) post
      (calleeEntryFromSavedV2026 calleeBody args caller restStack callerMem)

/-- Partial-correctness `&mut`-aware callee summary using `CalleeAtReturnMutV2026`. -/
def CallSummaryAtMutV2026 (rootBody calleeBody : CapturedMir)
    (P : List Value → SavedCallerFrame → Memory → Prop)
    (Q : List Value → SavedCallerFrame → Memory →
      SavedCallerFrame → List SavedCallerFrame → Value → Memory → Prop)
    (post : MirOutcome → Prop) : Prop :=
  ∀ (args : List Value) (callerMem : Memory) (caller : SavedCallerFrame)
    (restStack : List SavedCallerFrame),
    P args caller callerMem →
    callerMem.callStack = restStack →
    WlpV2026 rootBody
      (CalleeAtReturnMutV2026 calleeBody (Q args caller callerMem)) post
      (calleeEntryFromSavedV2026 calleeBody args caller restStack callerMem)

theorem CallSummaryAtMutV2026.mono {rootBody calleeBody : CapturedMir}
    {P : List Value → SavedCallerFrame → Memory → Prop}
    {Q : List Value → SavedCallerFrame → Memory →
      SavedCallerFrame → List SavedCallerFrame → Value → Memory → Prop}
    {post post' : MirOutcome → Prop}
    (h : CallSummaryAtMutV2026 rootBody calleeBody P Q post)
    (hPost : ∀ o, post o → post' o) :
    CallSummaryAtMutV2026 rootBody calleeBody P Q post' :=
  fun args m caller rest hP hStk =>
    WlpV2026.mono (fun _ hs => hs) hPost (h args m caller rest hP hStk)

theorem CallSummaryAtV2026.to_mut {rootBody calleeBody : CapturedMir}
    {P : List Value → Memory → Prop}
    {Q : List Value → Memory → Value → Memory → Prop}
    {post : MirOutcome → Prop}
    (h : CallSummaryAtV2026 rootBody calleeBody P Q post) :
    CallSummaryAtMutV2026 rootBody calleeBody (fun a _ m => P a m)
      (fun a c m c' r' v m' => c' = c ∧ r' = m.callStack ∧ Q a m v m') post := by
  intro args m caller rest hP hStk
  have hw := h args m caller rest hP hStk
  subst hStk
  exact WlpV2026.mono (fun _ hs => hs.to_mut) (fun _ hp => hp) hw

/-- Return half of a partial-correctness `&mut` call (`CalleeReturnsMutV2026`). -/
theorem WlpV2026.returnToMut {rootBody calleeBody : CapturedMir}
    {R : SavedCallerFrame → List SavedCallerFrame → Value → Memory → Prop}
    {stop : MachineState → Prop} {post : MirOutcome → Prop} {s : MachineState}
    (hSum : WlpV2026 rootBody (CalleeReturnsMutV2026 calleeBody R) post s)
    (hCont : ∀ caller' rest' retVal memD locals2 mem2,
      R caller' rest' retVal memD →
      PoppedCallerMemV2026 caller' rest' memD →
      writeReturnDestination caller'.frame.locals memD caller'.destination
        retVal caller'.callerBody.localDecls caller'.callerBody.layouts =
        .ok locals2 mem2 →
      WlpV2026 rootBody stop post
        (stateV2026 (headFrameV2026 caller'.returnTarget locals2) mem2)) :
    WlpV2026 rootBody stop post s := by
  refine WlpV2026.bind hSum (fun sRet hs => ?_)
  obtain ⟨bb, retVal, c', r', hAct, hPh, hStk, hDiv, hBB, hSt, hEnd, hTerm,
    hRet, hProt, hInit, hR⟩ := hs
  have hStep := v2026Step_returnToCaller (rootBody := rootBody) hAct hPh hBB
    hSt hEnd hTerm hStk hDiv hRet hProt hInit
  cases hW : writeReturnDestination c'.frame.locals
      (popCalleeFrameV2026 sRet c' r') c'.destination retVal
      c'.callerBody.localDecls c'.callerBody.layouts with
  | ok locals2 mem2 =>
    rw [hW] at hStep
    exact WlpV2026.step_eq hStep
      (hCont c' r' retVal _ locals2 mem2 hR
        (poppedCallerMemV2026_popCalleeFrame sRet c' r') hW)
  | ub =>
    rw [hW] at hStep
    exact WlpV2026.fault_eq hStep
  | unsupported =>
    rw [hW] at hStep
    exact WlpV2026.fault_eq hStep

/-- Return half of a partial-correctness `&mut` call (`CalleeAtReturnMutV2026`). -/
theorem WlpV2026.returnToAtMut {rootBody calleeBody : CapturedMir}
    {R : SavedCallerFrame → List SavedCallerFrame → Value → Memory → Prop}
    {stop : MachineState → Prop} {post : MirOutcome → Prop} {s : MachineState}
    (hSum : WlpV2026 rootBody (CalleeAtReturnMutV2026 calleeBody R) post s)
    (hCont : ∀ caller' rest' retVal memD locals2 mem2,
      R caller' rest' retVal memD →
      PoppedCallerMemV2026 caller' rest' memD →
      writeReturnDestination caller'.frame.locals memD caller'.destination
        retVal caller'.callerBody.localDecls caller'.callerBody.layouts =
        .ok locals2 mem2 →
      WlpV2026 rootBody stop post
        (stateV2026 (headFrameV2026 caller'.returnTarget locals2) mem2)) :
    WlpV2026 rootBody stop post s := by
  refine WlpV2026.bind hSum (fun sRet hs => ?_)
  obtain ⟨bb, retVal, c', r', hAct, hPh, hStk, hBB, hSt, hEnd, hTerm, hRet,
    hR⟩ := hs
  have hCur : activeBodyV2026 rootBody sRet = calleeBody := by
    change sRet.memory.activeCallee.getD rootBody = calleeBody
    rw [hAct]
    rfl
  refine WlpV2026.of_step ?_
  rw [v2026Step_term hCur hPh hBB hSt hEnd]
  unfold evalTerminator
  rw [hTerm]
  dsimp only
  rw [hRet]
  dsimp only
  rw [hStk]
  dsimp only
  cases hProt : hasFrameDeallocProtectorConflict sRet.memory.borrows
      sRet.memory.activeProtectors (length (c' :: r'))
      (length sRet.frame.locals) with
  | true => exact True.intro
  | false =>
    dsimp only
    cases hDiv : c'.isDiverging with
    | true => exact True.intro
    | false =>
      dsimp only
      cases hInit : valueContainsUninit retVal with
      | true => exact True.intro
      | false =>
        dsimp only
        cases hW : writeReturnDestination c'.frame.locals
            { sRet.memory with
              borrows := disableFrameBorrows sRet.memory.borrows
                (length (c' :: r')) (length sRet.frame.locals)
              callStack := r'
              activeCallee := some c'.callerBody
              activeProtectors := restoreCallerProtectors c' }
            c'.destination retVal c'.callerBody.localDecls
            c'.callerBody.layouts with
        | ub => exact True.intro
        | unsupported => exact True.intro
        | ok locals2 mem2 =>
          exact hCont c' r' retVal (popCalleeFrameV2026 sRet c' r')
            locals2 mem2 (hR hDiv hProt hInit)
            (poppedCallerMemV2026_popCalleeFrame sRet c' r') hW

/-- Full partial-correctness `&mut` call composition (`WlpV2026.call_mut`). -/
theorem WlpV2026.call_mut {rootBody calleeBody : CapturedMir}
    {s : MachineState} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {callerMem : Memory}
    {argVals : List Value}
    {R : SavedCallerFrame → List SavedCallerFrame → Value → Memory → Prop}
    {stop : MachineState → Prop} {post : MirOutcome → Prop}
    (hCall : v2026Step rootBody s =
      .step (calleeEntryFromSavedV2026 calleeBody argVals caller restStack
        callerMem))
    (hSum : WlpV2026 rootBody (CalleeReturnsMutV2026 calleeBody R) post
      (calleeEntryFromSavedV2026 calleeBody argVals caller restStack callerMem))
    (hCont : ∀ caller' rest' retVal memD locals2 mem2,
      R caller' rest' retVal memD →
      PoppedCallerMemV2026 caller' rest' memD →
      writeReturnDestination caller'.frame.locals memD caller'.destination
        retVal caller'.callerBody.localDecls caller'.callerBody.layouts =
        .ok locals2 mem2 →
      WlpV2026 rootBody stop post
        (stateV2026 (headFrameV2026 caller'.returnTarget locals2) mem2)) :
    WlpV2026 rootBody stop post s :=
  WlpV2026.step_eq hCall (WlpV2026.returnToMut hSum hCont)

/-- Full partial-correctness `&mut` call composition from `CallSummaryWlpMutV2026`. -/
theorem WlpV2026.call_of_summaryMut {rootBody calleeBody : CapturedMir}
    {s : MachineState} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {callerMem : Memory}
    {argVals : List Value}
    {P : List Value → SavedCallerFrame → Memory → Prop}
    {Q : List Value → SavedCallerFrame → Memory →
      SavedCallerFrame → List SavedCallerFrame → Value → Memory → Prop}
    {stop : MachineState → Prop} {post : MirOutcome → Prop}
    (hSummary : CallSummaryWlpMutV2026 rootBody calleeBody P Q post)
    (hPre : P argVals caller callerMem)
    (hNonDiv : caller.isDiverging = false)
    (hStk : callerMem.callStack = restStack)
    (hCall : v2026Step rootBody s =
      .step (calleeEntryFromSavedV2026 calleeBody argVals caller restStack
        callerMem))
    (hCont : ∀ caller' rest' retVal memD locals2 mem2,
      Q argVals caller callerMem caller' rest' retVal memD →
      PoppedCallerMemV2026 caller' rest' memD →
      writeReturnDestination caller'.frame.locals memD caller'.destination
        retVal caller'.callerBody.localDecls caller'.callerBody.layouts =
        .ok locals2 mem2 →
      WlpV2026 rootBody stop post
        (stateV2026 (headFrameV2026 caller'.returnTarget locals2) mem2)) :
    WlpV2026 rootBody stop post s :=
  WlpV2026.call_mut hCall
    (hSummary argVals callerMem caller restStack hPre hNonDiv hStk) hCont

/-- Full partial-correctness `&mut` call composition from `CallSummaryAtMutV2026`. -/
theorem WlpV2026.call_of_summaryAtMut {rootBody calleeBody : CapturedMir}
    {s : MachineState} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {callerMem : Memory}
    {argVals : List Value}
    {P : List Value → SavedCallerFrame → Memory → Prop}
    {Q : List Value → SavedCallerFrame → Memory →
      SavedCallerFrame → List SavedCallerFrame → Value → Memory → Prop}
    {stop : MachineState → Prop} {post : MirOutcome → Prop}
    (hSummary : CallSummaryAtMutV2026 rootBody calleeBody P Q post)
    (hPre : P argVals caller callerMem)
    (hStk : callerMem.callStack = restStack)
    (hCall : v2026Step rootBody s =
      .step (calleeEntryFromSavedV2026 calleeBody argVals caller restStack
        callerMem))
    (hCont : ∀ caller' rest' retVal memD locals2 mem2,
      Q argVals caller callerMem caller' rest' retVal memD →
      PoppedCallerMemV2026 caller' rest' memD →
      writeReturnDestination caller'.frame.locals memD caller'.destination
        retVal caller'.callerBody.localDecls caller'.callerBody.layouts =
        .ok locals2 mem2 →
      WlpV2026 rootBody stop post
        (stateV2026 (headFrameV2026 caller'.returnTarget locals2) mem2)) :
    WlpV2026 rootBody stop post s :=
  WlpV2026.step_eq hCall
    (WlpV2026.returnToAtMut
      (hSummary argVals callerMem caller restStack hPre hStk) hCont)

/-- **Whole-stack framed partial-correctness `&mut` call composition**
(`WlpV2026.call_mut_stack_framed`, `[adv Ep2-A4]`): partial-correctness
counterpart to `wpUntilV2026_call_mut_stack_framed` (faulting destination
writes or protector conflicts satisfy `WlpV2026` outright). -/
theorem WlpV2026.call_mut_stack_framed {rootBody calleeBody : CapturedMir}
    {s : MachineState} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {callerMem : Memory}
    {argVals : List Value} {lid : Local} {oldSlot : LocalSlot}
    {W : AllocId → Prop} {WL : Local → Prop} {WS : Nat → Local → Prop}
    {R : SavedCallerFrame → List SavedCallerFrame → Value → Memory → Prop}
    {stop : MachineState → Prop} {post : MirOutcome → Prop}
    (hCall : v2026Step rootBody s =
      .step (calleeEntryFromSavedV2026 calleeBody argVals caller restStack
        callerMem))
    (hDst : caller.destination = { local_ := lid, projection := [] })
    (hDstSlot : get? caller.frame.locals lid = some oldSlot)
    (hDstLive : oldSlot ≠ .dead)
    (hDstNotWL : ¬ WL lid)
    (hSum : WlpV2026 rootBody (CalleeAtReturnMutV2026 calleeBody R) post
      (calleeEntryFromSavedV2026 calleeBody argVals caller restStack callerMem))
    (hFramed : ∀ c' r' retVal memD, R c' r' retVal memD →
      StackFramedV2026 WS restStack r' ∧ SavedFrameFramedV2026 WL caller c' ∧
      FramedMemV2026 W callerMem memD)
    (hCont : ∀ c' r' retVal memD locals2 mem2,
      R c' r' retVal memD →
      StackFramedV2026 WS restStack r' →
      SavedFrameFramedV2026 WL caller c' →
      mem2 = { memD with
        borrows := invalidateConflictingBorrows memD.borrows lid .none
          (length restStack) } →
      FramedMemV2026 W callerMem mem2 →
      PoppedCallerMemV2026 caller r' mem2 →
      set? c'.frame.locals lid (.init retVal) = some locals2 →
      get? locals2 lid = some (.init retVal) →
      (∀ j, j ≠ lid → get? locals2 j = get? c'.frame.locals j) →
      (∀ j, j ≠ lid → ¬ WL j → get? locals2 j = get? caller.frame.locals j) →
      WlpV2026 rootBody stop post
        (stateV2026 (headFrameV2026 caller.returnTarget locals2) mem2)) :
    WlpV2026 rootBody stop post s := by
  refine WlpV2026.step_eq hCall (WlpV2026.returnToAtMut hSum
    (fun c' r' retVal memD locals2 mem2 hR hPopD hW => ?_))
  obtain ⟨hStkF, hSF, hFrD⟩ := hFramed c' r' retVal memD hR
  have hLenR : length r' = length restStack := hStkF.length_eq
  have hDstC : c'.destination = { local_ := lid, projection := [] } := by
    have h := congrArg SavedCallerFrame.destination hSF.1
    exact h.trans hDst
  have hRT : c'.returnTarget = caller.returnTarget := by
    have h := congrArg SavedCallerFrame.returnTarget hSF.1; exact h
  have hBodyC : c'.callerBody = caller.callerBody := by
    have h := congrArg SavedCallerFrame.callerBody hSF.1; exact h
  have hRP : restoreCallerProtectors c' = restoreCallerProtectors caller := by
    rw [hSF.1]; rfl
  have hSlotC : get? c'.frame.locals lid = some oldSlot := by
    rw [hSF.2.2 lid hDstNotWL]; exact hDstSlot
  obtain ⟨locExp, hSet⟩ := seqSet?_some_of_get? (.init retVal) hSlotC
  rw [hDstC] at hW
  unfold writeReturnDestination at hW
  dsimp only [stripLeadingOpaqueCast] at hW
  rw [hSlotC] at hW
  cases oldSlot with
  | dead => exact False.elim (hDstLive rfl)
  | uninit | init _ =>
    dsimp only at hW
    cases hConf : hasProtectedWriteConflict memD.borrows memD.activeProtectors
        lid .none .nil 0 0 (length memD.callStack) with
    | true =>
      rw [hConf] at hW
      cases hW
    | false =>
      rw [hConf] at hW
      dsimp only at hW
      rw [hSet] at hW
      injection hW with hLocEq hMemEq
      subst hLocEq
      subst hMemEq
      have hLenMem : length memD.callStack = length restStack := by
        rw [hPopD.1, hLenR]
      have hMem2Eq :
          ({ memD with
              borrows := invalidateConflictingBorrows memD.borrows lid .none
                (length memD.callStack) } : Memory) =
            { memD with
              borrows := invalidateConflictingBorrows memD.borrows lid .none
                (length restStack) } := by
        rw [hLenMem]
      have hFr2 : FramedMemV2026 W callerMem
          { memD with
            borrows := invalidateConflictingBorrows memD.borrows lid .none
              (length memD.callStack) } :=
        hFrD.trans (FramedMemV2026.of_borrows_update W memD _)
      have hPop2 : PoppedCallerMemV2026 caller r'
          { memD with
            borrows := invalidateConflictingBorrows memD.borrows lid .none
              (length memD.callStack) } :=
        ⟨hPopD.1, hPopD.2.1.trans (congrArg some hBodyC),
         hPopD.2.2.trans hRP⟩
      have hGetEq : get? locExp lid = some (.init retVal) := seqGet?_set?_eq hSet
      have hGetNe : ∀ j, j ≠ lid → get? locExp j = get? c'.frame.locals j :=
        fun j hNe => seqGet?_set?_ne hSet hNe
      have hGetFr : ∀ j, j ≠ lid → ¬ WL j →
          get? locExp j = get? caller.frame.locals j :=
        fun j hNe hNW => (hGetNe j hNe).trans (hSF.2.2 j hNW)
      rw [hRT]
      exact hCont c' r' retVal memD locExp _ hR hStkF hSF hMem2Eq hFr2 hPop2
        hSet hGetEq hGetNe hGetFr

/-- Whole-stack framed partial-correctness `&mut` call composition from a
reusable `CallSummaryAtMutV2026` (`[adv Ep2-A4]`). -/
theorem WlpV2026.call_of_summaryAtMut_stack_framed
    {rootBody calleeBody : CapturedMir} {s : MachineState}
    {caller : SavedCallerFrame} {restStack : List SavedCallerFrame}
    {callerMem : Memory} {argVals : List Value} {lid : Local}
    {oldSlot : LocalSlot} {W : AllocId → Prop} {WL : Local → Prop}
    {WS : Nat → Local → Prop}
    {P : List Value → SavedCallerFrame → Memory → Prop}
    {Q : List Value → SavedCallerFrame → Memory →
      SavedCallerFrame → List SavedCallerFrame → Value → Memory → Prop}
    {stop : MachineState → Prop} {post : MirOutcome → Prop}
    (hSummary : CallSummaryAtMutV2026 rootBody calleeBody P Q post)
    (hPre : P argVals caller callerMem)
    (hStk : callerMem.callStack = restStack)
    (hCall : v2026Step rootBody s =
      .step (calleeEntryFromSavedV2026 calleeBody argVals caller restStack
        callerMem))
    (hDst : caller.destination = { local_ := lid, projection := [] })
    (hDstSlot : get? caller.frame.locals lid = some oldSlot)
    (hDstLive : oldSlot ≠ .dead)
    (hDstNotWL : ¬ WL lid)
    (hFramed : ∀ c' r' retVal memD, Q argVals caller callerMem c' r' retVal memD →
      StackFramedV2026 WS restStack r' ∧ SavedFrameFramedV2026 WL caller c' ∧
      FramedMemV2026 W callerMem memD)
    (hCont : ∀ c' r' retVal memD locals2 mem2,
      Q argVals caller callerMem c' r' retVal memD →
      StackFramedV2026 WS restStack r' →
      SavedFrameFramedV2026 WL caller c' →
      mem2 = { memD with
        borrows := invalidateConflictingBorrows memD.borrows lid .none
          (length restStack) } →
      FramedMemV2026 W callerMem mem2 →
      PoppedCallerMemV2026 caller r' mem2 →
      set? c'.frame.locals lid (.init retVal) = some locals2 →
      get? locals2 lid = some (.init retVal) →
      (∀ j, j ≠ lid → get? locals2 j = get? c'.frame.locals j) →
      (∀ j, j ≠ lid → ¬ WL j → get? locals2 j = get? caller.frame.locals j) →
      WlpV2026 rootBody stop post
        (stateV2026 (headFrameV2026 caller.returnTarget locals2) mem2)) :
    WlpV2026 rootBody stop post s :=
  WlpV2026.call_mut_stack_framed hCall hDst hDstSlot hDstLive hDstNotWL
    (hSummary argVals callerMem caller restStack hPre hStk) hFramed hCont

/-- Prepend an exact `StepsToV2026` trace to a `WlpV2026` proof (`[adv Ep2-A1]`). -/
theorem WlpV2026.of_stepsTo {body : CapturedMir} {stop : MachineState → Prop}
    {post : MirOutcome → Prop} {k : Nat} {s s' : MachineState}
    (hSteps : StepsToV2026 body k s s') (h : WlpV2026 body stop post s') :
    WlpV2026 body stop post s := by
  induction hSteps with
  | refl _ => exact h
  | step hStep _ ih => exact WlpV2026.step_eq hStep (ih h)

/-- Use a `SymTreeV2026.SymDepCalleeContract` directly inside a partial-correctness
`WlpV2026` caller proof (`[adv Ep2-A1]`). -/
theorem WlpV2026.call_of_symDepCalleeContract {cfg : SymConfig}
    {base : Memory} {calleeBody : CapturedMir} {args : List SymVal}
    {semPre : SymEnv → Prop} {ret : SymVal} {steps : SymEnv → Nat}
    {env : SymEnv} {caller : SymSaved} {rest : List SymSaved}
    {cont : SymProg} {s : MachineState} {stop : MachineState → Prop}
    {post : MirOutcome → Prop}
    (hContract : SymDepCalleeContract cfg base calleeBody args semPre ret steps)
    (hPre : semPre env)
    (hInto : symReturnInto ret caller rest = .step cont [])
    (hCall : v2026Step cfg.body s =
      .step ((symCalleeEntry calleeBody args (caller :: rest)).toMachineStateOver
        base env))
    (hCont : WlpV2026 cfg.body stop post (cont.toMachineStateOver base env)) :
    WlpV2026 cfg.body stop post s := by
  obtain ⟨_, _, hSteps⟩ := hContract env caller rest cont hPre hInto
  exact WlpV2026.step_eq hCall (WlpV2026.of_stepsTo hSteps hCont)

/-- Use a `SymTreeV2026.SymCalleeContract` directly inside a partial-correctness
`WlpV2026` caller proof (`[adv Ep2-A1]`). -/
theorem WlpV2026.call_of_symCalleeContract {cfg : SymConfig}
    {base : Memory} {calleeBody : CapturedMir} {args : List SymVal}
    {pre : List SymCond} {ret : SymVal} {steps : Nat} {env : SymEnv}
    {caller : SymSaved} {rest : List SymSaved} {cont : SymProg}
    {s : MachineState} {stop : MachineState → Prop} {post : MirOutcome → Prop}
    (hContract : SymCalleeContract cfg base calleeBody args pre ret steps)
    (hPre : condsHold env pre)
    (hInto : symReturnInto ret caller rest = .step cont [])
    (hCall : v2026Step cfg.body s =
      .step ((symCalleeEntry calleeBody args (caller :: rest)).toMachineStateOver
        base env))
    (hCont : WlpV2026 cfg.body stop post (cont.toMachineStateOver base env)) :
    WlpV2026 cfg.body stop post s :=
  WlpV2026.call_of_symDepCalleeContract hContract.to_depContract hPre hInto
    hCall hCont

/-! ### Conjunctive `WlpV2026 + Safety -> Total WP` Lifting -/

/-- Exact bridge between `wlpUntilV2026 body (fun _ => False)` and
`Anneal.ConjunctiveWp.execWlpOutcomeV2026`. -/
theorem wlpUntilV2026_false_iff_execWlpOutcomeV2026 {body : CapturedMir}
    {post : MirOutcome → Prop} :
    ∀ {fuel : Nat} {s : MachineState},
      wlpUntilV2026 body (fun _ => False) post fuel s ↔
        execWlpOutcomeV2026 body post (fun _ => True) fuel s
  | 0, _ => Iff.rfl
  | fuel + 1, s => by
    unfold execWlpOutcomeV2026 execWlpStepOutcome
    rw [wlpUntilV2026_succ_iff, execWlpStepPred_succ_iff]
    constructor
    · intro h
      cases h with
      | inl hf => exact False.elim hf
      | inr hr =>
        revert hr
        cases v2026Step body s with
        | step s' =>
          exact (wlpUntilV2026_false_iff_execWlpOutcomeV2026 (fuel := fuel)).mp
        | done _ => exact fun h => h
        | fault _ => exact fun _ => trivial
    · intro hr
      refine Or.inr ?_
      revert hr
      cases v2026Step body s with
      | step s' =>
        exact (wlpUntilV2026_false_iff_execWlpOutcomeV2026 (fuel := fuel)).mpr
      | done _ => exact fun h => h
      | fault _ => exact fun _ => trivial

/-- Fuel-matched conjunctive checkpoint lifting: combining a fault-free
`wpUntilOkV2026` proof at `fuel` with a `wlpUntilV2026` proof at `fuel`
establishes both postconditions simultaneously. -/
theorem wpUntilOkV2026_conj_wlpUntil {body : CapturedMir}
    {stop : MachineState → Prop} {postSafe postWlp : MirOutcome → Prop} :
    ∀ {fuel : Nat} {s : MachineState},
      wpUntilOkV2026 body stop postSafe fuel s →
      wlpUntilV2026 body stop postWlp fuel s →
      wpUntilOkV2026 body stop (fun o => postSafe o ∧ postWlp o) fuel s
  | 0, _, hSafe, _ => hSafe
  | fuel + 1, s, hSafe, hWlp => by
    unfold wpUntilOkV2026 at hSafe ⊢
    rw [wpUntilV2026_succ_iff] at hSafe
    rw [wpUntilV2026_succ_iff]
    cases hSafe with
    | inl hs => exact Or.inl hs
    | inr hrSafe =>
      cases hWlp with
      | inl hs => exact Or.inl hs
      | inr hrWlp =>
        refine Or.inr ?_
        cases hEv : v2026Step body s with
        | step s' =>
          rw [hEv] at hrSafe hrWlp
          exact wpUntilOkV2026_conj_wlpUntil hrSafe hrWlp
        | done out =>
          rw [hEv] at hrSafe hrWlp
          exact ⟨hrSafe, hrWlp⟩
        | fault _ =>
          rw [hEv] at hrSafe
          exact False.elim hrSafe

/-- Conjunctive checkpoint lifting from all-fuel `WlpV2026`: combining a
fault-free `wpUntilOkV2026` safety proof with a partial-correctness `WlpV2026`
functional proof establishes both postconditions simultaneously. -/
theorem wpUntilOkV2026_conj_wlp {body : CapturedMir}
    {stop : MachineState → Prop} {postSafe postWlp : MirOutcome → Prop}
    {fuel : Nat} {s : MachineState}
    (hSafe : wpUntilOkV2026 body stop postSafe fuel s)
    (hWlp : WlpV2026 body stop postWlp s) :
    wpUntilOkV2026 body stop (fun o => postSafe o ∧ postWlp o) fuel s :=
  wpUntilOkV2026_conj_wlpUntil hSafe (hWlp fuel)

/-- Conjunctive total-correctness lifting into `ReachesDoneWithinV2026`:
safety/termination (`ReachesDoneWithinV2026 body (fun _ => True) fuel s`) plus
partial correctness (`WlpV2026 body (fun _ => False) post s`) yields
`ReachesDoneWithinV2026 body post fuel s`. -/
theorem reachesDoneWithinV2026_of_wlp_and_safety {body : CapturedMir}
    {post : MirOutcome → Prop} {fuel : Nat} {s : MachineState}
    (hSafe : ReachesDoneWithinV2026 body (fun _ => True) fuel s)
    (hWlp : WlpV2026 body (fun _ => False) post s) :
    ReachesDoneWithinV2026 body post fuel s :=
  wpUntilOkV2026_false_iff_reachesDoneWithinV2026.mp
    (wpUntilV2026_mono (fun _ h => h) (fun _ h => h.2) (fun _ h => h)
      (wpUntilOkV2026_conj_wlp
        (wpUntilOkV2026_false_iff_reachesDoneWithinV2026.mpr hSafe) hWlp))

/-- Conjunctive whole-function lifting into `ExecWithinStepsV2026`. -/
theorem execWithinStepsV2026_of_wlp_and_safety {body : CapturedMir}
    {args : List Value} {callees : List CapturedMir}
    {post : MirOutcome → Prop} {fuel : Nat}
    (hSafe : ExecWithinStepsV2026 body args callees (fun _ => True) fuel)
    (hWlp : WlpV2026 body (fun _ => False) post
      (initMachineStateWithCallees body args callees)) :
    ExecWithinStepsV2026 body args callees post fuel :=
  reachesDoneWithinV2026_of_wlp_and_safety hSafe hWlp

/-- Conjunctive lifting into fuel-hiding `RunsV2026`. -/
theorem runsV2026_of_wlp_and_safety {body : CapturedMir}
    {post : MirOutcome → Prop} {s : MachineState}
    (hSafe : RunsV2026 body (fun _ => True) s)
    (hWlp : WlpV2026 body (fun _ => False) post s) :
    RunsV2026 body post s :=
  let ⟨_, hR⟩ := RunsV2026.to_reachesDone hSafe
  RunsV2026.of_reachesDone (reachesDoneWithinV2026_of_wlp_and_safety hR hWlp)

/-- Conjunctive lifting into fuel-free `MirWpConverges` (`⊆ [propext]`). -/
theorem mirWpConverges_of_wlp_and_safety {body : CapturedMir}
    {post : MirOutcome → Prop} {fuel : Nat} {s : MachineState}
    (hSafe : ReachesDoneWithinV2026 body (fun _ => True) fuel s)
    (hWlp : WlpV2026 body (fun _ => False) post s) :
    MirWpConverges body s post :=
  mirWpConverges_of_reachesDoneWithinV2026
    (reachesDoneWithinV2026_of_wlp_and_safety hSafe hWlp)

/-- Allow-listed conjunctive `VerificationResult` bridge from `WlpV2026` +
termination/safety (inherits `Quot.sound` from
`verifyMirNoPanic_of_execWithinStepsV2026`). -/
theorem verifyMirNoPanic_of_wlp_and_safety (c : Claim)
    (hSafe : ∀ args, c.pre args →
      ∃ fuel, ExecWithinStepsV2026 c.body args c.callees (fun _ => True) fuel)
    (hWlp : ∀ args, c.pre args →
      WlpV2026 c.body (fun _ => False)
        (mirNormalPost (fun r _ => c.post args r))
        (initMachineStateWithCallees c.body args c.callees)) :
    VerificationResult c :=
  verifyMirNoPanic_of_execWithinStepsV2026 c (fun args hArgs =>
    let ⟨fuel, hS⟩ := hSafe args hArgs
    ⟨fuel, execWithinStepsV2026_of_wlp_and_safety hS (hWlp args hArgs)⟩)

end Anneal.LoopInvAndCallSummaryV2026
