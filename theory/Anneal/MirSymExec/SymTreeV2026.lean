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
import Trusted
import Anneal.Firewall
import Anneal.Framework.StepWp
import Anneal.ConjunctiveWp.WlpV2026
import Anneal.StepBound.StepBoundV2026
import Anneal.MirSymExec.ChunkedCallV2026
import Anneal.MirTyEqV2026

/-!
# Two-Stage Lazy Symbolic Path-Tree Executor over `V2026_06_01`
(`Anneal.MirSymExec.SymTreeV2026`)

Converges `google/zerocopy#4803` (`Anneal.MirSymExec.SymTree`) onto the
UNMODIFIED trusted `Trusted.Rustc.V2026_06_01.MirSemantics` through
`Anneal.MirSymExec.ChunkedCallV2026` (`symProgStep`, `SymProg`, `SymCond`) and
`Anneal.Framework.StepWp` / `Anneal.StepBound.StepBoundV2026`
(`v2026Step`, `StepsToV2026`, `ReachesDoneWithinV2026`). Zero shadow
semantics: every theorem below is about `v2026Step` / `stepMirFn` on
`SymProg.toMachineStateOver`.

1. **Stage A — syntax-directed `SymPathTree` construction
   (`symProgExecTree`, `symProgExecTreeWith`, `symProgExecTreeUntil`)**, by
   `@Nat.rec` on the step budget. Every intermediate `SymProg` is forced
   (`forceSymProg`), conditions accumulate in difference lists, and NO
   formula is simplified or decided. Tree nodes: `.ret` (root-frame return),
   `.cont` (active continuation at a checkpoint or at budget exhaustion, for
   prefix-path / loop-header trees), `.branch` (symbolic `SwitchInt` fork
   with first-match edge conditions), `.callCut` (modular callee-summary
   cut), and `.stuck` (fail closed).
2. **Modular callee-summary cuts (`SymCallCut`, `SymCallExec`,
   `SymCalleeContract`)**. A cut intercepts a direct `.call` (matched by
   callee `DefPath`, optional monomorphized type arguments via
   `Anneal.MirTyEqV2026`, and arity): Stage A takes the real symbolic push
   step, then jumps straight to the caller continuation with the summary's
   return value, WITHOUT stepping the callee body. The obligation recorded in
   the tree (`SymCallExec`) is real trusted execution: from the pushed callee
   entry state the machine takes at most `steps` `v2026Step`s to exactly the
   caller continuation state (caller frame, caller stack, and base memory
   preserved). `symProgStep_onto` proves the symbolic stepper parametric in
   the caller stack, so a callee run proved ONCE on the empty stack
   (`symProgRunSteps cfg k (symCalleeEntry callee args []) = .ret v fin cs`)
   discharges that obligation above EVERY caller stack
   (`symCalleeContract_of_run`), including nested calls inside the callee.
3. **Stage B — leaf-only discharge & pruning (`SymTreeHolds`)**. Side
   conditions and leaf postconditions are proof obligations; `SwitchInt` edge
   conditions are assumptions, so infeasible alternatives are pruned at the
   leaf (`SymTreeHolds.of_false`, `SymTreeHolds.of_certCut`). Forks are
   exhaustive (`symProgStep_branch_exhaustive`), so discharging every
   feasible leaf is adequate: `symTreeHolds_sound` /
   `symProgExecTree_sound` and the entry bridges to `ExecWithinStepsV2026`,
   `ExecStatefulWithinStepsV2026`, `MirWpConverges`, `execStepOutcome`,
   `VerificationResult`, and `StatefulVerificationResult`.

## Interface for downstream modules

* Trees and cuts: `SymPathTree` (`.ret`, `.cont`, `.branch`, `.callCut`,
  `.stuck`), `SymCallCut`, `SymCallSummary`, `SymCallCutInfo`.
* Stage A: `symProgExecTree`, `symProgExecTreeUntil` (checkpoint predicate
  `stop`), `symProgExecTreeWith` (`SymBlockCtx`), all instances of
  `symTreeCore` (arbitrary stepper / cut oracle / checkpoint predicate).
* Stage B: `SymTreeHolds` (constructors `.ret`, `.cont`, `.branch`,
  `.callCut`), its inversions, `SymTreeHolds.mono`, `.of_false`, `.of_unsat`,
  `.of_certCut`, `.callCut_same_env`, `.callCut_of_contract`,
  `symAltsHold_cons` / `symAltsHold_nil`.
* Calls: `SymCallExec`, `SymCalleeContract`, `symCalleeEntry`,
  `symReturnInto`, `symProgOnto`, `symProgStep_onto`,
  `symProgRunSteps_onto_step`, `symProgRunSteps_onto_ret`,
  `symCallExec_of_run`, `symCalleeContract_of_run`,
  `symProgStepSummary_sound`, `symCallCutOracle_spec`.
* Adequacy: `ReachesOrCutWithinV2026` (+ `reachesOrCut_bind`,
  `reachesOrCut_false_iff`, `reachesDoneWithin_of_reachesOrCut`),
  `symTreeCore_sound`, `symTreeHolds_sound`, `symTreeHoldsWith_sound`,
  `symTreeHolds_sound_resume`, `symProgExecTree_sound`,
  `symProgExecTree_reachesDone`, `symProgStep_branch_exhaustive`, and the
  entry bridges `symProgExecTree_entry_execWithinSteps`,
  `_entry_execStatefulWithinSteps`, `_entry_mirWpConverges`,
  `_entry_execStepOutcome`, `_entry_verificationResult`,
  `_entry_statefulVerificationResult`.

Every definition is computable with zero `._unsafe_rec`; every theorem
depends on at most `propext`, except the two `VerificationResult` bridges and
the two canaries instantiating them, which inherit `Quot.sound` from
`Anneal.StepBound.verifyMirNoPanic_of_execWithinStepsV2026` /
`verifyStatefulMirNoPanic_of_execWithinStepsV2026`.
-/

namespace Anneal.MirSymExec.SymTreeV2026

open Trusted.Effect
open Trusted.Sequence
open Trusted.VerificationResult
open Trusted.Rustc.V2026_06_01.Layout
open Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics
open Anneal.MirFuelFree
open Anneal.Framework.StepWp
open Anneal.ConjunctiveWp
open Anneal.StepBound
open Anneal.Rustc.V2026_06_01.SymbolicEval (mirNormalPost)
open Anneal.MirSymExec.ChunkedCallV2026
open Anneal.MirTyEqV2026

/-! ## Part I: Callee Summaries, Call Cuts, and Path Trees -/

/-- Symbolic summary of one call, produced by a `SymCallCut` from the
evaluated symbolic arguments. -/
structure SymCallSummary : Type where
  /-- Symbolic return value written into the caller's destination (an
  expression over the caller's symbolic variables, a concrete value, or a
  fresh symbolic variable). -/
  ret : SymVal
  /-- Call precondition side conditions: proof obligations at the call site. -/
  pre : List SymCond
  /-- Step budget: from its entry frame the callee returns into the caller
  within at most `steps` trusted steps. -/
  steps : Nat

/-- Callee-summary rule: intercepts direct `.call` terminators whose callee
`DefPath` is `callee` (and, when `typeArgs = some tys`, whose monomorphized
type arguments are `tys`, compared by `Anneal.MirTyEqV2026.rigidTyListBeqAt
tyFuel`) on exactly `arity` arguments, and maps the evaluated symbolic
arguments to a `SymCallSummary`. Matching only SELECTS calls; soundness comes
from the `SymCallExec` obligation recorded in the tree. -/
structure SymCallCut : Type where
  /-- Callee item path, matched against `extractCalleeDefPath?`. -/
  callee : DefPath
  /-- Optional monomorphization filter on `extractCalleeTypeArgs`. -/
  typeArgs : Option (List RigidTy)
  /-- Depth bound for the type-argument comparison. -/
  tyFuel : Nat
  /-- Number of call arguments. -/
  arity : Nat
  /-- Summary of the call on its evaluated symbolic arguments (`none` declines
  the call, which is then inlined normally). -/
  summary : List SymVal → Option SymCallSummary

/-- Payload of a `.callCut` node: the intercepted call, its summary, the
pushed callee entry state `entry` (the trusted successor of the caller's
`.call` step), and the caller continuation state `cont` (destination written
with `ret`, at the call's return block). -/
structure SymCallCutInfo : Type where
  callee : DefPath
  args : List SymVal
  ret : SymVal
  pre : List SymCond
  steps : Nat
  entry : SymProg
  cont : SymProg

/-- First-order symbolic path tree over `SymProg`. Each node carries the side
conditions accumulated since its parent node (`conds`). -/
inductive SymPathTree : Type where
  /-- Root-frame normal return of `val` from `fin`. -/
  | ret (val : SymVal) (fin : SymProg) (conds : List SymCond)
  /-- Active continuation: execution stands at `prog` (step budget exhausted
  or checkpoint reached), to be resumed by a continuation predicate. -/
  | cont (prog : SymProg) (conds : List SymCond)
  /-- Symbolic `SwitchInt` fork: each alternative is guarded by its
  first-match edge condition. -/
  | branch (alts : List (SymCond × SymPathTree)) (conds : List SymCond)
  /-- Modular callee-summary cut followed by the caller continuation. -/
  | callCut (info : SymCallCutInfo) (conds : List SymCond) (next : SymPathTree)
  /-- Outside the supported fragment (fail closed). -/
  | stuck (conds : List SymCond)

/-! ## Part II: Trusted Target Predicate with Checkpoints -/

/-- From `s`, within at most `bound` steps of the unmodified `v2026Step body`,
the machine either returns `.done out` with `post out`, or stands at a
checkpoint state satisfying `Q`. It never faults, panics, or exhausts `bound`
anywhere else. (`@Nat.rec`; `Q := fun _ => False` is
`ReachesDoneWithinV2026`.) -/
def ReachesOrCutWithinV2026 (body : CapturedMir) (post : MirOutcome → Prop)
    (Q : MachineState → Prop) : Nat → MachineState → Prop :=
  @Nat.rec (fun _ => MachineState → Prop)
    (fun s => Q s)
    (fun _ ih s =>
      Q s ∨ (∃ out : MirOutcome, v2026Step body s = .done out ∧ post out) ∨
        (∃ s' : MachineState, v2026Step body s = .step s' ∧ ih s'))

theorem reachesOrCut_zero_iff (body : CapturedMir) (post : MirOutcome → Prop)
    (Q : MachineState → Prop) (s : MachineState) :
    ReachesOrCutWithinV2026 body post Q 0 s ↔ Q s :=
  Iff.rfl

theorem reachesOrCut_succ_iff (body : CapturedMir) (post : MirOutcome → Prop)
    (Q : MachineState → Prop) (b : Nat) (s : MachineState) :
    ReachesOrCutWithinV2026 body post Q (b + 1) s ↔
      (Q s ∨ (∃ out : MirOutcome, v2026Step body s = .done out ∧ post out) ∨
        (∃ s' : MachineState, v2026Step body s = .step s' ∧
          ReachesOrCutWithinV2026 body post Q b s')) :=
  Iff.rfl

/-- A checkpoint state is reached with any budget. -/
theorem reachesOrCut_of_cut {body : CapturedMir} {post : MirOutcome → Prop}
    {Q : MachineState → Prop} {s : MachineState} (h : Q s) :
    ∀ b : Nat, ReachesOrCutWithinV2026 body post Q b s
  | 0 => h
  | _ + 1 => Or.inl h

theorem reachesOrCut_of_done {body : CapturedMir} {post : MirOutcome → Prop}
    {Q : MachineState → Prop} {s : MachineState} {out : MirOutcome}
    (hDone : v2026Step body s = .done out) (hPost : post out) (b : Nat) :
    ReachesOrCutWithinV2026 body post Q (b + 1) s :=
  Or.inr (Or.inl ⟨out, hDone, hPost⟩)

theorem reachesOrCut_of_step {body : CapturedMir} {post : MirOutcome → Prop}
    {Q : MachineState → Prop} {s s' : MachineState} {b : Nat}
    (hStep : v2026Step body s = .step s')
    (hRest : ReachesOrCutWithinV2026 body post Q b s') :
    ReachesOrCutWithinV2026 body post Q (b + 1) s :=
  Or.inr (Or.inr ⟨s', hStep, hRest⟩)

/-- Monotonicity in the step budget. -/
theorem ReachesOrCutWithinV2026.mono {body : CapturedMir} {post : MirOutcome → Prop}
    {Q : MachineState → Prop} :
    ∀ {b₁ b₂ : Nat} {s : MachineState}, b₁ ≤ b₂ →
      ReachesOrCutWithinV2026 body post Q b₁ s → ReachesOrCutWithinV2026 body post Q b₂ s
  | 0, b₂, _, _, h => reachesOrCut_of_cut h b₂
  | _ + 1, 0, _, hLe, _ => False.elim (Nat.not_succ_le_zero _ hLe)
  | _ + 1, _ + 1, _, hLe, h =>
    match h with
    | Or.inl hQ => Or.inl hQ
    | Or.inr (Or.inl hDone) => Or.inr (Or.inl hDone)
    | Or.inr (Or.inr ⟨s', hs, hRest⟩) =>
      Or.inr (Or.inr ⟨s', hs,
        ReachesOrCutWithinV2026.mono (Nat.le_of_succ_le_succ hLe) hRest⟩)

/-- Weakening of the postcondition and of the checkpoint predicate. -/
theorem ReachesOrCutWithinV2026.weaken {body : CapturedMir}
    {post₁ post₂ : MirOutcome → Prop} {Q₁ Q₂ : MachineState → Prop}
    (hPost : ∀ out, post₁ out → post₂ out) (hQ : ∀ s, Q₁ s → Q₂ s) :
    ∀ {b : Nat} {s : MachineState},
      ReachesOrCutWithinV2026 body post₁ Q₁ b s → ReachesOrCutWithinV2026 body post₂ Q₂ b s
  | 0, s, h => hQ s h
  | _ + 1, s, h =>
    match h with
    | Or.inl hq => Or.inl (hQ s hq)
    | Or.inr (Or.inl ⟨out, hs, hp⟩) => Or.inr (Or.inl ⟨out, hs, hPost out hp⟩)
    | Or.inr (Or.inr ⟨s', hs, hRest⟩) =>
      Or.inr (Or.inr ⟨s', hs, ReachesOrCutWithinV2026.weaken hPost hQ hRest⟩)

/-- Prepending an exact `StepsToV2026` trace. -/
theorem reachesOrCut_of_stepsTo {body : CapturedMir} {post : MirOutcome → Prop}
    {Q : MachineState → Prop} {k₁ k₂ : Nat} {s₀ s₁ : MachineState}
    (hPrefix : StepsToV2026 body k₁ s₀ s₁)
    (hRest : ReachesOrCutWithinV2026 body post Q k₂ s₁) :
    ReachesOrCutWithinV2026 body post Q (k₁ + k₂) s₀ := by
  induction hPrefix with
  | refl _ =>
    rw [Nat.zero_add]
    exact hRest
  | step hs _ ih =>
    rw [Nat.succ_add]
    exact reachesOrCut_of_step hs (ih hRest)

/-- Without checkpoints, `ReachesOrCutWithinV2026` is `ReachesDoneWithinV2026`. -/
theorem reachesOrCut_false_iff {body : CapturedMir} {post : MirOutcome → Prop} :
    ∀ {b : Nat} {s : MachineState},
      ReachesOrCutWithinV2026 body post (fun _ => False) b s ↔
        ReachesDoneWithinV2026 body post b s
  | 0, _ => Iff.rfl
  | b + 1, _ =>
    ⟨fun h =>
      match h with
      | Or.inl hF => False.elim hF
      | Or.inr (Or.inl hDone) => Or.inl hDone
      | Or.inr (Or.inr ⟨s', hs, hRest⟩) =>
        Or.inr ⟨s', hs, (reachesOrCut_false_iff (b := b)).mp hRest⟩,
     fun h =>
      match h with
      | Or.inl hDone => Or.inr (Or.inl hDone)
      | Or.inr ⟨s', hs, hRest⟩ =>
        Or.inr (Or.inr ⟨s', hs, (reachesOrCut_false_iff (b := b)).mpr hRest⟩)⟩

/-- Sequential composition through checkpoints: if every checkpoint state
itself reaches `Q₂` / `post` within `m` steps, the whole run does within
`n + m`. -/
theorem reachesOrCut_bind {body : CapturedMir} {post : MirOutcome → Prop}
    {Q₁ Q₂ : MachineState → Prop} {m : Nat}
    (hCont : ∀ s, Q₁ s → ReachesOrCutWithinV2026 body post Q₂ m s) :
    ∀ {n : Nat} {s : MachineState},
      ReachesOrCutWithinV2026 body post Q₁ n s →
      ReachesOrCutWithinV2026 body post Q₂ (n + m) s
  | 0, s, h => by
    rw [Nat.zero_add]
    exact hCont s h
  | n + 1, s, h => by
    rw [Nat.succ_add]
    exact
      match h with
      | Or.inl hq =>
        ReachesOrCutWithinV2026.mono (Nat.le_succ_of_le (Nat.le_add_left m n)) (hCont s hq)
      | Or.inr (Or.inl hDone) => Or.inr (Or.inl hDone)
      | Or.inr (Or.inr ⟨s', hs, hRest⟩) =>
        Or.inr (Or.inr ⟨s', hs, reachesOrCut_bind hCont hRest⟩)

/-- Resuming every checkpoint with a `ReachesDoneWithinV2026` continuation
yields `ReachesDoneWithinV2026` for the whole run. -/
theorem reachesDoneWithin_of_reachesOrCut {body : CapturedMir} {post : MirOutcome → Prop}
    {Q : MachineState → Prop} {n m : Nat} {s : MachineState}
    (h : ReachesOrCutWithinV2026 body post Q n s)
    (hCont : ∀ s', Q s' → ReachesDoneWithinV2026 body post m s') :
    ReachesDoneWithinV2026 body post (n + m) s :=
  reachesOrCut_false_iff.mp
    (reachesOrCut_bind (fun s' hq => reachesOrCut_false_iff.mpr (hCont s' hq)) h)

/-! ## Part III: Stack Parametricity of the Symbolic Stepper

`symProgStep` inspects the caller stack only at a `.return_` terminator, and
only its top frame. `symProgStep_onto` makes this precise: stepping a program
whose stack has been extended BELOW by arbitrary saved caller frames is the
same as stepping the original program and re-basing the result
(`symResOnto`), where a root-frame return becomes the pop into the topmost
added frame (`symReturnInto`). Because the re-based step is again a
`symProgStep`, the existing trusted soundness theorems
(`symProgStep_v2026_sound_over`, `symProgRunSteps_sound_over`) apply to it
verbatim: stack framing is established for the real `stepMirFn` machine with
zero new semantic assumptions. -/

/-- Re-base `p` onto the saved caller frames `below`: same active frame and
active body, with `below` appended beneath `p`'s own caller stack. -/
def symProgOnto (below : List SymSaved) (p : SymProg) : SymProg :=
  match p with
  | ⟨f, stk, act⟩ => ⟨f, stk ++ below, act⟩

theorem symProgOnto_frame (below : List SymSaved) (p : SymProg) :
    (symProgOnto below p).frame = p.frame := by
  cases p
  rfl

theorem symProgOnto_active (below : List SymSaved) (p : SymProg) :
    (symProgOnto below p).active = p.active := by
  cases p
  rfl

theorem symProgOnto_stack (below : List SymSaved) (p : SymProg) :
    (symProgOnto below p).stack = p.stack ++ below := by
  cases p
  rfl

/-- `true` exactly for a dead slot. -/
def symSlotIsDead : SymSlot → Bool
  | .dead => true
  | .uninit => false
  | .init _ => false

/-- Symbolic normal return of `v` into the saved caller frame `caller` above
`rest`: writes `v` to the caller's (projection-free, live) destination local
and resumes the caller at its return block (the `.return_` arm of `symTerm` on
a non-empty stack; `symTerm_onto`). Fails closed to `.stuck`. -/
def symReturnInto (v : SymVal) (caller : SymSaved) (rest : List SymSaved) : SymStepRes :=
  match caller.destination.projection with
  | [] =>
    match symGet? caller.frame.locals caller.destination.local_ with
    | none => .stuck
    | some sl =>
      match symSlotIsDead sl with
      | true => .stuck
      | false =>
        match symSet? caller.frame.locals caller.destination.local_ (.init v) with
        | none => .stuck
        | some locals' =>
          .step
            { frame := { blockIdx := caller.returnTarget
                         stmtIdx := 0
                         locals := locals' }
              stack := rest
              active := some caller.callerBody } []
  | _ :: _ => .stuck

/-- Re-base every fork alternative. -/
def symAltsOnto (below : List SymSaved) (alts : List (SymCond × SymProg)) :
    List (SymCond × SymProg) :=
  List.map (fun cq => (cq.1, symProgOnto below cq.2)) alts

/-- Re-base a step result onto `below`: successors keep their conditions; a
root-frame return becomes the pop into the topmost frame of `below` (or stays
a root-frame return when `below = []`). -/
def symResOnto (below : List SymSaved) : SymStepRes → SymStepRes
  | .step q cs => .step (symProgOnto below q) cs
  | .ret v fin cs =>
    match below with
    | [] => .ret v (symProgOnto [] fin) cs
    | caller :: rest => symReturnInto v caller rest
  | .branch alts cs => .branch (symAltsOnto below alts) cs
  | .stuck => .stuck

private theorem symSwitchAlts_foldr_onto (below : List SymSaved) (p : SymProg)
    (d : SymScalar) (l : List SymSlot) (o : BasicBlockIdx) :
    ∀ (bs : List (Nat × BasicBlockIdx)) (prior : List Nat),
      bs.foldr
          (fun vt ih prior =>
            (SymCond.switchBranchEq d vt.1 prior, (symProgOnto below p).jump vt.2 l) ::
              ih (prior ++ [vt.1]))
          (fun prior => [(SymCond.switchBranchOtherwise d prior, (symProgOnto below p).jump o l)])
          prior =
        symAltsOnto below (bs.foldr
          (fun vt ih prior =>
            (SymCond.switchBranchEq d vt.1 prior, p.jump vt.2 l) :: ih (prior ++ [vt.1]))
          (fun prior => [(SymCond.switchBranchOtherwise d prior, p.jump o l)]) prior)
  | [], prior => by
    cases p
    rfl
  | vt :: rest, prior => by
    have ih := symSwitchAlts_foldr_onto below p d l o rest (prior ++ [vt.1])
    cases p
    exact congrArg (List.cons _) ih

/-- `symSwitchAlts` commutes with re-basing. -/
theorem symSwitchAlts_onto (below : List SymSaved) (p : SymProg) (d : SymScalar)
    (l : List SymSlot) (o : BasicBlockIdx) (prior : List Nat)
    (bs : List (Nat × BasicBlockIdx)) :
    symSwitchAlts (symProgOnto below p) d l o prior bs =
      symAltsOnto below (symSwitchAlts p d l o prior bs) := by
  unfold symSwitchAlts
  rw [symSwitchAltsAux_eq_foldr, symSwitchAltsAux_eq_foldr]
  exact symSwitchAlts_foldr_onto below p d l o bs prior

/-- **Terminator-level stack parametricity**: `symTerm` on a re-based program
is the re-based `symTerm` result, for every terminator kind. -/
theorem symTerm_onto (cfg : SymConfig) (below : List SymSaved) (p : SymProg)
    (body : CapturedMir) (term : Terminator) :
    symTerm cfg (symProgOnto below p) body term =
      symResOnto below (symTerm cfg p body term) := by
  obtain ⟨⟨b, i, locs⟩, stk, act⟩ := p
  obtain ⟨kind, span⟩ := term
  cases kind with
  | goto target => rfl
  | switchInt discr targets =>
    dsimp only [symTerm, symProgOnto]
    generalize symOperand cfg.body.allocations body.layouts body.localDecls locs discr = o
    cases o with
    | none => rfl
    | some r =>
      obtain ⟨v, locals'⟩ := r
      dsimp only
      generalize v.asScalar? = s
      cases s with
      | none => rfl
      | some d =>
        dsimp only
        generalize d.asConst? = k
        cases k with
        | some sc => rfl
        | none =>
          dsimp only
          exact congrArg (fun a => SymStepRes.branch a [])
            (symSwitchAlts_onto below ⟨⟨b, i, locs⟩, stk, act⟩ d locals' targets.otherwise []
              targets.branches)
  | unwindResume => rfl
  | unwindTerminate => rfl
  | return_ =>
    dsimp only [symTerm, symProgOnto]
    cases symGet? locs 0 with
    | none => rfl
    | some sl =>
      cases sl with
      | dead => rfl
      | uninit => rfl
      | init v =>
        dsimp only
        cases v.containsUninit with
        | true => rfl
        | false =>
          dsimp only
          cases stk with
          | nil =>
            cases below with
            | nil => rfl
            | cons caller rest =>
              rw [List.nil_append]
              dsimp only [symResOnto]
              unfold symReturnInto
              cases caller.destination.projection with
              | cons _ _ => rfl
              | nil =>
                dsimp only
                cases symGet? caller.frame.locals caller.destination.local_ with
                | none => rfl
                | some sl2 =>
                  cases sl2 with
                  | dead => rfl
                  | uninit =>
                    dsimp only [symSlotIsDead]
                    cases symSet? caller.frame.locals caller.destination.local_
                      (SymSlot.init v) <;> rfl
                  | init w =>
                    dsimp only [symSlotIsDead]
                    cases symSet? caller.frame.locals caller.destination.local_
                      (SymSlot.init v) <;> rfl
          | cons c r =>
            rw [List.cons_append]
            dsimp only
            cases c.destination.projection with
            | cons _ _ => rfl
            | nil =>
              dsimp only
              cases symGet? c.frame.locals c.destination.local_ with
              | none => rfl
              | some sl2 =>
                cases sl2 with
                | dead => rfl
                | uninit =>
                  dsimp only
                  cases symSet? c.frame.locals c.destination.local_ (SymSlot.init v) <;> rfl
                | init w =>
                  dsimp only
                  cases symSet? c.frame.locals c.destination.local_ (SymSlot.init v) <;> rfl
  | unreachable => rfl
  | drop place target unwind =>
    dsimp only [symTerm, symProgOnto]
    cases place.projection with
    | cons _ _ => rfl
    | nil =>
      dsimp only
      cases symGet? locs place.local_ with
      | none => rfl
      | some sl =>
        cases sl with
        | dead => rfl
        | uninit =>
          dsimp only
          cases symSet? locs place.local_ SymSlot.uninit <;> rfl
        | init w =>
          dsimp only
          cases symSet? locs place.local_ SymSlot.uninit <;> rfl
  | call func argOps destination target unwind =>
    cases target with
    | none => rfl
    | some targetBb =>
      dsimp only [symTerm, symProgOnto]
      cases extractCalleeDefPath? func with
      | none => rfl
      | some defPath =>
        dsimp only
        cases symOperands cfg.body.allocations body.layouts body.localDecls locs argOps with
        | none => rfl
        | some ra =>
          obtain ⟨args, locals'⟩ := ra
          dsimp only
          cases lookupCallee cfg.callees body.layouts defPath (extractCalleeTypeArgs func)
              cfg.body.traitImpls with
          | some calleeBody => rfl
          | none =>
            dsimp only
            cases isDirectExactDivTarget
                { defPath := defPath, typeArgs := extractCalleeTypeArgs func, fnSig := none
                  isIndirect := false } with
            | true => rfl
            | false =>
              dsimp only
              cases classifyRustIntrinsic? defPath with
              | none => rfl
              | some kind =>
                dsimp only
                cases symIntrinsic kind
                    { defPath := defPath, typeArgs := extractCalleeTypeArgs func, fnSig := none
                      isIndirect := false } body.localDecls body.layouts argOps args with
                | none => rfl
                | some rc =>
                  obtain ⟨r, cs⟩ := rc
                  dsimp only
                  cases destination.projection with
                  | cons _ _ => rfl
                  | nil =>
                    dsimp only
                    cases symGet? locals' destination.local_ with
                    | none => rfl
                    | some sl =>
                      cases sl with
                      | dead => rfl
                      | uninit =>
                        dsimp only
                        cases symSet? locals' destination.local_
                          (SymSlot.init (SymVal.scalar r)) <;> rfl
                      | init w =>
                        dsimp only
                        cases symSet? locals' destination.local_
                          (SymSlot.init (SymVal.scalar r)) <;> rfl
  | tailCall func argOps => rfl
  | assert cond expected target unwind =>
    dsimp only [symTerm, symProgOnto]
    cases symOperand cfg.body.allocations body.layouts body.localDecls locs cond with
    | none => rfl
    | some r =>
      obtain ⟨v, locals'⟩ := r
      dsimp only
      cases v.asScalar? <;> rfl
  | inlineAsm => rfl

/-- Phases the symbolic stepper supports (every phase except `.other`). -/
def symPhaseSupported : MirPhaseTag → Bool
  | .runtimePostCleanup => true
  | .runtimeOptimized => true
  | .other _ => false

/-- `symProgStep` with state forcing and block-lookup plumbing removed: the
symbolic mirror of `stepMirFn_toMachineStateOver`. -/
theorem symProgStep_eq_normal (cfg : SymConfig) (p : SymProg) :
    symProgStep cfg p =
      match symPhaseSupported (p.active.getD cfg.body).phase with
      | false => .stuck
      | true =>
        match get? (p.active.getD cfg.body).basicBlocks p.frame.blockIdx with
        | none => .stuck
        | some bb =>
          match get? bb.statements p.frame.stmtIdx with
          | some stmt =>
            match symStmt cfg.body.allocations (p.active.getD cfg.body) p.frame stmt with
            | some fc => .step { p with frame := fc.1 } fc.2
            | none => .stuck
          | none =>
            match p.frame.stmtIdx == forceLength bb.statements with
            | true => symTerm cfg p (p.active.getD cfg.body) bb.terminator
            | false => .stuck := by
  unfold symProgStep symProgStepWith
  cases p with
  | mk fr stk act =>
    cases act with
    | none =>
      dsimp only [Option.getD]
      rw [forceNatHead_eq, symGet?_eq]
      cases cfg.body.phase with
      | other _ => rfl
      | runtimePostCleanup | runtimeOptimized =>
        dsimp only [symPhaseSupported]
        cases get? cfg.body.basicBlocks fr.blockIdx with
        | none => rfl
        | some bb =>
          dsimp only
          rw [forceNatHead_eq, symGet?_eq]
          cases get? bb.statements fr.stmtIdx with
          | some stmt =>
            dsimp only
            cases symStmt cfg.body.allocations cfg.body fr stmt with
            | none => rfl
            | some fc => rfl
          | none =>
            dsimp only
            cases fr.stmtIdx == forceLength bb.statements <;> rfl
    | some ab =>
      dsimp only [Option.getD]
      rw [forceNatHead_eq, symGet?_eq]
      cases ab.phase with
      | other _ => rfl
      | runtimePostCleanup | runtimeOptimized =>
        dsimp only [symPhaseSupported]
        cases get? ab.basicBlocks fr.blockIdx with
        | none => rfl
        | some bb =>
          dsimp only
          rw [forceNatHead_eq, symGet?_eq]
          cases get? bb.statements fr.stmtIdx with
          | some stmt =>
            dsimp only
            cases symStmt cfg.body.allocations ab fr stmt with
            | none => rfl
            | some fc => rfl
          | none =>
            dsimp only
            cases fr.stmtIdx == forceLength bb.statements <;> rfl

/-- **Single-step stack parametricity**: one symbolic step of a program
re-based onto `below` is the re-based symbolic step. -/
theorem symProgStep_onto (cfg : SymConfig) (below : List SymSaved) (p : SymProg) :
    symProgStep cfg (symProgOnto below p) = symResOnto below (symProgStep cfg p) := by
  rw [symProgStep_eq_normal cfg (symProgOnto below p), symProgStep_eq_normal cfg p]
  obtain ⟨fr, stk, act⟩ := p
  dsimp only [symProgOnto]
  cases symPhaseSupported (act.getD cfg.body).phase with
  | false => rfl
  | true =>
    dsimp only
    cases get? (act.getD cfg.body).basicBlocks fr.blockIdx with
    | none => rfl
    | some bb =>
      dsimp only
      cases get? bb.statements fr.stmtIdx with
      | some stmt =>
        dsimp only
        cases symStmt cfg.body.allocations (act.getD cfg.body) fr stmt with
        | none => rfl
        | some fc => rfl
      | none =>
        dsimp only
        cases fr.stmtIdx == forceLength bb.statements with
        | false => rfl
        | true => exact symTerm_onto cfg below ⟨fr, stk, act⟩ (act.getD cfg.body) bb.terminator

/-- A step that advances stays an advancing step above any caller stack. -/
theorem symProgStep_onto_step {cfg : SymConfig} {p q : SymProg} {cs : List SymCond}
    (h : symProgStep cfg p = .step q cs) (below : List SymSaved) :
    symProgStep cfg (symProgOnto below p) = .step (symProgOnto below q) cs := by
  rw [symProgStep_onto, h]
  rfl

/-- A root-frame return becomes the pop into the caller frame mounted below. -/
theorem symProgStep_onto_ret {cfg : SymConfig} {p fin : SymProg} {v : SymVal}
    {cs : List SymCond} (h : symProgStep cfg p = .ret v fin cs) (caller : SymSaved)
    (rest : List SymSaved) :
    symProgStep cfg (symProgOnto (caller :: rest) p) = symReturnInto v caller rest := by
  rw [symProgStep_onto, h]
  rfl

/-- **Multi-step stack parametricity** of straight-line runs. -/
theorem symProgRunSteps_onto_step (cfg : SymConfig) (below : List SymSaved) :
    ∀ (k : Nat) {p q : SymProg} {cs : List SymCond},
      symProgRunSteps cfg k p = .step q cs →
      symProgRunSteps cfg k (symProgOnto below p) = .step (symProgOnto below q) cs
  | 0, p, q, cs, h => by
    rw [symProgRunSteps_zero] at h
    injection h with h1 h2
    subst h1
    subst h2
    rfl
  | k + 1, p, q, cs, h => by
    rw [symProgRunSteps_succ] at h
    rw [symProgRunSteps_succ]
    cases hs : symProgStep cfg p with
    | step p₁ cs₁ =>
      rw [hs] at h
      obtain ⟨cs₂, h₂, hcs⟩ := addConds_eq_step h
      subst hcs
      rw [symProgStep_onto_step hs below]
      show (symProgRunSteps cfg k (symProgOnto below p₁)).addConds cs₁ = _
      rw [symProgRunSteps_onto_step cfg below k h₂]
      rfl
    | ret _ _ _ => rw [hs] at h; nomatch h
    | branch _ _ => rw [hs] at h; nomatch h
    | stuck => rw [hs] at h; nomatch h

/-- **Callee-return framing**: a run that returns `v` from the root frame on
its own stack, replayed above `caller :: rest`, is a straight-line run of at
most the same length that pops into `caller` with `v` (whenever that pop
succeeds, `symReturnInto v caller rest = .step cont []`), under the same side
conditions. Nested calls inside the run are covered: they only ever touch
frames above the mounted stack. -/
theorem symProgRunSteps_onto_ret (cfg : SymConfig) (caller : SymSaved)
    (rest : List SymSaved) :
    ∀ (k : Nat) {p fin : SymProg} {v : SymVal} {cs : List SymCond} {cont : SymProg},
      symProgRunSteps cfg k p = .ret v fin cs →
      symReturnInto v caller rest = .step cont [] →
      ∃ j, j ≤ k ∧
        symProgRunSteps cfg j (symProgOnto (caller :: rest) p) = .step cont cs
  | 0, p, fin, v, cs, cont, h, _ => by
    rw [symProgRunSteps_zero] at h
    nomatch h
  | k + 1, p, fin, v, cs, cont, h, hInto => by
    rw [symProgRunSteps_succ] at h
    cases hs : symProgStep cfg p with
    | step p₁ cs₁ =>
      rw [hs] at h
      obtain ⟨cs₂, h₂, hcs⟩ := addConds_eq_ret h
      subst hcs
      obtain ⟨j, hj, hRun⟩ := symProgRunSteps_onto_ret cfg caller rest k h₂ hInto
      refine ⟨j + 1, Nat.succ_le_succ hj, ?_⟩
      rw [symProgRunSteps_succ, symProgStep_onto_step hs (caller :: rest)]
      show (symProgRunSteps cfg j (symProgOnto (caller :: rest) p₁)).addConds cs₁ = _
      rw [hRun]
      rfl
    | ret v' fin' cs' =>
      rw [hs] at h
      injection h with h1 h2 h3
      subst h1
      subst h2
      subst h3
      obtain ⟨_, hcs, _⟩ := symProgStep_ret_sound hs (fun _ => 0)
      subst hcs
      refine ⟨1, Nat.succ_le_succ (Nat.zero_le k), ?_⟩
      rw [symProgRunSteps_succ, symProgStep_onto_ret hs caller rest, hInto]
      rfl
    | branch _ _ => rw [hs] at h; nomatch h
    | stuck => rw [hs] at h; nomatch h

/-! ## Part IV: Semantic Call-Cut Execution and Callee Contracts -/

/-- **Semantic call-cut obligation** (real trusted execution): from the pushed
callee entry state `entry` under `env`, the unmodified `v2026Step cfg.body`
machine takes `j ≤ steps` steps to EXACTLY the caller continuation state
`cont` under `env'`. Since `cont.toMachineStateOver base env'` pins the whole
machine state, this includes frame preservation: the caller's other locals,
the caller stack below, and the base memory are exactly those recorded in
`cont` over the same `base`. `env'` may differ from `env` only to bind a fresh
symbolic return variable. -/
def SymCallExec (cfg : SymConfig) (base : Memory) (env env' : SymEnv)
    (entry cont : SymProg) (steps : Nat) : Prop :=
  ∃ j, j ≤ steps ∧
    StepsToV2026 cfg.body j (entry.toMachineStateOver base env)
      (cont.toMachineStateOver base env')

theorem SymCallExec.mono {cfg : SymConfig} {base : Memory} {env env' : SymEnv}
    {entry cont : SymProg} {steps steps' : Nat} (hLe : steps ≤ steps')
    (h : SymCallExec cfg base env env' entry cont steps) :
    SymCallExec cfg base env env' entry cont steps' :=
  match h with
  | ⟨j, hj, hSteps⟩ => ⟨j, Nat.le_trans hj hLe, hSteps⟩

/-- A call-cut execution is a `Framework.StepWp.StepStageCut` of the trusted
step function. -/
theorem SymCallExec.to_stepStageCut {cfg : SymConfig} {base : Memory} {env env' : SymEnv}
    {entry cont : SymProg} {steps : Nat}
    (h : SymCallExec cfg base env env' entry cont steps) :
    ∃ j, j ≤ steps ∧
      StepStageCut (v2026Step cfg.body) j (entry.toMachineStateOver base env)
        (cont.toMachineStateOver base env') :=
  match h with
  | ⟨j, hj, hSteps⟩ => ⟨j, hj, hSteps.to_stepStageCut⟩

/-- The callee entry state pushed by a `.call` of `calleeBody` on evaluated
arguments `args` above the caller stack `stack` (exactly the successor built by
`symTerm`'s inline-call arm). -/
def symCalleeEntry (calleeBody : CapturedMir) (args : List SymVal) (stack : List SymSaved) :
    SymProg :=
  { frame := { blockIdx := 0, stmtIdx := 0
               locals := symInitLocalsAux 0 calleeBody.localDecls args }
    stack := stack
    active := some calleeBody }

theorem symCalleeEntry_onto (calleeBody : CapturedMir) (args : List SymVal)
    (stack below : List SymSaved) :
    symProgOnto below (symCalleeEntry calleeBody args stack) =
      symCalleeEntry calleeBody args (stack ++ below) := rfl

/-- **Stack-generic callee contract.** Within configuration `cfg` over `base`,
entering `calleeBody` on `args` above ANY saved caller frame `caller` and ANY
deeper stack `rest`, under the call preconditions `pre`, the real machine
returns `ret` into `caller`'s destination within `steps` trusted steps
(`SymCallExec`), for every continuation `cont` that the return produces
(`symReturnInto ret caller rest = .step cont []`). A contract is proved once
per callee (for instance by `symCalleeContract_of_run`) and discharges the
`.callCut` obligation at every call site (`SymTreeHolds.callCut_of_contract`).
-/
def SymCalleeContract (cfg : SymConfig) (base : Memory) (calleeBody : CapturedMir)
    (args : List SymVal) (pre : List SymCond) (ret : SymVal) (steps : Nat) : Prop :=
  ∀ (env : SymEnv) (caller : SymSaved) (rest : List SymSaved) (cont : SymProg),
    condsHold env pre → symReturnInto ret caller rest = .step cont [] →
    SymCallExec cfg base env env (symCalleeEntry calleeBody args (caller :: rest)) cont steps

theorem SymCalleeContract.mono {cfg : SymConfig} {base : Memory} {calleeBody : CapturedMir}
    {args : List SymVal} {pre : List SymCond} {ret : SymVal} {steps steps' : Nat}
    (hLe : steps ≤ steps') (h : SymCalleeContract cfg base calleeBody args pre ret steps) :
    SymCalleeContract cfg base calleeBody args pre ret steps' :=
  fun env caller rest cont hc hInto => (h env caller rest cont hc hInto).mono hLe

/-- **Push-down call-stack framing against the trusted machine.** A symbolic
run of `p` that returns `v` from the root frame on `p`'s own stack within `k`
steps yields, above any saved caller frame `caller` and deeper stack `rest`,
a real `StepsToV2026` trace of at most `k` steps from the re-based state to
the caller continuation `cont` with `v` written to the caller's destination.
Every step of that trace is justified by `symProgStep_sound_over` on the
re-based symbolic state. -/
theorem symCallExec_of_run {cfg : SymConfig} {base : Memory} (hMem : SymMemCompat cfg base)
    {k : Nat} {p fin : SymProg} {v : SymVal} {cs : List SymCond} {caller : SymSaved}
    {rest : List SymSaved} {cont : SymProg}
    (hRun : symProgRunSteps cfg k p = .ret v fin cs)
    (hInto : symReturnInto v caller rest = .step cont []) (env : SymEnv)
    (hc : condsHold env cs) :
    SymCallExec cfg base env env (symProgOnto (caller :: rest) p) cont k :=
  match symProgRunSteps_onto_ret cfg caller rest k hRun hInto with
  | ⟨j, hj, hRun'⟩ => ⟨j, hj, symProgRunSteps_sound_over cfg hMem env j hRun' hc⟩

/-- **Modular callee contract from the callee's own symbolic run.** A single
symbolic run of the callee on the EMPTY stack (independent of every caller)
establishes its stack-generic contract, with the run's side conditions as the
call preconditions. -/
theorem symCalleeContract_of_run {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) {calleeBody : CapturedMir} {args : List SymVal}
    {k : Nat} {v : SymVal} {fin : SymProg} {cs : List SymCond}
    (hRun : symProgRunSteps cfg k (symCalleeEntry calleeBody args []) = .ret v fin cs) :
    SymCalleeContract cfg base calleeBody args cs v k :=
  fun env _ _ _ hc hInto => symCallExec_of_run hMem hRun hInto env hc

/-- `symCalleeContract_of_run` through a dense `SymBlockCtx` block lookup. -/
theorem symCalleeContract_of_runWith {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) (ctx : SymBlockCtx cfg.body) {calleeBody : CapturedMir}
    {args : List SymVal} {k : Nat} {v : SymVal} {fin : SymProg} {cs : List SymCond}
    (hRun : symProgRunStepsWith cfg ctx.tree.lookup? k (symCalleeEntry calleeBody args []) =
      .ret v fin cs) :
    SymCalleeContract cfg base calleeBody args cs v k :=
  symCalleeContract_of_run hMem ((symProgRunStepsWith_blockCtx_eq cfg ctx k _).symm.trans hRun)

/-- **Soundness of one summarized call** (`symProgStepSummary`): the caller's
real `.call` step (`symProgStep cfg p = .step entry cs`, pushing the callee
frame) followed by a discharged `SymCallExec` obligation takes the trusted
machine from the call site to the caller continuation within `steps + 1`
steps, without the callee body ever being stepped symbolically at this call
site. -/
theorem symProgStepSummary_sound {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) {p entry cont : SymProg} {cs : List SymCond}
    {steps : Nat} {env env' : SymEnv}
    (hStep : symProgStep cfg p = .step entry cs) (hc : condsHold env cs)
    (hExec : SymCallExec cfg base env env' entry cont steps) :
    ∃ j, j ≤ steps + 1 ∧
      StepsToV2026 cfg.body j (p.toMachineStateOver base env)
        (cont.toMachineStateOver base env') :=
  match hExec with
  | ⟨j, hj, hSteps⟩ =>
    ⟨j + 1, Nat.succ_le_succ hj,
      StepsToV2026.step (symProgStep_v2026_sound_over hMem hStep env hc) hSteps⟩

/-! ## Part V: Exhaustiveness of Symbolic Forks -/

private theorem symSwitchAlts_foldr_exhaustive (p : SymProg) (d : SymScalar)
    (l : List SymSlot) (o : BasicBlockIdx) (env : SymEnv) :
    ∀ (bs : List (Nat × BasicBlockIdx)) (prior : List Nat),
      (∀ u, u ∈ prior → (d.eval env).bits ≠ u) →
      ∃ c q, (c, q) ∈ bs.foldr
          (fun vt ih prior =>
            (SymCond.switchBranchEq d vt.1 prior, p.jump vt.2 l) :: ih (prior ++ [vt.1]))
          (fun prior => [(SymCond.switchBranchOtherwise d prior, p.jump o l)]) prior ∧
        c.holds env
  | [], prior, h => ⟨_, _, List.Mem.head _, h⟩
  | (v, t) :: rest, prior, h => by
    cases Nat.decEq (d.eval env).bits v with
    | isTrue heq =>
      exact ⟨SymCond.switchBranchEq d v prior, p.jump t l, List.Mem.head _, ⟨heq, h⟩⟩
    | isFalse hne =>
      obtain ⟨c, q, hm, hh⟩ := symSwitchAlts_foldr_exhaustive p d l o env rest (prior ++ [v])
        (fun u hu => by
          rcases List.mem_append.mp hu with h1 | h1
          · exact h u h1
          · cases h1 with
            | head => exact hne
            | tail _ h2 => nomatch h2)
      exact ⟨c, q, List.Mem.tail _ hm, hh⟩

/-- The first-match edge conditions of a symbolic `SwitchInt` fork are
exhaustive: for every environment some alternative is enabled. -/
theorem symSwitchAlts_exhaustive (p : SymProg) (d : SymScalar) (l : List SymSlot)
    (o : BasicBlockIdx) (bs : List (Nat × BasicBlockIdx)) (env : SymEnv) :
    ∃ c q, (c, q) ∈ symSwitchAlts p d l o [] bs ∧ c.holds env := by
  unfold symSwitchAlts
  rw [symSwitchAltsAux_eq_foldr]
  exact symSwitchAlts_foldr_exhaustive p d l o env bs [] (fun _ hu => nomatch hu)

/-- `true` exactly for a fork result. -/
def symResIsBranch : SymStepRes → Bool
  | .step _ _ => false
  | .ret _ _ _ => false
  | .branch _ _ => true
  | .stuck => false

/-- Only `SwitchInt` terminators fork: `.return_`, `.drop`, `.call`, and
`.assert` never produce a `.branch`. -/
private theorem symTerm_not_branch_aux (cfg : SymConfig) (p : SymProg) (body : CapturedMir)
    (span : String) :
    symResIsBranch (symTerm cfg p body ⟨.return_, span⟩) = false ∧
    (∀ place target unwind,
      symResIsBranch (symTerm cfg p body ⟨.drop place target unwind, span⟩) = false) ∧
    (∀ func argOps destination targetBb unwind,
      symResIsBranch
        (symTerm cfg p body ⟨.call func argOps destination (some targetBb) unwind, span⟩) =
          false) ∧
    (∀ cond expected target unwind,
      symResIsBranch (symTerm cfg p body ⟨.assert cond expected target unwind, span⟩) =
        false) := by
  refine ⟨?_, fun place target unwind => ?_,
    fun func argOps destination targetBb unwind => ?_, fun cond expected target unwind => ?_⟩
  · dsimp only [symTerm]
    cases symGet? p.frame.locals 0 with
    | none => rfl
    | some sl =>
      cases sl with
      | dead => rfl
      | uninit => rfl
      | init v =>
        dsimp only
        cases v.containsUninit with
        | true => rfl
        | false =>
          dsimp only
          cases p.stack with
          | nil => rfl
          | cons c r =>
            dsimp only
            cases c.destination.projection with
            | cons _ _ => rfl
            | nil =>
              dsimp only
              cases symGet? c.frame.locals c.destination.local_ with
              | none => rfl
              | some sl2 =>
                cases sl2 with
                | dead => rfl
                | uninit =>
                  dsimp only
                  cases symSet? c.frame.locals c.destination.local_ (SymSlot.init v) <;> rfl
                | init w =>
                  dsimp only
                  cases symSet? c.frame.locals c.destination.local_ (SymSlot.init v) <;> rfl
  · dsimp only [symTerm]
    cases place.projection with
    | cons _ _ => rfl
    | nil =>
      dsimp only
      cases symGet? p.frame.locals place.local_ with
      | none => rfl
      | some sl =>
        cases sl with
        | dead => rfl
        | uninit =>
          dsimp only
          cases symSet? p.frame.locals place.local_ SymSlot.uninit <;> rfl
        | init w =>
          dsimp only
          cases symSet? p.frame.locals place.local_ SymSlot.uninit <;> rfl
  · dsimp only [symTerm]
    cases extractCalleeDefPath? func with
    | none => rfl
    | some defPath =>
      dsimp only
      cases symOperands cfg.body.allocations body.layouts body.localDecls p.frame.locals
          argOps with
      | none => rfl
      | some ra =>
        obtain ⟨args, locals'⟩ := ra
        dsimp only
        cases lookupCallee cfg.callees body.layouts defPath (extractCalleeTypeArgs func)
            cfg.body.traitImpls with
        | some calleeBody => rfl
        | none =>
          dsimp only
          cases isDirectExactDivTarget
              { defPath := defPath, typeArgs := extractCalleeTypeArgs func, fnSig := none
                isIndirect := false } with
          | true => rfl
          | false =>
            dsimp only
            cases classifyRustIntrinsic? defPath with
            | none => rfl
            | some kind =>
              dsimp only
              cases symIntrinsic kind
                  { defPath := defPath, typeArgs := extractCalleeTypeArgs func, fnSig := none
                    isIndirect := false } body.localDecls body.layouts argOps args with
              | none => rfl
              | some rc =>
                obtain ⟨r, cs⟩ := rc
                dsimp only
                cases destination.projection with
                | cons _ _ => rfl
                | nil =>
                  dsimp only
                  cases symGet? locals' destination.local_ with
                  | none => rfl
                  | some sl =>
                    cases sl with
                    | dead => rfl
                    | uninit =>
                      dsimp only
                      cases symSet? locals' destination.local_
                        (SymSlot.init (SymVal.scalar r)) <;> rfl
                    | init w =>
                      dsimp only
                      cases symSet? locals' destination.local_
                        (SymSlot.init (SymVal.scalar r)) <;> rfl
  · dsimp only [symTerm]
    cases symOperand cfg.body.allocations body.layouts body.localDecls p.frame.locals cond with
    | none => rfl
    | some r =>
      obtain ⟨v, locals'⟩ := r
      dsimp only
      cases v.asScalar? <;> rfl

/-- Every fork produced by `symTerm` is exhaustive. -/
theorem symTerm_branch_exhaustive {cfg : SymConfig} {p : SymProg} {body : CapturedMir}
    {term : Terminator} {alts : List (SymCond × SymProg)} {cs : List SymCond}
    (h : symTerm cfg p body term = .branch alts cs) (env : SymEnv) :
    ∃ c q, (c, q) ∈ alts ∧ c.holds env := by
  obtain ⟨kind, span⟩ := term
  have hB : symResIsBranch (symTerm cfg p body ⟨kind, span⟩) = true := by
    rw [h]
    rfl
  obtain ⟨hRet, hDrop, hCall, hAssert⟩ := symTerm_not_branch_aux cfg p body span
  cases kind with
  | switchInt discr targets =>
    dsimp only [symTerm] at h
    cases ho : symOperand cfg.body.allocations body.layouts body.localDecls p.frame.locals
        discr with
    | none => rw [ho] at h; nomatch h
    | some r =>
      obtain ⟨v, locals'⟩ := r
      rw [ho] at h
      dsimp only at h
      cases ha : v.asScalar? with
      | none => rw [ha] at h; nomatch h
      | some a =>
        rw [ha] at h
        dsimp only at h
        cases hk : a.asConst? with
        | some sc => rw [hk] at h; nomatch h
        | none =>
          rw [hk] at h
          injection h with h1 _
          subst h1
          exact symSwitchAlts_exhaustive p a locals' targets.otherwise targets.branches env
  | goto _ => nomatch h
  | return_ =>
    rw [hRet] at hB
    cases hB
  | assert cond expected target unwind =>
    rw [hAssert cond expected target unwind] at hB
    cases hB
  | drop place target unwind =>
    rw [hDrop place target unwind] at hB
    cases hB
  | call func argOps destination target unwind =>
    cases target with
    | none => nomatch h
    | some targetBb =>
      rw [hCall func argOps destination targetBb unwind] at hB
      cases hB
  | unwindResume => nomatch h
  | unwindTerminate => nomatch h
  | unreachable => nomatch h
  | tailCall _ _ => nomatch h
  | inlineAsm _ _ _ => nomatch h

/-- **Fork exhaustiveness**: every `.branch` produced by `symProgStep` has an
enabled alternative under every environment, so discharging each enabled
alternative of a fork covers the real execution. -/
theorem symProgStep_branch_exhaustive {cfg : SymConfig} {p : SymProg}
    {alts : List (SymCond × SymProg)} {cs : List SymCond}
    (h : symProgStep cfg p = .branch alts cs) (env : SymEnv) :
    ∃ c q, (c, q) ∈ alts ∧ c.holds env := by
  obtain ⟨bb, _, hcase⟩ :=
    symProgStep_dispatch_over (symEntryMemory cfg) h (fun h' => SymStepRes.noConfusion h') env
  rcases hcase with ⟨_, _, _, _, _, hr, _⟩ | ⟨_, ht, _⟩
  · nomatch hr
  · exact symTerm_branch_exhaustive ht env

/-! ## Part VI: Stage A — Syntax-Directed `SymPathTree` Construction -/

/-- `cut` applies to a direct call of `defPath` instantiated at `typeArgs` on
`argc` arguments: equal `DefPath` (`stringBeq`), equal arity, and, when the
cut pins a monomorphization, equal type arguments
(`Anneal.MirTyEqV2026.rigidTyListBeqAt`, sound by
`rigidTyListBeqAt_true_sound`). -/
def symCallCutMatches (cut : SymCallCut) (defPath : DefPath) (typeArgs : List RigidTy)
    (argc : Nat) : Bool :=
  stringBeq cut.callee defPath &&
    (Nat.beq cut.arity argc &&
      (match cut.typeArgs with
       | none => true
       | some tys => rigidTyListBeqAt cut.tyFuel tys typeArgs))

/-- A matching cut really names the call's callee, arity, and (when pinned)
type arguments. -/
theorem symCallCutMatches_sound {cut : SymCallCut} {defPath : DefPath}
    {typeArgs : List RigidTy} {argc : Nat}
    (h : symCallCutMatches cut defPath typeArgs argc = true) :
    cut.callee = defPath ∧ cut.arity = argc ∧
      ∀ tys, cut.typeArgs = some tys → tys = typeArgs := by
  unfold symCallCutMatches at h
  refine ⟨stringBeq_sound (band_true_left h),
    natBeq_sound (band_true_left (band_true_right h)), fun tys hTys => ?_⟩
  have h3 := band_true_right (band_true_right h)
  rw [hTys] at h3
  exact rigidTyListBeqAt_true_sound h3

/-- Summary of the first cut in `cuts` that matches the call and accepts its
arguments (`List.foldr`; a matching cut whose `summary` declines falls through
to later cuts). -/
def symFindCallCut? (cuts : List SymCallCut) (defPath : DefPath) (typeArgs : List RigidTy)
    (args : List SymVal) : Option SymCallSummary :=
  List.foldr
    (fun cut acc =>
      match symCallCutMatches cut defPath typeArgs (forceLength args) with
      | true =>
        match cut.summary args with
        | some sm => some sm
        | none => acc
      | false => acc)
    none cuts

/-- Direct call site at terminator `term` of `body`: callee `DefPath`,
monomorphized type arguments, and evaluated symbolic arguments (every
terminator kind an explicit arm). -/
def symCallSiteOfTerm (cfg : SymConfig) (p : SymProg) (body : CapturedMir)
    (term : Terminator) : Option (DefPath × List RigidTy × List SymVal) :=
  match term.kind with
  | .call func argOps _ target _ =>
    match target with
    | none => none
    | some _ =>
      match extractCalleeDefPath? func with
      | none => none
      | some defPath =>
        match symOperands cfg.body.allocations body.layouts body.localDecls p.frame.locals
            argOps with
        | none => none
        | some r => some (defPath, extractCalleeTypeArgs func, r.1)
  | .goto _ => none
  | .switchInt _ _ => none
  | .unwindResume => none
  | .unwindTerminate => none
  | .return_ => none
  | .unreachable => none
  | .drop _ _ _ => none
  | .tailCall _ _ => none
  | .assert _ _ _ _ => none
  | .inlineAsm _ _ _ => none

/-- Direct call site at which `p` stands, if any, fetching root blocks through
`rootLook` exactly as `symProgStepWith` does. Used only to SELECT a
`SymCallCut`; no soundness theorem depends on it. -/
def symCallSiteWith (cfg : SymConfig) (rootLook : Nat → Option BasicBlockData)
    (p : SymProg) : Option (DefPath × List RigidTy × List SymVal) :=
  let site (body : CapturedMir) (bb? : Option BasicBlockData) :
      Option (DefPath × List RigidTy × List SymVal) :=
    match bb? with
    | none => none
    | some bb =>
      forceNatHead p.frame.stmtIdx fun i =>
        match Nat.beq i (forceLength bb.statements) with
        | true => symCallSiteOfTerm cfg p body bb.terminator
        | false => none
  match p.active with
  | none => forceNatHead p.frame.blockIdx fun b => site cfg.body (rootLook b)
  | some activeBody =>
    forceNatHead p.frame.blockIdx fun b =>
      site activeBody (symGet? activeBody.basicBlocks b)

/-- A proposed call cut at a symbolic step `p → q`: the summarized callee, its
evaluated arguments, the summary, and the caller continuation after the
return. -/
structure SymCutHit : Type where
  callee : DefPath
  args : List SymVal
  summary : SymCallSummary
  cont : SymProg

/-- The cut oracle of `cuts`: for a symbolic step `p → q` that pushed a callee
frame (`q.stack = saved :: p.stack`) at a direct call site matched by a cut,
propose the caller continuation obtained by returning the summary's value into
the saved caller frame (`symReturnInto`). Declines (`none`) otherwise, in which
case the call is inlined normally. -/
def symCallCutOracle (cfg : SymConfig) (rootLook : Nat → Option BasicBlockData)
    (cuts : List SymCallCut) (p q : SymProg) : Option SymCutHit :=
  match cuts with
  | [] => none
  | _ :: _ =>
    match q.stack with
    | [] => none
    | saved :: rest =>
      match Nat.beq (forceLength rest) (forceLength p.stack) with
      | false => none
      | true =>
        match symCallSiteWith cfg rootLook p with
        | none => none
        | some site =>
          match symFindCallCut? cuts site.1 site.2.1 site.2.2 with
          | none => none
          | some sm =>
            match symReturnInto sm.ret saved rest with
            | .step cont cs =>
              match cs with
              | [] => some { callee := site.1, args := site.2.2, summary := sm, cont := cont }
              | _ :: _ => none
            | .ret _ _ _ => none
            | .branch _ _ => none
            | .stuck => none

/-- **Structure of an accepted cut proposal**: `q` has a saved caller frame on
top of its stack, and the proposed continuation is exactly the symbolic return
of the summary's value into that frame over the rest of the stack. (These are
the `hEntry` / `hCont` side facts of `SymTreeHolds.callCut_of_contract`.) -/
theorem symCallCutOracle_spec {cfg : SymConfig} {rootLook : Nat → Option BasicBlockData}
    {cuts : List SymCallCut} {p q : SymProg} {hit : SymCutHit}
    (h : symCallCutOracle cfg rootLook cuts p q = some hit) :
    ∃ saved rest, q.stack = saved :: rest ∧
      symReturnInto hit.summary.ret saved rest = .step hit.cont [] := by
  unfold symCallCutOracle at h
  cases cuts with
  | nil => nomatch h
  | cons c cs =>
    dsimp only at h
    cases hStk : q.stack with
    | nil => rw [hStk] at h; nomatch h
    | cons saved rest =>
      rw [hStk] at h
      dsimp only at h
      cases hLen : Nat.beq (forceLength rest) (forceLength p.stack) with
      | false => rw [hLen] at h; nomatch h
      | true =>
        rw [hLen] at h
        dsimp only at h
        cases hSite : symCallSiteWith cfg rootLook p with
        | none => rw [hSite] at h; nomatch h
        | some site =>
          rw [hSite] at h
          dsimp only at h
          cases hFind : symFindCallCut? (c :: cs) site.1 site.2.1 site.2.2 with
          | none => rw [hFind] at h; nomatch h
          | some sm =>
            rw [hFind] at h
            dsimp only at h
            cases hRet : symReturnInto sm.ret saved rest with
            | step cont cs' =>
              rw [hRet] at h
              dsimp only at h
              cases cs' with
              | nil =>
                injection h with h
                subst h
                exact ⟨saved, rest, rfl, hRet⟩
              | cons _ _ => nomatch h
            | ret _ _ _ => rw [hRet] at h; nomatch h
            | branch _ _ => rw [hRet] at h; nomatch h
            | stuck => rw [hRet] at h; nomatch h

/-- Resume exploration at a jump target or call-cut continuation `q`: end the
path in an active continuation leaf if `q` is a checkpoint (`stop q`), else
continue with `rec`. -/
def symTreeResume (stop : SymProg → Bool) (rec : SymProg → SymPathTree) (q : SymProg) :
    SymPathTree :=
  match stop q with
  | true => .cont q []
  | false => rec q

/-- Subtrees of a fork: explore each alternative's (forced) target state with
`child`, keeping its edge condition. -/
def symTreeAlts (child : SymProg → SymPathTree) (alts : List (SymCond × SymProg)) :
    List (SymCond × SymPathTree) :=
  forceFoldr
    (fun cq acc =>
      match forceSymProg cq.2 some with
      | some q' => (cq.1, child q') :: acc
      | none => (cq.1, .stuck []) :: acc)
    [] alts

/-- Emit a `.callCut` node for an accepted cut proposal whose step budget fits
in the remaining fuel `n`; the subtree resumes from the (forced) caller
continuation after skipping the callee's `steps` (or ends there, if the
continuation is a checkpoint). -/
def symTreeCutStep (stop : SymProg → Bool) (n : Nat)
    (ih : Nat → (List SymCond → List SymCond) → SymProg → SymPathTree)
    (acc : List SymCond → List SymCond) (cs : List SymCond) (q : SymProg) :
    Option SymCutHit → Option SymPathTree
  | none => none
  | some hit =>
    match Nat.ble hit.summary.steps n with
    | false => none
    | true =>
      match forceSymProg hit.cont some with
      | none => none
      | some cont' =>
        some (.callCut
          { callee := hit.callee, args := hit.args, ret := hit.summary.ret
            pre := hit.summary.pre, steps := hit.summary.steps, entry := q, cont := cont' }
          (acc cs) (symTreeResume stop (ih hit.summary.steps (fun tl => tl)) cont'))

/-- Stage-A core (`@Nat.rec` on the trusted-step budget `fuel`, zero
`._unsafe_rec`): builds the `SymPathTree` of `p` under the symbolic stepper
`step`, the cut oracle `cutAt`, and the checkpoint predicate `stop`.

* `skip` burns budget without stepping (the trusted steps a preceding call cut
  consumed), so `fuel` bounds real `v2026Step`s (`symTreeCore_sound`).
* `acc` is the difference list of the side conditions since the last node.
* Every successor, fork target, and cut continuation is forced
  (`forceSymProg`) in the discriminant of a `match`; no condition is ever
  simplified or decided.
* At `fuel = 0`, and at any successor, fork target, or call-cut continuation
  accepted by `stop`, the tree ends in an active continuation leaf `.cont`. -/
def symTreeCore (step : SymProg → SymStepRes)
    (cutAt : SymProg → SymProg → Option SymCutHit) (stop : SymProg → Bool) (fuel : Nat) :
    Nat → (List SymCond → List SymCond) → SymProg → SymPathTree :=
  @Nat.rec (fun _ => Nat → (List SymCond → List SymCond) → SymProg → SymPathTree)
    (fun _ acc p => .cont p (acc []))
    (fun n ih skip acc p =>
      match skip with
      | Nat.succ s => ih s acc p
      | Nat.zero =>
        match step p with
        | .step q cs =>
          match forceSymProg q some with
          | none => .stuck (acc [])
          | some q' =>
            match symTreeCutStep stop n ih acc cs q' (cutAt p q') with
            | some t => t
            | none =>
              match stop q' with
              | true => .cont q' (acc cs)
              | false =>
                match forceDiffAppend cs acc some with
                | some acc' => ih 0 acc' q'
                | none => .stuck (acc [])
        | .ret v fin cs => .ret v fin (acc cs)
        | .branch alts cs =>
          .branch (symTreeAlts (symTreeResume stop (ih 0 (fun tl => tl))) alts) (acc cs)
        | .stuck => .stuck (acc []))
    fuel

/-- Never stop at a checkpoint (run to return, fork leaves, or budget). -/
def symNoStop (_ : SymProg) : Bool := false

/-- Root block lookup of `symProgStep`. -/
def symRootLook (cfg : SymConfig) (idx : Nat) : Option BasicBlockData :=
  symGet? cfg.body.basicBlocks idx

/-- **Stage A with checkpoints**: the path tree of `p` within `fuel` trusted
steps per path, cutting calls matched by `cuts`, ending paths at successors
accepted by `stop` (loop headers, cut points) with `.cont` leaves. -/
def symProgExecTreeUntil (cfg : SymConfig) (cuts : List SymCallCut) (stop : SymProg → Bool)
    (fuel : Nat) (p : SymProg) : SymPathTree :=
  symTreeCore (symProgStep cfg) (symCallCutOracle cfg (symRootLook cfg) cuts) stop fuel 0
    (fun tl => tl) p

/-- **Stage A**: the path tree of `p` within `fuel` trusted steps per path,
cutting calls matched by `cuts` (paths that exhaust `fuel` end in `.cont`
leaves; unsupported program points end in `.stuck` leaves). -/
def symProgExecTree (cfg : SymConfig) (cuts : List SymCallCut) (fuel : Nat) (p : SymProg) :
    SymPathTree :=
  symProgExecTreeUntil cfg cuts symNoStop fuel p

/-- **Stage A through a dense `SymBlockCtx`** (`O(log N)` / `O(1)` root block
lookup without unfolding `cfg.body.basicBlocks`), with checkpoints. -/
def symProgExecTreeWith (cfg : SymConfig) (ctx : SymBlockCtx cfg.body)
    (cuts : List SymCallCut) (stop : SymProg → Bool) (fuel : Nat) (p : SymProg) :
    SymPathTree :=
  symTreeCore (symProgStepWith cfg ctx.tree.lookup?)
    (symCallCutOracle cfg ctx.tree.lookup? cuts) stop fuel 0 (fun tl => tl) p

/-! ### Stage-A unfolding laws (forcing removed) -/

theorem symTreeAlts_eq_foldr (child : SymProg → SymPathTree) :
    ∀ alts : List (SymCond × SymProg),
      symTreeAlts child alts = alts.foldr (fun cq acc => (cq.1, child cq.2) :: acc) [] := by
  intro alts
  unfold symTreeAlts
  rw [forceFoldr_eq]
  induction alts with
  | nil => rfl
  | cons cq rest ih =>
    show (match forceSymProg cq.2 some with
      | some q' => (cq.1, child q') :: _
      | none => (cq.1, SymPathTree.stuck []) :: _) = _
    rw [forceSymProg_eq cq.2 some, ih]
    rfl

/-- Every fork alternative has its subtree among the tree alternatives, under
the same edge condition. -/
theorem symTreeAlts_mem (child : SymProg → SymPathTree) :
    ∀ {alts : List (SymCond × SymProg)} {c : SymCond} {q : SymProg},
      (c, q) ∈ alts → (c, child q) ∈ symTreeAlts child alts := by
  intro alts c q h
  rw [symTreeAlts_eq_foldr]
  induction alts with
  | nil => nomatch h
  | cons cq rest ih =>
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (ih h')

theorem symTreeCutStep_none (stop : SymProg → Bool) (n : Nat)
    (ih : Nat → (List SymCond → List SymCond) → SymProg → SymPathTree)
    (acc : List SymCond → List SymCond) (cs : List SymCond) (q : SymProg) :
    symTreeCutStep stop n ih acc cs q none = none := rfl

theorem symTreeCutStep_some (stop : SymProg → Bool) (n : Nat)
    (ih : Nat → (List SymCond → List SymCond) → SymProg → SymPathTree)
    (acc : List SymCond → List SymCond) (cs : List SymCond) (q : SymProg) (hit : SymCutHit) :
    symTreeCutStep stop n ih acc cs q (some hit) =
      match Nat.ble hit.summary.steps n with
      | false => none
      | true =>
        some (.callCut
          { callee := hit.callee, args := hit.args, ret := hit.summary.ret
            pre := hit.summary.pre, steps := hit.summary.steps, entry := q, cont := hit.cont }
          (acc cs) (symTreeResume stop (ih hit.summary.steps (fun tl => tl)) hit.cont)) := by
  show (match Nat.ble hit.summary.steps n with
    | false => none
    | true =>
      match forceSymProg hit.cont some with
      | none => none
      | some cont' =>
        some (SymPathTree.callCut
          { callee := hit.callee, args := hit.args, ret := hit.summary.ret
            pre := hit.summary.pre, steps := hit.summary.steps, entry := q, cont := cont' }
          (acc cs) (symTreeResume stop (ih hit.summary.steps (fun tl => tl)) cont'))) = _
  rw [forceSymProg_eq hit.cont some]

theorem symTreeCore_zero (step : SymProg → SymStepRes)
    (cutAt : SymProg → SymProg → Option SymCutHit) (stop : SymProg → Bool) (skip : Nat)
    (acc : List SymCond → List SymCond) (p : SymProg) :
    symTreeCore step cutAt stop 0 skip acc p = .cont p (acc []) := rfl

theorem symTreeCore_succ_skip (step : SymProg → SymStepRes)
    (cutAt : SymProg → SymProg → Option SymCutHit) (stop : SymProg → Bool) (n s : Nat)
    (acc : List SymCond → List SymCond) (p : SymProg) :
    symTreeCore step cutAt stop (n + 1) (s + 1) acc p = symTreeCore step cutAt stop n s acc p :=
  rfl

/-- One productive step of `symTreeCore`, with forcing removed
(`forceSymProg_eq`, `forceDiffAppend_eq`). -/
theorem symTreeCore_succ_zero (step : SymProg → SymStepRes)
    (cutAt : SymProg → SymProg → Option SymCutHit) (stop : SymProg → Bool) (n : Nat)
    (acc : List SymCond → List SymCond) (p : SymProg) :
    symTreeCore step cutAt stop (n + 1) 0 acc p =
      match step p with
      | .step q cs =>
        match symTreeCutStep stop n (symTreeCore step cutAt stop n) acc cs q (cutAt p q) with
        | some t => t
        | none =>
          match stop q with
          | true => .cont q (acc cs)
          | false => symTreeCore step cutAt stop n 0 (fun tl => acc (cs ++ tl)) q
      | .ret v fin cs => .ret v fin (acc cs)
      | .branch alts cs =>
        .branch
          (symTreeAlts (symTreeResume stop (symTreeCore step cutAt stop n 0 (fun tl => tl))) alts)
          (acc cs)
      | .stuck => .stuck (acc []) := by
  show (match step p with
    | .step q cs =>
      match forceSymProg q some with
      | none => SymPathTree.stuck (acc [])
      | some q' =>
        match symTreeCutStep stop n (symTreeCore step cutAt stop n) acc cs q' (cutAt p q') with
        | some t => t
        | none =>
          match stop q' with
          | true => SymPathTree.cont q' (acc cs)
          | false =>
            match forceDiffAppend cs acc some with
            | some acc' => symTreeCore step cutAt stop n 0 acc' q'
            | none => SymPathTree.stuck (acc [])
    | .ret v fin cs => SymPathTree.ret v fin (acc cs)
    | .branch alts cs =>
      SymPathTree.branch
        (symTreeAlts (symTreeResume stop (symTreeCore step cutAt stop n 0 (fun tl => tl))) alts)
        (acc cs)
    | .stuck => SymPathTree.stuck (acc [])) = _
  cases step p with
  | step q cs =>
    dsimp only
    rw [forceSymProg_eq q some]
    dsimp only
    cases symTreeCutStep stop n (symTreeCore step cutAt stop n) acc cs q (cutAt p q) with
    | some t => rfl
    | none =>
      dsimp only
      cases stop q with
      | true => rfl
      | false =>
        dsimp only
        rw [forceDiffAppend_eq cs acc some]
  | ret _ _ _ => rfl
  | branch _ _ => rfl
  | stuck => rfl

/-! ## Part VII: Stage B — Leaf-Only Discharge, Pruning, and Call-Cut Discharge -/

/-- **Stage-B obligation** of a `SymPathTree` under `env`, over base memory
`base`, against the trusted-outcome postcondition `post` and the trusted
checkpoint predicate `Q`:

* side conditions (`conds`) of every node on a feasible path are PROOF
  OBLIGATIONS (they guarantee trusted definedness: no UB, no failed
  `Assert`);
* a `.ret` leaf must satisfy `post` on the trusted normal outcome it denotes;
* a `.cont` leaf must satisfy `Q` on the trusted machine state it denotes
  (`Q` can itself be a continuation `ReachesDoneWithinV2026` /
  `execStepOutcome` predicate, or `fun _ => False` for whole-function trees);
* at a `.branch`, each alternative is discharged UNDER its edge condition
  (an assumption): infeasible alternatives are pruned by refuting the edge
  condition (`SymTreeHolds.of_false`, `SymTreeHolds.of_certCut`);
* a `.callCut` requires the call preconditions and the semantic
  `SymCallExec` obligation: real trusted execution of the callee from the
  pushed entry state to the caller continuation, under an environment `env'`
  for the rest of the path;
* a `.stuck` leaf can never be discharged (it has no introduction rule), only
  pruned beneath an infeasible edge. -/
inductive SymTreeHolds (cfg : SymConfig) (base : Memory) (post : MirOutcome → Prop)
    (Q : MachineState → Prop) : SymEnv → SymPathTree → Prop where
  | ret {env : SymEnv} {v : SymVal} {fin : SymProg} {cs : List SymCond}
      (hConds : condsHold env cs)
      (hPost : post (.normal (v.eval env, (fin.toMachineStateOver base env).memory))) :
      SymTreeHolds cfg base post Q env (.ret v fin cs)
  | cont {env : SymEnv} {p : SymProg} {cs : List SymCond}
      (hConds : condsHold env cs) (hQ : Q (p.toMachineStateOver base env)) :
      SymTreeHolds cfg base post Q env (.cont p cs)
  | branch {env : SymEnv} {alts : List (SymCond × SymPathTree)} {cs : List SymCond}
      (hConds : condsHold env cs)
      (hAlts : ∀ c t, (c, t) ∈ alts → c.holds env → SymTreeHolds cfg base post Q env t) :
      SymTreeHolds cfg base post Q env (.branch alts cs)
  | callCut {env : SymEnv} {info : SymCallCutInfo} {cs : List SymCond} {next : SymPathTree}
      (env' : SymEnv) (hConds : condsHold env cs) (hPre : condsHold env info.pre)
      (hExec : SymCallExec cfg base env env' info.entry info.cont info.steps)
      (hNext : SymTreeHolds cfg base post Q env' next) :
      SymTreeHolds cfg base post Q env (.callCut info cs next)

theorem SymTreeHolds.ret_inv {cfg : SymConfig} {base : Memory} {post : MirOutcome → Prop}
    {Q : MachineState → Prop} {env : SymEnv} {v : SymVal} {fin : SymProg} {cs : List SymCond}
    (h : SymTreeHolds cfg base post Q env (.ret v fin cs)) :
    condsHold env cs ∧
      post (.normal (v.eval env, (fin.toMachineStateOver base env).memory)) := by
  cases h with
  | ret h1 h2 => exact ⟨h1, h2⟩

theorem SymTreeHolds.cont_inv {cfg : SymConfig} {base : Memory} {post : MirOutcome → Prop}
    {Q : MachineState → Prop} {env : SymEnv} {p : SymProg} {cs : List SymCond}
    (h : SymTreeHolds cfg base post Q env (.cont p cs)) :
    condsHold env cs ∧ Q (p.toMachineStateOver base env) := by
  cases h with
  | cont h1 h2 => exact ⟨h1, h2⟩

theorem SymTreeHolds.branch_inv {cfg : SymConfig} {base : Memory} {post : MirOutcome → Prop}
    {Q : MachineState → Prop} {env : SymEnv} {alts : List (SymCond × SymPathTree)}
    {cs : List SymCond} (h : SymTreeHolds cfg base post Q env (.branch alts cs)) :
    condsHold env cs ∧
      ∀ c t, (c, t) ∈ alts → c.holds env → SymTreeHolds cfg base post Q env t := by
  cases h with
  | branch h1 h2 => exact ⟨h1, h2⟩

theorem SymTreeHolds.callCut_inv {cfg : SymConfig} {base : Memory} {post : MirOutcome → Prop}
    {Q : MachineState → Prop} {env : SymEnv} {info : SymCallCutInfo} {cs : List SymCond}
    {next : SymPathTree} (h : SymTreeHolds cfg base post Q env (.callCut info cs next)) :
    condsHold env cs ∧ condsHold env info.pre ∧
      ∃ env', SymCallExec cfg base env env' info.entry info.cont info.steps ∧
        SymTreeHolds cfg base post Q env' next := by
  cases h with
  | callCut env' h1 h2 h3 h4 => exact ⟨h1, h2, env', h3, h4⟩

/-- A `.stuck` leaf has no discharge: fail closed. -/
theorem SymTreeHolds.stuck_inv {cfg : SymConfig} {base : Memory} {post : MirOutcome → Prop}
    {Q : MachineState → Prop} {env : SymEnv} {cs : List SymCond}
    (h : SymTreeHolds cfg base post Q env (.stuck cs)) : False := by
  cases h

/-- **Leaf-only pruning**: any subtree beneath contradictory path conditions
holds. -/
theorem SymTreeHolds.of_false {cfg : SymConfig} {base : Memory} {post : MirOutcome → Prop}
    {Q : MachineState → Prop} {env : SymEnv} (t : SymPathTree) (hFalse : False) :
    SymTreeHolds cfg base post Q env t :=
  False.elim hFalse

/-- **Leaf-only pruning from accumulated path conditions**: a subtree whose
accumulated path conditions `pc` hold but imply `False` is pruned. -/
theorem SymTreeHolds.of_unsat {cfg : SymConfig} {base : Memory} {post : MirOutcome → Prop}
    {Q : MachineState → Prop} {env : SymEnv} (t : SymPathTree) {pc : List SymCond}
    (hPc : condsHold env pc) (hUnsat : condsHold env pc → False) :
    SymTreeHolds cfg base post Q env t :=
  False.elim (hUnsat hPc)

/-- **Certificate pruning**: prune an infeasible subtree in `O(1)` kernel steps
from a sealed `Framework.StepWp.BoolCertCut` certificate and a caller-supplied
refutation `check cert = true → False` (for instance the soundness theorem of
a reflective path-condition checker applied to the path conditions in
context). -/
theorem SymTreeHolds.of_certCut {Code : Type} {check : Code → Bool} {cert : Code}
    {cfg : SymConfig} {base : Memory} {post : MirOutcome → Prop} {Q : MachineState → Prop}
    {env : SymEnv} (t : SymPathTree) (hRefute : check cert = true → False)
    (hCut : BoolCertCut check cert) : SymTreeHolds cfg base post Q env t :=
  False.elim (BoolCertCut.elim hRefute hCut)

/-- **Monotonicity** in the postcondition and the checkpoint predicate. -/
theorem SymTreeHolds.mono {cfg : SymConfig} {base : Memory}
    {post₁ post₂ : MirOutcome → Prop} {Q₁ Q₂ : MachineState → Prop}
    (hPost : ∀ out, post₁ out → post₂ out) (hQ : ∀ s, Q₁ s → Q₂ s)
    {env : SymEnv} {t : SymPathTree} (h : SymTreeHolds cfg base post₁ Q₁ env t) :
    SymTreeHolds cfg base post₂ Q₂ env t := by
  induction h with
  | ret hc hp => exact .ret hc (hPost _ hp)
  | cont hc hq => exact .cont hc (hQ _ hq)
  | branch hc _ ih => exact .branch hc ih
  | callCut env' hc hpre hexec _ ih => exact .callCut env' hc hpre hexec ih

/-- No alternatives: nothing to discharge. -/
theorem symAltsHold_nil {P : SymCond → SymPathTree → Prop} :
    ∀ c t, (c, t) ∈ ([] : List (SymCond × SymPathTree)) → P c t :=
  fun _ _ h => nomatch h

/-- Discharge fork alternatives one at a time, in order. -/
theorem symAltsHold_cons {P : SymCond → SymPathTree → Prop} {c₀ : SymCond}
    {t₀ : SymPathTree} {rest : List (SymCond × SymPathTree)} (hHead : P c₀ t₀)
    (hRest : ∀ c t, (c, t) ∈ rest → P c t) :
    ∀ c t, (c, t) ∈ (c₀, t₀) :: rest → P c t := by
  intro c t h
  cases h with
  | head => exact hHead
  | tail _ h' => exact hRest c t h'

/-- Call-cut discharge in the same environment (the summary's return value is
an expression over the caller's symbolic variables or a concrete value). -/
theorem SymTreeHolds.callCut_same_env {cfg : SymConfig} {base : Memory}
    {post : MirOutcome → Prop} {Q : MachineState → Prop} {env : SymEnv}
    {info : SymCallCutInfo} {cs : List SymCond} {next : SymPathTree}
    (hConds : condsHold env cs) (hPre : condsHold env info.pre)
    (hExec : SymCallExec cfg base env env info.entry info.cont info.steps)
    (hNext : SymTreeHolds cfg base post Q env next) :
    SymTreeHolds cfg base post Q env (.callCut info cs next) :=
  .callCut env hConds hPre hExec hNext

/-- **Modular call-cut discharge from a callee contract.** If the node's entry
state is the callee's entry above the caller's saved frame and the node's
continuation is the return of the summarized value into that frame (both
`rfl` on the trees Stage A builds), the `SymCallExec` obligation follows from
the callee's separately proved stack-generic `SymCalleeContract` alone,
without stepping the callee. -/
theorem SymTreeHolds.callCut_of_contract {cfg : SymConfig} {base : Memory}
    {post : MirOutcome → Prop} {Q : MachineState → Prop} {env : SymEnv}
    {info : SymCallCutInfo} {cs : List SymCond} {next : SymPathTree}
    {calleeBody : CapturedMir} {args : List SymVal} {pre : List SymCond}
    {caller : SymSaved} {rest : List SymSaved}
    (hContract : SymCalleeContract cfg base calleeBody args pre info.ret info.steps)
    (hEntry : info.entry = symCalleeEntry calleeBody args (caller :: rest))
    (hCont : symReturnInto info.ret caller rest = .step info.cont [])
    (hConds : condsHold env cs) (hPre : condsHold env info.pre)
    (hContractPre : condsHold env pre)
    (hNext : SymTreeHolds cfg base post Q env next) :
    SymTreeHolds cfg base post Q env (.callCut info cs next) :=
  .callCut env hConds hPre
    (hEntry ▸ hContract env caller rest info.cont hContractPre hCont) hNext

/-! ## Part VIII: Adequacy against the Trusted Machine -/

/-- Adequacy of `symTreeResume`: a checkpoint leaf is a checkpoint state;
otherwise defer to the adequacy of the resumed exploration. -/
theorem symTreeResume_sound {cfg : SymConfig} {base : Memory} {post : MirOutcome → Prop}
    {Q : MachineState → Prop} {stop : SymProg → Bool} {rec : SymProg → SymPathTree}
    {q : SymProg} {env : SymEnv} {m : Nat}
    (h : SymTreeHolds cfg base post Q env (symTreeResume stop rec q))
    (hRec : SymTreeHolds cfg base post Q env (rec q) →
      ReachesOrCutWithinV2026 cfg.body post Q m (q.toMachineStateOver base env)) :
    ReachesOrCutWithinV2026 cfg.body post Q m (q.toMachineStateOver base env) := by
  unfold symTreeResume at h
  cases hStop : stop q with
  | true =>
    rw [hStop] at h
    exact reachesOrCut_of_cut h.cont_inv.2 m
  | false =>
    rw [hStop] at h
    exact hRec h

/-- **Core adequacy of the two-stage executor.** If the Stage-B obligation
holds for the Stage-A tree of `p` (any cut oracle `cutAt`, any checkpoint
predicate `stop`), then the unmodified trusted machine, started from the state
`p` denotes over ANY compatible base memory, within `fuel - skip` real
`v2026Step`s either returns normally satisfying `post` or stands at a
checkpoint state satisfying `Q`; and the side conditions accumulated so far
hold. Call cuts are sound for any oracle: the proof uses only the real push
step and the node's `SymCallExec` obligation. -/
theorem symTreeCore_sound {cfg : SymConfig} {base : Memory} (hMem : SymMemCompat cfg base)
    {step : SymProg → SymStepRes} (hStep : ∀ p, step p = symProgStep cfg p)
    (cutAt : SymProg → SymProg → Option SymCutHit) (stop : SymProg → Bool)
    {post : MirOutcome → Prop} {Q : MachineState → Prop} :
    ∀ (fuel skip : Nat) (acc : List SymCond → List SymCond) (pre : List SymCond)
      (p : SymProg) (env : SymEnv),
      (∀ tl, acc tl = pre ++ tl) →
      SymTreeHolds cfg base post Q env (symTreeCore step cutAt stop fuel skip acc p) →
      condsHold env pre ∧
        ReachesOrCutWithinV2026 cfg.body post Q (fuel - skip) (p.toMachineStateOver base env)
  | 0, skip, acc, pre, p, env, hAcc, h => by
    rw [symTreeCore_zero] at h
    obtain ⟨hc, hq⟩ := h.cont_inv
    rw [hAcc []] at hc
    rw [Nat.zero_sub]
    exact ⟨((condsHold_append env pre []).mp hc).1, hq⟩
  | n + 1, s + 1, acc, pre, p, env, hAcc, h => by
    rw [symTreeCore_succ_skip] at h
    rw [Nat.succ_sub_succ]
    exact symTreeCore_sound hMem hStep cutAt stop n s acc pre p env hAcc h
  | n + 1, 0, acc, pre, p, env, hAcc, h => by
    rw [symTreeCore_succ_zero] at h
    show condsHold env pre ∧
      ReachesOrCutWithinV2026 cfg.body post Q (n + 1) (p.toMachineStateOver base env)
    cases hs : step p with
    | ret v fin cs =>
      rw [hs] at h
      have hs' : symProgStep cfg p = .ret v fin cs := (hStep p).symm.trans hs
      obtain ⟨hc, hp⟩ := h.ret_inv
      rw [hAcc cs] at hc
      obtain ⟨hfin, _, _⟩ := symProgStep_ret_sound_over hMem hs' env
      subst hfin
      exact ⟨((condsHold_append env pre cs).mp hc).1,
        reachesOrCut_of_done (symProgStep_ret_v2026_sound_over hMem hs' env) hp n⟩
    | stuck =>
      rw [hs] at h
      exact False.elim h.stuck_inv
    | branch alts cs =>
      rw [hs] at h
      have hs' : symProgStep cfg p = .branch alts cs := (hStep p).symm.trans hs
      obtain ⟨hc, hAlts⟩ := h.branch_inv
      rw [hAcc cs] at hc
      obtain ⟨c, q, hm, hh⟩ := symProgStep_branch_exhaustive hs' env
      have hSub := hAlts c _ (symTreeAlts_mem _ hm) hh
      have hR := symTreeResume_sound hSub (fun hT =>
        (symTreeCore_sound hMem hStep cutAt stop n 0 (fun tl => tl) [] q env
          (fun _ => rfl) hT).2)
      exact ⟨((condsHold_append env pre cs).mp hc).1,
        reachesOrCut_of_step ((symProgStep_branch_sound_over hMem hs' env).2 c q hm hh) hR⟩
    | step q cs =>
      rw [hs] at h
      dsimp only at h
      have hs' : symProgStep cfg p = .step q cs := (hStep p).symm.trans hs
      have hPlain :
          SymTreeHolds cfg base post Q env
            (match stop q with
            | true => SymPathTree.cont q (acc cs)
            | false => symTreeCore step cutAt stop n 0 (fun tl => acc (cs ++ tl)) q) →
          condsHold env pre ∧
            ReachesOrCutWithinV2026 cfg.body post Q (n + 1) (p.toMachineStateOver base env) := by
        intro hT
        cases hStop : stop q with
        | true =>
          rw [hStop] at hT
          obtain ⟨hc, hq⟩ := hT.cont_inv
          rw [hAcc cs] at hc
          have hc' := (condsHold_append env pre cs).mp hc
          exact ⟨hc'.1, reachesOrCut_of_step
            (symProgStep_v2026_sound_over hMem hs' env hc'.2) (reachesOrCut_of_cut hq n)⟩
        | false =>
          rw [hStop] at hT
          obtain ⟨hc, hR⟩ :=
            symTreeCore_sound hMem hStep cutAt stop n 0 (fun tl => acc (cs ++ tl)) (pre ++ cs)
              q env (fun tl => (hAcc (cs ++ tl)).trans (List.append_assoc pre cs tl).symm) hT
          have hc' := (condsHold_append env pre cs).mp hc
          exact ⟨hc'.1, reachesOrCut_of_step
            (symProgStep_v2026_sound_over hMem hs' env hc'.2) hR⟩
      cases hCut : cutAt p q with
      | none =>
        rw [hCut, symTreeCutStep_none] at h
        exact hPlain h
      | some hit =>
        rw [hCut, symTreeCutStep_some] at h
        cases hBle : Nat.ble hit.summary.steps n with
        | false =>
          rw [hBle] at h
          exact hPlain h
        | true =>
          rw [hBle] at h
          obtain ⟨hc, _, env', ⟨j, hj, hSteps⟩, hNext⟩ := h.callCut_inv
          rw [hAcc cs] at hc
          have hc' := (condsHold_append env pre cs).mp hc
          have hR := symTreeResume_sound hNext (fun hT =>
            (symTreeCore_sound hMem hStep cutAt stop n hit.summary.steps (fun tl => tl) []
              hit.cont env' (fun _ => rfl) hT).2)
          have hLe : hit.summary.steps ≤ n := Nat.le_of_ble_eq_true hBle
          have hBound : j + (n - hit.summary.steps) ≤ n :=
            Nat.le_trans (Nat.add_le_add_right hj _) (Nat.le_of_eq (Nat.add_sub_of_le hLe))
          exact ⟨hc'.1, reachesOrCut_of_step
            (symProgStep_v2026_sound_over hMem hs' env hc'.2)
            (ReachesOrCutWithinV2026.mono hBound (reachesOrCut_of_stepsTo hSteps hR))⟩

/-- **Adequacy of Stage A + Stage B with checkpoints**
(`symProgExecTreeUntil`). -/
theorem symTreeHolds_sound {cfg : SymConfig} {base : Memory} (hMem : SymMemCompat cfg base)
    {cuts : List SymCallCut} {stop : SymProg → Bool} {fuel : Nat} {p : SymProg}
    {tree : SymPathTree} {env : SymEnv} {post : MirOutcome → Prop} {Q : MachineState → Prop}
    (hTree : symProgExecTreeUntil cfg cuts stop fuel p = tree)
    (hHolds : SymTreeHolds cfg base post Q env tree) :
    ReachesOrCutWithinV2026 cfg.body post Q fuel (p.toMachineStateOver base env) := by
  subst hTree
  exact (symTreeCore_sound hMem (fun _ => rfl) _ stop fuel 0 (fun tl => tl) [] p env
    (fun _ => rfl) hHolds).2

/-- Adequacy of `symProgExecTreeWith` (dense `SymBlockCtx` block lookup). -/
theorem symTreeHoldsWith_sound {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) (ctx : SymBlockCtx cfg.body) {cuts : List SymCallCut}
    {stop : SymProg → Bool} {fuel : Nat} {p : SymProg} {tree : SymPathTree} {env : SymEnv}
    {post : MirOutcome → Prop} {Q : MachineState → Prop}
    (hTree : symProgExecTreeWith cfg ctx cuts stop fuel p = tree)
    (hHolds : SymTreeHolds cfg base post Q env tree) :
    ReachesOrCutWithinV2026 cfg.body post Q fuel (p.toMachineStateOver base env) := by
  subst hTree
  exact (symTreeCore_sound hMem (symProgStepWith_blockCtx_eq cfg ctx) _ stop fuel 0
    (fun tl => tl) [] p env (fun _ => rfl) hHolds).2

/-- **Adequacy of `symProgExecTree`**: discharging every feasible leaf and
call cut of the Stage-A tree makes the real `V2026_06_01` machine, from the
state `p` denotes over any compatible base memory, return normally satisfying
`post` (or stand at a budget-exhaustion checkpoint satisfying `Q`) within
`fuel` trusted steps. -/
theorem symProgExecTree_sound {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) {cuts : List SymCallCut} {fuel : Nat} {p : SymProg}
    {tree : SymPathTree} {env : SymEnv} {post : MirOutcome → Prop} {Q : MachineState → Prop}
    (hTree : symProgExecTree cfg cuts fuel p = tree)
    (hHolds : SymTreeHolds cfg base post Q env tree) :
    ReachesOrCutWithinV2026 cfg.body post Q fuel (p.toMachineStateOver base env) :=
  symTreeHolds_sound hMem hTree hHolds

/-- `symProgExecTree_sound` without checkpoints: `ReachesDoneWithinV2026`. -/
theorem symProgExecTree_reachesDone {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) {cuts : List SymCallCut} {fuel : Nat} {p : SymProg}
    {tree : SymPathTree} {env : SymEnv} {post : MirOutcome → Prop}
    (hTree : symProgExecTree cfg cuts fuel p = tree)
    (hHolds : SymTreeHolds cfg base post (fun _ => False) env tree) :
    ReachesDoneWithinV2026 cfg.body post fuel (p.toMachineStateOver base env) :=
  reachesOrCut_false_iff.mp (symProgExecTree_sound hMem hTree hHolds)

/-- Checkpointed adequacy resumed by a continuation: if every `.cont` leaf
state reaches `.done` within `m` further steps, the whole run does within
`fuel + m`. -/
theorem symTreeHolds_sound_resume {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) {cuts : List SymCallCut} {stop : SymProg → Bool}
    {fuel m : Nat} {p : SymProg} {tree : SymPathTree} {env : SymEnv}
    {post : MirOutcome → Prop}
    (hTree : symProgExecTreeUntil cfg cuts stop fuel p = tree)
    (hHolds : SymTreeHolds cfg base post (ReachesDoneWithinV2026 cfg.body post m) env tree) :
    ReachesDoneWithinV2026 cfg.body post (fuel + m) (p.toMachineStateOver base env) :=
  reachesDoneWithin_of_reachesOrCut (symTreeHolds_sound hMem hTree hHolds) (fun _ h => h)

/-! ## Part IX: Entry-Level Bridges -/

/-- Entry bridge to `ExecWithinStepsV2026` (stateless whole-function
execution on the concrete arguments denoted by the symbolic entry). -/
theorem symProgExecTree_entry_execWithinSteps {cfg : SymConfig} {cuts : List SymCallCut}
    {fuel : Nat} {args : List SymVal} {tree : SymPathTree} {env : SymEnv}
    {post : MirOutcome → Prop}
    (hTree : symProgExecTree cfg cuts fuel (symProgEntry cfg args) = tree)
    (hHolds : SymTreeHolds cfg (symEntryMemory cfg) post (fun _ => False) env tree) :
    ExecWithinStepsV2026 cfg.body (symValsEval env args) cfg.callees post fuel := by
  have hR := symProgExecTree_reachesDone (symMemCompat_entry cfg) hTree hHolds
  unfold ExecWithinStepsV2026
  rw [← symProgEntry_toMachineState]
  exact hR

/-- Entry bridge to `ExecStatefulWithinStepsV2026` over EVERY compatible entry
memory (`SymStatefulMemCompat`). -/
theorem symProgExecTree_entry_execStatefulWithinSteps {cfg : SymConfig} {mem : Memory}
    (hMem : SymStatefulMemCompat cfg mem) {cuts : List SymCallCut} {fuel : Nat}
    {args : List SymVal} {tree : SymPathTree} {env : SymEnv} {post : MirOutcome → Prop}
    (hTree : symProgExecTree cfg cuts fuel (symProgEntry cfg args) = tree)
    (hHolds : SymTreeHolds cfg (symStatefulInitMem cfg mem) post (fun _ => False) env tree) :
    ExecStatefulWithinStepsV2026 cfg.body (symValsEval env args) mem cfg.callees post fuel := by
  have hR := symProgExecTree_reachesDone (symMemCompat_of_stateful hMem) hTree hHolds
  rw [symProgEntry_toMachineStateOver cfg hMem args env] at hR
  exact hR

/-- Entry bridge to the unmodified fuel-free `MirWpConverges`. -/
theorem symProgExecTree_entry_mirWpConverges {cfg : SymConfig} {cuts : List SymCallCut}
    {fuel : Nat} {args : List SymVal} {tree : SymPathTree} {env : SymEnv}
    {post : MirOutcome → Prop}
    (hTree : symProgExecTree cfg cuts fuel (symProgEntry cfg args) = tree)
    (hHolds : SymTreeHolds cfg (symEntryMemory cfg) post (fun _ => False) env tree) :
    MirWpConverges cfg.body
      (initMachineStateWithCallees cfg.body (symValsEval env args) cfg.callees) post :=
  mirWpConverges_of_reachesDoneWithinV2026 (symProgExecTree_entry_execWithinSteps hTree hHolds)

/-- Entry bridge to `Framework.StepWp.execStepOutcome` of `v2026Step`. -/
theorem symProgExecTree_entry_execStepOutcome {cfg : SymConfig} {cuts : List SymCallCut}
    {fuel : Nat} {args : List SymVal} {tree : SymPathTree} {env : SymEnv}
    {post : MirOutcome → Prop}
    (hTree : symProgExecTree cfg cuts fuel (symProgEntry cfg args) = tree)
    (hHolds : SymTreeHolds cfg (symEntryMemory cfg) post (fun _ => False) env tree) :
    execStepOutcome (v2026Step cfg.body) post (fun _ => False) fuel
      (initMachineStateWithCallees cfg.body (symValsEval env args) cfg.callees) :=
  reachesDoneWithinV2026_iff_execStepOutcome.mp
    (symProgExecTree_entry_execWithinSteps hTree hHolds)

/-- Stateless panic-forbidding `VerificationResult` from one Stage-A tree whose
Stage-B obligation is discharged for every concrete argument list allowed by
the precondition. (Inherits `Quot.sound` from
`verifyMirNoPanic_of_execWithinStepsV2026`.) -/
theorem symProgExecTree_entry_verificationResult (c : Claim) (cfg : SymConfig)
    (hb : cfg.body = c.body) (hcal : cfg.callees = c.callees) (cuts : List SymCallCut)
    (fuel : Nat) (symArgs : List SymVal) (tree : SymPathTree)
    (hTree : symProgExecTree cfg cuts fuel (symProgEntry cfg symArgs) = tree)
    (henv : ∀ args, c.pre args → ∃ env : SymEnv, symValsEval env symArgs = args ∧
      SymTreeHolds cfg (symEntryMemory cfg)
        (mirNormalPost (fun retVal _ => c.post args retVal)) (fun _ => False) env tree) :
    VerificationResult c := by
  refine verifyMirNoPanic_of_execWithinStepsV2026 c (fun args hPre => ?_)
  obtain ⟨env, hargs, hHolds⟩ := henv args hPre
  have hE := symProgExecTree_entry_execWithinSteps hTree hHolds
  rw [hb, hcal, hargs] at hE
  exact ⟨fuel, hE⟩

/-- Family-wide panic-forbidding `StatefulVerificationResult` over every
compatible entry memory from one Stage-A tree. (Inherits `Quot.sound` from
`verifyStatefulMirNoPanic_of_execWithinStepsV2026`.) -/
theorem symProgExecTree_entry_statefulVerificationResult (c : StatefulClaim)
    (cfg : SymConfig) (hb : cfg.body = c.body) (hcal : cfg.callees = c.callees)
    (cuts : List SymCallCut) (fuel : Nat) (symArgs : List SymVal) (tree : SymPathTree)
    (hTree : symProgExecTree cfg cuts fuel (symProgEntry cfg symArgs) = tree)
    (henv : ∀ args mem, c.pre args mem → SymStatefulMemCompat cfg mem ∧
      ∃ env : SymEnv, symValsEval env symArgs = args ∧
        SymTreeHolds cfg (symStatefulInitMem cfg mem) (mirNormalPost (c.post args mem))
          (fun _ => False) env tree) :
    StatefulVerificationResult c := by
  refine verifyStatefulMirNoPanic_of_execWithinStepsV2026 c (fun args mem hPre => ?_)
  obtain ⟨hMem, env, hargs, hHolds⟩ := henv args mem hPre
  have hS := symProgExecTree_entry_execStatefulWithinSteps hMem hTree hHolds
  rw [hb, hcal, hargs] at hS
  exact ⟨fuel, hS⟩

/-! ## Part X: Smoke Canaries

A three-function crate over `u8`:

* `canary::bump(x) = x ^ 1` (one statement, `return`);
* `canary::bump2(x) = bump(bump(x))` (two nested intra-crate calls);
* `canary::dispatch(b)`: `switchInt b { 0 => bump(b), 1 => b, _ => bump2(b) }`.

The canaries check, by kernel reduction and against the real trusted machine:

1. Stage A builds the multi-branch `SwitchInt` tree of `dispatch` with both
   calls cut, for an arbitrary symbolic input variable AND for arbitrary
   (unknown) basic blocks of `bump` — so the callee's MIR body is provably not
   stepped during caller tree construction (`canary_dispatch_tree`).
2. Each callee contract is proved once, on the empty stack, from the callee's
   own symbolic run (`canaryBump_contract`, `canaryBump2_contract`; the
   latter runs through two nested inline calls), and discharges the call cuts
   of `dispatch` (`canary_dispatch_holds`), with the infeasible `b = 1`
   alternative pruned at the leaf by a sealed `BoolCertCut`.
3. With only `bump` cut, `bump2` is inlined and its two nested `bump` calls
   are cut ABOVE a non-empty caller stack; the same contract discharges them
   (`canary_dispatch_nested_tree`, `canary_dispatch_nested_holds`).
4. A forged summary cannot be discharged: its `SymCallExec` obligation is
   refuted by the deterministic trusted run (`canary_forged_summary_refuted`).
5. Checkpointed prefix trees end in `.cont` leaves and compose with a
   continuation (`canary_dispatch_checkpoint`).
6. A 48-way symbolic `SwitchInt` is explored in one `rfl` (`canary_wide_tree`). -/

/-- `u8` layout. -/
def canaryU8Layout : TypeLayout :=
  { size := { bytes := 1 }
    align := { bytes := 1 }
    backendRepr := .scalar (.initialized (.int 8 false) { start := 0, end_ := 255 })
    fields := .primitive
    variants := .single 0
    isUninhabited := false }

def canaryU8Ty : Ty := { kind := .uint .u8, layoutIdx := 0 }
def canaryLocalPlace (i : Nat) : Place := { local_ := i, projection := [] }
def canaryStmt (k : StatementKind) : Statement := { kind := k, span := "canary_symtree" }
def canaryTerm (k : TerminatorKind) : Terminator := { kind := k, span := "canary_symtree" }
def canaryDecl (name : String) : LocalDecl :=
  { mutability := .mut, ty := canaryU8Ty, debugName := some name }

def canaryConstU8 (n : Nat) : Operand :=
  .constant { ty := canaryU8Ty, val := .scalar (.int ⟨n, 1⟩) }

def canaryFnOp (path : DefPath) : Operand :=
  .constant { ty := { kind := .fnDef path [], layoutIdx := 0 }, val := .zeroSized }

/-- `dest = path(arg) -> next`. -/
def canaryCall (path : DefPath) (arg : Operand) (dest next : Nat) : Terminator :=
  canaryTerm (.call (canaryFnOp path) [arg] (canaryLocalPlace dest) (some next) .continue_)

def canaryLayouts : LayoutTable :=
  { pointerBits := 64, isLittleEndian := true, entries := [canaryU8Layout] }

def canaryFnAbi : FnAbi :=
  { args := [{ layout := canaryU8Layout, mode := .direct }]
    ret := { layout := canaryU8Layout, mode := .direct }
    conv := .rust
    canUnwind := false }

/-- `canary::bump` with arbitrary basic blocks `bbs`. -/
def canaryBumpBodyWith (bbs : List BasicBlockData) : CapturedMir :=
  { defPath := "canary::bump"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [canaryDecl "_0", canaryDecl "x"]
    basicBlocks := bbs
    fnAbi := canaryFnAbi
    layouts := canaryLayouts
    allocations := [] }

/-- `_0 = BitXor(copy _1, const 1_u8); return`. -/
def canaryBumpBlocks : List BasicBlockData :=
  [ { statements :=
        [ canaryStmt (.assign (canaryLocalPlace 0)
            (.binaryOp .bitXor (.copy (canaryLocalPlace 1)) (canaryConstU8 1))) ]
      terminator := canaryTerm .return_
      isCleanup := false } ]

/-- `fn bump(x: u8) -> u8 { x ^ 1 }`. -/
def canaryBumpBody : CapturedMir := canaryBumpBodyWith canaryBumpBlocks

/-- `fn bump2(x: u8) -> u8 { bump(bump(x)) }`. -/
def canaryBump2Body : CapturedMir :=
  { defPath := "canary::bump2"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [canaryDecl "_0", canaryDecl "x", canaryDecl "_2"]
    basicBlocks :=
      [ { statements := [canaryStmt (.storageLive 2)]
          terminator := canaryCall "canary::bump" (.copy (canaryLocalPlace 1)) 2 1
          isCleanup := false }
      , { statements := []
          terminator := canaryCall "canary::bump" (.copy (canaryLocalPlace 2)) 0 2
          isCleanup := false }
      , { statements := [canaryStmt (.storageDead 2)]
          terminator := canaryTerm .return_
          isCleanup := false } ]
    fnAbi := canaryFnAbi
    layouts := canaryLayouts
    allocations := [] }

/-- `fn dispatch(b: u8) -> u8 { match b { 0 => bump(b), 1 => b, _ => bump2(b) } }`. -/
def canaryDispatchBody : CapturedMir :=
  { defPath := "canary::dispatch"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [canaryDecl "_0", canaryDecl "b"]
    basicBlocks :=
      [ { statements := []
          terminator := canaryTerm (.switchInt (.copy (canaryLocalPlace 1))
            { branches := [(0, 1), (1, 2)], otherwise := 3 })
          isCleanup := false }
      , { statements := []
          terminator := canaryCall "canary::bump" (.copy (canaryLocalPlace 1)) 0 4
          isCleanup := false }
      , { statements :=
            [canaryStmt (.assign (canaryLocalPlace 0) (.use (.copy (canaryLocalPlace 1))))]
          terminator := canaryTerm (.goto 4)
          isCleanup := false }
      , { statements := []
          terminator := canaryCall "canary::bump2" (.copy (canaryLocalPlace 1)) 0 4
          isCleanup := false }
      , { statements := []
          terminator := canaryTerm .return_
          isCleanup := false } ]
    fnAbi := canaryFnAbi
    layouts := canaryLayouts
    allocations := [] }

/-- `dispatch` linked against `bump` (with arbitrary blocks) and `bump2`. -/
def canaryCfgWith (bumpBlocks : List BasicBlockData) : SymConfig :=
  { body := canaryDispatchBody, callees := [canaryBumpBodyWith bumpBlocks, canaryBump2Body] }

/-- `dispatch` linked against the real `bump` and `bump2`. -/
def canaryCfg : SymConfig := canaryCfgWith canaryBumpBlocks

abbrev canaryC1 : SymScalar := .const ⟨1, 1⟩

/-- Symbolic result of `bump` on `x`. -/
abbrev canaryBumpOut (x : SymScalar) : SymScalar := .binOp .bitXor false x canaryC1

/-- Side conditions of `bump` on `x` (operand widths agree). -/
abbrev canaryBumpPre (x : SymScalar) : List SymCond := [.widthsMatch x canaryC1]

/-- The single scalar argument of a unary call (explicit arms). -/
def canaryOneScalarArg (args : List SymVal) : Option SymScalar :=
  match args with
  | [] => none
  | a :: rest =>
    match rest with
    | [] => a.asScalar?
    | _ :: _ => none

/-- Call cut for `canary::bump` (pinned to its empty type-argument list). -/
def canaryBumpCut : SymCallCut :=
  { callee := "canary::bump"
    typeArgs := some []
    tyFuel := 1
    arity := 1
    summary := fun args =>
      match canaryOneScalarArg args with
      | some x => some { ret := .scalar (canaryBumpOut x), pre := canaryBumpPre x, steps := 2 }
      | none => none }

/-- Call cut for `canary::bump2`. -/
def canaryBump2Cut : SymCallCut :=
  { callee := "canary::bump2"
    typeArgs := none
    tyFuel := 0
    arity := 1
    summary := fun args =>
      match canaryOneScalarArg args with
      | some x =>
        some { ret := .scalar (canaryBumpOut (canaryBumpOut x))
               pre := canaryBumpPre x ++ canaryBumpPre (canaryBumpOut x)
               steps := 9 }
      | none => none }

/-- Final state of `bump` on `x`, run on the empty stack. -/
def canaryBumpFin (x : SymScalar) : SymProg :=
  { frame := { blockIdx := 0, stmtIdx := 1
               locals := [.init (.scalar (canaryBumpOut x)), .init (.scalar x)] }
    stack := []
    active := some canaryBumpBody }

/-- Final state of `bump2` on `x`, run on the empty stack. -/
def canaryBump2Fin (x : SymScalar) : SymProg :=
  { frame := { blockIdx := 2, stmtIdx := 1
               locals := [ .init (.scalar (canaryBumpOut (canaryBumpOut x)))
                         , .init (.scalar x), .dead ] }
    stack := []
    active := some canaryBump2Body }

set_option maxHeartbeats 2000 in
/-- The callee `bump` alone, on the empty stack, for an arbitrary symbolic
argument: 2 steps to a root-frame return of `x ^ 1`. -/
theorem canaryBump_run (x : SymScalar) :
    symProgRunSteps canaryCfg 2 (symCalleeEntry canaryBumpBody [.scalar x] []) =
      .ret (.scalar (canaryBumpOut x)) (canaryBumpFin x) (canaryBumpPre x) := rfl

set_option maxHeartbeats 2000 in
/-- The callee `bump2` alone, on the empty stack: 9 steps through two nested
inline calls of `bump` to a root-frame return of `(x ^ 1) ^ 1`. -/
theorem canaryBump2_run (x : SymScalar) :
    symProgRunSteps canaryCfg 9 (symCalleeEntry canaryBump2Body [.scalar x] []) =
      .ret (.scalar (canaryBumpOut (canaryBumpOut x))) (canaryBump2Fin x)
        (canaryBumpPre x ++ canaryBumpPre (canaryBumpOut x)) := rfl

/-- **Callee contract of `bump`**, proved once from its own run: above ANY
caller stack and over ANY compatible base memory the real machine returns
`x ^ 1` into the caller within 2 trusted steps. -/
theorem canaryBump_contract {base : Memory} (hMem : SymMemCompat canaryCfg base)
    (x : SymScalar) :
    SymCalleeContract canaryCfg base canaryBumpBody [.scalar x] (canaryBumpPre x)
      (.scalar (canaryBumpOut x)) 2 :=
  symCalleeContract_of_run hMem (canaryBump_run x)

/-- **Callee contract of `bump2`** (its run contains nested intra-crate calls,
which the stack framing covers). -/
theorem canaryBump2_contract {base : Memory} (hMem : SymMemCompat canaryCfg base)
    (x : SymScalar) :
    SymCalleeContract canaryCfg base canaryBump2Body [.scalar x]
      (canaryBumpPre x ++ canaryBumpPre (canaryBumpOut x))
      (.scalar (canaryBumpOut (canaryBumpOut x))) 9 :=
  symCalleeContract_of_run hMem (canaryBump2_run x)

/-- Symbolic input of `dispatch`: variable `i` of width one byte. -/
abbrev canaryIn (i : Nat) : SymScalar := .var i 1

/-- Entry locals of `dispatch` on `b`. -/
abbrev canaryRootLocals (b : SymScalar) : List SymSlot := [.uninit, .init (.scalar b)]

/-- Saved `dispatch` frame at call block `blk`. -/
def canarySaved (blk : Nat) (b : SymScalar) : SymSaved :=
  { callerBody := canaryDispatchBody
    frame := { blockIdx := blk, stmtIdx := 0, locals := canaryRootLocals b }
    destination := canaryLocalPlace 0
    returnTarget := 4
    returnUnwind := .continue_ }

/-- `dispatch` at its join block after a call returned `ret` into `_0`. -/
def canaryAfterCall (b : SymScalar) (ret : SymVal) : SymProg :=
  { frame := { blockIdx := 4, stmtIdx := 0, locals := [.init ret, .init (.scalar b)] }
    stack := []
    active := some canaryDispatchBody }

/-- `.callCut` payload of the `bump(b)` call in `dispatch`. -/
def canaryBumpInfo (bumpBody : CapturedMir) (b : SymScalar) : SymCallCutInfo :=
  { callee := "canary::bump"
    args := [.scalar b]
    ret := .scalar (canaryBumpOut b)
    pre := canaryBumpPre b
    steps := 2
    entry := symCalleeEntry bumpBody [.scalar b] [canarySaved 1 b]
    cont := canaryAfterCall b (.scalar (canaryBumpOut b)) }

/-- `.callCut` payload of the `bump2(b)` call in `dispatch`. -/
def canaryBump2Info (b : SymScalar) : SymCallCutInfo :=
  { callee := "canary::bump2"
    args := [.scalar b]
    ret := .scalar (canaryBumpOut (canaryBumpOut b))
    pre := canaryBumpPre b ++ canaryBumpPre (canaryBumpOut b)
    steps := 9
    entry := symCalleeEntry canaryBump2Body [.scalar b] [canarySaved 3 b]
    cont := canaryAfterCall b (.scalar (canaryBumpOut (canaryBumpOut b))) }

/-- Stage-A tree of `dispatch` with both calls cut: a three-way fork whose
call alternatives are single `.callCut` nodes followed by the root return. -/
def canaryDispatchTree (bumpBody : CapturedMir) (b : SymScalar) : SymPathTree :=
  .branch
    [ (.switchBranchEq b 0 [],
        .callCut (canaryBumpInfo bumpBody b) []
          (.ret (.scalar (canaryBumpOut b)) (canaryAfterCall b (.scalar (canaryBumpOut b))) []))
    , (.switchBranchEq b 1 [0],
        .ret (.scalar b)
          { frame := { blockIdx := 4, stmtIdx := 0
                       locals := [.init (.scalar b), .init (.scalar b)] }
            stack := []
            active := none } [])
    , (.switchBranchOtherwise b [0, 1],
        .callCut (canaryBump2Info b) []
          (.ret (.scalar (canaryBumpOut (canaryBumpOut b)))
            (canaryAfterCall b (.scalar (canaryBumpOut (canaryBumpOut b)))) [])) ]
    []

set_option maxHeartbeats 4000 in
/-- **Stage-A canary** (multi-branch `SwitchInt` + modular call cuts): one
`rfl` builds the tree of `dispatch` for an arbitrary symbolic input variable
`i` and ARBITRARY basic blocks `bumpBlocks` of the callee `bump`. Since the
reduction succeeds without knowing `bumpBlocks`, the callee's MIR body is not
stepped (nor even inspected) during caller tree construction; `bump2`'s
nine-step body is skipped in one node as well. -/
theorem canary_dispatch_tree (bumpBlocks : List BasicBlockData) (i : Nat) :
    symProgExecTree (canaryCfgWith bumpBlocks) [canaryBumpCut, canaryBump2Cut] 12
        (symProgEntry (canaryCfgWith bumpBlocks) [.scalar (canaryIn i)]) =
      canaryDispatchTree (canaryBumpBodyWith bumpBlocks) (canaryIn i) := rfl

set_option maxHeartbeats 4000 in
/-- The same tree through the dense `SymBlockCtx` block lookup. -/
theorem canary_dispatch_treeWith (i : Nat) :
    symProgExecTreeWith canaryCfg (SymBlockCtx.ofBody canaryCfg.body)
        [canaryBumpCut, canaryBump2Cut] symNoStop 12
        (symProgEntry canaryCfg [.scalar (canaryIn i)]) =
      canaryDispatchTree canaryBumpBody (canaryIn i) := rfl

/-- Canary postcondition: normal return of a scalar (panics, aborts, and
non-scalar returns are rejected). -/
def canaryPost : MirOutcome → Prop :=
  mirNormalPost (fun v _ => ∃ sc : ScalarInt, v = .scalar sc)

/-- **Stage-B canary** (leaf-only discharge, `BoolCertCut` pruning, modular
call-cut discharge): for every environment whose input is not `1`, the tree of
`dispatch` holds over ANY compatible base memory. The two call cuts are
discharged solely from the callees' separately proved contracts
(`canaryBump_contract`, `canaryBump2_contract`); the infeasible `b = 1`
alternative is pruned at its leaf by sealing the edge condition into a
`BoolCertCut` that the precondition refutes. -/
theorem canary_dispatch_holds {base : Memory} (hMem : SymMemCompat canaryCfg base)
    (env : SymEnv) (hNe : env 0 ≠ 1) :
    SymTreeHolds canaryCfg base canaryPost (fun _ => False) env
      (canaryDispatchTree canaryBumpBody (canaryIn 0)) := by
  refine .branch trivial
    (symAltsHold_cons ?_ (symAltsHold_cons ?_ (symAltsHold_cons ?_ symAltsHold_nil)))
  · intro _
    exact SymTreeHolds.callCut_of_contract (canaryBump_contract hMem (canaryIn 0)) rfl rfl
      trivial (condsStatic_sound rfl env) (condsStatic_sound rfl env) (.ret trivial ⟨_, rfl⟩)
  · intro hEdge
    have hOne : env 0 = 1 := hEdge.1
    exact SymTreeHolds.of_certCut _ (check := fun n => Nat.beq n 1) (cert := env 0)
      (fun h => hNe (Nat.eq_of_beq_eq_true h))
      (BoolCertCut.seal _ _ ((congrArg (fun n => Nat.beq n 1) hOne).trans rfl))
  · intro _
    exact SymTreeHolds.callCut_of_contract (canaryBump2_contract hMem (canaryIn 0)) rfl rfl
      trivial (condsStatic_sound rfl env) (condsStatic_sound rfl env) (.ret trivial ⟨_, rfl⟩)

/-- **End-to-end canary against the trusted machine**: for every `u8` input
other than `1`, the unmodified `V2026_06_01` semantics runs `dispatch` (linked
against `bump` and `bump2`) to a normal scalar return within 12 steps. -/
theorem canary_dispatch_execWithinSteps (n : Nat) (hn : n ≠ 1) :
    ExecWithinStepsV2026 canaryDispatchBody [.scalar ⟨n, 1⟩]
      [canaryBumpBody, canaryBump2Body] canaryPost 12 :=
  symProgExecTree_entry_execWithinSteps (cfg := canaryCfg) (env := fun _ => n)
    (canary_dispatch_tree canaryBumpBlocks 0)
    (canary_dispatch_holds (symMemCompat_entry canaryCfg) (fun _ => n) hn)

/-- The same run as unmodified fuel-free `MirWpConverges`. -/
theorem canary_dispatch_mirWpConverges (n : Nat) (hn : n ≠ 1) :
    MirWpConverges canaryDispatchBody
      (initMachineStateWithCallees canaryDispatchBody [.scalar ⟨n, 1⟩]
        [canaryBumpBody, canaryBump2Body]) canaryPost :=
  symProgExecTree_entry_mirWpConverges (cfg := canaryCfg) (env := fun _ => n)
    (canary_dispatch_tree canaryBumpBlocks 0)
    (canary_dispatch_holds (symMemCompat_entry canaryCfg) (fun _ => n) hn)

/-- Stateless claim: `dispatch` returns a scalar on every `u8` input but `1`. -/
def canaryDispatchClaim : Claim :=
  { body := canaryDispatchBody
    pre := fun args => ∃ n : Nat, n ≠ 1 ∧ args = [.scalar ⟨n, 1⟩]
    post := fun _ ret => ∃ sc : ScalarInt, ret = .scalar sc
    callees := [canaryBumpBody, canaryBump2Body] }

/-- `VerificationResult` canary through the path tree and both call cuts. -/
theorem canary_dispatch_verificationResult : VerificationResult canaryDispatchClaim :=
  symProgExecTree_entry_verificationResult canaryDispatchClaim canaryCfg rfl rfl
    [canaryBumpCut, canaryBump2Cut] 12 [.scalar (canaryIn 0)] _
    (canary_dispatch_tree canaryBumpBlocks 0)
    (fun _ hPre =>
      match hPre with
      | ⟨n, hn, hargs⟩ =>
        ⟨fun _ => n, hargs.symm,
          canary_dispatch_holds (symMemCompat_entry canaryCfg) (fun _ => n) hn⟩)

/-- Stateful claim over every compatible entry memory. -/
def canaryDispatchStatefulClaim : StatefulClaim :=
  { body := canaryDispatchBody
    pre := fun args mem =>
      SymStatefulMemCompat canaryCfg mem ∧ ∃ n : Nat, n ≠ 1 ∧ args = [.scalar ⟨n, 1⟩]
    post := fun _ _ ret _ => ∃ sc : ScalarInt, ret = .scalar sc
    callees := [canaryBumpBody, canaryBump2Body] }

/-- `StatefulVerificationResult` canary: the same tree and the same callee
contracts over EVERY compatible entry memory (base-memory framing of the call
cuts). -/
theorem canary_dispatch_statefulVerificationResult :
    StatefulVerificationResult canaryDispatchStatefulClaim :=
  symProgExecTree_entry_statefulVerificationResult canaryDispatchStatefulClaim canaryCfg
    rfl rfl [canaryBumpCut, canaryBump2Cut] 12 [.scalar (canaryIn 0)] _
    (canary_dispatch_tree canaryBumpBlocks 0)
    (fun _ _ hPre =>
      match hPre with
      | ⟨hMem, n, hn, hargs⟩ =>
        ⟨hMem, fun _ => n, hargs.symm,
          canary_dispatch_holds (symMemCompat_of_stateful hMem) (fun _ => n) hn⟩)

/-! ### Call cuts above a non-empty caller stack -/

/-- Saved `bump2` frame at its first `bump` call (destination `_2`). -/
def canarySavedInBump2First (b : SymScalar) : SymSaved :=
  { callerBody := canaryBump2Body
    frame := { blockIdx := 0, stmtIdx := 1
               locals := [.uninit, .init (.scalar b), .uninit] }
    destination := canaryLocalPlace 2
    returnTarget := 1
    returnUnwind := .continue_ }

/-- Saved `bump2` frame at its second `bump` call (destination `_0`). -/
def canarySavedInBump2Second (b : SymScalar) : SymSaved :=
  { callerBody := canaryBump2Body
    frame := { blockIdx := 1, stmtIdx := 0
               locals := [.uninit, .init (.scalar b), .init (.scalar (canaryBumpOut b))] }
    destination := canaryLocalPlace 0
    returnTarget := 2
    returnUnwind := .continue_ }

/-- First nested cut: `bump(b)` called from `bump2`, itself called from
`dispatch` (caller stack `[bump2 frame, dispatch frame]`). -/
def canaryNestedInfo1 (b : SymScalar) : SymCallCutInfo :=
  { callee := "canary::bump"
    args := [.scalar b]
    ret := .scalar (canaryBumpOut b)
    pre := canaryBumpPre b
    steps := 2
    entry := symCalleeEntry canaryBumpBody [.scalar b]
      [canarySavedInBump2First b, canarySaved 3 b]
    cont :=
      { frame := { blockIdx := 1, stmtIdx := 0
                   locals := [.uninit, .init (.scalar b), .init (.scalar (canaryBumpOut b))] }
        stack := [canarySaved 3 b]
        active := some canaryBump2Body } }

/-- Second nested cut: `bump(bump(b))` called from `bump2` above `dispatch`. -/
def canaryNestedInfo2 (b : SymScalar) : SymCallCutInfo :=
  { callee := "canary::bump"
    args := [.scalar (canaryBumpOut b)]
    ret := .scalar (canaryBumpOut (canaryBumpOut b))
    pre := canaryBumpPre (canaryBumpOut b)
    steps := 2
    entry := symCalleeEntry canaryBumpBody [.scalar (canaryBumpOut b)]
      [canarySavedInBump2Second b, canarySaved 3 b]
    cont :=
      { frame := { blockIdx := 2, stmtIdx := 0
                   locals := [ .init (.scalar (canaryBumpOut (canaryBumpOut b)))
                             , .init (.scalar b), .init (.scalar (canaryBumpOut b)) ] }
        stack := [canarySaved 3 b]
        active := some canaryBump2Body } }

/-- Tree of `dispatch` with ONLY `bump` cut: `bump2` is inlined, and its two
nested `bump` calls are cut above the non-empty stack `[dispatch frame]`. -/
def canaryDispatchNestedTree (b : SymScalar) : SymPathTree :=
  .branch
    [ (.switchBranchEq b 0 [],
        .callCut (canaryBumpInfo canaryBumpBody b) []
          (.ret (.scalar (canaryBumpOut b)) (canaryAfterCall b (.scalar (canaryBumpOut b))) []))
    , (.switchBranchEq b 1 [0],
        .ret (.scalar b)
          { frame := { blockIdx := 4, stmtIdx := 0
                       locals := [.init (.scalar b), .init (.scalar b)] }
            stack := []
            active := none } [])
    , (.switchBranchOtherwise b [0, 1],
        .callCut (canaryNestedInfo1 b) []
          (.callCut (canaryNestedInfo2 b) []
            (.ret (.scalar (canaryBumpOut (canaryBumpOut b)))
              (canaryAfterCall b (.scalar (canaryBumpOut (canaryBumpOut b)))) []))) ]
    []

set_option maxHeartbeats 4000 in
/-- Stage A with only `bump` cut, for an arbitrary symbolic input variable. -/
theorem canary_dispatch_nested_tree (i : Nat) :
    symProgExecTree canaryCfg [canaryBumpCut] 14
        (symProgEntry canaryCfg [.scalar (canaryIn i)]) =
      canaryDispatchNestedTree (canaryIn i) := rfl

/-- **Call-stack framing canary**: the SAME `bump` contract discharges the
root-level call cut (empty caller stack below) and the two cuts nested inside
the inlined `bump2` frame (caller stack `[bump2 frame, dispatch frame]`),
over any compatible base memory. -/
theorem canary_dispatch_nested_holds {base : Memory} (hMem : SymMemCompat canaryCfg base)
    (env : SymEnv) :
    SymTreeHolds canaryCfg base canaryPost (fun _ => False) env
      (canaryDispatchNestedTree (canaryIn 0)) := by
  refine .branch trivial
    (symAltsHold_cons ?_ (symAltsHold_cons ?_ (symAltsHold_cons ?_ symAltsHold_nil)))
  · intro _
    exact SymTreeHolds.callCut_of_contract (canaryBump_contract hMem (canaryIn 0)) rfl rfl
      trivial (condsStatic_sound rfl env) (condsStatic_sound rfl env) (.ret trivial ⟨_, rfl⟩)
  · intro _
    exact .ret trivial ⟨_, rfl⟩
  · intro _
    exact SymTreeHolds.callCut_of_contract (canaryBump_contract hMem (canaryIn 0)) rfl rfl
      trivial (condsStatic_sound rfl env) (condsStatic_sound rfl env)
      (SymTreeHolds.callCut_of_contract
        (canaryBump_contract hMem (canaryBumpOut (canaryIn 0))) rfl rfl
        trivial (condsStatic_sound rfl env) (condsStatic_sound rfl env)
        (.ret trivial ⟨_, rfl⟩))

/-- End-to-end over the trusted machine for EVERY `u8` input, through cuts at
both stack depths. -/
theorem canary_dispatch_nested_execWithinSteps (n : Nat) :
    ExecWithinStepsV2026 canaryDispatchBody [.scalar ⟨n, 1⟩]
      [canaryBumpBody, canaryBump2Body] canaryPost 14 :=
  symProgExecTree_entry_execWithinSteps (cfg := canaryCfg) (env := fun _ => n)
    (canary_dispatch_nested_tree 0)
    (canary_dispatch_nested_holds (symMemCompat_entry canaryCfg) (fun _ => n))

/-! ### A forged callee summary cannot be discharged -/

/-- `bump(b)` entered from `dispatch`'s `b = 0` arm. -/
def canaryForgedEntry : SymProg :=
  symCalleeEntry canaryBumpBody [.scalar (canaryIn 0)] [canarySaved 1 (canaryIn 0)]

/-- Continuation of a FORGED summary claiming `bump(b) = b`. -/
def canaryForgedCont : SymProg :=
  canaryAfterCall (canaryIn 0) (.scalar (canaryIn 0))

/-- The real state one step into `bump` (after its assignment). -/
def canaryRealMid : SymProg :=
  { frame := { blockIdx := 0, stmtIdx := 1
               locals := [ .init (.scalar (canaryBumpOut (canaryIn 0)))
                         , .init (.scalar (canaryIn 0)) ] }
    stack := [canarySaved 1 (canaryIn 0)]
    active := some canaryBumpBody }

/-- **Anti-forgery canary**: the `SymCallExec` obligation of the forged summary
`bump(b) = b` is REFUTED on input `b = 0`, for every choice of post-call
environment: the trusted machine is deterministic (`StepsToV2026.deterministic`)
and after 0, 1, or 2 steps it is at the callee entry, inside the callee, or at
the caller continuation holding `0 ^ 1 = 1` — never at the forged state. A
`.callCut` node carrying a forged summary therefore has no `SymTreeHolds`
derivation. -/
theorem canary_forged_summary_refuted (env' : SymEnv) :
    ¬ SymCallExec canaryCfg (symEntryMemory canaryCfg) (fun _ => 0) env'
        canaryForgedEntry canaryForgedCont 2 := by
  intro hExec
  obtain ⟨j, hj, hSteps⟩ := hExec
  have hMem := symMemCompat_entry canaryCfg
  have hc : condsHold (fun _ => 0) (canaryBumpPre (canaryIn 0)) := condsStatic_sound rfl _
  have hRun1 : symProgRunSteps canaryCfg 1 canaryForgedEntry =
      .step canaryRealMid (canaryBumpPre (canaryIn 0)) := rfl
  have hRun2 : symProgRunSteps canaryCfg 2 canaryForgedEntry =
      .step (canaryAfterCall (canaryIn 0) (.scalar (canaryBumpOut (canaryIn 0))))
        (canaryBumpPre (canaryIn 0)) := rfl
  have hReal1 := symProgRunSteps_sound_over canaryCfg hMem (fun _ => 0) 1 hRun1 hc
  have hReal2 := symProgRunSteps_sound_over canaryCfg hMem (fun _ => 0) 2 hRun2 hc
  match j, hj, hSteps with
  | 0, _, hS =>
    have h := StepsToV2026.deterministic hS (StepsToV2026.refl _)
    have hStack := congrArg (fun s : MachineState => s.memory.callStack) h
    cases hStack
  | 1, _, hS =>
    have h := StepsToV2026.deterministic hS hReal1
    have hStack := congrArg (fun s : MachineState => s.memory.callStack) h
    cases hStack
  | 2, _, hS =>
    have h := StepsToV2026.deterministic hS hReal2
    have hLocals := congrArg (fun s : MachineState => s.frame.locals) h
    injection hLocals with h0 hRest
    injection hRest with h1 _
    injection h0 with h0
    injection h0 with h0
    injection h0 with hBits0 _
    injection h1 with h1
    injection h1 with h1
    injection h1 with hBits1 _
    rw [hBits1] at hBits0
    exact absurd hBits0 (by decide)
  | j + 3, hj, _ =>
    exact Nat.not_succ_le_zero j
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hj))

/-! ### Checkpointed prefix-path trees (`.cont` leaves) -/

/-- Checkpoint predicate: the join block `bb4` (which only `dispatch` has). -/
def canaryAtJoin (q : SymProg) : Bool := Nat.beq q.frame.blockIdx 4

/-- Tree of `dispatch` cut at its join block: every path ends in an active
continuation leaf instead of running to the return. -/
def canaryDispatchCheckpointTree (b : SymScalar) : SymPathTree :=
  .branch
    [ (.switchBranchEq b 0 [],
        .callCut (canaryBumpInfo canaryBumpBody b) []
          (.cont (canaryAfterCall b (.scalar (canaryBumpOut b))) []))
    , (.switchBranchEq b 1 [0],
        .cont
          { frame := { blockIdx := 4, stmtIdx := 0
                       locals := [.init (.scalar b), .init (.scalar b)] }
            stack := []
            active := none } [])
    , (.switchBranchOtherwise b [0, 1],
        .callCut (canaryBump2Info b) []
          (.cont (canaryAfterCall b (.scalar (canaryBumpOut (canaryBumpOut b)))) [])) ]
    []

set_option maxHeartbeats 4000 in
/-- Stage A with a checkpoint: plain successors (the `goto bb4`) and call-cut
continuations (returns into `bb4`) both end at the checkpoint. -/
theorem canary_dispatch_checkpoint_tree (i : Nat) :
    symProgExecTreeUntil canaryCfg [canaryBumpCut, canaryBump2Cut] canaryAtJoin 12
        (symProgEntry canaryCfg [.scalar (canaryIn i)]) =
      canaryDispatchCheckpointTree (canaryIn i) := rfl

/-- From the join block with `_0` holding a scalar, `dispatch` returns in one
trusted step (the continuation predicate of the checkpoint leaves), whether it
never left the root frame (`active = none`) or just returned from a callee
(`active = some dispatch`). -/
theorem canaryJoin_returns {base : Memory} (hMem : SymMemCompat canaryCfg base)
    (r b : SymScalar) (afterCall : Bool) (env : SymEnv) :
    ReachesDoneWithinV2026 canaryCfg.body canaryPost 1
      (SymProg.toMachineStateOver base env
        { frame := { blockIdx := 4, stmtIdx := 0
                     locals := [.init (.scalar r), .init (.scalar b)] }
          stack := []
          active := match afterCall with
            | true => some canaryDispatchBody
            | false => none }) := by
  cases afterCall with
  | false =>
    exact symProgRunSteps_ret_sound_over hMem (k := 1) (v := .scalar r) (cs := []) rfl env
      trivial ⟨_, rfl⟩
  | true =>
    exact symProgRunSteps_ret_sound_over hMem (k := 1) (v := .scalar r) (cs := []) rfl env
      trivial ⟨_, rfl⟩

/-- **Checkpoint canary** (`.cont` leaves + continuation predicate): the
checkpointed tree of `dispatch`, with every `.cont` leaf discharged against the
continuation predicate `ReachesDoneWithinV2026 _ _ 1`, composes
(`symTreeHolds_sound_resume`) into a full run of the trusted machine for every
`u8` input, within `12 + 1` steps. -/
theorem canary_dispatch_checkpoint (n : Nat) :
    ReachesDoneWithinV2026 canaryDispatchBody canaryPost 13
      ((symProgEntry canaryCfg [.scalar (canaryIn 0)]).toMachineStateOver
        (symEntryMemory canaryCfg) (fun _ => n)) := by
  have hMem := symMemCompat_entry canaryCfg
  refine symTreeHolds_sound_resume (m := 1) hMem (canary_dispatch_checkpoint_tree 0) ?_
  refine .branch trivial
    (symAltsHold_cons ?_ (symAltsHold_cons ?_ (symAltsHold_cons ?_ symAltsHold_nil)))
  · intro _
    exact SymTreeHolds.callCut_of_contract (canaryBump_contract hMem (canaryIn 0)) rfl rfl
      trivial (condsStatic_sound rfl _) (condsStatic_sound rfl _)
      (.cont trivial (canaryJoin_returns hMem _ _ true _))
  · intro _
    exact .cont trivial (canaryJoin_returns hMem _ _ false _)
  · intro _
    exact SymTreeHolds.callCut_of_contract (canaryBump2_contract hMem (canaryIn 0)) rfl rfl
      trivial (condsStatic_sound rfl _) (condsStatic_sound rfl _)
      (.cont trivial (canaryJoin_returns hMem _ _ true _))

/-! ### Wide forks -/

/-- `[(k - 1, 1), ..., (0, 1)]`: `k` explicit `SwitchInt` branches to `bb1`. -/
def canaryWideBranches (k : Nat) : List (Nat × BasicBlockIdx) :=
  @Nat.rec (fun _ => List (Nat × BasicBlockIdx)) [] (fun n ih => (n, 1) :: ih) k

/-- `fn wide(b: u8) -> u8`: a 48-way `SwitchInt` whose every edge (and the
otherwise edge) returns `b`. -/
def canaryWideBody : CapturedMir :=
  { defPath := "canary::wide"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [canaryDecl "_0", canaryDecl "b"]
    basicBlocks :=
      [ { statements := []
          terminator := canaryTerm (.switchInt (.copy (canaryLocalPlace 1))
            { branches := canaryWideBranches 48, otherwise := 1 })
          isCleanup := false }
      , { statements :=
            [canaryStmt (.assign (canaryLocalPlace 0) (.use (.copy (canaryLocalPlace 1))))]
          terminator := canaryTerm .return_
          isCleanup := false } ]
    fnAbi := canaryFnAbi
    layouts := canaryLayouts
    allocations := [] }

def canaryWideCfg : SymConfig := { body := canaryWideBody, callees := [] }

/-- `true` exactly for a `.ret` leaf with no pending side conditions. -/
def canaryIsCleanRet : SymPathTree → Bool
  | .ret _ _ cs =>
    match cs with
    | [] => true
    | _ :: _ => false
  | .cont _ _ => false
  | .branch _ _ => false
  | .callCut _ _ _ => false
  | .stuck _ => false

/-- Number of fork alternatives that are clean `.ret` leaves (`0` for a
non-fork). -/
def canaryCleanRetAlts : SymPathTree → Nat
  | .branch alts _ =>
    forceLength (List.filter (fun ct => canaryIsCleanRet ct.2) alts)
  | .ret _ _ _ => 0
  | .cont _ _ => 0
  | .callCut _ _ _ => 0
  | .stuck _ => 0

set_option maxHeartbeats 8000 in
/-- **Scaling canary**: Stage A explores all 49 paths of a 48-way symbolic
`SwitchInt` (each child run to its return leaf) for an arbitrary symbolic
input variable in one `rfl`, with no intermediate condition simplification. -/
theorem canary_wide_tree (i : Nat) :
    canaryCleanRetAlts
        (symProgExecTree canaryWideCfg [] 3 (symProgEntry canaryWideCfg [.scalar (canaryIn i)])) =
      49 := rfl

end Anneal.MirSymExec.SymTreeV2026
