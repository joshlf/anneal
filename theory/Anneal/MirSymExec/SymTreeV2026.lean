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
   `SymCalleeContract`, `SymRelCalleeContract`, `SymPathTree.maxCutSteps`)**.
   A cut intercepts a direct `.call` (matched by callee `DefPath`, optional
   monomorphized type arguments via `Anneal.MirTyEqV2026`, and arity): Stage A
   takes the real symbolic push step, then jumps straight to the caller
   continuation with the summary's return value WITHOUT stepping the callee
   body, consuming O(1) caller fuel regardless of `summary.steps` (including
   symbolic `summary.steps : Nat`). Total trusted execution steps are bounded
   by `fuel + tree.maxCutSteps` (computed via pure `@Acc.rec` over `SymTreeSub`).
   The obligation recorded in the tree (`SymCallExec`) is real trusted
   execution: from the pushed callee entry state the machine takes at most
   `steps` `v2026Step`s to exactly the caller continuation state (caller frame,
   caller stack, and base memory preserved). `symProgStep_onto` and
   `symTreeCore_onto_return` prove symbolic stepping and path-tree execution
   parametric in the caller stack, so both straight-line callees
   (`symCalleeContract_of_run`) and arbitrary branching / nested-cut callees
   (`symCalleeContract_of_tree`, `symRelCalleeContract_of_tree` with fresh
   return variables via `symEnvUpdate` + syntactic unused-variable predicates)
   discharge cut obligations above EVERY caller stack. Relational contracts
   COMPOSE: a callee tree may itself contain fresh-variable cuts
   (`SymTreeFramedHolds.callCut_of_relContract`); the outer caller stack is
   reified under the entry environment (`symStackReify`, `SymStackClosed`), so
   inner fresh variables never clash with variables of the eventual callers.
   Fresh ids may be chosen per call site (`symProgExecTreeAt`,
   `symProgExecTreeAtWith`, `symCallCutOracleAt`) or allocated automatically
   from the call-site state (`symProgNextFreshVar`, proven unused in frame and
   stack), so several fresh-variable cuts can lie on one path even across
   repeated visits to the same block; path conditions are carried across
   bindings by `symCond_holds_update_unused` / `condsHold_update_unused`.
   Checkpointed / looped callees with symbolic environment-dependent step
   bounds and arbitrary semantic preconditions are handled by
   `SymTreeFramedUntil`, `symTreeCore_onto_until`,
   `boundedReach_loop_nat_bounded`, `SymDepCalleeContract`, and
   `SymDepRelCalleeContract` (`symDepCalleeContract_of_returnReach`).
3. **Stage B — leaf-only discharge & pruning (`SymTreeHolds`)**. Side
   conditions and leaf postconditions are proof obligations; `SwitchInt` edge
   conditions are assumptions, so infeasible alternatives are pruned at the
   leaf (`SymTreeHolds.of_false`, `SymTreeHolds.of_certCut`). Forks are
   exhaustive (`symProgStep_branch_exhaustive`), so discharging every
   feasible leaf is adequate: `symTreeHolds_sound` /
   `symProgExecTree_sound`, Episode-2 loop composition bridges to
   `StepBoundV2026.BoundedReachV2026` and `Framework.StepWp.execUntil`
   (`reachesOrCut_to_done_or_boundedReach`, `reachesOrCut_iff_execUntil`,
   `symProgExecTreeUntil_done_or_boundedReach`,
   `symProgExecTreeUntil_execUntil`), and the entry bridges to
   `ExecWithinStepsV2026`, `ExecStatefulWithinStepsV2026`, `MirWpConverges`,
   `execStepOutcome`, `VerificationResult`, and `StatefulVerificationResult`.

## Interface for downstream modules

* Trees and cuts: `SymPathTree` (`.ret`, `.cont`, `.branch`, `.callCut`,
  `.stuck`), `SymPathTree.maxCutSteps`, `SymCallCut`, `SymCallSummary`,
  `SymCallCutInfo`.
* Stage A: `symProgExecTree`, `symProgExecTreeUntil` (checkpoint predicate
  `stop`), `symProgExecTreeWith` (`SymBlockCtx`, proven equal to
  `symProgExecTreeUntil` by `symProgExecTreeWith_eq`), `symProgExecTreeAt` and
  `symProgExecTreeAtWith` (`SymBlockCtx` + site-aware cuts `cutsAt`, proven
  equal by `symProgExecTreeAtWith_eq`; `symProgExecTreeAt_const`), all
  instances of `symTreeCore` (arbitrary stepper / cut oracle / checkpoint
  predicate).
* Stage B: `SymTreeHolds` (constructors `.ret`, `.cont`, `.branch`,
  `.callCut`), its inversions, `SymTreeHolds.mono`, `.of_false`, `.of_unsat`,
  `.of_certCut`, `.callCut_same_env`, `.callCut_of_contract`,
  `.callCut_of_contract_pre`, `.callCut_of_relContract`,
  `.callCut_of_depContract`, `.callCut_of_depRelContract`,
  `symAltsHold_cons` / `symAltsHold_nil`.
* Calls & framing: `SymCallExec`, `SymFramedCallExec`, `SymCalleeContract`,
  `SymRelCalleeContract`, `SymDepCalleeContract`, `SymDepRelCalleeContract`,
  `SymCalleeContract.to_relContract` / `.to_depContract`,
  `SymTreeFramedHolds` (over an outer stack `below`; `.of_unsat`,
  `.callCut_of_framed`, `.callCut_of_contract`, `.callCut_of_relContract`,
  `.callCut_of_depContract`, `.callCut_of_depRelContract`, `.mono`),
  `SymTreeFramedUntil` (checkpointed / looped callees), `SymReturnState`,
  `symCalleeEntry`, `symReturnInto`, `symProgOnto`, `symProgStep_onto`,
  `symProgRunSteps_onto_step`, `symProgRunSteps_onto_ret`,
  `symTreeCore_onto_return`, `symTreeCore_onto_until`,
  `boundedReach_loop_nat_bounded`, `boundedReach_loop_nat_var` (`natSumBelow`
  + `_zero`, `_succ`, `_mono`, `_le`, `_const`, `_add`), `symCallExec_of_run`,
  `symCalleeContract_of_run`, `symCalleeContract_of_tree`,
  `symRelCalleeContract_of_tree`, `symDepCalleeContract_of_returnReach`,
  `symDepRelCalleeContract_of_returnReach` (and oracle-generic `_of_treeCore`
  forms), `symEnvUpdate`, `sym*VarUnused` frame lemmas (`symCondVarUnused`,
  `symCond_holds_update_unused`, `condsHold_update_unused`), automatic fresh
  allocator (`symProgNextFreshVar` + `_unused_{frame,stack}`), stack
  reification (`symStackReify`, `SymStackClosed`, `symReturnInto_reify`),
  `symProgStepSummary_sound`, `symCallCutMatches_complete`,
  `symCallCutOracle_spec`.
* Adequacy & loop bridges: `ReachesOrCutWithinV2026` (+ `reachesOrCut_bind`,
  `reachesOrCut_false_iff`, `reachesDoneWithin_of_reachesOrCut`,
  `reachesOrCut_to_done_or_boundedReach`,
  `reachesOrCut_false_post_iff_boundedReach`, `reachesOrCut_iff_execUntil`),
  `symTreeCore_sound`, `symTreeHolds_sound`, `symTreeHoldsWith_sound`,
  `symTreeHolds_sound_resume`, `symProgExecTree_sound`,
  `symProgExecTree_reachesDone`, `symProgExecTreeUntil_done_or_boundedReach`,
  `symProgExecTreeUntil_execUntil`, `symProgExecTreeAt_sound`,
  caller-level loop rules `reachesOrCut_loop_nat_bounded`,
  `reachesOrCut_loop_nat_split`, `reachesOrCut_loop_nat_var`,
  `reachesOrCut_loop_acc`, `reachesDoneWithin_of_reachesOrCut_exists`,
  `symProgExecTreeCore_loop`, `symProgExecTreeUntil_loop`,
  `symProgExecTreeAt_loop`, `symProgExecTreeWith_loop`,
  `symProgExecTreeAtWith_loop`,
  variable-budget (`natSumBelow B (k + 1)`) rules
  `symProgExecTreeCore_loop_var`, `symProgExecTreeUntil_loop_var`,
  `symProgExecTreeAt_loop_var`, `symProgExecTreeWith_loop_var`,
  `symProgExecTreeAtWith_loop_var`,
  accessible-order rules `symProgExecTreeCore_loop_acc`,
  `symProgExecTreeUntil_loop_acc`, `symProgExecTreeAt_loop_acc`,
  setup-prefix + loop bridges `symProgExecTreeUntil_setup_loop`,
  `symProgExecTreeAt_setup_loop`, `symProgExecTreeUntil_setup_loop_var`,
  `symProgExecTreeAt_setup_loop_var`, `symProgExecTreeUntil_setup_loop_acc`,
  `symProgExecTreeAt_setup_loop_acc` (plus `boundedReach_loop_acc`,
  `natLt_acc`, `Lex2Lt`, `lex2Lt_acc`),
  `symProgStep_branch_exhaustive`, and the
  entry bridges `symProgExecTree_entry_execWithinSteps`,
  `_entry_execWithinSteps_of_le`, `_entry_execStatefulWithinSteps`,
  `_entry_mirWpConverges`, `_entry_execStepOutcome`,
  `_entry_verificationResult`, `_entry_statefulVerificationResult`,
  `symProgExecTreeAt_entry_execWithinSteps`,
  `symProgExecTreeAt_entry_execStatefulWithinSteps`, and the oracle-generic
  `symProgEntry_execWithinSteps_of_reachesDone` /
  `symProgEntry_execStatefulWithinSteps_of_reachesDone` (for trees built with
  any custom cut oracle through `symTreeCore_sound`).

## Scope & Episode-2 Boundaries

Two structural boundaries are inherited from `ChunkedCallV2026`'s `SymProg`
state representation so downstream modules (`LoopInvAndCallSummaryV2026`,
`ReturnMemAndLeBytesV2026`) can compose cleanly without editing this file:

1. **Same-`base` memory framing across call cuts**: `SymProg.toMemoryOver`
   projects onto a fixed `base : Memory`, so `SymCallExec` /
   `Sym*CalleeContract` require the callee to return with the caller's `base`
   memory intact (read-only or local-stack callees). Callees that mutate heap
   allocations across a call boundary belong to Episode 2's return-memory
   framing layer rather than same-`base` `SymCallExec`.
2. **Scalar relational return variables**: `SymEnv := Nat → Nat` models scalar
   bits, so `SymRelCalleeContract` / `SymDepRelCalleeContract` bind a fresh
   `retWidth`-byte scalar return variable in `SymEnv`. Non-scalar returns
   (aggregates, pointers, unit, or concrete values) use functional contracts
   (`SymCalleeContract` / `SymDepCalleeContract`) or direct `.callCut env'`
   obligations with separate scalar fields.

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

/-- Direct immediate subterm relation on `SymPathTree ⊕ List (SymCond × SymPathTree)`
for pure `@Acc.rec` tree recursion (zero `._unsafe_rec`, zero `_sparseCasesOn`,
zero compiler overrides, 100% computable, zero axioms). -/
inductive SymTreeSub :
    Sum SymPathTree (List (SymCond × SymPathTree)) →
    Sum SymPathTree (List (SymCond × SymPathTree)) → Prop where
  | branchAlts (alts : List (SymCond × SymPathTree)) (cs : List SymCond) :
      SymTreeSub (.inr alts) (.inl (.branch alts cs))
  | callCutNext (info : SymCallCutInfo) (cs : List SymCond) (next : SymPathTree) :
      SymTreeSub (.inl next) (.inl (.callCut info cs next))
  | consHead (c : SymCond) (t : SymPathTree) (rest : List (SymCond × SymPathTree)) :
      SymTreeSub (.inl t) (.inr ((c, t) :: rest))
  | consTail (c : SymCond) (t : SymPathTree) (rest : List (SymCond × SymPathTree)) :
      SymTreeSub (.inr rest) (.inr ((c, t) :: rest))

/-- Transparent accessibility proof for `SymPathTree` under `SymTreeSub`. -/
abbrev symTreeSubAcc : (t : SymPathTree) → Acc SymTreeSub (.inl t) :=
  @SymPathTree.rec
    (fun t => Acc SymTreeSub (.inl t))
    (fun alts => Acc SymTreeSub (.inr alts))
    (fun ct => Acc SymTreeSub (.inl ct.2))
    (fun _ _ _ => Acc.intro _ (fun _ h => nomatch h))
    (fun _ _ => Acc.intro _ (fun _ h => nomatch h))
    (fun _ _ ihAlts => Acc.intro _ (fun _ h => by cases h; exact ihAlts))
    (fun _ _ _ ihNext => Acc.intro _ (fun _ h => by cases h; exact ihNext))
    (fun _ => Acc.intro _ (fun _ h => nomatch h))
    (Acc.intro _ (fun _ h => nomatch h))
    (fun head tail ihHead ihTail => Acc.intro _ (fun _ h => by
      cases h with
      | consHead => exact ihHead
      | consTail => exact ihTail))
    (fun _ _ ihT => ihT)

/-- Transparent accessibility proof for `List (SymCond × SymPathTree)` under `SymTreeSub`. -/
abbrev symTreeAltsSubAcc : (alts : List (SymCond × SymPathTree)) → Acc SymTreeSub (.inr alts) :=
  @SymPathTree.rec_1
    (fun t => Acc SymTreeSub (.inl t))
    (fun alts => Acc SymTreeSub (.inr alts))
    (fun ct => Acc SymTreeSub (.inl ct.2))
    (fun _ _ _ => Acc.intro _ (fun _ h => nomatch h))
    (fun _ _ => Acc.intro _ (fun _ h => nomatch h))
    (fun _ _ ihAlts => Acc.intro _ (fun _ h => by cases h; exact ihAlts))
    (fun _ _ _ ihNext => Acc.intro _ (fun _ h => by cases h; exact ihNext))
    (fun _ => Acc.intro _ (fun _ h => nomatch h))
    (Acc.intro _ (fun _ h => nomatch h))
    (fun head tail ihHead ihTail => Acc.intro _ (fun _ h => by
      cases h with
      | consHead => exact ihHead
      | consTail => exact ihTail))
    (fun _ _ ihT => ihT)

/-- Pure `@Acc.rec` computation of the maximum sum of callee-cut step budgets
along any path of a `SymPathTree`. Reduces by `rfl` even when `info.steps` is
symbolic. -/
def symTreeMaxCutStepsAux (x : Sum SymPathTree (List (SymCond × SymPathTree)))
    (h : Acc SymTreeSub x) : Nat :=
  @Acc.rec (Sum SymPathTree (List (SymCond × SymPathTree))) SymTreeSub (fun _ _ => Nat)
    (fun s _ ih =>
      match s with
      | .inr [] => 0
      | .inr ((c, t) :: rest) =>
        natMax (ih (.inl t) (.consHead c t rest)) (ih (.inr rest) (.consTail c t rest))
      | .inl t =>
        match t with
        | .ret _ _ _ => 0
        | .cont _ _ => 0
        | .stuck _ => 0
        | .branch alts cs => ih (.inr alts) (.branchAlts alts cs)
        | .callCut info cs next => info.steps + ih (.inl next) (.callCutNext info cs next))
    x h

/-- Maximum sum of `info.steps` over `.callCut` nodes along any path of `t`
(`0` when `t` contains no call cuts; `rfl`-reducible on concrete and symbolic
`info.steps`). -/
def SymPathTree.maxCutSteps (t : SymPathTree) : Nat :=
  symTreeMaxCutStepsAux (.inl t) (symTreeSubAcc t)

/-- Maximum `maxCutSteps` across a list of fork alternatives. -/
def SymPathTree.altsMaxCutSteps (alts : List (SymCond × SymPathTree)) : Nat :=
  symTreeMaxCutStepsAux (.inr alts) (symTreeAltsSubAcc alts)

theorem SymPathTree.maxCutSteps_ret (v : SymVal) (fin : SymProg) (cs : List SymCond) :
    (SymPathTree.ret v fin cs).maxCutSteps = 0 := rfl

theorem SymPathTree.maxCutSteps_cont (p : SymProg) (cs : List SymCond) :
    (SymPathTree.cont p cs).maxCutSteps = 0 := rfl

theorem SymPathTree.maxCutSteps_stuck (cs : List SymCond) :
    (SymPathTree.stuck cs).maxCutSteps = 0 := rfl

theorem SymPathTree.maxCutSteps_branch (alts : List (SymCond × SymPathTree)) (cs : List SymCond) :
    (SymPathTree.branch alts cs).maxCutSteps = SymPathTree.altsMaxCutSteps alts := rfl

theorem SymPathTree.maxCutSteps_callCut (info : SymCallCutInfo) (cs : List SymCond)
    (next : SymPathTree) :
    (SymPathTree.callCut info cs next).maxCutSteps = info.steps + next.maxCutSteps := rfl

theorem SymPathTree.altsMaxCutSteps_nil : SymPathTree.altsMaxCutSteps [] = 0 := rfl

theorem SymPathTree.altsMaxCutSteps_cons (c : SymCond) (t : SymPathTree)
    (rest : List (SymCond × SymPathTree)) :
    SymPathTree.altsMaxCutSteps ((c, t) :: rest) =
      natMax t.maxCutSteps (SymPathTree.altsMaxCutSteps rest) := rfl

theorem SymPathTree.le_altsMaxCutSteps :
    ∀ {alts : List (SymCond × SymPathTree)} {c : SymCond} {t : SymPathTree},
      (c, t) ∈ alts → t.maxCutSteps ≤ SymPathTree.altsMaxCutSteps alts
  | [], _, _, h => nomatch h
  | (_, t₀) :: rest, _, _, h => by
    cases h with
    | head => exact le_natMax_left t₀.maxCutSteps (SymPathTree.altsMaxCutSteps rest)
    | tail _ h' =>
      exact Nat.le_trans (SymPathTree.le_altsMaxCutSteps h')
        (le_natMax_right t₀.maxCutSteps (SymPathTree.altsMaxCutSteps rest))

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

/-- Constructive split into exit-or-loop-checkpoint for `StepBoundV2026` loop
rules (`v2026_loop_countdown`, `v2026_loop_nat_bounded`,
`v2026_loop_cnfOrd_exists`). -/
theorem reachesOrCut_to_done_or_boundedReach {body : CapturedMir} {post : MirOutcome → Prop}
    {Q : MachineState → Prop} :
    ∀ {b : Nat} {s : MachineState},
      ReachesOrCutWithinV2026 body post Q b s →
      ReachesDoneWithinV2026 body post b s ∨ BoundedReachV2026 body Q b s
  | 0, _, h => Or.inr (BoundedReachV2026.refl 0 h)
  | b + 1, _, h =>
    match h with
    | Or.inl hQ => Or.inr (BoundedReachV2026.refl (b + 1) hQ)
    | Or.inr (Or.inl ⟨out, hs, hp⟩) => Or.inl (Or.inl ⟨out, hs, hp⟩)
    | Or.inr (Or.inr ⟨s', hs, hRest⟩) =>
      match reachesOrCut_to_done_or_boundedReach hRest with
      | Or.inl hDone => Or.inl (Or.inr ⟨s', hs, hDone⟩)
      | Or.inr hReach => Or.inr (BoundedReachV2026.step hs hReach)

/-- When no `.done` exit is permitted (`post := fun _ => False`),
`ReachesOrCutWithinV2026` is exact `StepBoundV2026.BoundedReachV2026`. -/
theorem reachesOrCut_false_post_iff_boundedReach {body : CapturedMir} {Q : MachineState → Prop}
    {b : Nat} {s : MachineState} :
    ReachesOrCutWithinV2026 body (fun _ => False) Q b s ↔ BoundedReachV2026 body Q b s := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases reachesOrCut_to_done_or_boundedReach h with
    | inl hDone =>
      have hFalse : ∀ {k : Nat} {st : MachineState},
          ReachesDoneWithinV2026 body (fun _ => False) k st → False := by
        intro k
        induction k with
        | zero => intro _ hf; exact hf
        | succ k ih =>
          intro _ hD
          cases hD with
          | inl hOut =>
            obtain ⟨_, _, hF⟩ := hOut
            exact hF
          | inr hSt =>
            obtain ⟨_, _, hRest⟩ := hSt
            exact ih hRest
      exact False.elim (hFalse hDone)
    | inr hReach => exact hReach
  · obtain ⟨k, s', hk, hSteps, hQ⟩ := h
    have hR : ReachesOrCutWithinV2026 body (fun _ => False) Q (k + 0) s :=
      reachesOrCut_of_stepsTo hSteps hQ
    rw [Nat.add_zero] at hR
    exact ReachesOrCutWithinV2026.mono hk hR

/-- Exact equivalence with `Framework.StepWp.execUntil` (feeding
`StepBoundV2026.v2026_loop_cnfOrd_of_execUntil` directly). -/
theorem reachesOrCut_iff_execUntil {body : CapturedMir} {post : MirOutcome → Prop}
    {Q : MachineState → Prop} :
    ∀ {b : Nat} {s : MachineState},
      ReachesOrCutWithinV2026 body post Q b s ↔
        execUntil (v2026Step body) Q post (fun _ => False) b s
  | 0, _ => Iff.rfl
  | b + 1, s => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · show Q s ∨ _
      cases h with
      | inl hQ => exact Or.inl hQ
      | inr hRest =>
        refine Or.inr ?_
        cases hRest with
        | inl hDone =>
          obtain ⟨out, hs, hp⟩ := hDone
          rw [hs]
          exact hp
        | inr hStep =>
          obtain ⟨s', hs, hR⟩ := hStep
          rw [hs]
          exact (reachesOrCut_iff_execUntil (b := b)).mp hR
    · cases h with
      | inl hQ => exact Or.inl hQ
      | inr hRest =>
        refine Or.inr ?_
        cases hs : v2026Step body s with
        | done out =>
          rw [hs] at hRest
          exact Or.inl ⟨out, rfl, hRest⟩
        | step s' =>
          rw [hs] at hRest
          exact Or.inr ⟨s', rfl, (reachesOrCut_iff_execUntil (b := b)).mpr hRest⟩
        | fault _ =>
          rw [hs] at hRest
          exact False.elim hRest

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

theorem symProgOnto_nil (p : SymProg) : symProgOnto [] p = p := by
  cases p with
  | mk f stk act =>
    unfold symProgOnto
    dsimp only
    rw [List.append_nil]

theorem symProgOnto_append (below₁ below₂ : List SymSaved) (p : SymProg) :
    symProgOnto below₂ (symProgOnto below₁ p) = symProgOnto (below₁ ++ below₂) p := by
  cases p with
  | mk f stk act =>
    unfold symProgOnto
    dsimp only
    rw [List.append_assoc]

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

theorem symReturnInto_onto {v : SymVal} {caller : SymSaved} {rest : List SymSaved}
    {cont : SymProg} (below : List SymSaved)
    (h : symReturnInto v caller rest = .step cont []) :
    symReturnInto v caller (rest ++ below) = .step (symProgOnto below cont) [] := by
  unfold symReturnInto at h
  unfold symReturnInto
  cases hProj : caller.destination.projection with
  | cons _ _ => rw [hProj] at h; cases h
  | nil =>
    rw [hProj] at h
    dsimp only at h
    dsimp only
    cases hGet : symGet? caller.frame.locals caller.destination.local_ with
    | none => rw [hGet] at h; cases h
    | some sl =>
      rw [hGet] at h
      dsimp only at h
      dsimp only
      cases hDead : symSlotIsDead sl with
      | true => rw [hDead] at h; cases h
      | false =>
        rw [hDead] at h
        dsimp only at h
        dsimp only
        cases hSet : symSet? caller.frame.locals caller.destination.local_ (.init v) with
        | none => rw [hSet] at h; cases h
        | some locals' =>
          rw [hSet] at h
          injection h with h1 _
          subst h1
          rfl

private theorem ite_of_true {α : Type} {c : Prop} [inst : Decidable c] {t e : α} (hc : c) :
    (if c then t else e) = t := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h => exact False.elim (h hc)

private theorem ite_of_false {α : Type} {c : Prop} [inst : Decidable c] {t e : α} (hc : ¬ c) :
    (if c then t else e) = e := by
  cases inst with
  | isTrue h => exact False.elim (hc h)
  | isFalse _ => rfl

private theorem listSet_eval_eq {env env' : SymEnv} {v ret : SymVal} :
    ∀ (ls : List SymSlot) (idx : Nat),
      v.eval env = ret.eval env' →
      symSlotsEval env ls = symSlotsEval env' ls →
      symSlotsEval env (ls.set idx (.init v)) = symSlotsEval env' (ls.set idx (.init ret))
  | [], _, _, _ => rfl
  | _ :: tl, 0, hVal, hLocs => by
    unfold symSlotsEval at hLocs
    dsimp only [List.map] at hLocs
    injection hLocs with _ hTl
    show LocalSlot.init (v.eval env) :: List.map (SymSlot.eval env) tl =
      LocalSlot.init (ret.eval env') :: List.map (SymSlot.eval env') tl
    rw [hVal, hTl]
  | x :: tl, i + 1, hVal, hLocs => by
    unfold symSlotsEval at hLocs
    dsimp only [List.map] at hLocs
    injection hLocs with hx hTl
    show x.eval env :: symSlotsEval env (tl.set i (.init v)) =
      x.eval env' :: symSlotsEval env' (tl.set i (.init ret))
    rw [hx, listSet_eval_eq tl i hVal hTl]

private theorem set?_eval_eq {env env' : SymEnv} {v ret : SymVal}
    {ls : List SymSlot} {idx : Nat} {lsRet : List SymSlot}
    (h : set? ls idx (.init ret) = some lsRet)
    (hVal : v.eval env = ret.eval env')
    (hLocs : symSlotsEval env ls = symSlotsEval env' ls) :
    ∃ lsV, set? ls idx (.init v) = some lsV ∧
      symSlotsEval env lsV = symSlotsEval env' lsRet := by
  unfold set? at h ⊢
  cases (inferInstance : Decidable (idx < ls.length)) with
  | isFalse hNot =>
    rw [ite_of_false hNot] at h
    cases h
  | isTrue hLt =>
    rw [ite_of_true hLt] at h ⊢
    cases h
    exact ⟨ls.set idx (.init v), rfl, listSet_eval_eq ls idx hVal hLocs⟩

/-- **Value-level invariance of `symReturnInto`**: whenever returning `ret` into
`caller` above `rest` succeeds (`cont`), returning ANY `v` whose denotation
under `env` equals `ret.eval env'` also succeeds (`contV`) and yields the EXACT
same trusted `MachineState` over `base` whenever `caller` and `rest` agree on
`env` and `env'`. -/
theorem symReturnInto_eval_eq {base : Memory} {env env' : SymEnv}
    {v ret : SymVal} {caller : SymSaved} {rest : List SymSaved} {cont : SymProg}
    (hCont : symReturnInto ret caller rest = .step cont [])
    (hRet : v.eval env = ret.eval env')
    (hLocs : symSlotsEval env caller.frame.locals = symSlotsEval env' caller.frame.locals)
    (hStack : symStackEval env rest = symStackEval env' rest) :
    ∃ contV, symReturnInto v caller rest = .step contV [] ∧
      contV.toMachineStateOver base env = cont.toMachineStateOver base env' := by
  unfold symReturnInto at hCont
  unfold symReturnInto
  cases hProj : caller.destination.projection with
  | cons _ _ => rw [hProj] at hCont; cases hCont
  | nil =>
    rw [hProj] at hCont
    dsimp only at hCont
    dsimp only
    cases hGet : symGet? caller.frame.locals caller.destination.local_ with
    | none => rw [hGet] at hCont; cases hCont
    | some sl =>
      rw [hGet] at hCont
      dsimp only at hCont
      dsimp only
      cases hDead : symSlotIsDead sl with
      | true => rw [hDead] at hCont; cases hCont
      | false =>
        rw [hDead] at hCont
        dsimp only at hCont
        dsimp only
        rw [symSet?_eq] at hCont
        rw [symSet?_eq]
        cases hSet : set? caller.frame.locals caller.destination.local_ (.init ret) with
        | none => rw [hSet] at hCont; cases hCont
        | some lsRet =>
          rw [hSet] at hCont
          injection hCont with h1 _
          subst h1
          obtain ⟨lsV, hSetV, hEvalV⟩ := set?_eval_eq hSet hRet hLocs
          rw [hSetV]
          refine ⟨_, rfl, ?_⟩
          unfold SymProg.toMachineStateOver SymFrame.eval SymProg.toMemoryOver
          dsimp only
          rw [hEvalV, hStack]

/-! ### Environment update and computable freshness (`varUnused`) -/

/-- Point update of a symbolic environment binding variable `varId` to `bits`
(for fresh symbolic return variables in relational callee contracts). -/
def symEnvUpdate (env : SymEnv) (varId bits : Nat) : SymEnv :=
  fun i => match Nat.beq i varId with | true => bits | false => env i

theorem symEnvUpdate_self (env : SymEnv) (v bits : Nat) :
    symEnvUpdate env v bits v = bits := by
  unfold symEnvUpdate
  rw [show Nat.beq v v = true from natBeq_refl v]

theorem symEnvUpdate_ne (env : SymEnv) {i v : Nat} (bits : Nat) (h : i ≠ v) :
    symEnvUpdate env v bits i = env i := by
  unfold symEnvUpdate
  cases hEq : Nat.beq i v with
  | false => rfl
  | true => exact False.elim (h (natBeq_sound hEq))

/-- Fuel-bounded syntactic freshness check on `SymNode` (`@Nat.rec` on `fuel`,
zero `._unsafe_rec`, explicit arms for all 11 constructors; at `fuel = 0`
`symNodeEvalFuel` is constant `symDefaultScalar`, so every variable is
unused). -/
def symNodeVarUnusedFuel (v : Nat) (fuel : Nat) : SymNode → Bool :=
  @Nat.rec (fun _ => SymNode → Bool)
    (fun _ => true)
    (fun _ ih e =>
      match e with
      | .var id _ => Bool.not (Nat.beq id v)
      | .const _ => true
      | .unaryOp _ a => ih a
      | .binOp _ _ a b => ih a && ih b
      | .checkedVal _ _ a b => ih a && ih b
      | .checkedFlag _ _ a b => ih a && ih b
      | .castInt _ _ a => ih a
      | .wrappingOp _ a b => ih a && ih b
      | .saturatingOp _ _ a b => ih a && ih b
      | .uncheckedOp _ _ _ a b => ih a && ih b
      | .bitIntrinsic _ a => ih a)
    fuel

theorem symNodeEvalFuel_update_unused (env : SymEnv) (v bits : Nat) :
    ∀ (fuel : Nat) (e : SymNode),
      symNodeVarUnusedFuel v fuel e = true →
      symNodeEvalFuel (symEnvUpdate env v bits) fuel e = symNodeEvalFuel env fuel e
  | 0, _, _ => rfl
  | fuel + 1, e, h => by
    cases e with
    | var id w =>
      show ({ bits := symEnvUpdate env v bits id, sizeBytes := w } : ScalarInt) =
        { bits := env id, sizeBytes := w }
      have hNe : id ≠ v := fun hEq => by
        subst hEq
        have h' : Bool.not (Nat.beq id id) = true := h
        rw [show Nat.beq id id = true from natBeq_refl id] at h'
        cases h'
      rw [symEnvUpdate_ne env bits hNe]
    | const _ => rfl
    | unaryOp op a =>
      show symUnOpEval op (symNodeEvalFuel (symEnvUpdate env v bits) fuel a) =
        symUnOpEval op (symNodeEvalFuel env fuel a)
      rw [symNodeEvalFuel_update_unused env v bits fuel a h]
    | binOp op s a b =>
      have h' : (symNodeVarUnusedFuel v fuel a && symNodeVarUnusedFuel v fuel b) = true := h
      show (symBinOpEval op s (symNodeEvalFuel (symEnvUpdate env v bits) fuel a)
          (symNodeEvalFuel (symEnvUpdate env v bits) fuel b)).getD symDefaultScalar =
        (symBinOpEval op s (symNodeEvalFuel env fuel a)
          (symNodeEvalFuel env fuel b)).getD symDefaultScalar
      rw [symNodeEvalFuel_update_unused env v bits fuel a (band_true_left h'),
        symNodeEvalFuel_update_unused env v bits fuel b (band_true_right h')]
    | checkedVal k s a b =>
      have h' : (symNodeVarUnusedFuel v fuel a && symNodeVarUnusedFuel v fuel b) = true := h
      show (symCheckedValEval k s (symNodeEvalFuel (symEnvUpdate env v bits) fuel a)
          (symNodeEvalFuel (symEnvUpdate env v bits) fuel b)).getD symDefaultScalar =
        (symCheckedValEval k s (symNodeEvalFuel env fuel a)
          (symNodeEvalFuel env fuel b)).getD symDefaultScalar
      rw [symNodeEvalFuel_update_unused env v bits fuel a (band_true_left h'),
        symNodeEvalFuel_update_unused env v bits fuel b (band_true_right h')]
    | checkedFlag k s a b =>
      have h' : (symNodeVarUnusedFuel v fuel a && symNodeVarUnusedFuel v fuel b) = true := h
      show (symCheckedFlagEval k s (symNodeEvalFuel (symEnvUpdate env v bits) fuel a)
          (symNodeEvalFuel (symEnvUpdate env v bits) fuel b)).getD symDefaultScalar =
        (symCheckedFlagEval k s (symNodeEvalFuel env fuel a)
          (symNodeEvalFuel env fuel b)).getD symDefaultScalar
      rw [symNodeEvalFuel_update_unused env v bits fuel a (band_true_left h'),
        symNodeEvalFuel_update_unused env v bits fuel b (band_true_right h')]
    | castInt s tb a =>
      show symCastIntEval s tb (symNodeEvalFuel (symEnvUpdate env v bits) fuel a) =
        symCastIntEval s tb (symNodeEvalFuel env fuel a)
      rw [symNodeEvalFuel_update_unused env v bits fuel a h]
    | wrappingOp k a b =>
      have h' : (symNodeVarUnusedFuel v fuel a && symNodeVarUnusedFuel v fuel b) = true := h
      show (symWrapEval k (symNodeEvalFuel (symEnvUpdate env v bits) fuel a)
          (symNodeEvalFuel (symEnvUpdate env v bits) fuel b)).getD symDefaultScalar =
        (symWrapEval k (symNodeEvalFuel env fuel a)
          (symNodeEvalFuel env fuel b)).getD symDefaultScalar
      rw [symNodeEvalFuel_update_unused env v bits fuel a (band_true_left h'),
        symNodeEvalFuel_update_unused env v bits fuel b (band_true_right h')]
    | saturatingOp k s a b =>
      have h' : (symNodeVarUnusedFuel v fuel a && symNodeVarUnusedFuel v fuel b) = true := h
      show (symSatEval k s (symNodeEvalFuel (symEnvUpdate env v bits) fuel a)
          (symNodeEvalFuel (symEnvUpdate env v bits) fuel b)).getD symDefaultScalar =
        (symSatEval k s (symNodeEvalFuel env fuel a)
          (symNodeEvalFuel env fuel b)).getD symDefaultScalar
      rw [symNodeEvalFuel_update_unused env v bits fuel a (band_true_left h'),
        symNodeEvalFuel_update_unused env v bits fuel b (band_true_right h')]
    | uncheckedOp k ls rs a b =>
      have h' : (symNodeVarUnusedFuel v fuel a && symNodeVarUnusedFuel v fuel b) = true := h
      show (symUncheckedEval k ls rs (symNodeEvalFuel (symEnvUpdate env v bits) fuel a)
          (symNodeEvalFuel (symEnvUpdate env v bits) fuel b)).getD symDefaultScalar =
        (symUncheckedEval k ls rs (symNodeEvalFuel env fuel a)
          (symNodeEvalFuel env fuel b)).getD symDefaultScalar
      rw [symNodeEvalFuel_update_unused env v bits fuel a (band_true_left h'),
        symNodeEvalFuel_update_unused env v bits fuel b (band_true_right h')]
    | bitIntrinsic k a =>
      show (symBitEval k (symNodeEvalFuel (symEnvUpdate env v bits) fuel a)).getD symDefaultScalar =
        (symBitEval k (symNodeEvalFuel env fuel a)).getD symDefaultScalar
      rw [symNodeEvalFuel_update_unused env v bits fuel a h]

/-- Variable `v` does not occur in scalar `s`. -/
def symScalarVarUnused (v : Nat) (s : SymScalar) : Bool :=
  symNodeVarUnusedFuel v s.fuel s.node

theorem symScalar_eval_update_unused (env : SymEnv) (v bits : Nat) (s : SymScalar)
    (h : symScalarVarUnused v s = true) :
    s.eval (symEnvUpdate env v bits) = s.eval env :=
  symNodeEvalFuel_update_unused env v bits s.fuel s.node h

/-- Variable `v` does not occur in symbolic value `val`. -/
def symValVarUnused (v : Nat) : SymVal → Bool
  | .unit => true
  | .scalar s => symScalarVarUnused v s
  | .aggregate _ fs => List.foldr (fun a acc => symScalarVarUnused v a && acc) true fs
  | .uninit => true
  | .concrete _ => true

private theorem symFieldsEval_update_unused (env : SymEnv) (v bits : Nat) :
    ∀ fs : List SymScalar,
      List.foldr (fun a acc => symScalarVarUnused v a && acc) true fs = true →
      symFieldsEval (symEnvUpdate env v bits) fs = symFieldsEval env fs
  | [], _ => rfl
  | a :: rest, h => by
    have h' : (symScalarVarUnused v a &&
        List.foldr (fun x acc => symScalarVarUnused v x && acc) true rest) = true := h
    show Value.scalar (a.eval (symEnvUpdate env v bits)) ::
        symFieldsEval (symEnvUpdate env v bits) rest =
      Value.scalar (a.eval env) :: symFieldsEval env rest
    rw [symScalar_eval_update_unused env v bits a (band_true_left h'),
      symFieldsEval_update_unused env v bits rest (band_true_right h')]

theorem symVal_eval_update_unused (env : SymEnv) (v bits : Nat) :
    ∀ val : SymVal, symValVarUnused v val = true →
      val.eval (symEnvUpdate env v bits) = val.eval env
  | .unit, _ => rfl
  | .scalar s, h => congrArg Value.scalar (symScalar_eval_update_unused env v bits s h)
  | .aggregate idx fs, h =>
    congrArg (Value.aggregate idx) (symFieldsEval_update_unused env v bits fs h)
  | .uninit, _ => rfl
  | .concrete _, _ => rfl

/-- Variable `v` does not occur in local slot `sl`. -/
def symSlotVarUnused (v : Nat) : SymSlot → Bool
  | .dead => true
  | .uninit => true
  | .init val => symValVarUnused v val

theorem symSlot_eval_update_unused (env : SymEnv) (v bits : Nat) :
    ∀ sl : SymSlot, symSlotVarUnused v sl = true →
      sl.eval (symEnvUpdate env v bits) = sl.eval env
  | .dead, _ => rfl
  | .uninit, _ => rfl
  | .init val, h => congrArg LocalSlot.init (symVal_eval_update_unused env v bits val h)

/-- Variable `v` does not occur in any local slot of `ls`. -/
def symSlotsVarUnused (v : Nat) (ls : List SymSlot) : Bool :=
  List.foldr (fun sl acc => symSlotVarUnused v sl && acc) true ls

theorem symSlotsEval_update_unused (env : SymEnv) (v bits : Nat) :
    ∀ ls : List SymSlot, symSlotsVarUnused v ls = true →
      symSlotsEval (symEnvUpdate env v bits) ls = symSlotsEval env ls
  | [], _ => rfl
  | sl :: rest, h => by
    have h' : (symSlotVarUnused v sl && symSlotsVarUnused v rest) = true := h
    show sl.eval (symEnvUpdate env v bits) :: symSlotsEval (symEnvUpdate env v bits) rest =
      sl.eval env :: symSlotsEval env rest
    rw [symSlot_eval_update_unused env v bits sl (band_true_left h'),
      symSlotsEval_update_unused env v bits rest (band_true_right h')]

/-- Variable `v` does not occur in frame `f`. -/
def symFrameVarUnused (v : Nat) (f : SymFrame) : Bool :=
  symSlotsVarUnused v f.locals

/-- Variable `v` does not occur in saved caller frame `c`. -/
def symSavedVarUnused (v : Nat) (c : SymSaved) : Bool :=
  symFrameVarUnused v c.frame

theorem symSaved_eval_update_unused (env : SymEnv) (v bits : Nat) (c : SymSaved)
    (h : symSavedVarUnused v c = true) :
    c.eval (symEnvUpdate env v bits) = c.eval env := by
  cases c with
  | mk cb fr dst tgt unw =>
    cases fr with
    | mk bi si locs =>
      unfold SymSaved.eval SymFrame.eval
      dsimp only
      rw [symSlotsEval_update_unused env v bits locs h]

/-- Variable `v` does not occur in any saved frame of `stk`. -/
def symStackVarUnused (v : Nat) (stk : List SymSaved) : Bool :=
  List.foldr (fun c acc => symSavedVarUnused v c && acc) true stk

theorem symStackEval_update_unused (env : SymEnv) (v bits : Nat) :
    ∀ stk : List SymSaved, symStackVarUnused v stk = true →
      symStackEval (symEnvUpdate env v bits) stk = symStackEval env stk
  | [], _ => rfl
  | c :: rest, h => by
    have h' : (symSavedVarUnused v c && symStackVarUnused v rest) = true := h
    show c.eval (symEnvUpdate env v bits) :: symStackEval (symEnvUpdate env v bits) rest =
      c.eval env :: symStackEval env rest
    rw [symSaved_eval_update_unused env v bits c (band_true_left h'),
      symStackEval_update_unused env v bits rest (band_true_right h')]

/-- Variable `v` does not occur in side condition `c` (explicit arms for all 19
`SymCond` constructors, no wildcard). -/
def symCondVarUnused (v : Nat) : SymCond → Bool
  | .noOverflowAdd _ a b => symScalarVarUnused v a && symScalarVarUnused v b
  | .noOverflowSub _ a b => symScalarVarUnused v a && symScalarVarUnused v b
  | .noOverflowMul _ a b => symScalarVarUnused v a && symScalarVarUnused v b
  | .divSafe _ a b => symScalarVarUnused v a && symScalarVarUnused v b
  | .remSafe _ a b => symScalarVarUnused v a && symScalarVarUnused v b
  | .shiftInBounds _ a b => symScalarVarUnused v a && symScalarVarUnused v b
  | .widthsMatch a b => symScalarVarUnused v a && symScalarVarUnused v b
  | .widthNonzero a => symScalarVarUnused v a
  | .nonzero a => symScalarVarUnused v a
  | .assertHolds c _ => symScalarVarUnused v c
  | .switchBranchEq d _ _ => symScalarVarUnused v d
  | .switchBranchOtherwise d _ => symScalarVarUnused v d
  | .validBool a => symScalarVarUnused v a
  | .binNoOverflowAdd _ a b => symScalarVarUnused v a && symScalarVarUnused v b
  | .binNoOverflowSub _ a b => symScalarVarUnused v a && symScalarVarUnused v b
  | .binNoOverflowMul _ a b => symScalarVarUnused v a && symScalarVarUnused v b
  | .binDivSafe _ a b => symScalarVarUnused v a && symScalarVarUnused v b
  | .binRemSafe _ a b => symScalarVarUnused v a && symScalarVarUnused v b
  | .binShiftInBounds a b => symScalarVarUnused v a && symScalarVarUnused v b

/-- **Path-condition frame rule (propositional equality)**: a side condition
not mentioning `v` denotes the same proposition after binding `v`. -/
theorem symCond_holds_update_unused_eq (env : SymEnv) (v bits : Nat) (c : SymCond)
    (h : symCondVarUnused v c = true) :
    c.holds (symEnvUpdate env v bits) = c.holds env := by
  cases c with
  | noOverflowAdd _ a b | noOverflowSub _ a b | noOverflowMul _ a b | divSafe _ a b
  | remSafe _ a b | shiftInBounds _ a b | widthsMatch a b | binNoOverflowAdd _ a b
  | binNoOverflowSub _ a b | binNoOverflowMul _ a b | binDivSafe _ a b | binRemSafe _ a b
  | binShiftInBounds a b =>
    have h' : (symScalarVarUnused v a && symScalarVarUnused v b) = true := h
    dsimp only [SymCond.holds]
    rw [symScalar_eval_update_unused env v bits a (band_true_left h'),
      symScalar_eval_update_unused env v bits b (band_true_right h')]
  | widthNonzero a | nonzero a | validBool a | assertHolds a _ | switchBranchEq a _ _
  | switchBranchOtherwise a _ =>
    have h' : symScalarVarUnused v a = true := h
    dsimp only [SymCond.holds]
    rw [symScalar_eval_update_unused env v bits a h']

/-- **Path-condition frame rule**: a side condition not mentioning the fresh
variable `v` holds after binding `v` (`symEnvUpdate`) iff it held before. Lets
Stage B carry path conditions and assumptions across fresh-variable call cuts
(`SymTreeHolds.callCut_of_relContract`). -/
theorem symCond_holds_update_unused (env : SymEnv) (v bits : Nat) (c : SymCond)
    (h : symCondVarUnused v c = true) :
    c.holds (symEnvUpdate env v bits) ↔ c.holds env :=
  Iff.of_eq (symCond_holds_update_unused_eq env v bits c h)

/-- Variable `v` does not occur in any side condition of `cs`. -/
def symCondsVarUnused (v : Nat) (cs : List SymCond) : Bool :=
  List.foldr (fun c acc => symCondVarUnused v c && acc) true cs

/-- **Path-condition list frame rule** (`condsHold` across `symEnvUpdate`). -/
theorem condsHold_update_unused (env : SymEnv) (v bits : Nat) :
    ∀ cs : List SymCond, symCondsVarUnused v cs = true →
      (condsHold (symEnvUpdate env v bits) cs ↔ condsHold env cs)
  | [], _ => Iff.rfl
  | c :: rest, h => by
    have h' : (symCondVarUnused v c && symCondsVarUnused v rest) = true := h
    have hc := symCond_holds_update_unused env v bits c (band_true_left h')
    have hr := condsHold_update_unused env v bits rest (band_true_right h')
    exact ⟨fun hh => ⟨hc.mp hh.1, hr.mp hh.2⟩, fun hh => ⟨hc.mpr hh.1, hr.mpr hh.2⟩⟩

/-! ### Computable fresh-variable allocator (`symProgNextFreshVar`)

Computes the strict upper bound `1 + max varId` over symbolic nodes, values,
frames, stacks, and conditions (returning `0` when closed). Any variable id
`v ≥ bound` is provably unused, so site-aware cut rules can allocate fresh
return ids directly from `p : SymProg` without manual block-index schemes and
without colliding across repeated visits to the same block (e.g. inlined helpers
or unrolled loop iterations). -/

private theorem nat_beq_false_of_lt {a b : Nat} (h : a < b) : Nat.beq a b = false := by
  cases hEq : Nat.beq a b with
  | false => rfl
  | true =>
    have hEq' := natBeq_sound hEq
    subst hEq'
    exact False.elim (Nat.lt_irrefl a h)

/-- Strict upper bound (`1 + max varId`, or `0` if closed) on variable ids
occurring within `fuel` levels of `SymNode` (`@Nat.rec` on `fuel`, 11 explicit
arms). -/
def symNodeFreshBoundFuel (fuel : Nat) : SymNode → Nat :=
  @Nat.rec (fun _ => SymNode → Nat)
    (fun _ => 0)
    (fun _ ih e =>
      match e with
      | .var id _ => id + 1
      | .const _ => 0
      | .unaryOp _ a => ih a
      | .binOp _ _ a b => natMax (ih a) (ih b)
      | .checkedVal _ _ a b => natMax (ih a) (ih b)
      | .checkedFlag _ _ a b => natMax (ih a) (ih b)
      | .castInt _ _ a => ih a
      | .wrappingOp _ a b => natMax (ih a) (ih b)
      | .saturatingOp _ _ a b => natMax (ih a) (ih b)
      | .uncheckedOp _ _ _ a b => natMax (ih a) (ih b)
      | .bitIntrinsic _ a => ih a)
    fuel

theorem symNodeVarUnusedFuel_of_le_freshBound (v : Nat) :
    ∀ (fuel : Nat) (e : SymNode),
      symNodeFreshBoundFuel fuel e ≤ v → symNodeVarUnusedFuel v fuel e = true
  | 0, _, _ => rfl
  | fuel + 1, e, h => by
    cases e with
    | var id _ =>
      show Bool.not (Nat.beq id v) = true
      rw [nat_beq_false_of_lt h]
      rfl
    | const _ => rfl
    | unaryOp _ a | castInt _ _ a | bitIntrinsic _ a =>
      exact symNodeVarUnusedFuel_of_le_freshBound v fuel a h
    | binOp _ _ a b | checkedVal _ _ a b | checkedFlag _ _ a b | wrappingOp _ a b
    | saturatingOp _ _ a b | uncheckedOp _ _ _ a b =>
      exact band_true_intro
        (symNodeVarUnusedFuel_of_le_freshBound v fuel a (natMax_le_left h))
        (symNodeVarUnusedFuel_of_le_freshBound v fuel b (natMax_le_right h))

def symScalarFreshBound (s : SymScalar) : Nat :=
  symNodeFreshBoundFuel s.fuel s.node

theorem symScalarVarUnused_of_le_freshBound {v : Nat} {s : SymScalar}
    (h : symScalarFreshBound s ≤ v) : symScalarVarUnused v s = true :=
  symNodeVarUnusedFuel_of_le_freshBound v s.fuel s.node h

def symValFreshBound : SymVal → Nat
  | .unit => 0
  | .scalar s => symScalarFreshBound s
  | .aggregate _ fs => List.foldr (fun a acc => natMax (symScalarFreshBound a) acc) 0 fs
  | .uninit => 0
  | .concrete _ => 0

private theorem symFieldsVarUnused_of_le_freshBound (v : Nat) :
    ∀ fs : List SymScalar,
      List.foldr (fun a acc => natMax (symScalarFreshBound a) acc) 0 fs ≤ v →
      List.foldr (fun a acc => symScalarVarUnused v a && acc) true fs = true
  | [], _ => rfl
  | _ :: rest, h =>
    band_true_intro
      (symScalarVarUnused_of_le_freshBound (natMax_le_left h))
      (symFieldsVarUnused_of_le_freshBound v rest (natMax_le_right h))

theorem symValVarUnused_of_le_freshBound {v : Nat} :
    ∀ val : SymVal, symValFreshBound val ≤ v → symValVarUnused v val = true
  | .unit, _ => rfl
  | .scalar _, h => symScalarVarUnused_of_le_freshBound h
  | .aggregate _ fs, h => symFieldsVarUnused_of_le_freshBound v fs h
  | .uninit, _ => rfl
  | .concrete _, _ => rfl

def symSlotFreshBound : SymSlot → Nat
  | .dead => 0
  | .uninit => 0
  | .init val => symValFreshBound val

theorem symSlotVarUnused_of_le_freshBound {v : Nat} :
    ∀ sl : SymSlot, symSlotFreshBound sl ≤ v → symSlotVarUnused v sl = true
  | .dead, _ => rfl
  | .uninit, _ => rfl
  | .init val, h => symValVarUnused_of_le_freshBound val h

def symSlotsFreshBound (ls : List SymSlot) : Nat :=
  List.foldr (fun sl acc => natMax (symSlotFreshBound sl) acc) 0 ls

theorem symSlotsVarUnused_of_le_freshBound (v : Nat) :
    ∀ ls : List SymSlot, symSlotsFreshBound ls ≤ v → symSlotsVarUnused v ls = true
  | [], _ => rfl
  | sl :: rest, h =>
    band_true_intro
      (symSlotVarUnused_of_le_freshBound sl (natMax_le_left h))
      (symSlotsVarUnused_of_le_freshBound v rest (natMax_le_right h))

def symFrameFreshBound (f : SymFrame) : Nat :=
  symSlotsFreshBound f.locals

theorem symFrameVarUnused_of_le_freshBound {v : Nat} {f : SymFrame}
    (h : symFrameFreshBound f ≤ v) : symFrameVarUnused v f = true :=
  symSlotsVarUnused_of_le_freshBound v f.locals h

def symSavedFreshBound (c : SymSaved) : Nat :=
  symFrameFreshBound c.frame

theorem symSavedVarUnused_of_le_freshBound {v : Nat} {c : SymSaved}
    (h : symSavedFreshBound c ≤ v) : symSavedVarUnused v c = true :=
  symFrameVarUnused_of_le_freshBound h

def symStackFreshBound (stk : List SymSaved) : Nat :=
  List.foldr (fun c acc => natMax (symSavedFreshBound c) acc) 0 stk

theorem symStackVarUnused_of_le_freshBound (v : Nat) :
    ∀ stk : List SymSaved, symStackFreshBound stk ≤ v → symStackVarUnused v stk = true
  | [], _ => rfl
  | _ :: rest, h =>
    band_true_intro
      (symSavedVarUnused_of_le_freshBound (natMax_le_left h))
      (symStackVarUnused_of_le_freshBound v rest (natMax_le_right h))

/-- Guaranteed-fresh symbolic variable id for program state `p`: strictly
greater than every variable id appearing in `p.frame` or `p.stack`. -/
def symProgNextFreshVar (p : SymProg) : Nat :=
  natMax (symFrameFreshBound p.frame) (symStackFreshBound p.stack)

theorem symProgNextFreshVar_unused_frame (p : SymProg) :
    symFrameVarUnused (symProgNextFreshVar p) p.frame = true :=
  symFrameVarUnused_of_le_freshBound (le_natMax_left _ _)

theorem symProgNextFreshVar_unused_stack (p : SymProg) :
    symStackVarUnused (symProgNextFreshVar p) p.stack = true :=
  symStackVarUnused_of_le_freshBound _ p.stack (le_natMax_right _ _)

/-- Strict upper bound on variable ids in a side condition (19 explicit arms). -/
def symCondFreshBound : SymCond → Nat
  | .noOverflowAdd _ a b => natMax (symScalarFreshBound a) (symScalarFreshBound b)
  | .noOverflowSub _ a b => natMax (symScalarFreshBound a) (symScalarFreshBound b)
  | .noOverflowMul _ a b => natMax (symScalarFreshBound a) (symScalarFreshBound b)
  | .divSafe _ a b => natMax (symScalarFreshBound a) (symScalarFreshBound b)
  | .remSafe _ a b => natMax (symScalarFreshBound a) (symScalarFreshBound b)
  | .shiftInBounds _ a b => natMax (symScalarFreshBound a) (symScalarFreshBound b)
  | .widthsMatch a b => natMax (symScalarFreshBound a) (symScalarFreshBound b)
  | .widthNonzero a => symScalarFreshBound a
  | .nonzero a => symScalarFreshBound a
  | .assertHolds c _ => symScalarFreshBound c
  | .switchBranchEq d _ _ => symScalarFreshBound d
  | .switchBranchOtherwise d _ => symScalarFreshBound d
  | .validBool a => symScalarFreshBound a
  | .binNoOverflowAdd _ a b => natMax (symScalarFreshBound a) (symScalarFreshBound b)
  | .binNoOverflowSub _ a b => natMax (symScalarFreshBound a) (symScalarFreshBound b)
  | .binNoOverflowMul _ a b => natMax (symScalarFreshBound a) (symScalarFreshBound b)
  | .binDivSafe _ a b => natMax (symScalarFreshBound a) (symScalarFreshBound b)
  | .binRemSafe _ a b => natMax (symScalarFreshBound a) (symScalarFreshBound b)
  | .binShiftInBounds a b => natMax (symScalarFreshBound a) (symScalarFreshBound b)

theorem symCondVarUnused_of_le_freshBound {v : Nat} (c : SymCond)
    (h : symCondFreshBound c ≤ v) : symCondVarUnused v c = true := by
  cases c with
  | noOverflowAdd _ a b | noOverflowSub _ a b | noOverflowMul _ a b | divSafe _ a b
  | remSafe _ a b | shiftInBounds _ a b | widthsMatch a b | binNoOverflowAdd _ a b
  | binNoOverflowSub _ a b | binNoOverflowMul _ a b | binDivSafe _ a b | binRemSafe _ a b
  | binShiftInBounds a b =>
    exact band_true_intro
      (symScalarVarUnused_of_le_freshBound (natMax_le_left h))
      (symScalarVarUnused_of_le_freshBound (natMax_le_right h))
  | widthNonzero a | nonzero a | assertHolds a _ | switchBranchEq a _ _
  | switchBranchOtherwise a _ | validBool a =>
    exact symScalarVarUnused_of_le_freshBound h

def symCondsFreshBound (cs : List SymCond) : Nat :=
  List.foldr (fun c acc => natMax (symCondFreshBound c) acc) 0 cs

theorem symCondsVarUnused_of_le_freshBound (v : Nat) :
    ∀ cs : List SymCond, symCondsFreshBound cs ≤ v → symCondsVarUnused v cs = true
  | [], _ => rfl
  | c :: rest, h =>
    band_true_intro
      (symCondVarUnused_of_le_freshBound c (natMax_le_left h))
      (symCondsVarUnused_of_le_freshBound v rest (natMax_le_right h))

/-! ### Env-independent reification of caller stacks

Fresh-variable call cuts change the symbolic environment (`symEnvUpdate`). To
frame such cuts over an ARBITRARY outer caller stack — whose symbolic values
may mention the very variable ids a callee tree uses as fresh — the outer
stack is first *reified* under the entry environment: every initialized value
`v` becomes `.concrete (v.eval env)`. A reified stack denotes the same trusted
frames under every environment and mentions no variable (`SymStackClosed`). -/

/-- Reify a slot under `env`: an initialized value becomes `.concrete`. -/
def symSlotReify (env : SymEnv) : SymSlot → SymSlot
  | .dead => .dead
  | .uninit => .uninit
  | .init v => .init (.concrete (v.eval env))

theorem symSlotReify_eval (env e : SymEnv) :
    ∀ sl : SymSlot, (symSlotReify env sl).eval e = sl.eval env
  | .dead => rfl
  | .uninit => rfl
  | .init _ => rfl

theorem symSlotReify_varUnused (env : SymEnv) (v : Nat) :
    ∀ sl : SymSlot, symSlotVarUnused v (symSlotReify env sl) = true
  | .dead => rfl
  | .uninit => rfl
  | .init _ => rfl

theorem symSlotIsDead_reify (env : SymEnv) :
    ∀ sl : SymSlot, symSlotIsDead (symSlotReify env sl) = symSlotIsDead sl
  | .dead => rfl
  | .uninit => rfl
  | .init _ => rfl

/-- Reify a list of slots under `env`. -/
def symSlotsReify (env : SymEnv) (ls : List SymSlot) : List SymSlot :=
  List.map (symSlotReify env) ls

theorem symSlotsReify_eval (env e : SymEnv) :
    ∀ ls : List SymSlot, symSlotsEval e (symSlotsReify env ls) = symSlotsEval env ls
  | [] => rfl
  | sl :: rest => by
    show (symSlotReify env sl).eval e :: symSlotsEval e (symSlotsReify env rest) =
      sl.eval env :: symSlotsEval env rest
    rw [symSlotReify_eval, symSlotsReify_eval env e rest]

theorem symSlotsReify_varUnused (env : SymEnv) (v : Nat) :
    ∀ ls : List SymSlot, symSlotsVarUnused v (symSlotsReify env ls) = true
  | [] => rfl
  | sl :: rest => by
    show (symSlotVarUnused v (symSlotReify env sl) &&
      symSlotsVarUnused v (symSlotsReify env rest)) = true
    rw [symSlotReify_varUnused, symSlotsReify_varUnused env v rest]
    rfl

/-- Reify a saved caller frame under `env`. -/
def symSavedReify (env : SymEnv) (c : SymSaved) : SymSaved :=
  { callerBody := c.callerBody
    frame := { blockIdx := c.frame.blockIdx, stmtIdx := c.frame.stmtIdx
               locals := symSlotsReify env c.frame.locals }
    destination := c.destination
    returnTarget := c.returnTarget
    returnUnwind := c.returnUnwind }

theorem symSavedReify_eval (env e : SymEnv) (c : SymSaved) :
    (symSavedReify env c).eval e = c.eval env := by
  unfold SymSaved.eval SymFrame.eval symSavedReify
  dsimp only
  rw [symSlotsReify_eval]

theorem symSavedReify_varUnused (env : SymEnv) (v : Nat) (c : SymSaved) :
    symSavedVarUnused v (symSavedReify env c) = true :=
  symSlotsReify_varUnused env v c.frame.locals

/-- Reify a caller stack under `env`. -/
def symStackReify (env : SymEnv) (stk : List SymSaved) : List SymSaved :=
  List.map (symSavedReify env) stk

theorem symStackReify_eval (env e : SymEnv) :
    ∀ stk : List SymSaved, symStackEval e (symStackReify env stk) = symStackEval env stk
  | [] => rfl
  | c :: rest => by
    show (symSavedReify env c).eval e :: symStackEval e (symStackReify env rest) =
      c.eval env :: symStackEval env rest
    rw [symSavedReify_eval, symStackReify_eval env e rest]

theorem symStackReify_varUnused (env : SymEnv) (v : Nat) :
    ∀ stk : List SymSaved, symStackVarUnused v (symStackReify env stk) = true
  | [] => rfl
  | c :: rest => by
    show (symSavedVarUnused v (symSavedReify env c) &&
      symStackVarUnused v (symStackReify env rest)) = true
    rw [symSavedReify_varUnused, symStackReify_varUnused env v rest]
    rfl

/-- A caller stack mentioning no symbolic variable at all: its denotation is
the same under every environment, so it frames any fresh-variable binding. -/
def SymStackClosed (stk : List SymSaved) : Prop :=
  ∀ v : Nat, symStackVarUnused v stk = true

theorem symStackClosed_nil : SymStackClosed [] := fun _ => rfl

theorem symStackReify_closed (env : SymEnv) (stk : List SymSaved) :
    SymStackClosed (symStackReify env stk) :=
  fun v => symStackReify_varUnused env v stk

theorem symStackVarUnused_append (v : Nat) :
    ∀ (a b : List SymSaved), symStackVarUnused v a = true → symStackVarUnused v b = true →
      symStackVarUnused v (a ++ b) = true
  | [], _, _, hb => hb
  | c :: rest, b, ha, hb => by
    have ha' : (symSavedVarUnused v c && symStackVarUnused v rest) = true := ha
    show (symSavedVarUnused v c && symStackVarUnused v (rest ++ b)) = true
    rw [band_true_left ha', symStackVarUnused_append v rest b (band_true_right ha') hb]
    rfl

/-- A closed stack denotes the same trusted frames under every environment. -/
theorem symStackEval_closed {stk : List SymSaved} (h : SymStackClosed stk) (env : SymEnv)
    (v bits : Nat) : symStackEval (symEnvUpdate env v bits) stk = symStackEval env stk :=
  symStackEval_update_unused env v bits stk (h v)

theorem symStackEval_append (env : SymEnv) (a b : List SymSaved) :
    symStackEval env (a ++ b) = symStackEval env a ++ symStackEval env b :=
  List.map_append

/-- Mounting `p` on a reified stack denotes the same trusted machine state as
mounting it on the original stack, under the reification environment. -/
theorem symProgOnto_reify_state (base : Memory) (env : SymEnv) (below : List SymSaved)
    (p : SymProg) :
    (symProgOnto (symStackReify env below) p).toMachineStateOver base env =
      (symProgOnto below p).toMachineStateOver base env := by
  cases p with
  | mk f stk act =>
    unfold symProgOnto SymProg.toMachineStateOver SymProg.toMemoryOver
    dsimp only
    rw [symStackEval_append, symStackEval_append, symStackReify_eval]

private theorem get?_map_some {α β : Type} (f : α → β) :
    ∀ (ls : List α) (i : Nat) {a : α}, get? ls i = some a → get? (List.map f ls) i = some (f a)
  | [], _, _, h => nomatch h
  | x :: _, 0, a, h => by
    have h' : some x = some a := h
    cases h'
    rfl
  | _ :: tl, i + 1, _, h => get?_map_some f tl i h

private theorem listSet_reify_eval {env envR envF : SymEnv} {v ret : SymVal}
    (hVal : v.eval envF = ret.eval env) :
    ∀ (ls : List SymSlot) (idx : Nat),
      symSlotsEval envR ls = symSlotsEval env ls →
      symSlotsEval envF ((symSlotsReify envR ls).set idx (.init v)) =
        symSlotsEval env (ls.set idx (.init ret))
  | [], _, _ => rfl
  | _ :: tl, 0, hLocs => by
    unfold symSlotsEval at hLocs
    dsimp only [List.map] at hLocs
    injection hLocs with _ hTl
    show LocalSlot.init (v.eval envF) :: symSlotsEval envF (symSlotsReify envR tl) =
      LocalSlot.init (ret.eval env) :: List.map (SymSlot.eval env) tl
    rw [hVal, symSlotsReify_eval, ← hTl]
    rfl
  | x :: tl, i + 1, hLocs => by
    unfold symSlotsEval at hLocs
    dsimp only [List.map] at hLocs
    injection hLocs with hx hTl
    show (symSlotReify envR x).eval envF ::
        symSlotsEval envF ((symSlotsReify envR tl).set i (.init v)) =
      x.eval env :: symSlotsEval env (tl.set i (.init ret))
    rw [symSlotReify_eval, hx, listSet_reify_eval hVal tl i hTl]

private theorem set?_reify_eval {env envR envF : SymEnv} {v ret : SymVal}
    {ls : List SymSlot} {idx : Nat} {lsRet : List SymSlot}
    (h : set? ls idx (.init ret) = some lsRet)
    (hVal : v.eval envF = ret.eval env)
    (hLocs : symSlotsEval envR ls = symSlotsEval env ls) :
    ∃ lsV, set? (symSlotsReify envR ls) idx (.init v) = some lsV ∧
      symSlotsEval envF lsV = symSlotsEval env lsRet := by
  unfold set? at h ⊢
  cases (inferInstance : Decidable (idx < ls.length)) with
  | isFalse hNot =>
    rw [ite_of_false hNot] at h
    cases h
  | isTrue hLt =>
    rw [ite_of_true hLt] at h
    cases h
    have hLt' : idx < (symSlotsReify envR ls).length := by
      unfold symSlotsReify
      rw [List.length_map]
      exact hLt
    rw [ite_of_true hLt']
    exact ⟨_, rfl, listSet_reify_eval hVal ls idx hLocs⟩

/-- **Return into a reified caller**: whenever returning `ret` into `caller`
above `rest` succeeds (`cont`), returning ANY `v` with `v.eval envF = ret.eval env`
into the stack reified under `envR` (agreeing with `env` on `caller` and
`rest`) also succeeds (`contV`), and `contV` under ANY final environment
`envF` denotes the EXACT trusted `MachineState` of `cont` under `env`. -/
theorem symReturnInto_reify {base : Memory} {env envR envF : SymEnv} {v ret : SymVal}
    {caller : SymSaved} {rest : List SymSaved} {cont : SymProg}
    (hCont : symReturnInto ret caller rest = .step cont [])
    (hRet : v.eval envF = ret.eval env)
    (hLocs : symSlotsEval envR caller.frame.locals = symSlotsEval env caller.frame.locals)
    (hStack : symStackEval envR rest = symStackEval env rest) :
    ∃ contV,
      symReturnInto v (symSavedReify envR caller) (symStackReify envR rest) = .step contV [] ∧
      contV.toMachineStateOver base envF = cont.toMachineStateOver base env := by
  unfold symReturnInto at hCont
  unfold symReturnInto
  dsimp only [symSavedReify]
  cases hProj : caller.destination.projection with
  | cons _ _ => rw [hProj] at hCont; cases hCont
  | nil =>
    rw [hProj] at hCont
    dsimp only at hCont
    dsimp only
    cases hGet : symGet? caller.frame.locals caller.destination.local_ with
    | none => rw [hGet] at hCont; cases hCont
    | some sl =>
      rw [hGet] at hCont
      dsimp only at hCont
      have hGetR : symGet? (symSlotsReify envR caller.frame.locals) caller.destination.local_ =
          some (symSlotReify envR sl) := by
        rw [symGet?_eq] at hGet ⊢
        exact get?_map_some (symSlotReify envR) _ _ hGet
      rw [hGetR]
      dsimp only
      rw [symSlotIsDead_reify]
      cases hDead : symSlotIsDead sl with
      | true => rw [hDead] at hCont; cases hCont
      | false =>
        rw [hDead] at hCont
        dsimp only at hCont
        dsimp only
        rw [symSet?_eq] at hCont
        rw [symSet?_eq]
        cases hSet : set? caller.frame.locals caller.destination.local_ (.init ret) with
        | none => rw [hSet] at hCont; cases hCont
        | some lsRet =>
          rw [hSet] at hCont
          injection hCont with h1 _
          subst h1
          obtain ⟨lsV, hSetV, hEvalV⟩ := set?_reify_eval (v := v) hSet hRet hLocs
          rw [hSetV]
          refine ⟨_, rfl, ?_⟩
          unfold SymProg.toMachineStateOver SymFrame.eval SymProg.toMemoryOver
          dsimp only
          rw [hEvalV, symStackReify_eval, hStack]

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

/-- **Stack-parametric call-cut execution**: `SymCallExec` holds above ANY
outer caller frames `below` mounted beneath `entry` / `cont`. Used by
`SymTreeFramedHolds` to compose multi-level modular cuts inside branching
callees (`main → branching mid → leaf`). -/
def SymFramedCallExec (cfg : SymConfig) (base : Memory) (env env' : SymEnv)
    (entry cont : SymProg) (steps : Nat) : Prop :=
  ∀ below : List SymSaved,
    SymCallExec cfg base env env' (symProgOnto below entry) (symProgOnto below cont) steps

theorem SymFramedCallExec.to_callExec {cfg : SymConfig} {base : Memory} {env env' : SymEnv}
    {entry cont : SymProg} {steps : Nat}
    (h : SymFramedCallExec cfg base env env' entry cont steps) :
    SymCallExec cfg base env env' entry cont steps := by
  have h0 := h []
  rw [symProgOnto_nil, symProgOnto_nil] at h0
  exact h0

theorem SymFramedCallExec.mono {cfg : SymConfig} {base : Memory} {env env' : SymEnv}
    {entry cont : SymProg} {steps steps' : Nat} (hLe : steps ≤ steps')
    (h : SymFramedCallExec cfg base env env' entry cont steps) :
    SymFramedCallExec cfg base env env' entry cont steps' :=
  fun below => (h below).mono hLe

/-- A stack-generic `SymCalleeContract` directly supplies `SymFramedCallExec`
at any call site (including nested call sites inside another callee). -/
theorem SymCalleeContract.to_framedCallExec {cfg : SymConfig} {base : Memory}
    {calleeBody : CapturedMir} {args : List SymVal} {pre : List SymCond} {ret : SymVal}
    {steps : Nat} {env : SymEnv} {caller : SymSaved} {rest : List SymSaved}
    {entry cont : SymProg}
    (hContract : SymCalleeContract cfg base calleeBody args pre ret steps)
    (hEntry : entry = symCalleeEntry calleeBody args (caller :: rest))
    (hCont : symReturnInto ret caller rest = .step cont [])
    (hPre : condsHold env pre) :
    SymFramedCallExec cfg base env env entry cont steps := by
  intro below
  subst hEntry
  exact hContract env caller (rest ++ below) (symProgOnto below cont) hPre
    (symReturnInto_onto below hCont)

/-- **Relational stack-generic callee contract** (for branching or complex
callees abstracted by a fresh symbolic return variable): entering `calleeBody`
on `args` above ANY saved caller frame `caller` and stack `rest` under `pre`,
there exist concrete return bits `retBits` satisfying `relPost env retBits`
such that for ANY `freshId` unused in `caller` and `rest` (so updating `env` at
`freshId` preserves the caller's locals and stack), the real machine reaches
`cont` (with `caller`'s destination holding `.scalar (.var freshId retWidth)`)
under `symEnvUpdate env freshId retBits` within `steps` trusted steps. -/
def SymRelCalleeContract (cfg : SymConfig) (base : Memory) (calleeBody : CapturedMir)
    (args : List SymVal) (pre : List SymCond) (retWidth : Nat)
    (relPost : SymEnv → Nat → Prop) (steps : Nat) : Prop :=
  ∀ (env : SymEnv) (caller : SymSaved) (rest : List SymSaved) (freshId : Nat) (cont : SymProg),
    condsHold env pre →
    symSavedVarUnused freshId caller = true →
    symStackVarUnused freshId rest = true →
    symReturnInto (.scalar (.var freshId retWidth)) caller rest = .step cont [] →
    ∃ retBits : Nat, relPost env retBits ∧
      SymCallExec cfg base env (symEnvUpdate env freshId retBits)
        (symCalleeEntry calleeBody args (caller :: rest)) cont steps

theorem SymRelCalleeContract.mono {cfg : SymConfig} {base : Memory} {calleeBody : CapturedMir}
    {args : List SymVal} {pre : List SymCond} {retWidth : Nat}
    {relPost : SymEnv → Nat → Prop} {steps steps' : Nat} (hLe : steps ≤ steps')
    (h : SymRelCalleeContract cfg base calleeBody args pre retWidth relPost steps) :
    SymRelCalleeContract cfg base calleeBody args pre retWidth relPost steps' :=
  fun env caller rest freshId cont hPre hU1 hU2 hInto =>
    match h env caller rest freshId cont hPre hU1 hU2 hInto with
    | ⟨retBits, hPost, hExec⟩ => ⟨retBits, hPost, hExec.mono hLe⟩

/-- **Functional ⇒ relational contract**: a functional `SymCalleeContract`
returning a scalar `s` of width `retWidth` yields the relational contract
`retBits = (s.eval env).bits`, so the same callee can be cut by a fresh
symbolic return variable (keeping `s` out of the caller's symbolic state). -/
theorem SymCalleeContract.to_relContract {cfg : SymConfig} {base : Memory}
    {calleeBody : CapturedMir} {args : List SymVal} {pre : List SymCond} {s : SymScalar}
    {retWidth steps : Nat}
    (h : SymCalleeContract cfg base calleeBody args pre (.scalar s) steps)
    (hWidth : ∀ env : SymEnv, (s.eval env).sizeBytes = retWidth) :
    SymRelCalleeContract cfg base calleeBody args pre retWidth
      (fun env bits => bits = (s.eval env).bits) steps := by
  intro env caller rest freshId cont hPre hUnusedCaller hUnusedRest hCont
  have hRetEq : (SymVal.scalar s).eval env =
      (SymVal.scalar (.var freshId retWidth)).eval
        (symEnvUpdate env freshId (s.eval env).bits) := by
    show Value.scalar (s.eval env) =
      Value.scalar ⟨symEnvUpdate env freshId (s.eval env).bits freshId, retWidth⟩
    rw [symEnvUpdate_self]
    have hW := hWidth env
    revert hW
    generalize s.eval env = sc
    intro hW
    cases sc with
    | mk bits sz =>
      dsimp only at hW
      subst hW
      rfl
  obtain ⟨contS, hContS, hStateEq⟩ :=
    symReturnInto_eval_eq (base := base) hCont hRetEq
      (symSlotsEval_update_unused env freshId (s.eval env).bits caller.frame.locals
        hUnusedCaller).symm
      (symStackEval_update_unused env freshId (s.eval env).bits rest hUnusedRest).symm
  obtain ⟨j, hj, hSteps⟩ := h env caller rest contS hPre hContS
  exact ⟨(s.eval env).bits, rfl, j, hj, hStateEq ▸ hSteps⟩

/-- **Environment-indexed stack-generic callee contract**: generalizes
`SymCalleeContract` with an arbitrary semantic precondition
`semPre : SymEnv → Prop` (e.g. `env 0 < 256` or caller-known invariants not
expressible as syntactic `SymCond`s) and an environment-dependent step bound
`steps : SymEnv → Nat` (essential for looped callees whose trusted step budget
depends on a symbolic input `env i`). -/
def SymDepCalleeContract (cfg : SymConfig) (base : Memory) (calleeBody : CapturedMir)
    (args : List SymVal) (semPre : SymEnv → Prop) (ret : SymVal)
    (steps : SymEnv → Nat) : Prop :=
  ∀ (env : SymEnv) (caller : SymSaved) (rest : List SymSaved) (cont : SymProg),
    semPre env →
    symReturnInto ret caller rest = .step cont [] →
    SymCallExec cfg base env env (symCalleeEntry calleeBody args (caller :: rest)) cont
      (steps env)

theorem SymDepCalleeContract.mono {cfg : SymConfig} {base : Memory}
    {calleeBody : CapturedMir} {args : List SymVal} {semPre : SymEnv → Prop}
    {ret : SymVal} {steps steps' : SymEnv → Nat} (hLe : ∀ env, steps env ≤ steps' env)
    (h : SymDepCalleeContract cfg base calleeBody args semPre ret steps) :
    SymDepCalleeContract cfg base calleeBody args semPre ret steps' :=
  fun env caller rest cont hPre hInto => (h env caller rest cont hPre hInto).mono (hLe env)

theorem SymCalleeContract.to_depContract {cfg : SymConfig} {base : Memory}
    {calleeBody : CapturedMir} {args : List SymVal} {pre : List SymCond}
    {ret : SymVal} {steps : Nat}
    (h : SymCalleeContract cfg base calleeBody args pre ret steps) :
    SymDepCalleeContract cfg base calleeBody args (fun env => condsHold env pre) ret
      (fun _ => steps) :=
  h

theorem SymDepCalleeContract.to_framedCallExec {cfg : SymConfig} {base : Memory}
    {calleeBody : CapturedMir} {args : List SymVal} {semPre : SymEnv → Prop}
    {ret : SymVal} {steps : SymEnv → Nat} {env : SymEnv} {caller : SymSaved}
    {rest : List SymSaved} {entry cont : SymProg}
    (hContract : SymDepCalleeContract cfg base calleeBody args semPre ret steps)
    (hEntry : entry = symCalleeEntry calleeBody args (caller :: rest))
    (hCont : symReturnInto ret caller rest = .step cont [])
    (hPre : semPre env) :
    SymFramedCallExec cfg base env env entry cont (steps env) := by
  intro below
  subst hEntry
  exact hContract env caller (rest ++ below) (symProgOnto below cont) hPre
    (symReturnInto_onto below hCont)

/-- **Environment-indexed relational stack-generic callee contract**:
generalizes `SymRelCalleeContract` with an arbitrary semantic precondition
`semPre : SymEnv → Prop` and an environment-dependent step bound
`steps : SymEnv → Nat`. -/
def SymDepRelCalleeContract (cfg : SymConfig) (base : Memory) (calleeBody : CapturedMir)
    (args : List SymVal) (semPre : SymEnv → Prop) (retWidth : Nat)
    (relPost : SymEnv → Nat → Prop) (steps : SymEnv → Nat) : Prop :=
  ∀ (env : SymEnv) (caller : SymSaved) (rest : List SymSaved) (freshId : Nat)
    (cont : SymProg),
    semPre env →
    symSavedVarUnused freshId caller = true →
    symStackVarUnused freshId rest = true →
    symReturnInto (.scalar (.var freshId retWidth)) caller rest = .step cont [] →
    ∃ retBits : Nat, relPost env retBits ∧
      SymCallExec cfg base env (symEnvUpdate env freshId retBits)
        (symCalleeEntry calleeBody args (caller :: rest)) cont (steps env)

theorem SymDepRelCalleeContract.mono {cfg : SymConfig} {base : Memory}
    {calleeBody : CapturedMir} {args : List SymVal} {semPre : SymEnv → Prop}
    {retWidth : Nat} {relPost : SymEnv → Nat → Prop} {steps steps' : SymEnv → Nat}
    (hLe : ∀ env, steps env ≤ steps' env)
    (h : SymDepRelCalleeContract cfg base calleeBody args semPre retWidth relPost steps) :
    SymDepRelCalleeContract cfg base calleeBody args semPre retWidth relPost steps' :=
  fun env caller rest freshId cont hPre hU1 hU2 hInto =>
    match h env caller rest freshId cont hPre hU1 hU2 hInto with
    | ⟨retBits, hPost, hExec⟩ => ⟨retBits, hPost, hExec.mono (hLe env)⟩

theorem SymRelCalleeContract.to_depRelContract {cfg : SymConfig} {base : Memory}
    {calleeBody : CapturedMir} {args : List SymVal} {pre : List SymCond}
    {retWidth : Nat} {relPost : SymEnv → Nat → Prop} {steps : Nat}
    (h : SymRelCalleeContract cfg base calleeBody args pre retWidth relPost steps) :
    SymDepRelCalleeContract cfg base calleeBody args (fun env => condsHold env pre) retWidth
      relPost (fun _ => steps) :=
  h

theorem SymDepCalleeContract.to_depRelContract {cfg : SymConfig} {base : Memory}
    {calleeBody : CapturedMir} {args : List SymVal} {semPre : SymEnv → Prop}
    {s : SymScalar} {retWidth : Nat} {steps : SymEnv → Nat}
    (h : SymDepCalleeContract cfg base calleeBody args semPre (.scalar s) steps)
    (hWidth : ∀ env : SymEnv, semPre env → (s.eval env).sizeBytes = retWidth) :
    SymDepRelCalleeContract cfg base calleeBody args semPre retWidth
      (fun env bits => bits = (s.eval env).bits) steps := by
  intro env caller rest freshId cont hPre hUnusedCaller hUnusedRest hCont
  have hRetEq : (SymVal.scalar s).eval env =
      (SymVal.scalar (.var freshId retWidth)).eval
        (symEnvUpdate env freshId (s.eval env).bits) := by
    show Value.scalar (s.eval env) =
      Value.scalar ⟨symEnvUpdate env freshId (s.eval env).bits freshId, retWidth⟩
    rw [symEnvUpdate_self]
    have hW := hWidth env hPre
    revert hW
    generalize s.eval env = sc
    intro hW
    cases sc with
    | mk bits sz =>
      dsimp only at hW
      subst hW
      rfl
  obtain ⟨contS, hContS, hStateEq⟩ :=
    symReturnInto_eval_eq (base := base) hCont hRetEq
      (symSlotsEval_update_unused env freshId (s.eval env).bits caller.frame.locals
        hUnusedCaller).symm
      (symStackEval_update_unused env freshId (s.eval env).bits rest hUnusedRest).symm
  obtain ⟨j, hj, hSteps⟩ := h env caller rest contS hPre hContS
  exact ⟨(s.eval env).bits, rfl, j, hj, hStateEq ▸ hSteps⟩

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

/-- **Completeness of `symCallCutMatches`**: matching `DefPath`, arity, and
(when pinned) type arguments fitting within `cut.tyFuel` guarantees a match. -/
theorem symCallCutMatches_complete {cut : SymCallCut} {defPath : DefPath}
    {typeArgs : List RigidTy} {argc : Nat}
    (hCallee : cut.callee = defPath) (hArity : cut.arity = argc)
    (hTys : ∀ tys, cut.typeArgs = some tys →
      tys = typeArgs ∧ rigidTyListDepth tys ≤ cut.tyFuel) :
    symCallCutMatches cut defPath typeArgs argc = true := by
  unfold symCallCutMatches
  rw [hCallee, hArity]
  refine band_true_intro (stringBeq_refl defPath)
    (band_true_intro (natBeq_refl argc) ?_)
  cases hOpt : cut.typeArgs with
  | none => rfl
  | some tys =>
    obtain ⟨hEq, hDepth⟩ := hTys tys hOpt
    subst hEq
    exact rigidTyListBeqAt_refl_of_depth hDepth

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

/-- Emit a `.callCut` node for an accepted cut proposal without comparing
`hit.summary.steps` against caller `fuel` (caller `fuel` counts caller steps
only; total trusted steps are bounded by `fuel + tree.maxCutSteps`). This
prevents silent fallback into stepping the callee body and supports large or
symbolic callee step counts in `O(1)` caller fuel. -/
def symTreeCutStep (stop : SymProg → Bool)
    (ih : (List SymCond → List SymCond) → SymProg → SymPathTree)
    (acc : List SymCond → List SymCond) (cs : List SymCond) (q : SymProg) :
    Option SymCutHit → Option SymPathTree
  | none => none
  | some hit =>
    match forceSymProg hit.cont some with
    | none => none
    | some cont' =>
      some (.callCut
        { callee := hit.callee, args := hit.args, ret := hit.summary.ret
          pre := hit.summary.pre, steps := hit.summary.steps, entry := q, cont := cont' }
        (acc cs) (symTreeResume stop (ih (fun tl => tl)) cont'))

/-- Stage-A core (`@Nat.rec` on the caller-step budget `fuel`, zero
`._unsafe_rec`): builds the `SymPathTree` of `p` under the symbolic stepper
`step`, the cut oracle `cutAt`, and the checkpoint predicate `stop`.

* `fuel` counts caller symbolic steps along any path (`O(1)` per `.callCut`
  regardless of `info.steps`, which may be large or symbolic); total trusted
  steps are bounded by `fuel + tree.maxCutSteps` (`symTreeCore_sound`).
* `acc` is the difference list of the side conditions since the last node.
* Every successor, fork target, and cut continuation is forced
  (`forceSymProg`) in the discriminant of a `match`; no condition is ever
  simplified or decided.
* At `fuel = 0`, and at any successor, fork target, or call-cut continuation
  accepted by `stop`, the tree ends in an active continuation leaf `.cont`. -/
def symTreeCore (step : SymProg → SymStepRes)
    (cutAt : SymProg → SymProg → Option SymCutHit) (stop : SymProg → Bool) (fuel : Nat) :
    (List SymCond → List SymCond) → SymProg → SymPathTree :=
  @Nat.rec (fun _ => (List SymCond → List SymCond) → SymProg → SymPathTree)
    (fun acc p => .cont p (acc []))
    (fun _ ih acc p =>
      match step p with
      | .step q cs =>
        match forceSymProg q some with
        | none => .stuck (acc [])
        | some q' =>
          match symTreeCutStep stop ih acc cs q' (cutAt p q') with
          | some t => t
          | none =>
            match stop q' with
            | true => .cont q' (acc cs)
            | false =>
              match forceDiffAppend cs acc some with
              | some acc' => ih acc' q'
              | none => .stuck (acc [])
      | .ret v fin cs => .ret v fin (acc cs)
      | .branch alts cs =>
        .branch (symTreeAlts (symTreeResume stop (ih (fun tl => tl))) alts) (acc cs)
      | .stuck => .stuck (acc []))
    fuel

/-- Never stop at a checkpoint (run to return, fork leaves, or budget). -/
def symNoStop (_ : SymProg) : Bool := false

/-- Root block lookup of `symProgStep`. -/
def symRootLook (cfg : SymConfig) (idx : Nat) : Option BasicBlockData :=
  symGet? cfg.body.basicBlocks idx

/-- **Stage A with checkpoints**: the path tree of `p` within `fuel` caller
steps per path (`fuel + tree.maxCutSteps` trusted steps total), cutting calls
matched by `cuts`, ending paths at successors accepted by `stop` (loop headers,
cut points) with `.cont` leaves. Note: `stop` is checked on successors (not on
the initial state `p`), so starting at a loop header explores one iteration
until the loop returns to the header; wrap with `symTreeResume stop` if an
initial-state check is desired. -/
def symProgExecTreeUntil (cfg : SymConfig) (cuts : List SymCallCut) (stop : SymProg → Bool)
    (fuel : Nat) (p : SymProg) : SymPathTree :=
  symTreeCore (symProgStep cfg) (symCallCutOracle cfg (symRootLook cfg) cuts) stop fuel
    (fun tl => tl) p

/-- **Stage A**: the path tree of `p` within `fuel` caller steps per path,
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
    (symCallCutOracle cfg ctx.tree.lookup? cuts) stop fuel (fun tl => tl) p

/-- **Site-aware cut oracle**: the cut rules in force at a call may depend on
the call-site state `p` (the caller state BEFORE the `.call` step: frame,
program point, stack). This is how a relational cut picks a fresh symbolic
return variable per call site (distinct sites, or ids unused in `p`), so
several fresh-variable cuts can occur on one path. Soundness never depends on
the choice: every cut still carries its `SymCallExec` obligation. -/
def symCallCutOracleAt (cfg : SymConfig) (rootLook : Nat → Option BasicBlockData)
    (cutsAt : SymProg → List SymCallCut) (p q : SymProg) : Option SymCutHit :=
  symCallCutOracle cfg rootLook (cutsAt p) p q

/-- **Stage A with site-aware cuts and checkpoints** (`symProgExecTreeUntil`
is the special case of site-independent cuts, `symProgExecTreeAt_const`). -/
def symProgExecTreeAt (cfg : SymConfig) (cutsAt : SymProg → List SymCallCut)
    (stop : SymProg → Bool) (fuel : Nat) (p : SymProg) : SymPathTree :=
  symTreeCore (symProgStep cfg) (symCallCutOracleAt cfg (symRootLook cfg) cutsAt) stop fuel
    (fun tl => tl) p

/-- **Stage A with site-aware cuts through a dense `SymBlockCtx`** (combines
`O(log N)` root block lookup with per-site cut rules and checkpoints; proven
equal to `symProgExecTreeAt` by `symProgExecTreeAtWith_eq`). -/
def symProgExecTreeAtWith (cfg : SymConfig) (ctx : SymBlockCtx cfg.body)
    (cutsAt : SymProg → List SymCallCut) (stop : SymProg → Bool) (fuel : Nat) (p : SymProg) :
    SymPathTree :=
  symTreeCore (symProgStepWith cfg ctx.tree.lookup?)
    (symCallCutOracleAt cfg ctx.tree.lookup? cutsAt) stop fuel (fun tl => tl) p

theorem symProgExecTreeAt_const (cfg : SymConfig) (cuts : List SymCallCut)
    (stop : SymProg → Bool) (fuel : Nat) (p : SymProg) :
    symProgExecTreeAt cfg (fun _ => cuts) stop fuel p =
      symProgExecTreeUntil cfg cuts stop fuel p := rfl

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

theorem symTreeCutStep_none (stop : SymProg → Bool)
    (ih : (List SymCond → List SymCond) → SymProg → SymPathTree)
    (acc : List SymCond → List SymCond) (cs : List SymCond) (q : SymProg) :
    symTreeCutStep stop ih acc cs q none = none := rfl

theorem symTreeCutStep_some (stop : SymProg → Bool)
    (ih : (List SymCond → List SymCond) → SymProg → SymPathTree)
    (acc : List SymCond → List SymCond) (cs : List SymCond) (q : SymProg) (hit : SymCutHit) :
    symTreeCutStep stop ih acc cs q (some hit) =
      some (.callCut
        { callee := hit.callee, args := hit.args, ret := hit.summary.ret
          pre := hit.summary.pre, steps := hit.summary.steps, entry := q, cont := hit.cont }
        (acc cs) (symTreeResume stop (ih (fun tl => tl)) hit.cont)) := by
  show (match forceSymProg hit.cont some with
    | none => none
    | some cont' =>
      some (SymPathTree.callCut
        { callee := hit.callee, args := hit.args, ret := hit.summary.ret
          pre := hit.summary.pre, steps := hit.summary.steps, entry := q, cont := cont' }
        (acc cs) (symTreeResume stop (ih (fun tl => tl)) cont'))) = _
  rw [forceSymProg_eq hit.cont some]

theorem symTreeCore_zero (step : SymProg → SymStepRes)
    (cutAt : SymProg → SymProg → Option SymCutHit) (stop : SymProg → Bool)
    (acc : List SymCond → List SymCond) (p : SymProg) :
    symTreeCore step cutAt stop 0 acc p = .cont p (acc []) := rfl

/-- One productive step of `symTreeCore`, with forcing removed
(`forceSymProg_eq`, `forceDiffAppend_eq`). -/
theorem symTreeCore_succ (step : SymProg → SymStepRes)
    (cutAt : SymProg → SymProg → Option SymCutHit) (stop : SymProg → Bool) (n : Nat)
    (acc : List SymCond → List SymCond) (p : SymProg) :
    symTreeCore step cutAt stop (n + 1) acc p =
      match step p with
      | .step q cs =>
        match cutAt p q with
        | some hit =>
          .callCut
            { callee := hit.callee, args := hit.args, ret := hit.summary.ret
              pre := hit.summary.pre, steps := hit.summary.steps, entry := q, cont := hit.cont }
            (acc cs) (symTreeResume stop (symTreeCore step cutAt stop n (fun tl => tl)) hit.cont)
        | none =>
          match stop q with
          | true => .cont q (acc cs)
          | false => symTreeCore step cutAt stop n (fun tl => acc (cs ++ tl)) q
      | .ret v fin cs => .ret v fin (acc cs)
      | .branch alts cs =>
        .branch
          (symTreeAlts (symTreeResume stop (symTreeCore step cutAt stop n (fun tl => tl))) alts)
          (acc cs)
      | .stuck => .stuck (acc []) := by
  show (match step p with
    | .step q cs =>
      match forceSymProg q some with
      | none => SymPathTree.stuck (acc [])
      | some q' =>
        match symTreeCutStep stop (symTreeCore step cutAt stop n) acc cs q' (cutAt p q') with
        | some t => t
        | none =>
          match stop q' with
          | true => SymPathTree.cont q' (acc cs)
          | false =>
            match forceDiffAppend cs acc some with
            | some acc' => symTreeCore step cutAt stop n acc' q'
            | none => SymPathTree.stuck (acc [])
    | .ret v fin cs => SymPathTree.ret v fin (acc cs)
    | .branch alts cs =>
      SymPathTree.branch
        (symTreeAlts (symTreeResume stop (symTreeCore step cutAt stop n (fun tl => tl))) alts)
        (acc cs)
    | .stuck => SymPathTree.stuck (acc [])) = _
  cases step p with
  | step q cs =>
    dsimp only
    rw [forceSymProg_eq q some]
    dsimp only
    cases hCut : cutAt p q with
    | some hit =>
      rw [symTreeCutStep_some]
    | none =>
      rw [symTreeCutStep_none]
      dsimp only
      cases stop q with
      | true => rfl
      | false =>
        dsimp only
        rw [forceDiffAppend_eq cs acc some]
  | ret _ _ _ => rfl
  | branch _ _ => rfl
  | stuck => rfl

private theorem symTreeCore_congr {step₁ step₂ : SymProg → SymStepRes}
    {cut₁ cut₂ : SymProg → SymProg → Option SymCutHit} (stop : SymProg → Bool)
    (hStep : ∀ p, step₁ p = step₂ p) (hCut : ∀ p q, cut₁ p q = cut₂ p q) :
    ∀ (fuel : Nat) (acc : List SymCond → List SymCond) (p : SymProg),
      symTreeCore step₁ cut₁ stop fuel acc p = symTreeCore step₂ cut₂ stop fuel acc p
  | 0, _, _ => rfl
  | n + 1, acc, p => by
    rw [symTreeCore_succ, symTreeCore_succ, hStep p]
    cases step₂ p with
    | ret _ _ _ => rfl
    | stuck => rfl
    | step q cs =>
      dsimp only
      rw [hCut p q]
      cases cut₂ p q with
      | some hit =>
        dsimp only
        refine congrArg (SymPathTree.callCut _ _) ?_
        unfold symTreeResume
        cases stop hit.cont with
        | true => rfl
        | false => exact symTreeCore_congr stop hStep hCut n (fun tl => tl) hit.cont
      | none =>
        dsimp only
        cases stop q with
        | true => rfl
        | false => exact symTreeCore_congr stop hStep hCut n (fun tl => acc (cs ++ tl)) q
    | branch alts cs =>
      dsimp only
      rw [symTreeAlts_eq_foldr, symTreeAlts_eq_foldr]
      refine congrArg (fun a => SymPathTree.branch a (acc cs)) ?_
      induction alts with
      | nil => rfl
      | cons cq rest ih =>
        dsimp only [List.foldr]
        rw [ih]
        refine congrArg (fun t => (cq.1, t) :: _) ?_
        unfold symTreeResume
        cases stop cq.2 with
        | true => rfl
        | false => exact symTreeCore_congr stop hStep hCut n (fun tl => tl) cq.2

private theorem symCallSiteWith_blockCtx_eq (cfg : SymConfig) (ctx : SymBlockCtx cfg.body)
    (p : SymProg) :
    symCallSiteWith cfg ctx.tree.lookup? p = symCallSiteWith cfg (symRootLook cfg) p := by
  unfold symCallSiteWith symRootLook
  cases p.active with
  | some _ => rfl
  | none =>
    dsimp only
    rw [forceNatHead_eq, forceNatHead_eq]
    rw [symGet?_eq, (ctx.valid.2 p.frame.blockIdx).trans
      (sequenceGet?_eq_listGet? cfg.body.basicBlocks p.frame.blockIdx).symm]

private theorem symCallCutOracle_blockCtx_eq (cfg : SymConfig) (ctx : SymBlockCtx cfg.body)
    (cuts : List SymCallCut) (p q : SymProg) :
    symCallCutOracle cfg ctx.tree.lookup? cuts p q =
      symCallCutOracle cfg (symRootLook cfg) cuts p q := by
  unfold symCallCutOracle
  cases cuts with
  | nil => rfl
  | cons _ _ =>
    dsimp only
    cases q.stack with
    | nil => rfl
    | cons _ _ =>
      dsimp only
      cases Nat.beq (forceLength _) (forceLength p.stack) with
      | false => rfl
      | true =>
        dsimp only
        rw [symCallSiteWith_blockCtx_eq cfg ctx p]

/-- **Exact equivalence of dense `SymBlockCtx` and default Stage-A trees**:
a tree built via `symProgExecTreeWith` plugs directly into every
`symProgExecTree` / `symProgExecTree_entry_*` theorem. -/
theorem symProgExecTreeWith_eq (cfg : SymConfig) (ctx : SymBlockCtx cfg.body)
    (cuts : List SymCallCut) (stop : SymProg → Bool) (fuel : Nat) (p : SymProg) :
    symProgExecTreeWith cfg ctx cuts stop fuel p =
      symProgExecTreeUntil cfg cuts stop fuel p :=
  symTreeCore_congr stop (symProgStepWith_blockCtx_eq cfg ctx)
    (symCallCutOracle_blockCtx_eq cfg ctx cuts) fuel (fun tl => tl) p

/-- **Exact equivalence of dense `SymBlockCtx` and default site-aware trees**:
a tree built via `symProgExecTreeAtWith` plugs directly into every
`symProgExecTreeAt` theorem and entry bridge. -/
theorem symProgExecTreeAtWith_eq (cfg : SymConfig) (ctx : SymBlockCtx cfg.body)
    (cutsAt : SymProg → List SymCallCut) (stop : SymProg → Bool) (fuel : Nat) (p : SymProg) :
    symProgExecTreeAtWith cfg ctx cutsAt stop fuel p =
      symProgExecTreeAt cfg cutsAt stop fuel p :=
  symTreeCore_congr stop (symProgStepWith_blockCtx_eq cfg ctx)
    (fun p' q' => symCallCutOracle_blockCtx_eq cfg ctx (cutsAt p') p' q') fuel (fun tl => tl) p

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

/-- **Modular call-cut discharge from a callee contract** (matching
preconditions `info.pre`). If the node's entry state is the callee's entry
above the caller's saved frame and the node's continuation is the return of
the summarized value into that frame (both `rfl` on the trees Stage A builds),
the `SymCallExec` obligation follows from the callee's separately proved
stack-generic `SymCalleeContract` alone, without stepping the callee. -/
theorem SymTreeHolds.callCut_of_contract {cfg : SymConfig} {base : Memory}
    {post : MirOutcome → Prop} {Q : MachineState → Prop} {env : SymEnv}
    {info : SymCallCutInfo} {cs : List SymCond} {next : SymPathTree}
    {calleeBody : CapturedMir} {args : List SymVal}
    {caller : SymSaved} {rest : List SymSaved}
    (hContract : SymCalleeContract cfg base calleeBody args info.pre info.ret info.steps)
    (hEntry : info.entry = symCalleeEntry calleeBody args (caller :: rest))
    (hCont : symReturnInto info.ret caller rest = .step info.cont [])
    (hConds : condsHold env cs) (hPre : condsHold env info.pre)
    (hNext : SymTreeHolds cfg base post Q env next) :
    SymTreeHolds cfg base post Q env (.callCut info cs next) :=
  .callCut env hConds hPre
    (hEntry ▸ hContract env caller rest info.cont hPre hCont) hNext

/-- Variant of `callCut_of_contract` when the contract's preconditions `pre`
differ from `info.pre`. -/
theorem SymTreeHolds.callCut_of_contract_pre {cfg : SymConfig} {base : Memory}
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

/-- **Modular call-cut discharge from a relational callee contract with a fresh
symbolic return variable**: binds `freshId` (proved unused in `caller` and
`rest` by `rfl`) to the concrete return bits `retBits` witnessing
`relPost env retBits`, and discharges the continuation `next` under
`env' := symEnvUpdate env freshId retBits` with `relPost env retBits` as an
assumption! -/
theorem SymTreeHolds.callCut_of_relContract {cfg : SymConfig} {base : Memory}
    {post : MirOutcome → Prop} {Q : MachineState → Prop} {env : SymEnv}
    {info : SymCallCutInfo} {cs : List SymCond} {next : SymPathTree}
    {calleeBody : CapturedMir} {args : List SymVal} {pre : List SymCond}
    {freshId retWidth : Nat} {relPost : SymEnv → Nat → Prop}
    {caller : SymSaved} {rest : List SymSaved}
    (hContract : SymRelCalleeContract cfg base calleeBody args pre retWidth relPost info.steps)
    (hRet : info.ret = .scalar (.var freshId retWidth))
    (hEntry : info.entry = symCalleeEntry calleeBody args (caller :: rest))
    (hCont : symReturnInto info.ret caller rest = .step info.cont [])
    (hUnusedCaller : symSavedVarUnused freshId caller = true)
    (hUnusedRest : symStackVarUnused freshId rest = true)
    (hConds : condsHold env cs) (hPre : condsHold env info.pre)
    (hContractPre : condsHold env pre)
    (hNext : ∀ retBits : Nat, relPost env retBits →
      SymTreeHolds cfg base post Q (symEnvUpdate env freshId retBits) next) :
    SymTreeHolds cfg base post Q env (.callCut info cs next) :=
  match hContract env caller rest freshId info.cont hContractPre hUnusedCaller hUnusedRest
      (hRet ▸ hCont) with
  | ⟨retBits, hRel, hExec⟩ =>
    .callCut (symEnvUpdate env freshId retBits) hConds hPre (hEntry ▸ hExec) (hNext retBits hRel)

/-- Modular call-cut discharge from an environment-indexed `SymDepCalleeContract`
(e.g. a looped callee whose step bound `steps env` depends on a symbolic input
and whose semantic precondition `semPre env` exceeds syntactic `SymCond`s). -/
theorem SymTreeHolds.callCut_of_depContract {cfg : SymConfig} {base : Memory}
    {post : MirOutcome → Prop} {Q : MachineState → Prop} {env : SymEnv}
    {info : SymCallCutInfo} {cs : List SymCond} {next : SymPathTree}
    {calleeBody : CapturedMir} {args : List SymVal} {semPre : SymEnv → Prop}
    {steps : SymEnv → Nat} {caller : SymSaved} {rest : List SymSaved}
    (hContract : SymDepCalleeContract cfg base calleeBody args semPre info.ret steps)
    (hSteps : steps env ≤ info.steps)
    (hEntry : info.entry = symCalleeEntry calleeBody args (caller :: rest))
    (hCont : symReturnInto info.ret caller rest = .step info.cont [])
    (hConds : condsHold env cs) (hPre : condsHold env info.pre) (hSemPre : semPre env)
    (hNext : SymTreeHolds cfg base post Q env next) :
    SymTreeHolds cfg base post Q env (.callCut info cs next) :=
  .callCut env hConds hPre
    ((hEntry ▸ hContract env caller rest info.cont hSemPre hCont).mono hSteps) hNext

/-- Modular call-cut discharge from an environment-indexed relational
`SymDepRelCalleeContract` with a fresh symbolic return variable. -/
theorem SymTreeHolds.callCut_of_depRelContract {cfg : SymConfig} {base : Memory}
    {post : MirOutcome → Prop} {Q : MachineState → Prop} {env : SymEnv}
    {info : SymCallCutInfo} {cs : List SymCond} {next : SymPathTree}
    {calleeBody : CapturedMir} {args : List SymVal} {semPre : SymEnv → Prop}
    {freshId retWidth : Nat} {relPost : SymEnv → Nat → Prop} {steps : SymEnv → Nat}
    {caller : SymSaved} {rest : List SymSaved}
    (hContract : SymDepRelCalleeContract cfg base calleeBody args semPre retWidth relPost steps)
    (hSteps : steps env ≤ info.steps)
    (hRet : info.ret = .scalar (.var freshId retWidth))
    (hEntry : info.entry = symCalleeEntry calleeBody args (caller :: rest))
    (hCont : symReturnInto info.ret caller rest = .step info.cont [])
    (hUnusedCaller : symSavedVarUnused freshId caller = true)
    (hUnusedRest : symStackVarUnused freshId rest = true)
    (hConds : condsHold env cs) (hPre : condsHold env info.pre) (hSemPre : semPre env)
    (hNext : ∀ retBits : Nat, relPost env retBits →
      SymTreeHolds cfg base post Q (symEnvUpdate env freshId retBits) next) :
    SymTreeHolds cfg base post Q env (.callCut info cs next) :=
  match hContract env caller rest freshId info.cont hSemPre hUnusedCaller hUnusedRest
      (hRet ▸ hCont) with
  | ⟨retBits, hRel, hExec⟩ =>
    .callCut (symEnvUpdate env freshId retBits) hConds hPre ((hEntry ▸ hExec).mono hSteps)
      (hNext retBits hRel)

/-- **Stack-framed Stage-B obligation for callee trees** (deriving
`SymCalleeContract` and `SymRelCalleeContract` from branching callees that may
themselves contain nested `.callCut` nodes): the obligation of a callee tree
mounted above the outer caller stack `below`. Identical to `SymTreeHolds`,
except `.ret` checks `retPost env (v.eval env)` at the leaf's environment,
`.cont` is absent (callees must return), and inner `.callCut` nodes require
`SymCallExec` re-based onto `below` (`symProgOnto below`).

Like `SymTreeHolds`, an inner call cut may move to a new environment `env'`
(fresh-variable relational cuts, `SymTreeFramedHolds.callCut_of_relContract`):
contracts are derived for all *closed* `below` (`SymStackClosed`, obtained by
reifying the real outer stack), so inner fresh variables can never clash with
variables of the eventual callers. Stack-generic same-environment contracts
(`SymCalleeContract`, `SymFramedCallExec`) apply over any `below`. -/
inductive SymTreeFramedHolds (cfg : SymConfig) (base : Memory) (below : List SymSaved)
    (retPost : SymEnv → Value → Prop) : SymEnv → SymPathTree → Prop where
  | ret {env : SymEnv} {v : SymVal} {fin : SymProg} {cs : List SymCond}
      (hConds : condsHold env cs) (hRet : retPost env (v.eval env)) :
      SymTreeFramedHolds cfg base below retPost env (.ret v fin cs)
  | branch {env : SymEnv} {alts : List (SymCond × SymPathTree)} {cs : List SymCond}
      (hConds : condsHold env cs)
      (hAlts : ∀ c t, (c, t) ∈ alts → c.holds env →
        SymTreeFramedHolds cfg base below retPost env t) :
      SymTreeFramedHolds cfg base below retPost env (.branch alts cs)
  | callCut {env : SymEnv} {info : SymCallCutInfo} {cs : List SymCond} {next : SymPathTree}
      (env' : SymEnv) (hConds : condsHold env cs) (hPre : condsHold env info.pre)
      (hExec : SymCallExec cfg base env env' (symProgOnto below info.entry)
        (symProgOnto below info.cont) info.steps)
      (hNext : SymTreeFramedHolds cfg base below retPost env' next) :
      SymTreeFramedHolds cfg base below retPost env (.callCut info cs next)

theorem SymTreeFramedHolds.ret_inv {cfg : SymConfig} {base : Memory} {below : List SymSaved}
    {retPost : SymEnv → Value → Prop} {env : SymEnv} {v : SymVal} {fin : SymProg}
    {cs : List SymCond} (h : SymTreeFramedHolds cfg base below retPost env (.ret v fin cs)) :
    condsHold env cs ∧ retPost env (v.eval env) := by
  cases h with
  | ret h1 h2 => exact ⟨h1, h2⟩

theorem SymTreeFramedHolds.branch_inv {cfg : SymConfig} {base : Memory}
    {below : List SymSaved} {retPost : SymEnv → Value → Prop} {env : SymEnv}
    {alts : List (SymCond × SymPathTree)} {cs : List SymCond}
    (h : SymTreeFramedHolds cfg base below retPost env (.branch alts cs)) :
    condsHold env cs ∧
      ∀ c t, (c, t) ∈ alts → c.holds env → SymTreeFramedHolds cfg base below retPost env t := by
  cases h with
  | branch h1 h2 => exact ⟨h1, h2⟩

theorem SymTreeFramedHolds.callCut_inv {cfg : SymConfig} {base : Memory}
    {below : List SymSaved} {retPost : SymEnv → Value → Prop} {env : SymEnv}
    {info : SymCallCutInfo} {cs : List SymCond} {next : SymPathTree}
    (h : SymTreeFramedHolds cfg base below retPost env (.callCut info cs next)) :
    condsHold env cs ∧ condsHold env info.pre ∧
      ∃ env', SymCallExec cfg base env env' (symProgOnto below info.entry)
          (symProgOnto below info.cont) info.steps ∧
        SymTreeFramedHolds cfg base below retPost env' next := by
  cases h with
  | callCut env' h1 h2 h3 h4 => exact ⟨h1, h2, env', h3, h4⟩

theorem SymTreeFramedHolds.cont_inv {cfg : SymConfig} {base : Memory} {below : List SymSaved}
    {retPost : SymEnv → Value → Prop} {env : SymEnv} {p : SymProg} {cs : List SymCond}
    (h : SymTreeFramedHolds cfg base below retPost env (.cont p cs)) : False := by
  cases h

theorem SymTreeFramedHolds.stuck_inv {cfg : SymConfig} {base : Memory} {below : List SymSaved}
    {retPost : SymEnv → Value → Prop} {env : SymEnv} {cs : List SymCond}
    (h : SymTreeFramedHolds cfg base below retPost env (.stuck cs)) : False := by
  cases h

theorem SymTreeFramedHolds.of_false {cfg : SymConfig} {base : Memory} {below : List SymSaved}
    {retPost : SymEnv → Value → Prop} {env : SymEnv} (t : SymPathTree) (hFalse : False) :
    SymTreeFramedHolds cfg base below retPost env t :=
  False.elim hFalse

theorem SymTreeFramedHolds.of_certCut {Code : Type} {check : Code → Bool} {cert : Code}
    {cfg : SymConfig} {base : Memory} {below : List SymSaved}
    {retPost : SymEnv → Value → Prop} {env : SymEnv}
    (t : SymPathTree) (hRefute : check cert = true → False) (hCut : BoolCertCut check cert) :
    SymTreeFramedHolds cfg base below retPost env t :=
  False.elim (BoolCertCut.elim hRefute hCut)

/-- Leaf-only pruning from an unsatisfiable edge condition `c` in a callee tree. -/
theorem SymTreeFramedHolds.of_unsat {cfg : SymConfig} {base : Memory} {below : List SymSaved}
    {retPost : SymEnv → Value → Prop} {env : SymEnv} {c : SymCond} (t : SymPathTree)
    (hUnsat : c.holds env → False) (hEdge : c.holds env) :
    SymTreeFramedHolds cfg base below retPost env t :=
  False.elim (hUnsat hEdge)

/-- Weakening of the return postcondition. -/
theorem SymTreeFramedHolds.mono {cfg : SymConfig} {base : Memory} {below : List SymSaved}
    {retPost₁ retPost₂ : SymEnv → Value → Prop}
    (hPost : ∀ e val, retPost₁ e val → retPost₂ e val)
    {env : SymEnv} {t : SymPathTree} (h : SymTreeFramedHolds cfg base below retPost₁ env t) :
    SymTreeFramedHolds cfg base below retPost₂ env t := by
  induction h with
  | ret hc hp => exact .ret hc (hPost _ _ hp)
  | branch hc _ ih => exact .branch hc ih
  | callCut env' hc hpre hexec _ ih => exact .callCut env' hc hpre hexec ih

/-- Inner call cut from a stack-parametric `SymFramedCallExec` (any `below`). -/
theorem SymTreeFramedHolds.callCut_of_framed {cfg : SymConfig} {base : Memory}
    {below : List SymSaved} {retPost : SymEnv → Value → Prop} {env env' : SymEnv}
    {info : SymCallCutInfo} {cs : List SymCond} {next : SymPathTree}
    (hConds : condsHold env cs) (hPre : condsHold env info.pre)
    (hExec : SymFramedCallExec cfg base env env' info.entry info.cont info.steps)
    (hNext : SymTreeFramedHolds cfg base below retPost env' next) :
    SymTreeFramedHolds cfg base below retPost env (.callCut info cs next) :=
  .callCut env' hConds hPre (hExec below) hNext

/-- Inner call cut from a functional stack-generic `SymCalleeContract` (same
environment, any `below`). -/
theorem SymTreeFramedHolds.callCut_of_contract {cfg : SymConfig} {base : Memory}
    {below : List SymSaved} {retPost : SymEnv → Value → Prop} {env : SymEnv}
    {info : SymCallCutInfo}
    {cs : List SymCond} {next : SymPathTree} {calleeBody : CapturedMir} {args : List SymVal}
    {caller : SymSaved} {rest : List SymSaved}
    (hContract : SymCalleeContract cfg base calleeBody args info.pre info.ret info.steps)
    (hEntry : info.entry = symCalleeEntry calleeBody args (caller :: rest))
    (hCont : symReturnInto info.ret caller rest = .step info.cont [])
    (hConds : condsHold env cs) (hPre : condsHold env info.pre)
    (hNext : SymTreeFramedHolds cfg base below retPost env next) :
    SymTreeFramedHolds cfg base below retPost env (.callCut info cs next) :=
  .callCut env hConds hPre (hContract.to_framedCallExec hEntry hCont hPre below) hNext

/-- **Nested fresh-variable call cut inside a callee tree** (compositional
relational contracts): over a closed outer stack `below`, an inner call is
discharged from the inner callee's `SymRelCalleeContract`, binding `freshId`
(unused in the inner caller frame `caller` and stack `rest`, by `rfl`) to the
return bits `retBits` witnessing `relPost env retBits`; the rest of the callee
tree is discharged under `symEnvUpdate env freshId retBits`. -/
theorem SymTreeFramedHolds.callCut_of_relContract {cfg : SymConfig} {base : Memory}
    {below : List SymSaved} {retPost : SymEnv → Value → Prop} {env : SymEnv}
    {info : SymCallCutInfo} {cs : List SymCond} {next : SymPathTree}
    {calleeBody : CapturedMir} {args : List SymVal} {pre : List SymCond}
    {freshId retWidth : Nat} {relPost : SymEnv → Nat → Prop}
    {caller : SymSaved} {rest : List SymSaved}
    (hClosed : SymStackClosed below)
    (hContract : SymRelCalleeContract cfg base calleeBody args pre retWidth relPost info.steps)
    (hRet : info.ret = .scalar (.var freshId retWidth))
    (hEntry : info.entry = symCalleeEntry calleeBody args (caller :: rest))
    (hCont : symReturnInto info.ret caller rest = .step info.cont [])
    (hUnusedCaller : symSavedVarUnused freshId caller = true)
    (hUnusedRest : symStackVarUnused freshId rest = true)
    (hConds : condsHold env cs) (hPre : condsHold env info.pre)
    (hContractPre : condsHold env pre)
    (hNext : ∀ retBits : Nat, relPost env retBits →
      SymTreeFramedHolds cfg base below retPost (symEnvUpdate env freshId retBits) next) :
    SymTreeFramedHolds cfg base below retPost env (.callCut info cs next) :=
  match hContract env caller (rest ++ below) freshId (symProgOnto below info.cont) hContractPre
      hUnusedCaller (symStackVarUnused_append freshId rest below hUnusedRest (hClosed freshId))
      (symReturnInto_onto below (hRet ▸ hCont)) with
  | ⟨retBits, hRel, hExec⟩ =>
    .callCut (symEnvUpdate env freshId retBits) hConds hPre (hEntry ▸ hExec) (hNext retBits hRel)

/-- Inner call cut inside a callee tree from an environment-indexed
`SymDepCalleeContract`. -/
theorem SymTreeFramedHolds.callCut_of_depContract {cfg : SymConfig} {base : Memory}
    {below : List SymSaved} {retPost : SymEnv → Value → Prop} {env : SymEnv}
    {info : SymCallCutInfo} {cs : List SymCond} {next : SymPathTree}
    {calleeBody : CapturedMir} {args : List SymVal} {semPre : SymEnv → Prop}
    {steps : SymEnv → Nat} {caller : SymSaved} {rest : List SymSaved}
    (hContract : SymDepCalleeContract cfg base calleeBody args semPre info.ret steps)
    (hSteps : steps env ≤ info.steps)
    (hEntry : info.entry = symCalleeEntry calleeBody args (caller :: rest))
    (hCont : symReturnInto info.ret caller rest = .step info.cont [])
    (hConds : condsHold env cs) (hPre : condsHold env info.pre) (hSemPre : semPre env)
    (hNext : SymTreeFramedHolds cfg base below retPost env next) :
    SymTreeFramedHolds cfg base below retPost env (.callCut info cs next) :=
  .callCut env hConds hPre
    ((hContract.to_framedCallExec hEntry hCont hSemPre below).mono hSteps) hNext

/-- Nested fresh-variable call cut inside a callee tree from an
environment-indexed `SymDepRelCalleeContract`. -/
theorem SymTreeFramedHolds.callCut_of_depRelContract {cfg : SymConfig} {base : Memory}
    {below : List SymSaved} {retPost : SymEnv → Value → Prop} {env : SymEnv}
    {info : SymCallCutInfo} {cs : List SymCond} {next : SymPathTree}
    {calleeBody : CapturedMir} {args : List SymVal} {semPre : SymEnv → Prop}
    {freshId retWidth : Nat} {relPost : SymEnv → Nat → Prop} {steps : SymEnv → Nat}
    {caller : SymSaved} {rest : List SymSaved}
    (hClosed : SymStackClosed below)
    (hContract : SymDepRelCalleeContract cfg base calleeBody args semPre retWidth relPost steps)
    (hSteps : steps env ≤ info.steps)
    (hRet : info.ret = .scalar (.var freshId retWidth))
    (hEntry : info.entry = symCalleeEntry calleeBody args (caller :: rest))
    (hCont : symReturnInto info.ret caller rest = .step info.cont [])
    (hUnusedCaller : symSavedVarUnused freshId caller = true)
    (hUnusedRest : symStackVarUnused freshId rest = true)
    (hConds : condsHold env cs) (hPre : condsHold env info.pre) (hSemPre : semPre env)
    (hNext : ∀ retBits : Nat, relPost env retBits →
      SymTreeFramedHolds cfg base below retPost (symEnvUpdate env freshId retBits) next) :
    SymTreeFramedHolds cfg base below retPost env (.callCut info cs next) :=
  match hContract env caller (rest ++ below) freshId (symProgOnto below info.cont) hSemPre
      hUnusedCaller (symStackVarUnused_append freshId rest below hUnusedRest (hClosed freshId))
      (symReturnInto_onto below (hRet ▸ hCont)) with
  | ⟨retBits, hRel, hExec⟩ =>
    .callCut (symEnvUpdate env freshId retBits) hConds hPre (hEntry ▸ hExec.mono hSteps)
      (hNext retBits hRel)

/-- **Stack-framed Stage-B obligation with checkpoints** (for callees
containing loops, e.g. Episode 2's `LoopInvAndCallSummaryV2026`): identical to
`SymTreeFramedHolds`, except `.cont p cs` leaves are discharged by the
checkpoint predicate `Q` evaluated on `(symProgOnto below p).toMachineStateOver base env`. -/
inductive SymTreeFramedUntil (cfg : SymConfig) (base : Memory) (below : List SymSaved)
    (retPost : SymEnv → Value → Prop) (Q : MachineState → Prop) :
    SymEnv → SymPathTree → Prop where
  | ret {env : SymEnv} {v : SymVal} {fin : SymProg} {cs : List SymCond}
      (hConds : condsHold env cs) (hRet : retPost env (v.eval env)) :
      SymTreeFramedUntil cfg base below retPost Q env (.ret v fin cs)
  | cont {env : SymEnv} {p : SymProg} {cs : List SymCond}
      (hConds : condsHold env cs)
      (hQ : Q ((symProgOnto below p).toMachineStateOver base env)) :
      SymTreeFramedUntil cfg base below retPost Q env (.cont p cs)
  | branch {env : SymEnv} {alts : List (SymCond × SymPathTree)} {cs : List SymCond}
      (hConds : condsHold env cs)
      (hAlts : ∀ c t, (c, t) ∈ alts → c.holds env →
        SymTreeFramedUntil cfg base below retPost Q env t) :
      SymTreeFramedUntil cfg base below retPost Q env (.branch alts cs)
  | callCut {env : SymEnv} {info : SymCallCutInfo} {cs : List SymCond} {next : SymPathTree}
      (env' : SymEnv) (hConds : condsHold env cs) (hPre : condsHold env info.pre)
      (hExec : SymCallExec cfg base env env' (symProgOnto below info.entry)
        (symProgOnto below info.cont) info.steps)
      (hNext : SymTreeFramedUntil cfg base below retPost Q env' next) :
      SymTreeFramedUntil cfg base below retPost Q env (.callCut info cs next)

theorem SymTreeFramedUntil.ret_inv {cfg : SymConfig} {base : Memory} {below : List SymSaved}
    {retPost : SymEnv → Value → Prop} {Q : MachineState → Prop} {env : SymEnv} {v : SymVal}
    {fin : SymProg} {cs : List SymCond}
    (h : SymTreeFramedUntil cfg base below retPost Q env (.ret v fin cs)) :
    condsHold env cs ∧ retPost env (v.eval env) := by
  cases h with
  | ret h1 h2 => exact ⟨h1, h2⟩

theorem SymTreeFramedUntil.cont_inv {cfg : SymConfig} {base : Memory} {below : List SymSaved}
    {retPost : SymEnv → Value → Prop} {Q : MachineState → Prop} {env : SymEnv} {p : SymProg}
    {cs : List SymCond}
    (h : SymTreeFramedUntil cfg base below retPost Q env (.cont p cs)) :
    condsHold env cs ∧ Q ((symProgOnto below p).toMachineStateOver base env) := by
  cases h with
  | cont h1 h2 => exact ⟨h1, h2⟩

theorem SymTreeFramedUntil.branch_inv {cfg : SymConfig} {base : Memory} {below : List SymSaved}
    {retPost : SymEnv → Value → Prop} {Q : MachineState → Prop} {env : SymEnv}
    {alts : List (SymCond × SymPathTree)} {cs : List SymCond}
    (h : SymTreeFramedUntil cfg base below retPost Q env (.branch alts cs)) :
    condsHold env cs ∧
      ∀ c t, (c, t) ∈ alts → c.holds env → SymTreeFramedUntil cfg base below retPost Q env t := by
  cases h with
  | branch h1 h2 => exact ⟨h1, h2⟩

theorem SymTreeFramedUntil.callCut_inv {cfg : SymConfig} {base : Memory} {below : List SymSaved}
    {retPost : SymEnv → Value → Prop} {Q : MachineState → Prop} {env : SymEnv}
    {info : SymCallCutInfo} {cs : List SymCond} {next : SymPathTree}
    (h : SymTreeFramedUntil cfg base below retPost Q env (.callCut info cs next)) :
    condsHold env cs ∧ condsHold env info.pre ∧
      ∃ env', SymCallExec cfg base env env' (symProgOnto below info.entry)
          (symProgOnto below info.cont) info.steps ∧
        SymTreeFramedUntil cfg base below retPost Q env' next := by
  cases h with
  | callCut env' h1 h2 h3 h4 => exact ⟨h1, h2, env', h3, h4⟩

theorem SymTreeFramedUntil.stuck_inv {cfg : SymConfig} {base : Memory} {below : List SymSaved}
    {retPost : SymEnv → Value → Prop} {Q : MachineState → Prop} {env : SymEnv}
    {cs : List SymCond} (h : SymTreeFramedUntil cfg base below retPost Q env (.stuck cs)) :
    False := by
  cases h

theorem SymTreeFramedUntil.of_false {cfg : SymConfig} {base : Memory} {below : List SymSaved}
    {retPost : SymEnv → Value → Prop} {Q : MachineState → Prop} {env : SymEnv}
    (t : SymPathTree) (hFalse : False) :
    SymTreeFramedUntil cfg base below retPost Q env t :=
  False.elim hFalse

theorem SymTreeFramedUntil.of_certCut {Code : Type} {check : Code → Bool} {cert : Code}
    {cfg : SymConfig} {base : Memory} {below : List SymSaved}
    {retPost : SymEnv → Value → Prop} {Q : MachineState → Prop} {env : SymEnv}
    (t : SymPathTree) (hRefute : check cert = true → False) (hCut : BoolCertCut check cert) :
    SymTreeFramedUntil cfg base below retPost Q env t :=
  False.elim (BoolCertCut.elim hRefute hCut)

theorem SymTreeFramedUntil.of_unsat {cfg : SymConfig} {base : Memory} {below : List SymSaved}
    {retPost : SymEnv → Value → Prop} {Q : MachineState → Prop} {env : SymEnv} {c : SymCond}
    (t : SymPathTree) (hUnsat : c.holds env → False) (hEdge : c.holds env) :
    SymTreeFramedUntil cfg base below retPost Q env t :=
  False.elim (hUnsat hEdge)

theorem SymTreeFramedUntil.mono {cfg : SymConfig} {base : Memory} {below : List SymSaved}
    {retPost₁ retPost₂ : SymEnv → Value → Prop} {Q₁ Q₂ : MachineState → Prop}
    (hPost : ∀ e val, retPost₁ e val → retPost₂ e val) (hQ : ∀ s, Q₁ s → Q₂ s)
    {env : SymEnv} {t : SymPathTree}
    (h : SymTreeFramedUntil cfg base below retPost₁ Q₁ env t) :
    SymTreeFramedUntil cfg base below retPost₂ Q₂ env t := by
  induction h with
  | ret hc hp => exact .ret hc (hPost _ _ hp)
  | cont hc hq => exact .cont hc (hQ _ hq)
  | branch hc _ ih => exact .branch hc ih
  | callCut env' hc hpre hexec _ ih => exact .callCut env' hc hpre hexec ih

theorem SymTreeFramedUntil.of_framedHolds {cfg : SymConfig} {base : Memory}
    {below : List SymSaved} {retPost : SymEnv → Value → Prop} {Q : MachineState → Prop}
    {env : SymEnv} {t : SymPathTree} (h : SymTreeFramedHolds cfg base below retPost env t) :
    SymTreeFramedUntil cfg base below retPost Q env t := by
  induction h with
  | ret hc hp => exact .ret hc hp
  | branch hc _ ih => exact .branch hc ih
  | callCut env' hc hpre hexec _ ih => exact .callCut env' hc hpre hexec ih

theorem SymTreeFramedUntil.callCut_of_contract {cfg : SymConfig} {base : Memory}
    {below : List SymSaved} {retPost : SymEnv → Value → Prop} {Q : MachineState → Prop}
    {env : SymEnv} {info : SymCallCutInfo} {cs : List SymCond} {next : SymPathTree}
    {calleeBody : CapturedMir} {args : List SymVal} {caller : SymSaved} {rest : List SymSaved}
    (hContract : SymCalleeContract cfg base calleeBody args info.pre info.ret info.steps)
    (hEntry : info.entry = symCalleeEntry calleeBody args (caller :: rest))
    (hCont : symReturnInto info.ret caller rest = .step info.cont [])
    (hConds : condsHold env cs) (hPre : condsHold env info.pre)
    (hNext : SymTreeFramedUntil cfg base below retPost Q env next) :
    SymTreeFramedUntil cfg base below retPost Q env (.callCut info cs next) :=
  .callCut env hConds hPre (hContract.to_framedCallExec hEntry hCont hPre below) hNext

theorem SymTreeFramedUntil.callCut_of_relContract {cfg : SymConfig} {base : Memory}
    {below : List SymSaved} {retPost : SymEnv → Value → Prop} {Q : MachineState → Prop}
    {env : SymEnv} {info : SymCallCutInfo} {cs : List SymCond} {next : SymPathTree}
    {calleeBody : CapturedMir} {args : List SymVal} {pre : List SymCond}
    {freshId retWidth : Nat} {relPost : SymEnv → Nat → Prop}
    {caller : SymSaved} {rest : List SymSaved}
    (hClosed : SymStackClosed below)
    (hContract : SymRelCalleeContract cfg base calleeBody args pre retWidth relPost info.steps)
    (hRet : info.ret = .scalar (.var freshId retWidth))
    (hEntry : info.entry = symCalleeEntry calleeBody args (caller :: rest))
    (hCont : symReturnInto info.ret caller rest = .step info.cont [])
    (hUnusedCaller : symSavedVarUnused freshId caller = true)
    (hUnusedRest : symStackVarUnused freshId rest = true)
    (hConds : condsHold env cs) (hPre : condsHold env info.pre)
    (hContractPre : condsHold env pre)
    (hNext : ∀ retBits : Nat, relPost env retBits →
      SymTreeFramedUntil cfg base below retPost Q (symEnvUpdate env freshId retBits) next) :
    SymTreeFramedUntil cfg base below retPost Q env (.callCut info cs next) :=
  match hContract env caller (rest ++ below) freshId (symProgOnto below info.cont) hContractPre
      hUnusedCaller (symStackVarUnused_append freshId rest below hUnusedRest (hClosed freshId))
      (symReturnInto_onto below (hRet ▸ hCont)) with
  | ⟨retBits, hRel, hExec⟩ =>
    .callCut (symEnvUpdate env freshId retBits) hConds hPre (hEntry ▸ hExec) (hNext retBits hRel)

theorem SymTreeFramedUntil.callCut_of_depContract {cfg : SymConfig} {base : Memory}
    {below : List SymSaved} {retPost : SymEnv → Value → Prop} {Q : MachineState → Prop}
    {env : SymEnv} {info : SymCallCutInfo} {cs : List SymCond} {next : SymPathTree}
    {calleeBody : CapturedMir} {args : List SymVal} {semPre : SymEnv → Prop}
    {steps : SymEnv → Nat} {caller : SymSaved} {rest : List SymSaved}
    (hContract : SymDepCalleeContract cfg base calleeBody args semPre info.ret steps)
    (hSteps : steps env ≤ info.steps)
    (hEntry : info.entry = symCalleeEntry calleeBody args (caller :: rest))
    (hCont : symReturnInto info.ret caller rest = .step info.cont [])
    (hConds : condsHold env cs) (hPre : condsHold env info.pre) (hSemPre : semPre env)
    (hNext : SymTreeFramedUntil cfg base below retPost Q env next) :
    SymTreeFramedUntil cfg base below retPost Q env (.callCut info cs next) :=
  .callCut env hConds hPre
    ((hContract.to_framedCallExec hEntry hCont hSemPre below).mono hSteps) hNext

theorem SymTreeFramedUntil.callCut_of_depRelContract {cfg : SymConfig} {base : Memory}
    {below : List SymSaved} {retPost : SymEnv → Value → Prop} {Q : MachineState → Prop}
    {env : SymEnv} {info : SymCallCutInfo} {cs : List SymCond} {next : SymPathTree}
    {calleeBody : CapturedMir} {args : List SymVal} {semPre : SymEnv → Prop}
    {freshId retWidth : Nat} {relPost : SymEnv → Nat → Prop} {steps : SymEnv → Nat}
    {caller : SymSaved} {rest : List SymSaved}
    (hClosed : SymStackClosed below)
    (hContract : SymDepRelCalleeContract cfg base calleeBody args semPre retWidth relPost steps)
    (hSteps : steps env ≤ info.steps)
    (hRet : info.ret = .scalar (.var freshId retWidth))
    (hEntry : info.entry = symCalleeEntry calleeBody args (caller :: rest))
    (hCont : symReturnInto info.ret caller rest = .step info.cont [])
    (hUnusedCaller : symSavedVarUnused freshId caller = true)
    (hUnusedRest : symStackVarUnused freshId rest = true)
    (hConds : condsHold env cs) (hPre : condsHold env info.pre) (hSemPre : semPre env)
    (hNext : ∀ retBits : Nat, relPost env retBits →
      SymTreeFramedUntil cfg base below retPost Q (symEnvUpdate env freshId retBits) next) :
    SymTreeFramedUntil cfg base below retPost Q env (.callCut info cs next) :=
  match hContract env caller (rest ++ below) freshId (symProgOnto below info.cont) hSemPre
      hUnusedCaller (symStackVarUnused_append freshId rest below hUnusedRest (hClosed freshId))
      (symReturnInto_onto below (hRet ▸ hCont)) with
  | ⟨retBits, hRel, hExec⟩ =>
    .callCut (symEnvUpdate env freshId retBits) hConds hPre (hEntry ▸ hExec.mono hSteps)
      (hNext retBits hRel)

/-! ## Part VIII: Adequacy against the Trusted Machine -/

/-- Adequacy of `symTreeResume`: a checkpoint leaf is a checkpoint state;
otherwise defer to the adequacy of the resumed exploration. -/
theorem symTreeResume_sound {cfg : SymConfig} {base : Memory} {post : MirOutcome → Prop}
    {Q : MachineState → Prop} {stop : SymProg → Bool} {rec : SymProg → SymPathTree}
    {q : SymProg} {env : SymEnv} {m : Nat}
    (h : SymTreeHolds cfg base post Q env (symTreeResume stop rec q))
    (hRec : SymTreeHolds cfg base post Q env (rec q) →
      ReachesOrCutWithinV2026 cfg.body post Q (m + (rec q).maxCutSteps)
        (q.toMachineStateOver base env)) :
    ReachesOrCutWithinV2026 cfg.body post Q (m + (symTreeResume stop rec q).maxCutSteps)
      (q.toMachineStateOver base env) := by
  unfold symTreeResume at h ⊢
  cases hStop : stop q with
  | true =>
    rw [hStop] at h
    exact reachesOrCut_of_cut h.cont_inv.2 _
  | false =>
    rw [hStop] at h
    exact hRec h

/-- **Core adequacy of the two-stage executor.** If the Stage-B obligation
holds for the Stage-A tree `t` of `p` (any cut oracle `cutAt`, any checkpoint
predicate `stop`, caller step budget `fuel`), then the unmodified trusted
machine, started from `p.toMachineStateOver base env`, within
`fuel + t.maxCutSteps` real `v2026Step`s either returns normally satisfying
`post` or stands at a checkpoint state satisfying `Q`; and the side conditions
accumulated so far hold. Call cuts are sound for any oracle: the proof uses
only the real push step and the node's `SymCallExec` obligation. -/
theorem symTreeCore_sound {cfg : SymConfig} {base : Memory} (hMem : SymMemCompat cfg base)
    {step : SymProg → SymStepRes} (hStep : ∀ p, step p = symProgStep cfg p)
    (cutAt : SymProg → SymProg → Option SymCutHit) (stop : SymProg → Bool)
    {post : MirOutcome → Prop} {Q : MachineState → Prop} :
    ∀ (fuel : Nat) (acc : List SymCond → List SymCond) (pre : List SymCond)
      (p : SymProg) (env : SymEnv),
      (∀ tl, acc tl = pre ++ tl) →
      SymTreeHolds cfg base post Q env (symTreeCore step cutAt stop fuel acc p) →
      condsHold env pre ∧
        ReachesOrCutWithinV2026 cfg.body post Q
          (fuel + (symTreeCore step cutAt stop fuel acc p).maxCutSteps)
          (p.toMachineStateOver base env)
  | 0, acc, pre, p, env, hAcc, h => by
    rw [symTreeCore_zero] at h ⊢
    obtain ⟨hc, hq⟩ := h.cont_inv
    rw [hAcc []] at hc
    exact ⟨((condsHold_append env pre []).mp hc).1, hq⟩
  | n + 1, acc, pre, p, env, hAcc, h => by
    rw [symTreeCore_succ] at h ⊢
    cases hs : step p with
    | ret v fin cs =>
      rw [hs] at h
      dsimp only at h ⊢
      have hs' : symProgStep cfg p = .ret v fin cs := (hStep p).symm.trans hs
      obtain ⟨hc, hp⟩ := h.ret_inv
      rw [hAcc cs] at hc
      obtain ⟨hfin, _, _⟩ := symProgStep_ret_sound_over hMem hs' env
      subst hfin
      rw [SymPathTree.maxCutSteps_ret, Nat.add_zero]
      exact ⟨((condsHold_append env pre cs).mp hc).1,
        reachesOrCut_of_done (symProgStep_ret_v2026_sound_over hMem hs' env) hp n⟩
    | stuck =>
      rw [hs] at h
      exact False.elim h.stuck_inv
    | branch alts cs =>
      rw [hs] at h
      dsimp only at h ⊢
      have hs' : symProgStep cfg p = .branch alts cs := (hStep p).symm.trans hs
      obtain ⟨hc, hAlts⟩ := h.branch_inv
      rw [hAcc cs] at hc
      obtain ⟨c, q, hm, hh⟩ := symProgStep_branch_exhaustive hs' env
      have hMemAlt := symTreeAlts_mem
        (symTreeResume stop (symTreeCore step cutAt stop n (fun tl => tl))) hm
      have hSub := hAlts c _ hMemAlt hh
      have hR := symTreeResume_sound hSub (fun hT =>
        (symTreeCore_sound hMem hStep cutAt stop n (fun tl => tl) [] q env
          (fun _ => rfl) hT).2)
      have hCutLe :
          (symTreeResume stop (symTreeCore step cutAt stop n (fun tl => tl)) q).maxCutSteps ≤
            (SymPathTree.branch
              (symTreeAlts (symTreeResume stop (symTreeCore step cutAt stop n (fun tl => tl))) alts)
              (acc cs)).maxCutSteps :=
        SymPathTree.le_altsMaxCutSteps hMemAlt
      have hR' := ReachesOrCutWithinV2026.mono (Nat.add_le_add_left hCutLe n) hR
      rw [Nat.succ_add]
      exact ⟨((condsHold_append env pre cs).mp hc).1,
        reachesOrCut_of_step ((symProgStep_branch_sound_over hMem hs' env).2 c q hm hh) hR'⟩
    | step q cs =>
      rw [hs] at h
      dsimp only at h ⊢
      have hs' : symProgStep cfg p = .step q cs := (hStep p).symm.trans hs
      cases hCut : cutAt p q with
      | none =>
        rw [hCut] at h
        dsimp only at h ⊢
        cases hStop : stop q with
        | true =>
          rw [hStop] at h
          dsimp only at h ⊢
          obtain ⟨hc, hq⟩ := h.cont_inv
          rw [hAcc cs] at hc
          have hc' := (condsHold_append env pre cs).mp hc
          rw [SymPathTree.maxCutSteps_cont, Nat.add_zero]
          exact ⟨hc'.1, reachesOrCut_of_step
            (symProgStep_v2026_sound_over hMem hs' env hc'.2) (reachesOrCut_of_cut hq n)⟩
        | false =>
          rw [hStop] at h
          dsimp only at h ⊢
          obtain ⟨hc, hR⟩ :=
            symTreeCore_sound hMem hStep cutAt stop n (fun tl => acc (cs ++ tl)) (pre ++ cs)
              q env (fun tl => (hAcc (cs ++ tl)).trans (List.append_assoc pre cs tl).symm) h
          have hc' := (condsHold_append env pre cs).mp hc
          rw [Nat.succ_add]
          exact ⟨hc'.1, reachesOrCut_of_step
            (symProgStep_v2026_sound_over hMem hs' env hc'.2) hR⟩
      | some hit =>
        rw [hCut] at h
        dsimp only at h ⊢
        obtain ⟨hc, _, env', ⟨j, hj, hSteps⟩, hNext⟩ := h.callCut_inv
        rw [hAcc cs] at hc
        have hc' := (condsHold_append env pre cs).mp hc
        have hR := symTreeResume_sound hNext (fun hT =>
          (symTreeCore_sound hMem hStep cutAt stop n (fun tl => tl) [] hit.cont env'
            (fun _ => rfl) hT).2)
        have hBound :
            j + (n + (symTreeResume stop (symTreeCore step cutAt stop n (fun tl => tl))
              hit.cont).maxCutSteps) ≤
              n + (hit.summary.steps + (symTreeResume stop
                (symTreeCore step cutAt stop n (fun tl => tl)) hit.cont).maxCutSteps) := by
          have h1 := Nat.add_le_add_right hj
            (n + (symTreeResume stop (symTreeCore step cutAt stop n (fun tl => tl))
              hit.cont).maxCutSteps)
          rw [Nat.add_left_comm hit.summary.steps n] at h1
          exact h1
        rw [SymPathTree.maxCutSteps_callCut, Nat.succ_add]
        exact ⟨hc'.1, reachesOrCut_of_step
          (symProgStep_v2026_sound_over hMem hs' env hc'.2)
          (ReachesOrCutWithinV2026.mono hBound (reachesOrCut_of_stepsTo hSteps hR))⟩

private theorem symAltsOnto_mem (extra : List SymSaved) {c : SymCond} {q : SymProg} :
    ∀ {alts : List (SymCond × SymProg)},
      (c, q) ∈ alts → (c, symProgOnto extra q) ∈ symAltsOnto extra alts
  | [], h => nomatch h
  | (_, _) :: _, .head _ => .head _
  | _ :: _, .tail _ h => .tail _ (symAltsOnto_mem extra h)

/-- **Push-down call-stack framing for arbitrary branching + nested-cut callee
trees**: if a callee `p` (started on the empty stack) has its Stage-A tree
discharged by `SymTreeFramedHolds cfg base (caller :: rest) retPost env`, then
mounted above the saved caller frame `caller` and stack `rest` (whose
destination accepts returns), the unmodified trusted machine steps in
`j ≤ fuel + tree.maxCutSteps` steps to some `contV` produced by returning a
value `v` into `caller` above `rest`, under a final environment `envF` (which
differs from `env` only by the fresh variables bound at inner relational call
cuts) with `retPost envF (v.eval envF)`. -/
theorem symTreeCore_onto_return {cfg : SymConfig} {base : Memory} (hMem : SymMemCompat cfg base)
    (cutAt : SymProg → SymProg → Option SymCutHit) {retPost : SymEnv → Value → Prop}
    (caller : SymSaved) (rest : List SymSaved)
    (hRetOk : ∀ v : SymVal, ∃ contV, symReturnInto v caller rest = .step contV []) :
    ∀ (fuel : Nat) (acc : List SymCond → List SymCond) (pre : List SymCond)
      (p : SymProg) (env : SymEnv),
      (∀ tl, acc tl = pre ++ tl) →
      SymTreeFramedHolds cfg base (caller :: rest) retPost env
        (symTreeCore (symProgStep cfg) cutAt symNoStop fuel acc p) →
      condsHold env pre ∧
        ∃ (envF : SymEnv) (v : SymVal) (contV : SymProg) (j : Nat),
          j ≤ fuel + (symTreeCore (symProgStep cfg) cutAt symNoStop fuel acc p).maxCutSteps ∧
          retPost envF (v.eval envF) ∧
          symReturnInto v caller rest = .step contV [] ∧
          StepsToV2026 cfg.body j
            ((symProgOnto (caller :: rest) p).toMachineStateOver base env)
            (contV.toMachineStateOver base envF)
  | 0, acc, _, p, env, _, h => by
    rw [symTreeCore_zero] at h
    exact False.elim h.cont_inv
  | n + 1, acc, pre, p, env, hAcc, h => by
    rw [symTreeCore_succ] at h ⊢
    cases hs : symProgStep cfg p with
    | ret v fin cs =>
      rw [hs] at h
      dsimp only at h ⊢
      obtain ⟨hc, hRet⟩ := h.ret_inv
      rw [hAcc cs] at hc
      obtain ⟨contV, hInto⟩ := hRetOk v
      have hStepOnto : symProgStep cfg (symProgOnto (caller :: rest) p) = .step contV [] :=
        (symProgStep_onto_ret hs caller rest).trans hInto
      have hStep := symProgStep_v2026_sound_over hMem hStepOnto env trivial
      rw [SymPathTree.maxCutSteps_ret, Nat.add_zero]
      exact ⟨((condsHold_append env pre cs).mp hc).1,
        env, v, contV, 1, Nat.succ_le_succ (Nat.zero_le n), hRet, hInto,
        StepsToV2026.single hStep⟩
    | stuck =>
      rw [hs] at h
      exact False.elim h.stuck_inv
    | branch alts cs =>
      rw [hs] at h
      dsimp only at h ⊢
      obtain ⟨hc, hAlts⟩ := h.branch_inv
      rw [hAcc cs] at hc
      obtain ⟨c, q, hm, hh⟩ := symProgStep_branch_exhaustive hs env
      have hMemAlt := symTreeAlts_mem
        (symTreeResume symNoStop (symTreeCore (symProgStep cfg) cutAt symNoStop n (fun tl => tl)))
        hm
      have hSub := hAlts c _ hMemAlt hh
      have hSub' : SymTreeFramedHolds cfg base (caller :: rest) retPost env
          (symTreeCore (symProgStep cfg) cutAt symNoStop n (fun tl => tl) q) := hSub
      obtain ⟨_, envF, v, contV, j, hj, hRet, hInto, hSteps⟩ :=
        symTreeCore_onto_return hMem cutAt caller rest hRetOk n (fun tl => tl) [] q env
          (fun _ => rfl) hSub'
      have hBranchOnto : symProgStep cfg (symProgOnto (caller :: rest) p) =
          .branch (symAltsOnto (caller :: rest) alts) cs := by
        rw [symProgStep_onto, hs]
        rfl
      have hMemOnto : (c, symProgOnto (caller :: rest) q) ∈ symAltsOnto (caller :: rest) alts :=
        symAltsOnto_mem (caller :: rest) hm
      have hStep := (symProgStep_branch_sound_over hMem hBranchOnto env).2 c
        (symProgOnto (caller :: rest) q) hMemOnto hh
      have hCutLe :
          (symTreeCore (symProgStep cfg) cutAt symNoStop n (fun tl => tl) q).maxCutSteps ≤
            (SymPathTree.branch
              (symTreeAlts
                (symTreeResume symNoStop
                  (symTreeCore (symProgStep cfg) cutAt symNoStop n (fun tl => tl))) alts)
              (acc cs)).maxCutSteps :=
        SymPathTree.le_altsMaxCutSteps hMemAlt
      rw [Nat.succ_add]
      exact ⟨((condsHold_append env pre cs).mp hc).1,
        envF, v, contV, j + 1,
        Nat.succ_le_succ (Nat.le_trans hj (Nat.add_le_add_left hCutLe n)),
        hRet, hInto, StepsToV2026.step hStep hSteps⟩
    | step q cs =>
      rw [hs] at h
      dsimp only at h ⊢
      cases hCut : cutAt p q with
      | none =>
        rw [hCut] at h
        dsimp only [symNoStop] at h ⊢
        obtain ⟨hc, envF, v, contV, j, hj, hRet, hInto, hSteps⟩ :=
          symTreeCore_onto_return hMem cutAt caller rest hRetOk n (fun tl => acc (cs ++ tl))
            (pre ++ cs) q env
            (fun tl => (hAcc (cs ++ tl)).trans (List.append_assoc pre cs tl).symm) h
        have hc' := (condsHold_append env pre cs).mp hc
        have hStep := symProgStep_v2026_sound_over hMem
          (symProgStep_onto_step hs (caller :: rest)) env hc'.2
        rw [Nat.succ_add]
        exact ⟨hc'.1, envF, v, contV, j + 1, Nat.succ_le_succ hj, hRet, hInto,
          StepsToV2026.step hStep hSteps⟩
      | some hit =>
        rw [hCut] at h
        dsimp only at h ⊢
        obtain ⟨hc, _, env', ⟨j1, hj1, hSteps1⟩, hNext⟩ := h.callCut_inv
        rw [hAcc cs] at hc
        have hc' := (condsHold_append env pre cs).mp hc
        have hNext' : SymTreeFramedHolds cfg base (caller :: rest) retPost env'
            (symTreeCore (symProgStep cfg) cutAt symNoStop n (fun tl => tl) hit.cont) := hNext
        obtain ⟨_, envF, v, contV, j2, hj2, hRet, hInto, hSteps2⟩ :=
          symTreeCore_onto_return hMem cutAt caller rest hRetOk n (fun tl => tl) [] hit.cont env'
            (fun _ => rfl) hNext'
        have hStep := symProgStep_v2026_sound_over hMem
          (symProgStep_onto_step hs (caller :: rest)) env hc'.2
        have hStepsAll := StepsToV2026.step hStep (StepsToV2026.trans hSteps1 hSteps2)
        have hSum : j1 + j2 ≤ n + (hit.summary.steps +
            (symTreeCore (symProgStep cfg) cutAt symNoStop n (fun tl => tl)
              hit.cont).maxCutSteps) := by
          have h1 := Nat.add_le_add hj1 hj2
          rw [Nat.add_left_comm hit.summary.steps n] at h1
          exact h1
        rw [SymPathTree.maxCutSteps_callCut, Nat.succ_add]
        exact ⟨hc'.1, envF, v, contV, 1 + (j1 + j2), by
            rw [Nat.add_comm 1 (j1 + j2)]
            exact Nat.succ_le_succ hSum,
          hRet, hInto, by rw [Nat.add_comm 1 (j1 + j2)]; exact hStepsAll⟩

/-- A trusted machine state produced by returning some symbolic value `v`
satisfying `retPost envF (v.eval envF)` into `(caller, rest)` under some final
environment `envF`. -/
def SymReturnState (base : Memory) (caller : SymSaved) (rest : List SymSaved)
    (retPost : SymEnv → Value → Prop) (st : MachineState) : Prop :=
  ∃ (envF : SymEnv) (v : SymVal) (contV : SymProg),
    retPost envF (v.eval envF) ∧
    symReturnInto v caller rest = .step contV [] ∧
    st = contV.toMachineStateOver base envF

private theorem symTreeResume_onto_until {cfg : SymConfig} {base : Memory}
    {caller : SymSaved} {rest : List SymSaved} {retPost : SymEnv → Value → Prop}
    {Q : MachineState → Prop} {stop : SymProg → Bool} {rec : SymProg → SymPathTree}
    {q : SymProg} {env : SymEnv} {m : Nat}
    (h : SymTreeFramedUntil cfg base (caller :: rest) retPost Q env (symTreeResume stop rec q))
    (hRec : SymTreeFramedUntil cfg base (caller :: rest) retPost Q env (rec q) →
      BoundedReachV2026 cfg.body (SymReturnState base caller rest retPost) (m + (rec q).maxCutSteps)
        ((symProgOnto (caller :: rest) q).toMachineStateOver base env) ∨
      BoundedReachV2026 cfg.body Q (m + (rec q).maxCutSteps)
        ((symProgOnto (caller :: rest) q).toMachineStateOver base env)) :
    BoundedReachV2026 cfg.body (SymReturnState base caller rest retPost)
        (m + (symTreeResume stop rec q).maxCutSteps)
        ((symProgOnto (caller :: rest) q).toMachineStateOver base env) ∨
    BoundedReachV2026 cfg.body Q
        (m + (symTreeResume stop rec q).maxCutSteps)
        ((symProgOnto (caller :: rest) q).toMachineStateOver base env) := by
  unfold symTreeResume at h ⊢
  cases hStop : stop q with
  | true =>
    rw [hStop] at h
    exact Or.inr (BoundedReachV2026.refl _ h.cont_inv.2)
  | false =>
    rw [hStop] at h
    exact hRec h

/-- **Push-down call-stack framing for checkpointed / looped callee trees**:
generalizes `symTreeCore_onto_return` to arbitrary checkpoint predicates `stop`
and `Q`. A callee fragment mounted above `(caller :: rest)` either returns a
value satisfying `retPost` into `(caller :: rest)` OR reaches a checkpoint
satisfying `Q`, within `fuel + tree.maxCutSteps` trusted steps. -/
theorem symTreeCore_onto_until {cfg : SymConfig} {base : Memory} (hMem : SymMemCompat cfg base)
    (cutAt : SymProg → SymProg → Option SymCutHit) (stop : SymProg → Bool)
    {retPost : SymEnv → Value → Prop} {Q : MachineState → Prop}
    (caller : SymSaved) (rest : List SymSaved)
    (hRetOk : ∀ v : SymVal, ∃ contV, symReturnInto v caller rest = .step contV []) :
    ∀ (fuel : Nat) (acc : List SymCond → List SymCond) (pre : List SymCond)
      (p : SymProg) (env : SymEnv),
      (∀ tl, acc tl = pre ++ tl) →
      SymTreeFramedUntil cfg base (caller :: rest) retPost Q env
        (symTreeCore (symProgStep cfg) cutAt stop fuel acc p) →
      condsHold env pre ∧
        (BoundedReachV2026 cfg.body (SymReturnState base caller rest retPost)
            (fuel + (symTreeCore (symProgStep cfg) cutAt stop fuel acc p).maxCutSteps)
            ((symProgOnto (caller :: rest) p).toMachineStateOver base env) ∨
         BoundedReachV2026 cfg.body Q
            (fuel + (symTreeCore (symProgStep cfg) cutAt stop fuel acc p).maxCutSteps)
            ((symProgOnto (caller :: rest) p).toMachineStateOver base env))
  | 0, acc, pre, p, env, hAcc, h => by
    rw [symTreeCore_zero] at h ⊢
    obtain ⟨hc, hq⟩ := h.cont_inv
    rw [hAcc []] at hc
    exact ⟨((condsHold_append env pre []).mp hc).1, Or.inr (BoundedReachV2026.refl _ hq)⟩
  | n + 1, acc, pre, p, env, hAcc, h => by
    rw [symTreeCore_succ] at h ⊢
    cases hs : symProgStep cfg p with
    | ret v fin cs =>
      rw [hs] at h
      dsimp only at h ⊢
      obtain ⟨hc, hRet⟩ := h.ret_inv
      rw [hAcc cs] at hc
      obtain ⟨contV, hInto⟩ := hRetOk v
      have hStepOnto : symProgStep cfg (symProgOnto (caller :: rest) p) = .step contV [] :=
        (symProgStep_onto_ret hs caller rest).trans hInto
      have hStep := symProgStep_v2026_sound_over hMem hStepOnto env trivial
      rw [SymPathTree.maxCutSteps_ret, Nat.add_zero]
      exact ⟨((condsHold_append env pre cs).mp hc).1,
        Or.inl ⟨1, contV.toMachineStateOver base env, Nat.succ_le_succ (Nat.zero_le n),
          StepsToV2026.single hStep, env, v, contV, hRet, hInto, rfl⟩⟩
    | stuck =>
      rw [hs] at h
      exact False.elim h.stuck_inv
    | branch alts cs =>
      rw [hs] at h
      dsimp only at h ⊢
      obtain ⟨hc, hAlts⟩ := h.branch_inv
      rw [hAcc cs] at hc
      obtain ⟨c, q, hm, hh⟩ := symProgStep_branch_exhaustive hs env
      have hMemAlt := symTreeAlts_mem
        (symTreeResume stop (symTreeCore (symProgStep cfg) cutAt stop n (fun tl => tl))) hm
      have hSub := hAlts c _ hMemAlt hh
      have hRes := symTreeResume_onto_until hSub (fun hT =>
        (symTreeCore_onto_until hMem cutAt stop caller rest hRetOk n (fun tl => tl) [] q env
          (fun _ => rfl) hT).2)
      have hBranchOnto : symProgStep cfg (symProgOnto (caller :: rest) p) =
          .branch (symAltsOnto (caller :: rest) alts) cs := by
        rw [symProgStep_onto, hs]
        rfl
      have hMemOnto : (c, symProgOnto (caller :: rest) q) ∈ symAltsOnto (caller :: rest) alts :=
        symAltsOnto_mem (caller :: rest) hm
      have hStep := (symProgStep_branch_sound_over hMem hBranchOnto env).2 c
        (symProgOnto (caller :: rest) q) hMemOnto hh
      have hCutLe :
          (symTreeResume stop (symTreeCore (symProgStep cfg) cutAt stop n (fun tl => tl))
            q).maxCutSteps ≤
            (SymPathTree.branch
              (symTreeAlts
                (symTreeResume stop
                  (symTreeCore (symProgStep cfg) cutAt stop n (fun tl => tl))) alts)
              (acc cs)).maxCutSteps :=
        SymPathTree.le_altsMaxCutSteps hMemAlt
      rw [Nat.succ_add]
      refine ⟨((condsHold_append env pre cs).mp hc).1, ?_⟩
      cases hRes with
      | inl hRet =>
        exact Or.inl (BoundedReachV2026.step hStep
          (BoundedReachV2026.mono (Nat.add_le_add_left hCutLe n) hRet))
      | inr hCut =>
        exact Or.inr (BoundedReachV2026.step hStep
          (BoundedReachV2026.mono (Nat.add_le_add_left hCutLe n) hCut))
    | step q cs =>
      rw [hs] at h
      dsimp only at h ⊢
      cases hCut : cutAt p q with
      | none =>
        rw [hCut] at h
        dsimp only at h ⊢
        cases hStop : stop q with
        | true =>
          rw [hStop] at h
          dsimp only at h ⊢
          obtain ⟨hc, hq⟩ := h.cont_inv
          rw [hAcc cs] at hc
          have hc' := (condsHold_append env pre cs).mp hc
          have hStep := symProgStep_v2026_sound_over hMem
            (symProgStep_onto_step hs (caller :: rest)) env hc'.2
          rw [SymPathTree.maxCutSteps_cont, Nat.add_zero]
          exact ⟨hc'.1, Or.inr (BoundedReachV2026.step hStep (BoundedReachV2026.refl n hq))⟩
        | false =>
          rw [hStop] at h
          dsimp only at h ⊢
          obtain ⟨hc, hRes⟩ :=
            symTreeCore_onto_until hMem cutAt stop caller rest hRetOk n
              (fun tl => acc (cs ++ tl)) (pre ++ cs) q env
              (fun tl => (hAcc (cs ++ tl)).trans (List.append_assoc pre cs tl).symm) h
          have hc' := (condsHold_append env pre cs).mp hc
          have hStep := symProgStep_v2026_sound_over hMem
            (symProgStep_onto_step hs (caller :: rest)) env hc'.2
          rw [Nat.succ_add]
          refine ⟨hc'.1, ?_⟩
          cases hRes with
          | inl hRet => exact Or.inl (BoundedReachV2026.step hStep hRet)
          | inr hQ => exact Or.inr (BoundedReachV2026.step hStep hQ)
      | some hit =>
        rw [hCut] at h
        dsimp only at h ⊢
        obtain ⟨hc, _, env', ⟨j1, hj1, hSteps1⟩, hNext⟩ := h.callCut_inv
        rw [hAcc cs] at hc
        have hc' := (condsHold_append env pre cs).mp hc
        have hStep := symProgStep_v2026_sound_over hMem
          (symProgStep_onto_step hs (caller :: rest)) env hc'.2
        have hRes := symTreeResume_onto_until hNext (fun hT =>
          (symTreeCore_onto_until hMem cutAt stop caller rest hRetOk n (fun tl => tl) []
            hit.cont env' (fun _ => rfl) hT).2)
        have hBound :
            j1 + (n + (symTreeResume stop
                (symTreeCore (symProgStep cfg) cutAt stop n (fun tl => tl))
                hit.cont).maxCutSteps) ≤
              n + (hit.summary.steps + (symTreeResume stop
                (symTreeCore (symProgStep cfg) cutAt stop n (fun tl => tl))
                hit.cont).maxCutSteps) := by
          have h1 := Nat.add_le_add_right hj1
            (n + (symTreeResume stop
              (symTreeCore (symProgStep cfg) cutAt stop n (fun tl => tl)) hit.cont).maxCutSteps)
          rw [Nat.add_left_comm hit.summary.steps n] at h1
          exact h1
        rw [SymPathTree.maxCutSteps_callCut, Nat.succ_add]
        refine ⟨hc'.1, ?_⟩
        cases hRes with
        | inl hRet =>
          obtain ⟨j2, s2, hj2, hSteps2, hPost2⟩ := hRet
          exact Or.inl ⟨1 + (j1 + j2), s2, by
              rw [Nat.add_comm 1 (j1 + j2)]
              exact Nat.succ_le_succ (Nat.le_trans (Nat.add_le_add_left hj2 j1) hBound),
            by
              rw [Nat.add_comm 1 (j1 + j2)]
              exact StepsToV2026.step hStep (StepsToV2026.trans hSteps1 hSteps2),
            hPost2⟩
        | inr hQ =>
          obtain ⟨j2, s2, hj2, hSteps2, hQ2⟩ := hQ
          exact Or.inr ⟨1 + (j1 + j2), s2, by
              rw [Nat.add_comm 1 (j1 + j2)]
              exact Nat.succ_le_succ (Nat.le_trans (Nat.add_le_add_left hj2 j1) hBound),
            by
              rw [Nat.add_comm 1 (j1 + j2)]
              exact StepsToV2026.step hStep (StepsToV2026.trans hSteps1 hSteps2),
            hQ2⟩

/-- Checkpointed stack-framed adequacy for `symProgExecTreeUntil` (direct
wrapper around `symTreeCore_onto_until`). -/
theorem symProgExecTreeUntil_onto_until {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) {cuts : List SymCallCut} {stop : SymProg → Bool}
    {retPost : SymEnv → Value → Prop} {Q : MachineState → Prop}
    {caller : SymSaved} {rest : List SymSaved}
    (hRetOk : ∀ v : SymVal, ∃ contV, symReturnInto v caller rest = .step contV [])
    {fuel : Nat} {p : SymProg} {tree : SymPathTree} {env : SymEnv}
    (hTree : symProgExecTreeUntil cfg cuts stop fuel p = tree)
    (hHolds : SymTreeFramedUntil cfg base (caller :: rest) retPost Q env tree) :
    BoundedReachV2026 cfg.body (SymReturnState base caller rest retPost)
        (fuel + tree.maxCutSteps) ((symProgOnto (caller :: rest) p).toMachineStateOver base env) ∨
    BoundedReachV2026 cfg.body Q
        (fuel + tree.maxCutSteps)
        ((symProgOnto (caller :: rest) p).toMachineStateOver base env) := by
  subst hTree
  exact (symTreeCore_onto_until hMem (symCallCutOracle cfg (symRootLook cfg) cuts) stop
    caller rest hRetOk fuel (fun tl => tl) [] p env (fun _ => rfl) hHolds).2

/-- Checkpointed stack-framed adequacy for site-aware `symProgExecTreeAt`. -/
theorem symProgExecTreeAt_onto_until {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) {cutsAt : SymProg → List SymCallCut} {stop : SymProg → Bool}
    {retPost : SymEnv → Value → Prop} {Q : MachineState → Prop}
    {caller : SymSaved} {rest : List SymSaved}
    (hRetOk : ∀ v : SymVal, ∃ contV, symReturnInto v caller rest = .step contV [])
    {fuel : Nat} {p : SymProg} {tree : SymPathTree} {env : SymEnv}
    (hTree : symProgExecTreeAt cfg cutsAt stop fuel p = tree)
    (hHolds : SymTreeFramedUntil cfg base (caller :: rest) retPost Q env tree) :
    BoundedReachV2026 cfg.body (SymReturnState base caller rest retPost)
        (fuel + tree.maxCutSteps) ((symProgOnto (caller :: rest) p).toMachineStateOver base env) ∨
    BoundedReachV2026 cfg.body Q
        (fuel + tree.maxCutSteps)
        ((symProgOnto (caller :: rest) p).toMachineStateOver base env) := by
  subst hTree
  exact (symTreeCore_onto_until hMem (symCallCutOracleAt cfg (symRootLook cfg) cutsAt) stop
    caller rest hRetOk fuel (fun tl => tl) [] p env (fun _ => rfl) hHolds).2

private theorem boundedReach_loop_nat_cap_aux {body : CapturedMir}
    {Post : MachineState → Prop} (Inv : MachineState → Prop) (rank : MachineState → Nat)
    (bodyBound exitBound : Nat)
    (hStep : ∀ s, Inv s →
      BoundedReachV2026 body Post exitBound s ∨
      BoundedReachV2026 body (fun s' => Inv s' ∧ rank s' < rank s) bodyBound s) :
    ∀ (cap : Nat) (s : MachineState),
      Inv s → rank s ≤ cap →
      BoundedReachV2026 body Post (cap * bodyBound + exitBound) s
  | 0, s, hInv, hRank => by
    cases hStep s hInv with
    | inl hExit =>
      rw [Nat.zero_mul, Nat.zero_add]
      exact hExit
    | inr hNext =>
      obtain ⟨_, _, _, _, _, hLt⟩ := hNext
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hLt hRank))
  | cap + 1, s, hInv, hRank => by
    cases hStep s hInv with
    | inl hExit =>
      exact BoundedReachV2026.mono (Nat.le_add_left exitBound ((cap + 1) * bodyBound)) hExit
    | inr hNext =>
      have hJoin : BoundedReachV2026 body Post (bodyBound + (cap * bodyBound + exitBound)) s :=
        BoundedReachV2026.trans hNext (fun s' ⟨hInv', hLt⟩ =>
          boundedReach_loop_nat_cap_aux Inv rank bodyBound exitBound hStep cap s' hInv'
            (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hRank)))
      have hArith : bodyBound + (cap * bodyBound + exitBound) =
          (cap + 1) * bodyBound + exitBound := by
        rw [Nat.succ_mul, Nat.add_comm (cap * bodyBound) bodyBound, Nat.add_assoc]
      rw [hArith] at hJoin
      exact hJoin

/-- **State-predicate ranked loop rule (`BoundedReachV2026`)**: generalizes
`v2026_loop_nat_bounded` from `.done` exits to arbitrary target states `Post`
(in particular `SymReturnState` for looped callees returning onto a caller
stack). -/
theorem boundedReach_loop_nat_bounded {body : CapturedMir} {Post : MachineState → Prop}
    (Inv : MachineState → Prop) (rank : MachineState → Nat) (bodyBound exitBound : Nat)
    (hStep : ∀ s, Inv s →
      BoundedReachV2026 body Post exitBound s ∨
      BoundedReachV2026 body (fun s' => Inv s' ∧ rank s' < rank s) bodyBound s) :
    ∀ s : MachineState, Inv s →
      BoundedReachV2026 body Post (rank s * bodyBound + exitBound) s :=
  fun s hInv =>
    boundedReach_loop_nat_cap_aux Inv rank bodyBound exitBound hStep (rank s) s hInv
      (Nat.le_refl (rank s))

/-- Sum of the per-rank budgets `B 0 + … + B (r - 1)` (`@Nat.rec`). -/
def natSumBelow (B : Nat → Nat) (r : Nat) : Nat :=
  @Nat.rec (fun _ => Nat) 0 (fun k acc => acc + B k) r

theorem natSumBelow_zero (B : Nat → Nat) : natSumBelow B 0 = 0 := rfl

theorem natSumBelow_succ (B : Nat → Nat) (r : Nat) :
    natSumBelow B (r + 1) = natSumBelow B r + B r := rfl

theorem natSumBelow_mono (B : Nat → Nat) {a b : Nat} (h : a ≤ b) :
    natSumBelow B a ≤ natSumBelow B b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem natSumBelow_le {B₁ B₂ : Nat → Nat} :
    ∀ {r : Nat}, (∀ i, i < r → B₁ i ≤ B₂ i) → natSumBelow B₁ r ≤ natSumBelow B₂ r
  | 0, _ => Nat.le_refl 0
  | r + 1, h =>
    Nat.add_le_add
      (natSumBelow_le (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self r))))
      (h r (Nat.lt_succ_self r))

theorem natSumBelow_const (c : Nat) : ∀ r : Nat, natSumBelow (fun _ => c) r = r * c
  | 0 => (Nat.zero_mul c).symm
  | r + 1 => by
    rw [natSumBelow_succ, natSumBelow_const c r, Nat.succ_mul]

theorem natSumBelow_add (B₁ B₂ : Nat → Nat) :
    ∀ r : Nat, natSumBelow (fun k => B₁ k + B₂ k) r = natSumBelow B₁ r + natSumBelow B₂ r
  | 0 => rfl
  | r + 1 => by
    rw [natSumBelow_succ, natSumBelow_succ, natSumBelow_succ, natSumBelow_add B₁ B₂ r,
      Nat.add_assoc, Nat.add_left_comm (natSumBelow B₂ r) (B₁ r) (B₂ r), ← Nat.add_assoc]

/-- **Rank-indexed callee loop rule with EXPLICIT variable per-iteration
budgets (`BoundedReachV2026`)**: if every invariant state of rank `k` either
reaches `Post` or reaches an invariant state of strictly smaller rank within
`B k` steps (e.g. a looped callee whose loop body cuts another looped callee),
then every invariant state of rank `k` reaches `Post` within
`natSumBelow B (k + 1)` steps — keeping an explicit `steps : SymEnv → Nat`
bound for `SymDepCalleeContract` / `SymDepRelCalleeContract`. -/
theorem boundedReach_loop_nat_var {body : CapturedMir} {Post : MachineState → Prop}
    (Inv : Nat → MachineState → Prop) (B : Nat → Nat)
    (hStep : ∀ k s, Inv k s →
      BoundedReachV2026 body Post (B k) s ∨
      BoundedReachV2026 body (fun s' => ∃ k', k' < k ∧ Inv k' s') (B k) s) :
    ∀ k s, Inv k s → BoundedReachV2026 body Post (natSumBelow B (k + 1)) s := by
  have aux : ∀ (n k : Nat) (s : MachineState), k < n → Inv k s →
      BoundedReachV2026 body Post (natSumBelow B (k + 1)) s := by
    intro n
    induction n with
    | zero => exact fun _ _ hLt _ => False.elim (Nat.not_lt_zero _ hLt)
    | succ n ih =>
      intro k s hLt hInv
      rw [natSumBelow_succ, Nat.add_comm]
      cases hStep k s hInv with
      | inl hExit =>
        exact BoundedReachV2026.mono (Nat.le_add_right (B k) (natSumBelow B k)) hExit
      | inr hNext =>
        exact BoundedReachV2026.trans hNext (fun s' hs' =>
          match hs' with
          | ⟨k', hk', hInv'⟩ =>
            BoundedReachV2026.mono (natSumBelow_mono B hk')
              (ih k' s' (Nat.lt_of_lt_of_le hk' (Nat.le_of_lt_succ hLt)) hInv'))
  exact fun k s hInv => aux (k + 1) k s (Nat.lt_succ_self k) hInv

/-- Constructive accessibility of `<` on `Nat` (zero axioms). -/
theorem natLt_acc : ∀ n : Nat, Acc (fun a b : Nat => a < b) n
  | 0 => Acc.intro 0 (fun _ h => False.elim (Nat.not_lt_zero _ h))
  | n + 1 =>
    Acc.intro (n + 1) (fun _ h =>
      match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
      | Or.inl hEq => hEq ▸ natLt_acc n
      | Or.inr hLt => (natLt_acc n).inv hLt)

/-- Lexicographic order on `Nat × Nat` (for two-tier nested loops). -/
def Lex2Lt (p q : Nat × Nat) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

private theorem lex2Lt_acc_aux :
    ∀ (a : Nat), Acc (fun x y : Nat => x < y) a →
      ∀ (b : Nat), Acc (fun x y : Nat => x < y) b → Acc Lex2Lt (a, b) := by
  intro a ha
  refine @Acc.rec Nat (fun x y => x < y) (fun a _ => ∀ b, Acc (fun x y => x < y) b →
    Acc Lex2Lt (a, b)) (fun a _ ihA b hb => ?_) a ha
  refine @Acc.rec Nat (fun x y => x < y) (fun b _ => Acc Lex2Lt (a, b))
    (fun b _ ihB => Acc.intro (a, b) (fun p hLt => ?_)) b hb
  cases p with
  | mk pa pb =>
    cases hLt with
    | inl h1 => exact ihA pa h1 pb (natLt_acc pb)
    | inr h2 =>
      obtain ⟨hEq, hLt2⟩ := h2
      dsimp only at hEq hLt2
      subst hEq
      exact ihB pb hLt2

/-- Constructive accessibility of `Lex2Lt` on `Nat × Nat` (zero axioms). -/
theorem lex2Lt_acc (p : Nat × Nat) : Acc Lex2Lt p :=
  lex2Lt_acc_aux p.1 (natLt_acc p.1) p.2 (natLt_acc p.2)

/-- **General accessible-order callee loop rule (`BoundedReachV2026`)**:
constructive `@Acc.rec` loop rule for ANY relation `R : α → α → Prop` (e.g.
`Lex2Lt` nested loops, `CnfOrd`, or `Nat`) and variable per-iteration step
budgets (zero `Classical.choice`, zero `Quot.sound`). -/
theorem boundedReach_loop_acc {α : Type} {R : α → α → Prop} {body : CapturedMir}
    {Post : MachineState → Prop} (Inv : α → MachineState → Prop)
    (hStep : ∀ a s, Inv a s →
      (∃ B, BoundedReachV2026 body Post B s) ∨
      (∃ B, BoundedReachV2026 body (fun s' => ∃ a', R a' a ∧ Inv a' s') B s)) :
    ∀ (a : α), Acc R a → ∀ s, Inv a s → ∃ N : Nat, BoundedReachV2026 body Post N s := by
  intro a ha
  refine @Acc.rec α R (fun a _ => ∀ s, Inv a s → ∃ N, BoundedReachV2026 body Post N s)
    (fun a _ ih s hInv => ?_) a ha
  cases hStep a s hInv with
  | inl hExit => exact hExit
  | inr hNext =>
    obtain ⟨B, k, s', _, hSteps, a', hR, hInv'⟩ := hNext
    obtain ⟨N', k', s'', hk', hSteps', hPost'⟩ := ih a' hR s' hInv'
    exact ⟨k + N', k + k', s'', Nat.add_le_add_left hk' k,
      StepsToV2026.trans hSteps hSteps', hPost'⟩

private theorem set?_any_val {β : Type} {a b : β} {ls : List β} {idx : Nat} {ls' : List β}
    (h : set? ls idx a = some ls') : ∃ lsB, set? ls idx b = some lsB := by
  unfold set? at h ⊢
  cases (inferInstance : Decidable (idx < ls.length)) with
  | isFalse hNot =>
    rw [ite_of_false hNot] at h
    cases h
  | isTrue hLt =>
    rw [ite_of_true hLt]
    exact ⟨ls.set idx b, rfl⟩

/-- Whether `symReturnInto` succeeds depends only on `caller`'s destination
place and local slot state, not on the returned symbolic value. -/
theorem symReturnInto_any_val {ret : SymVal} {caller : SymSaved} {rest : List SymSaved}
    {cont : SymProg} (hCont : symReturnInto ret caller rest = .step cont []) (v : SymVal) :
    ∃ contV, symReturnInto v caller rest = .step contV [] := by
  unfold symReturnInto at hCont ⊢
  cases hProj : caller.destination.projection with
  | cons _ _ => rw [hProj] at hCont; cases hCont
  | nil =>
    rw [hProj] at hCont
    dsimp only at hCont ⊢
    cases hGet : symGet? caller.frame.locals caller.destination.local_ with
    | none => rw [hGet] at hCont; cases hCont
    | some sl =>
      rw [hGet] at hCont
      dsimp only at hCont ⊢
      cases hDead : symSlotIsDead sl with
      | true => rw [hDead] at hCont; cases hCont
      | false =>
        rw [hDead] at hCont
        dsimp only at hCont ⊢
        rw [symSet?_eq] at hCont ⊢
        cases hSet : set? caller.frame.locals caller.destination.local_ (.init ret) with
        | none => rw [hSet] at hCont; cases hCont
        | some lsRet =>
          obtain ⟨lsV, hV⟩ := set?_any_val (b := .init v) hSet
          rw [hV]
          exact ⟨_, rfl⟩

private theorem stepsTo_cast {body : CapturedMir} {j : Nat} {a a' b b' : MachineState}
    (ha : a = a') (hb : b = b') (h : StepsToV2026 body j a b) : StepsToV2026 body j a' b' :=
  ha ▸ hb ▸ h

/-- **Modular functional callee contract from a branching + nested-cut callee
tree**: proves a stack-generic `SymCalleeContract` for ANY callee whose
empty-stack Stage-A tree (`symProgExecTree cfg cuts fuel (symCalleeEntry ...)`)
holds under `SymTreeFramedHolds` over every closed outer stack `below`, with
every feasible `.ret` leaf denoting `ret.eval env` (`env` the entry
environment; leaves beneath inner fresh-variable cuts are checked under their
own extended environment). The real outer stack is reified under `env`
(`symStackReify`), so inner fresh variables cannot clash with the callers'. -/
theorem symCalleeContract_of_treeCore {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) (cutAt : SymProg → SymProg → Option SymCutHit)
    {calleeBody : CapturedMir} {args : List SymVal} {pre : List SymCond} {ret : SymVal}
    {fuel : Nat} {calleeTree : SymPathTree}
    (hTree : symTreeCore (symProgStep cfg) cutAt symNoStop fuel (fun tl => tl)
      (symCalleeEntry calleeBody args []) = calleeTree)
    (hHolds : ∀ (env : SymEnv) (below : List SymSaved), SymStackClosed below →
      condsHold env pre →
      SymTreeFramedHolds cfg base below (fun _ val => val = ret.eval env) env calleeTree) :
    SymCalleeContract cfg base calleeBody args pre ret (fuel + calleeTree.maxCutSteps) := by
  intro env caller rest cont hPre hCont
  subst hTree
  obtain ⟨cont0, hCont0, _⟩ :=
    symReturnInto_reify (base := base) (env := env) (envR := env) (envF := env) (v := ret)
      hCont rfl rfl rfl
  obtain ⟨_, envF, v, contV, j, hj, hValEq, hIntoV, hSteps⟩ :=
    symTreeCore_onto_return hMem cutAt
      (symSavedReify env caller) (symStackReify env rest) (symReturnInto_any_val hCont0)
      fuel (fun tl => tl) [] (symCalleeEntry calleeBody args []) env
      (fun _ => rfl) (hHolds env _ (symStackReify_closed env (caller :: rest)) hPre)
  obtain ⟨contV', hIntoV', hStateEq⟩ :=
    symReturnInto_reify (base := base) (envR := env) (envF := envF) hCont hValEq rfl rfl
  have hEq : contV = contV' := by
    have hStepEq := hIntoV.symm.trans hIntoV'
    injection hStepEq with h1 _
  subst hEq
  exact ⟨j, hj, stepsTo_cast
    (symProgOnto_reify_state base env (caller :: rest) (symCalleeEntry calleeBody args []))
    hStateEq hSteps⟩

/-- `symCalleeContract_of_treeCore` for the default cut oracle of
`symProgExecTree cfg cuts`. -/
theorem symCalleeContract_of_tree {cfg : SymConfig} {base : Memory} (hMem : SymMemCompat cfg base)
    {calleeBody : CapturedMir} {args : List SymVal} {pre : List SymCond} {ret : SymVal}
    {cuts : List SymCallCut} {fuel : Nat} {calleeTree : SymPathTree}
    (hTree : symProgExecTree cfg cuts fuel (symCalleeEntry calleeBody args []) = calleeTree)
    (hHolds : ∀ (env : SymEnv) (below : List SymSaved), SymStackClosed below →
      condsHold env pre →
      SymTreeFramedHolds cfg base below (fun _ val => val = ret.eval env) env calleeTree) :
    SymCalleeContract cfg base calleeBody args pre ret (fuel + calleeTree.maxCutSteps) :=
  symCalleeContract_of_treeCore hMem (symCallCutOracle cfg (symRootLook cfg) cuts) hTree hHolds

/-- **Modular relational callee contract from a branching + nested-cut callee
tree**: proves a stack-generic `SymRelCalleeContract` (usable at caller sites
with a fresh symbolic return variable via `SymTreeHolds.callCut_of_relContract`,
and at nested call sites inside other callee trees via
`SymTreeFramedHolds.callCut_of_relContract`) for ANY callee whose empty-stack
Stage-A tree, over every closed outer stack `below`, returns a `retWidth`-byte
scalar satisfying `relPost env sc.bits` on every feasible leaf (`env` the
entry environment). -/
theorem symRelCalleeContract_of_treeCore {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) (cutAt : SymProg → SymProg → Option SymCutHit)
    {calleeBody : CapturedMir} {args : List SymVal}
    {pre : List SymCond} {retWidth : Nat} {relPost : SymEnv → Nat → Prop}
    {fuel : Nat} {calleeTree : SymPathTree}
    (hTree : symTreeCore (symProgStep cfg) cutAt symNoStop fuel (fun tl => tl)
      (symCalleeEntry calleeBody args []) = calleeTree)
    (hHolds : ∀ (env : SymEnv) (below : List SymSaved), SymStackClosed below →
      condsHold env pre →
      SymTreeFramedHolds cfg base below
        (fun _ val => ∃ sc : ScalarInt, val = .scalar sc ∧ sc.sizeBytes = retWidth ∧
          relPost env sc.bits)
        env calleeTree) :
    SymRelCalleeContract cfg base calleeBody args pre retWidth relPost
      (fuel + calleeTree.maxCutSteps) := by
  intro env caller rest freshId cont hPre hUnusedCaller hUnusedRest hCont
  subst hTree
  obtain ⟨cont0, hCont0, _⟩ :=
    symReturnInto_reify (base := base) (env := env) (envR := env) (envF := env)
      (v := .scalar (.var freshId retWidth)) hCont rfl rfl rfl
  obtain ⟨_, envF, v, contV, j, hj, ⟨sc, hVal, hWidth, hRel⟩, hIntoV, hSteps⟩ :=
    symTreeCore_onto_return hMem cutAt
      (symSavedReify env caller) (symStackReify env rest) (symReturnInto_any_val hCont0)
      fuel (fun tl => tl) [] (symCalleeEntry calleeBody args []) env
      (fun _ => rfl) (hHolds env _ (symStackReify_closed env (caller :: rest)) hPre)
  have hRetEq : v.eval envF =
      (SymVal.scalar (.var freshId retWidth)).eval (symEnvUpdate env freshId sc.bits) := by
    rw [hVal]
    show Value.scalar sc = Value.scalar ⟨symEnvUpdate env freshId sc.bits freshId, retWidth⟩
    rw [symEnvUpdate_self]
    cases sc with
    | mk bits sz =>
      dsimp only at hWidth
      subst hWidth
      rfl
  have hLocs : symSlotsEval env caller.frame.locals =
      symSlotsEval (symEnvUpdate env freshId sc.bits) caller.frame.locals :=
    (symSlotsEval_update_unused env freshId sc.bits caller.frame.locals hUnusedCaller).symm
  have hStack : symStackEval env rest =
      symStackEval (symEnvUpdate env freshId sc.bits) rest :=
    (symStackEval_update_unused env freshId sc.bits rest hUnusedRest).symm
  obtain ⟨contV', hIntoV', hStateEq⟩ :=
    symReturnInto_reify (base := base) (envR := env) (envF := envF) hCont hRetEq hLocs hStack
  have hEq : contV = contV' := by
    have hStepEq := hIntoV.symm.trans hIntoV'
    injection hStepEq with h1 _
  subst hEq
  exact ⟨sc.bits, hRel, j, hj, stepsTo_cast
    (symProgOnto_reify_state base env (caller :: rest) (symCalleeEntry calleeBody args []))
    hStateEq hSteps⟩

/-- `symRelCalleeContract_of_treeCore` for the default cut oracle of
`symProgExecTree cfg cuts`. -/
theorem symRelCalleeContract_of_tree {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) {calleeBody : CapturedMir} {args : List SymVal}
    {pre : List SymCond} {retWidth : Nat} {relPost : SymEnv → Nat → Prop}
    {cuts : List SymCallCut} {fuel : Nat} {calleeTree : SymPathTree}
    (hTree : symProgExecTree cfg cuts fuel (symCalleeEntry calleeBody args []) = calleeTree)
    (hHolds : ∀ (env : SymEnv) (below : List SymSaved), SymStackClosed below →
      condsHold env pre →
      SymTreeFramedHolds cfg base below
        (fun _ val => ∃ sc : ScalarInt, val = .scalar sc ∧ sc.sizeBytes = retWidth ∧
          relPost env sc.bits)
        env calleeTree) :
    SymRelCalleeContract cfg base calleeBody args pre retWidth relPost
      (fuel + calleeTree.maxCutSteps) :=
  symRelCalleeContract_of_treeCore hMem (symCallCutOracle cfg (symRootLook cfg) cuts) hTree
    hHolds

/-- **Environment-indexed functional callee contract from bounded return
reachability** (handles looped / multi-stage callees proven via
`symTreeCore_onto_until` + `boundedReach_loop_nat_bounded`): if over every
closed reified outer stack `callerR :: restR` (whose destination accepts
returns) the callee reaches `SymReturnState` returning `ret.eval env` within
`steps env` steps, then `SymDepCalleeContract` holds above EVERY caller stack. -/
theorem symDepCalleeContract_of_returnReach {cfg : SymConfig} {base : Memory}
    {calleeBody : CapturedMir} {args : List SymVal} {semPre : SymEnv → Prop}
    {ret : SymVal} {steps : SymEnv → Nat}
    (hReach : ∀ (env : SymEnv) (callerR : SymSaved) (restR : List SymSaved),
      SymStackClosed (callerR :: restR) →
      (∀ v : SymVal, ∃ contV, symReturnInto v callerR restR = .step contV []) →
      semPre env →
      BoundedReachV2026 cfg.body
        (SymReturnState base callerR restR (fun _ val => val = ret.eval env))
        (steps env)
        ((symProgOnto (callerR :: restR)
          (symCalleeEntry calleeBody args [])).toMachineStateOver base env)) :
    SymDepCalleeContract cfg base calleeBody args semPre ret steps := by
  intro env caller rest cont hPre hCont
  obtain ⟨cont0, hCont0, _⟩ :=
    symReturnInto_reify (base := base) (env := env) (envR := env) (envF := env) (v := ret)
      hCont rfl rfl rfl
  obtain ⟨j, st, hj, hSteps, envF, v, contV, hValEq, hIntoV, hStEq⟩ :=
    hReach env (symSavedReify env caller) (symStackReify env rest)
      (symStackReify_closed env (caller :: rest)) (symReturnInto_any_val hCont0) hPre
  subst hStEq
  obtain ⟨contV', hIntoV', hStateEq⟩ :=
    symReturnInto_reify (base := base) (envR := env) (envF := envF) hCont hValEq rfl rfl
  have hEq : contV = contV' := by
    have hStepEq := hIntoV.symm.trans hIntoV'
    injection hStepEq with h1 _
  subst hEq
  exact ⟨j, hj, stepsTo_cast
    (symProgOnto_reify_state base env (caller :: rest) (symCalleeEntry calleeBody args []))
    hStateEq hSteps⟩

/-- **Environment-indexed relational callee contract from bounded return
reachability** (handles looped / multi-stage callees with fresh return
variables). -/
theorem symDepRelCalleeContract_of_returnReach {cfg : SymConfig} {base : Memory}
    {calleeBody : CapturedMir} {args : List SymVal} {semPre : SymEnv → Prop}
    {retWidth : Nat} {relPost : SymEnv → Nat → Prop} {steps : SymEnv → Nat}
    (hReach : ∀ (env : SymEnv) (callerR : SymSaved) (restR : List SymSaved),
      SymStackClosed (callerR :: restR) →
      (∀ v : SymVal, ∃ contV, symReturnInto v callerR restR = .step contV []) →
      semPre env →
      BoundedReachV2026 cfg.body
        (SymReturnState base callerR restR
          (fun _ val => ∃ sc : ScalarInt, val = .scalar sc ∧ sc.sizeBytes = retWidth ∧
            relPost env sc.bits))
        (steps env)
        ((symProgOnto (callerR :: restR)
          (symCalleeEntry calleeBody args [])).toMachineStateOver base env)) :
    SymDepRelCalleeContract cfg base calleeBody args semPre retWidth relPost steps := by
  intro env caller rest freshId cont hPre hUnusedCaller hUnusedRest hCont
  obtain ⟨cont0, hCont0, _⟩ :=
    symReturnInto_reify (base := base) (env := env) (envR := env) (envF := env)
      (v := .scalar (.var freshId retWidth)) hCont rfl rfl rfl
  obtain ⟨j, st, hj, hSteps, envF, v, contV, ⟨sc, hVal, hWidth, hRel⟩, hIntoV, hStEq⟩ :=
    hReach env (symSavedReify env caller) (symStackReify env rest)
      (symStackReify_closed env (caller :: rest)) (symReturnInto_any_val hCont0) hPre
  subst hStEq
  have hRetEq : v.eval envF =
      (SymVal.scalar (.var freshId retWidth)).eval (symEnvUpdate env freshId sc.bits) := by
    rw [hVal]
    show Value.scalar sc = Value.scalar ⟨symEnvUpdate env freshId sc.bits freshId, retWidth⟩
    rw [symEnvUpdate_self]
    cases sc with
    | mk bits sz =>
      dsimp only at hWidth
      subst hWidth
      rfl
  have hLocs : symSlotsEval env caller.frame.locals =
      symSlotsEval (symEnvUpdate env freshId sc.bits) caller.frame.locals :=
    (symSlotsEval_update_unused env freshId sc.bits caller.frame.locals hUnusedCaller).symm
  have hStack : symStackEval env rest =
      symStackEval (symEnvUpdate env freshId sc.bits) rest :=
    (symStackEval_update_unused env freshId sc.bits rest hUnusedRest).symm
  obtain ⟨contV', hIntoV', hStateEq⟩ :=
    symReturnInto_reify (base := base) (envR := env) (envF := envF) hCont hRetEq hLocs hStack
  have hEq : contV = contV' := by
    have hStepEq := hIntoV.symm.trans hIntoV'
    injection hStepEq with h1 _
  subst hEq
  exact ⟨sc.bits, hRel, j, hj, stepsTo_cast
    (symProgOnto_reify_state base env (caller :: rest) (symCalleeEntry calleeBody args []))
    hStateEq hSteps⟩

/-- Constant-bound specialization of `symDepCalleeContract_of_returnReach`. -/
theorem symCalleeContract_of_returnReach {cfg : SymConfig} {base : Memory}
    {calleeBody : CapturedMir} {args : List SymVal} {pre : List SymCond}
    {ret : SymVal} {steps : Nat}
    (hReach : ∀ (env : SymEnv) (callerR : SymSaved) (restR : List SymSaved),
      SymStackClosed (callerR :: restR) →
      (∀ v : SymVal, ∃ contV, symReturnInto v callerR restR = .step contV []) →
      condsHold env pre →
      BoundedReachV2026 cfg.body
        (SymReturnState base callerR restR (fun _ val => val = ret.eval env))
        steps
        ((symProgOnto (callerR :: restR)
          (symCalleeEntry calleeBody args [])).toMachineStateOver base env)) :
    SymCalleeContract cfg base calleeBody args pre ret steps :=
  symDepCalleeContract_of_returnReach hReach

/-- Constant-bound specialization of `symDepRelCalleeContract_of_returnReach`. -/
theorem symRelCalleeContract_of_returnReach {cfg : SymConfig} {base : Memory}
    {calleeBody : CapturedMir} {args : List SymVal} {pre : List SymCond}
    {retWidth : Nat} {relPost : SymEnv → Nat → Prop} {steps : Nat}
    (hReach : ∀ (env : SymEnv) (callerR : SymSaved) (restR : List SymSaved),
      SymStackClosed (callerR :: restR) →
      (∀ v : SymVal, ∃ contV, symReturnInto v callerR restR = .step contV []) →
      condsHold env pre →
      BoundedReachV2026 cfg.body
        (SymReturnState base callerR restR
          (fun _ val => ∃ sc : ScalarInt, val = .scalar sc ∧ sc.sizeBytes = retWidth ∧
            relPost env sc.bits))
        steps
        ((symProgOnto (callerR :: restR)
          (symCalleeEntry calleeBody args [])).toMachineStateOver base env)) :
    SymRelCalleeContract cfg base calleeBody args pre retWidth relPost steps :=
  symDepRelCalleeContract_of_returnReach hReach

/-- **Adequacy of Stage A + Stage B with checkpoints**
(`symProgExecTreeUntil`). -/
theorem symTreeHolds_sound {cfg : SymConfig} {base : Memory} (hMem : SymMemCompat cfg base)
    {cuts : List SymCallCut} {stop : SymProg → Bool} {fuel : Nat} {p : SymProg}
    {tree : SymPathTree} {env : SymEnv} {post : MirOutcome → Prop} {Q : MachineState → Prop}
    (hTree : symProgExecTreeUntil cfg cuts stop fuel p = tree)
    (hHolds : SymTreeHolds cfg base post Q env tree) :
    ReachesOrCutWithinV2026 cfg.body post Q (fuel + tree.maxCutSteps)
      (p.toMachineStateOver base env) := by
  subst hTree
  exact (symTreeCore_sound hMem (fun _ => rfl) _ stop fuel (fun tl => tl) [] p env
    (fun _ => rfl) hHolds).2

/-- Adequacy of `symProgExecTreeWith` (dense `SymBlockCtx` block lookup). -/
theorem symTreeHoldsWith_sound {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) (ctx : SymBlockCtx cfg.body) {cuts : List SymCallCut}
    {stop : SymProg → Bool} {fuel : Nat} {p : SymProg} {tree : SymPathTree} {env : SymEnv}
    {post : MirOutcome → Prop} {Q : MachineState → Prop}
    (hTree : symProgExecTreeWith cfg ctx cuts stop fuel p = tree)
    (hHolds : SymTreeHolds cfg base post Q env tree) :
    ReachesOrCutWithinV2026 cfg.body post Q (fuel + tree.maxCutSteps)
      (p.toMachineStateOver base env) := by
  subst hTree
  exact (symTreeCore_sound hMem (symProgStepWith_blockCtx_eq cfg ctx) _ stop fuel
    (fun tl => tl) [] p env (fun _ => rfl) hHolds).2

/-- Adequacy of `symProgExecTreeAt` (site-aware cuts). -/
theorem symProgExecTreeAt_sound {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) {cutsAt : SymProg → List SymCallCut}
    {stop : SymProg → Bool} {fuel : Nat} {p : SymProg} {tree : SymPathTree} {env : SymEnv}
    {post : MirOutcome → Prop} {Q : MachineState → Prop}
    (hTree : symProgExecTreeAt cfg cutsAt stop fuel p = tree)
    (hHolds : SymTreeHolds cfg base post Q env tree) :
    ReachesOrCutWithinV2026 cfg.body post Q (fuel + tree.maxCutSteps)
      (p.toMachineStateOver base env) := by
  subst hTree
  exact (symTreeCore_sound hMem (fun _ => rfl) _ stop fuel (fun tl => tl) [] p env
    (fun _ => rfl) hHolds).2

/-- **Adequacy of `symProgExecTree`**: discharging every feasible leaf and
call cut of the Stage-A tree makes the real `V2026_06_01` machine, from the
state `p` denotes over any compatible base memory, return normally satisfying
`post` (or stand at a budget-exhaustion checkpoint satisfying `Q`) within
`fuel + tree.maxCutSteps` trusted steps. -/
theorem symProgExecTree_sound {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) {cuts : List SymCallCut} {fuel : Nat} {p : SymProg}
    {tree : SymPathTree} {env : SymEnv} {post : MirOutcome → Prop} {Q : MachineState → Prop}
    (hTree : symProgExecTree cfg cuts fuel p = tree)
    (hHolds : SymTreeHolds cfg base post Q env tree) :
    ReachesOrCutWithinV2026 cfg.body post Q (fuel + tree.maxCutSteps)
      (p.toMachineStateOver base env) :=
  symTreeHolds_sound hMem hTree hHolds

/-- `symProgExecTree_sound` without checkpoints: `ReachesDoneWithinV2026`. -/
theorem symProgExecTree_reachesDone {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) {cuts : List SymCallCut} {fuel : Nat} {p : SymProg}
    {tree : SymPathTree} {env : SymEnv} {post : MirOutcome → Prop}
    (hTree : symProgExecTree cfg cuts fuel p = tree)
    (hHolds : SymTreeHolds cfg base post (fun _ => False) env tree) :
    ReachesDoneWithinV2026 cfg.body post (fuel + tree.maxCutSteps)
      (p.toMachineStateOver base env) :=
  reachesOrCut_false_iff.mp (symProgExecTree_sound hMem hTree hHolds)

/-- Checkpointed adequacy split into `ReachesDoneWithinV2026 ∨ BoundedReachV2026`
for direct consumption by `StepBoundV2026.v2026_loop_{countdown,nat_bounded,cnfOrd_exists}`. -/
theorem symProgExecTreeUntil_done_or_boundedReach {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) {cuts : List SymCallCut} {stop : SymProg → Bool}
    {fuel : Nat} {p : SymProg} {tree : SymPathTree} {env : SymEnv}
    {post : MirOutcome → Prop} {Q : MachineState → Prop}
    (hTree : symProgExecTreeUntil cfg cuts stop fuel p = tree)
    (hHolds : SymTreeHolds cfg base post Q env tree) :
    ReachesDoneWithinV2026 cfg.body post (fuel + tree.maxCutSteps)
      (p.toMachineStateOver base env) ∨
    BoundedReachV2026 cfg.body Q (fuel + tree.maxCutSteps)
      (p.toMachineStateOver base env) :=
  reachesOrCut_to_done_or_boundedReach (symTreeHolds_sound hMem hTree hHolds)

/-- Checkpointed adequacy as `Framework.StepWp.execUntil` for direct consumption
by `StepBoundV2026.v2026_loop_cnfOrd_of_execUntil`. -/
theorem symProgExecTreeUntil_execUntil {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) {cuts : List SymCallCut} {stop : SymProg → Bool}
    {fuel : Nat} {p : SymProg} {tree : SymPathTree} {env : SymEnv}
    {post : MirOutcome → Prop} {Q : MachineState → Prop}
    (hTree : symProgExecTreeUntil cfg cuts stop fuel p = tree)
    (hHolds : SymTreeHolds cfg base post Q env tree) :
    execUntil (v2026Step cfg.body) Q post (fun _ => False) (fuel + tree.maxCutSteps)
      (p.toMachineStateOver base env) :=
  reachesOrCut_iff_execUntil.mp (symTreeHolds_sound hMem hTree hHolds)

/-- Site-aware checkpointed adequacy split into
`ReachesDoneWithinV2026 ∨ BoundedReachV2026` (for Episode-2 loops whose body
uses per-site fresh-variable cuts via `symProgExecTreeAt` or
`symProgExecTreeAtWith`). -/
theorem symProgExecTreeAt_done_or_boundedReach {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) {cutsAt : SymProg → List SymCallCut}
    {stop : SymProg → Bool} {fuel : Nat} {p : SymProg} {tree : SymPathTree} {env : SymEnv}
    {post : MirOutcome → Prop} {Q : MachineState → Prop}
    (hTree : symProgExecTreeAt cfg cutsAt stop fuel p = tree)
    (hHolds : SymTreeHolds cfg base post Q env tree) :
    ReachesDoneWithinV2026 cfg.body post (fuel + tree.maxCutSteps)
      (p.toMachineStateOver base env) ∨
    BoundedReachV2026 cfg.body Q (fuel + tree.maxCutSteps)
      (p.toMachineStateOver base env) :=
  reachesOrCut_to_done_or_boundedReach (symProgExecTreeAt_sound hMem hTree hHolds)

/-- Site-aware checkpointed adequacy as `Framework.StepWp.execUntil`. -/
theorem symProgExecTreeAt_execUntil {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) {cutsAt : SymProg → List SymCallCut}
    {stop : SymProg → Bool} {fuel : Nat} {p : SymProg} {tree : SymPathTree} {env : SymEnv}
    {post : MirOutcome → Prop} {Q : MachineState → Prop}
    (hTree : symProgExecTreeAt cfg cutsAt stop fuel p = tree)
    (hHolds : SymTreeHolds cfg base post Q env tree) :
    execUntil (v2026Step cfg.body) Q post (fun _ => False) (fuel + tree.maxCutSteps)
      (p.toMachineStateOver base env) :=
  reachesOrCut_iff_execUntil.mp (symProgExecTreeAt_sound hMem hTree hHolds)

/-- Checkpointed adequacy resumed by a continuation: if every `.cont` leaf
state reaches `.done` within `m` further steps, the whole run does within
`fuel + tree.maxCutSteps + m`. -/
theorem symTreeHolds_sound_resume {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) {cuts : List SymCallCut} {stop : SymProg → Bool}
    {fuel m : Nat} {p : SymProg} {tree : SymPathTree} {env : SymEnv}
    {post : MirOutcome → Prop}
    (hTree : symProgExecTreeUntil cfg cuts stop fuel p = tree)
    (hHolds : SymTreeHolds cfg base post (ReachesDoneWithinV2026 cfg.body post m) env tree) :
    ReachesDoneWithinV2026 cfg.body post (fuel + tree.maxCutSteps + m)
      (p.toMachineStateOver base env) :=
  reachesDoneWithin_of_reachesOrCut (symTreeHolds_sound hMem hTree hHolds) (fun _ h => h)

/-! ## Part IX: Entry-Level Bridges -/

/-! ### Caller-level loop rule (Episode-2 `LoopInvAndCallSummaryV2026`) -/

/-- **Loop rule for checkpointed reachability**: if every invariant state `s`
either returns (satisfying `post`) or reaches an invariant state of strictly
smaller `rank` within `B` trusted steps, then every invariant state returns
within `(rank s + 1) * B` steps. Composes directly with `symTreeHolds_sound`
(checkpoint predicate `fun s' => Inv s' ∧ rank s' < rank s`). -/
theorem reachesOrCut_loop_nat_bounded {body : CapturedMir} {post : MirOutcome → Prop}
    (Inv : MachineState → Prop) (rank : MachineState → Nat) (B : Nat)
    (hStep : ∀ s, Inv s →
      ReachesOrCutWithinV2026 body post (fun s' => Inv s' ∧ rank s' < rank s) B s) :
    ∀ s, Inv s → ReachesDoneWithinV2026 body post ((rank s + 1) * B) s := by
  have aux : ∀ (k : Nat) (s : MachineState), rank s < k → Inv s →
      ReachesDoneWithinV2026 body post ((rank s + 1) * B) s := by
    intro k
    induction k with
    | zero => exact fun _ hLt _ => False.elim (Nat.not_lt_zero _ hLt)
    | succ k ih =>
      intro s hLt hInv
      have h := reachesDoneWithin_of_reachesOrCut (m := rank s * B) (hStep s hInv)
        (fun s' hs' => ReachesDoneWithinV2026.mono (Nat.mul_le_mul_right B hs'.2)
          (ih s' (Nat.lt_of_lt_of_le hs'.2 (Nat.le_of_lt_succ hLt)) hs'.1))
      rw [Nat.succ_mul, Nat.add_comm]
      exact h
  exact fun s hInv => aux (rank s + 1) s (Nat.lt_succ_self _) hInv

/-- **Caller-level loop rule from per-iteration Stage-A trees**: if every
invariant state is denoted by some symbolic loop-header state `p` whose
checkpointed tree (`symProgExecTreeUntil`, typically `stop` = the loop
header; call cuts allowed inside the body) fits in `B` trusted steps and is
discharged by `SymTreeHolds` with checkpoint predicate "invariant and smaller
rank", then the real machine returns satisfying `post` from every invariant
state within `(rank s + 1) * B` steps. -/
theorem symProgExecTreeUntil_loop {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) {cuts : List SymCallCut} {stop : SymProg → Bool}
    {fuel B : Nat} {post : MirOutcome → Prop}
    (Inv : MachineState → Prop) (rank : MachineState → Nat)
    (hIter : ∀ s, Inv s → ∃ (p : SymProg) (env : SymEnv),
      s = p.toMachineStateOver base env ∧
      fuel + (symProgExecTreeUntil cfg cuts stop fuel p).maxCutSteps ≤ B ∧
      SymTreeHolds cfg base post (fun s' => Inv s' ∧ rank s' < rank s) env
        (symProgExecTreeUntil cfg cuts stop fuel p)) :
    ∀ s, Inv s → ReachesDoneWithinV2026 cfg.body post ((rank s + 1) * B) s := by
  refine reachesOrCut_loop_nat_bounded Inv rank B (fun s hInv => ?_)
  obtain ⟨p, env, hs, hB, hH⟩ := hIter s hInv
  subst hs
  exact ReachesOrCutWithinV2026.mono hB (symTreeHolds_sound hMem rfl hH)

/-- **Split-bound loop rule for checkpointed reachability**: when exit takes at
most `exitBound` steps and continuing iterations take at most `bodyBound` steps,
yields the tighter `rank s * bodyBound + exitBound` bound (avoiding the
`bodyBound` overhead on the exit iteration). -/
theorem reachesOrCut_loop_nat_split {body : CapturedMir} {post : MirOutcome → Prop}
    (Inv : MachineState → Prop) (rank : MachineState → Nat) (bodyBound exitBound : Nat)
    (hExit : ∀ s, Inv s → rank s = 0 → ReachesDoneWithinV2026 body post exitBound s)
    (hStep : ∀ s, Inv s → 0 < rank s →
      ReachesOrCutWithinV2026 body post (fun s' => Inv s' ∧ rank s' < rank s) bodyBound s) :
    ∀ s, Inv s → ReachesDoneWithinV2026 body post (rank s * bodyBound + exitBound) s := by
  have aux : ∀ (cap : Nat) (s : MachineState), rank s ≤ cap → Inv s →
      ReachesDoneWithinV2026 body post (cap * bodyBound + exitBound) s := by
    intro cap
    induction cap with
    | zero =>
      intro s hLe hInv
      rw [Nat.zero_mul, Nat.zero_add]
      exact hExit s hInv (Nat.eq_zero_of_le_zero hLe)
    | succ cap ih =>
      intro s hLe hInv
      cases hR : rank s with
      | zero =>
        exact ReachesDoneWithinV2026.mono (Nat.le_add_left exitBound ((cap + 1) * bodyBound))
          (hExit s hInv hR)
      | succ r =>
        have hPos : 0 < rank s := by rw [hR]; exact Nat.succ_pos r
        have hArith : bodyBound + (cap * bodyBound + exitBound) =
            (cap + 1) * bodyBound + exitBound := by
          rw [Nat.succ_mul, Nat.add_comm (cap * bodyBound) bodyBound, Nat.add_assoc]
        have hJoin := reachesDoneWithin_of_reachesOrCut (m := cap * bodyBound + exitBound)
          (hStep s hInv hPos) (fun s' ⟨hInv', hLt⟩ =>
            ih s' (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)) hInv')
        rw [hArith] at hJoin
        exact hJoin
  exact fun s hInv => aux (rank s) s (Nat.le_refl _) hInv

/-- **Setup-plus-state-dependent continuation** (constructive, zero choice):
if a prefix tree reaches `post` or `Q` within `n` steps and every `Q` state
finishes in SOME state-dependent `m` steps, then the whole run finishes in
some concrete `N` steps. -/
theorem reachesDoneWithin_of_reachesOrCut_exists {body : CapturedMir} {post : MirOutcome → Prop}
    {Q : MachineState → Prop} {n : Nat} {s : MachineState}
    (h : ReachesOrCutWithinV2026 body post Q n s)
    (hCont : ∀ s', Q s' → ∃ m : Nat, ReachesDoneWithinV2026 body post m s') :
    ∃ N : Nat, ReachesDoneWithinV2026 body post N s := by
  cases reachesOrCut_to_done_or_boundedReach h with
  | inl hDone => exact ⟨n, hDone⟩
  | inr hReach =>
    obtain ⟨k, s', _, hSteps, hQ⟩ := hReach
    obtain ⟨m, hDone'⟩ := hCont s' hQ
    exact ⟨k + m, reachesOrCut_false_iff.mp
      (reachesOrCut_of_stepsTo hSteps (reachesOrCut_false_iff.mpr hDone'))⟩

/-- **Rank-indexed loop rule with EXPLICIT variable per-iteration budgets**:
if every invariant state of rank `k` returns or reaches an invariant state of
strictly smaller rank within `B k` steps (e.g. a loop body cutting a looped
callee whose step count depends on `k`), then every invariant state of rank
`k` returns within `B 0 + … + B k` (`natSumBelow B (k + 1)`) steps. Unlike the
`Acc` rules, the step bound is kept. -/
theorem reachesOrCut_loop_nat_var {body : CapturedMir} {post : MirOutcome → Prop}
    (Inv : Nat → MachineState → Prop) (B : Nat → Nat)
    (hStep : ∀ k s, Inv k s →
      ReachesOrCutWithinV2026 body post (fun s' => ∃ k', k' < k ∧ Inv k' s') (B k) s) :
    ∀ k s, Inv k s → ReachesDoneWithinV2026 body post (natSumBelow B (k + 1)) s := by
  have aux : ∀ (n k : Nat) (s : MachineState), k < n → Inv k s →
      ReachesDoneWithinV2026 body post (natSumBelow B (k + 1)) s := by
    intro n
    induction n with
    | zero => exact fun _ _ hLt _ => False.elim (Nat.not_lt_zero _ hLt)
    | succ n ih =>
      intro k s hLt hInv
      have h := reachesDoneWithin_of_reachesOrCut (m := natSumBelow B k) (hStep k s hInv)
        (fun s' hs' => match hs' with
          | ⟨k', hk', hInv'⟩ =>
            ReachesDoneWithinV2026.mono (natSumBelow_mono B hk')
              (ih k' s' (Nat.lt_of_lt_of_le hk' (Nat.le_of_lt_succ hLt)) hInv'))
      rw [natSumBelow_succ, Nat.add_comm]
      exact h
  exact fun k s hInv => aux (k + 1) k s (Nat.lt_succ_self k) hInv

/-- **Oracle-generic variable-budget caller loop rule** (`symTreeCore`): covers
`symProgExecTreeUntil`, site-aware `symProgExecTreeAt`, and dense `SymBlockCtx`
(`symProgExecTreeWith`, `symProgExecTreeAtWith`) with explicit rank-dependent
budgets `natSumBelow B (k + 1)`. -/
theorem symProgExecTreeCore_loop_var {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) {step : SymProg → SymStepRes}
    (hStep : ∀ p, step p = symProgStep cfg p) (stop : SymProg → Bool)
    {post : MirOutcome → Prop} (Inv : Nat → MachineState → Prop) (B : Nat → Nat)
    (hIter : ∀ k s, Inv k s →
      ∃ (cutAt : SymProg → SymProg → Option SymCutHit) (fuel : Nat) (p : SymProg) (env : SymEnv),
        s = p.toMachineStateOver base env ∧
        fuel + (symTreeCore step cutAt stop fuel (fun tl => tl) p).maxCutSteps ≤ B k ∧
        SymTreeHolds cfg base post (fun s' => ∃ k', k' < k ∧ Inv k' s') env
          (symTreeCore step cutAt stop fuel (fun tl => tl) p)) :
    ∀ k s, Inv k s → ReachesDoneWithinV2026 cfg.body post (natSumBelow B (k + 1)) s := by
  refine reachesOrCut_loop_nat_var Inv B (fun k s hInv => ?_)
  obtain ⟨cutAt, fuel, p, env, hs, hB, hH⟩ := hIter k s hInv
  subst hs
  exact ReachesOrCutWithinV2026.mono hB
    (symTreeCore_sound hMem hStep cutAt stop fuel (fun tl => tl) [] p env (fun _ => rfl) hH).2

/-- `reachesOrCut_loop_nat_var` fed by per-iteration checkpointed Stage-A trees
(cut lists may depend on the rank, e.g. a cut carrying the budget of a looped
callee at that rank). -/
theorem symProgExecTreeUntil_loop_var {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) (stop : SymProg → Bool) {post : MirOutcome → Prop}
    (Inv : Nat → MachineState → Prop) (B : Nat → Nat)
    (hIter : ∀ k s, Inv k s →
      ∃ (cuts : List SymCallCut) (fuel : Nat) (p : SymProg) (env : SymEnv),
        s = p.toMachineStateOver base env ∧
        fuel + (symProgExecTreeUntil cfg cuts stop fuel p).maxCutSteps ≤ B k ∧
        SymTreeHolds cfg base post (fun s' => ∃ k', k' < k ∧ Inv k' s') env
          (symProgExecTreeUntil cfg cuts stop fuel p)) :
    ∀ k s, Inv k s → ReachesDoneWithinV2026 cfg.body post (natSumBelow B (k + 1)) s :=
  symProgExecTreeCore_loop_var hMem (fun _ => rfl) stop Inv B (fun k s hInv =>
    match hIter k s hInv with
    | ⟨cuts, fuel, p, env, hs, hB, hH⟩ =>
      ⟨symCallCutOracle cfg (symRootLook cfg) cuts, fuel, p, env, hs, hB, hH⟩)

/-- Site-aware (`symProgExecTreeAt`) variable-budget caller loop rule. -/
theorem symProgExecTreeAt_loop_var {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) (stop : SymProg → Bool) {post : MirOutcome → Prop}
    (Inv : Nat → MachineState → Prop) (B : Nat → Nat)
    (hIter : ∀ k s, Inv k s →
      ∃ (cutsAt : SymProg → List SymCallCut) (fuel : Nat) (p : SymProg) (env : SymEnv),
        s = p.toMachineStateOver base env ∧
        fuel + (symProgExecTreeAt cfg cutsAt stop fuel p).maxCutSteps ≤ B k ∧
        SymTreeHolds cfg base post (fun s' => ∃ k', k' < k ∧ Inv k' s') env
          (symProgExecTreeAt cfg cutsAt stop fuel p)) :
    ∀ k s, Inv k s → ReachesDoneWithinV2026 cfg.body post (natSumBelow B (k + 1)) s :=
  symProgExecTreeCore_loop_var hMem (fun _ => rfl) stop Inv B (fun k s hInv =>
    match hIter k s hInv with
    | ⟨cutsAt, fuel, p, env, hs, hB, hH⟩ =>
      ⟨symCallCutOracleAt cfg (symRootLook cfg) cutsAt, fuel, p, env, hs, hB, hH⟩)

/-- Dense `SymBlockCtx` (`symProgExecTreeWith`) variable-budget caller loop rule. -/
theorem symProgExecTreeWith_loop_var {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) (ctx : SymBlockCtx cfg.body) (stop : SymProg → Bool)
    {post : MirOutcome → Prop} (Inv : Nat → MachineState → Prop) (B : Nat → Nat)
    (hIter : ∀ k s, Inv k s →
      ∃ (cuts : List SymCallCut) (fuel : Nat) (p : SymProg) (env : SymEnv),
        s = p.toMachineStateOver base env ∧
        fuel + (symProgExecTreeWith cfg ctx cuts stop fuel p).maxCutSteps ≤ B k ∧
        SymTreeHolds cfg base post (fun s' => ∃ k', k' < k ∧ Inv k' s') env
          (symProgExecTreeWith cfg ctx cuts stop fuel p)) :
    ∀ k s, Inv k s → ReachesDoneWithinV2026 cfg.body post (natSumBelow B (k + 1)) s :=
  symProgExecTreeCore_loop_var hMem (symProgStepWith_blockCtx_eq cfg ctx) stop Inv B
    (fun k s hInv =>
      match hIter k s hInv with
      | ⟨cuts, fuel, p, env, hs, hB, hH⟩ =>
        ⟨symCallCutOracle cfg ctx.tree.lookup? cuts, fuel, p, env, hs, hB, hH⟩)

/-- Dense `SymBlockCtx` + site-aware (`symProgExecTreeAtWith`) variable-budget
caller loop rule. -/
theorem symProgExecTreeAtWith_loop_var {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) (ctx : SymBlockCtx cfg.body) (stop : SymProg → Bool)
    {post : MirOutcome → Prop} (Inv : Nat → MachineState → Prop) (B : Nat → Nat)
    (hIter : ∀ k s, Inv k s →
      ∃ (cutsAt : SymProg → List SymCallCut) (fuel : Nat) (p : SymProg) (env : SymEnv),
        s = p.toMachineStateOver base env ∧
        fuel + (symProgExecTreeAtWith cfg ctx cutsAt stop fuel p).maxCutSteps ≤ B k ∧
        SymTreeHolds cfg base post (fun s' => ∃ k', k' < k ∧ Inv k' s') env
          (symProgExecTreeAtWith cfg ctx cutsAt stop fuel p)) :
    ∀ k s, Inv k s → ReachesDoneWithinV2026 cfg.body post (natSumBelow B (k + 1)) s :=
  symProgExecTreeCore_loop_var hMem (symProgStepWith_blockCtx_eq cfg ctx) stop Inv B
    (fun k s hInv =>
      match hIter k s hInv with
      | ⟨cutsAt, fuel, p, env, hs, hB, hH⟩ =>
        ⟨symCallCutOracleAt cfg ctx.tree.lookup? cutsAt, fuel, p, env, hs, hB, hH⟩)

/-- **General accessible-order caller loop rule (`ReachesOrCutWithinV2026`)**:
constructive `@Acc.rec` loop rule for ANY accessible relation `R : α → α → Prop`
(e.g. `Lex2Lt` nested loops, `CnfOrd`, or `Nat`) AND variable per-state step
budgets `∃ B, ...` (e.g. a loop body cutting a looped callee whose step count
varies on every iteration). Zero `Classical.choice`, zero `Quot.sound`. -/
theorem reachesOrCut_loop_acc {α : Type} {R : α → α → Prop} {body : CapturedMir}
    {post : MirOutcome → Prop} (Inv : α → MachineState → Prop)
    (hStep : ∀ a s, Inv a s →
      ∃ B : Nat, ReachesOrCutWithinV2026 body post
        (fun s' => ∃ a', R a' a ∧ Inv a' s') B s) :
    ∀ (a : α), Acc R a → ∀ s, Inv a s → ∃ N : Nat, ReachesDoneWithinV2026 body post N s := by
  intro a ha
  refine @Acc.rec α R (fun a _ => ∀ s, Inv a s → ∃ N, ReachesDoneWithinV2026 body post N s)
    (fun a _ ih s hInv => ?_) a ha
  obtain ⟨B, hR⟩ := hStep a s hInv
  exact reachesDoneWithin_of_reachesOrCut_exists hR (fun s' ⟨a', hLt, hInv'⟩ => ih a' hLt s' hInv')

/-- **Oracle-generic caller-level loop rule** (`symTreeCore`): covers
`symProgExecTreeUntil`, site-aware `symProgExecTreeAt`, and dense `SymBlockCtx`
(`symProgExecTreeWith`, `symProgExecTreeAtWith`) uniformly. -/
theorem symProgExecTreeCore_loop {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) {step : SymProg → SymStepRes}
    (hStep : ∀ p, step p = symProgStep cfg p)
    (cutAt : SymProg → SymProg → Option SymCutHit) (stop : SymProg → Bool)
    {fuel B : Nat} {post : MirOutcome → Prop}
    (Inv : MachineState → Prop) (rank : MachineState → Nat)
    (hIter : ∀ s, Inv s → ∃ (p : SymProg) (env : SymEnv),
      s = p.toMachineStateOver base env ∧
      fuel + (symTreeCore step cutAt stop fuel (fun tl => tl) p).maxCutSteps ≤ B ∧
      SymTreeHolds cfg base post (fun s' => Inv s' ∧ rank s' < rank s) env
        (symTreeCore step cutAt stop fuel (fun tl => tl) p)) :
    ∀ s, Inv s → ReachesDoneWithinV2026 cfg.body post ((rank s + 1) * B) s := by
  refine reachesOrCut_loop_nat_bounded Inv rank B (fun s hInv => ?_)
  obtain ⟨p, env, hs, hB, hH⟩ := hIter s hInv
  subst hs
  exact ReachesOrCutWithinV2026.mono hB
    (symTreeCore_sound hMem hStep cutAt stop fuel (fun tl => tl) [] p env (fun _ => rfl) hH).2

/-- Site-aware (`symProgExecTreeAt`) caller loop rule (e.g. loop bodies using
`symProgNextFreshVar` or per-site relational cuts). -/
theorem symProgExecTreeAt_loop {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) {cutsAt : SymProg → List SymCallCut}
    {stop : SymProg → Bool} {fuel B : Nat} {post : MirOutcome → Prop}
    (Inv : MachineState → Prop) (rank : MachineState → Nat)
    (hIter : ∀ s, Inv s → ∃ (p : SymProg) (env : SymEnv),
      s = p.toMachineStateOver base env ∧
      fuel + (symProgExecTreeAt cfg cutsAt stop fuel p).maxCutSteps ≤ B ∧
      SymTreeHolds cfg base post (fun s' => Inv s' ∧ rank s' < rank s) env
        (symProgExecTreeAt cfg cutsAt stop fuel p)) :
    ∀ s, Inv s → ReachesDoneWithinV2026 cfg.body post ((rank s + 1) * B) s :=
  symProgExecTreeCore_loop hMem (fun _ => rfl)
    (symCallCutOracleAt cfg (symRootLook cfg) cutsAt) stop Inv rank hIter

/-- Dense `SymBlockCtx` (`symProgExecTreeWith`) caller loop rule. -/
theorem symProgExecTreeWith_loop {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) (ctx : SymBlockCtx cfg.body)
    {cuts : List SymCallCut} {stop : SymProg → Bool} {fuel B : Nat} {post : MirOutcome → Prop}
    (Inv : MachineState → Prop) (rank : MachineState → Nat)
    (hIter : ∀ s, Inv s → ∃ (p : SymProg) (env : SymEnv),
      s = p.toMachineStateOver base env ∧
      fuel + (symProgExecTreeWith cfg ctx cuts stop fuel p).maxCutSteps ≤ B ∧
      SymTreeHolds cfg base post (fun s' => Inv s' ∧ rank s' < rank s) env
        (symProgExecTreeWith cfg ctx cuts stop fuel p)) :
    ∀ s, Inv s → ReachesDoneWithinV2026 cfg.body post ((rank s + 1) * B) s :=
  symProgExecTreeCore_loop hMem (symProgStepWith_blockCtx_eq cfg ctx)
    (symCallCutOracle cfg ctx.tree.lookup? cuts) stop Inv rank hIter

/-- Dense `SymBlockCtx` + site-aware (`symProgExecTreeAtWith`) caller loop rule. -/
theorem symProgExecTreeAtWith_loop {cfg : SymConfig} {base : Memory}
    (hMem : SymMemCompat cfg base) (ctx : SymBlockCtx cfg.body)
    {cutsAt : SymProg → List SymCallCut} {stop : SymProg → Bool} {fuel B : Nat}
    {post : MirOutcome → Prop} (Inv : MachineState → Prop) (rank : MachineState → Nat)
    (hIter : ∀ s, Inv s → ∃ (p : SymProg) (env : SymEnv),
      s = p.toMachineStateOver base env ∧
      fuel + (symProgExecTreeAtWith cfg ctx cutsAt stop fuel p).maxCutSteps ≤ B ∧
      SymTreeHolds cfg base post (fun s' => Inv s' ∧ rank s' < rank s) env
        (symProgExecTreeAtWith cfg ctx cutsAt stop fuel p)) :
    ∀ s, Inv s → ReachesDoneWithinV2026 cfg.body post ((rank s + 1) * B) s :=
  symProgExecTreeCore_loop hMem (symProgStepWith_blockCtx_eq cfg ctx)
    (symCallCutOracleAt cfg ctx.tree.lookup? cutsAt) stop Inv rank hIter

/-- **Oracle-generic accessible-order caller loop rule** (supports nested loops
via `Lex2Lt` / `CnfOrd`, AND variable per-iteration cut lists / step budgets,
e.g. a loop body cutting a looped callee with `SymDepCalleeContract`). -/
theorem symProgExecTreeCore_loop_acc {α : Type} {R : α → α → Prop} {cfg : SymConfig}
    {base : Memory} (hMem : SymMemCompat cfg base) {step : SymProg → SymStepRes}
    (hStep : ∀ p, step p = symProgStep cfg p) (stop : SymProg → Bool)
    {post : MirOutcome → Prop} (Inv : α → MachineState → Prop)
    (hIter : ∀ a s, Inv a s →
      ∃ (cutAt : SymProg → SymProg → Option SymCutHit) (fuel : Nat) (p : SymProg) (env : SymEnv),
        s = p.toMachineStateOver base env ∧
        SymTreeHolds cfg base post (fun s' => ∃ a', R a' a ∧ Inv a' s') env
          (symTreeCore step cutAt stop fuel (fun tl => tl) p)) :
    ∀ (a : α), Acc R a → ∀ s, Inv a s → ∃ N : Nat, ReachesDoneWithinV2026 cfg.body post N s := by
  refine reachesOrCut_loop_acc Inv (fun a s hInv => ?_)
  obtain ⟨cutAt, fuel, p, env, hs, hH⟩ := hIter a s hInv
  subst hs
  exact ⟨fuel + (symTreeCore step cutAt stop fuel (fun tl => tl) p).maxCutSteps,
    (symTreeCore_sound hMem hStep cutAt stop fuel (fun tl => tl) [] p env (fun _ => rfl) hH).2⟩

/-- Accessible-order caller loop rule specialized to `symProgExecTreeUntil`
(per-iteration `cuts` and `fuel` may depend on the current rank `a` and state
`s`). -/
theorem symProgExecTreeUntil_loop_acc {α : Type} {R : α → α → Prop} {cfg : SymConfig}
    {base : Memory} (hMem : SymMemCompat cfg base) (stop : SymProg → Bool)
    {post : MirOutcome → Prop} (Inv : α → MachineState → Prop)
    (hIter : ∀ a s, Inv a s →
      ∃ (cuts : List SymCallCut) (fuel : Nat) (p : SymProg) (env : SymEnv),
        s = p.toMachineStateOver base env ∧
        SymTreeHolds cfg base post (fun s' => ∃ a', R a' a ∧ Inv a' s') env
          (symProgExecTreeUntil cfg cuts stop fuel p)) :
    ∀ (a : α), Acc R a → ∀ s, Inv a s → ∃ N : Nat, ReachesDoneWithinV2026 cfg.body post N s :=
  symProgExecTreeCore_loop_acc hMem (fun _ => rfl) stop Inv (fun a s hInv =>
    match hIter a s hInv with
    | ⟨cuts, fuel, p, env, hs, hH⟩ =>
      ⟨symCallCutOracle cfg (symRootLook cfg) cuts, fuel, p, env, hs, hH⟩)

/-- Accessible-order caller loop rule specialized to site-aware
`symProgExecTreeAt`. -/
theorem symProgExecTreeAt_loop_acc {α : Type} {R : α → α → Prop} {cfg : SymConfig}
    {base : Memory} (hMem : SymMemCompat cfg base) (stop : SymProg → Bool)
    {post : MirOutcome → Prop} (Inv : α → MachineState → Prop)
    (hIter : ∀ a s, Inv a s →
      ∃ (cutsAt : SymProg → List SymCallCut) (fuel : Nat) (p : SymProg) (env : SymEnv),
        s = p.toMachineStateOver base env ∧
        SymTreeHolds cfg base post (fun s' => ∃ a', R a' a ∧ Inv a' s') env
          (symProgExecTreeAt cfg cutsAt stop fuel p)) :
    ∀ (a : α), Acc R a → ∀ s, Inv a s → ∃ N : Nat, ReachesDoneWithinV2026 cfg.body post N s :=
  symProgExecTreeCore_loop_acc hMem (fun _ => rfl) stop Inv (fun a s hInv =>
    match hIter a s hInv with
    | ⟨cutsAt, fuel, p, env, hs, hH⟩ =>
      ⟨symCallCutOracleAt cfg (symRootLook cfg) cutsAt, fuel, p, env, hs, hH⟩)

/-- **Oracle-generic entry bridge**: any proof that the symbolic entry state
reaches `.done` within `n` steps (for instance from `symTreeCore_sound` with a
custom cut oracle, or `symProgExecTreeAt_sound`) is an `ExecWithinStepsV2026`
of the whole function on the denoted concrete arguments. -/
theorem symProgEntry_execWithinSteps_of_reachesDone {cfg : SymConfig} {args : List SymVal}
    {env : SymEnv} {post : MirOutcome → Prop} {n : Nat}
    (hR : ReachesDoneWithinV2026 cfg.body post n
      ((symProgEntry cfg args).toMachineStateOver (symEntryMemory cfg) env)) :
    ExecWithinStepsV2026 cfg.body (symValsEval env args) cfg.callees post n := by
  unfold ExecWithinStepsV2026
  rw [← symProgEntry_toMachineState]
  exact hR

/-- **Setup-prefix + ranked loop entry bridge**: composes an entry prefix tree
(which may return early OR reach the loop header satisfying `Inv s' ∧ rank s' ≤ cap`)
with a ranked loop invariant, producing `ExecWithinStepsV2026` directly. -/
theorem symProgExecTreeUntil_setup_loop {cfg : SymConfig}
    {setupCuts : List SymCallCut} {stop : SymProg → Bool} {setupFuel cap B : Nat}
    {args : List SymVal} {setupTree : SymPathTree} {env : SymEnv} {post : MirOutcome → Prop}
    (Inv : MachineState → Prop) (rank : MachineState → Nat)
    (hSetupTree : symProgExecTreeUntil cfg setupCuts stop setupFuel (symProgEntry cfg args) =
      setupTree)
    (hSetupHolds : SymTreeHolds cfg (symEntryMemory cfg) post
      (fun s' => Inv s' ∧ rank s' ≤ cap) env setupTree)
    (hLoop : ∀ s, Inv s → ReachesDoneWithinV2026 cfg.body post ((rank s + 1) * B) s) :
    ExecWithinStepsV2026 cfg.body (symValsEval env args) cfg.callees post
      (setupFuel + setupTree.maxCutSteps + (cap + 1) * B) :=
  symProgEntry_execWithinSteps_of_reachesDone
    (reachesDoneWithin_of_reachesOrCut
      (symTreeHolds_sound (symMemCompat_entry cfg) hSetupTree hSetupHolds)
      (fun s' ⟨hInv, hCap⟩ =>
        ReachesDoneWithinV2026.mono (Nat.mul_le_mul_right B (Nat.succ_le_succ hCap))
          (hLoop s' hInv)))

/-- **Site-aware setup-prefix + ranked loop entry bridge** (`symProgExecTreeAt`). -/
theorem symProgExecTreeAt_setup_loop {cfg : SymConfig}
    {setupCutsAt : SymProg → List SymCallCut} {stop : SymProg → Bool} {setupFuel cap B : Nat}
    {args : List SymVal} {setupTree : SymPathTree} {env : SymEnv} {post : MirOutcome → Prop}
    (Inv : MachineState → Prop) (rank : MachineState → Nat)
    (hSetupTree : symProgExecTreeAt cfg setupCutsAt stop setupFuel (symProgEntry cfg args) =
      setupTree)
    (hSetupHolds : SymTreeHolds cfg (symEntryMemory cfg) post
      (fun s' => Inv s' ∧ rank s' ≤ cap) env setupTree)
    (hLoop : ∀ s, Inv s → ReachesDoneWithinV2026 cfg.body post ((rank s + 1) * B) s) :
    ExecWithinStepsV2026 cfg.body (symValsEval env args) cfg.callees post
      (setupFuel + setupTree.maxCutSteps + (cap + 1) * B) :=
  symProgEntry_execWithinSteps_of_reachesDone
    (reachesDoneWithin_of_reachesOrCut
      (symProgExecTreeAt_sound (symMemCompat_entry cfg) hSetupTree hSetupHolds)
      (fun s' ⟨hInv, hCap⟩ =>
        ReachesDoneWithinV2026.mono (Nat.mul_le_mul_right B (Nat.succ_le_succ hCap))
          (hLoop s' hInv)))

/-- **Setup-prefix + variable-budget loop entry bridge**: composes an entry
prefix tree (returning early or reaching `Inv k s'` with `k ≤ cap`) with a
`natSumBelow B (k + 1)` loop proof, keeping the explicit step bound. -/
theorem symProgExecTreeUntil_setup_loop_var {cfg : SymConfig}
    {setupCuts : List SymCallCut} {stop : SymProg → Bool} {setupFuel cap : Nat}
    {B : Nat → Nat} {args : List SymVal} {setupTree : SymPathTree} {env : SymEnv}
    {post : MirOutcome → Prop} (Inv : Nat → MachineState → Prop)
    (hSetupTree : symProgExecTreeUntil cfg setupCuts stop setupFuel (symProgEntry cfg args) =
      setupTree)
    (hSetupHolds : SymTreeHolds cfg (symEntryMemory cfg) post
      (fun s' => ∃ k, k ≤ cap ∧ Inv k s') env setupTree)
    (hLoop : ∀ k s, Inv k s → ReachesDoneWithinV2026 cfg.body post (natSumBelow B (k + 1)) s) :
    ExecWithinStepsV2026 cfg.body (symValsEval env args) cfg.callees post
      (setupFuel + setupTree.maxCutSteps + natSumBelow B (cap + 1)) :=
  symProgEntry_execWithinSteps_of_reachesDone
    (reachesDoneWithin_of_reachesOrCut
      (symTreeHolds_sound (symMemCompat_entry cfg) hSetupTree hSetupHolds)
      (fun s' ⟨k, hCap, hInv⟩ =>
        ReachesDoneWithinV2026.mono (natSumBelow_mono B (Nat.succ_le_succ hCap))
          (hLoop k s' hInv)))

/-- **Site-aware setup-prefix + variable-budget loop entry bridge**
(`symProgExecTreeAt`). -/
theorem symProgExecTreeAt_setup_loop_var {cfg : SymConfig}
    {setupCutsAt : SymProg → List SymCallCut} {stop : SymProg → Bool} {setupFuel cap : Nat}
    {B : Nat → Nat} {args : List SymVal} {setupTree : SymPathTree} {env : SymEnv}
    {post : MirOutcome → Prop} (Inv : Nat → MachineState → Prop)
    (hSetupTree : symProgExecTreeAt cfg setupCutsAt stop setupFuel (symProgEntry cfg args) =
      setupTree)
    (hSetupHolds : SymTreeHolds cfg (symEntryMemory cfg) post
      (fun s' => ∃ k, k ≤ cap ∧ Inv k s') env setupTree)
    (hLoop : ∀ k s, Inv k s → ReachesDoneWithinV2026 cfg.body post (natSumBelow B (k + 1)) s) :
    ExecWithinStepsV2026 cfg.body (symValsEval env args) cfg.callees post
      (setupFuel + setupTree.maxCutSteps + natSumBelow B (cap + 1)) :=
  symProgEntry_execWithinSteps_of_reachesDone
    (reachesDoneWithin_of_reachesOrCut
      (symProgExecTreeAt_sound (symMemCompat_entry cfg) hSetupTree hSetupHolds)
      (fun s' ⟨k, hCap, hInv⟩ =>
        ReachesDoneWithinV2026.mono (natSumBelow_mono B (Nat.succ_le_succ hCap))
          (hLoop k s' hInv)))

/-- **Setup-prefix + accessible-order loop entry bridge** (for `Lex2Lt` /
general `Acc R` loops preceded by a setup prefix). -/
theorem symProgExecTreeUntil_setup_loop_acc {α : Type} {R : α → α → Prop} {cfg : SymConfig}
    {setupCuts : List SymCallCut} {stop : SymProg → Bool} {setupFuel : Nat}
    {args : List SymVal} {setupTree : SymPathTree} {env : SymEnv} {post : MirOutcome → Prop}
    (Inv : α → MachineState → Prop)
    (hSetupTree : symProgExecTreeUntil cfg setupCuts stop setupFuel (symProgEntry cfg args) =
      setupTree)
    (hSetupHolds : SymTreeHolds cfg (symEntryMemory cfg) post
      (fun s' => ∃ a, Acc R a ∧ Inv a s') env setupTree)
    (hLoop : ∀ a, Acc R a → ∀ s, Inv a s → ∃ N, ReachesDoneWithinV2026 cfg.body post N s) :
    ∃ N, ExecWithinStepsV2026 cfg.body (symValsEval env args) cfg.callees post N :=
  match reachesDoneWithin_of_reachesOrCut_exists
      (symTreeHolds_sound (symMemCompat_entry cfg) hSetupTree hSetupHolds)
      (fun s' ⟨a, hAcc, hInv⟩ => hLoop a hAcc s' hInv) with
  | ⟨N, hDone⟩ => ⟨N, symProgEntry_execWithinSteps_of_reachesDone hDone⟩

/-- **Site-aware setup-prefix + accessible-order loop entry bridge**
(`symProgExecTreeAt`). -/
theorem symProgExecTreeAt_setup_loop_acc {α : Type} {R : α → α → Prop} {cfg : SymConfig}
    {setupCutsAt : SymProg → List SymCallCut} {stop : SymProg → Bool} {setupFuel : Nat}
    {args : List SymVal} {setupTree : SymPathTree} {env : SymEnv} {post : MirOutcome → Prop}
    (Inv : α → MachineState → Prop)
    (hSetupTree : symProgExecTreeAt cfg setupCutsAt stop setupFuel (symProgEntry cfg args) =
      setupTree)
    (hSetupHolds : SymTreeHolds cfg (symEntryMemory cfg) post
      (fun s' => ∃ a, Acc R a ∧ Inv a s') env setupTree)
    (hLoop : ∀ a, Acc R a → ∀ s, Inv a s → ∃ N, ReachesDoneWithinV2026 cfg.body post N s) :
    ∃ N, ExecWithinStepsV2026 cfg.body (symValsEval env args) cfg.callees post N :=
  match reachesDoneWithin_of_reachesOrCut_exists
      (symProgExecTreeAt_sound (symMemCompat_entry cfg) hSetupTree hSetupHolds)
      (fun s' ⟨a, hAcc, hInv⟩ => hLoop a hAcc s' hInv) with
  | ⟨N, hDone⟩ => ⟨N, symProgEntry_execWithinSteps_of_reachesDone hDone⟩

/-- **Oracle-generic stateful entry bridge** (`ExecStatefulWithinStepsV2026`). -/
theorem symProgEntry_execStatefulWithinSteps_of_reachesDone {cfg : SymConfig} {mem : Memory}
    (hMem : SymStatefulMemCompat cfg mem) {args : List SymVal} {env : SymEnv}
    {post : MirOutcome → Prop} {n : Nat}
    (hR : ReachesDoneWithinV2026 cfg.body post n
      ((symProgEntry cfg args).toMachineStateOver (symStatefulInitMem cfg mem) env)) :
    ExecStatefulWithinStepsV2026 cfg.body (symValsEval env args) mem cfg.callees post n := by
  rw [symProgEntry_toMachineStateOver cfg hMem args env] at hR
  exact hR

/-- **Oracle-generic `MirWpConverges` entry bridge**. -/
theorem symProgEntry_mirWpConverges_of_reachesDone {cfg : SymConfig} {args : List SymVal}
    {env : SymEnv} {post : MirOutcome → Prop} {n : Nat}
    (hR : ReachesDoneWithinV2026 cfg.body post n
      ((symProgEntry cfg args).toMachineStateOver (symEntryMemory cfg) env)) :
    MirWpConverges cfg.body
      (initMachineStateWithCallees cfg.body (symValsEval env args) cfg.callees) post :=
  mirWpConverges_of_reachesDoneWithinV2026 (symProgEntry_execWithinSteps_of_reachesDone hR)

/-- **Oracle-generic `execStepOutcome` entry bridge**. -/
theorem symProgEntry_execStepOutcome_of_reachesDone {cfg : SymConfig} {args : List SymVal}
    {env : SymEnv} {post : MirOutcome → Prop} {n : Nat}
    (hR : ReachesDoneWithinV2026 cfg.body post n
      ((symProgEntry cfg args).toMachineStateOver (symEntryMemory cfg) env)) :
    execStepOutcome (v2026Step cfg.body) post (fun _ => False) n
      (initMachineStateWithCallees cfg.body (symValsEval env args) cfg.callees) :=
  reachesDoneWithinV2026_iff_execStepOutcome.mp (symProgEntry_execWithinSteps_of_reachesDone hR)

/-- Entry bridge to `ExecWithinStepsV2026` for site-aware cuts
(`symProgExecTreeAt`). -/
theorem symProgExecTreeAt_entry_execWithinSteps {cfg : SymConfig}
    {cutsAt : SymProg → List SymCallCut} {fuel : Nat} {args : List SymVal}
    {tree : SymPathTree} {env : SymEnv} {post : MirOutcome → Prop}
    (hTree : symProgExecTreeAt cfg cutsAt symNoStop fuel (symProgEntry cfg args) = tree)
    (hHolds : SymTreeHolds cfg (symEntryMemory cfg) post (fun _ => False) env tree) :
    ExecWithinStepsV2026 cfg.body (symValsEval env args) cfg.callees post
      (fuel + tree.maxCutSteps) :=
  symProgEntry_execWithinSteps_of_reachesDone
    (reachesOrCut_false_iff.mp (symProgExecTreeAt_sound (symMemCompat_entry cfg) hTree hHolds))

/-- Entry bridge to `ExecStatefulWithinStepsV2026` for site-aware cuts. -/
theorem symProgExecTreeAt_entry_execStatefulWithinSteps {cfg : SymConfig} {mem : Memory}
    (hMem : SymStatefulMemCompat cfg mem) {cutsAt : SymProg → List SymCallCut} {fuel : Nat}
    {args : List SymVal} {tree : SymPathTree} {env : SymEnv} {post : MirOutcome → Prop}
    (hTree : symProgExecTreeAt cfg cutsAt symNoStop fuel (symProgEntry cfg args) = tree)
    (hHolds : SymTreeHolds cfg (symStatefulInitMem cfg mem) post (fun _ => False) env tree) :
    ExecStatefulWithinStepsV2026 cfg.body (symValsEval env args) mem cfg.callees post
      (fuel + tree.maxCutSteps) :=
  symProgEntry_execStatefulWithinSteps_of_reachesDone hMem
    (reachesOrCut_false_iff.mp
      (symProgExecTreeAt_sound (symMemCompat_of_stateful hMem) hTree hHolds))

/-- Entry bridge to `ExecWithinStepsV2026` (stateless whole-function
execution on the concrete arguments denoted by the symbolic entry). -/
theorem symProgExecTree_entry_execWithinSteps {cfg : SymConfig} {cuts : List SymCallCut}
    {fuel : Nat} {args : List SymVal} {tree : SymPathTree} {env : SymEnv}
    {post : MirOutcome → Prop}
    (hTree : symProgExecTree cfg cuts fuel (symProgEntry cfg args) = tree)
    (hHolds : SymTreeHolds cfg (symEntryMemory cfg) post (fun _ => False) env tree) :
    ExecWithinStepsV2026 cfg.body (symValsEval env args) cfg.callees post
      (fuel + tree.maxCutSteps) := by
  have hR := symProgExecTree_reachesDone (symMemCompat_entry cfg) hTree hHolds
  unfold ExecWithinStepsV2026
  rw [← symProgEntry_toMachineState]
  exact hR

/-- Entry bridge to `ExecWithinStepsV2026` with an arbitrary upper bound `bound`
(`fuel + tree.maxCutSteps ≤ bound`). -/
theorem symProgExecTree_entry_execWithinSteps_of_le {cfg : SymConfig} {cuts : List SymCallCut}
    {fuel bound : Nat} {args : List SymVal} {tree : SymPathTree} {env : SymEnv}
    {post : MirOutcome → Prop} (hLe : fuel + tree.maxCutSteps ≤ bound)
    (hTree : symProgExecTree cfg cuts fuel (symProgEntry cfg args) = tree)
    (hHolds : SymTreeHolds cfg (symEntryMemory cfg) post (fun _ => False) env tree) :
    ExecWithinStepsV2026 cfg.body (symValsEval env args) cfg.callees post bound :=
  (symProgExecTree_entry_execWithinSteps hTree hHolds).mono hLe

/-- Entry bridge to `ExecStatefulWithinStepsV2026` over EVERY compatible entry
memory (`SymStatefulMemCompat`). -/
theorem symProgExecTree_entry_execStatefulWithinSteps {cfg : SymConfig} {mem : Memory}
    (hMem : SymStatefulMemCompat cfg mem) {cuts : List SymCallCut} {fuel : Nat}
    {args : List SymVal} {tree : SymPathTree} {env : SymEnv} {post : MirOutcome → Prop}
    (hTree : symProgExecTree cfg cuts fuel (symProgEntry cfg args) = tree)
    (hHolds : SymTreeHolds cfg (symStatefulInitMem cfg mem) post (fun _ => False) env tree) :
    ExecStatefulWithinStepsV2026 cfg.body (symValsEval env args) mem cfg.callees post
      (fuel + tree.maxCutSteps) := by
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
    execStepOutcome (v2026Step cfg.body) post (fun _ => False) (fuel + tree.maxCutSteps)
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
  exact ⟨fuel + tree.maxCutSteps, hE⟩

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
  exact ⟨fuel + tree.maxCutSteps, hS⟩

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
6. A 48-way symbolic `SwitchInt` is explored in one `rfl` (`canary_wide_tree`).
7. Relational (fresh-variable) contracts compose: a callee tree containing a
   nested fresh-variable cut yields a relational contract above every caller
   stack (`canaryCallChoose_relContract`); two sequential fresh-variable cuts
   with per-site fresh ids (`symProgExecTreeAt`) compose into `bump2`'s
   relational contract (`canaryBump2_relContract_fresh`), which discharges a
   root-level fresh-variable cut end to end against the trusted machine
   (`canary_dispatch_fresh_execWithinSteps`); path conditions are framed
   across fresh bindings (`canary_cond_frame`).
8. Looped callees (B2): `count_down` is contracted once with an `env`-dependent
   step budget (`canaryCountDown_depContract`) and cut in O(1) caller fuel
   (`canary_callCountDown_execWithinSteps`); clashing fresh ids are refuted
   (`canary_clashing_freshId_refuted`, `canary_framed_clashing_freshId_refuted`).
9. Caller-level loop whose body is a cut call: each iteration of `loop_call`
   is one checkpointed Stage-A tree cutting `dec`; `symProgExecTreeUntil_loop`
   closes the loop end to end for every `u8` input
   (`canary_loopCall_execWithinSteps`).
10. Quadratic nested loop cutting a looped callee with a rank-dependent budget
    (B3): `canary_loopCountDown_execWithinSteps` (`Acc`, `∃ N`) and, with the
    bound kept, `canary_loopCountDown_execWithinSteps_bound`
    (`Σ_{k ≤ n} (5 + (k * 3 + 3))` steps via `symProgExecTreeUntil_loop_var`). -/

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
`rfl` builds the tree of `dispatch` in `fuel = 4` caller steps for an
arbitrary symbolic input variable `i` and ARBITRARY basic blocks `bumpBlocks`
of the callee `bump`. Since the reduction succeeds without knowing `bumpBlocks`,
the callee's MIR body is not stepped (nor even inspected) during caller tree
construction; `bump2`'s nine-step body is skipped in one node as well. -/
theorem canary_dispatch_tree (bumpBlocks : List BasicBlockData) (i : Nat) :
    symProgExecTree (canaryCfgWith bumpBlocks) [canaryBumpCut, canaryBump2Cut] 4
        (symProgEntry (canaryCfgWith bumpBlocks) [.scalar (canaryIn i)]) =
      canaryDispatchTree (canaryBumpBodyWith bumpBlocks) (canaryIn i) := rfl

set_option maxHeartbeats 4000 in
/-- The same tree through the dense `SymBlockCtx` block lookup. -/
theorem canary_dispatch_treeWith (i : Nat) :
    symProgExecTreeWith canaryCfg (SymBlockCtx.ofBody canaryCfg.body)
        [canaryBumpCut, canaryBump2Cut] symNoStop 4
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
      trivial (condsStatic_sound rfl env) (.ret trivial ⟨_, rfl⟩)
  · intro hEdge
    have hOne : env 0 = 1 := hEdge.1
    exact SymTreeHolds.of_certCut _ (check := fun n => Nat.beq n 1) (cert := env 0)
      (fun h => hNe (Nat.eq_of_beq_eq_true h))
      (BoolCertCut.seal _ _ ((congrArg (fun n => Nat.beq n 1) hOne).trans rfl))
  · intro _
    exact SymTreeHolds.callCut_of_contract (canaryBump2_contract hMem (canaryIn 0)) rfl rfl
      trivial (condsStatic_sound rfl env) (.ret trivial ⟨_, rfl⟩)

/-- **End-to-end canary against the trusted machine**: for every `u8` input
other than `1`, the unmodified `V2026_06_01` semantics runs `dispatch` (linked
against `bump` and `bump2`) to a normal scalar return within `4 + 9 = 13` steps. -/
theorem canary_dispatch_execWithinSteps (n : Nat) (hn : n ≠ 1) :
    ExecWithinStepsV2026 canaryDispatchBody [.scalar ⟨n, 1⟩]
      [canaryBumpBody, canaryBump2Body] canaryPost 13 :=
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
    [canaryBumpCut, canaryBump2Cut] 4 [.scalar (canaryIn 0)] _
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
    rfl rfl [canaryBumpCut, canaryBump2Cut] 4 [.scalar (canaryIn 0)] _
    (canary_dispatch_tree canaryBumpBlocks 0)
    (fun _ _ hPre =>
      match hPre with
      | ⟨hMem, n, hn, hargs⟩ =>
        ⟨hMem, fun _ => n, hargs.symm,
          canary_dispatch_holds (symMemCompat_of_stateful hMem) (fun _ => n) hn⟩)

/-! ### O(1) caller fuel with symbolic / large callee step counts -/

def canaryBumpCutSteps (k : Nat) : SymCallCut :=
  { callee := "canary::bump"
    typeArgs := some []
    tyFuel := 1
    arity := 1
    summary := fun args =>
      match canaryOneScalarArg args with
      | some x => some { ret := .scalar (canaryBumpOut x), pre := canaryBumpPre x, steps := k }
      | none => none }

def canaryBump2CutSteps (k : Nat) : SymCallCut :=
  { callee := "canary::bump2"
    typeArgs := none
    tyFuel := 0
    arity := 1
    summary := fun args =>
      match canaryOneScalarArg args with
      | some x =>
        some { ret := .scalar (canaryBumpOut (canaryBumpOut x))
               pre := canaryBumpPre x ++ canaryBumpPre (canaryBumpOut x)
               steps := k }
      | none => none }

set_option maxHeartbeats 4000 in
/-- **Symbolic callee-step scaling canary**: even for ARBITRARY symbolic callee
step budgets `k1 k2 : Nat` (e.g., a loop callee taking `10000` or `4 * n + 3`
steps) and ARBITRARY opaque callee blocks `bumpBlocks`, Stage A cuts BOTH calls
in `fuel = 4` caller steps by one `rfl`, never falling through into stepping
callee MIR, and `maxCutSteps` reduces symbolically to `natMax k1 (natMax 0 k2)`. -/
theorem canary_dispatch_symbolic_steps_tree (bumpBlocks : List BasicBlockData)
    (i k1 k2 : Nat) :
    let tree := symProgExecTree (canaryCfgWith bumpBlocks)
      [canaryBumpCutSteps k1, canaryBump2CutSteps k2] 4
      (symProgEntry (canaryCfgWith bumpBlocks) [.scalar (canaryIn i)])
    tree.maxCutSteps = natMax k1 (natMax 0 (natMax k2 0)) := rfl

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
/-- Stage A with only `bump` cut (`fuel = 9` caller steps, `maxCutSteps = 4`),
for an arbitrary symbolic input variable. -/
theorem canary_dispatch_nested_tree (i : Nat) :
    symProgExecTree canaryCfg [canaryBumpCut] 9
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
      trivial (condsStatic_sound rfl env) (.ret trivial ⟨_, rfl⟩)
  · intro _
    exact .ret trivial ⟨_, rfl⟩
  · intro _
    exact SymTreeHolds.callCut_of_contract (canaryBump_contract hMem (canaryIn 0)) rfl rfl
      trivial (condsStatic_sound rfl env)
      (SymTreeHolds.callCut_of_contract
        (canaryBump_contract hMem (canaryBumpOut (canaryIn 0))) rfl rfl
        trivial (condsStatic_sound rfl env)
        (.ret trivial ⟨_, rfl⟩))

/-- End-to-end over the trusted machine for EVERY `u8` input, through cuts at
both stack depths (`9 + 4 = 13` steps). -/
theorem canary_dispatch_nested_execWithinSteps (n : Nat) :
    ExecWithinStepsV2026 canaryDispatchBody [.scalar ⟨n, 1⟩]
      [canaryBumpBody, canaryBump2Body] canaryPost 13 :=
  symProgExecTree_entry_execWithinSteps (cfg := canaryCfg) (env := fun _ => n)
    (canary_dispatch_nested_tree 0)
    (canary_dispatch_nested_holds (symMemCompat_entry canaryCfg) (fun _ => n))

/-! ### Forged, non-terminating, frame-mutating, and under-budget summaries refuted -/

/-- `bump(b)` entered from `dispatch`'s `b = 0` arm. -/
def canaryForgedEntry : SymProg :=
  symCalleeEntry canaryBumpBody [.scalar (canaryIn 0)] [canarySaved 1 (canaryIn 0)]

/-- Continuation of a FORGED summary claiming `bump(b) = b`. -/
def canaryForgedCont : SymProg :=
  canaryAfterCall (canaryIn 0) (.scalar (canaryIn 0))

/-- Continuation of a FORGED summary mutating the caller's unmodified local `_1`. -/
def canaryForgedMutatedCont : SymProg :=
  { frame := { blockIdx := 4, stmtIdx := 0
               locals := [ .init (.scalar (canaryBumpOut (canaryIn 0)))
                         , .init (.scalar (.const ⟨99, 1⟩)) ] }
    stack := []
    active := some canaryDispatchBody }

/-- The real state one step into `bump` (after its assignment). -/
def canaryRealMid : SymProg :=
  { frame := { blockIdx := 0, stmtIdx := 1
               locals := [ .init (.scalar (canaryBumpOut (canaryIn 0)))
                         , .init (.scalar (canaryIn 0)) ] }
    stack := [canarySaved 1 (canaryIn 0)]
    active := some canaryBumpBody }

/-- **Anti-forgery canary**: the `SymCallExec` obligation of the forged summary
`bump(b) = b` is REFUTED on input `b = 0`, for every choice of post-call
environment. -/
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

/-- **Anti-forgery (frame preservation)**: a forged continuation mutating the
caller's untouched local `_1` is REFUTED for every post-call environment. -/
theorem canary_frame_mutation_refuted (env' : SymEnv) :
    ¬ SymCallExec canaryCfg (symEntryMemory canaryCfg) (fun _ => 0) env'
        canaryForgedEntry canaryForgedMutatedCont 2 := by
  intro ⟨j, hj, hSteps⟩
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
    have hStk := congrArg (fun s : MachineState => s.memory.callStack) h
    cases hStk
  | 1, _, hS =>
    have h := StepsToV2026.deterministic hS hReal1
    have hStk := congrArg (fun s : MachineState => s.memory.callStack) h
    cases hStk
  | 2, _, hS =>
    have h := StepsToV2026.deterministic hS hReal2
    have hLoc := congrArg (fun s : MachineState => s.frame.locals) h
    injection hLoc with _ hRest
    injection hRest with h1 _
    injection h1 with h1
    injection h1 with h1
    injection h1 with hBits _
    exact absurd hBits (by decide)
  | j + 3, hj, _ =>
    exact Nat.not_succ_le_zero j (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hj))

/-- **Anti-forgery (step budget)**: an under-budget summary claiming 2-step
`bump` finishes in `steps = 1` is REFUTED. -/
theorem canary_underbudget_summary_refuted (env' : SymEnv) :
    ¬ SymCallExec canaryCfg (symEntryMemory canaryCfg) (fun _ => 0) env'
        canaryForgedEntry
        (canaryAfterCall (canaryIn 0) (.scalar (canaryBumpOut (canaryIn 0)))) 1 := by
  intro ⟨j, hj, hSteps⟩
  have hMem := symMemCompat_entry canaryCfg
  have hc : condsHold (fun _ => 0) (canaryBumpPre (canaryIn 0)) := condsStatic_sound rfl _
  have hRun1 : symProgRunSteps canaryCfg 1 canaryForgedEntry =
      .step canaryRealMid (canaryBumpPre (canaryIn 0)) := rfl
  have hReal1 := symProgRunSteps_sound_over canaryCfg hMem (fun _ => 0) 1 hRun1 hc
  match j, hj, hSteps with
  | 0, _, hS =>
    have h := StepsToV2026.deterministic hS (StepsToV2026.refl _)
    have hStk := congrArg (fun s : MachineState => s.memory.callStack) h
    cases hStk
  | 1, _, hS =>
    have h := StepsToV2026.deterministic hS hReal1
    have hStk := congrArg (fun s : MachineState => s.memory.callStack) h
    cases hStk
  | j + 2, hj, _ =>
    exact Nat.not_succ_le_zero j (Nat.le_of_succ_le_succ hj)

/-- Diverging callee `fn spin(x: u8) -> u8 { loop {} }`. -/
def canarySpinBody : CapturedMir :=
  { defPath := "canary::spin"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [canaryDecl "_0", canaryDecl "x"]
    basicBlocks :=
      [ { statements := []
          terminator := canaryTerm (.goto 0)
          isCleanup := false } ]
    fnAbi := canaryFnAbi
    layouts := canaryLayouts
    allocations := [] }

def canarySpinCfg : SymConfig := { body := canaryDispatchBody, callees := [canarySpinBody] }

def canarySpinEntry : SymProg :=
  symCalleeEntry canarySpinBody [.scalar (canaryIn 0)] [canarySaved 1 (canaryIn 0)]

private theorem canarySpin_steps_loop (k : Nat) (env : SymEnv) :
    StepsToV2026 canarySpinCfg.body k
      (canarySpinEntry.toMachineStateOver (symEntryMemory canarySpinCfg) env)
      (canarySpinEntry.toMachineStateOver (symEntryMemory canarySpinCfg) env) := by
  induction k with
  | zero => exact StepsToV2026.refl _
  | succ k ih =>
    have h1 : symProgStep canarySpinCfg canarySpinEntry = .step canarySpinEntry [] := rfl
    exact StepsToV2026.step
      (symProgStep_v2026_sound_over (symMemCompat_entry canarySpinCfg) h1 env trivial) ih

/-- **Anti-forgery (non-termination)**: a diverging callee has NO `SymCallExec`
derivation for ANY step budget `k`, ANY environment, and ANY return value. -/
theorem canary_nonterm_summary_refuted (k : Nat) (env env' : SymEnv) (ret : SymVal) :
    ¬ SymCallExec canarySpinCfg (symEntryMemory canarySpinCfg) env env'
        canarySpinEntry (canaryAfterCall (canaryIn 0) ret) k := by
  intro ⟨j, _, hSteps⟩
  have hEq := StepsToV2026.deterministic hSteps (canarySpin_steps_loop j env)
  have hStk := congrArg (fun s : MachineState => s.memory.callStack) hEq
  cases hStk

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
/-- Stage A with a checkpoint (`fuel = 3` caller steps): plain successors
(the `goto bb4`) and call-cut continuations (returns into `bb4`) both end at
the checkpoint. -/
theorem canary_dispatch_checkpoint_tree (i : Nat) :
    symProgExecTreeUntil canaryCfg [canaryBumpCut, canaryBump2Cut] canaryAtJoin 3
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
`u8` input, within `3 + 9 + 1 = 13` steps. -/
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
      trivial (condsStatic_sound rfl _)
      (.cont trivial (canaryJoin_returns hMem _ _ true _))
  · intro _
    exact .cont trivial (canaryJoin_returns hMem _ _ false _)
  · intro _
    exact SymTreeHolds.callCut_of_contract (canaryBump2_contract hMem (canaryIn 0)) rfl rfl
      trivial (condsStatic_sound rfl _)
      (.cont trivial (canaryJoin_returns hMem _ _ true _))

/-! ### Branching + nested-cut callee (`symCalleeContract_of_tree` & `SymRelCalleeContract`) -/

/-- Branching callee invoking `bump` on one arm and inline `x ^ 1` on the
other: `fn choose_bump(x: u8) -> u8 { match x { 0 => bump(x), _ => x ^ 1 } }`. -/
def canaryChooseBumpBody : CapturedMir :=
  { defPath := "canary::choose_bump"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [canaryDecl "_0", canaryDecl "x"]
    basicBlocks :=
      [ { statements := []
          terminator := canaryTerm (.switchInt (.copy (canaryLocalPlace 1))
            { branches := [(0, 1)], otherwise := 2 })
          isCleanup := false }
      , { statements := []
          terminator := canaryCall "canary::bump" (.copy (canaryLocalPlace 1)) 0 3
          isCleanup := false }
      , { statements :=
            [ canaryStmt (.assign (canaryLocalPlace 0)
                (.binaryOp .bitXor (.copy (canaryLocalPlace 1)) (canaryConstU8 1))) ]
          terminator := canaryTerm (.goto 3)
          isCleanup := false }
      , { statements := []
          terminator := canaryTerm .return_
          isCleanup := false } ]
    fnAbi := canaryFnAbi
    layouts := canaryLayouts
    allocations := [] }

/-- Caller invoking `choose_bump` (cut with fresh return variable `var 1 1`)
and returning `res`. -/
def canaryCallChooseBody : CapturedMir :=
  { defPath := "canary::call_choose"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [canaryDecl "_0", canaryDecl "x"]
    basicBlocks :=
      [ { statements := []
          terminator := canaryCall "canary::choose_bump" (.copy (canaryLocalPlace 1)) 0 1
          isCleanup := false }
      , { statements := []
          terminator := canaryTerm .return_
          isCleanup := false } ]
    fnAbi := canaryFnAbi
    layouts := canaryLayouts
    allocations := [] }

def canaryChooseCfg : SymConfig :=
  { body := canaryCallChooseBody, callees := [canaryBumpBody, canaryChooseBumpBody] }

def canaryChooseSavedBump (x : SymScalar) : SymSaved :=
  { callerBody := canaryChooseBumpBody
    frame := { blockIdx := 1, stmtIdx := 0, locals := [.uninit, .init (.scalar x)] }
    destination := canaryLocalPlace 0
    returnTarget := 3
    returnUnwind := .continue_ }

def canaryChooseAfterBump (x : SymScalar) : SymProg :=
  { frame := { blockIdx := 3, stmtIdx := 0
               locals := [.init (.scalar (canaryBumpOut x)), .init (.scalar x)] }
    stack := []
    active := some canaryChooseBumpBody }

def canaryChooseTree (x : SymScalar) : SymPathTree :=
  .branch
    [ (.switchBranchEq x 0 [],
        .callCut
          { callee := "canary::bump", args := [.scalar x], ret := .scalar (canaryBumpOut x)
            pre := canaryBumpPre x, steps := 2
            entry := symCalleeEntry canaryBumpBody [.scalar x] [canaryChooseSavedBump x]
            cont := canaryChooseAfterBump x }
          []
          (.ret (.scalar (canaryBumpOut x)) (canaryChooseAfterBump x) []))
    , (.switchBranchOtherwise x [0],
        .ret (.scalar (canaryBumpOut x))
          { frame := { blockIdx := 3, stmtIdx := 0
                       locals := [.init (.scalar (canaryBumpOut x)), .init (.scalar x)] }
            stack := []
            active := some canaryChooseBumpBody }
          (canaryBumpPre x)) ]
    []

set_option maxHeartbeats 4000 in
/-- Stage A of the branching callee `choose_bump` itself cuts `bump` (never
inlining `bump`). -/
theorem canaryChoose_tree (i : Nat) :
    symProgExecTree canaryChooseCfg [canaryBumpCut] 4
        (symCalleeEntry canaryChooseBumpBody [.scalar (canaryIn i)] []) =
      canaryChooseTree (canaryIn i) := rfl

/-- `bump` contract under `canaryChooseCfg`. -/
theorem canaryChoose_bump_contract {base : Memory} (hMem : SymMemCompat canaryChooseCfg base)
    (x : SymScalar) :
    SymCalleeContract canaryChooseCfg base canaryBumpBody [.scalar x] (canaryBumpPre x)
      (.scalar (canaryBumpOut x)) 2 :=
  symCalleeContract_of_run hMem (rfl : symProgRunSteps canaryChooseCfg 2
    (symCalleeEntry canaryBumpBody [.scalar x] []) =
    .ret (.scalar (canaryBumpOut x)) (canaryBumpFin x) (canaryBumpPre x))

/-- **Branching + nested-cut callee contract (`symCalleeContract_of_tree`)**:
derived from `choose_bump`'s branching Stage-A tree whose arm cuts `bump`
(4 + 2 = 6 steps). -/
theorem canaryChoose_contract {base : Memory} (hMem : SymMemCompat canaryChooseCfg base) :
    SymCalleeContract canaryChooseCfg base canaryChooseBumpBody [.scalar (canaryIn 0)]
      (canaryBumpPre (canaryIn 0)) (.scalar (canaryBumpOut (canaryIn 0))) 6 := by
  refine symCalleeContract_of_tree hMem (canaryChoose_tree 0) (fun env _ _ hPre => ?_)
  refine .branch trivial (symAltsHold_cons ?_ (symAltsHold_cons ?_ symAltsHold_nil))
  · intro _
    exact SymTreeFramedHolds.callCut_of_contract (canaryChoose_bump_contract hMem (canaryIn 0))
      rfl rfl trivial hPre (.ret trivial rfl)
  · intro _
    exact .ret hPre rfl

/-- **Relational callee contract (`symRelCalleeContract_of_tree`)**: abstracts
`choose_bump(x)` by its relational postcondition `retBits = (x ^ 1).bits`
(width 1 byte), ready for fresh-variable caller cuts. -/
theorem canaryChoose_relContract {base : Memory} (hMem : SymMemCompat canaryChooseCfg base) :
    SymRelCalleeContract canaryChooseCfg base canaryChooseBumpBody [.scalar (canaryIn 0)]
      (canaryBumpPre (canaryIn 0)) 1
      (fun env bits => bits = ((canaryBumpOut (canaryIn 0)).eval env).bits) 6 := by
  refine symRelCalleeContract_of_tree hMem (canaryChoose_tree 0) (fun env _ _ hPre => ?_)
  refine .branch trivial (symAltsHold_cons ?_ (symAltsHold_cons ?_ symAltsHold_nil))
  · intro _
    exact SymTreeFramedHolds.callCut_of_contract (canaryChoose_bump_contract hMem (canaryIn 0))
      rfl rfl trivial hPre (.ret trivial ⟨(canaryBumpOut (canaryIn 0)).eval env, rfl, rfl, rfl⟩)
  · intro _
    exact .ret hPre ⟨(canaryBumpOut (canaryIn 0)).eval env, rfl, rfl, rfl⟩

/-- Fresh-variable call cut for `choose_bump`: returns fresh `var 1 1` instead
of expanding `x ^ 1` into the caller's symbolic state. -/
def canaryChooseFreshCut : SymCallCut :=
  { callee := "canary::choose_bump"
    typeArgs := some []
    tyFuel := 1
    arity := 1
    summary := fun args =>
      match canaryOneScalarArg args with
      | some x => some { ret := .scalar (.var 1 1), pre := canaryBumpPre x, steps := 6 }
      | none => none }

def canaryCallChooseSaved (x : SymScalar) : SymSaved :=
  { callerBody := canaryCallChooseBody
    frame := { blockIdx := 0, stmtIdx := 0, locals := [.uninit, .init (.scalar x)] }
    destination := canaryLocalPlace 0
    returnTarget := 1
    returnUnwind := .continue_ }

def canaryCallChooseAfter (x : SymScalar) : SymProg :=
  { frame := { blockIdx := 1, stmtIdx := 0
               locals := [.init (.scalar (.var 1 1)), .init (.scalar x)] }
    stack := []
    active := some canaryCallChooseBody }

def canaryCallChooseTree (x : SymScalar) : SymPathTree :=
  .callCut
    { callee := "canary::choose_bump", args := [.scalar x], ret := .scalar (.var 1 1)
      pre := canaryBumpPre x, steps := 6
      entry := symCalleeEntry canaryChooseBumpBody [.scalar x] [canaryCallChooseSaved x]
      cont := canaryCallChooseAfter x }
    []
    (.ret (.scalar (.var 1 1)) (canaryCallChooseAfter x) [])

set_option maxHeartbeats 2000 in
/-- Caller Stage A cuts `choose_bump` into fresh variable `var 1 1` in `fuel = 2`. -/
theorem canary_callChoose_tree :
    symProgExecTree canaryChooseCfg [canaryChooseFreshCut] 2
        (symProgEntry canaryChooseCfg [.scalar (canaryIn 0)]) =
      canaryCallChooseTree (canaryIn 0) := rfl

set_option maxHeartbeats 5000 in
/-- **End-to-end 3-level modular + fresh-variable canary**: `call_choose` cuts
branching `choose_bump` with fresh variable `var 1 1` (discharged via
`callCut_of_relContract` + `canaryChoose_relContract`), while `choose_bump`
itself cut `bump` — proving the exact return bits `n ^ 1` against the real
`V2026_06_01` machine (`2 + 6 = 8` steps). -/
theorem canary_callChoose_execWithinSteps (n : Nat) :
    ExecWithinStepsV2026 canaryCallChooseBody [.scalar ⟨n, 1⟩]
      [canaryBumpBody, canaryChooseBumpBody]
      (mirNormalPost (fun v _ =>
        v = .scalar ((canaryBumpOut (canaryIn 0)).eval (fun _ => n)))) 8 := by
  refine symProgExecTree_entry_execWithinSteps (cfg := canaryChooseCfg) (env := fun _ => n)
    canary_callChoose_tree ?_
  refine SymTreeHolds.callCut_of_relContract (freshId := 1) (retWidth := 1)
    (canaryChoose_relContract (symMemCompat_entry canaryChooseCfg))
    rfl rfl rfl rfl rfl trivial (condsStatic_sound rfl _) (condsStatic_sound rfl _)
    (fun retBits hRel => ?_)
  refine .ret trivial ?_
  show Value.scalar ⟨symEnvUpdate (fun _ => n) 1 retBits 1, 1⟩ =
    Value.scalar ((canaryBumpOut (canaryIn 0)).eval (fun _ => n))
  rw [symEnvUpdate_self, hRel]
  have hW : ((canaryBumpOut (canaryIn 0)).eval (fun _ => n)).sizeBytes = 1 :=
    SymScalar.sizeBytes_of_staticWidth rfl _
  revert hW
  generalize (canaryBumpOut (canaryIn 0)).eval (fun _ => n) = sc
  intro hW
  cases sc with
  | mk bits sz =>
    dsimp only at hW
    subst hW
    rfl

/-! ### Compositional relational contracts (nested fresh-variable cut in a callee) -/

set_option maxHeartbeats 2000 in
/-- Stage A of `call_choose` entered as a CALLEE (empty own stack) cuts
`choose_bump` into the fresh variable `var 1 1`. -/
theorem canary_callChooseCallee_tree :
    symProgExecTree canaryChooseCfg [canaryChooseFreshCut] 2
        (symCalleeEntry canaryCallChooseBody [.scalar (canaryIn 0)] []) =
      canaryCallChooseTree (canaryIn 0) := rfl

set_option maxHeartbeats 5000 in
/-- **Relational contracts compose**: a relational `SymRelCalleeContract` for
`call_choose` is derived from its own callee tree, whose nested call to
`choose_bump` is itself cut by a FRESH VARIABLE and discharged from
`choose_bump`'s relational contract (`SymTreeFramedHolds.callCut_of_relContract`
over every closed outer stack). The resulting contract holds above ANY caller
frame and stack (even ones mentioning variable id `1`), within `2 + 6 = 8`
trusted steps. -/
theorem canaryCallChoose_relContract {base : Memory}
    (hMem : SymMemCompat canaryChooseCfg base) :
    SymRelCalleeContract canaryChooseCfg base canaryCallChooseBody [.scalar (canaryIn 0)]
      (canaryBumpPre (canaryIn 0)) 1
      (fun env bits => bits = ((canaryBumpOut (canaryIn 0)).eval env).bits) 8 := by
  refine symRelCalleeContract_of_tree hMem canary_callChooseCallee_tree
    (fun env below hClosed hPre => ?_)
  refine SymTreeFramedHolds.callCut_of_relContract (freshId := 1) (retWidth := 1) hClosed
    (canaryChoose_relContract hMem) rfl rfl rfl rfl rfl trivial hPre hPre
    (fun retBits hRel => ?_)
  refine .ret trivial ⟨⟨retBits, 1⟩, ?_, rfl, hRel⟩
  show Value.scalar ⟨symEnvUpdate env 1 retBits 1, 1⟩ = Value.scalar ⟨retBits, 1⟩
  rw [symEnvUpdate_self]

/-! ### Sequential fresh-variable cuts with site-aware fresh ids (`symProgExecTreeAt`) -/

/-- Site-aware fresh-variable cut of `bump`: the fresh return variable id is
`10 + blockIdx` of the calling frame, so the two `bump` call sites of `bump2`
(blocks `0` and `1`) bind DISTINCT fresh variables `var 10 1` and `var 11 1`. -/
def canaryBumpFreshCutsAt (p : SymProg) : List SymCallCut :=
  [ { callee := "canary::bump"
      typeArgs := some []
      tyFuel := 1
      arity := 1
      summary := fun args =>
        match canaryOneScalarArg args with
        | some x =>
          some { ret := .scalar (.var (10 + p.frame.blockIdx) 1), pre := canaryBumpPre x
                 steps := 2 }
        | none => none } ]

/-- `bump2` entered as a callee with both `bump` calls cut by fresh variables:
the second call's argument is the first call's fresh variable. -/
def canaryBump2FreshTree (b : SymScalar) : SymPathTree :=
  .callCut
    { callee := "canary::bump", args := [.scalar b], ret := .scalar (.var 10 1)
      pre := canaryBumpPre b, steps := 2
      entry := symCalleeEntry canaryBumpBody [.scalar b] [canarySavedInBump2First b]
      cont :=
        { frame := { blockIdx := 1, stmtIdx := 0
                     locals := [.uninit, .init (.scalar b), .init (.scalar (.var 10 1))] }
          stack := []
          active := some canaryBump2Body } }
    []
    (.callCut
      { callee := "canary::bump", args := [.scalar (.var 10 1)], ret := .scalar (.var 11 1)
        pre := canaryBumpPre (.var 10 1), steps := 2
        entry := symCalleeEntry canaryBumpBody [.scalar (.var 10 1)]
          [ { callerBody := canaryBump2Body
              frame := { blockIdx := 1, stmtIdx := 0
                         locals := [.uninit, .init (.scalar b), .init (.scalar (.var 10 1))] }
              destination := canaryLocalPlace 0
              returnTarget := 2
              returnUnwind := .continue_ } ]
        cont :=
          { frame := { blockIdx := 2, stmtIdx := 0
                       locals := [ .init (.scalar (.var 11 1)), .init (.scalar b)
                                 , .init (.scalar (.var 10 1)) ] }
            stack := []
            active := some canaryBump2Body } }
      []
      (.ret (.scalar (.var 11 1))
        { frame := { blockIdx := 2, stmtIdx := 1
                     locals := [.init (.scalar (.var 11 1)), .init (.scalar b), .dead] }
          stack := []
          active := some canaryBump2Body }
        []))

set_option maxHeartbeats 4000 in
/-- Stage A with site-aware cuts: one `rfl`, two distinct fresh variables. -/
theorem canaryBump2_fresh_tree (i : Nat) :
    symProgExecTreeAt canaryCfg canaryBumpFreshCutsAt symNoStop 5
        (symCalleeEntry canaryBump2Body [.scalar (canaryIn i)] []) =
      canaryBump2FreshTree (canaryIn i) := rfl

/-- Relational `bump` contract obtained from the functional one
(`SymCalleeContract.to_relContract`). -/
theorem canaryBump_relContract {base : Memory} (hMem : SymMemCompat canaryCfg base) (i : Nat) :
    SymRelCalleeContract canaryCfg base canaryBumpBody [.scalar (canaryIn i)]
      (canaryBumpPre (canaryIn i)) 1
      (fun env bits => bits = ((canaryBumpOut (canaryIn i)).eval env).bits) 2 :=
  (canaryBump_contract hMem (canaryIn i)).to_relContract
    (fun env => SymScalar.sizeBytes_of_staticWidth rfl env)

set_option maxHeartbeats 5000 in
/-- **Two sequential fresh-variable cuts on one path, composed into a
relational contract**: `bump2`'s relational contract `ret = (x ^ 1) ^ 1` is
derived from its site-aware tree; each `bump` call is discharged from the
relational `bump` contract under a growing environment (`var 10`, then
`var 11`), and the second cut's hypothesis about `var 10` is transported by
the frame lemmas. Holds above ANY caller stack within `5 + 4 = 9` steps. -/
theorem canaryBump2_relContract_fresh {base : Memory} (hMem : SymMemCompat canaryCfg base) :
    SymRelCalleeContract canaryCfg base canaryBump2Body [.scalar (canaryIn 0)]
      (canaryBumpPre (canaryIn 0)) 1
      (fun env bits =>
        bits = ((canaryBumpOut (canaryBumpOut (canaryIn 0))).eval env).bits) 9 := by
  refine symRelCalleeContract_of_treeCore hMem _ (canaryBump2_fresh_tree 0)
    (fun env below hClosed hPre => ?_)
  refine SymTreeFramedHolds.callCut_of_relContract (freshId := 10) (retWidth := 1) hClosed
    (canaryBump_relContract hMem 0) rfl rfl rfl rfl rfl trivial hPre hPre (fun r1 h1 => ?_)
  refine SymTreeFramedHolds.callCut_of_relContract (freshId := 11) (retWidth := 1) hClosed
    (canaryBump_relContract hMem 10) rfl rfl rfl rfl rfl trivial (condsStatic_sound rfl _)
    (condsStatic_sound rfl _) (fun r2 h2 => ?_)
  refine .ret trivial ⟨⟨r2, 1⟩, ?_, rfl, ?_⟩
  · show Value.scalar ⟨symEnvUpdate (symEnvUpdate env 10 r1) 11 r2 11, 1⟩ =
      Value.scalar ⟨r2, 1⟩
    rw [symEnvUpdate_self]
  · have hW : ((canaryBumpOut (canaryIn 0)).eval env).sizeBytes = 1 :=
      SymScalar.sizeBytes_of_staticWidth rfl env
    have hV : (canaryIn 10).eval (symEnvUpdate env 10 r1) =
        (canaryBumpOut (canaryIn 0)).eval env := by
      show (⟨symEnvUpdate env 10 r1 10, 1⟩ : ScalarInt) = _
      rw [symEnvUpdate_self, h1]
      revert hW
      generalize (canaryBumpOut (canaryIn 0)).eval env = sc
      intro hW
      cases sc with
      | mk bits sz =>
        dsimp only at hW
        subst hW
        rfl
    rw [h2, SymScalar.eval_binOp, SymScalar.eval_binOp (a := canaryBumpOut (canaryIn 0)), hV,
      SymScalar.eval_const (symEnvUpdate env 10 r1), SymScalar.eval_const env]

/-- Root-level cut of `bump2` by the fresh variable `var 20 1`. -/
def canaryBump2FreshCut : SymCallCut :=
  { callee := "canary::bump2"
    typeArgs := none
    tyFuel := 0
    arity := 1
    summary := fun args =>
      match canaryOneScalarArg args with
      | some x => some { ret := .scalar (.var 20 1), pre := canaryBumpPre x, steps := 9 }
      | none => none }

/-- Tree of `dispatch` with `bump` cut functionally and `bump2` cut by a fresh
variable. -/
def canaryDispatchFreshTree (b : SymScalar) : SymPathTree :=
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
        .callCut
          { callee := "canary::bump2", args := [.scalar b], ret := .scalar (.var 20 1)
            pre := canaryBumpPre b, steps := 9
            entry := symCalleeEntry canaryBump2Body [.scalar b] [canarySaved 3 b]
            cont := canaryAfterCall b (.scalar (.var 20 1)) }
          []
          (.ret (.scalar (.var 20 1)) (canaryAfterCall b (.scalar (.var 20 1))) [])) ]
    []

set_option maxHeartbeats 4000 in
theorem canary_dispatch_fresh_tree (i : Nat) :
    symProgExecTree canaryCfg [canaryBumpCut, canaryBump2FreshCut] 4
        (symProgEntry canaryCfg [.scalar (canaryIn i)]) =
      canaryDispatchFreshTree (canaryIn i) := rfl

set_option maxHeartbeats 5000 in
/-- **End-to-end three-level relational chain against the trusted machine**:
`dispatch` cuts `bump2` by a fresh variable, discharged from the relational
contract `canaryBump2_relContract_fresh`, which was itself derived through two
sequential fresh-variable cuts of `bump`. On inputs other than `0` and `1` the
real `V2026_06_01` machine returns exactly the bits of `(n ^ 1) ^ 1`, within
`4 + 9 = 13` steps. -/
theorem canary_dispatch_fresh_execWithinSteps (n : Nat) :
    ExecWithinStepsV2026 canaryDispatchBody [.scalar ⟨n, 1⟩]
      [canaryBumpBody, canaryBump2Body]
      (mirNormalPost (fun v _ => ∃ sc : ScalarInt, v = .scalar sc ∧
        (n ≠ 0 → n ≠ 1 →
          sc.bits = ((canaryBumpOut (canaryBumpOut (canaryIn 0))).eval (fun _ => n)).bits)))
      13 := by
  refine symProgExecTree_entry_execWithinSteps (cfg := canaryCfg) (env := fun _ => n)
    (canary_dispatch_fresh_tree 0) ?_
  refine .branch trivial
    (symAltsHold_cons ?_ (symAltsHold_cons ?_ (symAltsHold_cons ?_ symAltsHold_nil)))
  · intro hEdge
    exact SymTreeHolds.callCut_of_contract
      (canaryBump_contract (symMemCompat_entry canaryCfg) (canaryIn 0)) rfl rfl
      trivial (condsStatic_sound rfl _)
      (.ret trivial ⟨_, rfl, fun h0 _ => False.elim (h0 hEdge.1)⟩)
  · intro hEdge
    exact .ret trivial ⟨_, rfl, fun _ h1 => False.elim (h1 hEdge.1)⟩
  · intro _
    refine SymTreeHolds.callCut_of_relContract (freshId := 20) (retWidth := 1)
      (canaryBump2_relContract_fresh (symMemCompat_entry canaryCfg)) rfl rfl rfl rfl rfl
      trivial (condsStatic_sound rfl _) (condsStatic_sound rfl _) (fun retBits hRel => ?_)
    refine .ret trivial ⟨⟨retBits, 1⟩, ?_, fun _ _ => hRel⟩
    show Value.scalar ⟨symEnvUpdate (fun _ => n) 20 retBits 20, 1⟩ =
      Value.scalar ⟨retBits, 1⟩
    rw [symEnvUpdate_self]

/-- Path-condition frame canary: a condition on `var 0` survives binding the
fresh variable `var 20`, while a condition mentioning `var 20` is rejected by
the syntactic freshness check. -/
theorem canary_cond_frame (env : SymEnv) (bits : Nat) :
    ((SymCond.switchBranchOtherwise (canaryIn 0) [0, 1]).holds (symEnvUpdate env 20 bits) ↔
        (SymCond.switchBranchOtherwise (canaryIn 0) [0, 1]).holds env) ∧
      symCondVarUnused 20 (.assertHolds (canaryIn 20) true) = false :=
  ⟨symCond_holds_update_unused env 20 bits _ rfl, rfl⟩

/-! ### Non-empty `typeArgs` monomorphization cut discrimination (`MirTyEqV2026`) -/

def canaryPolyFnOp (path : DefPath) (typeArgs : List RigidTy) : Operand :=
  .constant { ty := { kind := .fnDef path typeArgs, layoutIdx := 0 }, val := .zeroSized }

/-- Polymorphic callee `fn poly_id<T>(x: u8) -> u8 { x }` carrying one generic
type parameter so `lookupCallee` instantiates distinct monomorphizations. -/
def canaryPolyIdBody : CapturedMir :=
  { defPath := "canary::poly_id"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [canaryDecl "_0", canaryDecl "x"]
    basicBlocks :=
      [ { statements :=
            [canaryStmt (.assign (canaryLocalPlace 0) (.use (.copy (canaryLocalPlace 1))))]
          terminator := canaryTerm .return_
          isCleanup := false } ]
    fnAbi := canaryFnAbi
    layouts := canaryLayouts
    allocations := []
    typeParamCount := 1
    genericParams := [{ idx := 0, name := "T" }] }

/-- Caller branching on `b`: arm `0` calls `poly_id::<&u8>`, otherwise calls
`poly_id::<&mut u8>`. -/
def canaryPolyCallerBody : CapturedMir :=
  { defPath := "canary::poly_caller"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [canaryDecl "_0", canaryDecl "b"]
    basicBlocks :=
      [ { statements := []
          terminator := canaryTerm (.switchInt (.copy (canaryLocalPlace 1))
            { branches := [(0, 1)], otherwise := 2 })
          isCleanup := false }
      , { statements := []
          terminator := canaryTerm (.call
            (canaryPolyFnOp "canary::poly_id" [.ref .not (.uint .u8)])
            [.copy (canaryLocalPlace 1)] (canaryLocalPlace 0) (some 3) .continue_)
          isCleanup := false }
      , { statements := []
          terminator := canaryTerm (.call
            (canaryPolyFnOp "canary::poly_id" [.ref .mut (.uint .u8)])
            [.copy (canaryLocalPlace 1)] (canaryLocalPlace 0) (some 3) .continue_)
          isCleanup := false }
      , { statements := []
          terminator := canaryTerm .return_
          isCleanup := false } ]
    fnAbi := canaryFnAbi
    layouts := canaryLayouts
    allocations := [] }

def canaryPolyCfg : SymConfig :=
  { body := canaryPolyCallerBody, callees := [canaryPolyIdBody] }

/-- Call cut matching ONLY `poly_id::<&u8>` (depth 2, `tyFuel := 2`), NOT
`poly_id::<&mut u8>`. -/
def canaryPolySharedCut : SymCallCut :=
  { callee := "canary::poly_id"
    typeArgs := some [.ref .not (.uint .u8)]
    tyFuel := 2
    arity := 1
    summary := fun args =>
      match canaryOneScalarArg args with
      | some x => some { ret := .scalar x, pre := [], steps := 2 }
      | none => none }

def canaryIsCallCut : SymPathTree → Bool
  | .callCut _ _ _ => true
  | .ret _ _ _ => false
  | .cont _ _ => false
  | .branch _ _ => false
  | .stuck _ => false

def canaryBranchCutMask : SymPathTree → List Bool
  | .branch alts _ => alts.map (fun ct => canaryIsCallCut ct.2)
  | .ret _ _ _ => []
  | .cont _ _ => []
  | .callCut _ _ _ => []
  | .stuck _ => []

set_option maxHeartbeats 5000 in
/-- **Non-empty `typeArgs` discrimination canary**: `MirTyEqV2026` matches
`&u8` (arm 0 becomes `.callCut`) and rejects `&mut u8` (arm 1 inlines
`poly_id` directly to a `.ret` leaf). -/
theorem canary_typeArgs_cut_discrimination (i : Nat) :
    canaryBranchCutMask
        (symProgExecTree canaryPolyCfg [canaryPolySharedCut] 5
          (symProgEntry canaryPolyCfg [.scalar (canaryIn i)])) =
      [true, false] := rfl

/-! ### Infeasible `.stuck` (`unreachable`) pruning & feasible `.stuck` refutation -/

/-- `fn guarded(b: u8) -> u8 { match b { 0 => b, _ => unreachable!() } }`. -/
def canaryGuardedBody : CapturedMir :=
  { defPath := "canary::guarded"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [canaryDecl "_0", canaryDecl "b"]
    basicBlocks :=
      [ { statements := []
          terminator := canaryTerm (.switchInt (.copy (canaryLocalPlace 1))
            { branches := [(0, 1)], otherwise := 2 })
          isCleanup := false }
      , { statements :=
            [canaryStmt (.assign (canaryLocalPlace 0) (.use (.copy (canaryLocalPlace 1))))]
          terminator := canaryTerm .return_
          isCleanup := false }
      , { statements := []
          terminator := canaryTerm .unreachable
          isCleanup := false } ]
    fnAbi := canaryFnAbi
    layouts := canaryLayouts
    allocations := [] }

def canaryGuardedCfg : SymConfig := { body := canaryGuardedBody, callees := [] }

def canaryGuardedTree (b : SymScalar) : SymPathTree :=
  .branch
    [ (.switchBranchEq b 0 [],
        .ret (.scalar b)
          { frame := { blockIdx := 1, stmtIdx := 1
                       locals := [.init (.scalar b), .init (.scalar b)] }
            stack := [], active := none } [])
    , (.switchBranchOtherwise b [0], .stuck []) ]
    []

set_option maxHeartbeats 2000 in
theorem canary_guarded_tree (i : Nat) :
    symProgExecTree canaryGuardedCfg [] 3
        (symProgEntry canaryGuardedCfg [.scalar (canaryIn i)]) =
      canaryGuardedTree (canaryIn i) := rfl

/-- **Infeasible `.stuck` pruning canary**: under `b = 0`, the `unreachable`
`.stuck` arm is pruned at the leaf by `BoolCertCut`, proving real trusted
execution. -/
theorem canary_unreachable_pruned_exec :
    ExecWithinStepsV2026 canaryGuardedBody [.scalar ⟨0, 1⟩] [] canaryPost 3 := by
  refine symProgExecTree_entry_execWithinSteps (cfg := canaryGuardedCfg) (env := fun _ => 0)
    (canary_guarded_tree 0) ?_
  refine .branch trivial (symAltsHold_cons ?_ (symAltsHold_cons ?_ symAltsHold_nil))
  · intro _
    exact .ret trivial ⟨_, rfl⟩
  · intro hOtherwise
    exact SymTreeHolds.of_certCut _ (check := fun n => Nat.beq n 0) (cert := 0)
      (fun h => hOtherwise 0 (List.Mem.head _) (Nat.eq_of_beq_eq_true h))
      (BoolCertCut.seal _ _ rfl)

/-- **Feasible `.stuck` refutation**: when `b = 1`, the `unreachable` `.stuck`
arm is reachable and `SymTreeHolds` is provably impossible. -/
theorem canary_unreachable_feasible_refuted :
    ¬ SymTreeHolds canaryGuardedCfg (symEntryMemory canaryGuardedCfg) canaryPost (fun _ => False)
        (fun _ => 1) (canaryGuardedTree (canaryIn 0)) := by
  intro h
  have hAlts := h.branch_inv.2
  have hStuck := hAlts _ _ (List.Mem.tail _ (List.Mem.head _)) (fun u hu => by
    cases hu with
    | head => exact (by decide : (1 : Nat) ≠ 0)
    | tail _ h' => nomatch h')
  exact hStuck.stuck_inv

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

set_option maxHeartbeats 5000 in
/-- **Scaling canary**: Stage A explores all 49 paths of a 48-way symbolic
`SwitchInt` (each child run to its return leaf) for an arbitrary symbolic
input variable in one `rfl`, with no intermediate condition simplification. -/
theorem canary_wide_tree (i : Nat) :
    canaryCleanRetAlts
        (symProgExecTree canaryWideCfg [] 3 (symProgEntry canaryWideCfg [.scalar (canaryIn i)])) =
      49 := rfl

/-! ### Automatic fresh-variable allocation (`symProgNextFreshVar`) -/

/-- Site-aware fresh-variable cut using `symProgNextFreshVar p` directly (zero
manual block-index arithmetic; guaranteed unused in `p.frame` and `p.stack`). -/
def canaryBumpAutoFreshCutsAt (p : SymProg) : List SymCallCut :=
  [ { callee := "canary::bump"
      typeArgs := some []
      tyFuel := 1
      arity := 1
      summary := fun args =>
        match canaryOneScalarArg args with
        | some x =>
          some { ret := .scalar (.var (symProgNextFreshVar p) 1), pre := canaryBumpPre x
                 steps := 2 }
        | none => none } ]

/-- Expected `bump2` tree under `canaryBumpAutoFreshCutsAt` starting from
`var i 1`: the two sequential calls automatically receive distinct fresh ids
`i + 1` and `i + 2`. -/
def canaryBump2AutoFreshTree (i : Nat) : SymPathTree :=
  let b := canaryIn i
  let r1 := canaryIn (i + 1)
  let r2 := canaryIn (i + 2)
  .callCut
    { callee := "canary::bump", args := [.scalar b], ret := .scalar r1
      pre := canaryBumpPre b, steps := 2
      entry := symCalleeEntry canaryBumpBody [.scalar b] [canarySavedInBump2First b]
      cont :=
        { frame := { blockIdx := 1, stmtIdx := 0
                     locals := [.uninit, .init (.scalar b), .init (.scalar r1)] }
          stack := []
          active := some canaryBump2Body } }
    []
    (.callCut
      { callee := "canary::bump", args := [.scalar r1], ret := .scalar r2
        pre := canaryBumpPre r1, steps := 2
        entry := symCalleeEntry canaryBumpBody [.scalar r1]
          [ { callerBody := canaryBump2Body
              frame := { blockIdx := 1, stmtIdx := 0
                         locals := [.uninit, .init (.scalar b), .init (.scalar r1)] }
              destination := canaryLocalPlace 0
              returnTarget := 2
              returnUnwind := .continue_ } ]
        cont :=
          { frame := { blockIdx := 2, stmtIdx := 0
                       locals := [.init (.scalar r2), .init (.scalar b), .init (.scalar r1)] }
            stack := []
            active := some canaryBump2Body } }
      []
      (.ret (.scalar r2)
        { frame := { blockIdx := 2, stmtIdx := 1
                     locals := [.init (.scalar r2), .init (.scalar b), .dead] }
          stack := []
          active := some canaryBump2Body }
        []))

set_option maxHeartbeats 4000 in
/-- **Automatic fresh-variable allocation canary**: `symProgNextFreshVar` picks
`var 1` then `var 2` automatically across sequential calls (with zero manual
block-index scheme) and proves `symProgNextFreshVar_unused_frame` / `_stack`. -/
theorem canaryBump2_autoFresh_tree :
    symProgExecTreeAt canaryCfg canaryBumpAutoFreshCutsAt symNoStop 5
        (symCalleeEntry canaryBump2Body [.scalar (canaryIn 0)] []) =
      canaryBump2AutoFreshTree 0 := rfl

/-! ### Clashing `freshId` anti-forgery refutations (`SymTreeHolds` & `SymTreeFramedHolds`) -/

/-- Cut info where a buggy/forged relational summary reuses `freshId := 0`
while the caller's live local `_1` still holds `var 0`. -/
def canaryClashingInfo : SymCallCutInfo :=
  { callee := "canary::bump"
    args := [.scalar (canaryIn 0)]
    ret := .scalar (.var 0 1)
    pre := canaryBumpPre (canaryIn 0)
    steps := 2
    entry := canaryForgedEntry
    cont := canaryAfterCall (canaryIn 0) (.scalar (.var 0 1)) }

/-- **Anti-forgery (clashing `freshId` at root level)**: even if someone
bypasses `callCut_of_relContract` and attempts to construct `.callCut env'`
directly with an arbitrary post-call environment `env'`, reusing a live caller
variable id (`freshId := 0`) is REFUTED against the real trusted machine (on
`n = 0`, trusted execution yields `_0 = 1, _1 = 0`, whereas the clashing
continuation forces `_0 = _1` under every `env'`). -/
theorem canary_clashing_freshId_refuted (post : MirOutcome → Prop) (Q : MachineState → Prop)
    (next : SymPathTree) :
    ¬ SymTreeHolds canaryCfg (symEntryMemory canaryCfg) post Q (fun _ => 0)
        (.callCut canaryClashingInfo [] next) := by
  intro h
  obtain ⟨_, _, env', hExec, _⟩ := h.callCut_inv
  exact canary_forged_summary_refuted env' hExec

/-- **Anti-forgery (clashing `freshId` inside a framed callee tree)**: reusing
a live variable id (`freshId := 0`) is likewise REFUTED for `SymTreeFramedHolds`
over EVERY outer stack `below` and EVERY post-call environment `env'`. -/
theorem canary_framed_clashing_freshId_refuted (below : List SymSaved)
    (retPost : SymEnv → Value → Prop) (next : SymPathTree) :
    ¬ SymTreeFramedHolds canaryCfg (symEntryMemory canaryCfg) below retPost (fun _ => 0)
        (.callCut canaryClashingInfo [] next) := by
  intro h
  obtain ⟨_, _, env', ⟨j, hj, hSteps⟩, _⟩ := h.callCut_inv
  have hMem := symMemCompat_entry canaryCfg
  have hc : condsHold (fun _ => 0) (canaryBumpPre (canaryIn 0)) := condsStatic_sound rfl _
  have hRun1 : symProgRunSteps canaryCfg 1 canaryForgedEntry =
      .step canaryRealMid (canaryBumpPre (canaryIn 0)) := rfl
  have hRun2 : symProgRunSteps canaryCfg 2 canaryForgedEntry =
      .step (canaryAfterCall (canaryIn 0) (.scalar (canaryBumpOut (canaryIn 0))))
        (canaryBumpPre (canaryIn 0)) := rfl
  have hReal1 := symProgRunSteps_sound_over canaryCfg hMem (fun _ => 0) 1
    (symProgRunSteps_onto_step canaryCfg below 1 hRun1) hc
  have hReal2 := symProgRunSteps_sound_over canaryCfg hMem (fun _ => 0) 2
    (symProgRunSteps_onto_step canaryCfg below 2 hRun2) hc
  match j, hj, hSteps with
  | 0, _, hS =>
    have hEq := StepsToV2026.deterministic hS (StepsToV2026.refl _)
    have hBlk : (4 : Nat) = 0 := congrArg (fun s : MachineState => s.frame.blockIdx) hEq
    exact absurd hBlk (by decide)
  | 1, _, hS =>
    have hEq := StepsToV2026.deterministic hS hReal1
    have hBlk : (4 : Nat) = 0 := congrArg (fun s : MachineState => s.frame.blockIdx) hEq
    exact absurd hBlk (by decide)
  | 2, _, hS =>
    have hEq := StepsToV2026.deterministic hS hReal2
    have hLocs := congrArg (fun s : MachineState => s.frame.locals) hEq
    injection hLocs with h0 hRest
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
    exact Nat.not_succ_le_zero j (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hj))

/-! ### Looped callee (`SymTreeFramedUntil` + `SymDepCalleeContract` + O(1) caller cut) -/

/-- `fn count_down(mut x: u8) -> u8 { loop { if x == 0 { return 0; } x = sub_unchecked(x, 1); } }`
(3 basic blocks: `bb0` header switch, `bb1` return `0`, `bb2` decrement + back-edge to `bb0`). -/
def canaryCountDownBody : CapturedMir :=
  { defPath := "canary::count_down"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [canaryDecl "_0", canaryDecl "x"]
    basicBlocks :=
      [ { statements := []
          terminator := canaryTerm (.switchInt (.copy (canaryLocalPlace 1))
            { branches := [(0, 1)], otherwise := 2 })
          isCleanup := false }
      , { statements := [canaryStmt (.assign (canaryLocalPlace 0) (.use (canaryConstU8 0)))]
          terminator := canaryTerm .return_
          isCleanup := false }
      , { statements :=
            [ canaryStmt (.assign (canaryLocalPlace 1)
                (.binaryOp .subUnchecked (.copy (canaryLocalPlace 1)) (canaryConstU8 1))) ]
          terminator := canaryTerm (.goto 0)
          isCleanup := false } ]
    fnAbi := canaryFnAbi
    layouts := canaryLayouts
    allocations := [] }

/-- `fn call_countdown(x: u8) -> u8 { count_down(x) }`. -/
def canaryCallCountDownBody : CapturedMir :=
  { defPath := "canary::call_countdown"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [canaryDecl "_0", canaryDecl "x"]
    basicBlocks :=
      [ { statements := []
          terminator := canaryCall "canary::count_down" (.copy (canaryLocalPlace 1)) 0 1
          isCleanup := false }
      , { statements := []
          terminator := canaryTerm .return_
          isCleanup := false } ]
    fnAbi := canaryFnAbi
    layouts := canaryLayouts
    allocations := [] }

def canaryCountDownCfgFor (rootBody : CapturedMir) : SymConfig :=
  { body := rootBody, callees := [canaryCountDownBody] }

def canaryCountDownCfg : SymConfig :=
  canaryCountDownCfgFor canaryCallCountDownBody

def canaryCountDownHdr (x : SymScalar) : SymProg :=
  { frame := { blockIdx := 0, stmtIdx := 0, locals := [.uninit, .init (.scalar x)] }
    stack := []
    active := some canaryCountDownBody }

def canaryCountDownStop (p : SymProg) : Bool :=
  Nat.beq p.frame.blockIdx 0 && Nat.beq p.frame.stmtIdx 0

def canaryCountDownDec (x : SymScalar) : SymScalar :=
  .binOp .subUnchecked false x (.const ⟨1, 1⟩)

def canaryCountDownIterTree (x : SymScalar) : SymPathTree :=
  .branch
    [ (.switchBranchEq x 0 [],
        .ret (.concrete (.scalar ⟨0, 1⟩))
          { frame := { blockIdx := 1, stmtIdx := 1
                       locals := [.init (.concrete (.scalar ⟨0, 1⟩)), .init (.scalar x)] }
            stack := []
            active := some canaryCountDownBody }
          [])
    , (.switchBranchOtherwise x [0],
        .cont (canaryCountDownHdr (canaryCountDownDec x))
          [.binNoOverflowSub false x (.const ⟨1, 1⟩)]) ]
    []

set_option maxHeartbeats 4000 in
/-- Stage A explores ONE iteration of `count_down`'s loop up to the header
checkpoint `bb0` (`canaryCountDownStop`), in `fuel = 3`, for ANY `SymConfig`,
by one `rfl`. -/
theorem canaryCountDown_iter_tree_cfg (cfg : SymConfig) (i : Nat) :
    symProgExecTreeUntil cfg [] canaryCountDownStop 3
        (canaryCountDownHdr (canaryIn i)) =
      canaryCountDownIterTree (canaryIn i) := rfl

theorem canaryCountDown_iter_tree_for (rootBody : CapturedMir) (i : Nat) :
    symProgExecTreeUntil (canaryCountDownCfgFor rootBody) [] canaryCountDownStop 3
        (canaryCountDownHdr (canaryIn i)) =
      canaryCountDownIterTree (canaryIn i) :=
  canaryCountDown_iter_tree_cfg (canaryCountDownCfgFor rootBody) i

theorem canaryCountDown_iter_tree (i : Nat) :
    symProgExecTreeUntil canaryCountDownCfg [] canaryCountDownStop 3
        (canaryCountDownHdr (canaryIn i)) =
      canaryCountDownIterTree (canaryIn i) :=
  canaryCountDown_iter_tree_for canaryCallCountDownBody i

private theorem nat_ble_one_succ (m : Nat) : Nat.ble 1 (m + 1) = true :=
  Nat.ble_eq_true_of_le (Nat.succ_le_succ (Nat.zero_le m))

private theorem nat_ble_false_of_lt {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hLe : Nat.ble a b with
  | false => rfl
  | true =>
    exact False.elim (Nat.lt_irrefl b (Nat.lt_of_lt_of_le h (Nat.le_of_ble_eq_true hLe)))

private theorem canaryCountDownDec_eval_succ (env : SymEnv) {m : Nat} (hEq : env 0 = m + 1)
    (hLt : m < 256) :
    (canaryCountDownDec (canaryIn 0)).eval env = ⟨m, 1⟩ := by
  rw [canaryCountDownDec, SymScalar.eval_binOp, SymScalar.eval_const]
  show (symBinOpEval .subUnchecked false ⟨env 0, 1⟩ ⟨1, 1⟩).getD symDefaultScalar = ⟨m, 1⟩
  rw [hEq]
  unfold symBinOpEval evalScalarBinOp
  dsimp only [Nat.beq, scalarModulus, Nat.pow, Nat.mul]
  rw [nat_ble_one_succ m, show Nat.sub (m + 1) 1 = m from Nat.add_sub_cancel m 1,
    nat_ble_false_of_lt hLt]
  rfl

/-- Concrete loop rank extracted from local `_1` of `count_down` (explicit arms,
zero `_sparseCasesOn`). -/
def canaryCountDownRank (st : MachineState) : Nat :=
  match get? st.frame.locals 1 with
  | none => 0
  | some sl =>
    match sl with
    | .dead => 0
    | .uninit => 0
    | .init v =>
      match v with
      | .unit => 0
      | .scalar sc => sc.bits
      | .ptr _ _ => 0
      | .aggregate _ _ => 0
      | .uninit => 0

set_option maxHeartbeats 5000 in
/-- **Looped-callee contract (`SymTreeFramedUntil` + `boundedReach_loop_nat_bounded`
+ `symDepCalleeContract_of_returnReach`)**: proves ONCE for ANY `SymConfig`, ALL
`env` with `env 0 < 256`, and ALL caller stacks that `count_down(x)` returns
`0_u8` within the symbolic `env`-dependent budget `env 0 * 3 + 3` steps. -/
theorem canaryCountDown_depContract_cfg (cfg : SymConfig) {base : Memory}
    (hMem : SymMemCompat cfg base) :
    SymDepCalleeContract cfg base canaryCountDownBody
      [.scalar (canaryIn 0)] (fun env => env 0 < 256) (.scalar (.const ⟨0, 1⟩))
      (fun env => env 0 * 3 + 3) := by
  refine symDepCalleeContract_of_returnReach
    (fun env callerR restR hClosed hRetOk hLt0 => ?_)
  let Inv : MachineState → Prop := fun st =>
    ∃ k : Nat, k < 256 ∧
      st = (symProgOnto (callerR :: restR) (canaryCountDownHdr (canaryIn 0))).toMachineStateOver
        base (symEnvUpdate env 0 k)
  have hLoop := boundedReach_loop_nat_bounded
    (body := cfg.body)
    (Post := SymReturnState base callerR restR
      (fun _ val => val = (SymVal.scalar (.const ⟨0, 1⟩)).eval env))
    Inv canaryCountDownRank 3 3 (fun s hInv => ?_)
  · have hEntryInv : Inv ((symProgOnto (callerR :: restR)
        (canaryCountDownHdr (canaryIn 0))).toMachineStateOver base env) := by
      refine ⟨env 0, hLt0, ?_⟩
      unfold symProgOnto SymProg.toMachineStateOver SymProg.toMemoryOver SymFrame.eval
        symSlotsEval canaryCountDownHdr
      dsimp only [List.map, SymSlot.eval, SymVal.eval, canaryIn, List.nil_append]
      rw [symStackEval_closed hClosed env 0 (env 0)]
      show ({ frame := { blockIdx := 0, stmtIdx := 0
                         locals := [.uninit, .init (.scalar ⟨env 0, 1⟩)] }, .. } : MachineState) =
        { frame := { blockIdx := 0, stmtIdx := 0
                     locals := [.uninit, .init (.scalar ⟨symEnvUpdate env 0 (env 0) 0, 1⟩)] }, .. }
      rw [symEnvUpdate_self]
    have hRes := hLoop _ hEntryInv
    have hRankEq : canaryCountDownRank
        ((symProgOnto (callerR :: restR) (canaryCountDownHdr (canaryIn 0))).toMachineStateOver
          base env) = env 0 := rfl
    rw [hRankEq] at hRes
    exact hRes
  · obtain ⟨k, hkLt, hStEq⟩ := hInv
    subst hStEq
    refine symProgExecTreeUntil_onto_until hMem hRetOk
      (canaryCountDown_iter_tree_cfg cfg 0) ?_
    refine .branch trivial (symAltsHold_cons ?_ (symAltsHold_cons ?_ symAltsHold_nil))
    · intro _
      exact .ret trivial rfl
    · intro hNe
      cases k with
      | zero =>
        exact False.elim (hNe 0 (List.Mem.head _) (symEnvUpdate_self env 0 0))
      | succ m =>
        have hmLt : m < 256 := Nat.lt_trans (Nat.lt_succ_self m) hkLt
        have hCond : condsHold (symEnvUpdate env 0 (m + 1))
            [.binNoOverflowSub false (canaryIn 0) (.const ⟨1, 1⟩)] := by
          refine ⟨⟨⟨(by decide : (1 : Nat) ≠ 0), rfl⟩, ?_, ?_⟩, trivial⟩
          · show 1 ≤ symEnvUpdate env 0 (m + 1) 0
            rw [symEnvUpdate_self]
            exact Nat.succ_le_succ (Nat.zero_le m)
          · show Nat.sub (symEnvUpdate env 0 (m + 1) 0) 1 < scalarModulus 1
            rw [symEnvUpdate_self]
            exact hmLt
        refine .cont hCond ⟨⟨m, hmLt, ?_⟩, ?_⟩
        · unfold symProgOnto SymProg.toMachineStateOver SymProg.toMemoryOver SymFrame.eval
            symSlotsEval canaryCountDownHdr
          dsimp only [List.map, SymSlot.eval, SymVal.eval, List.nil_append]
          rw [canaryCountDownDec_eval_succ (symEnvUpdate env 0 (m + 1))
            (symEnvUpdate_self env 0 (m + 1)) hmLt,
            symStackEval_closed hClosed env 0 (m + 1),
            symStackEval_closed hClosed env 0 m]
          show ({ frame := { blockIdx := 0, stmtIdx := 0
                             locals := [.uninit, .init (.scalar ⟨m, 1⟩)] }, .. } : MachineState) =
            { frame := { blockIdx := 0, stmtIdx := 0
                         locals := [.uninit, .init (.scalar ⟨symEnvUpdate env 0 m 0, 1⟩)] }, .. }
          rw [symEnvUpdate_self]
        · show canaryCountDownRank
              ((symProgOnto (callerR :: restR)
                (canaryCountDownHdr (canaryCountDownDec (canaryIn 0)))).toMachineStateOver
                base (symEnvUpdate env 0 (m + 1))) <
            canaryCountDownRank
              ((symProgOnto (callerR :: restR)
                (canaryCountDownHdr (canaryIn 0))).toMachineStateOver
                base (symEnvUpdate env 0 (m + 1)))
          unfold canaryCountDownRank symProgOnto SymProg.toMachineStateOver SymFrame.eval
            symSlotsEval canaryCountDownHdr
          dsimp only [List.map, SymSlot.eval, SymVal.eval, get?, List.nil_append]
          rw [canaryCountDownDec_eval_succ (symEnvUpdate env 0 (m + 1))
            (symEnvUpdate_self env 0 (m + 1)) hmLt]
          show m < symEnvUpdate env 0 (m + 1) 0
          rw [symEnvUpdate_self]
          exact Nat.lt_succ_self m

theorem canaryCountDown_depContract_for (rootBody : CapturedMir) {base : Memory}
    (hMem : SymMemCompat (canaryCountDownCfgFor rootBody) base) :
    SymDepCalleeContract (canaryCountDownCfgFor rootBody) base canaryCountDownBody
      [.scalar (canaryIn 0)] (fun env => env 0 < 256) (.scalar (.const ⟨0, 1⟩))
      (fun env => env 0 * 3 + 3) :=
  canaryCountDown_depContract_cfg (canaryCountDownCfgFor rootBody) hMem

theorem canaryCountDown_depContract {base : Memory}
    (hMem : SymMemCompat canaryCountDownCfg base) :
    SymDepCalleeContract canaryCountDownCfg base canaryCountDownBody [.scalar (canaryIn 0)]
      (fun env => env 0 < 256) (.scalar (.const ⟨0, 1⟩)) (fun env => env 0 * 3 + 3) :=
  canaryCountDown_depContract_for canaryCallCountDownBody hMem

/-- Caller cut for `count_down` carrying the symbolic step bound `steps`. -/
def canaryCountDownCut (steps : Nat) : SymCallCut :=
  { callee := "canary::count_down"
    typeArgs := some []
    tyFuel := 1
    arity := 1
    summary := fun args =>
      match canaryOneScalarArg args with
      | some _ => some { ret := .scalar (.const ⟨0, 1⟩), pre := [], steps := steps }
      | none => none }

def canaryCallCountDownTree (b : SymScalar) (steps : Nat) : SymPathTree :=
  .callCut
    { callee := "canary::count_down", args := [.scalar b], ret := .scalar (.const ⟨0, 1⟩)
      pre := [], steps := steps
      entry := symCalleeEntry canaryCountDownBody [.scalar b]
        [ { callerBody := canaryCallCountDownBody
            frame := { blockIdx := 0, stmtIdx := 0, locals := [.uninit, .init (.scalar b)] }
            destination := canaryLocalPlace 0
            returnTarget := 1
            returnUnwind := .continue_ } ]
      cont :=
        { frame := { blockIdx := 1, stmtIdx := 0
                     locals := [.init (.scalar (.const ⟨0, 1⟩)), .init (.scalar b)] }
          stack := []
          active := some canaryCallCountDownBody } }
    []
    (.ret (.scalar (.const ⟨0, 1⟩))
      { frame := { blockIdx := 1, stmtIdx := 0
                   locals := [.init (.scalar (.const ⟨0, 1⟩)), .init (.scalar b)] }
        stack := []
        active := some canaryCallCountDownBody }
      [])

set_option maxHeartbeats 3000 in
theorem canary_callCountDown_tree (i steps : Nat) :
    symProgExecTree canaryCountDownCfg [canaryCountDownCut steps] 2
        (symProgEntry canaryCountDownCfg [.scalar (canaryIn i)]) =
      canaryCallCountDownTree (canaryIn i) steps := rfl

set_option maxHeartbeats 4000 in
/-- **End-to-end looped-callee modular cut canary**: `call_countdown` cuts the
looped callee `count_down` with symbolic step budget `n * 3 + 3` in O(1) caller
fuel (`fuel = 2`), discharged solely from `canaryCountDown_depContract`,
proving real trusted execution returning `0_u8` for every `n < 256` in
`2 + (n * 3 + 3)` steps. -/
theorem canary_callCountDown_execWithinSteps (n : Nat) (hLt : n < 256) :
    ExecWithinStepsV2026 canaryCallCountDownBody [.scalar ⟨n, 1⟩] [canaryCountDownBody]
      (mirNormalPost (fun v _ => v = .scalar ⟨0, 1⟩)) (2 + (n * 3 + 3)) := by
  refine symProgExecTree_entry_execWithinSteps (cfg := canaryCountDownCfg) (env := fun _ => n)
    (canary_callCountDown_tree 0 (n * 3 + 3)) ?_
  exact SymTreeHolds.callCut_of_depContract
    (canaryCountDown_depContract (symMemCompat_entry canaryCountDownCfg))
    (Nat.le_refl _) rfl rfl trivial trivial hLt (.ret trivial rfl)

/-! ### Caller loop whose body is a cut call (`symProgExecTreeUntil_loop`) -/

/-- `fn dec(x: u8) -> u8 { sub_unchecked(x, 1) }`. -/
def canaryDecBody : CapturedMir :=
  { defPath := "canary::dec"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [canaryDecl "_0", canaryDecl "x"]
    basicBlocks :=
      [ { statements :=
            [ canaryStmt (.assign (canaryLocalPlace 0)
                (.binaryOp .subUnchecked (.copy (canaryLocalPlace 1)) (canaryConstU8 1))) ]
          terminator := canaryTerm .return_
          isCleanup := false } ]
    fnAbi := canaryFnAbi
    layouts := canaryLayouts
    allocations := [] }

/-- `fn loop_call(mut x: u8) -> u8 { loop { if x == 0 { return 0; } x = dec(x); } }`
(`bb0` header switch, `bb1` return `0`, `bb2` call `dec` back to `bb0`). -/
def canaryLoopCallBody : CapturedMir :=
  { defPath := "canary::loop_call"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [canaryDecl "_0", canaryDecl "x"]
    basicBlocks :=
      [ { statements := []
          terminator := canaryTerm (.switchInt (.copy (canaryLocalPlace 1))
            { branches := [(0, 1)], otherwise := 2 })
          isCleanup := false }
      , { statements := [canaryStmt (.assign (canaryLocalPlace 0) (.use (canaryConstU8 0)))]
          terminator := canaryTerm .return_
          isCleanup := false }
      , { statements := []
          terminator := canaryCall "canary::dec" (.copy (canaryLocalPlace 1)) 1 0
          isCleanup := false } ]
    fnAbi := canaryFnAbi
    layouts := canaryLayouts
    allocations := [] }

def canaryLoopCallCfg : SymConfig :=
  { body := canaryLoopCallBody, callees := [canaryDecBody] }

def canaryDecPre (x : SymScalar) : List SymCond :=
  [.binNoOverflowSub false x (.const ⟨1, 1⟩)]

/-- Cut for `dec` (never inlined). -/
def canaryDecCut : SymCallCut :=
  { callee := "canary::dec"
    typeArgs := some []
    tyFuel := 1
    arity := 1
    summary := fun args =>
      match canaryOneScalarArg args with
      | some x => some { ret := .scalar (canaryCountDownDec x), pre := canaryDecPre x, steps := 2 }
      | none => none }

/-- Root loop header; `act` is `none` on entry and `some loop_call` once a
call has returned into the root frame (the trusted machine records the
restored caller body). -/
def canaryLoopHdr (act : Option CapturedMir) (x : SymScalar) : SymProg :=
  { frame := { blockIdx := 0, stmtIdx := 0, locals := [.uninit, .init (.scalar x)] }
    stack := []
    active := act }

def canaryLoopSaved (x : SymScalar) : SymSaved :=
  { callerBody := canaryLoopCallBody
    frame := { blockIdx := 2, stmtIdx := 0, locals := [.uninit, .init (.scalar x)] }
    destination := canaryLocalPlace 1
    returnTarget := 0
    returnUnwind := .continue_ }

/-- One loop iteration: exit leaf, or the cut `x := dec(x)` back to the header. -/
def canaryLoopIterTree (act : Option CapturedMir) (x : SymScalar) : SymPathTree :=
  .branch
    [ (.switchBranchEq x 0 [],
        .ret (.concrete (.scalar ⟨0, 1⟩))
          { frame := { blockIdx := 1, stmtIdx := 1
                       locals := [.init (.concrete (.scalar ⟨0, 1⟩)), .init (.scalar x)] }
            stack := []
            active := act }
          [])
    , (.switchBranchOtherwise x [0],
        .callCut
          { callee := "canary::dec", args := [.scalar x], ret := .scalar (canaryCountDownDec x)
            pre := canaryDecPre x, steps := 2
            entry := symCalleeEntry canaryDecBody [.scalar x] [canaryLoopSaved x]
            cont := canaryLoopHdr (some canaryLoopCallBody) (canaryCountDownDec x) }
          []
          (.cont (canaryLoopHdr (some canaryLoopCallBody) (canaryCountDownDec x)) [])) ]
    []

set_option maxHeartbeats 4000 in
theorem canaryLoop_entry_eq (x : SymScalar) :
    symProgEntry canaryLoopCallCfg [.scalar x] = canaryLoopHdr none x := rfl

set_option maxHeartbeats 4000 in
/-- Stage A of one iteration from the entry header (`dec` is cut, not inlined). -/
theorem canaryLoop_iter_tree_none (i : Nat) :
    symProgExecTreeUntil canaryLoopCallCfg [canaryDecCut] canaryCountDownStop 3
        (canaryLoopHdr none (canaryIn i)) =
      canaryLoopIterTree none (canaryIn i) := rfl

set_option maxHeartbeats 4000 in
/-- Stage A of one iteration from a header reached by a return. -/
theorem canaryLoop_iter_tree_some (i : Nat) :
    symProgExecTreeUntil canaryLoopCallCfg [canaryDecCut] canaryCountDownStop 3
        (canaryLoopHdr (some canaryLoopCallBody) (canaryIn i)) =
      canaryLoopIterTree (some canaryLoopCallBody) (canaryIn i) := rfl

theorem canaryDec_contract {base : Memory} (hMem : SymMemCompat canaryLoopCallCfg base)
    (x : SymScalar) :
    SymCalleeContract canaryLoopCallCfg base canaryDecBody [.scalar x] (canaryDecPre x)
      (.scalar (canaryCountDownDec x)) 2 :=
  symCalleeContract_of_run hMem (rfl : symProgRunSteps canaryLoopCallCfg 2
    (symCalleeEntry canaryDecBody [.scalar x] []) =
    .ret (.scalar (canaryCountDownDec x))
      { frame := { blockIdx := 0, stmtIdx := 1
                   locals := [.init (.scalar (canaryCountDownDec x)), .init (.scalar x)] }
        stack := []
        active := some canaryDecBody }
      (canaryDecPre x))

/-- Loop invariant: a header state (either `active` form) with `x = k < 256`. -/
def canaryLoopInv (st : MachineState) : Prop :=
  ∃ (k : Nat) (act : Option CapturedMir), k < 256 ∧
    (act = none ∨ act = some canaryLoopCallBody) ∧
    st = (canaryLoopHdr act (canaryIn 0)).toMachineStateOver
      (symEntryMemory canaryLoopCallCfg) (fun _ => k)

set_option maxHeartbeats 5000 in
/-- **End-to-end caller loop with a modular cut in its body**: for every `u8`
input `n`, the unmodified trusted machine runs `loop_call` (which calls `dec`
on every iteration) to a normal return of `0_u8` within `(n + 1) * 5` steps.
Each iteration's Stage-A tree cuts `dec` (discharged from its separately
proved contract) and ends at the loop header; `symProgExecTreeUntil_loop`
closes the loop with rank `x`. -/
theorem canary_loopCall_execWithinSteps (n : Nat) (hLt : n < 256) :
    ExecWithinStepsV2026 canaryLoopCallBody [.scalar ⟨n, 1⟩] [canaryDecBody]
      (mirNormalPost (fun v _ => v = .scalar ⟨0, 1⟩)) ((n + 1) * 5) := by
  have hMem := symMemCompat_entry canaryLoopCallCfg
  have hLoop := symProgExecTreeUntil_loop (cfg := canaryLoopCallCfg) hMem
    (cuts := [canaryDecCut]) (stop := canaryCountDownStop) (fuel := 3) (B := 5)
    (post := mirNormalPost (fun v _ => v = .scalar ⟨0, 1⟩))
    canaryLoopInv canaryCountDownRank (fun s hInv => ?_)
  · have hEntry : canaryLoopInv
        ((symProgEntry canaryLoopCallCfg [.scalar (canaryIn 0)]).toMachineStateOver
          (symEntryMemory canaryLoopCallCfg) (fun _ => n)) :=
      ⟨n, none, hLt, Or.inl rfl, by rw [canaryLoop_entry_eq]⟩
    have hRes := hLoop _ hEntry
    rw [canaryLoop_entry_eq] at hRes
    exact symProgEntry_execWithinSteps_of_reachesDone (cfg := canaryLoopCallCfg)
      (args := [.scalar (canaryIn 0)]) (env := fun _ => n)
      (by rw [canaryLoop_entry_eq]; exact hRes)
  · obtain ⟨k, act, hkLt, hAct, hs⟩ := hInv
    have hTree : symProgExecTreeUntil canaryLoopCallCfg [canaryDecCut] canaryCountDownStop 3
        (canaryLoopHdr act (canaryIn 0)) = canaryLoopIterTree act (canaryIn 0) := by
      cases hAct with
      | inl h => subst h; exact canaryLoop_iter_tree_none 0
      | inr h => subst h; exact canaryLoop_iter_tree_some 0
    refine ⟨canaryLoopHdr act (canaryIn 0), fun _ => k, hs, ?_, ?_⟩
    · rw [hTree]
      exact Nat.le_refl 5
    · rw [hTree]
      refine .branch trivial (symAltsHold_cons ?_ (symAltsHold_cons ?_ symAltsHold_nil))
      · intro _
        exact .ret trivial rfl
      · intro hNe
        cases k with
        | zero => exact False.elim (hNe 0 (List.Mem.head _) rfl)
        | succ m =>
          have hmLt : m < 256 := Nat.lt_trans (Nat.lt_succ_self m) hkLt
          have hPre : condsHold (fun _ => m + 1) (canaryDecPre (canaryIn 0)) := by
            refine ⟨⟨⟨(by decide : (1 : Nat) ≠ 0), rfl⟩, ?_, ?_⟩, trivial⟩
            · exact Nat.succ_le_succ (Nat.zero_le m)
            · show Nat.sub (m + 1) 1 < scalarModulus 1
              exact hmLt
          refine SymTreeHolds.callCut_of_contract (canaryDec_contract hMem (canaryIn 0)) rfl rfl
            trivial hPre (.cont trivial ⟨⟨m, some canaryLoopCallBody, hmLt, Or.inr rfl, ?_⟩, ?_⟩)
          · unfold SymProg.toMachineStateOver SymProg.toMemoryOver SymFrame.eval symSlotsEval
              canaryLoopHdr
            dsimp only [List.map, SymSlot.eval, SymVal.eval]
            rw [canaryCountDownDec_eval_succ (fun _ => m + 1) rfl hmLt]
            rfl
          · subst hs
            show canaryCountDownRank
                ((canaryLoopHdr (some canaryLoopCallBody)
                  (canaryCountDownDec (canaryIn 0))).toMachineStateOver
                  (symEntryMemory canaryLoopCallCfg) (fun _ => m + 1)) <
              canaryCountDownRank
                ((canaryLoopHdr act (canaryIn 0)).toMachineStateOver
                  (symEntryMemory canaryLoopCallCfg) (fun _ => m + 1))
            unfold canaryCountDownRank SymProg.toMachineStateOver SymFrame.eval symSlotsEval
              canaryLoopHdr
            dsimp only [List.map, SymSlot.eval, SymVal.eval, get?]
            rw [canaryCountDownDec_eval_succ (fun _ => m + 1) rfl hmLt]
            exact Nat.lt_succ_self m

/-! ### Quadratic nested loop calling a looped callee (`symProgExecTreeUntil_loop_acc`) -/

/-- `fn loop_countdown(mut n: u8) -> u8`: each iteration cuts the looped callee
`count_down(n)` (whose step count `n * 3 + 3` varies on every iteration!) and
decrements `n`. -/
def canaryLoopCountDownBody : CapturedMir :=
  { defPath := "canary::loop_countdown"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [canaryDecl "_0", canaryDecl "n", canaryDecl "tmp"]
    basicBlocks :=
      [ { statements := []
          terminator := canaryTerm (.switchInt (.copy (canaryLocalPlace 1))
            { branches := [(0, 1)], otherwise := 2 })
          isCleanup := false }
      , { statements := [canaryStmt (.assign (canaryLocalPlace 0) (.use (canaryConstU8 0)))]
          terminator := canaryTerm .return_
          isCleanup := false }
      , { statements := [canaryStmt (.storageLive 2)]
          terminator := canaryCall "canary::count_down" (.copy (canaryLocalPlace 1)) 2 3
          isCleanup := false }
      , { statements :=
            [ canaryStmt (.assign (canaryLocalPlace 1)
                (.binaryOp .subUnchecked (.copy (canaryLocalPlace 1)) (canaryConstU8 1))) ]
          terminator := canaryTerm (.goto 0)
          isCleanup := false } ]
    fnAbi := canaryFnAbi
    layouts := canaryLayouts
    allocations := [] }

def canaryLoopCountDownCfg : SymConfig :=
  canaryCountDownCfgFor canaryLoopCountDownBody

def canaryLoopCDHdr (act : Option CapturedMir) (x : SymScalar) (tmp : SymSlot) : SymProg :=
  { frame := { blockIdx := 0, stmtIdx := 0, locals := [.uninit, .init (.scalar x), tmp] }
    stack := []
    active := act }

def canaryLoopCDSaved (x : SymScalar) : SymSaved :=
  { callerBody := canaryLoopCountDownBody
    frame := { blockIdx := 2, stmtIdx := 1, locals := [.uninit, .init (.scalar x), .uninit] }
    destination := canaryLocalPlace 2
    returnTarget := 3
    returnUnwind := .continue_ }

def canaryLoopCDIterTree (act : Option CapturedMir) (x : SymScalar) (tmp : SymSlot)
    (cdSteps : Nat) : SymPathTree :=
  .branch
    [ (.switchBranchEq x 0 [],
        .ret (.concrete (.scalar ⟨0, 1⟩))
          { frame := { blockIdx := 1, stmtIdx := 1
                       locals := [.init (.concrete (.scalar ⟨0, 1⟩)), .init (.scalar x), tmp] }
            stack := []
            active := act }
          [])
    , (.switchBranchOtherwise x [0],
        .callCut
          { callee := "canary::count_down", args := [.scalar x], ret := .scalar (.const ⟨0, 1⟩)
            pre := [], steps := cdSteps
            entry := symCalleeEntry canaryCountDownBody [.scalar x] [canaryLoopCDSaved x]
            cont :=
              { frame := { blockIdx := 3, stmtIdx := 0
                           locals := [ .uninit, .init (.scalar x)
                                     , .init (.scalar (.const ⟨0, 1⟩)) ] }
                stack := []
                active := some canaryLoopCountDownBody } }
          []
          (.cont
            (canaryLoopCDHdr (some canaryLoopCountDownBody) (canaryCountDownDec x)
              (.init (.scalar (.const ⟨0, 1⟩))))
            (canaryDecPre x))) ]
    []

set_option maxHeartbeats 4000 in
theorem canaryLoopCD_entry_eq (x : SymScalar) :
    symProgEntry canaryLoopCountDownCfg [.scalar x] = canaryLoopCDHdr none x .dead := rfl

set_option maxHeartbeats 4000 in
theorem canaryLoopCD_iter_none (i cdSteps : Nat) :
    symProgExecTreeUntil canaryLoopCountDownCfg [canaryCountDownCut cdSteps]
        canaryCountDownStop 5 (canaryLoopCDHdr none (canaryIn i) .dead) =
      canaryLoopCDIterTree none (canaryIn i) .dead cdSteps := rfl

set_option maxHeartbeats 4000 in
theorem canaryLoopCD_iter_some (i cdSteps : Nat) :
    symProgExecTreeUntil canaryLoopCountDownCfg [canaryCountDownCut cdSteps]
        canaryCountDownStop 5
        (canaryLoopCDHdr (some canaryLoopCountDownBody) (canaryIn i)
          (.init (.scalar (.const ⟨0, 1⟩)))) =
      canaryLoopCDIterTree (some canaryLoopCountDownBody) (canaryIn i)
        (.init (.scalar (.const ⟨0, 1⟩))) cdSteps := rfl

/-- Indexed invariant for `loop_countdown`: rank `k < 256` at the header. -/
def canaryLoopCDInv (k : Nat) (st : MachineState) : Prop :=
  k < 256 ∧
    (st = (canaryLoopCDHdr none (canaryIn 0) .dead).toMachineStateOver
        (symEntryMemory canaryLoopCountDownCfg) (fun _ => k) ∨
     st = (canaryLoopCDHdr (some canaryLoopCountDownBody) (canaryIn 0)
        (.init (.scalar (.const ⟨0, 1⟩)))).toMachineStateOver
        (symEntryMemory canaryLoopCountDownCfg) (fun _ => k))

private theorem canaryLoopCD_iterMax_le (act : Option CapturedMir) (tmp : SymSlot) (k : Nat) :
    5 + (canaryLoopCDIterTree act (canaryIn 0) tmp (k * 3 + 3)).maxCutSteps ≤ 5 + (k * 3 + 3) := by
  show 5 + natMax 0 (natMax ((k * 3 + 3) + 0) 0) ≤ 5 + (k * 3 + 3)
  exact Nat.add_le_add_left (natMax_le (Nat.zero_le _)
    (natMax_le (Nat.le_of_eq (Nat.add_zero _)) (Nat.zero_le _))) 5

set_option maxHeartbeats 5000 in
/-- One iteration of `loop_countdown` at rank `k`: a checkpointed Stage-A tree
(cutting `count_down(k)` with budget `k * 3 + 3`) fitting in `5 + (k * 3 + 3)`
steps and discharged with checkpoint "invariant at a smaller rank". -/
theorem canaryLoopCD_iter (k : Nat) (s : MachineState) (hInv : canaryLoopCDInv k s) :
    ∃ (cuts : List SymCallCut) (fuel : Nat) (p : SymProg) (env : SymEnv),
      s = p.toMachineStateOver (symEntryMemory canaryLoopCountDownCfg) env ∧
      fuel + (symProgExecTreeUntil canaryLoopCountDownCfg cuts canaryCountDownStop fuel
        p).maxCutSteps ≤ 5 + (k * 3 + 3) ∧
      SymTreeHolds canaryLoopCountDownCfg (symEntryMemory canaryLoopCountDownCfg)
        (mirNormalPost (fun v _ => v = .scalar ⟨0, 1⟩))
        (fun s' => ∃ k', k' < k ∧ canaryLoopCDInv k' s') env
        (symProgExecTreeUntil canaryLoopCountDownCfg cuts canaryCountDownStop fuel p) := by
  have hMem := symMemCompat_entry canaryLoopCountDownCfg
  have hCD := canaryCountDown_depContract_for canaryLoopCountDownBody hMem
  obtain ⟨hkLt, hForm⟩ := hInv
  have hHdr : ∃ (act : Option CapturedMir) (tmp : SymSlot),
      s = (canaryLoopCDHdr act (canaryIn 0) tmp).toMachineStateOver
        (symEntryMemory canaryLoopCountDownCfg) (fun _ => k) ∧
      symProgExecTreeUntil canaryLoopCountDownCfg [canaryCountDownCut (k * 3 + 3)]
        canaryCountDownStop 5 (canaryLoopCDHdr act (canaryIn 0) tmp) =
        canaryLoopCDIterTree act (canaryIn 0) tmp (k * 3 + 3) := by
    cases hForm with
    | inl hs => exact ⟨none, .dead, hs, canaryLoopCD_iter_none 0 (k * 3 + 3)⟩
    | inr hs =>
      exact ⟨some canaryLoopCountDownBody, .init (.scalar (.const ⟨0, 1⟩)), hs,
        canaryLoopCD_iter_some 0 (k * 3 + 3)⟩
  obtain ⟨act, tmp, hs, hTree⟩ := hHdr
  refine ⟨[canaryCountDownCut (k * 3 + 3)], 5, canaryLoopCDHdr act (canaryIn 0) tmp,
    fun _ => k, hs, ?_, ?_⟩
  · rw [hTree]
    exact canaryLoopCD_iterMax_le act tmp k
  · rw [hTree]
    refine .branch trivial (symAltsHold_cons ?_ (symAltsHold_cons ?_ symAltsHold_nil))
    · intro _
      exact .ret trivial rfl
    · intro hNe
      cases k with
      | zero => exact False.elim (hNe 0 (List.Mem.head _) rfl)
      | succ m =>
        have hmLt : m < 256 := Nat.lt_trans (Nat.lt_succ_self m) hkLt
        have hPre : condsHold (fun _ => m + 1) (canaryDecPre (canaryIn 0)) :=
          ⟨⟨⟨(by decide : (1 : Nat) ≠ 0), rfl⟩, Nat.succ_le_succ (Nat.zero_le m), hmLt⟩, trivial⟩
        refine SymTreeHolds.callCut_of_depContract hCD (Nat.le_refl _) rfl rfl trivial trivial
          hkLt (.cont hPre ⟨m, Nat.lt_succ_self m, hmLt, Or.inr ?_⟩)
        unfold SymProg.toMachineStateOver SymProg.toMemoryOver SymFrame.eval symSlotsEval
          canaryLoopCDHdr
        dsimp only [List.map, SymSlot.eval, SymVal.eval]
        rw [canaryCountDownDec_eval_succ (fun _ => m + 1) rfl hmLt]
        rfl

set_option maxHeartbeats 5000 in
/-- **Modular quadratic nested-loop canary (`symProgExecTreeUntil_loop_acc` +
`SymDepCalleeContract`)**: outer loop `loop_countdown(n)` cuts the looped
callee `count_down(k)` on every iteration with a VARIABLE per-iteration step
budget `k * 3 + 3`, proving real trusted execution (`∃ N, ExecWithinStepsV2026`
and fuel-free `MirWpConverges`) for every `n < 256`. -/
theorem canary_loopCountDown_execWithinSteps (n : Nat) (hLt : n < 256) :
    (∃ N, ExecWithinStepsV2026 canaryLoopCountDownBody [.scalar ⟨n, 1⟩] [canaryCountDownBody]
      (mirNormalPost (fun v _ => v = .scalar ⟨0, 1⟩)) N) ∧
    MirWpConverges canaryLoopCountDownBody
      (initMachineStateWithCallees canaryLoopCountDownBody [.scalar ⟨n, 1⟩] [canaryCountDownBody])
      (mirNormalPost (fun v _ => v = .scalar ⟨0, 1⟩)) := by
  have hMem := symMemCompat_entry canaryLoopCountDownCfg
  have hLoop := symProgExecTreeUntil_loop_acc (R := fun a b : Nat => a < b)
    (cfg := canaryLoopCountDownCfg) hMem canaryCountDownStop
    (post := mirNormalPost (fun v _ => v = .scalar ⟨0, 1⟩))
    canaryLoopCDInv (fun k s hInv =>
      match canaryLoopCD_iter k s hInv with
      | ⟨cuts, fuel, p, env, hs, _, hH⟩ => ⟨cuts, fuel, p, env, hs, hH⟩)
  have hEntry : canaryLoopCDInv n
      ((symProgEntry canaryLoopCountDownCfg [.scalar (canaryIn 0)]).toMachineStateOver
        (symEntryMemory canaryLoopCountDownCfg) (fun _ => n)) :=
    ⟨hLt, Or.inl (by rw [canaryLoopCD_entry_eq])⟩
  obtain ⟨N, hDone⟩ := hLoop n (natLt_acc n) _ hEntry
  have hExec := symProgEntry_execWithinSteps_of_reachesDone hDone
  exact ⟨⟨N, hExec⟩, mirWpConverges_of_reachesDoneWithinV2026 hExec⟩

set_option maxHeartbeats 5000 in
/-- **Explicit quadratic bound** for the same nested loop
(`symProgExecTreeUntil_loop_var`): `loop_countdown(n)` returns `0_u8` within
`Σ_{k ≤ n} (5 + (k * 3 + 3))` trusted steps — the variable per-iteration
budget of the cut looped callee is kept, not existentially discarded. -/
theorem canary_loopCountDown_execWithinSteps_bound (n : Nat) (hLt : n < 256) :
    ExecWithinStepsV2026 canaryLoopCountDownBody [.scalar ⟨n, 1⟩] [canaryCountDownBody]
      (mirNormalPost (fun v _ => v = .scalar ⟨0, 1⟩))
      (natSumBelow (fun k => 5 + (k * 3 + 3)) (n + 1)) := by
  have hLoop := symProgExecTreeUntil_loop_var (cfg := canaryLoopCountDownCfg)
    (symMemCompat_entry canaryLoopCountDownCfg) canaryCountDownStop
    (post := mirNormalPost (fun v _ => v = .scalar ⟨0, 1⟩))
    canaryLoopCDInv (fun k => 5 + (k * 3 + 3)) canaryLoopCD_iter
  have hEntry : canaryLoopCDInv n
      ((symProgEntry canaryLoopCountDownCfg [.scalar (canaryIn 0)]).toMachineStateOver
        (symEntryMemory canaryLoopCountDownCfg) (fun _ => n)) :=
    ⟨hLt, Or.inl (by rw [canaryLoopCD_entry_eq])⟩
  exact symProgEntry_execWithinSteps_of_reachesDone (hLoop n _ hEntry)

/-- The explicit bound evaluates (e.g. `n = 3`: `8 + 11 + 14 + 17 = 50` steps). -/
theorem canary_loopCountDown_bound_3 :
    natSumBelow (fun k => 5 + (k * 3 + 3)) (3 + 1) = 50 := rfl

/-! ### 3-tier modular nested-loop callee (`boundedReach_loop_nat_var`) -/

/-- `fn call_loop_cd(n: u8) -> u8 { loop_countdown(n) }`: calls the quadratic
looped callee `loop_countdown` (which itself calls the looped callee
`count_down`). Neither loop is ever inlined in the caller! -/
def canaryCallLoopCDBody : CapturedMir :=
  { defPath := "canary::call_loop_cd"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [canaryDecl "_0", canaryDecl "n"]
    basicBlocks :=
      [ { statements := []
          terminator := canaryCall "canary::loop_countdown" (.copy (canaryLocalPlace 1)) 0 1
          isCleanup := false }
      , { statements := []
          terminator := canaryTerm .return_
          isCleanup := false } ]
    fnAbi := canaryFnAbi
    layouts := canaryLayouts
    allocations := [] }

def canaryCallLoopCDCfg : SymConfig :=
  { body := canaryCallLoopCDBody
    callees := [canaryLoopCountDownBody, canaryCountDownBody] }

set_option maxHeartbeats 4000 in
theorem canaryLoopCD_iter_callee_dead (i cdSteps : Nat) :
    symProgExecTreeUntil canaryCallLoopCDCfg [canaryCountDownCut cdSteps]
        canaryCountDownStop 5
        (canaryLoopCDHdr (some canaryLoopCountDownBody) (canaryIn i) .dead) =
      canaryLoopCDIterTree (some canaryLoopCountDownBody) (canaryIn i) .dead cdSteps := rfl

set_option maxHeartbeats 4000 in
theorem canaryLoopCD_iter_callee_init (i cdSteps : Nat) :
    symProgExecTreeUntil canaryCallLoopCDCfg [canaryCountDownCut cdSteps]
        canaryCountDownStop 5
        (canaryLoopCDHdr (some canaryLoopCountDownBody) (canaryIn i)
          (.init (.scalar (.const ⟨0, 1⟩)))) =
      canaryLoopCDIterTree (some canaryLoopCountDownBody) (canaryIn i)
        (.init (.scalar (.const ⟨0, 1⟩))) cdSteps := rfl

set_option maxHeartbeats 5000 in
/-- **Quadratic looped-callee contract (`boundedReach_loop_nat_var` +
`SymTreeFramedUntil.callCut_of_depContract`)**: proves ONCE above EVERY caller
stack that `loop_countdown(n)` (whose loop body cuts `count_down(k)` on each
iteration) returns `0_u8` within the EXPLICIT quadratic step bound
`natSumBelow (fun k => 5 + (k * 3 + 3)) (env 0 + 1)`. -/
theorem canaryLoopCD_depContract {base : Memory}
    (hMem : SymMemCompat canaryCallLoopCDCfg base) :
    SymDepCalleeContract canaryCallLoopCDCfg base canaryLoopCountDownBody
      [.scalar (canaryIn 0)] (fun env => env 0 < 256) (.scalar (.const ⟨0, 1⟩))
      (fun env => natSumBelow (fun k => 5 + (k * 3 + 3)) (env 0 + 1)) := by
  have hCD := canaryCountDown_depContract_cfg canaryCallLoopCDCfg hMem
  refine symDepCalleeContract_of_returnReach
    (fun env callerR restR hClosed hRetOk hLt0 => ?_)
  let Inv : Nat → MachineState → Prop := fun k st =>
    k < 256 ∧
      (st = (symProgOnto (callerR :: restR)
          (canaryLoopCDHdr (some canaryLoopCountDownBody) (canaryIn 0) .dead)).toMachineStateOver
          base (symEnvUpdate env 0 k) ∨
       st = (symProgOnto (callerR :: restR)
          (canaryLoopCDHdr (some canaryLoopCountDownBody) (canaryIn 0)
            (.init (.scalar (.const ⟨0, 1⟩))))).toMachineStateOver
          base (symEnvUpdate env 0 k))
  have hLoop := boundedReach_loop_nat_var (body := canaryCallLoopCDCfg.body)
    (Post := SymReturnState base callerR restR
      (fun _ val => val = (SymVal.scalar (.const ⟨0, 1⟩)).eval env))
    Inv (fun k => 5 + (k * 3 + 3)) (fun k s hInv => ?_)
  · have hEntryEq : symCalleeEntry canaryLoopCountDownBody [.scalar (canaryIn 0)] [] =
        canaryLoopCDHdr (some canaryLoopCountDownBody) (canaryIn 0) .dead := rfl
    have hEntryInv : Inv (env 0) ((symProgOnto (callerR :: restR)
        (symCalleeEntry canaryLoopCountDownBody [.scalar (canaryIn 0)] [])).toMachineStateOver
        base env) := by
      rw [hEntryEq]
      refine ⟨hLt0, Or.inl ?_⟩
      unfold symProgOnto SymProg.toMachineStateOver SymProg.toMemoryOver SymFrame.eval
        symSlotsEval canaryLoopCDHdr
      dsimp only [List.map, SymSlot.eval, SymVal.eval, canaryIn, List.nil_append]
      rw [symStackEval_closed hClosed env 0 (env 0)]
      show ({ frame := { blockIdx := 0, stmtIdx := 0
                         locals := [.uninit, .init (.scalar ⟨env 0, 1⟩), .dead] }, .. } :
          MachineState) =
        { frame := { blockIdx := 0, stmtIdx := 0
                     locals := [.uninit, .init (.scalar ⟨symEnvUpdate env 0 (env 0) 0, 1⟩),
                       .dead] }, .. }
      rw [symEnvUpdate_self]
    exact hLoop (env 0) _ hEntryInv
  · obtain ⟨hkLt, hForm⟩ := hInv
    have hHdr : ∃ tmp : SymSlot,
        s = (symProgOnto (callerR :: restR)
          (canaryLoopCDHdr (some canaryLoopCountDownBody) (canaryIn 0) tmp)).toMachineStateOver
          base (symEnvUpdate env 0 k) ∧
        symProgExecTreeUntil canaryCallLoopCDCfg [canaryCountDownCut (k * 3 + 3)]
          canaryCountDownStop 5
          (canaryLoopCDHdr (some canaryLoopCountDownBody) (canaryIn 0) tmp) =
          canaryLoopCDIterTree (some canaryLoopCountDownBody) (canaryIn 0) tmp (k * 3 + 3) := by
      cases hForm with
      | inl hs => exact ⟨.dead, hs, canaryLoopCD_iter_callee_dead 0 (k * 3 + 3)⟩
      | inr hs =>
        exact ⟨.init (.scalar (.const ⟨0, 1⟩)), hs, canaryLoopCD_iter_callee_init 0 (k * 3 + 3)⟩
    obtain ⟨tmp, hs, hTree⟩ := hHdr
    subst hs
    have hStep := symProgExecTreeUntil_onto_until hMem
      (retPost := fun _ val => val = (SymVal.scalar (.const ⟨0, 1⟩)).eval env)
      (Q := fun s' => ∃ k', k' < k ∧ Inv k' s')
      (env := symEnvUpdate env 0 k) hRetOk hTree (by
      refine .branch trivial (symAltsHold_cons ?_ (symAltsHold_cons ?_ symAltsHold_nil))
      · intro _
        exact .ret trivial rfl
      · intro hNe
        cases k with
        | zero =>
          exact False.elim (hNe 0 (List.Mem.head _) (symEnvUpdate_self env 0 0))
        | succ m =>
          have hmLt : m < 256 := Nat.lt_trans (Nat.lt_succ_self m) hkLt
          have hPre : condsHold (symEnvUpdate env 0 (m + 1)) (canaryDecPre (canaryIn 0)) := by
            refine ⟨⟨⟨(by decide : (1 : Nat) ≠ 0), rfl⟩, ?_, ?_⟩, trivial⟩
            · show 1 ≤ symEnvUpdate env 0 (m + 1) 0
              rw [symEnvUpdate_self]
              exact Nat.succ_le_succ (Nat.zero_le m)
            · show Nat.sub (symEnvUpdate env 0 (m + 1) 0) 1 < scalarModulus 1
              rw [symEnvUpdate_self]
              exact hmLt
          have hSemPre : symEnvUpdate env 0 (m + 1) 0 < 256 := by
            rw [symEnvUpdate_self]
            exact hkLt
          refine SymTreeFramedUntil.callCut_of_depContract hCD (Nat.le_of_eq (by
            show symEnvUpdate env 0 (m + 1) 0 * 3 + 3 = (m + 1) * 3 + 3
            rw [symEnvUpdate_self])) rfl rfl trivial trivial hSemPre
            (.cont hPre ⟨m, Nat.lt_succ_self m, hmLt, Or.inr ?_⟩)
          unfold symProgOnto SymProg.toMachineStateOver SymProg.toMemoryOver SymFrame.eval
            symSlotsEval canaryLoopCDHdr
          dsimp only [List.map, SymSlot.eval, SymVal.eval, List.nil_append]
          rw [canaryCountDownDec_eval_succ (symEnvUpdate env 0 (m + 1))
            (symEnvUpdate_self env 0 (m + 1)) hmLt,
            symStackEval_closed hClosed env 0 (m + 1),
            symStackEval_closed hClosed env 0 m]
          show ({ frame := { blockIdx := 0, stmtIdx := 0
                             locals := [ .uninit, .init (.scalar ⟨m, 1⟩)
                                       , .init (.scalar ⟨0, 1⟩) ] }, .. } : MachineState) =
            { frame := { blockIdx := 0, stmtIdx := 0
                         locals := [ .uninit, .init (.scalar ⟨symEnvUpdate env 0 m 0, 1⟩)
                                   , .init (.scalar ⟨0, 1⟩) ] }, .. }
          rw [symEnvUpdate_self])
    have hLe := canaryLoopCD_iterMax_le (some canaryLoopCountDownBody) tmp k
    cases hStep with
    | inl hRet => exact Or.inl (BoundedReachV2026.mono hLe hRet)
    | inr hNext => exact Or.inr (BoundedReachV2026.mono hLe hNext)

def canaryLoopCDCut (steps : Nat) : SymCallCut :=
  { callee := "canary::loop_countdown"
    typeArgs := some []
    tyFuel := 1
    arity := 1
    summary := fun args =>
      match canaryOneScalarArg args with
      | some _ => some { ret := .scalar (.const ⟨0, 1⟩), pre := [], steps := steps }
      | none => none }

def canaryCallLoopCDTree (b : SymScalar) (steps : Nat) : SymPathTree :=
  .callCut
    { callee := "canary::loop_countdown", args := [.scalar b], ret := .scalar (.const ⟨0, 1⟩)
      pre := [], steps := steps
      entry := symCalleeEntry canaryLoopCountDownBody [.scalar b]
        [ { callerBody := canaryCallLoopCDBody
            frame := { blockIdx := 0, stmtIdx := 0, locals := [.uninit, .init (.scalar b)] }
            destination := canaryLocalPlace 0
            returnTarget := 1
            returnUnwind := .continue_ } ]
      cont :=
        { frame := { blockIdx := 1, stmtIdx := 0
                     locals := [.init (.scalar (.const ⟨0, 1⟩)), .init (.scalar b)] }
          stack := []
          active := some canaryCallLoopCDBody } }
    []
    (.ret (.scalar (.const ⟨0, 1⟩))
      { frame := { blockIdx := 1, stmtIdx := 0
                   locals := [.init (.scalar (.const ⟨0, 1⟩)), .init (.scalar b)] }
        stack := []
        active := some canaryCallLoopCDBody }
      [])

set_option maxHeartbeats 3000 in
theorem canary_callLoopCD_tree (i steps : Nat) :
    symProgExecTree canaryCallLoopCDCfg [canaryLoopCDCut steps] 2
        (symProgEntry canaryCallLoopCDCfg [.scalar (canaryIn i)]) =
      canaryCallLoopCDTree (canaryIn i) steps := rfl

set_option maxHeartbeats 4000 in
/-- **3-tier modular nested-loop canary (`call_loop_cd -> loop_countdown -> count_down`)**:
cuts `loop_countdown(n)` in O(1) caller fuel (`fuel = 2`, inlining NEITHER
loop) via `canaryLoopCD_depContract`, keeping the exact quadratic bound
`2 + Σ_{k ≤ n} (5 + (k * 3 + 3))`. -/
theorem canary_callLoopCD_execWithinSteps (n : Nat) (hLt : n < 256) :
    ExecWithinStepsV2026 canaryCallLoopCDBody [.scalar ⟨n, 1⟩]
      [canaryLoopCountDownBody, canaryCountDownBody]
      (mirNormalPost (fun v _ => v = .scalar ⟨0, 1⟩))
      (2 + natSumBelow (fun k => 5 + (k * 3 + 3)) (n + 1)) := by
  refine symProgExecTree_entry_execWithinSteps (cfg := canaryCallLoopCDCfg) (env := fun _ => n)
    (canary_callLoopCD_tree 0 (natSumBelow (fun k => 5 + (k * 3 + 3)) (n + 1))) ?_
  exact SymTreeHolds.callCut_of_depContract
    (canaryLoopCD_depContract (symMemCompat_entry canaryCallLoopCDCfg))
    (Nat.le_refl _) rfl rfl trivial trivial hLt (.ret trivial rfl)

theorem canary_callLoopCD_bound_3 :
    2 + natSumBelow (fun k => 5 + (k * 3 + 3)) (3 + 1) = 52 := rfl

/-! ### Setup prefix + site-aware fresh-variable loop (`symProgExecTreeAt_loop`) -/

/-- `fn setup_loop(x: u8) -> u8 { let mut y = x; loop { if y == 0 { return 0; } y = dec(y); } }`
(`bb0` setup copy into `_2` + jump to header `bb1`; `bb1` switch on `_2`;
`bb2` return `0`; `bb3` call `dec(_2)` back to `bb1`, preserving `_1 = x`). -/
def canarySetupLoopBody : CapturedMir :=
  { defPath := "canary::setup_loop"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [canaryDecl "_0", canaryDecl "x", canaryDecl "y"]
    basicBlocks :=
      [ { statements :=
            [ canaryStmt (.storageLive 2)
            , canaryStmt (.assign (canaryLocalPlace 2) (.use (.copy (canaryLocalPlace 1)))) ]
          terminator := canaryTerm (.goto 1)
          isCleanup := false }
      , { statements := []
          terminator := canaryTerm (.switchInt (.copy (canaryLocalPlace 2))
            { branches := [(0, 2)], otherwise := 3 })
          isCleanup := false }
      , { statements := [canaryStmt (.assign (canaryLocalPlace 0) (.use (canaryConstU8 0)))]
          terminator := canaryTerm .return_
          isCleanup := false }
      , { statements := []
          terminator := canaryCall "canary::dec" (.copy (canaryLocalPlace 2)) 2 1
          isCleanup := false } ]
    fnAbi := canaryFnAbi
    layouts := canaryLayouts
    allocations := [] }

def canarySetupLoopCfg : SymConfig :=
  { body := canarySetupLoopBody, callees := [canaryDecBody] }

def canarySetupLoopStop (p : SymProg) : Bool :=
  Nat.beq p.frame.blockIdx 1 && Nat.beq p.frame.stmtIdx 0

def canarySetupLoopHdr (act : Option CapturedMir) (x y : SymScalar) : SymProg :=
  { frame := { blockIdx := 1, stmtIdx := 0
               locals := [.uninit, .init (.scalar x), .init (.scalar y)] }
    stack := []
    active := act }

def canaryDecAutoFreshCutsAt (p : SymProg) : List SymCallCut :=
  [ { callee := "canary::dec"
      typeArgs := some []
      tyFuel := 1
      arity := 1
      summary := fun args =>
        match canaryOneScalarArg args with
        | some y =>
          some { ret := .scalar (.var (symProgNextFreshVar p) 1), pre := canaryDecPre y
                 steps := 2 }
        | none => none } ]

def canarySetupLoopSaved (x y : SymScalar) : SymSaved :=
  { callerBody := canarySetupLoopBody
    frame := { blockIdx := 3, stmtIdx := 0
               locals := [.uninit, .init (.scalar x), .init (.scalar y)] }
    destination := canaryLocalPlace 2
    returnTarget := 1
    returnUnwind := .continue_ }

def canarySetupLoopIterTree (act : Option CapturedMir) : SymPathTree :=
  .branch
    [ (.switchBranchEq (canaryIn 1) 0 [],
        .ret (.concrete (.scalar ⟨0, 1⟩))
          { frame := { blockIdx := 2, stmtIdx := 1
                       locals := [ .init (.concrete (.scalar ⟨0, 1⟩))
                                 , .init (.scalar (canaryIn 0))
                                 , .init (.scalar (canaryIn 1)) ] }
            stack := []
            active := act }
          [])
    , (.switchBranchOtherwise (canaryIn 1) [0],
        .callCut
          { callee := "canary::dec", args := [.scalar (canaryIn 1)]
            ret := .scalar (.var 2 1), pre := canaryDecPre (canaryIn 1), steps := 2
            entry := symCalleeEntry canaryDecBody [.scalar (canaryIn 1)]
              [canarySetupLoopSaved (canaryIn 0) (canaryIn 1)]
            cont := canarySetupLoopHdr (some canarySetupLoopBody) (canaryIn 0) (canaryIn 2) }
          []
          (.cont (canarySetupLoopHdr (some canarySetupLoopBody) (canaryIn 0) (canaryIn 2)) [])) ]
    []

set_option maxHeartbeats 4000 in
theorem canarySetupLoop_prefix_tree :
    symProgExecTreeUntil canarySetupLoopCfg [] canarySetupLoopStop 3
        (symProgEntry canarySetupLoopCfg [.scalar (canaryIn 0)]) =
      .cont (canarySetupLoopHdr none (canaryIn 0) (canaryIn 0)) [] := rfl

set_option maxHeartbeats 4000 in
theorem canarySetupLoop_iter_none :
    symProgExecTreeAt canarySetupLoopCfg canaryDecAutoFreshCutsAt canarySetupLoopStop 3
        (canarySetupLoopHdr none (canaryIn 0) (canaryIn 1)) =
      canarySetupLoopIterTree none := rfl

set_option maxHeartbeats 4000 in
theorem canarySetupLoop_iter_some :
    symProgExecTreeAt canarySetupLoopCfg canaryDecAutoFreshCutsAt canarySetupLoopStop 3
        (canarySetupLoopHdr (some canarySetupLoopBody) (canaryIn 0) (canaryIn 1)) =
      canarySetupLoopIterTree (some canarySetupLoopBody) := rfl

/-- Rank extracted from local `_2` (`y`) of `setup_loop` (explicit arms, zero
`_sparseCasesOn`). -/
def canarySetupLoopRank (st : MachineState) : Nat :=
  match get? st.frame.locals 2 with
  | none => 0
  | some sl =>
    match sl with
    | .dead => 0
    | .uninit => 0
    | .init v =>
      match v with
      | .unit => 0
      | .scalar sc => sc.bits
      | .ptr _ _ => 0
      | .aggregate _ _ => 0
      | .uninit => 0

theorem canarySetupDec_depRelContract {base : Memory}
    (hMem : SymMemCompat canarySetupLoopCfg base) :
    SymDepRelCalleeContract canarySetupLoopCfg base canaryDecBody [.scalar (canaryIn 1)]
      (fun env => condsHold env (canaryDecPre (canaryIn 1))) 1
      (fun env bits => bits = ((canaryCountDownDec (canaryIn 1)).eval env).bits) (fun _ => 2) :=
  (symCalleeContract_of_run hMem (rfl : symProgRunSteps canarySetupLoopCfg 2
    (symCalleeEntry canaryDecBody [.scalar (canaryIn 1)] []) =
    .ret (.scalar (canaryCountDownDec (canaryIn 1)))
      { frame := { blockIdx := 0, stmtIdx := 1
                   locals := [ .init (.scalar (canaryCountDownDec (canaryIn 1)))
                             , .init (.scalar (canaryIn 1)) ] }
        stack := []
        active := some canaryDecBody }
      (canaryDecPre (canaryIn 1)))).to_depContract.to_depRelContract (fun env hPre => by
    obtain ⟨⟨_, hGe, hLt⟩, _⟩ := hPre
    have hGe' : 1 ≤ env 1 := hGe
    have hLt' : Nat.sub (env 1) 1 < 256 := hLt
    rw [SymScalar.eval_binOp, SymScalar.eval_const, SymScalar.eval_var]
    show ((symBinOpEval .subUnchecked false ⟨env 1, 1⟩ ⟨1, 1⟩).getD symDefaultScalar).sizeBytes = 1
    unfold symBinOpEval evalScalarBinOp
    dsimp only [Nat.beq, scalarModulus, Nat.pow, Nat.mul]
    rw [Nat.ble_eq_true_of_le hGe', nat_ble_false_of_lt hLt']
    rfl)

/-- Invariant of `setup_loop`: preserves original `x` in `_1` and tracks
countdown `y = k < 256` in `_2`. -/
def canarySetupLoopInv (x : Nat) (st : MachineState) : Prop :=
  ∃ (k : Nat) (act : Option CapturedMir), k < 256 ∧
    (act = none ∨ act = some canarySetupLoopBody) ∧
    st = (canarySetupLoopHdr act (canaryIn 0) (canaryIn 1)).toMachineStateOver
      (symEntryMemory canarySetupLoopCfg) (symEnvUpdate (fun _ => x) 1 k)

set_option maxHeartbeats 5000 in
/-- **End-to-end setup prefix + site-aware fresh-variable loop canary**:
composes `symProgExecTreeUntil_setup_loop` (`bb0 -> bb1`) with
`symProgExecTreeAt_loop` (`symProgNextFreshVar` automatically allocates fresh
`var 2` inside the loop body, preserving untouched local `_1 = x`), proving
real trusted execution returning `0_u8` within `3 + (n + 1) * 5` steps. -/
theorem canary_setupLoopFresh_execWithinSteps (n : Nat) (hLt : n < 256) :
    ExecWithinStepsV2026 canarySetupLoopBody [.scalar ⟨n, 1⟩] [canaryDecBody]
      (mirNormalPost (fun v _ => v = .scalar ⟨0, 1⟩)) (3 + (n + 1) * 5) := by
  have hMem := symMemCompat_entry canarySetupLoopCfg
  have hRelDec := canarySetupDec_depRelContract hMem
  have hLoop := symProgExecTreeAt_loop (cfg := canarySetupLoopCfg) hMem
    (cutsAt := canaryDecAutoFreshCutsAt) (stop := canarySetupLoopStop) (fuel := 3) (B := 5)
    (post := mirNormalPost (fun v _ => v = .scalar ⟨0, 1⟩))
    (canarySetupLoopInv n) canarySetupLoopRank (fun s hInv => ?_)
  · refine symProgExecTreeUntil_setup_loop (cfg := canarySetupLoopCfg) (env := fun _ => n)
      (cap := n) (B := 5) (canarySetupLoopInv n) canarySetupLoopRank canarySetupLoop_prefix_tree
      ?_ hLoop
    refine .cont trivial ⟨⟨n, none, hLt, Or.inl rfl, ?_⟩, Nat.le_refl n⟩
    unfold SymProg.toMachineStateOver SymProg.toMemoryOver SymFrame.eval symSlotsEval
      canarySetupLoopHdr
    dsimp only [List.map, SymSlot.eval, SymVal.eval, canaryIn]
    rw [SymScalar.eval_var, SymScalar.eval_var, SymScalar.eval_var,
      symEnvUpdate_ne (fun _ => n) n (by decide : (0 : Nat) ≠ 1), symEnvUpdate_self]
    rfl
  · obtain ⟨k, act, hkLt, hAct, hs⟩ := hInv
    have hTree : symProgExecTreeAt canarySetupLoopCfg canaryDecAutoFreshCutsAt
        canarySetupLoopStop 3 (canarySetupLoopHdr act (canaryIn 0) (canaryIn 1)) =
        canarySetupLoopIterTree act := by
      cases hAct with
      | inl h => subst h; exact canarySetupLoop_iter_none
      | inr h => subst h; exact canarySetupLoop_iter_some
    refine ⟨canarySetupLoopHdr act (canaryIn 0) (canaryIn 1),
      symEnvUpdate (fun _ => n) 1 k, hs, ?_, ?_⟩
    · rw [hTree]
      exact Nat.le_refl 5
    · rw [hTree]
      refine .branch trivial (symAltsHold_cons ?_ (symAltsHold_cons ?_ symAltsHold_nil))
      · intro _
        exact .ret trivial rfl
      · intro hNe
        cases k with
        | zero => exact False.elim (hNe 0 (List.Mem.head _) (symEnvUpdate_self (fun _ => n) 1 0))
        | succ m =>
          have hmLt : m < 256 := Nat.lt_trans (Nat.lt_succ_self m) hkLt
          have hPre : condsHold (symEnvUpdate (fun _ => n) 1 (m + 1))
              (canaryDecPre (canaryIn 1)) := by
            refine ⟨⟨⟨(by decide : (1 : Nat) ≠ 0), rfl⟩, ?_, ?_⟩, trivial⟩
            · show 1 ≤ symEnvUpdate (fun _ => n) 1 (m + 1) 1
              rw [symEnvUpdate_self]
              exact Nat.succ_le_succ (Nat.zero_le m)
            · show Nat.sub (symEnvUpdate (fun _ => n) 1 (m + 1) 1) 1 < scalarModulus 1
              rw [symEnvUpdate_self]
              exact hmLt
          refine SymTreeHolds.callCut_of_depRelContract (freshId := 2) (retWidth := 1)
            hRelDec (Nat.le_refl 2) rfl rfl rfl rfl rfl trivial hPre hPre (fun retBits hRel => ?_)
          have hDecBits : retBits = m := by
            have hEval : (canaryCountDownDec (canaryIn 1)).eval
                (symEnvUpdate (fun _ => n) 1 (m + 1)) = ⟨m, 1⟩ := by
              rw [canaryCountDownDec, SymScalar.eval_binOp, SymScalar.eval_const]
              show (symBinOpEval .subUnchecked false
                ⟨symEnvUpdate (fun _ => n) 1 (m + 1) 1, 1⟩ ⟨1, 1⟩).getD symDefaultScalar = ⟨m, 1⟩
              rw [symEnvUpdate_self]
              unfold symBinOpEval evalScalarBinOp
              dsimp only [Nat.beq, scalarModulus, Nat.pow, Nat.mul]
              rw [nat_ble_one_succ m, show Nat.sub (m + 1) 1 = m from Nat.add_sub_cancel m 1,
                nat_ble_false_of_lt hmLt]
              rfl
            rw [hRel, hEval]
          refine .cont trivial ⟨⟨m, some canarySetupLoopBody, hmLt, Or.inr rfl, ?_⟩, ?_⟩
          · unfold SymProg.toMachineStateOver SymProg.toMemoryOver SymFrame.eval symSlotsEval
              canarySetupLoopHdr
            dsimp only [List.map, SymSlot.eval, SymVal.eval, canaryIn]
            rw [SymScalar.eval_var, SymScalar.eval_var, SymScalar.eval_var, SymScalar.eval_var,
              symEnvUpdate_ne _ retBits (by decide : (0 : Nat) ≠ 2),
              symEnvUpdate_ne (fun _ => n) (m + 1) (by decide : (0 : Nat) ≠ 1),
              symEnvUpdate_ne (fun _ => n) m (by decide : (0 : Nat) ≠ 1),
              symEnvUpdate_self, symEnvUpdate_self, hDecBits]
            rfl
          · subst hs
            show canarySetupLoopRank
                ((canarySetupLoopHdr (some canarySetupLoopBody) (canaryIn 0)
                  (canaryIn 2)).toMachineStateOver (symEntryMemory canarySetupLoopCfg)
                  (symEnvUpdate (symEnvUpdate (fun _ => n) 1 (m + 1)) 2 retBits)) <
              canarySetupLoopRank
                ((canarySetupLoopHdr act (canaryIn 0) (canaryIn 1)).toMachineStateOver
                  (symEntryMemory canarySetupLoopCfg) (symEnvUpdate (fun _ => n) 1 (m + 1)))
            unfold canarySetupLoopRank SymProg.toMachineStateOver SymFrame.eval symSlotsEval
              canarySetupLoopHdr
            dsimp only [List.map, SymSlot.eval, SymVal.eval, canaryIn, get?]
            rw [SymScalar.eval_var, SymScalar.eval_var, SymScalar.eval_var, SymScalar.eval_var,
              symEnvUpdate_self, symEnvUpdate_self, hDecBits]
            exact Nat.lt_succ_self m

/-! ### Anti-forgery for caller loop rules (diverging loop cannot be discharged) -/

private theorem canarySpin_not_reachesDone (env : SymEnv) (post : MirOutcome → Prop) :
    ∀ N : Nat,
      ¬ ReachesDoneWithinV2026 canarySpinCfg.body post N
          (canarySpinEntry.toMachineStateOver (symEntryMemory canarySpinCfg) env)
  | 0, h => h
  | N + 1, h => by
    have h1 : symProgStep canarySpinCfg canarySpinEntry = .step canarySpinEntry [] := rfl
    have hStep := symProgStep_v2026_sound_over (symMemCompat_entry canarySpinCfg) h1 env trivial
    cases h with
    | inl hDone =>
      obtain ⟨_, hD, _⟩ := hDone
      rw [hStep] at hD
      cases hD
    | inr hNext =>
      obtain ⟨s', hS, hRest⟩ := hNext
      rw [hStep] at hS
      injection hS with hEq
      subst hEq
      exact canarySpin_not_reachesDone env post N hRest

/-- **Anti-forgery (caller loop rules)**: on the diverging self-loop
`canarySpinEntry`, NO invariant, NO rank/accessible order
(`reachesOrCut_loop_nat_bounded`, `reachesOrCut_loop_acc`, or
`reachesOrCut_loop_nat_var`), and NO step bound can discharge a loop proof
against the trusted machine. -/
theorem canary_loop_nonterm_refuted (env : SymEnv) (post : MirOutcome → Prop) :
    (∀ (Inv : MachineState → Prop) (rank : MachineState → Nat) (B : Nat),
      Inv (canarySpinEntry.toMachineStateOver (symEntryMemory canarySpinCfg) env) →
      (∀ s, Inv s →
        ReachesOrCutWithinV2026 canarySpinCfg.body post
          (fun s' => Inv s' ∧ rank s' < rank s) B s) → False) ∧
    (∀ (α : Type) (R : α → α → Prop) (Inv : α → MachineState → Prop) (a : α),
      Acc R a →
      Inv a (canarySpinEntry.toMachineStateOver (symEntryMemory canarySpinCfg) env) →
      (∀ x s, Inv x s →
        ∃ B, ReachesOrCutWithinV2026 canarySpinCfg.body post
          (fun s' => ∃ x', R x' x ∧ Inv x' s') B s) → False) ∧
    (∀ (Inv : Nat → MachineState → Prop) (B : Nat → Nat) (k : Nat),
      Inv k (canarySpinEntry.toMachineStateOver (symEntryMemory canarySpinCfg) env) →
      (∀ r s, Inv r s →
        ReachesOrCutWithinV2026 canarySpinCfg.body post
          (fun s' => ∃ r', r' < r ∧ Inv r' s') (B r) s) → False) :=
  ⟨fun Inv rank B hInv hStep =>
    canarySpin_not_reachesDone env post _
      (reachesOrCut_loop_nat_bounded Inv rank B hStep _ hInv),
   fun _ _ Inv a hAcc hInv hStep =>
    match reachesOrCut_loop_acc Inv hStep a hAcc _ hInv with
    | ⟨N, hDone⟩ => canarySpin_not_reachesDone env post N hDone,
   fun Inv B k hInv hStep =>
    canarySpin_not_reachesDone env post _
      (reachesOrCut_loop_nat_var Inv B hStep k _ hInv)⟩

end Anneal.MirSymExec.SymTreeV2026
