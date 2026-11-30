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
import Init.Data.Fin.Basic
import Init.Data.BitVec.BasicAux
import Init.Data.UInt.BasicAux
import Init.Data.List.Basic
import Trusted
import Anneal.Firewall
import Anneal.InitLemmas
import Anneal.LeBytes
import Anneal.BitValidity
import Anneal.ByteCodec
import Anneal.MirTyEqV2026
import Anneal.Framework.StepWp
import Anneal.ConjunctiveWp.WlpV2026
import Anneal.StepBound.StepBoundV2026
import Anneal.Generic.MemFrameExtV2026

/-!
# Arity-Stable Stepping Shield, Return-Memory Framing, `LeBytes` Bridge, &
`MarkerCrate` Combinators over `V2026_06_01`
(`Anneal.MirWp.ReturnMemAndLeBytesV2026`)

Converges `google/zerocopy#4880` (`V2StepShield`, `V2ReturnMem`) and `#4869`
(`LeBytesBridge`, `MarkerCrate`) directly onto unmodified
`Trusted.Rustc.V2026_06_01.MirSemantics` (`stepMirFn`, `v2026Step`, `evalStmt`,
`evalTerminator`, `writeReturnDestination`, `disableFrameBorrows`,
`encodeLittleEndianBytes`, `encodeScalarBytes`, `decodeLittleEndianBytes`,
`decodeScalarBytes`):

1. **Arity-Stable Stepping Shield (`StepShieldV2026`, `RunsV2026`,
   `RunsToV2026`):** Structure-instance builders (`frameV2026`, `stateV2026`,
   `stackStateV2026`), `@[irreducible]` single-step barrier `StepShieldV2026`,
   fuel-hiding `@[irreducible]` `RunsV2026`, and arity-stable single-step
   lemmas (`v2026Step_stmt`, `v2026Step_term`, `v2026Step_assign_local`,
   `v2026Step_storageLive`, `v2026Step_storageDead`, `v2026Step_nop`,
   `v2026Step_goto`, `v2026Step_switchInt`, `v2026Step_assert`,
   `v2026Step_return_ok`).
2. **Return-Memory & Caller-Memory Framing (`FramedMemV2026`,
   `ReturnMemV2026`):** Writable-allocation framing over `V2026_06_01` `Memory`
   with `refl`, `trans`, disjoint global-write preservation, and bridge to
   `Anneal.Generic.MemFrameExtV2026`, paired with Tree-Borrows-aware
   `ReturnMemV2026` isolating caller locals, caller stack, deeper/disjoint
   borrows, and return-slot writes across `writeReturnDestination` and
   `evalTerminator .return_`.
3. **Little-Endian Byte Bridge (`LeBytesBridgeV2026`):** Constructive,
   `propext`-only bridge between `Anneal.LeBytes` and
   `Trusted.Rustc.V2026_06_01.MirSemantics.Bytes` (`AbstractByte`,
   `encodeLittleEndianBytes`, `encodeScalarBytes`, `decodeLittleEndianBytes`,
   `decodeScalarBytes`), `Anneal.BitValidity`, and `Anneal.ByteCodec`, with
   wrapping vs exact bounds, `.uninit` rejection, injectivity, and closed-form
   `u16`/`u32`/`u64` round-trips.
4. **Zero-Arg Unit Marker Combinators (`MarkerCrateV2026`):** Computable
   exhaustive recognizer `isCanonicalZeroArgUnitBodyV2026` (zero
   `_sparseCasesOn`, zero `noncomputable`), single-body total discharge
   (`unit0_safe_verified_v2026`, `marker_safe_and_at_v2026`), and reflective
   batch discharge (`allCanonicalZeroArgBodiesV2026`,
   `allCanonicalUnitMarkersV2026`).
-/

namespace Anneal.MirWp

open Trusted.Sequence
open Trusted.VerificationResult
open Trusted.Rustc.V2026_06_01.Layout
open Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics
open Anneal.Firewall
open Anneal.InitLemmas
open Anneal.MirFuelFree
open Anneal.Framework.StepWp
open Anneal.ConjunctiveWp
open Anneal.StepBound
open Anneal.Rustc.V2026_06_01.SymbolicEval (mirNormalPost)
open Anneal.PureLift.SpatialMemV2026
open Anneal.Generic

/-! ## Part I: Arity-Stable `StepShieldV2026` & `RunsV2026` (`#4880` `V2StepShield`) -/

/-- Build a `StackFrame` using structure-instance syntax, insulating proofs
from positional constructor arity changes. -/
abbrev frameV2026 (blockIdx : BasicBlockIdx) (stmtIdx : Nat)
    (locals : List LocalSlot) : StackFrame :=
  { blockIdx := blockIdx, stmtIdx := stmtIdx, locals := locals }

/-- Advance `frame` to the next statement with updated locals `locals`. -/
abbrev nextStmtFrameV2026 (frame : StackFrame)
    (locals : List LocalSlot) : StackFrame :=
  { frame with stmtIdx := Nat.add frame.stmtIdx 1, locals := locals }

/-- Move `frame` to the first statement (`stmtIdx := 0`) of block `b` with
locals `locals`. -/
abbrev headFrameV2026 (b : BasicBlockIdx)
    (locals : List LocalSlot) : StackFrame :=
  { blockIdx := b, stmtIdx := 0, locals := locals }

/-- Build a `MachineState` from `frame` and `mem` via structure-instance
syntax. -/
abbrev stateV2026 (frame : StackFrame) (mem : Memory) : MachineState :=
  { frame := frame, memory := mem }

/-- Build a `MachineState` with explicit `callStack` and `activeCallee`
mounted on base memory `mem`. -/
abbrev stackStateV2026 (frame : StackFrame)
    (callStack : List SavedCallerFrame)
    (activeCallee : Option CapturedMir)
    (mem : Memory) : MachineState :=
  { frame := frame
    memory := { mem with callStack := callStack, activeCallee := activeCallee } }

/-- Active body executed by `stepMirFn rootBody s`. -/
abbrev activeBodyV2026 (rootBody : CapturedMir) (s : MachineState) :
    CapturedMir :=
  s.memory.activeCallee.getD rootBody

/-- Supported runtime phase check matching `stepMirFn` (exhaustive, zero
`_sparseCasesOn`). -/
def isSupportedPhaseV2026 : MirPhaseTag → Bool
  | .runtimePostCleanup => true
  | .runtimeOptimized => true
  | .other _ => false

/-- `initMachineState` written with `stateV2026` and `frameV2026`. -/
theorem initMachineState_eq_stateV2026 (body : CapturedMir)
    (args : List Value) :
    initMachineState body args =
      stateV2026
        (frameV2026 0 0 (initLocalsAux 0 body.localDecls args))
        { nextAllocId := length body.allocations
          globals := body.allocations
          borrows := []
          nextTag := 1
          callees := []
          callStack := []
          activeCallee := none
          traitImpls := body.traitImpls } :=
  rfl

/-- `initMachineStateWithCallees` written with `stateV2026` and `frameV2026`. -/
theorem initMachineStateWithCallees_eq_stateV2026 (body : CapturedMir)
    (args : List Value) (callees : List CapturedMir) :
    initMachineStateWithCallees body args callees =
      stateV2026
        (frameV2026 0 0 (initLocalsAux 0 body.localDecls args))
        { nextAllocId := length body.allocations
          globals := body.allocations
          borrows := []
          nextTag := 1
          callees := callees
          callStack := []
          activeCallee := none
          traitImpls := body.traitImpls } := by
  cases callees with
  | nil => rfl
  | cons _ _ => rfl

/-! ### Opaque Single-Step Barrier (`StepShieldV2026`) -/

/-- Opaque barrier sealing a single-step `v2026Step body s = r` transition
behind `Anneal.Firewall.Firewall` + `@[irreducible]`, preventing `rw`/`simp`
from unfolding large `CapturedMir` ASTs. -/
def StepShieldV2026 (body : CapturedMir) (s : MachineState)
    (r : StepResult MachineState MirOutcome V2026StepFault) : Prop :=
  Firewall 0 (v2026Step body s = r)

theorem StepShieldV2026.seal {body : CapturedMir} {s : MachineState}
    {r : StepResult MachineState MirOutcome V2026StepFault}
    (h : v2026Step body s = r) : StepShieldV2026 body s r :=
  wrap 0 h

theorem StepShieldV2026.unseal {body : CapturedMir} {s : MachineState}
    {r : StepResult MachineState MirOutcome V2026StepFault}
    (h : StepShieldV2026 body s r) : v2026Step body s = r :=
  unwrap h

theorem StepShieldV2026.of_stepMirFn_tau {body : CapturedMir}
    {s s' : MachineState} (h : stepMirFn body s = .tau (.running s')) :
    StepShieldV2026 body s (.step s') :=
  StepShieldV2026.seal (v2026Step_step_iff.mpr (Or.inl h))

theorem StepShieldV2026.of_stepMirFn_emit {body : CapturedMir}
    {s s' : MachineState} {obs : MirObs}
    (h : stepMirFn body s = MirStepNode.emitStep obs s') :
    StepShieldV2026 body s (.step s') := by
  refine StepShieldV2026.seal ?_
  unfold v2026Step
  rw [h]
  exact ofV2026MirStepNode_emitStep obs s'

theorem StepShieldV2026.of_stepMirFn_ret {body : CapturedMir}
    {s : MachineState} {out : MirOutcome}
    (h : stepMirFn body s = .ret out) :
    StepShieldV2026 body s (.done out) :=
  StepShieldV2026.seal (v2026Step_done_iff.mpr (Or.inl h))

theorem StepShieldV2026.of_stepMirFn_fail {body : CapturedMir}
    {s : MachineState} {fk : Trusted.Effect.FailureKind}
    (h : stepMirFn body s = MirStepNode.fail fk) :
    StepShieldV2026 body s (.fault (.fail fk)) :=
  StepShieldV2026.seal (v2026Step_fault_fail_iff.mpr (Or.inr (Or.inl ⟨_, h⟩)))

theorem StepShieldV2026.to_stepsTo {body : CapturedMir}
    {s s' : MachineState} (h : StepShieldV2026 body s (.step s')) :
    StepsToV2026 body 1 s s' :=
  StepsToV2026.single (StepShieldV2026.unseal h)

attribute [irreducible] StepShieldV2026

/-! ### Fuel-Hiding Runs (`RunsV2026`, `RunsToV2026`) -/

/-- Fuel-hiding total-correctness run judgment over `V2026_06_01`: `s` reaches
`.done out` satisfying `post out` in finitely many fault-free `v2026Step`
transitions. Sealed `@[irreducible]` below so `rw`/`simp` never unfolds
concrete fuel literals. -/
def RunsV2026 (body : CapturedMir) (post : MirOutcome → Prop)
    (s : MachineState) : Prop :=
  ∃ fuel : Nat, ReachesDoneWithinV2026 body post fuel s

theorem RunsV2026.of_reachesDone {body : CapturedMir}
    {post : MirOutcome → Prop} {fuel : Nat} {s : MachineState}
    (h : ReachesDoneWithinV2026 body post fuel s) :
    RunsV2026 body post s :=
  ⟨fuel, h⟩

theorem RunsV2026.to_reachesDone {body : CapturedMir}
    {post : MirOutcome → Prop} {s : MachineState}
    (h : RunsV2026 body post s) :
    ∃ fuel : Nat, ReachesDoneWithinV2026 body post fuel s :=
  h

theorem runsV2026_step {body : CapturedMir} {s s' : MachineState}
    {post : MirOutcome → Prop} (hStep : v2026Step body s = .step s')
    (hRest : RunsV2026 body post s') : RunsV2026 body post s :=
  let ⟨fuel, h⟩ := hRest
  ⟨fuel + 1, reachesDoneWithinV2026_of_step hStep h⟩

theorem runsV2026_done {body : CapturedMir} {s : MachineState}
    {out : MirOutcome} {post : MirOutcome → Prop}
    (hDone : v2026Step body s = .done out) (hPost : post out) :
    RunsV2026 body post s :=
  ⟨1, reachesDoneWithinV2026_of_done hDone hPost⟩

theorem runsV2026_of_shield_step {body : CapturedMir} {s s' : MachineState}
    {post : MirOutcome → Prop} (hStep : StepShieldV2026 body s (.step s'))
    (hRest : RunsV2026 body post s') : RunsV2026 body post s :=
  runsV2026_step (StepShieldV2026.unseal hStep) hRest

theorem runsV2026_of_shield_done {body : CapturedMir} {s : MachineState}
    {out : MirOutcome} {post : MirOutcome → Prop}
    (hDone : StepShieldV2026 body s (.done out)) (hPost : post out) :
    RunsV2026 body post s :=
  runsV2026_done (StepShieldV2026.unseal hDone) hPost

theorem runsV2026_mono {body : CapturedMir}
    {post₁ post₂ : MirOutcome → Prop}
    (hImp : ∀ out, post₁ out → post₂ out) {s : MachineState}
    (h : RunsV2026 body post₁ s) : RunsV2026 body post₂ s :=
  let ⟨fuel, hR⟩ := h
  ⟨fuel, ReachesDoneWithinV2026.weaken hImp hR⟩

theorem runsV2026_to_mirWpConverges {body : CapturedMir}
    {post : MirOutcome → Prop} {s : MachineState}
    (h : RunsV2026 body post s) : MirWpConverges body s post :=
  let ⟨_, hR⟩ := h
  mirWpConverges_of_reachesDoneWithinV2026 hR

theorem runsV2026_not_divergesV2026 {body : CapturedMir}
    {post : MirOutcome → Prop} {s : MachineState}
    (h : RunsV2026 body post s) : ¬ DivergesV2026 body s :=
  let ⟨_, hR⟩ := h
  not_divergesV2026_of_reachesDoneWithinV2026 hR

theorem execWithinStepsV2026_of_runsV2026 {body : CapturedMir}
    {args : List Value} {callees : List CapturedMir}
    {post : MirOutcome → Prop}
    (h : RunsV2026 body post (initMachineStateWithCallees body args callees)) :
    ∃ bound : Nat, ExecWithinStepsV2026 body args callees post bound :=
  h

theorem execStatefulWithinStepsV2026_of_runsV2026 {body : CapturedMir}
    {args : List Value} {mem : Memory} {callees : List CapturedMir}
    {post : MirOutcome → Prop}
    (h : RunsV2026 body post
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        body args mem callees)) :
    ∃ bound : Nat,
      ExecStatefulWithinStepsV2026 body args mem callees post bound :=
  h

/-- Allow-listed `VerificationResult` bridge from `RunsV2026` (inherits
`Quot.sound` from `verifyMirNoPanic_of_execWithinStepsV2026`). -/
theorem verifyMirNoPanic_of_runsV2026 (c : Claim)
    (h : ∀ args : List Value, c.pre args →
      RunsV2026 c.body (mirNormalPost (fun r _ => c.post args r))
        (initMachineStateWithCallees c.body args c.callees)) :
    VerificationResult c :=
  verifyMirNoPanic_of_execWithinStepsV2026 c (fun args hPre => h args hPre)

/-- Allow-listed `StatefulVerificationResult` bridge from `RunsV2026`
(inherits `Quot.sound` from
`verifyStatefulMirNoPanic_of_execWithinStepsV2026`). -/
theorem verifyStatefulMirNoPanic_of_runsV2026 (c : StatefulClaim)
    (h : ∀ (args : List Value) (mem : Memory), c.pre args mem →
      RunsV2026 c.body (mirNormalPost (c.post args mem))
        (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
          c.body args mem c.callees)) :
    StatefulVerificationResult c :=
  verifyStatefulMirNoPanic_of_execWithinStepsV2026 c
    (fun args mem hPre => h args mem hPre)

attribute [irreducible] RunsV2026

/-- Zero or more deterministic `v2026Step` transitions from `s` to `s'`. -/
inductive RunsToV2026 (body : CapturedMir) :
    MachineState → MachineState → Prop where
  | refl (s : MachineState) : RunsToV2026 body s s
  | step {s s' s'' : MachineState}
      (hStep : v2026Step body s = .step s')
      (hRest : RunsToV2026 body s' s'') : RunsToV2026 body s s''

theorem RunsToV2026.of_shield {body : CapturedMir} {s s' : MachineState}
    (h : StepShieldV2026 body s (.step s')) : RunsToV2026 body s s' :=
  .step (StepShieldV2026.unseal h) (.refl s')

theorem RunsToV2026.trans {body : CapturedMir} {s₁ s₂ s₃ : MachineState}
    (h₁ : RunsToV2026 body s₁ s₂) (h₂ : RunsToV2026 body s₂ s₃) :
    RunsToV2026 body s₁ s₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

theorem RunsToV2026.runsV2026 {body : CapturedMir} {s₁ s₂ : MachineState}
    {post : MirOutcome → Prop}
    (h₁ : RunsToV2026 body s₁ s₂) (h₂ : RunsV2026 body post s₂) :
    RunsV2026 body post s₁ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact runsV2026_step hs (ih h₂)

theorem RunsToV2026.to_stepsTo {body : CapturedMir} {s₁ s₂ : MachineState}
    (h : RunsToV2026 body s₁ s₂) : ∃ k : Nat, StepsToV2026 body k s₁ s₂ := by
  induction h with
  | refl s => exact ⟨0, .refl s⟩
  | step hs _ ih =>
    let ⟨k, hk⟩ := ih
    exact ⟨k + 1, .step hs hk⟩

theorem RunsToV2026.of_stepsTo {body : CapturedMir} {k : Nat}
    {s₁ s₂ : MachineState} (h : StepsToV2026 body k s₁ s₂) :
    RunsToV2026 body s₁ s₂ := by
  induction h with
  | refl s => exact .refl s
  | step hs _ ih => exact .step hs ih

/-! ### Arity-Stable Single-Step Lemmas over `stepMirFn` / `v2026Step` -/

/-- `Trusted.Sequence.get? xs xs.length = none` for every list `xs`. -/
theorem seqGet?_length_none {α : Type} :
    ∀ xs : List α, Trusted.Sequence.get? xs (Trusted.Sequence.length xs) = none
  | [] => rfl
  | _ :: rest => seqGet?_length_none rest

private theorem nat_beq_op_refl (n : Nat) : (n == n) = true := by
  change decide (n = n) = true
  unfold decide
  cases instDecidableEqNat n n with
  | isTrue _ => rfl
  | isFalse hNe => exact False.elim (hNe rfl)

/-- `stepMirFn` at a statement position reduces directly to `evalStmt`. -/
theorem stepMirFn_stmt {rootBody curBody : CapturedMir} {bb : BasicBlockData}
    {s : MachineState} {stmt : Statement}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = some stmt) :
    stepMirFn rootBody s =
      evalStmt s stmt curBody.localDecls curBody.layouts := by
  unfold stepMirFn
  have hCur' : s.memory.activeCallee.getD rootBody = curBody := hCur
  dsimp only
  rw [hCur']
  cases hPh : curBody.phase with
  | other _ => rw [hPh] at hPhase; cases hPhase
  | runtimePostCleanup =>
    dsimp only
    rw [hBB]
    dsimp only
    rw [hStmt]
  | runtimeOptimized =>
    dsimp only
    rw [hBB]
    dsimp only
    rw [hStmt]

/-- `v2026Step` at a statement position reduces to `ofV2026MirStepNode (evalStmt ...)`. -/
theorem v2026Step_stmt {rootBody curBody : CapturedMir} {bb : BasicBlockData}
    {s : MachineState} {stmt : Statement}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = some stmt) :
    v2026Step rootBody s =
      ofV2026MirStepNode (evalStmt s stmt curBody.localDecls curBody.layouts) := by
  unfold v2026Step
  rw [stepMirFn_stmt hCur hPhase hBB hStmt]

/-- `stepMirFn` past the last statement of a block reduces directly to
`evalTerminator`. -/
theorem stepMirFn_term {rootBody curBody : CapturedMir} {bb : BasicBlockData}
    {s : MachineState}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = none)
    (hEnd : Nat.beq s.frame.stmtIdx (length bb.statements) = true) :
    stepMirFn rootBody s = evalTerminator s bb.terminator (some curBody) := by
  unfold stepMirFn
  have hCur' : s.memory.activeCallee.getD rootBody = curBody := hCur
  dsimp only
  rw [hCur']
  have hBeq : (s.frame.stmtIdx == length bb.statements) = true := by
    rw [Nat.eq_of_beq_eq_true hEnd]
    exact nat_beq_op_refl (length bb.statements)
  cases hPh : curBody.phase with
  | other _ => rw [hPh] at hPhase; cases hPhase
  | runtimePostCleanup =>
    dsimp only
    rw [hBB]
    dsimp only
    rw [hStmt]
    dsimp only
    rw [hBeq]
    rfl
  | runtimeOptimized =>
    dsimp only
    rw [hBB]
    dsimp only
    rw [hStmt]
    dsimp only
    rw [hBeq]
    rfl

/-- `v2026Step` at a terminator position reduces to
`ofV2026MirStepNode (evalTerminator ...)`. -/
theorem v2026Step_term {rootBody curBody : CapturedMir} {bb : BasicBlockData}
    {s : MachineState}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = none)
    (hEnd : Nat.beq s.frame.stmtIdx (length bb.statements) = true) :
    v2026Step rootBody s =
      ofV2026MirStepNode (evalTerminator s bb.terminator (some curBody)) := by
  unfold v2026Step
  rw [stepMirFn_term hCur hPhase hBB hStmt hEnd]

/-- Single-step `assign` to an unprojected live local `⟨lid, []⟩`. -/
theorem evalStmt_assign_local_ok {s : MachineState} {stmt : Statement}
    {decls : List LocalDecl} {layouts : LayoutTable}
    {lid : Local} {rv : Rvalue} {val : Value} {slot : LocalSlot}
    {locals₁ locals₂ : List LocalSlot} {mem₁ : Memory}
    (hKind : stmt.kind = .assign { local_ := lid, projection := [] } rv)
    (hRv : evalRvalue s.frame.locals rv s.memory decls layouts =
      .ok val locals₁ mem₁)
    (hSlot : get? locals₁ lid = some slot)
    (hLive : slot ≠ .dead)
    (hSet : set? locals₁ lid (.init val) = some locals₂)
    (hProt :
      hasProtectedWriteConflict mem₁.borrows mem₁.activeProtectors lid .none
        .nil 0 0 (length mem₁.callStack) = false) :
    evalStmt s stmt decls layouts =
      MirStepNode.step
        (advanceStmt s locals₂
          { mem₁ with
            borrows :=
              invalidateConflictingBorrows mem₁.borrows lid .none
                (length mem₁.callStack) }) := by
  unfold evalStmt
  rw [hKind]
  dsimp only
  rw [hRv]
  dsimp only
  rw [hSlot]
  cases slot with
  | dead => exact False.elim (hLive rfl)
  | uninit =>
    dsimp only
    rw [hSet]
    dsimp only
    cases hP : mem₁.activeProtectors with
    | nil => rfl
    | cons p ps =>
      rw [hP] at hProt
      dsimp only
      rw [hProt]
  | init _ =>
    dsimp only
    rw [hSet]
    dsimp only
    cases hP : mem₁.activeProtectors with
    | nil => rfl
    | cons p ps =>
      rw [hP] at hProt
      dsimp only
      rw [hProt]

/-- Single `v2026Step` for `assign` to an unprojected live local. -/
theorem v2026Step_assign_local {rootBody curBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {stmt : Statement}
    {lid : Local} {rv : Rvalue} {val : Value} {slot : LocalSlot}
    {locals₁ locals₂ : List LocalSlot} {mem₁ : Memory}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = some stmt)
    (hKind : stmt.kind = .assign { local_ := lid, projection := [] } rv)
    (hRv : evalRvalue s.frame.locals rv s.memory curBody.localDecls
      curBody.layouts = .ok val locals₁ mem₁)
    (hSlot : get? locals₁ lid = some slot)
    (hLive : slot ≠ .dead)
    (hSet : set? locals₁ lid (.init val) = some locals₂)
    (hProt :
      hasProtectedWriteConflict mem₁.borrows mem₁.activeProtectors lid .none
        .nil 0 0 (length mem₁.callStack) = false) :
    v2026Step rootBody s =
      .step (advanceStmt s locals₂
        { mem₁ with
          borrows :=
            invalidateConflictingBorrows mem₁.borrows lid .none
              (length mem₁.callStack) }) := by
  rw [v2026Step_stmt hCur hPhase hBB hStmt,
    evalStmt_assign_local_ok hKind hRv hSlot hLive hSet hProt]
  rfl

/-- Single-step `storageLive` on an in-bounds local with no protected borrow. -/
theorem evalStmt_storageLive_ok {s : MachineState} {stmt : Statement}
    {decls : List LocalDecl} {layouts : LayoutTable}
    {loc : Local} {old : LocalSlot} {locals' : List LocalSlot}
    (hKind : stmt.kind = .storageLive loc)
    (hOld : get? s.frame.locals loc = some old)
    (hSet : set? s.frame.locals loc .uninit = some locals')
    (hProt :
      hasProtectedLocalBorrow s.memory.borrows s.memory.activeProtectors loc
        (length s.memory.callStack) = false) :
    evalStmt s stmt decls layouts =
      MirStepNode.step
        (advanceStmt s locals'
          { s.memory with
            borrows :=
              disableLocalBorrows s.memory.borrows loc
                (length s.memory.callStack) }) := by
  unfold evalStmt
  rw [hKind]
  dsimp only
  rw [hOld]
  dsimp only
  rw [hSet]
  dsimp only
  cases hP : s.memory.activeProtectors with
  | nil => rfl
  | cons p ps =>
    rw [hP] at hProt
    dsimp only
    rw [hProt]

/-- Single `v2026Step` for `storageLive`. -/
theorem v2026Step_storageLive {rootBody curBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {stmt : Statement}
    {loc : Local} {old : LocalSlot} {locals' : List LocalSlot}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = some stmt)
    (hKind : stmt.kind = .storageLive loc)
    (hOld : get? s.frame.locals loc = some old)
    (hSet : set? s.frame.locals loc .uninit = some locals')
    (hProt :
      hasProtectedLocalBorrow s.memory.borrows s.memory.activeProtectors loc
        (length s.memory.callStack) = false) :
    v2026Step rootBody s =
      .step (advanceStmt s locals'
        { s.memory with
          borrows :=
            disableLocalBorrows s.memory.borrows loc
              (length s.memory.callStack) }) := by
  rw [v2026Step_stmt hCur hPhase hBB hStmt,
    evalStmt_storageLive_ok hKind hOld hSet hProt]
  rfl

/-- Single-step `storageDead` on an in-bounds local with no protected borrow. -/
theorem evalStmt_storageDead_ok {s : MachineState} {stmt : Statement}
    {decls : List LocalDecl} {layouts : LayoutTable}
    {loc : Local} {old : LocalSlot} {locals' : List LocalSlot}
    (hKind : stmt.kind = .storageDead loc)
    (hOld : get? s.frame.locals loc = some old)
    (hSet : set? s.frame.locals loc .dead = some locals')
    (hProt :
      hasProtectedLocalBorrow s.memory.borrows s.memory.activeProtectors loc
        (length s.memory.callStack) = false) :
    evalStmt s stmt decls layouts =
      MirStepNode.step
        (advanceStmt s locals'
          { s.memory with
            borrows :=
              disableLocalBorrows s.memory.borrows loc
                (length s.memory.callStack) }) := by
  unfold evalStmt
  rw [hKind]
  dsimp only
  rw [hOld]
  dsimp only
  rw [hSet]
  dsimp only
  cases hP : s.memory.activeProtectors with
  | nil => rfl
  | cons p ps =>
    rw [hP] at hProt
    dsimp only
    rw [hProt]

/-- Single `v2026Step` for `storageDead`. -/
theorem v2026Step_storageDead {rootBody curBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {stmt : Statement}
    {loc : Local} {old : LocalSlot} {locals' : List LocalSlot}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = some stmt)
    (hKind : stmt.kind = .storageDead loc)
    (hOld : get? s.frame.locals loc = some old)
    (hSet : set? s.frame.locals loc .dead = some locals')
    (hProt :
      hasProtectedLocalBorrow s.memory.borrows s.memory.activeProtectors loc
        (length s.memory.callStack) = false) :
    v2026Step rootBody s =
      .step (advanceStmt s locals'
        { s.memory with
          borrows :=
            disableLocalBorrows s.memory.borrows loc
              (length s.memory.callStack) }) := by
  rw [v2026Step_stmt hCur hPhase hBB hStmt,
    evalStmt_storageDead_ok hKind hOld hSet hProt]
  rfl

/-- Single `v2026Step` for `nop`. -/
theorem v2026Step_nop {rootBody curBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {stmt : Statement}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = some stmt)
    (hKind : stmt.kind = .nop) :
    v2026Step rootBody s = .step (advanceStmt s s.frame.locals) := by
  rw [v2026Step_stmt hCur hPhase hBB hStmt]
  unfold evalStmt
  rw [hKind]
  rfl

/-- Single `v2026Step` for `goto`. -/
theorem v2026Step_goto {rootBody curBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {target : BasicBlockIdx}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = none)
    (hEnd : Nat.beq s.frame.stmtIdx (length bb.statements) = true)
    (hTerm : bb.terminator.kind = .goto target) :
    v2026Step rootBody s =
      .step (stateV2026 (headFrameV2026 target s.frame.locals) s.memory) := by
  rw [v2026Step_term hCur hPhase hBB hStmt hEnd]
  unfold evalTerminator
  rw [hTerm]
  rfl

/-- Single `v2026Step` for `switchInt` evaluating to a scalar discriminant. -/
theorem v2026Step_switchInt {rootBody curBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {discr : Operand}
    {targets : SwitchTargets} {sc : ScalarInt} {locals' : List LocalSlot}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = none)
    (hEnd : Nat.beq s.frame.stmtIdx (length bb.statements) = true)
    (hTerm : bb.terminator.kind = .switchInt discr targets)
    (hDiscr :
      evalOperandWithBodyCast s.frame.locals discr s.memory.borrows
        s.memory.globals curBody.layouts s.memory.callerLocals
        curBody.localDecls s.memory.callStack = .ok (.scalar sc) locals') :
    v2026Step rootBody s =
      .step (stateV2026
        (headFrameV2026
          (lookupSwitchTarget sc.bits targets.branches targets.otherwise)
          locals')
        s.memory) := by
  rw [v2026Step_term hCur hPhase hBB hStmt hEnd]
  unfold evalTerminator
  rw [hTerm]
  dsimp only [bodyLocalDeclsOf]
  rw [hDiscr]
  exact ofV2026MirStepNode_emitStep (.event sc.bits) _

/-- Single `v2026Step` for a passing `assert` terminator. -/
theorem v2026Step_assert {rootBody curBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {cond : Operand}
    {expected : Bool} {target : BasicBlockIdx} {unwind : UnwindAction}
    {sc : ScalarInt} {locals' : List LocalSlot}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = none)
    (hEnd : Nat.beq s.frame.stmtIdx (length bb.statements) = true)
    (hTerm : bb.terminator.kind = .assert cond expected target unwind)
    (hCond :
      evalOperandWithBodyCast s.frame.locals cond s.memory.borrows
        s.memory.globals curBody.layouts s.memory.callerLocals
        curBody.localDecls s.memory.callStack = .ok (.scalar sc) locals')
    (hMatch : Nat.beq sc.bits (if expected then 1 else 0) = true) :
    v2026Step rootBody s =
      .step (stateV2026 (headFrameV2026 target locals') s.memory) := by
  rw [v2026Step_term hCur hPhase hBB hStmt hEnd]
  unfold evalTerminator
  rw [hTerm]
  dsimp only [bodyLocalDeclsOf]
  rw [hCond]
  dsimp only
  cases expected with
  | true =>
    rw [ite_true_of rfl] at hMatch
    dsimp only
    rw [hMatch]
    rfl
  | false =>
    rw [ite_false_of (fun h => by cases h)] at hMatch
    dsimp only
    rw [hMatch]
    rfl

/-- Single `v2026Step` for a root-frame `.return_` terminator (`callStack = []`). -/
theorem v2026Step_return_ok {rootBody curBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {retVal : Value}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = none)
    (hEnd : Nat.beq s.frame.stmtIdx (length bb.statements) = true)
    (hTerm : bb.terminator.kind = .return_)
    (hStack : s.memory.callStack = [])
    (hRet : get? s.frame.locals 0 = some (.init retVal))
    (hProt :
      hasFrameDeallocProtectorConflict s.memory.borrows
        s.memory.activeProtectors 0 (length s.frame.locals) = false)
    (hInit : valueContainsUninit retVal = false) :
    v2026Step rootBody s =
      .done (.normal (retVal,
        { s.memory with
          borrows :=
            disableFrameBorrows s.memory.borrows 0 (length s.frame.locals) })) := by
  rw [v2026Step_term hCur hPhase hBB hStmt hEnd]
  unfold evalTerminator
  rw [hTerm]
  dsimp only
  rw [hRet]
  dsimp only
  rw [hStack]
  have hProt' :
      hasFrameDeallocProtectorConflict s.memory.borrows
        s.memory.activeProtectors (length ([] : List SavedCallerFrame))
        (length s.frame.locals) = false := hProt
  rw [hProt']
  dsimp only
  rw [hInit]
  rfl

/-! ## Part II: Return-Memory & Caller-Memory Framing (`#4880` `V2ReturnMem`) -/

/-- Replace every global allocation matching `a'.allocId` in `gs` (`List.map`,
zero `._unsafe_rec`). -/
def replaceGlobalAlloc (a' : CapturedAllocation)
    (gs : List CapturedAllocation) : List CapturedAllocation :=
  gs.map (fun g =>
    match Nat.beq g.allocId a'.allocId with
    | true => a'
    | false => g)

theorem lookupGlobalAlloc_allocId_eq {aid : AllocId} :
    ∀ {gs : List CapturedAllocation} {a : CapturedAllocation},
      lookupGlobalAlloc gs aid = some a → a.allocId = aid
  | [], _, h => by cases h
  | g :: rest, a, h => by
    unfold lookupGlobalAlloc at h
    cases hEq : Nat.beq g.allocId aid with
    | true =>
      rw [hEq] at h
      injection h with hA
      subst hA
      exact Nat.eq_of_beq_eq_true hEq
    | false =>
      rw [hEq] at h
      exact lookupGlobalAlloc_allocId_eq h

theorem lookupGlobalAlloc_replace_ne {aid : AllocId}
    {a' : CapturedAllocation} (hNe : a'.allocId ≠ aid) :
    ∀ gs : List CapturedAllocation,
      lookupGlobalAlloc (replaceGlobalAlloc a' gs) aid =
        lookupGlobalAlloc gs aid
  | [] => rfl
  | g :: rest => by
    change lookupGlobalAlloc
      ((match Nat.beq g.allocId a'.allocId with | true => a' | false => g) ::
        replaceGlobalAlloc a' rest) aid = lookupGlobalAlloc (g :: rest) aid
    cases hEq : Nat.beq g.allocId a'.allocId with
    | true =>
      have hgId : g.allocId = a'.allocId := Nat.eq_of_beq_eq_true hEq
      have hBeqA : Nat.beq a'.allocId aid = false :=
        nat_beq_false_of_ne_v2026 hNe
      have hBeqG : Nat.beq g.allocId aid = false := by
        rw [hgId]; exact hBeqA
      dsimp only
      unfold lookupGlobalAlloc
      rw [hBeqA, hBeqG]
      exact lookupGlobalAlloc_replace_ne hNe rest
    | false =>
      dsimp only
      unfold lookupGlobalAlloc
      cases Nat.beq g.allocId aid with
      | true => rfl
      | false => exact lookupGlobalAlloc_replace_ne hNe rest

theorem lookupGlobalAlloc_replace_eq {a' : CapturedAllocation} :
    ∀ {gs : List CapturedAllocation} {a : CapturedAllocation},
      lookupGlobalAlloc gs a'.allocId = some a →
      lookupGlobalAlloc (replaceGlobalAlloc a' gs) a'.allocId = some a'
  | [], _, h => by cases h
  | g :: rest, a, h => by
    unfold lookupGlobalAlloc at h
    change lookupGlobalAlloc
      ((match Nat.beq g.allocId a'.allocId with | true => a' | false => g) ::
        replaceGlobalAlloc a' rest) a'.allocId = some a'
    cases hEq : Nat.beq g.allocId a'.allocId with
    | true =>
      dsimp only
      unfold lookupGlobalAlloc
      rw [nat_beq_refl a'.allocId]
    | false =>
      rw [hEq] at h
      dsimp only
      unfold lookupGlobalAlloc
      rw [hEq]
      exact lookupGlobalAlloc_replace_eq h

theorem lookupGlobalAlloc_append_left {aid : AllocId} :
    ∀ {xs ys : List CapturedAllocation} {a : CapturedAllocation},
      lookupGlobalAlloc xs aid = some a →
      lookupGlobalAlloc (xs ++ ys) aid = some a
  | [], _, _, h => by cases h
  | g :: rest, ys, a, h => by
    unfold lookupGlobalAlloc at h
    change lookupGlobalAlloc (g :: (rest ++ ys)) aid = some a
    unfold lookupGlobalAlloc
    cases hEq : Nat.beq g.allocId aid with
    | true => rw [hEq] at h; exact h
    | false => rw [hEq] at h; exact lookupGlobalAlloc_append_left h

theorem lookupGlobalAlloc_append_fresh {xs : List CapturedAllocation}
    {a : CapturedAllocation} (hFresh : ∀ g, g ∈ xs → g.allocId ≠ a.allocId) :
    lookupGlobalAlloc (xs ++ [a]) a.allocId = some a := by
  induction xs with
  | nil =>
    change lookupGlobalAlloc [a] a.allocId = some a
    unfold lookupGlobalAlloc
    rw [nat_beq_refl a.allocId]
  | cons g rest ih =>
    have hBeq : Nat.beq g.allocId a.allocId = false :=
      nat_beq_false_of_ne_v2026 (hFresh g (.head _))
    change lookupGlobalAlloc (g :: (rest ++ [a])) a.allocId = some a
    unfold lookupGlobalAlloc
    rw [hBeq]
    exact ih (fun x hx => hFresh x (.tail _ hx))

/-- Writable-allocation-set memory framing predicate over unmodified
`V2026_06_01` `Memory`: every global allocation in `m` outside the writable
set `W` resolves to the exact same `CapturedAllocation` in `m'`, fresh id
counters advance monotonically, static program tables (`callees`,
`traitImpls`, `fnPtrs`) are preserved, the root caller-owned referent
slots (`callerLocals`, backing incoming `&T`/`&mut T`/raw-pointer arguments
of the root frame, which are NOT addressed by any `AllocId` and hence can
never be named by `W`) are preserved verbatim (`[adv Ep2-B1]`), exposed
provenance (`exposedAllocIds`) grows monotonically (never un-exposing caller
provenance), and `rootUnwindCeiling` is preserved verbatim (`[adv Ep2-A1]`).
Together with `ReturnMemV2026`, all 14 fields of `Memory` are governed. -/
structure FramedMemV2026 (W : AllocId → Prop) (m m' : Memory) : Prop where
  globalsFrame :
    ∀ aid a, lookupGlobalAlloc m.globals aid = some a → ¬ W aid →
      lookupGlobalAlloc m'.globals aid = some a
  nextAllocLe : m.nextAllocId ≤ m'.nextAllocId
  nextTagLe : m.nextTag ≤ m'.nextTag
  nextProtectorLe : m.nextProtector ≤ m'.nextProtector
  calleesEq : m'.callees = m.callees
  traitImplsEq : m'.traitImpls = m.traitImpls
  fnPtrsEq : m'.fnPtrs = m.fnPtrs
  callerLocalsEq : m'.callerLocals = m.callerLocals
  exposedMono :
    ∀ aid, isExposedAllocId m.exposedAllocIds aid = true →
      isExposedAllocId m'.exposedAllocIds aid = true
  rootUnwindCeilingEq : m'.rootUnwindCeiling = m.rootUnwindCeiling

theorem FramedMemV2026.refl (W : AllocId → Prop) (m : Memory) :
    FramedMemV2026 W m m :=
  ⟨fun _ _ h _ => h, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, rfl,
   rfl, rfl, fun _ h => h, rfl⟩

theorem FramedMemV2026.trans {W : AllocId → Prop} {m₁ m₂ m₃ : Memory}
    (h₁₂ : FramedMemV2026 W m₁ m₂) (h₂₃ : FramedMemV2026 W m₂ m₃) :
    FramedMemV2026 W m₁ m₃ :=
  ⟨fun aid a h hW => h₂₃.globalsFrame aid a (h₁₂.globalsFrame aid a h hW) hW,
   Nat.le_trans h₁₂.nextAllocLe h₂₃.nextAllocLe,
   Nat.le_trans h₁₂.nextTagLe h₂₃.nextTagLe,
   Nat.le_trans h₁₂.nextProtectorLe h₂₃.nextProtectorLe,
   h₂₃.calleesEq.trans h₁₂.calleesEq,
   h₂₃.traitImplsEq.trans h₁₂.traitImplsEq,
   h₂₃.fnPtrsEq.trans h₁₂.fnPtrsEq,
   h₂₃.callerLocalsEq.trans h₁₂.callerLocalsEq,
   fun aid h => h₂₃.exposedMono aid (h₁₂.exposedMono aid h),
   h₂₃.rootUnwindCeilingEq.trans h₁₂.rootUnwindCeilingEq⟩

theorem FramedMemV2026.weaken {W₁ W₂ : AllocId → Prop} {m m' : Memory}
    (hSub : ∀ aid, W₁ aid → W₂ aid) (h : FramedMemV2026 W₁ m m') :
    FramedMemV2026 W₂ m m' :=
  ⟨fun aid a hL hNot2 => h.globalsFrame aid a hL (fun h1 => hNot2 (hSub aid h1)),
   h.nextAllocLe, h.nextTagLe, h.nextProtectorLe,
   h.calleesEq, h.traitImplsEq, h.fnPtrsEq, h.callerLocalsEq,
   h.exposedMono, h.rootUnwindCeilingEq⟩

theorem FramedMemV2026.of_borrows_update (W : AllocId → Prop) (m : Memory)
    (bs : List BorrowEntry) :
    FramedMemV2026 W m { m with borrows := bs } :=
  ⟨fun _ _ h _ => h, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, rfl,
   rfl, rfl, fun _ h => h, rfl⟩

theorem FramedMemV2026.of_stack_update (W : AllocId → Prop) (m : Memory)
    (bs : List BorrowEntry) (stk : List SavedCallerFrame)
    (act : Option CapturedMir) (prots : List Nat) :
    FramedMemV2026 W m
      { m with
        borrows := bs
        callStack := stk
        activeCallee := act
        activeProtectors := prots } :=
  ⟨fun _ _ h _ => h, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, rfl,
   rfl, rfl, fun _ h => h, rfl⟩

/-- Disjoint write preservation: updating a global allocation whose `allocId`
belongs to `W` satisfies `FramedMemV2026 W`. -/
theorem FramedMemV2026.of_replaceGlobalAlloc {W : AllocId → Prop} (m : Memory)
    (a' : CapturedAllocation) (hW : W a'.allocId) :
    FramedMemV2026 W m
      { m with globals := replaceGlobalAlloc a' m.globals } :=
  ⟨fun aid a hL hNotW => by
    have hNe : a'.allocId ≠ aid := fun hEq => hNotW (hEq ▸ hW)
    rw [lookupGlobalAlloc_replace_ne hNe]
    exact hL,
   Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl,
   fun _ h => h, rfl⟩

/-- Appending a fresh global allocation preserves `FramedMemV2026 W` for every
writable set `W` (even `W := fun _ => False`). -/
theorem FramedMemV2026.of_appendGlobalAlloc (W : AllocId → Prop) (m : Memory)
    (a : CapturedAllocation) :
    FramedMemV2026 W m
      { m with
        nextAllocId := m.nextAllocId + 1
        globals := m.globals ++ [a] } :=
  ⟨fun _ _ hL _ => lookupGlobalAlloc_append_left hL,
   Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl,
   fun _ h => h, rfl⟩

/-- `recordExposedAllocId` preserves every previously exposed allocation id. -/
theorem isExposedAllocId_recordExposedAllocId (exposed : List Nat)
    (newAid aid : Nat) (h : isExposedAllocId exposed aid = true) :
    isExposedAllocId (recordExposedAllocId exposed newAid) aid = true := by
  unfold recordExposedAllocId
  cases Nat.beq newAid 0 with
  | true => exact h
  | false =>
    cases isExposedAllocId exposed newAid with
    | true => exact h
    | false =>
      unfold isExposedAllocId
      cases Nat.beq newAid aid with
      | true => rfl
      | false => exact h

/-- Exposing provenance via `recordExposedAllocId` preserves `FramedMemV2026 W`
for every writable set `W` (even `W := fun _ => False`). -/
theorem FramedMemV2026.of_recordExposedAllocId (W : AllocId → Prop) (m : Memory)
    (aid : Nat) :
    FramedMemV2026 W m
      { m with exposedAllocIds := recordExposedAllocId m.exposedAllocIds aid } :=
  ⟨fun _ _ h _ => h, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, rfl,
   rfl, rfl, fun k hk => isExposedAllocId_recordExposedAllocId _ aid k hk, rfl⟩

/-- Any byte slice read from an untouched global allocation (`¬ W aid`) is
preserved verbatim across `FramedMemV2026 W m m'`. -/
theorem FramedMemV2026.globalAllocSlice_eq {W : AllocId → Prop}
    {m m' : Memory} {aid offset len : Nat} {a : CapturedAllocation}
    {bs : List AbstractByte}
    (hFr : FramedMemV2026 W m m') (hNotW : ¬ W aid)
    (hL : lookupGlobalAlloc m.globals aid = some a)
    (hSlice : globalAllocSliceToAbstractBytes a offset len = some bs) :
    ∃ a', lookupGlobalAlloc m'.globals aid = some a' ∧
      globalAllocSliceToAbstractBytes a' offset len = some bs :=
  ⟨a, hFr.globalsFrame aid a hL hNotW, hSlice⟩

/-- Bridge `FramedMemV2026` directly into `Anneal.Generic.MemFrameExtV2026`
over `memGlobalsToByteMem`, whenever every kept id lies outside `W` and both
byte-memory projections are canonical. -/
theorem FramedMemV2026.to_memFrameExtV2026 {W : AllocId → Prop}
    {keep : AllocId → Bool} {m m' : Memory}
    (hFr : FramedMemV2026 W m m')
    (hCanL : CanonicalMemV2026 (memGlobalsToByteMem m))
    (hCanR : CanonicalMemV2026 (memGlobalsToByteMem m'))
    (hKeepDisj : ∀ aid, keep aid = true → ¬ W aid) :
    MemFrameExtV2026 keep (memGlobalsToByteMem m) (memGlobalsToByteMem m') := by
  refine ⟨hCanL, hCanR, hFr.nextAllocLe, ?_⟩
  intro aid ba hKeep hFind
  rw [findV2026Alloc_memGlobalsToByteMem m aid] at hFind
  rw [findV2026Alloc_memGlobalsToByteMem m' aid]
  cases hL : lookupGlobalAlloc m.globals aid with
  | none => rw [hL] at hFind; cases hFind
  | some g =>
    rw [hL] at hFind
    rw [hFr.globalsFrame aid g hL (hKeepDisj aid hKeep)]
    exact hFind

/-! ### `ReturnMemV2026`: Caller-Frame, Stack, Borrow, & Return-Slot Isolation -/

/-- `Trusted.Sequence.get?` after `Trusted.Sequence.set?` at the same index. -/
theorem seqGet?_set?_eq {α : Type} :
    ∀ {xs xs' : List α} {i : Nat} {v : α},
      Trusted.Sequence.set? xs i v = some xs' →
      Trusted.Sequence.get? xs' i = some v
  | [], _, _, _, h => by
    unfold Trusted.Sequence.set? at h
    cases h
  | x :: rest, xs', 0, v, h => by
    unfold Trusted.Sequence.set? at h
    have hLt : 0 < (x :: rest).length := Nat.zero_lt_succ rest.length
    rw [ite_true_of hLt] at h
    injection h with hEq
    subst hEq
    rfl
  | x :: rest, xs', i + 1, v, h => by
    unfold Trusted.Sequence.set? at h
    cases Nat.lt_or_ge (i + 1) (x :: rest).length with
    | inr hGe =>
      rw [ite_false_of (Nat.not_lt_of_ge hGe)] at h
      cases h
    | inl hLt =>
      rw [ite_true_of hLt] at h
      injection h with hEq
      subst hEq
      have hLt' : i < rest.length := Nat.lt_of_succ_lt_succ hLt
      have hSub : Trusted.Sequence.set? rest i v = some (rest.set i v) := by
        unfold Trusted.Sequence.set?
        rw [ite_true_of hLt']
      change Trusted.Sequence.get? (rest.set i v) i = some v
      exact seqGet?_set?_eq hSub

/-- `Trusted.Sequence.get?` after `Trusted.Sequence.set?` at a distinct index. -/
theorem seqGet?_set?_ne {α : Type} :
    ∀ {xs xs' : List α} {i j : Nat} {v : α},
      Trusted.Sequence.set? xs i v = some xs' →
      j ≠ i →
      Trusted.Sequence.get? xs' j = Trusted.Sequence.get? xs j
  | [], _, _, _, _, h, _ => by
    unfold Trusted.Sequence.set? at h
    cases h
  | x :: rest, xs', 0, 0, _, _, hNe => False.elim (hNe rfl)
  | x :: rest, xs', 0, j + 1, v, h, _ => by
    unfold Trusted.Sequence.set? at h
    have hLt : 0 < (x :: rest).length := Nat.zero_lt_succ rest.length
    rw [ite_true_of hLt] at h
    injection h with hEq
    subst hEq
    rfl
  | x :: rest, xs', i + 1, 0, v, h, _ => by
    unfold Trusted.Sequence.set? at h
    cases Nat.lt_or_ge (i + 1) (x :: rest).length with
    | inr hGe =>
      rw [ite_false_of (Nat.not_lt_of_ge hGe)] at h
      cases h
    | inl hLt =>
      rw [ite_true_of hLt] at h
      injection h with hEq
      subst hEq
      rfl
  | x :: rest, xs', i + 1, j + 1, v, h, hNe => by
    unfold Trusted.Sequence.set? at h
    cases Nat.lt_or_ge (i + 1) (x :: rest).length with
    | inr hGe =>
      rw [ite_false_of (Nat.not_lt_of_ge hGe)] at h
      cases h
    | inl hLt =>
      rw [ite_true_of hLt] at h
      injection h with hEq
      subst hEq
      have hLt' : i < rest.length := Nat.lt_of_succ_lt_succ hLt
      have hSub : Trusted.Sequence.set? rest i v = some (rest.set i v) := by
        unfold Trusted.Sequence.set?
        rw [ite_true_of hLt']
      have hNe' : j ≠ i := fun hEq => hNe (congrArg Nat.succ hEq)
      change Trusted.Sequence.get? (rest.set i v) j = Trusted.Sequence.get? rest j
      exact seqGet?_set?_ne hSub hNe'

/-- An in-bounds `Trusted.Sequence.get?` witnesses that `Trusted.Sequence.set?`
succeeds. -/
theorem seqSet?_some_of_get? {α : Type} :
    ∀ {xs : List α} {i : Nat} {old : α} (v : α),
      Trusted.Sequence.get? xs i = some old →
      ∃ xs', Trusted.Sequence.set? xs i v = some xs'
  | [], _, _, _, h => by cases h
  | x :: rest, 0, _, v, _ =>
    ⟨v :: rest, by
      unfold Trusted.Sequence.set?
      have hLt : 0 < (x :: rest).length := Nat.zero_lt_succ rest.length
      rw [ite_true_of hLt]
      rfl⟩
  | x :: rest, i + 1, old, v, h => by
    have ⟨rest', hRest⟩ := seqSet?_some_of_get? (xs := rest) (i := i) v h
    unfold Trusted.Sequence.set? at hRest
    cases Nat.lt_or_ge i rest.length with
    | inr hGe =>
      rw [ite_false_of (Nat.not_lt_of_ge hGe)] at hRest
      cases hRest
    | inl hLt =>
      exact ⟨x :: rest.set i v, by
        unfold Trusted.Sequence.set?
        have hLt' : i + 1 < (x :: rest).length := Nat.succ_lt_succ hLt
        rw [ite_true_of hLt']
        rfl⟩

/-- Extensionality for `List` via `Trusted.Sequence.get?` (`[adv Ep2-A2]`). -/
theorem seqGet?_ext {α : Type} :
    ∀ {xs ys : List α}, (∀ j, get? xs j = get? ys j) → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim (by cases h 0)
  | _ :: _, [], h => False.elim (by cases h 0)
  | x :: xs, y :: ys, h => by
    have h0 : some x = some y := h 0
    injection h0 with hxy
    subst hxy
    rw [seqGet?_ext (fun j => h (j + 1))]

/-- `Trusted.Sequence.set?` preserves `Trusted.Sequence.length` (`[adv Ep2-A2]`). -/
theorem seqLength_set? {α : Type} :
    ∀ {xs xs' : List α} {i : Nat} {v : α},
      Trusted.Sequence.set? xs i v = some xs' → length xs' = length xs
  | [], _, _, _, h => by cases h
  | x :: rest, xs', 0, v, h => by
    unfold Trusted.Sequence.set? at h
    have hLt : 0 < (x :: rest).length := Nat.zero_lt_succ rest.length
    rw [ite_true_of hLt] at h
    injection h with hEq
    subst hEq
    rfl
  | x :: rest, xs', i + 1, v, h => by
    unfold Trusted.Sequence.set? at h
    cases Nat.lt_or_ge (i + 1) (x :: rest).length with
    | inr hGe =>
      rw [ite_false_of (Nat.not_lt_of_ge hGe)] at h
      cases h
    | inl hLt =>
      rw [ite_true_of hLt] at h
      injection h with hEq
      subst hEq
      have hLt' : i < rest.length := Nat.lt_of_succ_lt_succ hLt
      have hSub : Trusted.Sequence.set? rest i v = some (rest.set i v) := by
        unfold Trusted.Sequence.set?
        rw [ite_true_of hLt']
      have hRec := seqLength_set? hSub
      change length (rest.set i v) + 1 = length rest + 1
      rw [hRec]

/-- `Trusted.Sequence.set?` at index `0` of a cons list always replaces the head
(`[adv Ep2-A2]`). -/
theorem seqSet?_cons_zero {α : Type} (x v : α) (rest : List α) :
    Trusted.Sequence.set? (x :: rest) 0 v = some (v :: rest) := by
  unfold Trusted.Sequence.set?
  have hLt : 0 < (x :: rest).length := Nat.zero_lt_succ rest.length
  rw [ite_true_of hLt]
  rfl

/-- `disableFrameBorrows` preserves lookup of every borrow targeting another
frame depth (`e.targetFrameDepth ≠ depth`). -/
theorem lookupBorrow_disableFrameBorrows_other_depth
    {depth nLocals tag : Nat} {e : BorrowEntry} :
    ∀ {bs : List BorrowEntry},
      lookupBorrow bs tag = some e →
      e.targetFrameDepth ≠ depth →
      lookupBorrow (disableFrameBorrows bs depth nLocals) tag = some e
  | [], h, _ => by cases h
  | entry :: rest, h, hDepthNe => by
    unfold lookupBorrow at h
    unfold disableFrameBorrows
    cases hTag : Nat.beq entry.tag tag with
    | true =>
      rw [hTag] at h
      injection h with hE
      subst hE
      have hDFalse : Nat.beq entry.targetFrameDepth depth = false :=
        nat_beq_false_of_ne_v2026 hDepthNe
      rw [hDFalse]
      dsimp only [Bool.and]
      unfold lookupBorrow
      rw [hTag]
    | false =>
      rw [hTag] at h
      cases Bool.and (Nat.beq entry.targetFrameDepth depth)
          (Nat.blt entry.targetLocal nLocals) with
      | true =>
        dsimp only
        unfold lookupBorrow
        rw [hTag]
        exact lookupBorrow_disableFrameBorrows_other_depth h hDepthNe
      | false =>
        dsimp only
        unfold lookupBorrow
        rw [hTag]
        exact lookupBorrow_disableFrameBorrows_other_depth h hDepthNe

/-- `disableFrameBorrows` preserves lookup of every root caller-owned referent
borrow (`nLocals ≤ e.targetLocal`). -/
theorem lookupBorrow_disableFrameBorrows_caller_referent
    {depth nLocals tag : Nat} {e : BorrowEntry} :
    ∀ {bs : List BorrowEntry},
      lookupBorrow bs tag = some e →
      nLocals ≤ e.targetLocal →
      lookupBorrow (disableFrameBorrows bs depth nLocals) tag = some e
  | [], h, _ => by cases h
  | entry :: rest, h, hGe => by
    unfold lookupBorrow at h
    unfold disableFrameBorrows
    cases hTag : Nat.beq entry.tag tag with
    | true =>
      rw [hTag] at h
      injection h with hE
      subst hE
      have hNotLt : Nat.blt entry.targetLocal nLocals = false := by
        cases hB : Nat.blt entry.targetLocal nLocals with
        | false => rfl
        | true =>
          exact False.elim
            (Nat.not_lt_of_ge hGe ((nat_blt_iff entry.targetLocal nLocals).mp hB))
      rw [hNotLt, Bool.and_false]
      dsimp only
      unfold lookupBorrow
      rw [hTag]
    | false =>
      rw [hTag] at h
      cases Bool.and (Nat.beq entry.targetFrameDepth depth)
          (Nat.blt entry.targetLocal nLocals) with
      | true =>
        dsimp only
        unfold lookupBorrow
        rw [hTag]
        exact lookupBorrow_disableFrameBorrows_caller_referent h hGe
      | false =>
        dsimp only
        unfold lookupBorrow
        rw [hTag]
        exact lookupBorrow_disableFrameBorrows_caller_referent h hGe

/-- `updateBorrowPerm` preserves `.tag`. -/
private theorem updateBorrowPerm_tag (entry : BorrowEntry) (loc : Local)
    (wTag : Option Nat) (depth : Nat) :
    (updateBorrowPerm entry loc wTag depth).tag = entry.tag := by
  unfold updateBorrowPerm
  cases Bool.and (Nat.beq entry.targetFrameDepth depth)
      (Nat.beq entry.targetLocal loc) with
  | false => rfl
  | true => exact (applyTreeBorrowTransition_fields entry _).1

/-- `invalidateConflictingBorrows` preserves lookup of any borrow targeting a
different frame depth or a different local. -/
theorem lookupBorrow_invalidateConflictingBorrows_disjoint
    {loc depth tag : Nat} {wTag : Option Nat} {e : BorrowEntry} :
    ∀ {bs : List BorrowEntry},
      lookupBorrow bs tag = some e →
      (e.targetFrameDepth ≠ depth ∨ e.targetLocal ≠ loc) →
      lookupBorrow (invalidateConflictingBorrows bs loc wTag depth) tag =
        some e
  | [], h, _ => by cases h
  | entry :: rest, h, hDisj => by
    unfold lookupBorrow at h
    unfold invalidateConflictingBorrows
    cases hTag : Nat.beq entry.tag tag with
    | true =>
      rw [hTag] at h
      injection h with hE
      subst hE
      have hUpd : updateBorrowPerm entry loc wTag depth = entry := by
        unfold updateBorrowPerm
        cases hDisj with
        | inl hD =>
          rw [nat_beq_false_of_ne_v2026 hD]
          rfl
        | inr hL =>
          rw [nat_beq_false_of_ne_v2026 hL, Bool.and_false]
      unfold lookupBorrow
      rw [hUpd, hTag]
    | false =>
      rw [hTag] at h
      unfold lookupBorrow
      rw [updateBorrowPerm_tag, hTag]
      exact lookupBorrow_invalidateConflictingBorrows_disjoint h hDisj

/-- Every borrow entry in `bs` targets a frame depth distinct from `depth`.
Used to certify that a callee frame at depth `depth` cannot conflict with or
disable any live protected caller borrows at shallower depths (`[adv Ep2-A1]`). -/
def BorrowsDisjointFromDepthV2026 (depth : Nat) (bs : List BorrowEntry) :
    Prop :=
  ∀ e, e ∈ bs → e.targetFrameDepth ≠ depth

theorem borrowsDisjointFromDepth_of_lt {depth : Nat} {bs : List BorrowEntry}
    (h : ∀ e, e ∈ bs → e.targetFrameDepth < depth) :
    BorrowsDisjointFromDepthV2026 depth bs :=
  fun e he => Nat.ne_of_lt (h e he)

theorem hasProtectedWriteConflict_eq_false_of_disjointDepth
    {depth : Nat} {prots : List Nat} {loc : Local} {wTag : Option Nat}
    {wProj : List ProjectionElem} {wOff wLen : Nat} :
    ∀ {bs : List BorrowEntry},
      BorrowsDisjointFromDepthV2026 depth bs →
      hasProtectedWriteConflict bs prots loc wTag wProj wOff wLen depth = false
  | [], _ => rfl
  | entry :: rest, hDisj => by
    unfold hasProtectedWriteConflict
    have hNe : entry.targetFrameDepth ≠ depth := hDisj entry (.head _)
    rw [nat_beq_false_of_ne_v2026 hNe]
    dsimp only [Bool.and]
    exact hasProtectedWriteConflict_eq_false_of_disjointDepth
      (fun e he => hDisj e (.tail _ he))

theorem invalidateConflictingBorrows_eq_of_disjointDepth
    {depth : Nat} {loc : Local} {wTag : Option Nat} :
    ∀ {bs : List BorrowEntry},
      BorrowsDisjointFromDepthV2026 depth bs →
      invalidateConflictingBorrows bs loc wTag depth = bs
  | [], _ => rfl
  | entry :: rest, hDisj => by
    unfold invalidateConflictingBorrows
    have hUpd : updateBorrowPerm entry loc wTag depth = entry := by
      unfold updateBorrowPerm
      rw [nat_beq_false_of_ne_v2026 (hDisj entry (.head _))]
      rfl
    rw [hUpd, invalidateConflictingBorrows_eq_of_disjointDepth
      (fun e he => hDisj e (.tail _ he))]

theorem hasFrameDeallocProtectorConflict_eq_false_of_disjointDepth
    {depth nLocals : Nat} {prots : List Nat} :
    ∀ {bs : List BorrowEntry},
      BorrowsDisjointFromDepthV2026 depth bs →
      hasFrameDeallocProtectorConflict bs prots depth nLocals = false
  | [], _ => by cases prots <;> rfl
  | entry :: rest, hDisj => by
    cases prots with
    | nil => rfl
    | cons ph pt =>
      unfold hasFrameDeallocProtectorConflict
      dsimp only
      have hNe : entry.targetFrameDepth ≠ depth := hDisj entry (.head _)
      rw [nat_beq_false_of_ne_v2026 hNe]
      dsimp only [Bool.and]
      exact hasFrameDeallocProtectorConflict_eq_false_of_disjointDepth
        (fun e he => hDisj e (.tail _ he))

theorem disableFrameBorrows_eq_of_disjointDepth {depth nLocals : Nat} :
    ∀ {bs : List BorrowEntry},
      BorrowsDisjointFromDepthV2026 depth bs →
      disableFrameBorrows bs depth nLocals = bs
  | [], _ => rfl
  | entry :: rest, hDisj => by
    unfold disableFrameBorrows
    have hNe : entry.targetFrameDepth ≠ depth := hDisj entry (.head _)
    rw [nat_beq_false_of_ne_v2026 hNe]
    dsimp only [Bool.and]
    rw [disableFrameBorrows_eq_of_disjointDepth
      (fun e he => hDisj e (.tail _ he))]

/-- Intermediate memory produced by popping a returning callee frame before
`writeReturnDestination` writes the return value into the caller. -/
def popCalleeFrameV2026 (s : MachineState) (caller : SavedCallerFrame)
    (restStack : List SavedCallerFrame) : Memory :=
  { s.memory with
    borrows :=
      disableFrameBorrows s.memory.borrows (length (caller :: restStack))
        (length s.frame.locals)
    callStack := restStack
    activeCallee := some caller.callerBody
    activeProtectors := restoreCallerProtectors caller }

/-- `writeReturnDestination` succeeds on an unprojected live local destination
`⟨lid, []⟩` with no protected write conflict. -/
theorem writeReturnDestination_local_ok {callerLocals locals' : List LocalSlot}
    {mem : Memory} {lid : Local} {retVal : Value} {slot : LocalSlot}
    {decls : List LocalDecl} {layouts : LayoutTable}
    (hSlot : get? callerLocals lid = some slot)
    (hLive : slot ≠ .dead)
    (hProt :
      hasProtectedWriteConflict mem.borrows mem.activeProtectors lid .none
        .nil 0 0 (length mem.callStack) = false)
    (hSet : set? callerLocals lid (.init retVal) = some locals') :
    writeReturnDestination callerLocals mem { local_ := lid, projection := [] }
        retVal decls layouts =
      .ok locals'
        { mem with
          borrows :=
            invalidateConflictingBorrows mem.borrows lid .none
              (length mem.callStack) } := by
  unfold writeReturnDestination
  dsimp only [stripLeadingOpaqueCast]
  rw [hSlot]
  cases slot with
  | dead => exact False.elim (hLive rfl)
  | uninit =>
    dsimp only
    rw [hProt]
    dsimp only
    rw [hSet]
  | init _ =>
    dsimp only
    rw [hProt]
    dsimp only
    rw [hSet]

/-- Return-memory isolation contract across a callee `.return_` step into
`caller` above `restStack`: certifies stack restoration, active-body
restoration, protector restoration, zero global-allocation mutation,
`callerLocals` preservation, exact return-slot update, untouched sibling
caller locals, and preservation of every deeper-frame or disjoint-local
caller borrow. -/
structure ReturnMemV2026 (caller : SavedCallerFrame)
    (restStack : List SavedCallerFrame) (retVal : Value)
    (memBefore memAfter : Memory) (localsAfter : List LocalSlot) : Prop where
  stackRestored : memAfter.callStack = restStack
  activeRestored : memAfter.activeCallee = some caller.callerBody
  protectorsRestored : memAfter.activeProtectors = restoreCallerProtectors caller
  globalsFramed : FramedMemV2026 (fun _ => False) memBefore memAfter
  callerLocalsEq : memAfter.callerLocals = memBefore.callerLocals
  retWritten :
    caller.destination.projection = [] →
    get? localsAfter caller.destination.local_ = some (.init retVal)
  otherLocalsPreserved :
    caller.destination.projection = [] →
    ∀ j, j ≠ caller.destination.local_ →
      get? localsAfter j = get? caller.frame.locals j
  callerBorrowsPreserved :
    caller.destination.projection = [] →
    ∀ tag e,
      lookupBorrow memBefore.borrows tag = some e →
      (e.targetFrameDepth < length restStack ∨
        (e.targetFrameDepth = length restStack ∧
          e.targetLocal ≠ caller.destination.local_)) →
      lookupBorrow memAfter.borrows tag = some e

/-- Direct callee-to-caller `.return_` step lemma + `ReturnMemV2026` isolation
for an unprojected live caller destination local. -/
theorem v2026Step_return_caller_local_ok {rootBody calleeBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {retVal : Value} {slot : LocalSlot}
    {localsAfter : List LocalSlot}
    (hCur : activeBodyV2026 rootBody s = calleeBody)
    (hPhase : isSupportedPhaseV2026 calleeBody.phase = true)
    (hBB : get? calleeBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = none)
    (hEnd : Nat.beq s.frame.stmtIdx (length bb.statements) = true)
    (hTerm : bb.terminator.kind = .return_)
    (hStack : s.memory.callStack = caller :: restStack)
    (hNonDiv : caller.isDiverging = false)
    (hRet : get? s.frame.locals 0 = some (.init retVal))
    (hProtCallee :
      hasFrameDeallocProtectorConflict s.memory.borrows
        s.memory.activeProtectors (length (caller :: restStack))
        (length s.frame.locals) = false)
    (hInit : valueContainsUninit retVal = false)
    (hDstProj : caller.destination.projection = [])
    (hDstSlot : get? caller.frame.locals caller.destination.local_ = some slot)
    (hDstLive : slot ≠ .dead)
    (hProtCaller :
      hasProtectedWriteConflict
        (popCalleeFrameV2026 s caller restStack).borrows
        (restoreCallerProtectors caller) caller.destination.local_ .none
        .nil 0 0 (length restStack) = false)
    (hSet :
      set? caller.frame.locals caller.destination.local_ (.init retVal) =
        some localsAfter) :
    let popMem := popCalleeFrameV2026 s caller restStack
    let memAfter : Memory :=
      { popMem with
        borrows :=
          invalidateConflictingBorrows popMem.borrows caller.destination.local_
            .none (length restStack) }
    v2026Step rootBody s =
        .step (stateV2026 (headFrameV2026 caller.returnTarget localsAfter)
          memAfter) ∧
      ReturnMemV2026 caller restStack retVal s.memory memAfter localsAfter := by
  intro popMem memAfter
  have hDstEq : caller.destination =
      { local_ := caller.destination.local_, projection := [] } := by
    cases hD : caller.destination with
    | mk loc proj =>
      rw [hD] at hDstProj
      dsimp only at hDstProj
      subst hDstProj
      rfl
  have hWrite :
      writeReturnDestination caller.frame.locals popMem caller.destination
          retVal caller.callerBody.localDecls caller.callerBody.layouts =
        .ok localsAfter memAfter := by
    rw [hDstEq]
    exact writeReturnDestination_local_ok hDstSlot hDstLive hProtCaller hSet
  constructor
  · rw [v2026Step_term hCur hPhase hBB hStmt hEnd]
    unfold evalTerminator
    rw [hTerm]
    dsimp only
    rw [hRet]
    dsimp only
    rw [hStack]
    dsimp only
    rw [hProtCallee]
    dsimp only
    rw [hNonDiv]
    dsimp only
    rw [hInit]
    dsimp only
    have hPopEq :
        ({ s.memory with
            borrows :=
              disableFrameBorrows s.memory.borrows
                (length (caller :: restStack)) (length s.frame.locals)
            callStack := restStack
            activeCallee := some caller.callerBody
            activeProtectors := restoreCallerProtectors caller } : Memory) =
          popMem := rfl
    rw [hPopEq, hWrite]
    rfl
  · refine ⟨rfl, rfl, rfl,
      FramedMemV2026.of_stack_update (fun _ => False) s.memory _ restStack
        (some caller.callerBody) (restoreCallerProtectors caller),
      rfl,
      fun _ => seqGet?_set?_eq hSet,
      fun _ j hNe => seqGet?_set?_ne hSet hNe,
      fun _ tag e hLook hDepth => ?_⟩
    have hNotCalleeDepth : e.targetFrameDepth ≠ length (caller :: restStack) := by
      have hLen : length (caller :: restStack) = length restStack + 1 := rfl
      rw [hLen]
      cases hDepth with
      | inl hLt =>
        exact Nat.ne_of_lt (Nat.lt_trans hLt (Nat.lt_succ_self _))
      | inr hEq =>
        rw [hEq.1]
        exact Nat.ne_of_lt (Nat.lt_succ_self _)
    have hAfterPop : lookupBorrow popMem.borrows tag = some e :=
      lookupBorrow_disableFrameBorrows_other_depth hLook hNotCalleeDepth
    have hDisj :
        e.targetFrameDepth ≠ length restStack ∨
          e.targetLocal ≠ caller.destination.local_ := by
      cases hDepth with
      | inl hLt => exact Or.inl (Nat.ne_of_lt hLt)
      | inr hEq => exact Or.inr hEq.2
    exact lookupBorrow_invalidateConflictingBorrows_disjoint hAfterPop hDisj

/-- Root-frame `.return_` preserves `FramedMemV2026 (fun _ => False)`,
`callerLocals`, and every root caller-owned referent borrow
(`length s.frame.locals ≤ e.targetLocal`). -/
theorem returnMemV2026_root_ok {s : MachineState} :
    let memAfter : Memory :=
      { s.memory with
        borrows :=
          disableFrameBorrows s.memory.borrows 0 (length s.frame.locals) }
    FramedMemV2026 (fun _ => False) s.memory memAfter ∧
      memAfter.callerLocals = s.memory.callerLocals ∧
      (∀ tag e,
        lookupBorrow s.memory.borrows tag = some e →
        length s.frame.locals ≤ e.targetLocal →
        lookupBorrow memAfter.borrows tag = some e) :=
  ⟨FramedMemV2026.of_borrows_update (fun _ => False) s.memory _,
   rfl,
   fun _ _ hLook hGe =>
     lookupBorrow_disableFrameBorrows_caller_referent hLook hGe⟩

/-! ### Projected-Field Return-Slot Isolation (`ReturnMemFieldV2026`, `[adv Ep2-A2]`) -/

/-- `updateBorrowPermAtProj` preserves `.tag`. -/
private theorem updateBorrowPermAtProj_tag (entry : BorrowEntry) (loc : Local)
    (wTag : Option Nat) (wProj : List ProjectionElem) (wOff wLen depth : Nat) :
    (updateBorrowPermAtProj entry loc wTag wProj wOff wLen depth).tag =
      entry.tag := by
  unfold updateBorrowPermAtProj
  cases Bool.and (Nat.beq entry.targetFrameDepth depth)
      (Nat.beq entry.targetLocal loc) with
  | false => rfl
  | true =>
    cases treeBorrowWriterRelatedness entry wTag with
    | localAccess => exact (applyTreeBorrowTransition_fields entry _).1
    | foreignAccess =>
      cases borrowEntryOverlapsWrite entry wProj wOff wLen with
      | false => rfl
      | true => exact (applyTreeBorrowTransition_fields entry _).1

/-- `invalidateConflictingBorrowsAtProj` preserves lookup of any borrow
targeting a different frame depth or a different local (`[adv Ep2-A2]`). -/
theorem lookupBorrow_invalidateConflictingBorrowsAtProj_disjoint
    {loc depth tag wOff wLen : Nat} {wTag : Option Nat}
    {wProj : List ProjectionElem} {e : BorrowEntry} :
    ∀ {bs : List BorrowEntry},
      lookupBorrow bs tag = some e →
      (e.targetFrameDepth ≠ depth ∨ e.targetLocal ≠ loc) →
      lookupBorrow
          (invalidateConflictingBorrowsAtProj bs loc wTag wProj wOff wLen depth)
          tag =
        some e
  | [], h, _ => by cases h
  | entry :: rest, h, hDisj => by
    unfold lookupBorrow at h
    unfold invalidateConflictingBorrowsAtProj
    cases hTag : Nat.beq entry.tag tag with
    | true =>
      rw [hTag] at h
      injection h with hE
      subst hE
      have hUpd : updateBorrowPermAtProj entry loc wTag wProj wOff wLen depth =
          entry := by
        unfold updateBorrowPermAtProj
        cases hDisj with
        | inl hD =>
          rw [nat_beq_false_of_ne_v2026 hD]
          rfl
        | inr hL =>
          rw [nat_beq_false_of_ne_v2026 hL, Bool.and_false]
      unfold lookupBorrow
      rw [hUpd, hTag]
    | false =>
      rw [hTag] at h
      unfold lookupBorrow
      rw [updateBorrowPermAtProj_tag, hTag]
      exact lookupBorrow_invalidateConflictingBorrowsAtProj_disjoint h hDisj

/-- `[adv Ep2-B3]` The Tree-Borrows write transition
`invalidateTreeBorrowsAtProj` preserves lookup of every borrow targeting a
different frame depth or a different local. -/
theorem lookupBorrow_invalidateTreeBorrowsAtProj_disjoint
    {all : List BorrowEntry} {loc depth tag wOff wLen : Nat}
    {wTag : Option Nat} {wProj : List ProjectionElem} {e : BorrowEntry} :
    ∀ {bs : List BorrowEntry},
      lookupBorrow bs tag = some e →
      (e.targetFrameDepth ≠ depth ∨ e.targetLocal ≠ loc) →
      lookupBorrow
          (invalidateTreeBorrowsAtProj all bs loc wTag wProj wOff wLen depth)
          tag =
        some e
  | [], h, _ => by cases h
  | entry :: rest, h, hDisj => by
    unfold lookupBorrow at h
    unfold invalidateTreeBorrowsAtProj
    cases hTag : Nat.beq entry.tag tag with
    | true =>
      rw [hTag] at h
      injection h with hE
      subst hE
      have hUpd :
          updateBorrowPermTreeAtProj all entry loc wTag wProj wOff wLen depth =
            entry := by
        unfold updateBorrowPermTreeAtProj updateBorrowPermAtProj
        cases hDisj with
        | inl hD =>
          rw [nat_beq_false_of_ne_v2026 hD]
          rfl
        | inr hL =>
          rw [nat_beq_false_of_ne_v2026 hL, Bool.and_false]
      unfold lookupBorrow
      rw [hUpd, hTag]
    | false =>
      rw [hTag] at h
      unfold lookupBorrow
      have hT :
          (updateBorrowPermTreeAtProj all entry loc wTag wProj wOff wLen depth).tag =
            entry.tag :=
        updateBorrowPermAtProj_tag _ _ _ _ _ _ _
      rw [hT, hTag]
      exact lookupBorrow_invalidateTreeBorrowsAtProj_disjoint h hDisj

/-- `[adv Ep2-B3]` A `&mut` dereference write (`invalidateDerefWriteBorrows`)
through pointer `ptrVal` (whose borrow is `entry`) preserves lookup of EVERY
borrow targeting a different frame depth or local than `entry`: the only
borrows it may transition are those of the written local itself. -/
theorem lookupBorrow_invalidateDerefWriteBorrows_disjoint
    {locals₁ : List LocalSlot} {bs : List BorrowEntry} {dst : Place}
    {restProj : List ProjectionElem} {callerLocals : List LocalSlot}
    {callStack : List SavedCallerFrame} {ptrVal : ProvenancePtr} {ptrSz : Nat}
    {entry e : BorrowEntry} {tag : Nat}
    (hPtr : get? locals₁ dst.local_ = some (.init (.ptr ptrVal ptrSz)))
    (hLook : lookupBorrow bs ptrVal.tag = some entry)
    (hE : lookupBorrow bs tag = some e)
    (hDisj : e.targetFrameDepth ≠ entry.targetFrameDepth ∨
      e.targetLocal ≠ entry.targetLocal) :
    lookupBorrow
        (invalidateDerefWriteBorrows locals₁ bs dst restProj callerLocals
          callStack) tag =
      some e := by
  match bs, hLook, hE with
  | [], h, _ => cases h
  | [_], hL, hE' =>
    unfold invalidateDerefWriteBorrows
    dsimp only
    rw [hPtr]
    dsimp only [extractDerefPtrVal?]
    rw [hL]
    dsimp only
    split
    · split
      · exact lookupBorrow_invalidateConflictingBorrows_disjoint hE' hDisj
      · exact lookupBorrow_invalidateConflictingBorrowsAtProj_disjoint hE' hDisj
    · exact lookupBorrow_invalidateConflictingBorrowsAtProj_disjoint hE' hDisj
  | _ :: _ :: _, hL, hE' =>
    unfold invalidateDerefWriteBorrows
    dsimp only
    rw [hPtr]
    dsimp only [extractDerefPtrVal?]
    rw [hL]
    dsimp only
    exact lookupBorrow_invalidateTreeBorrowsAtProj_disjoint hE' hDisj

/-- `[adv Ep2-B3]` Layout-aware variant of
`lookupBorrow_invalidateDerefWriteBorrows_disjoint`
(`invalidateDerefWriteBorrowsWithLayouts`, used for union/aggregate targets). -/
theorem lookupBorrow_invalidateDerefWriteBorrowsWithLayouts_disjoint
    {decls : List LocalDecl} {layouts : LayoutTable}
    {locals₁ : List LocalSlot} {bs : List BorrowEntry} {dst : Place}
    {restProj : List ProjectionElem} {callStack : List SavedCallerFrame}
    {ptrVal : ProvenancePtr} {ptrSz : Nat} {entry e : BorrowEntry} {tag : Nat}
    (hPtr : get? locals₁ dst.local_ = some (.init (.ptr ptrVal ptrSz)))
    (hLook : lookupBorrow bs ptrVal.tag = some entry)
    (hE : lookupBorrow bs tag = some e)
    (hDisj : e.targetFrameDepth ≠ entry.targetFrameDepth ∨
      e.targetLocal ≠ entry.targetLocal) :
    lookupBorrow
        (invalidateDerefWriteBorrowsWithLayouts decls layouts locals₁ bs dst
          restProj callStack) tag =
      some e := by
  match bs, hLook, hE with
  | [], h, _ => cases h
  | [_], hL, hE' =>
    unfold invalidateDerefWriteBorrowsWithLayouts
    dsimp only
    rw [hPtr]
    dsimp only [extractDerefPtrVal?]
    rw [hL]
    dsimp only
    split
    · split
      · exact lookupBorrow_invalidateConflictingBorrows_disjoint hE' hDisj
      · exact lookupBorrow_invalidateConflictingBorrowsAtProj_disjoint hE' hDisj
    · exact lookupBorrow_invalidateConflictingBorrowsAtProj_disjoint hE' hDisj
  | _ :: _ :: _, hL, hE' =>
    unfold invalidateDerefWriteBorrowsWithLayouts
    dsimp only
    rw [hPtr]
    dsimp only [extractDerefPtrVal?]
    rw [hL]
    dsimp only
    exact lookupBorrow_invalidateTreeBorrowsAtProj_disjoint hE' hDisj

/-! ### `BorrowsDisjointFromDepthV2026` Preservation Across Deref & Proj Writes
& Sibling-Field Borrow Preservation (`[adv Ep2-A3]`) -/

private theorem applyTreeBorrowTransition_targetFrameDepth (entry : BorrowEntry)
    (outcome : TreeBorrowTransition) :
    (applyTreeBorrowTransition entry outcome).targetFrameDepth =
      entry.targetFrameDepth := by
  cases outcome <;> rfl

private theorem applyTreeBorrowTransition_targetLocal (entry : BorrowEntry)
    (outcome : TreeBorrowTransition) :
    (applyTreeBorrowTransition entry outcome).targetLocal =
      entry.targetLocal := by
  cases outcome <;> rfl

private theorem updateBorrowPerm_targetLocal (entry : BorrowEntry)
    (loc : Local) (wTag : Option Nat) (depth : Nat) :
    (updateBorrowPerm entry loc wTag depth).targetLocal =
      entry.targetLocal := by
  unfold updateBorrowPerm
  cases Bool.and (Nat.beq entry.targetFrameDepth depth)
      (Nat.beq entry.targetLocal loc) with
  | false => rfl
  | true => exact applyTreeBorrowTransition_targetLocal entry _

private theorem updateBorrowPermAtProj_targetLocal (entry : BorrowEntry)
    (loc : Local) (wTag : Option Nat) (wProj : List ProjectionElem)
    (wOff wLen depth : Nat) :
    (updateBorrowPermAtProj entry loc wTag wProj wOff wLen depth).targetLocal =
      entry.targetLocal := by
  unfold updateBorrowPermAtProj
  cases Bool.and (Nat.beq entry.targetFrameDepth depth)
      (Nat.beq entry.targetLocal loc) with
  | false => rfl
  | true =>
    cases treeBorrowWriterRelatedness entry wTag with
    | localAccess => exact applyTreeBorrowTransition_targetLocal entry _
    | foreignAccess =>
      cases borrowEntryOverlapsWrite entry wProj wOff wLen with
      | false => rfl
      | true => exact applyTreeBorrowTransition_targetLocal entry _

private theorem updateBorrowPerm_targetFrameDepth (entry : BorrowEntry)
    (loc : Local) (wTag : Option Nat) (depth : Nat) :
    (updateBorrowPerm entry loc wTag depth).targetFrameDepth =
      entry.targetFrameDepth := by
  unfold updateBorrowPerm
  cases Bool.and (Nat.beq entry.targetFrameDepth depth)
      (Nat.beq entry.targetLocal loc) with
  | false => rfl
  | true => exact applyTreeBorrowTransition_targetFrameDepth entry _

private theorem updateBorrowPermAtProj_targetFrameDepth (entry : BorrowEntry)
    (loc : Local) (wTag : Option Nat) (wProj : List ProjectionElem)
    (wOff wLen depth : Nat) :
    (updateBorrowPermAtProj entry loc wTag wProj wOff wLen depth).targetFrameDepth =
      entry.targetFrameDepth := by
  unfold updateBorrowPermAtProj
  cases Bool.and (Nat.beq entry.targetFrameDepth depth)
      (Nat.beq entry.targetLocal loc) with
  | false => rfl
  | true =>
    cases treeBorrowWriterRelatedness entry wTag with
    | localAccess => exact applyTreeBorrowTransition_targetFrameDepth entry _
    | foreignAccess =>
      cases borrowEntryOverlapsWrite entry wProj wOff wLen with
      | false => rfl
      | true => exact applyTreeBorrowTransition_targetFrameDepth entry _

/-- Every borrow entry in `bs` satisfies a target `(depth, local)` predicate
`P` (`[adv Ep2-A3]`). Preserved across all borrow-invalidation and frame-pop
transitions because those transitions modify only `BorrowEntry.perm`. -/
def BorrowsTargetPredV2026 (P : Nat → Local → Prop)
    (bs : List BorrowEntry) : Prop :=
  ∀ e, e ∈ bs → P e.targetFrameDepth e.targetLocal

theorem hasProtectedWriteConflict_eq_false_of_disjointTarget
    {depth : Nat} {prots : List Nat} {loc : Local} {wTag : Option Nat}
    {wProj : List ProjectionElem} {wOff wLen : Nat} :
    ∀ {bs : List BorrowEntry},
      BorrowsTargetPredV2026 (fun d l => d ≠ depth ∨ l ≠ loc) bs →
      hasProtectedWriteConflict bs prots loc wTag wProj wOff wLen depth = false
  | [], _ => rfl
  | entry :: rest, hP => by
    unfold hasProtectedWriteConflict
    have hDisj : entry.targetFrameDepth ≠ depth ∨ entry.targetLocal ≠ loc :=
      hP entry (.head _)
    cases hDisj with
    | inl hD =>
      rw [nat_beq_false_of_ne_v2026 hD]
      dsimp only [Bool.and]
      exact hasProtectedWriteConflict_eq_false_of_disjointTarget
        (fun e he => hP e (.tail _ he))
    | inr hL =>
      rw [nat_beq_false_of_ne_v2026 hL, Bool.and_false]
      dsimp only [Bool.and]
      exact hasProtectedWriteConflict_eq_false_of_disjointTarget
        (fun e he => hP e (.tail _ he))

theorem borrowsTargetPred_invalidateConflictingBorrows
    {P : Nat → Local → Prop} {loc depth : Nat} {wTag : Option Nat} :
    ∀ {bs : List BorrowEntry},
      BorrowsTargetPredV2026 P bs →
      BorrowsTargetPredV2026 P (invalidateConflictingBorrows bs loc wTag depth)
  | [], _ => fun _ he => by cases he
  | entry :: rest, hP => by
    intro e he
    unfold invalidateConflictingBorrows at he
    cases he with
    | head =>
      rw [updateBorrowPerm_targetFrameDepth, updateBorrowPerm_targetLocal]
      exact hP entry (.head _)
    | tail _ he' =>
      exact borrowsTargetPred_invalidateConflictingBorrows
        (fun x hx => hP x (.tail _ hx)) e he'

theorem borrowsTargetPred_invalidateConflictingBorrowsAtProj
    {P : Nat → Local → Prop} {loc wOff wLen depth : Nat} {wTag : Option Nat}
    {wProj : List ProjectionElem} :
    ∀ {bs : List BorrowEntry},
      BorrowsTargetPredV2026 P bs →
      BorrowsTargetPredV2026 P
        (invalidateConflictingBorrowsAtProj bs loc wTag wProj wOff wLen depth)
  | [], _ => fun _ he => by cases he
  | entry :: rest, hP => by
    intro e he
    unfold invalidateConflictingBorrowsAtProj at he
    cases he with
    | head =>
      rw [updateBorrowPermAtProj_targetFrameDepth,
        updateBorrowPermAtProj_targetLocal]
      exact hP entry (.head _)
    | tail _ he' =>
      exact borrowsTargetPred_invalidateConflictingBorrowsAtProj
        (fun x hx => hP x (.tail _ hx)) e he'

theorem borrowsTargetPred_invalidateTreeBorrowsAtProj
    {P : Nat → Local → Prop} {all : List BorrowEntry}
    {loc wOff wLen depth : Nat} {wTag : Option Nat}
    {wProj : List ProjectionElem} :
    ∀ {bs : List BorrowEntry},
      BorrowsTargetPredV2026 P bs →
      BorrowsTargetPredV2026 P
        (invalidateTreeBorrowsAtProj all bs loc wTag wProj wOff wLen depth)
  | [], _ => fun _ he => by cases he
  | entry :: rest, hP => by
    intro e he
    unfold invalidateTreeBorrowsAtProj at he
    cases he with
    | head =>
      unfold updateBorrowPermTreeAtProj
      rw [updateBorrowPermAtProj_targetFrameDepth,
        updateBorrowPermAtProj_targetLocal]
      exact hP entry (.head _)
    | tail _ he' =>
      exact borrowsTargetPred_invalidateTreeBorrowsAtProj
        (fun x hx => hP x (.tail _ hx)) e he'

theorem borrowsTargetPred_disableFrameBorrows
    {P : Nat → Local → Prop} {depth nLocals : Nat} :
    ∀ {bs : List BorrowEntry},
      BorrowsTargetPredV2026 P bs →
      BorrowsTargetPredV2026 P (disableFrameBorrows bs depth nLocals)
  | [], _ => fun _ he => by cases he
  | entry :: rest, hP => by
    intro e he
    unfold disableFrameBorrows at he
    cases hC : Bool.and (Nat.beq entry.targetFrameDepth depth)
        (Nat.blt entry.targetLocal nLocals) with
    | true =>
      rw [hC] at he
      dsimp only at he
      cases he with
      | head => exact hP entry (.head _)
      | tail _ he' =>
        exact borrowsTargetPred_disableFrameBorrows
          (fun x hx => hP x (.tail _ hx)) e he'
    | false =>
      rw [hC] at he
      dsimp only at he
      cases he with
      | head => exact hP entry (.head _)
      | tail _ he' =>
        exact borrowsTargetPred_disableFrameBorrows
          (fun x hx => hP x (.tail _ hx)) e he'

theorem borrowsTargetPred_invalidateDerefWriteBorrows
    {P : Nat → Local → Prop} {locals₁ : List LocalSlot}
    {bs : List BorrowEntry} {dst : Place} {restProj : List ProjectionElem}
    {callerLocals : List LocalSlot} {callStack : List SavedCallerFrame}
    {ptrVal : ProvenancePtr} {ptrSz : Nat} {entry : BorrowEntry}
    (hPtr : get? locals₁ dst.local_ = some (.init (.ptr ptrVal ptrSz)))
    (hLook : lookupBorrow bs ptrVal.tag = some entry)
    (hP : BorrowsTargetPredV2026 P bs) :
    BorrowsTargetPredV2026 P
      (invalidateDerefWriteBorrows locals₁ bs dst restProj callerLocals
        callStack) := by
  match bs, hLook, hP with
  | [], h, _ => cases h
  | [_], hL, hD =>
    unfold invalidateDerefWriteBorrows
    dsimp only
    rw [hPtr]
    dsimp only [extractDerefPtrVal?]
    rw [hL]
    dsimp only
    cases resolveDerefWriteFullProj locals₁ locals₁ (.ptr ptrVal ptrSz) entry
        restProj callerLocals callStack with
    | nil =>
      cases Nat.beq entry.rangeLen 0 with
      | true => exact borrowsTargetPred_invalidateConflictingBorrows hD
      | false => exact borrowsTargetPred_invalidateConflictingBorrowsAtProj hD
    | cons _ _ =>
      exact borrowsTargetPred_invalidateConflictingBorrowsAtProj hD
  | _ :: _ :: _, hL, hD =>
    unfold invalidateDerefWriteBorrows
    dsimp only
    rw [hPtr]
    dsimp only [extractDerefPtrVal?]
    rw [hL]
    dsimp only
    exact borrowsTargetPred_invalidateTreeBorrowsAtProj hD

theorem borrowsTargetPred_invalidateDerefWriteBorrowsWithLayouts
    {P : Nat → Local → Prop} {decls : List LocalDecl} {layouts : LayoutTable}
    {locals₁ : List LocalSlot} {bs : List BorrowEntry} {dst : Place}
    {restProj : List ProjectionElem} {callStack : List SavedCallerFrame}
    {ptrVal : ProvenancePtr} {ptrSz : Nat} {entry : BorrowEntry}
    (hPtr : get? locals₁ dst.local_ = some (.init (.ptr ptrVal ptrSz)))
    (hLook : lookupBorrow bs ptrVal.tag = some entry)
    (hP : BorrowsTargetPredV2026 P bs) :
    BorrowsTargetPredV2026 P
      (invalidateDerefWriteBorrowsWithLayouts decls layouts locals₁ bs dst
        restProj callStack) := by
  match bs, hLook, hP with
  | [], h, _ => cases h
  | [_], hL, hD =>
    unfold invalidateDerefWriteBorrowsWithLayouts
    dsimp only
    rw [hPtr]
    dsimp only [extractDerefPtrVal?]
    rw [hL]
    dsimp only
    cases resolveDerefBorrowWriteFullProj decls layouts entry.targetLocal
        (resolveDerefWriteFullProj locals₁ locals₁ (.ptr ptrVal ptrSz) entry
          restProj .nil callStack) with
    | nil =>
      cases Nat.beq entry.rangeLen 0 with
      | true => exact borrowsTargetPred_invalidateConflictingBorrows hD
      | false => exact borrowsTargetPred_invalidateConflictingBorrowsAtProj hD
    | cons _ _ =>
      exact borrowsTargetPred_invalidateConflictingBorrowsAtProj hD
  | _ :: _ :: _, hL, hD =>
    unfold invalidateDerefWriteBorrowsWithLayouts
    dsimp only
    rw [hPtr]
    dsimp only [extractDerefPtrVal?]
    rw [hL]
    dsimp only
    exact borrowsTargetPred_invalidateTreeBorrowsAtProj hD

theorem borrowsDisjointFromDepth_invalidateConflictingBorrows
    {d loc depth : Nat} {wTag : Option Nat} :
    ∀ {bs : List BorrowEntry},
      BorrowsDisjointFromDepthV2026 d bs →
      BorrowsDisjointFromDepthV2026 d
        (invalidateConflictingBorrows bs loc wTag depth)
  | [], _ => fun _ he => by cases he
  | entry :: rest, hDisj => by
    intro e he
    unfold invalidateConflictingBorrows at he
    cases he with
    | head =>
      rw [updateBorrowPerm_targetFrameDepth]
      exact hDisj entry (.head _)
    | tail _ he' =>
      exact borrowsDisjointFromDepth_invalidateConflictingBorrows
        (fun x hx => hDisj x (.tail _ hx)) e he'

theorem borrowsDisjointFromDepth_invalidateConflictingBorrowsAtProj
    {d loc wOff wLen depth : Nat} {wTag : Option Nat}
    {wProj : List ProjectionElem} :
    ∀ {bs : List BorrowEntry},
      BorrowsDisjointFromDepthV2026 d bs →
      BorrowsDisjointFromDepthV2026 d
        (invalidateConflictingBorrowsAtProj bs loc wTag wProj wOff wLen depth)
  | [], _ => fun _ he => by cases he
  | entry :: rest, hDisj => by
    intro e he
    unfold invalidateConflictingBorrowsAtProj at he
    cases he with
    | head =>
      rw [updateBorrowPermAtProj_targetFrameDepth]
      exact hDisj entry (.head _)
    | tail _ he' =>
      exact borrowsDisjointFromDepth_invalidateConflictingBorrowsAtProj
        (fun x hx => hDisj x (.tail _ hx)) e he'

theorem borrowsDisjointFromDepth_invalidateTreeBorrowsAtProj
    {all : List BorrowEntry} {d loc wOff wLen depth : Nat}
    {wTag : Option Nat} {wProj : List ProjectionElem} :
    ∀ {bs : List BorrowEntry},
      BorrowsDisjointFromDepthV2026 d bs →
      BorrowsDisjointFromDepthV2026 d
        (invalidateTreeBorrowsAtProj all bs loc wTag wProj wOff wLen depth)
  | [], _ => fun _ he => by cases he
  | entry :: rest, hDisj => by
    intro e he
    unfold invalidateTreeBorrowsAtProj at he
    cases he with
    | head =>
      unfold updateBorrowPermTreeAtProj
      rw [updateBorrowPermAtProj_targetFrameDepth]
      exact hDisj entry (.head _)
    | tail _ he' =>
      exact borrowsDisjointFromDepth_invalidateTreeBorrowsAtProj
        (fun x hx => hDisj x (.tail _ hx)) e he'

/-- `[adv Ep2-A3]` `invalidateDerefWriteBorrows` preserves
`BorrowsDisjointFromDepthV2026 d`, enabling `&mut` callee proofs under
ARBITRARY non-empty `activeProtectors`. -/
theorem borrowsDisjointFromDepth_invalidateDerefWriteBorrows
    {d : Nat} {locals₁ : List LocalSlot} {bs : List BorrowEntry} {dst : Place}
    {restProj : List ProjectionElem} {callerLocals : List LocalSlot}
    {callStack : List SavedCallerFrame} {ptrVal : ProvenancePtr} {ptrSz : Nat}
    {entry : BorrowEntry}
    (hPtr : get? locals₁ dst.local_ = some (.init (.ptr ptrVal ptrSz)))
    (hLook : lookupBorrow bs ptrVal.tag = some entry)
    (hDisj : BorrowsDisjointFromDepthV2026 d bs) :
    BorrowsDisjointFromDepthV2026 d
      (invalidateDerefWriteBorrows locals₁ bs dst restProj callerLocals
        callStack) := by
  match bs, hLook, hDisj with
  | [], h, _ => cases h
  | [_], hL, hD =>
    unfold invalidateDerefWriteBorrows
    dsimp only
    rw [hPtr]
    dsimp only [extractDerefPtrVal?]
    rw [hL]
    dsimp only
    cases resolveDerefWriteFullProj locals₁ locals₁ (.ptr ptrVal ptrSz) entry
        restProj callerLocals callStack with
    | nil =>
      cases Nat.beq entry.rangeLen 0 with
      | true => exact borrowsDisjointFromDepth_invalidateConflictingBorrows hD
      | false => exact borrowsDisjointFromDepth_invalidateConflictingBorrowsAtProj hD
    | cons _ _ =>
      exact borrowsDisjointFromDepth_invalidateConflictingBorrowsAtProj hD
  | _ :: _ :: _, hL, hD =>
    unfold invalidateDerefWriteBorrows
    dsimp only
    rw [hPtr]
    dsimp only [extractDerefPtrVal?]
    rw [hL]
    dsimp only
    exact borrowsDisjointFromDepth_invalidateTreeBorrowsAtProj hD

/-- `[adv Ep2-A3]` Layout-aware variant of
`borrowsDisjointFromDepth_invalidateDerefWriteBorrows`. -/
theorem borrowsDisjointFromDepth_invalidateDerefWriteBorrowsWithLayouts
    {d : Nat} {decls : List LocalDecl} {layouts : LayoutTable}
    {locals₁ : List LocalSlot} {bs : List BorrowEntry} {dst : Place}
    {restProj : List ProjectionElem} {callStack : List SavedCallerFrame}
    {ptrVal : ProvenancePtr} {ptrSz : Nat} {entry : BorrowEntry}
    (hPtr : get? locals₁ dst.local_ = some (.init (.ptr ptrVal ptrSz)))
    (hLook : lookupBorrow bs ptrVal.tag = some entry)
    (hDisj : BorrowsDisjointFromDepthV2026 d bs) :
    BorrowsDisjointFromDepthV2026 d
      (invalidateDerefWriteBorrowsWithLayouts decls layouts locals₁ bs dst
        restProj callStack) := by
  match bs, hLook, hDisj with
  | [], h, _ => cases h
  | [_], hL, hD =>
    unfold invalidateDerefWriteBorrowsWithLayouts
    dsimp only
    rw [hPtr]
    dsimp only [extractDerefPtrVal?]
    rw [hL]
    dsimp only
    cases resolveDerefBorrowWriteFullProj decls layouts entry.targetLocal
        (resolveDerefWriteFullProj locals₁ locals₁ (.ptr ptrVal ptrSz) entry
          restProj .nil callStack) with
    | nil =>
      cases Nat.beq entry.rangeLen 0 with
      | true => exact borrowsDisjointFromDepth_invalidateConflictingBorrows hD
      | false => exact borrowsDisjointFromDepth_invalidateConflictingBorrowsAtProj hD
    | cons _ _ =>
      exact borrowsDisjointFromDepth_invalidateConflictingBorrowsAtProj hD
  | _ :: _ :: _, hL, hD =>
    unfold invalidateDerefWriteBorrowsWithLayouts
    dsimp only
    rw [hPtr]
    dsimp only [extractDerefPtrVal?]
    rw [hL]
    dsimp only
    exact borrowsDisjointFromDepth_invalidateTreeBorrowsAtProj hD

/-- `[adv Ep2-A3]` `invalidateConflictingBorrowsAtProj` with `writerTag = .none`
preserves lookup of ANY borrow whose projection/range does not overlap the write
(`borrowEntryOverlapsWrite e wProj wOff wLen = false`), including borrows on a
SIBLING FIELD of the very same aggregate local! -/
theorem lookupBorrow_invalidateConflictingBorrowsAtProj_nonOverlap
    {loc depth tag wOff wLen : Nat} {wProj : List ProjectionElem}
    {e : BorrowEntry} :
    ∀ {bs : List BorrowEntry},
      lookupBorrow bs tag = some e →
      borrowEntryOverlapsWrite e wProj wOff wLen = false →
      lookupBorrow
          (invalidateConflictingBorrowsAtProj bs loc .none wProj wOff wLen depth)
          tag =
        some e
  | [], h, _ => by cases h
  | entry :: rest, h, hNoOv => by
    unfold lookupBorrow at h
    unfold invalidateConflictingBorrowsAtProj
    cases hTag : Nat.beq entry.tag tag with
    | true =>
      rw [hTag] at h
      injection h with hE
      subst hE
      have hUpd : updateBorrowPermAtProj entry loc .none wProj wOff wLen depth =
          entry := by
        unfold updateBorrowPermAtProj
        cases Bool.and (Nat.beq entry.targetFrameDepth depth)
            (Nat.beq entry.targetLocal loc) with
        | false => rfl
        | true =>
          dsimp only [treeBorrowWriterRelatedness]
          rw [hNoOv]
      unfold lookupBorrow
      rw [hUpd, hTag]
    | false =>
      rw [hTag] at h
      unfold lookupBorrow
      rw [updateBorrowPermAtProj_tag, hTag]
      exact lookupBorrow_invalidateConflictingBorrowsAtProj_nonOverlap h hNoOv

/-- `[adv Ep2-A3]` Two distinct singleton field projections `.field otherIdx _`
and `.field fIdx _` (`otherIdx ≠ fIdx`) do not overlap for an unranged write
(`writeRangeLen = 0`). -/
theorem borrowEntryOverlapsWrite_field_ne {e : BorrowEntry}
    {otherIdx fIdx : FieldIdx} {otherTy fTy : Ty}
    (hProj : e.targetProjection = [.field otherIdx otherTy])
    (hNe : otherIdx ≠ fIdx) :
    borrowEntryOverlapsWrite e [.field fIdx fTy] 0 0 = false := by
  unfold borrowEntryOverlapsWrite
  dsimp only [Nat.beq, Bool.not, Bool.and, projectionsOverlap]
  rw [hProj]
  dsimp only [stripTransparentProjections, normalizeSubsliceProjections,
    projectionsOverlapAux]
  rw [nat_beq_false_of_ne_v2026 hNe]

/-- `writeReturnDestination` succeeds on a non-union projected field destination
`⟨lid, [.field fIdx fTy]⟩` of an initialized aggregate local, updating ONLY
field `fIdx` of local `lid` and leaving sibling fields and sibling locals
untouched (`[adv Ep2-A2]`). -/
theorem writeReturnDestination_proj_field_ok
    {callerLocals locals' : List LocalSlot} {mem : Memory} {lid : Local}
    {vIdx : VariantIdx} {oldFields newFields : List Value} {fIdx : FieldIdx}
    {fTy : Ty} {oldFieldVal retVal : Value} {decls : List LocalDecl}
    {layouts : LayoutTable}
    (hNoUnion :
      placeTouchesUnion decls layouts
        { local_ := lid, projection := [.field fIdx fTy] } = false)
    (hProt :
      hasProtectedWriteConflict mem.borrows mem.activeProtectors lid .none
        [.field fIdx fTy] 0 0 (length mem.callStack) = false)
    (hAgg : get? callerLocals lid = some (.init (.aggregate vIdx oldFields)))
    (hOldField : get? oldFields fIdx = some oldFieldVal)
    (hSetField : set? oldFields fIdx retVal = some newFields)
    (hSetLocal :
      set? callerLocals lid (.init (.aggregate vIdx newFields)) =
        some locals') :
    writeReturnDestination callerLocals mem
        { local_ := lid, projection := [.field fIdx fTy] } retVal decls layouts =
      .ok locals'
        { mem with
          borrows :=
            invalidateConflictingBorrowsAtProj mem.borrows lid .none
              [.field fIdx fTy] 0 0 (length mem.callStack) } := by
  unfold writeReturnDestination
  dsimp only [stripLeadingOpaqueCast, eraseLeadingOpaqueCastDecls,
    resolveBorrowWriteLocalProj, resolveBorrowProjectionElems]
  rw [hNoUnion]
  dsimp only [Bool.and]
  rw [hProt]
  dsimp only
  rw [hAgg]
  dsimp only [ensureNestedFieldShells, writeProjectedForLocal]
  rw [hNoUnion]
  dsimp only [writeProjectedValue]
  rw [hOldField]
  dsimp only [writeProjectedValue]
  rw [hSetField]
  dsimp only
  rw [hSetLocal]

/-- Unguarded return-memory isolation contract for a projected-field caller
destination `⟨lid, [.field fIdx fTy]⟩` (`[adv Ep2-A2]`): unlike
`ReturnMemV2026`'s `projection = [] →` fields, EVERY guarantee here is
unconditional — certifying exact field update, sibling-field preservation inside
the same aggregate, sibling-local preservation, global framing, and disjoint
caller borrow preservation. -/
structure ReturnMemFieldV2026 (caller : SavedCallerFrame)
    (restStack : List SavedCallerFrame) (vIdx : VariantIdx)
    (oldFields newFields : List Value) (fIdx : FieldIdx) (fTy : Ty)
    (retVal : Value) (memBefore memAfter : Memory)
    (localsAfter : List LocalSlot) : Prop where
  stackRestored : memAfter.callStack = restStack
  activeRestored : memAfter.activeCallee = some caller.callerBody
  protectorsRestored : memAfter.activeProtectors = restoreCallerProtectors caller
  globalsFramed : FramedMemV2026 (fun _ => False) memBefore memAfter
  callerLocalsEq : memAfter.callerLocals = memBefore.callerLocals
  destIsField :
    caller.destination =
      { local_ := caller.destination.local_, projection := [.field fIdx fTy] }
  destAggUpdated :
    get? localsAfter caller.destination.local_ =
      some (.init (.aggregate vIdx newFields))
  fieldWritten : get? newFields fIdx = some retVal
  siblingFieldsPreserved :
    ∀ k, k ≠ fIdx → get? newFields k = get? oldFields k
  otherLocalsPreserved :
    ∀ j, j ≠ caller.destination.local_ →
      get? localsAfter j = get? caller.frame.locals j
  callerBorrowsPreserved :
    ∀ tag e,
      lookupBorrow memBefore.borrows tag = some e →
      (e.targetFrameDepth < length restStack ∨
        (e.targetFrameDepth = length restStack ∧
          e.targetLocal ≠ caller.destination.local_)) →
      lookupBorrow memAfter.borrows tag = some e
  siblingFieldBorrowsPreserved :
    ∀ tag e otherIdx otherTy,
      lookupBorrow memBefore.borrows tag = some e →
      e.targetFrameDepth = length restStack →
      e.targetLocal = caller.destination.local_ →
      e.targetProjection = [.field otherIdx otherTy] →
      otherIdx ≠ fIdx →
      lookupBorrow memAfter.borrows tag = some e

/-- Direct callee-to-caller `.return_` step lemma + unguarded
`ReturnMemFieldV2026` isolation for a non-union projected field destination
`⟨lid, [.field fIdx fTy]⟩` (`[adv Ep2-A2]`). -/
theorem v2026Step_return_caller_proj_field_ok {rootBody calleeBody : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {vIdx : VariantIdx}
    {oldFields newFields : List Value} {fIdx : FieldIdx} {fTy : Ty}
    {oldFieldVal retVal : Value} {localsAfter : List LocalSlot}
    (hCur : activeBodyV2026 rootBody s = calleeBody)
    (hPhase : isSupportedPhaseV2026 calleeBody.phase = true)
    (hBB : get? calleeBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = none)
    (hEnd : Nat.beq s.frame.stmtIdx (length bb.statements) = true)
    (hTerm : bb.terminator.kind = .return_)
    (hStack : s.memory.callStack = caller :: restStack)
    (hNonDiv : caller.isDiverging = false)
    (hRet : get? s.frame.locals 0 = some (.init retVal))
    (hProtCallee :
      hasFrameDeallocProtectorConflict s.memory.borrows
        s.memory.activeProtectors (length (caller :: restStack))
        (length s.frame.locals) = false)
    (hInit : valueContainsUninit retVal = false)
    (hDstProj : caller.destination.projection = [.field fIdx fTy])
    (hNoUnion :
      placeTouchesUnion caller.callerBody.localDecls caller.callerBody.layouts
        { local_ := caller.destination.local_, projection := [.field fIdx fTy] } =
        false)
    (hProtCaller :
      hasProtectedWriteConflict
        (popCalleeFrameV2026 s caller restStack).borrows
        (restoreCallerProtectors caller) caller.destination.local_ .none
        [.field fIdx fTy] 0 0 (length restStack) = false)
    (hAgg :
      get? caller.frame.locals caller.destination.local_ =
        some (.init (.aggregate vIdx oldFields)))
    (hOldField : get? oldFields fIdx = some oldFieldVal)
    (hSetField : set? oldFields fIdx retVal = some newFields)
    (hSetLocal :
      set? caller.frame.locals caller.destination.local_
          (.init (.aggregate vIdx newFields)) =
        some localsAfter) :
    let popMem := popCalleeFrameV2026 s caller restStack
    let memAfter : Memory :=
      { popMem with
        borrows :=
          invalidateConflictingBorrowsAtProj popMem.borrows
            caller.destination.local_ .none [.field fIdx fTy] 0 0
            (length restStack) }
    v2026Step rootBody s =
        .step (stateV2026 (headFrameV2026 caller.returnTarget localsAfter)
          memAfter) ∧
      ReturnMemFieldV2026 caller restStack vIdx oldFields newFields fIdx fTy
        retVal s.memory memAfter localsAfter := by
  intro popMem memAfter
  have hDstEq : caller.destination =
      { local_ := caller.destination.local_, projection := [.field fIdx fTy] } := by
    cases hD : caller.destination with
    | mk loc proj =>
      rw [hD] at hDstProj
      dsimp only at hDstProj
      subst hDstProj
      rfl
  have hWrite :
      writeReturnDestination caller.frame.locals popMem caller.destination
          retVal caller.callerBody.localDecls caller.callerBody.layouts =
        .ok localsAfter memAfter := by
    rw [hDstEq]
    exact writeReturnDestination_proj_field_ok hNoUnion hProtCaller hAgg
      hOldField hSetField hSetLocal
  constructor
  · rw [v2026Step_term hCur hPhase hBB hStmt hEnd]
    unfold evalTerminator
    rw [hTerm]
    dsimp only
    rw [hRet]
    dsimp only
    rw [hStack]
    dsimp only
    rw [hProtCallee]
    dsimp only
    rw [hNonDiv]
    dsimp only
    rw [hInit]
    dsimp only
    have hPopEq :
        ({ s.memory with
            borrows :=
              disableFrameBorrows s.memory.borrows
                (length (caller :: restStack)) (length s.frame.locals)
            callStack := restStack
            activeCallee := some caller.callerBody
            activeProtectors := restoreCallerProtectors caller } : Memory) =
          popMem := rfl
    rw [hPopEq, hWrite]
    rfl
  · refine ⟨rfl, rfl, rfl,
      FramedMemV2026.of_stack_update (fun _ => False) s.memory _ restStack
        (some caller.callerBody) (restoreCallerProtectors caller),
      rfl, hDstEq,
      seqGet?_set?_eq hSetLocal,
      seqGet?_set?_eq hSetField,
      fun k hk => seqGet?_set?_ne hSetField hk,
      fun j hNe => seqGet?_set?_ne hSetLocal hNe,
      fun tag e hLook hDepth => ?_,
      fun tag e otherIdx otherTy hLook hDep _ hProj hNe => ?_⟩
    · have hNotCalleeDepth : e.targetFrameDepth ≠ length (caller :: restStack) := by
        have hLen : length (caller :: restStack) = length restStack + 1 := rfl
        rw [hLen]
        cases hDepth with
        | inl hLt =>
          exact Nat.ne_of_lt (Nat.lt_trans hLt (Nat.lt_succ_self _))
        | inr hEq =>
          rw [hEq.1]
          exact Nat.ne_of_lt (Nat.lt_succ_self _)
      have hAfterPop : lookupBorrow popMem.borrows tag = some e :=
        lookupBorrow_disableFrameBorrows_other_depth hLook hNotCalleeDepth
      have hDisj :
          e.targetFrameDepth ≠ length restStack ∨
            e.targetLocal ≠ caller.destination.local_ := by
        cases hDepth with
        | inl hLt => exact Or.inl (Nat.ne_of_lt hLt)
        | inr hEq => exact Or.inr hEq.2
      exact lookupBorrow_invalidateConflictingBorrowsAtProj_disjoint hAfterPop hDisj
    · have hNotCalleeDepth : e.targetFrameDepth ≠ length (caller :: restStack) := by
        have hLen : length (caller :: restStack) = length restStack + 1 := rfl
        rw [hLen, hDep]
        exact Nat.ne_of_lt (Nat.lt_succ_self _)
      have hAfterPop : lookupBorrow popMem.borrows tag = some e :=
        lookupBorrow_disableFrameBorrows_other_depth hLook hNotCalleeDepth
      exact lookupBorrow_invalidateConflictingBorrowsAtProj_nonOverlap hAfterPop
        (borrowEntryOverlapsWrite_field_ne hProj hNe)

/-! ### Foreign-Frame `&mut` Dereference Write Step Lemmas (`[adv Ep2-A2]`) -/

/-- A borrow targeting the immediate caller frame (depth `length restStack`) is
never in the active callee frame (depth `length restStack + 1`). -/
theorem activeFrameSlot?_foreign_none (locals : List LocalSlot)
    (caller : SavedCallerFrame) (restStack : List SavedCallerFrame)
    (loc : Local) :
    activeFrameSlot? locals (caller :: restStack) (length restStack) loc =
      .none := by
  unfold activeFrameSlot?
  have hLen : length (caller :: restStack) = length restStack + 1 := rfl
  rw [hLen, nat_beq_false_of_ne_v2026 (Nat.ne_of_lt (Nat.lt_succ_self _))]

theorem activeFrameTargetLocals?_foreign_none (locals : List LocalSlot)
    (caller : SavedCallerFrame) (restStack : List SavedCallerFrame)
    (entry : BorrowEntry) (hDepth : entry.targetFrameDepth = length restStack) :
    activeFrameTargetLocals? locals (caller :: restStack) entry = .none := by
  unfold activeFrameTargetLocals?
  rw [hDepth, activeFrameSlot?_foreign_none]

private theorem nat_sub_succ_one (n : Nat) : Nat.sub (n + 1) 1 = n := rfl

private theorem nat_sub_self_zero (n : Nat) : Nat.sub n n = 0 := Nat.sub_self n

/-- Depth `length restStack` on `caller :: restStack` always resolves to
`caller` at index `0`. -/
theorem savedFrameAtDepth?_top (caller : SavedCallerFrame)
    (restStack : List SavedCallerFrame) :
    savedFrameAtDepth? (caller :: restStack) (length restStack) =
      .some caller := by
  unfold savedFrameAtDepth?
  have hLen : length (caller :: restStack) = length restStack + 1 := rfl
  have hLt : Nat.blt (length restStack) (length restStack + 1) = true :=
    (nat_blt_iff _ _).mpr (Nat.lt_succ_self _)
  rw [hLen, hLt]
  dsimp only [frameIndexOfDepth]
  rw [nat_sub_succ_one, nat_sub_self_zero]
  rfl

/-- An in-bounds local in the immediate caller frame resolves as
`ForeignFrameTarget.savedFrame 0 caller.frame.locals`. -/
theorem foreignFrameTarget?_top {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {callerLocals : List LocalSlot}
    {loc : Local} {slot : LocalSlot}
    (hSlot : get? caller.frame.locals loc = some slot) :
    foreignFrameTarget? (caller :: restStack) callerLocals (length restStack)
        loc =
      .some (.savedFrame 0 caller.frame.locals) := by
  unfold foreignFrameTarget?
  rw [savedFrameAtDepth?_top]
  dsimp only
  rw [hSlot]
  dsimp only [frameIndexOfDepth]
  have hLen : length (caller :: restStack) = length restStack + 1 := rfl
  rw [hLen, nat_sub_succ_one, nat_sub_self_zero]

/-- `writePlaceValue` always yields `.ub` when dereferencing a thin pointer
whose borrow targets the immediate caller frame (depth `length restStack`),
causing `evalStmt` to dispatch to `evalForeignFrameDerefWrite`. -/
theorem writePlaceValue_foreign_deref_ub {locals : List LocalSlot}
    {borrows : List BorrowEntry} {ptrLoc : Local}
    {restProj : List ProjectionElem} {ptrVal : ProvenancePtr} {ptrSz : Nat}
    {entry : BorrowEntry} {val : Value} {decls : List LocalDecl}
    {layouts : LayoutTable} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame}
    (hPtr : get? locals ptrLoc = some (.init (.ptr ptrVal ptrSz)))
    (hLook : lookupBorrow borrows ptrVal.tag = some entry)
    (hDepth : entry.targetFrameDepth = length restStack) :
    writePlaceValue locals borrows
        { local_ := ptrLoc, projection := .deref :: restProj } val decls layouts
        (caller :: restStack) =
      .ub := by
  unfold writePlaceValue
  dsimp only
  rw [hPtr]
  dsimp only
  rw [hLook]
  dsimp only
  cases entry.perm with
  | frozen => rfl
  | disabled => rfl
  | unique | reservedFrz _ | reservedIM | cell =>
    cases decls with
    | nil =>
      dsimp only
      cases needsThinPtrElemResolution entry.targetProjection ptrVal.offsetBytes with
      | true =>
        dsimp only
        rw [hDepth, activeFrameSlot?_foreign_none]
      | false =>
        dsimp only
        cases entry.targetProjection with
        | nil =>
          cases restProj with
          | nil =>
            dsimp only
            rw [hDepth, activeFrameSlot?_foreign_none]
          | cons _ _ =>
            dsimp only
            rw [hDepth, activeFrameSlot?_foreign_none]
        | cons _ _ =>
          dsimp only
          rw [hDepth, activeFrameSlot?_foreign_none]
    | cons _ _ =>
      dsimp only
      rw [activeFrameTargetLocals?_foreign_none locals caller restStack entry hDepth]

/-- `evalPlaceWrite` always yields `.ub` when dereferencing a thin pointer
targeting the immediate caller frame (regardless of `activeProtectors`). -/
theorem evalPlaceWrite_foreign_deref_ub {locals : List LocalSlot}
    {borrows : List BorrowEntry} {ptrLoc : Local}
    {restProj : List ProjectionElem} {ptrVal : ProvenancePtr} {ptrSz : Nat}
    {entry : BorrowEntry} {val : Value} {prots : List Nat}
    {decls : List LocalDecl} {layouts : LayoutTable}
    {caller : SavedCallerFrame} {restStack : List SavedCallerFrame}
    (hPtr : get? locals ptrLoc = some (.init (.ptr ptrVal ptrSz)))
    (hLook : lookupBorrow borrows ptrVal.tag = some entry)
    (hDepth : entry.targetFrameDepth = length restStack) :
    evalPlaceWrite locals borrows
        { local_ := ptrLoc, projection := .deref :: restProj } val prots decls
        layouts (caller :: restStack) =
      .ub := by
  unfold evalPlaceWrite
  cases prots with
  | nil => exact writePlaceValue_foreign_deref_ub hPtr hLook hDepth
  | cons ph pt =>
    dsimp only
    rw [hPtr]
    dsimp only [extractDerefPtrVal?]
    rw [hLook]
    dsimp only
    cases borrows with
    | nil => exact writePlaceValue_foreign_deref_ub hPtr hLook hDepth
    | cons b₁ restB =>
      cases restB with
      | nil =>
        cases hasProtectedWriteConflict [b₁] (ph :: pt) entry.targetLocal
            (.some ptrVal.tag)
            (resolveDerefWriteFullProj locals locals (.ptr ptrVal ptrSz) entry
              restProj .nil (caller :: restStack))
            entry.rangeOffset entry.rangeLen entry.targetFrameDepth with
        | true => rfl
        | false => exact writePlaceValue_foreign_deref_ub hPtr hLook hDepth
      | cons b₂ restB2 =>
        dsimp only
        cases hasProtectedTreeWriteConflict (b₁ :: b₂ :: restB2)
            (b₁ :: b₂ :: restB2) (ph :: pt) entry.targetLocal (.some ptrVal.tag)
            (resolveDerefWriteFullProj locals locals (.ptr ptrVal ptrSz) entry
              restProj .nil (caller :: restStack))
            entry.rangeOffset entry.rangeLen entry.targetFrameDepth with
        | true => rfl
        | false => exact writePlaceValue_foreign_deref_ub hPtr hLook hDepth

/-- Direct `evalCallerPlaceWrite` discharge for an untyped (`decls = []`)
whole-local `&mut` dereference write into the immediate caller frame
(`[adv Ep2-A2]`). -/
theorem evalCallerPlaceWrite_untyped_deref_ok
    {frameLocals targetLocals targetLocals' : List LocalSlot}
    {borrows : List BorrowEntry} {ptrLoc : Local} {ptrVal : ProvenancePtr}
    {ptrSz : Nat} {entry : BorrowEntry} {oldSlot : LocalSlot} {val : Value}
    {caller : SavedCallerFrame} {restStack : List SavedCallerFrame}
    (hPtr : get? frameLocals ptrLoc = some (.init (.ptr ptrVal ptrSz)))
    (hLook : lookupBorrow borrows ptrVal.tag = some entry)
    (hPerm : entry.perm ≠ .frozen ∧ entry.perm ≠ .disabled)
    (hDepth : entry.targetFrameDepth = length restStack)
    (hProj : entry.targetProjection = [])
    (hOff : ptrVal.offsetBytes = 0)
    (hSlot : get? targetLocals entry.targetLocal = some oldSlot)
    (hLive : oldSlot ≠ .dead)
    (hSet : set? targetLocals entry.targetLocal (.init val) =
      some targetLocals') :
    evalCallerPlaceWrite frameLocals targetLocals borrows
        { local_ := ptrLoc, projection := [.deref] } val [] [] emptyLayoutTable
        (caller :: restStack) =
      .ok targetLocals' := by
  unfold evalCallerPlaceWrite writeCallerPlaceValue
  dsimp only
  rw [hPtr]
  dsimp only
  rw [hLook]
  dsimp only
  cases hP : entry.perm with
  | frozen => exact False.elim (hPerm.1 hP)
  | disabled => exact False.elim (hPerm.2 hP)
  | unique | reservedFrz _ | reservedIM | cell =>
    dsimp only
    rw [hDepth, activeFrameSlot?_foreign_none]
    dsimp only
    rw [hProj, hOff]
    dsimp only [needsThinPtrElemResolution]
    rw [hSlot]
    cases oldSlot with
    | dead => exact False.elim (hLive rfl)
    | uninit =>
      dsimp only
      rw [hSet]
    | init _ =>
      dsimp only
      rw [hSet]

/-- `foreignFrameDerefWrite` step into the immediate caller frame
(`callStack = caller :: restStack`): updates ONLY `caller.frame.locals` to
`targetLocals'` and `borrows`, preserving `restStack` and
`FramedMemV2026 (fun _ => False)` (`[adv Ep2-A2]`). -/
theorem foreignFrameDerefWrite_caller_ok {locals₁ targetLocals' : List LocalSlot}
    {mem₁ : Memory} {ptrLoc : Local} {restProj : List ProjectionElem}
    {ptrVal : ProvenancePtr} {ptrSz : Nat} {entry : BorrowEntry}
    {oldSlot : LocalSlot} {val : Value} {decls : List LocalDecl}
    {layouts : LayoutTable} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame}
    (hStk : mem₁.callStack = caller :: restStack)
    (hPtr : get? locals₁ ptrLoc = some (.init (.ptr ptrVal ptrSz)))
    (hLook : lookupBorrow mem₁.borrows ptrVal.tag = some entry)
    (hDepth : entry.targetFrameDepth = length restStack)
    (hSlot : get? caller.frame.locals entry.targetLocal = some oldSlot)
    (hWrite :
      evalCallerPlaceWrite locals₁ caller.frame.locals mem₁.borrows
          { local_ := ptrLoc, projection := .deref :: restProj } val
          mem₁.activeProtectors decls layouts (caller :: restStack) =
        .ok targetLocals')
    (hTree :
      derefWriteTreeUB locals₁ mem₁.borrows
        { local_ := ptrLoc, projection := .deref :: restProj } = false)
    (hUnion :
      let dl := foreignFrameDeclsAndLayouts (caller :: restStack) layouts
        (length restStack) entry.targetLocal
      derefWriteUnionProtectorUB dl.1 dl.2 locals₁ mem₁.borrows
        mem₁.activeProtectors
        { local_ := ptrLoc, projection := .deref :: restProj } restProj
        (caller :: restStack) = false) :
    let dst : Place := { local_ := ptrLoc, projection := .deref :: restProj }
    let dl := foreignFrameDeclsAndLayouts (caller :: restStack) layouts
      (length restStack) entry.targetLocal
    let borrows' :=
      match dl.1 with
      | .nil =>
        invalidateDerefWriteBorrows locals₁ mem₁.borrows dst restProj
          mem₁.callerLocals (caller :: restStack)
      | _ :: _ =>
        invalidateDerefWriteBorrowsWithLayouts dl.1 dl.2 locals₁ mem₁.borrows
          dst restProj (caller :: restStack)
    let caller' : SavedCallerFrame :=
      { caller with frame := { caller.frame with locals := targetLocals' } }
    let mem₂ : Memory :=
      { mem₁ with callStack := caller' :: restStack, borrows := borrows' }
    foreignFrameDerefWrite locals₁ mem₁ dst restProj val decls layouts =
        .ok locals₁ mem₂ ∧
      FramedMemV2026 (fun _ => False) mem₁ mem₂ := by
  intro dst dl borrows' caller' mem₂
  constructor
  · unfold foreignFrameDerefWrite
    dsimp only [dst]
    rw [hPtr]
    dsimp only [extractDerefPtrVal?]
    rw [hLook]
    dsimp only
    rw [hStk, hDepth, activeFrameSlot?_foreign_none]
    dsimp only
    rw [foreignFrameTarget?_top hSlot]
    dsimp only [ForeignFrameTarget.locals]
    rw [hWrite]
    dsimp only
    have hOr :
        Bool.or (derefWriteTreeUB locals₁ mem₁.borrows dst)
          (derefWriteUnionProtectorUB dl.1 dl.2 locals₁ mem₁.borrows
            mem₁.activeProtectors dst restProj (caller :: restStack)) =
          false := by
      rw [hTree, hUnion]
      rfl
    change
      (match
        Bool.or (derefWriteTreeUB locals₁ mem₁.borrows dst)
          (derefWriteUnionProtectorUB dl.1 dl.2 locals₁ mem₁.borrows
            mem₁.activeProtectors dst restProj (caller :: restStack)) with
      | true => FrameWriteResult.ub
      | false =>
        let b' :=
          match dl.1 with
          | .nil =>
            invalidateDerefWriteBorrows locals₁ mem₁.borrows dst restProj
              mem₁.callerLocals (caller :: restStack)
          | _ :: _ =>
            invalidateDerefWriteBorrowsWithLayouts dl.1 dl.2 locals₁
              mem₁.borrows dst restProj (caller :: restStack)
        match commitForeignFrameLocals mem₁
            (.savedFrame 0 caller.frame.locals) targetLocals' with
        | .some mem₂ => FrameWriteResult.ok locals₁ { mem₂ with borrows := b' }
        | .none => FrameWriteResult.ub) =
      FrameWriteResult.ok locals₁ mem₂
    rw [hOr]
    dsimp only
    unfold commitForeignFrameLocals
    dsimp only
    rw [hStk]
    have hGet0 : get? (caller :: restStack) 0 = some caller := rfl
    rw [hGet0]
    dsimp only
    rw [seqSet?_cons_zero]
  · exact
      FramedMemV2026.of_stack_update (fun _ => False) mem₁ borrows'
        (caller' :: restStack) mem₁.activeCallee mem₁.activeProtectors

/-- Full `v2026Step` rule for a `&mut`-argument dereference assignment
`*(ptrLoc).restProj = rv` targeting the immediate caller frame on `callStack`
(`[adv Ep2-A2]`): steps deterministically, updates ONLY `caller.frame.locals`
on `callStack`, preserves `restStack`, and certifies
`FramedMemV2026 (fun _ => False) mem₁ mem₂`. -/
theorem v2026Step_assign_deref_caller_local_ok
    {rootBody curBody : CapturedMir} {bb : BasicBlockData} {stmt : Statement}
    {s : MachineState} {ptrLoc : Local} {restProj : List ProjectionElem}
    {rv : Rvalue} {val : Value} {locals₁ targetLocals' : List LocalSlot}
    {mem₁ : Memory} {ptrVal : ProvenancePtr} {ptrSz : Nat}
    {entry : BorrowEntry} {oldSlot : LocalSlot} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame}
    (hCur : activeBodyV2026 rootBody s = curBody)
    (hPhase : isSupportedPhaseV2026 curBody.phase = true)
    (hBB : get? curBody.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = some stmt)
    (hAssign :
      stmt.kind =
        .assign { local_ := ptrLoc, projection := .deref :: restProj } rv)
    (hRv :
      evalRvalue s.frame.locals rv s.memory curBody.localDecls curBody.layouts =
        .ok val locals₁ mem₁)
    (hStk : mem₁.callStack = caller :: restStack)
    (hPtr : get? locals₁ ptrLoc = some (.init (.ptr ptrVal ptrSz)))
    (hLook : lookupBorrow mem₁.borrows ptrVal.tag = some entry)
    (hDepth : entry.targetFrameDepth = length restStack)
    (hSlot : get? caller.frame.locals entry.targetLocal = some oldSlot)
    (hWrite :
      evalCallerPlaceWrite locals₁ caller.frame.locals mem₁.borrows
          { local_ := ptrLoc, projection := .deref :: restProj } val
          mem₁.activeProtectors curBody.localDecls curBody.layouts
          (caller :: restStack) =
        .ok targetLocals')
    (hTree :
      derefWriteTreeUB locals₁ mem₁.borrows
        { local_ := ptrLoc, projection := .deref :: restProj } = false)
    (hUnion :
      let dl := foreignFrameDeclsAndLayouts (caller :: restStack) curBody.layouts
        (length restStack) entry.targetLocal
      derefWriteUnionProtectorUB dl.1 dl.2 locals₁ mem₁.borrows
        mem₁.activeProtectors
        { local_ := ptrLoc, projection := .deref :: restProj } restProj
        (caller :: restStack) = false) :
    let dst : Place := { local_ := ptrLoc, projection := .deref :: restProj }
    let dl := foreignFrameDeclsAndLayouts (caller :: restStack) curBody.layouts
      (length restStack) entry.targetLocal
    let borrows' :=
      match dl.1 with
      | .nil =>
        invalidateDerefWriteBorrows locals₁ mem₁.borrows dst restProj
          mem₁.callerLocals (caller :: restStack)
      | _ :: _ =>
        invalidateDerefWriteBorrowsWithLayouts dl.1 dl.2 locals₁ mem₁.borrows
          dst restProj (caller :: restStack)
    let caller' : SavedCallerFrame :=
      { caller with frame := { caller.frame with locals := targetLocals' } }
    let mem₂ : Memory :=
      { mem₁ with callStack := caller' :: restStack, borrows := borrows' }
    v2026Step rootBody s = .step (advanceStmt s locals₁ mem₂) ∧
      FramedMemV2026 (fun _ => False) mem₁ mem₂ := by
  intro dst dl borrows' caller' mem₂
  have ⟨hFor, hFr⟩ := foreignFrameDerefWrite_caller_ok (decls := curBody.localDecls)
    (layouts := curBody.layouts) hStk hPtr hLook hDepth hSlot hWrite hTree hUnion
  refine ⟨?_, hFr⟩
  rw [v2026Step_stmt hCur hPhase hBB hStmt]
  unfold evalStmt
  rw [hAssign]
  dsimp only
  rw [hRv]
  dsimp only [stripLeadingOpaqueCast]
  rw [hStk]
  rw [evalPlaceWrite_foreign_deref_ub hPtr hLook hDepth]
  dsimp only [evalForeignFrameDerefWrite]
  change
    ofV2026MirStepNode
      (match foreignFrameDerefWrite locals₁ mem₁ dst restProj val
          curBody.localDecls curBody.layouts with
      | .ok locals₂ mem₂' => MirStepNode.step (advanceStmt s locals₂ mem₂')
      | .ub => MirStepNode.fail .ub
      | .unsupported => MirStepNode.unsupported) =
      .step (advanceStmt s locals₁ mem₂)
  rw [hFor]
  rfl

/-! ## Part III: `LeBytesBridgeV2026` (`#4869` `LeBytesBridge`) -/

namespace LeBytesBridgeV2026

open Anneal.LeBytes
open Anneal.BitValidity
open Anneal.ByteCodec

/-- Map an 8-bit `BitVec 8` to an initialized `AbstractByte` with provenance
`prov`. -/
def bitVec8ToAbstractByte (prov : Option (Nat × Nat)) (b : BitVec 8) :
    AbstractByte :=
  .init (UInt8.ofBitVec b) prov

/-- Extract the underlying `List (BitVec 8)` from an `AbstractByte` list,
returning `none` if any byte is `.uninit` (`List.foldr`, zero `._unsafe_rec`). -/
def abstractBytesToBitVec8s? (bs : List AbstractByte) :
    Option (List (BitVec 8)) :=
  bs.foldr
    (fun b ih =>
      match b with
      | .uninit => none
      | .init u _ =>
        match ih with
        | none => none
        | some rest => some (u.toBitVec :: rest))
    (some [])

theorem abstractBytesToBitVec8s?_nil :
    abstractBytesToBitVec8s? [] = some [] := rfl

theorem abstractBytesToBitVec8s?_uninit (rest : List AbstractByte) :
    abstractBytesToBitVec8s? (.uninit :: rest) = none := rfl

theorem abstractBytesToBitVec8s?_init (u : UInt8)
    (prov : Option (Nat × Nat)) (rest : List AbstractByte) :
    abstractBytesToBitVec8s? (.init u prov :: rest) =
      match abstractBytesToBitVec8s? rest with
      | none => none
      | some raw => some (u.toBitVec :: raw) := rfl

private theorem list_length_map {α β : Type} (f : α → β) :
    ∀ xs : List α, (xs.map f).length = xs.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (list_length_map f rest)

private theorem list_length_reverseAux {α : Type} (xs acc : List α) :
    (List.reverseAux xs acc).length = xs.length + acc.length := by
  induction xs generalizing acc with
  | nil => exact (Nat.zero_add acc.length).symm
  | cons _ rest ih =>
    unfold List.reverseAux
    rw [ih]
    change rest.length + (acc.length + 1) = (rest.length + 1) + acc.length
    rw [Nat.add_assoc, Nat.add_comm 1 acc.length, ← Nat.add_assoc]

private theorem list_length_reverse {α : Type} (xs : List α) :
    xs.reverse.length = xs.length := by
  unfold List.reverse
  rw [list_length_reverseAux]
  exact Nat.add_zero xs.length

private theorem list_reverse_append {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).reverse = ys.reverse ++ xs.reverse
  | [], ys => by rw [List.nil_append]; exact (List.append_nil ys.reverse).symm
  | x :: xs, ys => by
    change (x :: (xs ++ ys)).reverse = ys.reverse ++ (x :: xs).reverse
    rw [List.reverse_cons, List.reverse_cons, list_reverse_append xs ys,
      List.append_assoc]

private theorem list_reverse_reverse {α : Type} :
    ∀ xs : List α, xs.reverse.reverse = xs
  | [] => rfl
  | x :: xs => by
    rw [List.reverse_cons, list_reverse_append xs.reverse [x],
      list_reverse_reverse xs]
    rfl

private theorem list_map_append {α β : Type} (f : α → β) :
    ∀ (xs ys : List α), (xs ++ ys).map f = xs.map f ++ ys.map f
  | [], _ => rfl
  | _ :: rest, ys => congrArg (List.cons _) (list_map_append f rest ys)

private theorem list_map_reverse {α β : Type} (f : α → β) :
    ∀ xs : List α, xs.reverse.map f = (xs.map f).reverse
  | [] => rfl
  | x :: rest => by
    rw [List.reverse_cons, list_map_append, list_map_reverse f rest]
    change (rest.map f).reverse ++ [f x] = (f x :: rest.map f).reverse
    rw [List.reverse_cons]

private theorem uint8_ofNat_eq_ofBitVec (v : Nat) :
    UInt8.ofNat v = UInt8.ofBitVec (BitVec.ofNat 8 v) :=
  rfl

private theorem uint8_ofBitVec_toBitVec (b : UInt8) :
    UInt8.ofBitVec b.toBitVec = b := by
  cases b
  rfl

private theorem mergeByteProvenance_same (p : Option (Nat × Nat)) :
    mergeByteProvenance p p = p := by
  cases p <;> rfl

private theorem mergeByteProvenance_none_right (p : Option (Nat × Nat)) :
    mergeByteProvenance p none = p := by
  cases p <;> rfl

theorem abstractBytesToBitVec8s?_length :
    ∀ {bs : List AbstractByte} {raw : List (BitVec 8)},
      abstractBytesToBitVec8s? bs = some raw → raw.length = bs.length
  | [], _, h => by injection h with hEq; subst hEq; rfl
  | .uninit :: _, _, h => by cases h
  | .init u prov :: rest, _, h => by
    rw [abstractBytesToBitVec8s?_init] at h
    cases hR : abstractBytesToBitVec8s? rest with
    | none => rw [hR] at h; cases h
    | some rawRest =>
      rw [hR] at h
      injection h with hEq
      subst hEq
      exact congrArg Nat.succ (abstractBytesToBitVec8s?_length hR)

theorem abstractBytesToBitVec8s?_map_init (prov : Option (Nat × Nat)) :
    ∀ raw : List (BitVec 8),
      abstractBytesToBitVec8s? (raw.map (bitVec8ToAbstractByte prov)) =
        some raw
  | [] => rfl
  | b :: rest => by
    change (match abstractBytesToBitVec8s?
        (rest.map (bitVec8ToAbstractByte prov)) with
      | none => none
      | some rs => some ((UInt8.ofBitVec b).toBitVec :: rs)) = some (b :: rest)
    rw [abstractBytesToBitVec8s?_map_init prov rest]

theorem abstractBytesToBitVec8s?_some_iff_allBytesInitialized :
    ∀ bs : List AbstractByte,
      (∃ raw, abstractBytesToBitVec8s? bs = some raw) ↔
        allBytesInitialized bs = true
  | [] => ⟨fun _ => rfl, fun _ => ⟨[], rfl⟩⟩
  | .uninit :: rest =>
    ⟨(fun ⟨_, h⟩ => by cases h), (fun h => by cases h)⟩
  | .init u prov :: rest => by
    constructor
    · intro ⟨raw, h⟩
      rw [abstractBytesToBitVec8s?_init] at h
      cases hR : abstractBytesToBitVec8s? rest with
      | none => rw [hR] at h; cases h
      | some rawRest =>
        exact (abstractBytesToBitVec8s?_some_iff_allBytesInitialized rest).mp
          ⟨rawRest, hR⟩
    · intro hInit
      have ⟨rawRest, hR⟩ :=
        (abstractBytesToBitVec8s?_some_iff_allBytesInitialized rest).mpr hInit
      refine ⟨u.toBitVec :: rawRest, ?_⟩
      rw [abstractBytesToBitVec8s?_init, hR]

/-- Direct bridge: `Trusted`'s `encodeLittleEndianBytes` equals mapping
`bitVec8ToAbstractByte prov` over `Anneal.LeBytes.toLeBytesAux`. -/
theorem encodeLittleEndianBytes_eq_map_toLeBytesAux :
    ∀ (n v : Nat) (prov : Option (Nat × Nat)),
      encodeLittleEndianBytes v n prov =
        (toLeBytesAux n v).map (bitVec8ToAbstractByte prov)
  | 0, _, _ => rfl
  | n + 1, v, prov => by
    unfold encodeLittleEndianBytes
    rw [toLeBytesAux_succ]
    change AbstractByte.init (UInt8.ofNat v) prov ::
        encodeLittleEndianBytes (Nat.div v 256) n prov =
      bitVec8ToAbstractByte prov (BitVec.ofNat 8 v) ::
        (toLeBytesAux n (HDiv.hDiv v 256)).map (bitVec8ToAbstractByte prov)
    rw [uint8_ofNat_eq_ofBitVec v,
      encodeLittleEndianBytes_eq_map_toLeBytesAux n (Nat.div v 256) prov]
    rfl

/-- Direct bridge: `encodeLittleEndianBytes` on `x : BitVec (n * 8)` equals
mapping `bitVec8ToAbstractByte prov` over `Anneal.LeBytes.toLeBytes n x`. -/
theorem encodeLittleEndianBytes_eq_map_toLeBytes (n : Nat)
    (x : BitVec (n * 8)) (prov : Option (Nat × Nat)) :
    encodeLittleEndianBytes x.toNat n prov =
      (toLeBytes n x).map (bitVec8ToAbstractByte prov) :=
  encodeLittleEndianBytes_eq_map_toLeBytesAux n x.toNat prov

/-- Reversed `encodeLittleEndianBytes` matches `Anneal.LeBytes.toBeBytes`. -/
theorem encodeLittleEndianBytes_reverse_eq_map_toBeBytes (n : Nat)
    (x : BitVec (n * 8)) (prov : Option (Nat × Nat)) :
    (encodeLittleEndianBytes x.toNat n prov).reverse =
      (toBeBytes n x).map (bitVec8ToAbstractByte prov) := by
  unfold toBeBytes
  rw [encodeLittleEndianBytes_eq_map_toLeBytes, list_map_reverse]

/-- Exact byte length of `encodeLittleEndianBytes`. -/
theorem encodeLittleEndianBytes_length_eq (n v : Nat)
    (prov : Option (Nat × Nat)) :
    (encodeLittleEndianBytes v n prov).length = n := by
  rw [encodeLittleEndianBytes_eq_map_toLeBytesAux, list_length_map,
    toLeBytesAux_length]

/-- Every byte produced by `encodeLittleEndianBytes` is initialized. -/
theorem encodeLittleEndianBytes_allInit (n v : Nat)
    (prov : Option (Nat × Nat)) :
    allBytesInitialized (encodeLittleEndianBytes v n prov) = true :=
  allBytesInitialized_encodeLittleEndianBytes prov n v

/-- Exact provenance returned by `decodeLittleEndianBytes` on an initialized
byte list: the first non-`none` `(allocId, tag)` pair in little-endian byte
order (`List.foldr`, zero `._unsafe_rec`, `[adv Ep2-A1]`). -/
def firstPresentProvenanceV2026 (bs : List AbstractByte) :
    Option (Nat × Nat) :=
  bs.foldr
    (fun b acc =>
      match b with
      | .uninit => acc
      | .init _ p =>
        match p with
        | some pr => some pr
        | none => acc)
    none

private theorem mergeByteProvenance_eq_first (p₁ p₂ : Option (Nat × Nat)) :
    mergeByteProvenance p₁ p₂ =
      match p₁ with
      | some pr => some pr
      | none => p₂ := by
  cases p₁ <;> cases p₂ <;> rfl

/-- Exact mixed-provenance bridge: `decodeLittleEndianBytes` on any initialized
`AbstractByte` list (including heterogeneously-tagged bytes) equals
`some (fromLeBytes raw, firstPresentProvenanceV2026 bs)` (`[adv Ep2-A1]`). -/
theorem decodeLittleEndianBytes_mixed_prov :
    ∀ {bs : List AbstractByte} {raw : List (BitVec 8)},
      abstractBytesToBitVec8s? bs = some raw →
      decodeLittleEndianBytes bs =
        some (fromLeBytes raw, firstPresentProvenanceV2026 bs)
  | [], _, h => by
    injection h with hEq
    subst hEq
    rfl
  | .uninit :: _, _, h => by cases h
  | .init u p :: rest, raw, h => by
    rw [abstractBytesToBitVec8s?_init] at h
    cases hR : abstractBytesToBitVec8s? rest with
    | none => rw [hR] at h; cases h
    | some rawRest =>
      rw [hR] at h
      injection h with hEq
      subst hEq
      have hDec := decodeLittleEndianBytes_mixed_prov hR
      unfold decodeLittleEndianBytes
      rw [hDec]
      dsimp only
      rw [mergeByteProvenance_eq_first]
      rfl

/-- Direct bridge: `decodeLittleEndianBytes` on any initialized byte list
agrees with `Anneal.LeBytes.fromLeBytes`. -/
theorem decodeLittleEndianBytes_eq_fromLeBytes {bs : List AbstractByte}
    {raw : List (BitVec 8)} (h : abstractBytesToBitVec8s? bs = some raw) :
    ∃ prov : Option (Nat × Nat),
      decodeLittleEndianBytes bs = some (fromLeBytes raw, prov) :=
  ⟨firstPresentProvenanceV2026 bs, decodeLittleEndianBytes_mixed_prov h⟩

/-- Exact `decodeLittleEndianBytes` on uniformly-tagged `bitVec8ToAbstractByte`
bytes equals `Anneal.LeBytes.fromLeBytes`. -/
theorem decodeLittleEndianBytes_map_init (prov : Option (Nat × Nat)) :
    ∀ raw : List (BitVec 8),
      decodeLittleEndianBytes (raw.map (bitVec8ToAbstractByte prov)) =
        some (fromLeBytes raw, match raw with | [] => none | _ :: _ => prov)
  | [] => rfl
  | b :: rest => by
    change decodeLittleEndianBytes
      (AbstractByte.init (UInt8.ofBitVec b) prov ::
        rest.map (bitVec8ToAbstractByte prov)) = _
    unfold decodeLittleEndianBytes
    rw [decodeLittleEndianBytes_map_init prov rest]
    cases rest with
    | nil =>
      dsimp only
      rw [mergeByteProvenance_none_right]
      rfl
    | cons _ _ =>
      dsimp only
      rw [mergeByteProvenance_same]
      rfl

/-- Reversed initialized byte list decodes via `Anneal.LeBytes.fromBeBytes`. -/
theorem decodeLittleEndianBytes_reverse_map_init (prov : Option (Nat × Nat))
    (raw : List (BitVec 8)) :
    decodeLittleEndianBytes (raw.map (bitVec8ToAbstractByte prov)).reverse =
      some (fromBeBytes raw,
        match raw.reverse with | [] => none | _ :: _ => prov) := by
  rw [← list_map_reverse, decodeLittleEndianBytes_map_init]
  rfl

/-- Uninitialized byte rejection: if `.uninit ∈ bs`, `decodeLittleEndianBytes`
returns `none`. -/
theorem decodeLittleEndianBytes_uninit_mem_none :
    ∀ {bs : List AbstractByte},
      AbstractByte.uninit ∈ bs → decodeLittleEndianBytes bs = none
  | [], h => by cases h
  | .uninit :: _, _ => rfl
  | .init _ _ :: rest, h => by
    cases h with
    | tail _ hIn =>
      unfold decodeLittleEndianBytes
      rw [decodeLittleEndianBytes_uninit_mem_none hIn]

/-- Uninitialized byte rejection for `decodeScalarBytes`. -/
theorem decodeScalarBytes_uninit_mem_none {bs : List AbstractByte}
    (signed : Bool) (h : AbstractByte.uninit ∈ bs) :
    decodeScalarBytes bs signed = none := by
  unfold decodeScalarBytes
  dsimp only
  cases Nat.beq (length bs) 0 with
  | true => rfl
  | false => rw [decodeLittleEndianBytes_uninit_mem_none h]

/-- `decodeLittleEndianBytes` on `bs` always returns a value strictly below
`2 ^ (8 * bs.length)`. -/
theorem decodeLittleEndianBytes_lt_two_pow :
    ∀ {bs : List AbstractByte} {bits : Nat} {prov : Option (Nat × Nat)},
      decodeLittleEndianBytes bs = some (bits, prov) →
      bits < HPow.hPow (2 : Nat) (8 * bs.length)
  | [], _, _, h => by
    injection h with hP
    injection hP with hB _
    subst hB
    exact Nat.zero_lt_one
  | .uninit :: _, _, _, h => by cases h
  | .init u p :: rest, bits, prov, h => by
    unfold decodeLittleEndianBytes at h
    cases hR : decodeLittleEndianBytes rest with
    | none => rw [hR] at h; cases h
    | some pr =>
      rw [hR] at h
      injection h with hP
      injection hP with hB _
      subst hB
      have hRest := decodeLittleEndianBytes_lt_two_pow hR
      have hRaw : ∃ raw, abstractBytesToBitVec8s? (AbstractByte.init u p :: rest) =
          some raw := by
        have hSub : ∀ {l : List AbstractByte} {k : Nat} {q : Option (Nat × Nat)},
            decodeLittleEndianBytes l = some (k, q) →
            allBytesInitialized l = true := by
          intro l
          induction l with
          | nil => intro _ _ _; rfl
          | cons b tl ih =>
            intro k q hD
            cases b with
            | uninit => cases hD
            | init _ _ =>
              unfold decodeLittleEndianBytes at hD
              cases hT : decodeLittleEndianBytes tl with
              | none => rw [hT] at hD; cases hD
              | some pair => exact ih hT
        exact (abstractBytesToBitVec8s?_some_iff_allBytesInitialized _).mpr
          (hSub (by
            unfold decodeLittleEndianBytes
            rw [hR]))
      let ⟨raw, hRawEq⟩ := hRaw
      have ⟨_, hDecEq⟩ := decodeLittleEndianBytes_eq_fromLeBytes hRawEq
      have hSelf : decodeLittleEndianBytes (AbstractByte.init u p :: rest) =
          some (Nat.add u.toBitVec.toNat (Nat.mul 256 pr.1),
            mergeByteProvenance p pr.2) := by
        unfold decodeLittleEndianBytes
        rw [hR]
      rw [hSelf] at hDecEq
      injection hDecEq with hPair
      injection hPair with hBitsEq _
      rw [hBitsEq, Nat.mul_comm 8 (AbstractByte.init u p :: rest).length,
        ← abstractBytesToBitVec8s?_length hRawEq]
      exact fromLeBytes_lt raw

/-- Wrapping round-trip: decoding `encodeLittleEndianBytes v n prov` recovers
`v % 2 ^ (8 * n)` (handling arbitrary out-of-range `v ≥ 2 ^ (8 * n)`). -/
theorem decodeLittleEndianBytes_encodeLittleEndianBytes_mod (n v : Nat)
    (prov : Option (Nat × Nat)) :
    decodeLittleEndianBytes (encodeLittleEndianBytes v n prov) =
      some (HMod.hMod v (HPow.hPow (2 : Nat) (8 * n)),
        match n with | 0 => none | _ + 1 => prov) := by
  rw [encodeLittleEndianBytes_eq_map_toLeBytesAux,
    decodeLittleEndianBytes_map_init, fromLeBytes_toLeBytesAux,
    Nat.mul_comm 8 n]
  cases n <;> rfl

/-- Exact in-range round-trip: when `0 < n` and `v < 2 ^ (8 * n)`, decoding
`encodeLittleEndianBytes v n prov` recovers `(v, prov)` verbatim. -/
theorem decodeLittleEndianBytes_encodeLittleEndianBytes_exact {n v : Nat}
    (prov : Option (Nat × Nat)) (hPos : 0 < n)
    (hLt : v < HPow.hPow (2 : Nat) (8 * n)) :
    decodeLittleEndianBytes (encodeLittleEndianBytes v n prov) =
      some (v, prov) := by
  rw [decodeLittleEndianBytes_encodeLittleEndianBytes_mod,
    Nat.mod_eq_of_lt hLt]
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hPos)
  | succ _ => rfl

/-- Right-inverse round-trip for uniform-provenance initialized byte lists. -/
theorem encodeLittleEndianBytes_decodeLittleEndianBytes
    (prov : Option (Nat × Nat)) (raw : List (BitVec 8)) :
    encodeLittleEndianBytes (fromLeBytes raw) raw.length prov =
      raw.map (bitVec8ToAbstractByte prov) := by
  rw [encodeLittleEndianBytes_eq_map_toLeBytesAux, toLeBytesAux_fromLeBytes]

/-- Injectivity of `encodeLittleEndianBytes` on in-range values `< 2 ^ (8 * n)`. -/
theorem encodeLittleEndianBytes_injective_of_lt {n a b : Nat}
    {prov : Option (Nat × Nat)}
    (ha : a < HPow.hPow (2 : Nat) (8 * n))
    (hb : b < HPow.hPow (2 : Nat) (8 * n))
    (hEq : encodeLittleEndianBytes a n prov =
      encodeLittleEndianBytes b n prov) : a = b := by
  have hDec := congrArg decodeLittleEndianBytes hEq
  rw [decodeLittleEndianBytes_encodeLittleEndianBytes_mod,
    decodeLittleEndianBytes_encodeLittleEndianBytes_mod,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hDec
  injection hDec with hPair
  injection hPair

/-- `encodeScalarBytes` rejects zero-byte scalars. -/
theorem encodeScalarBytes_zero_none (bits : Nat) (prov : Option (Nat × Nat)) :
    encodeScalarBytes ⟨bits, 0⟩ prov = none := rfl

/-- `decodeScalarBytes` rejects empty byte slices. -/
theorem decodeScalarBytes_nil_none (signed : Bool) :
    decodeScalarBytes [] signed = none := rfl

/-- `encodeScalarBytes` on `x : BitVec (n * 8)` with `0 < n` equals
`some ((toLeBytes n x).map (bitVec8ToAbstractByte prov))`. -/
theorem encodeScalarBytes_eq_map_toLeBytes {n : Nat} (hPos : 0 < n)
    (x : BitVec (n * 8)) (prov : Option (Nat × Nat) := none) :
    encodeScalarBytes ⟨x.toNat, n⟩ prov =
      some ((toLeBytes n x).map (bitVec8ToAbstractByte prov)) := by
  unfold encodeScalarBytes
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hPos)
  | succ k =>
    dsimp only [Nat.beq]
    exact congrArg some (encodeLittleEndianBytes_eq_map_toLeBytes (k + 1) x prov)

/-- Wrapping `encodeScalarBytes` / `decodeScalarBytes` round-trip for any
positive-width `ScalarVal` (wrapping `sv.bits` modulo `2 ^ (8 * sv.sizeBytes)`). -/
theorem decodeScalarBytes_encodeScalarBytes_mod (sv : ScalarVal)
    (prov : Option (Nat × Nat)) (signed : Bool) (hPos : 0 < sv.sizeBytes) :
    ∃ bs, encodeScalarBytes sv prov = some bs ∧
      bs.length = sv.sizeBytes ∧
      decodeScalarBytes bs signed =
        some (⟨HMod.hMod sv.bits (HPow.hPow (2 : Nat) (8 * sv.sizeBytes)),
               sv.sizeBytes⟩, prov) := by
  cases sv with
  | mk bits sz =>
    cases sz with
    | zero => exact False.elim (Nat.lt_irrefl 0 hPos)
    | succ k =>
      refine ⟨encodeLittleEndianBytes bits (k + 1) prov, rfl,
        encodeLittleEndianBytes_length_eq (k + 1) bits prov, ?_⟩
      unfold decodeScalarBytes
      dsimp only
      have hLen :
          Trusted.Sequence.length (encodeLittleEndianBytes bits (k + 1) prov) =
            k + 1 := encodeLittleEndianBytes_length_eq (k + 1) bits prov
      rw [hLen]
      dsimp only [Nat.beq]
      rw [decodeLittleEndianBytes_encodeLittleEndianBytes_mod (k + 1) bits prov]

/-- Exact in-range `encodeScalarBytes` / `decodeScalarBytes` round-trip. -/
theorem decodeScalarBytes_encodeScalarBytes_exact (sv : ScalarVal)
    (prov : Option (Nat × Nat)) (signed : Bool)
    (hPos : 0 < sv.sizeBytes)
    (hLt : sv.bits < HPow.hPow (2 : Nat) (8 * sv.sizeBytes)) :
    ∃ bs, encodeScalarBytes sv prov = some bs ∧
      bs.length = sv.sizeBytes ∧
      decodeScalarBytes bs signed = some (sv, prov) := by
  have ⟨bs, hEnc, hLen, hDec⟩ :=
    decodeScalarBytes_encodeScalarBytes_mod sv prov signed hPos
  rw [Nat.mod_eq_of_lt hLt] at hDec
  exact ⟨bs, hEnc, hLen, hDec⟩

/-- `decodeScalarBytes` always returns a scalar whose `sizeBytes = bs.length`
and `bits < 2 ^ (8 * bs.length)`. -/
theorem decodeScalarBytes_bounds {bs : List AbstractByte} {signed : Bool}
    {sv : ScalarVal} {prov : Option (Nat × Nat)}
    (hDec : decodeScalarBytes bs signed = some (sv, prov)) :
    sv.sizeBytes = bs.length ∧
      sv.bits < HPow.hPow (2 : Nat) (8 * sv.sizeBytes) := by
  unfold decodeScalarBytes at hDec
  dsimp only at hDec
  cases hZ : Nat.beq (length bs) 0 with
  | true => rw [hZ] at hDec; cases hDec
  | false =>
    rw [hZ] at hDec
    cases hD : decodeLittleEndianBytes bs with
    | none => rw [hD] at hDec; cases hDec
    | some pair =>
      rw [hD] at hDec
      injection hDec with hP
      injection hP with hSv _
      subst hSv
      exact ⟨rfl, decodeLittleEndianBytes_lt_two_pow hD⟩

/-- `propext`-only `FixedByteCodec (BitVec (n * 8)) n` bridging `Anneal.LeBytes`
and `Trusted.Rustc.V2026_06_01.MirSemantics.Bytes` (`0` `Quot.sound`). -/
def leBitVecCodecV2026 (n : Nat) : FixedByteCodec (BitVec (n * 8)) n :=
  FixedByteCodec.ofRoundTrip
    (fun x => encodeLittleEndianBytes x.toNat n none)
    (fun bs =>
      match Nat.beq bs.length n with
      | false => none
      | true =>
        match decodeLittleEndianBytes bs with
        | none => none
        | some (bits, _) => some (BitVec.ofNat (n * 8) bits))
    (fun x => encodeLittleEndianBytes_length_eq n x.toNat none)
    (fun x => by
      have hLen : Nat.beq (encodeLittleEndianBytes x.toNat n none).length n =
          true := by
        rw [encodeLittleEndianBytes_length_eq]
        exact nat_beq_refl n
      rw [hLen]
      dsimp only
      rw [decodeLittleEndianBytes_encodeLittleEndianBytes_mod]
      dsimp only
      have hLt : x.toNat < HPow.hPow (2 : Nat) (8 * n) := by
        rw [Nat.mul_comm 8 n]
        exact x.isLt
      rw [Nat.mod_eq_of_lt hLt]
      exact congrArg some (by
        cases x with
        | ofFin fx =>
          exact congrArg BitVec.ofFin (Fin.eq_of_val_eq (Nat.mod_eq_of_lt fx.isLt))))

theorem leBitVecCodecV2026_isInitCodec (n : Nat) :
    (leBitVecCodecV2026 n).IsInitCodec :=
  fun x => encodeLittleEndianBytes_allInit n x.toNat none

/-! ### Ergonomic `u16` (2-byte), `u32` (4-byte), and `u64` (8-byte) Round-Trips -/

/-- Closed-form `u16` (2-byte) little-endian bridge between `Anneal.LeBytes`
and `Trusted.Rustc.V2026_06_01.MirSemantics.Bytes`. -/
theorem u16_leBytes_scalar_roundtrip (x : BitVec 16)
    (prov : Option (Nat × Nat) := none) (signed : Bool := false) :
    let bs := (u16ToLeBytes x).map (bitVec8ToAbstractByte prov)
    encodeScalarBytes ⟨x.toNat, 2⟩ prov = some bs ∧
      bs.length = 2 ∧
      decodeScalarBytes bs signed = some (⟨x.toNat, 2⟩, prov) ∧
      u16FromLeBytes (u16ToLeBytes x) = x := by
  have hEnc : encodeScalarBytes ⟨x.toNat, 2⟩ prov =
      some ((u16ToLeBytes x).map (bitVec8ToAbstractByte prov)) :=
    encodeScalarBytes_eq_map_toLeBytes (n := 2) (by decide) x prov
  have hLen : ((u16ToLeBytes x).map (bitVec8ToAbstractByte prov)).length = 2 := by
    rw [list_length_map, toLeBytes_length]
  have hPos : 0 < (ScalarInt.mk x.toNat 2).sizeBytes := Nat.zero_lt_succ 1
  have hLt : (ScalarInt.mk x.toNat 2).bits <
      HPow.hPow (2 : Nat) (8 * (ScalarInt.mk x.toNat 2).sizeBytes) := x.isLt
  have ⟨bs', hEnc', _, hDec'⟩ :=
    decodeScalarBytes_encodeScalarBytes_exact ⟨x.toNat, 2⟩ prov signed hPos hLt
  rw [hEnc] at hEnc'
  injection hEnc' with hBsEq
  subst hBsEq
  exact ⟨hEnc, hLen, hDec', u16FromLeBytes_u16ToLeBytes x⟩

/-- Closed-form `u32` (4-byte) little-endian bridge between `Anneal.LeBytes`
and `Trusted.Rustc.V2026_06_01.MirSemantics.Bytes`. -/
theorem u32_leBytes_scalar_roundtrip (x : BitVec 32)
    (prov : Option (Nat × Nat) := none) (signed : Bool := false) :
    let bs := (u32ToLeBytes x).map (bitVec8ToAbstractByte prov)
    encodeScalarBytes ⟨x.toNat, 4⟩ prov = some bs ∧
      bs.length = 4 ∧
      decodeScalarBytes bs signed = some (⟨x.toNat, 4⟩, prov) ∧
      u32FromLeBytes (u32ToLeBytes x) = x := by
  have hEnc : encodeScalarBytes ⟨x.toNat, 4⟩ prov =
      some ((u32ToLeBytes x).map (bitVec8ToAbstractByte prov)) :=
    encodeScalarBytes_eq_map_toLeBytes (n := 4) (by decide) x prov
  have hLen : ((u32ToLeBytes x).map (bitVec8ToAbstractByte prov)).length = 4 := by
    rw [list_length_map, toLeBytes_length]
  have hPos : 0 < (ScalarInt.mk x.toNat 4).sizeBytes := Nat.zero_lt_succ 3
  have hLt : (ScalarInt.mk x.toNat 4).bits <
      HPow.hPow (2 : Nat) (8 * (ScalarInt.mk x.toNat 4).sizeBytes) := x.isLt
  have ⟨bs', hEnc', _, hDec'⟩ :=
    decodeScalarBytes_encodeScalarBytes_exact ⟨x.toNat, 4⟩ prov signed hPos hLt
  rw [hEnc] at hEnc'
  injection hEnc' with hBsEq
  subst hBsEq
  exact ⟨hEnc, hLen, hDec', u32FromLeBytes_u32ToLeBytes x⟩

/-- Closed-form `u64` (8-byte) little-endian bridge between `Anneal.LeBytes`
and `Trusted.Rustc.V2026_06_01.MirSemantics.Bytes`. -/
theorem u64_leBytes_scalar_roundtrip (x : BitVec 64)
    (prov : Option (Nat × Nat) := none) (signed : Bool := false) :
    let bs := (u64ToLeBytes x).map (bitVec8ToAbstractByte prov)
    encodeScalarBytes ⟨x.toNat, 8⟩ prov = some bs ∧
      bs.length = 8 ∧
      decodeScalarBytes bs signed = some (⟨x.toNat, 8⟩, prov) ∧
      u64FromLeBytes (u64ToLeBytes x) = x := by
  have hEnc : encodeScalarBytes ⟨x.toNat, 8⟩ prov =
      some ((u64ToLeBytes x).map (bitVec8ToAbstractByte prov)) :=
    encodeScalarBytes_eq_map_toLeBytes (n := 8) (by decide) x prov
  have hLen : ((u64ToLeBytes x).map (bitVec8ToAbstractByte prov)).length = 8 := by
    rw [list_length_map, toLeBytes_length]
  have hPos : 0 < (ScalarInt.mk x.toNat 8).sizeBytes := Nat.zero_lt_succ 7
  have hLt : (ScalarInt.mk x.toNat 8).bits <
      HPow.hPow (2 : Nat) (8 * (ScalarInt.mk x.toNat 8).sizeBytes) := x.isLt
  have ⟨bs', hEnc', _, hDec'⟩ :=
    decodeScalarBytes_encodeScalarBytes_exact ⟨x.toNat, 8⟩ prov signed hPos hLt
  rw [hEnc] at hEnc'
  injection hEnc' with hBsEq
  subst hBsEq
  exact ⟨hEnc, hLen, hDec', u64FromLeBytes_u64ToLeBytes x⟩

/-- `decodeScalarBytes` returns the exact same two's-complement bit pattern and
provenance regardless of `signed : Bool` (`[adv Ep2-A1]`). -/
theorem decodeScalarBytes_signed_indep (bs : List AbstractByte)
    (s₁ s₂ : Bool) :
    decodeScalarBytes bs s₁ = decodeScalarBytes bs s₂ :=
  rfl

/-- Closed-form `u16` (2-byte) big-endian bridge between `Anneal.LeBytes` and
`Trusted.Rustc.V2026_06_01.MirSemantics.Bytes` (`[adv Ep2-A1]`). -/
theorem u16_beBytes_scalar_roundtrip (x : BitVec 16)
    (prov : Option (Nat × Nat) := none) (signed : Bool := false) :
    let beBs := (toBeBytes 2 x).map (bitVec8ToAbstractByte prov)
    encodeScalarBytes ⟨x.toNat, 2⟩ prov = some beBs.reverse ∧
      beBs.length = 2 ∧
      decodeScalarBytes beBs.reverse signed = some (⟨x.toNat, 2⟩, prov) ∧
      fromBeBytes (toBeBytes 2 x) = x.toNat := by
  have hRev :
      ((toBeBytes 2 x).map (bitVec8ToAbstractByte prov)).reverse =
        (u16ToLeBytes x).map (bitVec8ToAbstractByte prov) := by
    rw [← list_map_reverse]
    unfold toBeBytes u16ToLeBytes
    rw [list_reverse_reverse]
  have hLen : ((toBeBytes 2 x).map (bitVec8ToAbstractByte prov)).length = 2 := by
    rw [list_length_map, toBeBytes_length]
  have ⟨hEnc, _, hDec, _⟩ := u16_leBytes_scalar_roundtrip x prov signed
  rw [← hRev] at hEnc hDec
  exact ⟨hEnc, hLen, hDec, fromBeBytes_toBeBytes 2 x⟩

/-- Closed-form `u32` (4-byte) big-endian bridge between `Anneal.LeBytes` and
`Trusted.Rustc.V2026_06_01.MirSemantics.Bytes` (`[adv Ep2-A1]`). -/
theorem u32_beBytes_scalar_roundtrip (x : BitVec 32)
    (prov : Option (Nat × Nat) := none) (signed : Bool := false) :
    let beBs := (toBeBytes 4 x).map (bitVec8ToAbstractByte prov)
    encodeScalarBytes ⟨x.toNat, 4⟩ prov = some beBs.reverse ∧
      beBs.length = 4 ∧
      decodeScalarBytes beBs.reverse signed = some (⟨x.toNat, 4⟩, prov) ∧
      fromBeBytes (toBeBytes 4 x) = x.toNat := by
  have hRev :
      ((toBeBytes 4 x).map (bitVec8ToAbstractByte prov)).reverse =
        (u32ToLeBytes x).map (bitVec8ToAbstractByte prov) := by
    rw [← list_map_reverse]
    unfold toBeBytes u32ToLeBytes
    rw [list_reverse_reverse]
  have hLen : ((toBeBytes 4 x).map (bitVec8ToAbstractByte prov)).length = 4 := by
    rw [list_length_map, toBeBytes_length]
  have ⟨hEnc, _, hDec, _⟩ := u32_leBytes_scalar_roundtrip x prov signed
  rw [← hRev] at hEnc hDec
  exact ⟨hEnc, hLen, hDec, fromBeBytes_toBeBytes 4 x⟩

/-- Closed-form `u64` (8-byte) big-endian bridge between `Anneal.LeBytes` and
`Trusted.Rustc.V2026_06_01.MirSemantics.Bytes` (`[adv Ep2-A1]`). -/
theorem u64_beBytes_scalar_roundtrip (x : BitVec 64)
    (prov : Option (Nat × Nat) := none) (signed : Bool := false) :
    let beBs := (toBeBytes 8 x).map (bitVec8ToAbstractByte prov)
    encodeScalarBytes ⟨x.toNat, 8⟩ prov = some beBs.reverse ∧
      beBs.length = 8 ∧
      decodeScalarBytes beBs.reverse signed = some (⟨x.toNat, 8⟩, prov) ∧
      fromBeBytes (toBeBytes 8 x) = x.toNat := by
  have hRev :
      ((toBeBytes 8 x).map (bitVec8ToAbstractByte prov)).reverse =
        (u64ToLeBytes x).map (bitVec8ToAbstractByte prov) := by
    rw [← list_map_reverse]
    unfold toBeBytes u64ToLeBytes
    rw [list_reverse_reverse]
  have hLen : ((toBeBytes 8 x).map (bitVec8ToAbstractByte prov)).length = 8 := by
    rw [list_length_map, toBeBytes_length]
  have ⟨hEnc, _, hDec, _⟩ := u64_leBytes_scalar_roundtrip x prov signed
  rw [← hRev] at hEnc hDec
  exact ⟨hEnc, hLen, hDec, fromBeBytes_toBeBytes 8 x⟩

/-- Byte-slice-to-scalar decoder theorem for any `n`-byte initialized
`AbstractByte` slice (`0 < n`), connecting `decodeScalarBytes` directly to
`Anneal.LeBytes.fromLeBytes`. -/
theorem decodeScalarBytes_from_init_slice {n : Nat} {bs : List AbstractByte}
    {raw : List (BitVec 8)} (signed : Bool := false)
    (hPos : 0 < n) (hLen : bs.length = n)
    (hRaw : abstractBytesToBitVec8s? bs = some raw) :
    ∃ prov : Option (Nat × Nat),
      decodeScalarBytes bs signed = some (⟨fromLeBytes raw, n⟩, prov) ∧
        fromLeBytes raw < HPow.hPow (2 : Nat) (n * 8) := by
  have ⟨prov, hDec⟩ := decodeLittleEndianBytes_eq_fromLeBytes hRaw
  have hRawLen : raw.length = n := (abstractBytesToBitVec8s?_length hRaw).trans hLen
  have hLt : fromLeBytes raw < HPow.hPow (2 : Nat) (n * 8) := by
    rw [← hRawLen]
    exact fromLeBytes_lt raw
  refine ⟨prov, ?_, hLt⟩
  unfold decodeScalarBytes
  dsimp only
  have hSeqLen : Trusted.Sequence.length bs = n := hLen
  rw [hSeqLen]
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hPos)
  | succ _ =>
    dsimp only [Nat.beq]
    rw [hDec]

/-- Bundled `BitValidity` marker-trait facts (`IsFromBytes ∧ IsIntoBytes`) for
`u16`, `u32`, and `u64` alongside `LeBytesBridgeV2026`. -/
theorem u16_u32_u64_bitValidity_markers (layouts : LayoutTable)
    (idx16 idx32 idx64 : LayoutIdx) :
    (IsFromBytes layouts { kind := .uint .u16, layoutIdx := idx16 } ∧
     IsIntoBytes layouts { kind := .uint .u16, layoutIdx := idx16 }) ∧
    (IsFromBytes layouts { kind := .uint .u32, layoutIdx := idx32 } ∧
     IsIntoBytes layouts { kind := .uint .u32, layoutIdx := idx32 }) ∧
    (IsFromBytes layouts { kind := .uint .u64, layoutIdx := idx64 } ∧
     IsIntoBytes layouts { kind := .uint .u64, layoutIdx := idx64 }) :=
  ⟨⟨u16_isFromBytes layouts idx16, u16_isIntoBytes layouts idx16⟩,
   ⟨u32_isFromBytes layouts idx32, u32_isIntoBytes layouts idx32⟩,
   ⟨u64_isFromBytes layouts idx64, u64_isIntoBytes layouts idx64⟩⟩

end LeBytesBridgeV2026

/-! ## Part IV: `MarkerCrateV2026` (`#4869` `MarkerCrate`) -/

namespace MarkerCrateV2026

open Anneal.MirTyEqV2026

/-- Total 0-based lookup into a `List DefPath` (`List.foldr`, zero
`._unsafe_rec`), returning `""` out of bounds. -/
def defPathAtV2026 (n : Nat) (ids : List DefPath) : DefPath :=
  ids.foldr
    (fun s ih k => match k with | 0 => s | k' + 1 => ih k')
    (fun _ => "") n

/-- Singleton list predicate (`0` wildcards on inner match). -/
def isSingletonV2026 {α : Type} (p : α → Bool) (xs : List α) : Bool :=
  match xs with
  | [] => false
  | x :: rest =>
    match rest with
    | [] => p x
    | _ :: _ => false

/-- Exhaustive 21-arm unit `RigidTy` check (`.tuple []`, zero `_sparseCasesOn`). -/
def isUnitRigidTyV2026 : RigidTy → Bool
  | .bool => false
  | .char => false
  | .int _ => false
  | .uint _ => false
  | .float _ => false
  | .str => false
  | .never => false
  | .rawPtr _ _ => false
  | .ref _ _ => false
  | .fnDef _ _ => false
  | .fnPtr _ _ _ _ => false
  | .array _ _ => false
  | .slice _ => false
  | .tuple ts =>
    match ts with
    | [] => true
    | _ :: _ => false
  | .adt _ _ => false
  | .closure _ _ => false
  | .dynamic _ => false
  | .param _ _ => false
  | .alias _ _ => false
  | .foreign _ => false
  | .other _ => false

/-- Exhaustive 5-arm `.zeroSized` check (zero `_sparseCasesOn`). -/
def isZeroSizedConstValV2026 : ConstValue → Bool
  | .zeroSized => true
  | .scalar _ => false
  | .slice _ _ => false
  | .indirect _ _ => false
  | .unevaluated _ => false

/-- Exhaustive 3-arm zero-sized unit operand check. -/
def isZeroSizedUnitOpV2026 : Operand → Bool
  | .copy _ => false
  | .move _ => false
  | .constant c =>
    isUnitRigidTyV2026 c.ty.kind && isZeroSizedConstValV2026 c.val

/-- Exhaustive 15-arm zero-sized unit rvalue check (zero `_sparseCasesOn`). -/
def isZeroSizedUnitRvalueV2026 : Rvalue → Bool
  | .use op => isZeroSizedUnitOpV2026 op
  | .repeat _ _ => false
  | .ref _ _ => false
  | .threadLocalRef _ => false
  | .rawPtr _ _ => false
  | .len _ => false
  | .cast _ _ _ => false
  | .binaryOp _ _ _ => false
  | .nullaryOp _ _ => false
  | .unaryOp _ _ => false
  | .discriminant _ => false
  | .aggregate _ _ => false
  | .shallowInitBox _ _ => false
  | .copyForDeref _ => false
  | .wrapUnsafeBinder _ _ => false

/-- Exhaustive 12-arm canonical unit-marker statement recognizer
(`_0 = const ()`, zero `_sparseCasesOn`). -/
def isCanonicalZeroArgUnitStmtKindV2026 : StatementKind → Bool
  | .assign dst rv =>
    Nat.beq dst.local_ 0 &&
      (match dst.projection with | [] => true | _ :: _ => false) &&
      isZeroSizedUnitRvalueV2026 rv
  | .setDiscriminant _ _ => false
  | .deinit _ => false
  | .storageLive _ => false
  | .storageDead _ => false
  | .retag _ _ => false
  | .placeMention _ => false
  | .intrinsic _ => false
  | .coverage => false
  | .constEvalCounter => false
  | .backwardIncompatibleDropHint _ => false
  | .nop => false

/-- Canonical unit-marker statement recognizer. -/
def isCanonicalZeroArgUnitStmtV2026 (st : Statement) : Bool :=
  isCanonicalZeroArgUnitStmtKindV2026 st.kind

/-- Exhaustive 11-arm `.return_` terminator check (zero `_sparseCasesOn`). -/
def isReturnTerminatorV2026 : TerminatorKind → Bool
  | .goto _ => false
  | .switchInt _ _ => false
  | .unwindResume => false
  | .unwindTerminate => false
  | .return_ => true
  | .unreachable => false
  | .drop _ _ _ => false
  | .call _ _ _ _ _ => false
  | .tailCall _ _ => false
  | .assert _ _ _ _ => false
  | .inlineAsm _ _ _ => false

/-- Exhaustive 3-arm `.runtimePostCleanup` phase check. -/
def isRuntimePostCleanupV2026 : MirPhaseTag → Bool
  | .runtimePostCleanup => true
  | .runtimeOptimized => false
  | .other _ => false

/-- Exhaustive 5-arm `.subject` role check. -/
def isSubjectRoleV2026 : ContractRole → Bool
  | .subject => true
  | .requires _ => false
  | .ensures _ => false
  | .externalSpec _ => false
  | .model => false

/-- Canonical unit-marker basic block recognizer: `[assign _0 = const ()]`,
terminator `.return_`, and `isCleanup = false`. -/
def isCanonicalZeroArgUnitBlockV2026 (bb : BasicBlockData) : Bool :=
  isSingletonV2026 isCanonicalZeroArgUnitStmtV2026 bb.statements &&
    isReturnTerminatorV2026 bb.terminator.kind &&
    (!bb.isCleanup)

/-- Computable canonical zero-arg `()`-returning `CapturedMir` body
recognizer. Rejects empty `expectedPath`, non-`runtimePostCleanup` phases,
nonzero `argCount`, non-singleton locals or non-unit `_0`, and any block
differing from `{ statements := [_0 = const ()], terminator := return,
isCleanup := false }`. -/
def isCanonicalZeroArgUnitBodyV2026 (body : CapturedMir)
    (expectedPath : DefPath) (expectedCanUnwind : Bool := false) : Bool :=
  isRuntimePostCleanupV2026 body.phase &&
    Nat.beq body.argCount 0 &&
    boolBeq body.fnAbi.canUnwind expectedCanUnwind &&
    (!stringBeq expectedPath "") &&
    stringBeq body.defPath expectedPath &&
    isSingletonV2026 (fun d => isUnitRigidTyV2026 d.ty.kind) body.localDecls &&
    isSingletonV2026 isCanonicalZeroArgUnitBlockV2026 body.basicBlocks

/-- Canonical unit-marker `CapturedMir` constructor for testing and
construction (`_0 = const (); return`). -/
def canonicalUnitMarkerBodyV2026 (defPath : DefPath)
    (canUnwind : Bool := false)
    (layouts : LayoutTable := emptyLayoutTable) : CapturedMir :=
  let unitTy : Ty := { kind := .tuple [], layoutIdx := 0 }
  let unitLayout : TypeLayout :=
    { size := { bytes := 0 }
      align := { bytes := 1 }
      backendRepr := .memory
      fields := .arbitrary [] []
      variants := .single 0
      isUninhabited := false }
  { defPath := defPath
    phase := .runtimePostCleanup
    role := .subject
    argCount := 0
    localDecls := [{ mutability := .mut, ty := unitTy, debugName := some "_0" }]
    basicBlocks :=
      [{ statements :=
          [{ kind :=
              .assign { local_ := 0, projection := [] }
                (.use (.constant { ty := unitTy, val := .zeroSized }))
             span := defPath }]
         terminator := { kind := .return_, span := defPath }
         isCleanup := false }]
    fnAbi :=
      { args := []
        ret := { layout := unitLayout, mode := .ignore }
        conv := .rust
        canUnwind := canUnwind }
    layouts := layouts
    allocations := [] }

theorem isCanonicalZeroArgUnitBodyV2026_canonical (defPath : DefPath)
    (canUnwind : Bool) (layouts : LayoutTable)
    (hNonEmpty : (!stringBeq defPath "") = true) :
    isCanonicalZeroArgUnitBodyV2026
      (canonicalUnitMarkerBodyV2026 defPath canUnwind layouts)
      defPath canUnwind = true := by
  unfold isCanonicalZeroArgUnitBodyV2026 canonicalUnitMarkerBodyV2026
  dsimp only [isRuntimePostCleanupV2026, isSingletonV2026, isUnitRigidTyV2026,
    isCanonicalZeroArgUnitBlockV2026, isCanonicalZeroArgUnitStmtV2026,
    isCanonicalZeroArgUnitStmtKindV2026, isZeroSizedUnitRvalueV2026,
    isZeroSizedUnitOpV2026, isZeroSizedConstValV2026, isReturnTerminatorV2026]
  rw [boolBeq_refl canUnwind, hNonEmpty, stringBeq_refl defPath]
  rfl

private theorem bool_and_split {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true :=
  ⟨band_true_left h, band_true_right h⟩

private theorem singleton_elim {α : Type} {p : α → Bool} {xs : List α}
    (h : isSingletonV2026 p xs = true) : ∃ x, xs = [x] ∧ p x = true := by
  cases xs with
  | nil => cases h
  | cons x rest =>
    cases rest with
    | cons _ _ => cases h
    | nil => exact ⟨x, rfl, h⟩

private theorem eq_zeroSized_of_check {cv : ConstValue}
    (h : isZeroSizedConstValV2026 cv = true) : cv = .zeroSized := by
  cases cv <;> first | rfl | cases h

private theorem eq_return_of_check {tk : TerminatorKind}
    (h : isReturnTerminatorV2026 tk = true) : tk = .return_ := by
  cases tk <;> first | rfl | cases h

private theorem eq_postCleanup_of_check {ph : MirPhaseTag}
    (h : isRuntimePostCleanupV2026 ph = true) : ph = .runtimePostCleanup := by
  cases ph <;> first | rfl | cases h

private theorem eq_canonical_stmt_of_check {st : Statement}
    (h : isCanonicalZeroArgUnitStmtV2026 st = true) :
    ∃ c : ConstOperand,
      st.kind = .assign { local_ := 0, projection := [] } (.use (.constant c)) ∧
      c.val = .zeroSized := by
  unfold isCanonicalZeroArgUnitStmtV2026 isCanonicalZeroArgUnitStmtKindV2026 at h
  cases hK : st.kind with
  | assign dst rv =>
    rw [hK] at h
    have ⟨hPl, hRv⟩ := bool_and_split h
    have ⟨hLoc, hProj⟩ := bool_and_split hPl
    have hLocEq : dst.local_ = 0 := Nat.eq_of_beq_eq_true hLoc
    have hProjEq : dst.projection = [] := by
      cases hP : dst.projection with
      | nil => rfl
      | cons _ _ => rw [hP] at hProj; cases hProj
    have hDstEq : dst = { local_ := 0, projection := [] } := by
      cases dst; dsimp only at hLocEq hProjEq; subst hLocEq hProjEq; rfl
    cases rv with
    | use op =>
      cases op with
      | copy _ => cases hRv
      | move _ => cases hRv
      | constant c =>
        have ⟨_, hVal⟩ := bool_and_split hRv
        exact ⟨c, hDstEq ▸ rfl, eq_zeroSized_of_check hVal⟩
    | «repeat» _ _ => cases hRv
    | ref _ _ => cases hRv
    | threadLocalRef _ => cases hRv
    | rawPtr _ _ => cases hRv
    | len _ => cases hRv
    | cast _ _ _ => cases hRv
    | binaryOp _ _ _ => cases hRv
    | nullaryOp _ _ => cases hRv
    | unaryOp _ _ => cases hRv
    | discriminant _ => cases hRv
    | aggregate _ _ => cases hRv
    | shallowInitBox _ _ => cases hRv
    | copyForDeref _ => cases hRv
    | wrapUnsafeBinder _ _ => cases hRv
  | setDiscriminant _ _ => rw [hK] at h; cases h
  | deinit _ => rw [hK] at h; cases h
  | storageLive _ => rw [hK] at h; cases h
  | storageDead _ => rw [hK] at h; cases h
  | retag _ _ => rw [hK] at h; cases h
  | placeMention _ => rw [hK] at h; cases h
  | intrinsic _ => rw [hK] at h; cases h
  | coverage => rw [hK] at h; cases h
  | constEvalCounter => rw [hK] at h; cases h
  | backwardIncompatibleDropHint _ => rw [hK] at h; cases h
  | nop => rw [hK] at h; cases h

/-- Total-correctness return judgment for a `V2026_06_01` body executing from
its initial state (with linked `callees`) to `.normal (ret, mem₀)`. -/
def ReturnsTotalV2026 (body : CapturedMir) (args : List Value)
    (callees : List CapturedMir) (ret : Value) : Prop :=
  let s₀ := initMachineStateWithCallees body args callees
  let post := mirNormalPost (fun r m => r = ret ∧ m = s₀.memory)
  (∃ bound, ExecWithinStepsV2026 body args callees post bound) ∧
    MirWpConverges body s₀ post ∧
    ¬ DivergesV2026 body s₀

/-- Memory-preserving 2-step execution witness for a zero-arg unit body on ANY
root memory whose `borrows` and `activeProtectors` are empty. -/
def ZeroArgUnitStepMemPreservingV2026 (body : CapturedMir) : Prop :=
  ∀ mem : Memory,
    mem.callStack = [] →
    mem.activeCallee = none →
    mem.borrows = [] →
    mem.activeProtectors = [] →
    ∃ s₁ : MachineState,
      v2026Step body (stateV2026 (frameV2026 0 0 [.uninit]) mem) = .step s₁ ∧
        s₁.memory = mem ∧
        v2026Step body s₁ = .done (.normal (.unit, mem))

/-- Structural + total-correctness specification of a canonical zero-arg unit
marker body at `expectedPath`. -/
def ZeroArgUnitBodyAtV2026 (body : CapturedMir) (expectedPath : DefPath)
    (expectedCanUnwind : Bool) (callees : List CapturedMir) : Prop :=
  body.defPath = expectedPath ∧
    body.phase = .runtimePostCleanup ∧
    body.argCount = 0 ∧
    body.fnAbi.canUnwind = expectedCanUnwind ∧
    ReturnsTotalV2026 body [] callees .unit ∧
    ZeroArgUnitStepMemPreservingV2026 body

/-- Specialization for `canUnwind = false` marker-trait impl bodies
(`KnownLayout`, `Immutable`, `FromBytes`, `IntoBytes`). -/
abbrev UnitMarkerAtV2026 (body : CapturedMir) (expectedPath : DefPath)
    (callees : List CapturedMir) : Prop :=
  ZeroArgUnitBodyAtV2026 body expectedPath false callees

/-- Core 2-step execution proof: any body accepted by
`isCanonicalZeroArgUnitBodyV2026` executes in exactly 2 `v2026Step` steps from
any clean root memory, preserving `mem` verbatim and returning `.unit`. -/
theorem canonical_zeroArgUnit_two_steps_v2026 {body : CapturedMir}
    {expectedPath : DefPath} {expectedCanUnwind : Bool}
    (hChk : isCanonicalZeroArgUnitBodyV2026 body expectedPath
      expectedCanUnwind = true) :
    body.defPath = expectedPath ∧
      body.phase = .runtimePostCleanup ∧
      body.argCount = 0 ∧
      body.fnAbi.canUnwind = expectedCanUnwind ∧
      (∃ d₀, body.localDecls = [d₀]) ∧
      ZeroArgUnitStepMemPreservingV2026 body := by
  unfold isCanonicalZeroArgUnitBodyV2026 at hChk
  have ⟨h1, hBBs⟩ := bool_and_split hChk
  have ⟨h2, hLocs⟩ := bool_and_split h1
  have ⟨h3, hPath⟩ := bool_and_split h2
  have ⟨h4, _⟩ := bool_and_split h3
  have ⟨h5, hUnw⟩ := bool_and_split h4
  have ⟨hPh, hArgc⟩ := bool_and_split h5
  have hPhEq : body.phase = .runtimePostCleanup := eq_postCleanup_of_check hPh
  have hArgcEq : body.argCount = 0 := Nat.eq_of_beq_eq_true hArgc
  have hUnwEq : body.fnAbi.canUnwind = expectedCanUnwind := boolBeq_sound hUnw
  have hPathEq : body.defPath = expectedPath := stringBeq_sound hPath
  have ⟨d₀, hLocsEq, _⟩ := singleton_elim hLocs
  have ⟨bb₀, hBBsEq, hBBChk⟩ := singleton_elim hBBs
  unfold isCanonicalZeroArgUnitBlockV2026 at hBBChk
  have ⟨hStTerm, _⟩ := bool_and_split hBBChk
  have ⟨hSts, hTerm⟩ := bool_and_split hStTerm
  have ⟨st₀, hStsEq, hStChk⟩ := singleton_elim hSts
  have ⟨c, hStKind, hCVal⟩ := eq_canonical_stmt_of_check hStChk
  have hTermEq : bb₀.terminator.kind = .return_ := eq_return_of_check hTerm
  refine ⟨hPathEq, hPhEq, hArgcEq, hUnwEq, ⟨d₀, hLocsEq⟩, ?_⟩
  intro mem hStk hAct hBor hProt
  let s₀ := stateV2026 (frameV2026 0 0 [.uninit]) mem
  let s₁ := stateV2026 (frameV2026 0 1 [.init .unit]) mem
  have hCur0 : activeBodyV2026 body s₀ = body := by
    change mem.activeCallee.getD body = body
    rw [hAct]; rfl
  have hCur1 : activeBodyV2026 body s₁ = body := hCur0
  have hSup : isSupportedPhaseV2026 body.phase = true := by rw [hPhEq]; rfl
  have hBB0 : get? body.basicBlocks 0 = some bb₀ := by rw [hBBsEq]; rfl
  have hStmt0 : get? bb₀.statements 0 = some st₀ := by rw [hStsEq]; rfl
  have hStmt1 : get? bb₀.statements 1 = none := by rw [hStsEq]; rfl
  have hEnd1 : Nat.beq 1 (length bb₀.statements) = true := by rw [hStsEq]; rfl
  have hRv : evalRvalue [.uninit] (.use (.constant c)) mem body.localDecls
      body.layouts = .ok .unit [.uninit] mem := by
    change (match evalOperand [.uninit] (.constant c) mem.borrows mem.globals
        body.layouts mem.callerLocals body.localDecls mem.callStack with
      | .ok v l' => RvalueEvalResult.ok v l' mem
      | .ub => RvalueEvalResult.ub
      | .unsupported => RvalueEvalResult.unsupported) = _
    unfold evalOperand
    dsimp only
    rw [hCVal]
    rfl
  have hStep0 : v2026Step body s₀ = .step s₁ := by
    have h := v2026Step_assign_local (rootBody := body) (curBody := body)
      (bb := bb₀) (s := s₀) (stmt := st₀) (lid := 0)
      (rv := .use (.constant c)) (val := .unit) (slot := .uninit)
      (locals₁ := [.uninit]) (locals₂ := [.init .unit]) (mem₁ := mem)
      hCur0 hSup hBB0 hStmt0 hStKind hRv rfl (fun h => by cases h) rfl
      (by rw [hBor]; rfl)
    have hBorEq :
        invalidateConflictingBorrows mem.borrows 0 .none (length mem.callStack) =
          mem.borrows := by
      rw [hBor]; rfl
    have hMemEq :
        ({ mem with
            borrows :=
              invalidateConflictingBorrows mem.borrows 0 .none
                (length mem.callStack) } : Memory) = mem := by
      rw [hBorEq]
    dsimp only [s₁, advanceStmt] at h ⊢
    rw [hMemEq] at h
    exact h
  have hStep1 : v2026Step body s₁ = .done (.normal (.unit, mem)) := by
    have h := v2026Step_return_ok (rootBody := body) (curBody := body)
      (bb := bb₀) (s := s₁) (retVal := .unit)
      hCur1 hSup hBB0 hStmt1 hEnd1 hTermEq hStk rfl
      (by dsimp only [s₁]; rw [hBor, hProt]; rfl) rfl
    have hBorEq :
        disableFrameBorrows mem.borrows 0 (length [LocalSlot.init Value.unit]) =
          mem.borrows := by
      rw [hBor]; rfl
    have hMemEq :
        ({ mem with
            borrows :=
              disableFrameBorrows mem.borrows 0
                (length [LocalSlot.init Value.unit]) } : Memory) = mem := by
      rw [hBorEq]
    dsimp only [s₁, frameV2026, stateV2026] at h ⊢
    rw [hMemEq] at h
    exact h
  exact ⟨s₁, hStep0, rfl, hStep1⟩

/-- `[adv Ep2-B1]` Public structural inversion of
`isCanonicalZeroArgUnitBodyV2026` (single unit local, single block
`[_0 = const ()]; return`, `runtimePostCleanup` phase). -/
theorem canonicalZeroArgUnit_shape_v2026 {body : CapturedMir}
    {expectedPath : DefPath} {expectedCanUnwind : Bool}
    (hChk : isCanonicalZeroArgUnitBodyV2026 body expectedPath
      expectedCanUnwind = true) :
    ∃ (d₀ : LocalDecl) (bb₀ : BasicBlockData) (st₀ : Statement)
      (c : ConstOperand),
      body.localDecls = [d₀] ∧ body.basicBlocks = [bb₀] ∧
      bb₀.statements = [st₀] ∧
      st₀.kind =
        .assign { local_ := 0, projection := [] } (.use (.constant c)) ∧
      c.val = .zeroSized ∧ bb₀.terminator.kind = .return_ ∧
      body.phase = .runtimePostCleanup := by
  unfold isCanonicalZeroArgUnitBodyV2026 at hChk
  have ⟨h1, hBBs⟩ := bool_and_split hChk
  have ⟨h2, hLocs⟩ := bool_and_split h1
  have ⟨h3, _⟩ := bool_and_split h2
  have ⟨h4, _⟩ := bool_and_split h3
  have ⟨h5, _⟩ := bool_and_split h4
  have ⟨hPh, _⟩ := bool_and_split h5
  have ⟨d₀, hLocsEq, _⟩ := singleton_elim hLocs
  have ⟨bb₀, hBBsEq, hBBChk⟩ := singleton_elim hBBs
  unfold isCanonicalZeroArgUnitBlockV2026 at hBBChk
  have ⟨hStTerm, _⟩ := bool_and_split hBBChk
  have ⟨hSts, hTerm⟩ := bool_and_split hStTerm
  have ⟨st₀, hStsEq, hStChk⟩ := singleton_elim hSts
  have ⟨c, hStKind, hCVal⟩ := eq_canonical_stmt_of_check hStChk
  exact ⟨d₀, bb₀, st₀, c, hLocsEq, hBBsEq, hStsEq, hStKind, hCVal,
    eq_return_of_check hTerm, eq_postCleanup_of_check hPh⟩

/-- `[adv Ep2-A1]` Stack- and borrow-generic first step of a canonical zero-arg
unit body: from locals `[.uninit]` at `bb0[0]` above ANY call stack and ANY
active borrows/protectors targeting OTHER frame depths
(`BorrowsDisjointFromDepthV2026 (length mem.callStack) mem.borrows`), `_0 := ()`
executes in one step leaving `mem` verbatim (preserving every live protected
caller borrow). -/
theorem canonical_zeroArgUnit_assign_step_with_borrows_v2026
    {rootBody body : CapturedMir} {expectedPath : DefPath}
    {expectedCanUnwind : Bool}
    (hChk : isCanonicalZeroArgUnitBodyV2026 body expectedPath
      expectedCanUnwind = true)
    (mem : Memory) (hCur : mem.activeCallee.getD rootBody = body)
    (hBor : BorrowsDisjointFromDepthV2026 (length mem.callStack) mem.borrows) :
    v2026Step rootBody (stateV2026 (frameV2026 0 0 [.uninit]) mem) =
      .step (stateV2026 (frameV2026 0 1 [.init .unit]) mem) := by
  obtain ⟨_, bb₀, st₀, c, _, hBBsEq, hStsEq, hStKind, hCVal, _, hPhEq⟩ :=
    canonicalZeroArgUnit_shape_v2026 hChk
  have hSup : isSupportedPhaseV2026 body.phase = true := by rw [hPhEq]; rfl
  have hBB0 : get? body.basicBlocks 0 = some bb₀ := by rw [hBBsEq]; rfl
  have hStmt0 : get? bb₀.statements 0 = some st₀ := by rw [hStsEq]; rfl
  have hRv : evalRvalue [.uninit] (.use (.constant c)) mem body.localDecls
      body.layouts = .ok .unit [.uninit] mem := by
    change (match evalOperand [.uninit] (.constant c) mem.borrows mem.globals
        body.layouts mem.callerLocals body.localDecls mem.callStack with
      | .ok v l' => RvalueEvalResult.ok v l' mem
      | .ub => RvalueEvalResult.ub
      | .unsupported => RvalueEvalResult.unsupported) = _
    unfold evalOperand
    dsimp only
    rw [hCVal]
    rfl
  have h := v2026Step_assign_local (rootBody := rootBody) (curBody := body)
    (bb := bb₀) (s := stateV2026 (frameV2026 0 0 [.uninit]) mem) (stmt := st₀)
    (lid := 0) (rv := .use (.constant c)) (val := .unit) (slot := .uninit)
    (locals₁ := [.uninit]) (locals₂ := [.init .unit]) (mem₁ := mem)
    hCur hSup hBB0 hStmt0 hStKind hRv rfl (fun h => by cases h) rfl
    (hasProtectedWriteConflict_eq_false_of_disjointDepth hBor)
  have hBorEq :
      invalidateConflictingBorrows mem.borrows 0 .none (length mem.callStack) =
        mem.borrows :=
    invalidateConflictingBorrows_eq_of_disjointDepth hBor
  have hMemEq :
      ({ mem with
          borrows :=
            invalidateConflictingBorrows mem.borrows 0 .none
              (length mem.callStack) } : Memory) = mem := by
    rw [hBorEq]
  dsimp only [advanceStmt] at h ⊢
  rw [hMemEq] at h
  exact h

/-- `[adv Ep2-B1]` Stack-generic first step of a canonical zero-arg unit body:
from locals `[.uninit]` at `bb0[0]` above ANY call stack (root frame OR a
nested callee frame under arbitrary saved callers) on borrow-free memory,
`_0 := ()` is assigned in one step leaving memory verbatim. -/
theorem canonical_zeroArgUnit_assign_step_v2026 {rootBody body : CapturedMir}
    {expectedPath : DefPath} {expectedCanUnwind : Bool}
    (hChk : isCanonicalZeroArgUnitBodyV2026 body expectedPath
      expectedCanUnwind = true)
    (mem : Memory) (hCur : mem.activeCallee.getD rootBody = body)
    (hBor : mem.borrows = []) :
    v2026Step rootBody (stateV2026 (frameV2026 0 0 [.uninit]) mem) =
      .step (stateV2026 (frameV2026 0 1 [.init .unit]) mem) :=
  canonical_zeroArgUnit_assign_step_with_borrows_v2026 hChk mem hCur
    (fun _ h => by rw [hBor] at h; cases h)

/-- Single-body total discharge (`ExecWithinStepsV2026`, `MirWpConverges`,
`ZeroArgUnitBodyAtV2026`) strictly within `[propext]`. -/
theorem marker_safe_and_at_v2026 {body : CapturedMir}
    {expectedPath : DefPath} {expectedCanUnwind : Bool}
    (callees : List CapturedMir)
    (hChk : isCanonicalZeroArgUnitBodyV2026 body expectedPath
      expectedCanUnwind = true) :
    ExecWithinStepsV2026 body [] callees
        (mirNormalPost (fun r m =>
          r = .unit ∧ m = (initMachineStateWithCallees body [] callees).memory))
        2 ∧
      ZeroArgUnitBodyAtV2026 body expectedPath expectedCanUnwind callees := by
  have ⟨hPath, hPh, hArgc, hUnw, ⟨d₀, hLocs⟩, hMemPres⟩ :=
    canonical_zeroArgUnit_two_steps_v2026 hChk
  let s₀ := initMachineStateWithCallees body [] callees
  have hS0Eq : s₀ = stateV2026 (frameV2026 0 0 [.uninit]) s₀.memory := by
    dsimp only [s₀]
    rw [initMachineStateWithCallees_eq_stateV2026, hLocs]
    rfl
  have hStk : s₀.memory.callStack = [] := by
    dsimp only [s₀]; rw [initMachineStateWithCallees_eq_stateV2026]
  have hAct : s₀.memory.activeCallee = none := by
    dsimp only [s₀]; rw [initMachineStateWithCallees_eq_stateV2026]
  have hBor : s₀.memory.borrows = [] := by
    dsimp only [s₀]; rw [initMachineStateWithCallees_eq_stateV2026]
  have hProt : s₀.memory.activeProtectors = [] := by
    dsimp only [s₀]; rw [initMachineStateWithCallees_eq_stateV2026]
  have ⟨s₁, hStep0, _, hStep1⟩ := hMemPres s₀.memory hStk hAct hBor hProt
  have hExec :
      ExecWithinStepsV2026 body [] callees
        (mirNormalPost (fun r m => r = .unit ∧ m = s₀.memory)) 2 := by
    unfold ExecWithinStepsV2026
    change ReachesDoneWithinV2026 body _ 2 s₀
    rw [hS0Eq]
    exact reachesDoneWithinV2026_of_step hStep0
      (reachesDoneWithinV2026_of_done hStep1 ⟨rfl, rfl⟩)
  exact ⟨hExec, hPath, hPh, hArgc, hUnw,
    ⟨⟨2, hExec⟩, mirWpConverges_of_reachesDoneWithinV2026 hExec,
     not_divergesV2026_of_execWithinStepsV2026 hExec⟩,
    hMemPres⟩

/-- Single-body `VerificationResult` discharge for a zero-arg `()`-returning
`Claim` (allow-listed for `Quot.sound` inherited from
`verifyMirNoPanic_of_execWithinStepsV2026`). -/
theorem unit0_safe_verified_v2026 (c : Claim) {expectedPath : DefPath}
    {expectedCanUnwind : Bool}
    (hChk : isCanonicalZeroArgUnitBodyV2026 c.body expectedPath
      expectedCanUnwind = true)
    (hPre : ∀ args, c.pre args → args = [] ∧ c.post [] .unit) :
    VerificationResult c := by
  refine verifyMirNoPanic_of_execWithinStepsV2026 c (fun args hArgs => ?_)
  have ⟨hNil, hPost⟩ := hPre args hArgs
  subst hNil
  have hExec := (marker_safe_and_at_v2026 c.callees hChk).1
  refine ⟨2, ExecWithinStepsV2026.weaken ?_ hExec⟩
  intro out hOut
  cases out with
  | normal p =>
    cases p with
    | mk r m =>
      rcases hOut with ⟨hR, _⟩
      subst hR
      exact hPost
  | panic => exact False.elim hOut
  | abort => exact False.elim hOut

/-- Reflective batch checker for a list of zero-arg canonical unit bodies
against expected `(DefPath × Bool)` specifications (`List.foldr`, zero
`._unsafe_rec`). -/
def allCanonicalZeroArgBodiesV2026 (bodies : List CapturedMir)
    (expected : List (DefPath × Bool)) : Bool :=
  bodies.foldr
    (fun b ih specs =>
      match specs with
      | [] => false
      | (path, canUnw) :: rest =>
        isCanonicalZeroArgUnitBodyV2026 b path canUnw && ih rest)
    (fun specs =>
      match specs with
      | [] => true
      | _ :: _ => false)
    expected

/-- Reflective batch checker for a list of `canUnwind = false` marker-trait
impl bodies (`KnownLayout`, `Immutable`, `FromBytes`, `IntoBytes`, etc.). -/
abbrev allCanonicalUnitMarkersV2026 (bodies : List CapturedMir)
    (identities : List DefPath) : Bool :=
  allCanonicalZeroArgBodiesV2026 bodies (identities.map (fun s => (s, false)))

theorem allCanonicalZeroArgBodiesV2026_append :
    ∀ {bs₁ bs₂ : List CapturedMir} {es₁ es₂ : List (DefPath × Bool)},
      allCanonicalZeroArgBodiesV2026 bs₁ es₁ = true →
      allCanonicalZeroArgBodiesV2026 bs₂ es₂ = true →
      allCanonicalZeroArgBodiesV2026 (bs₁ ++ bs₂) (es₁ ++ es₂) = true
  | [], _, [], _, _, h2 => h2
  | [], _, _ :: _, _, h1, _ => by cases h1
  | _ :: _, _, [], _, h1, _ => by cases h1
  | b :: bs₁, bs₂, (p, u) :: es₁, es₂, h1, h2 => by
    have ⟨hb, hRest⟩ := bool_and_split h1
    change (isCanonicalZeroArgUnitBodyV2026 b p u &&
      allCanonicalZeroArgBodiesV2026 (bs₁ ++ bs₂) (es₁ ++ es₂)) = true
    rw [hb, allCanonicalZeroArgBodiesV2026_append hRest h2]
    rfl

theorem length_eq_of_allCanonicalZeroArgBodiesV2026 :
    ∀ {bs : List CapturedMir} {es : List (DefPath × Bool)},
      allCanonicalZeroArgBodiesV2026 bs es = true → bs.length = es.length
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: bs, (_, _) :: es, h =>
    congrArg Nat.succ
      (length_eq_of_allCanonicalZeroArgBodiesV2026 (bool_and_split h).2)

private theorem get?_pair_of_allCanonicalZeroArgBodiesV2026 :
    ∀ {bs : List CapturedMir} {es : List (DefPath × Bool)} {k : Nat}
      {b : CapturedMir},
      allCanonicalZeroArgBodiesV2026 bs es = true →
      get? bs k = some b →
      ∃ e : DefPath × Bool, get? es k = some e ∧
        isCanonicalZeroArgUnitBodyV2026 b e.1 e.2 = true
  | [], _, _, _, _, hGet => by cases hGet
  | _ :: _, [], _, _, hAll, _ => by cases hAll
  | _ :: _, (p, u) :: _, 0, _, hAll, hGet => by
    injection hGet with hEq
    subst hEq
    exact ⟨(p, u), rfl, (bool_and_split hAll).1⟩
  | _ :: bs, (_, _) :: es, k + 1, _, hAll, hGet =>
    get?_pair_of_allCanonicalZeroArgBodiesV2026 (bs := bs) (es := es) (k := k)
      (bool_and_split hAll).2 hGet

private theorem get?_body_of_allCanonicalZeroArgBodiesV2026 :
    ∀ {bs : List CapturedMir} {es : List (DefPath × Bool)} {k : Nat}
      {e : DefPath × Bool},
      allCanonicalZeroArgBodiesV2026 bs es = true →
      get? es k = some e →
      ∃ b : CapturedMir, get? bs k = some b ∧
        isCanonicalZeroArgUnitBodyV2026 b e.1 e.2 = true
  | _, [], _, _, _, hGet => by cases hGet
  | [], _ :: _, _, _, hAll, _ => by cases hAll
  | b₀ :: _, (_, _) :: _, 0, _, hAll, hGet => by
    injection hGet with hEq
    subst hEq
    exact ⟨b₀, rfl, (bool_and_split hAll).1⟩
  | _ :: bs, (_, _) :: es, k + 1, _, hAll, hGet =>
    get?_body_of_allCanonicalZeroArgBodiesV2026 (bs := bs) (es := es) (k := k)
      (bool_and_split hAll).2 hGet

private theorem get?_map_pair_false :
    ∀ {xs : List DefPath} {k : Nat} {x : DefPath},
      get? xs k = some x →
      get? (xs.map (fun s => (s, false))) k = some (x, false)
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by injection h with hEq; subst hEq; rfl
  | _ :: rest, k + 1, _, h => get?_map_pair_false (xs := rest) (k := k) h

/-- Reflective batch discharge: every body in `bodies` satisfying
`allCanonicalZeroArgBodiesV2026 bodies es = true` executes safely in 2 steps
and satisfies `ZeroArgUnitBodyAtV2026` (`⊆ [propext]`). -/
theorem allBodies_exec_and_at_of_allCanonicalZeroArgBodiesV2026
    {bodies : List CapturedMir} {es : List (DefPath × Bool)}
    (callees : List CapturedMir)
    (hAll : allCanonicalZeroArgBodiesV2026 bodies es = true) :
    ∀ (k : Nat) (e : DefPath × Bool), get? es k = some e →
      ∃ b : CapturedMir, get? bodies k = some b ∧
        ExecWithinStepsV2026 b [] callees
          (mirNormalPost (fun r m =>
            r = .unit ∧ m = (initMachineStateWithCallees b [] callees).memory))
          2 ∧
        ZeroArgUnitBodyAtV2026 b e.1 e.2 callees := by
  intro k e hGet
  have ⟨b, hBody, hChk⟩ := get?_body_of_allCanonicalZeroArgBodiesV2026 hAll hGet
  have ⟨hExec, hAt⟩ := marker_safe_and_at_v2026 callees hChk
  exact ⟨b, hBody, hExec, hAt⟩

/-- Reflective batch discharge for `allCanonicalUnitMarkersV2026` (`⊆ [propext]`):
every marker trait impl in `bodies` satisfies `ExecWithinStepsV2026`,
`MirWpConverges`, and `UnitMarkerAtV2026`. -/
theorem unitMarkers_of_allCanonicalUnitMarkersV2026
    {bodies : List CapturedMir} {ids : List DefPath}
    (callees : List CapturedMir)
    (hAll : allCanonicalUnitMarkersV2026 bodies ids = true) :
    ∀ (k : Nat) (id : DefPath), get? ids k = some id →
      ∃ b : CapturedMir, get? bodies k = some b ∧
        ExecWithinStepsV2026 b [] callees
          (mirNormalPost (fun r m =>
            r = .unit ∧ m = (initMachineStateWithCallees b [] callees).memory))
          2 ∧
        UnitMarkerAtV2026 b id callees := by
  intro k id hGet
  exact allBodies_exec_and_at_of_allCanonicalZeroArgBodiesV2026 callees hAll k
    (id, false) (get?_map_pair_false hGet)

/-- Reflective batch `VerificationResult` discharge for every body in a list
accepted by `allCanonicalUnitMarkersV2026` (allow-listed for `Quot.sound`). -/
theorem verified_of_allCanonicalUnitMarkersV2026
    {bodies : List CapturedMir} {ids : List DefPath}
    (callees : List CapturedMir)
    (hAll : allCanonicalUnitMarkersV2026 bodies ids = true) :
    ∀ (k : Nat) (b : CapturedMir), get? bodies k = some b →
      VerificationResult
        { body := b
          callees := callees
          pre := fun args => args = []
          post := fun _ ret => ret = .unit } := by
  intro k b hGet
  have ⟨e, _, hChk⟩ := get?_pair_of_allCanonicalZeroArgBodiesV2026 hAll hGet
  exact unit0_safe_verified_v2026 _ hChk (fun args hEq => ⟨hEq, rfl⟩)

end MarkerCrateV2026

end Anneal.MirWp
