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
import Init.Data.UInt.BasicAux
import Trusted
import Anneal.Firewall
import Anneal.InitLemmas
import Anneal.Framework.StepWp
import Anneal.ConjunctiveWp.WlpV2026
import Anneal.StepBound.StepBoundV2026
import Anneal.Generic.MemFrameExtV2026
import Anneal.MirWp.ReturnMemAndLeBytesV2026

/-!
# Opaque Step Shielding, Global-Allocation Framing, & Determinism over
`V2026_06_01` (`Anneal.MirWp.StepShieldV2026`)

Extends `Anneal.MirWp.ReturnMemAndLeBytesV2026` directly over unmodified
`Trusted.Rustc.V2026_06_01.MirSemantics` (`stepMirFn`, `v2026Step`, `evalStmt`,
`evalTerminator`, `lookupGlobalAlloc`, `disableFrameBorrows`):

1. **Opaque Goal & Step Shielding (`HoldGoalV2026`, `StepGoalShieldV2026`,
   `RootReturnMemV2026`, `ReturnMemGoalV2026`):** Kernel-opaque goal wrappers
   isolating `rw`/`simp` traversals from large symbolic `Memory` and
   `CapturedMir` terms, and full 14-field `Memory` return-framing packaging
   over root and callee-to-caller `TerminatorKind.return_` transitions.
2. **Global-Allocation Prefix-Skip, Byte-Write, & Callee-Live Filtering:**
   Head/skip lemmas for `lookupGlobalAlloc` and `replaceGlobalAlloc`, total
   computable `allocIdsOfGlobals` and `natNotElemV2026`, global byte-write
   allocation-id and `FramedMemV2026` preservation, fresh-id append bounds,
   and `calleeLiveGlobalAllocsV2026` append/cons reduction laws.
3. **Single-Frame Stepping & Deterministic Outcome Uniqueness:**
   Explicit-state single-frame (`callStack = []`, `activeCallee = none`)
   statement/terminator wrappers, `StepShieldV2026` congruence/introduction
   combinators, `v2026Step_deterministic`,
   `reachesDoneWithinV2026_outcome_unique`, `runsV2026_outcome_unique`,
   `no_fault_of_runsV2026`, and bridges into `ExecWithinStepsV2026`,
   `ExecStatefulWithinStepsV2026`, `MirWpConverges`, `VerificationResult`,
   and `StatefulVerificationResult`.

Every definition is computable with zero `._unsafe_rec` and zero
`_sparseCasesOn`. Every core theorem depends on at most `[propext]`; only the
two thin `verify*MirNoPanic_of_stepGoalShield` bridges inherit `Quot.sound`
from `Anneal.StepBound.verify*MirNoPanic_of_execWithinStepsV2026`.
-/

namespace Anneal.MirWp

open Trusted.Effect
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
open Anneal.Generic

/-! ## Part I: Opaque Goal & Step Shielding -/

/-- Kernel-opaque 1-field goal shield blocking head delta-unfolding of `P`
during tactic rewrites and simplification. -/
structure HoldGoalV2026 (P : Prop) : Prop where
  /-- Extract the shielded proposition `P`. -/
  val : P

theorem HoldGoalV2026.intro {P : Prop} (h : P) : HoldGoalV2026 P :=
  ⟨h⟩

theorem HoldGoalV2026.elim {P : Prop} (h : HoldGoalV2026 P) : P :=
  h.val

theorem HoldGoalV2026.map {P Q : Prop} (f : P → Q) (h : HoldGoalV2026 P) :
    HoldGoalV2026 Q :=
  ⟨f h.val⟩

theorem HoldGoalV2026.and_intro {P Q : Prop}
    (hp : HoldGoalV2026 P) (hq : HoldGoalV2026 Q) :
    HoldGoalV2026 (P ∧ Q) :=
  ⟨⟨hp.val, hq.val⟩⟩

theorem HoldGoalV2026.and_elim_left {P Q : Prop}
    (h : HoldGoalV2026 (P ∧ Q)) : HoldGoalV2026 P :=
  ⟨h.val.1⟩

theorem HoldGoalV2026.and_elim_right {P Q : Prop}
    (h : HoldGoalV2026 (P ∧ Q)) : HoldGoalV2026 Q :=
  ⟨h.val.2⟩

theorem HoldGoalV2026.map2 {P Q R : Prop} (f : P → Q → R)
    (hp : HoldGoalV2026 P) (hq : HoldGoalV2026 Q) : HoldGoalV2026 R :=
  ⟨f hp.val hq.val⟩

theorem HoldGoalV2026.toFirewall (tag : Nat) {P : Prop}
    (h : HoldGoalV2026 P) : Firewall tag P :=
  wrap tag h.val

theorem HoldGoalV2026.ofFirewall {tag : Nat} {P : Prop}
    (h : Firewall tag P) : HoldGoalV2026 P :=
  ⟨unwrap h⟩

/-- Opaque step-goal shield isolating `RunsV2026 body post s` behind
`Firewall 1` + `@[irreducible]` so `rw`/`simp` never traverses large symbolic
`Memory` or `CapturedMir` terms. -/
def StepGoalShieldV2026 (body : CapturedMir) (post : MirOutcome → Prop)
    (s : MachineState) : Prop :=
  Firewall 1 (RunsV2026 body post s)

theorem StepGoalShieldV2026.seal {body : CapturedMir}
    {post : MirOutcome → Prop} {s : MachineState}
    (h : RunsV2026 body post s) : StepGoalShieldV2026 body post s :=
  wrap 1 h

theorem StepGoalShieldV2026.unseal {body : CapturedMir}
    {post : MirOutcome → Prop} {s : MachineState}
    (h : StepGoalShieldV2026 body post s) : RunsV2026 body post s :=
  unwrap h

theorem StepGoalShieldV2026.of_hold {body : CapturedMir}
    {post : MirOutcome → Prop} {s : MachineState}
    (h : HoldGoalV2026 (RunsV2026 body post s)) :
    StepGoalShieldV2026 body post s :=
  wrap 1 h.val

theorem StepGoalShieldV2026.to_hold {body : CapturedMir}
    {post : MirOutcome → Prop} {s : MachineState}
    (h : StepGoalShieldV2026 body post s) :
    HoldGoalV2026 (RunsV2026 body post s) :=
  ⟨unwrap h⟩

theorem StepGoalShieldV2026.step {body : CapturedMir}
    {post : MirOutcome → Prop} {s s' : MachineState}
    (hStep : StepShieldV2026 body s (.step s'))
    (hRest : StepGoalShieldV2026 body post s') :
    StepGoalShieldV2026 body post s :=
  wrap 1 (runsV2026_of_shield_step hStep (unwrap hRest))

theorem StepGoalShieldV2026.step_raw {body : CapturedMir}
    {post : MirOutcome → Prop} {s s' : MachineState}
    (hStep : v2026Step body s = .step s')
    (hRest : StepGoalShieldV2026 body post s') :
    StepGoalShieldV2026 body post s :=
  wrap 1 (runsV2026_step hStep (unwrap hRest))

theorem StepGoalShieldV2026.done {body : CapturedMir}
    {post : MirOutcome → Prop} {s : MachineState} {out : MirOutcome}
    (hDone : StepShieldV2026 body s (.done out)) (hPost : post out) :
    StepGoalShieldV2026 body post s :=
  wrap 1 (runsV2026_of_shield_done hDone hPost)

theorem StepGoalShieldV2026.done_raw {body : CapturedMir}
    {post : MirOutcome → Prop} {s : MachineState} {out : MirOutcome}
    (hDone : v2026Step body s = .done out) (hPost : post out) :
    StepGoalShieldV2026 body post s :=
  wrap 1 (runsV2026_done hDone hPost)

theorem StepGoalShieldV2026.of_runsTo {body : CapturedMir}
    {post : MirOutcome → Prop} {s s' : MachineState}
    (hPre : RunsToV2026 body s s')
    (hRest : StepGoalShieldV2026 body post s') :
    StepGoalShieldV2026 body post s :=
  wrap 1 (RunsToV2026.runsV2026 hPre (unwrap hRest))

theorem StepGoalShieldV2026.mono {body : CapturedMir}
    {post₁ post₂ : MirOutcome → Prop}
    (hImp : ∀ out, post₁ out → post₂ out) {s : MachineState}
    (h : StepGoalShieldV2026 body post₁ s) :
    StepGoalShieldV2026 body post₂ s :=
  wrap 1 (runsV2026_mono hImp (unwrap h))

theorem StepGoalShieldV2026.congr_state {body : CapturedMir}
    {post : MirOutcome → Prop} {s₁ s₂ : MachineState}
    (hEq : s₁ = s₂) (h : StepGoalShieldV2026 body post s₁) :
    StepGoalShieldV2026 body post s₂ :=
  hEq ▸ h

attribute [irreducible] StepGoalShieldV2026

/-! ## Part II: Full 14-Field `ReturnMemGoalV2026` Packaging -/

/-- `disableFrameBorrows` disables a matching current-frame borrow entry
verbatim (`perm := .disabled, allocDead := true`), preserving its tag position
for `lookupBorrow`. -/
theorem lookupBorrow_disableFrameBorrows_frame_local
    {depth nLocals tag : Nat} {e : BorrowEntry} :
    ∀ {bs : List BorrowEntry},
      lookupBorrow bs tag = some e →
      e.targetFrameDepth = depth →
      e.targetLocal < nLocals →
      lookupBorrow (disableFrameBorrows bs depth nLocals) tag =
        some { e with perm := .disabled, allocDead := true }
  | [], h, _, _ => by cases h
  | entry :: rest, h, hDepthEq, hLocLt => by
    unfold lookupBorrow at h
    unfold disableFrameBorrows
    cases hTag : Nat.beq entry.tag tag with
    | true =>
      rw [hTag] at h
      injection h with hE
      subst hE
      have hDTrue : Nat.beq entry.targetFrameDepth depth = true := by
        rw [hDepthEq]
        exact nat_beq_refl depth
      have hLTrue : Nat.blt entry.targetLocal nLocals = true :=
        (nat_blt_iff entry.targetLocal nLocals).mpr hLocLt
      rw [hDTrue, hLTrue]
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
        exact lookupBorrow_disableFrameBorrows_frame_local h hDepthEq hLocLt
      | false =>
        dsimp only
        unfold lookupBorrow
        rw [hTag]
        exact lookupBorrow_disableFrameBorrows_frame_local h hDepthEq hLocLt

/-- `disableFrameBorrows` never forges a borrow: a tag unresolved in `bs`
stays unresolved after the returning frame's borrows are disabled. -/
theorem lookupBorrow_disableFrameBorrows_none {depth nLocals tag : Nat} :
    ∀ {bs : List BorrowEntry},
      lookupBorrow bs tag = none →
      lookupBorrow (disableFrameBorrows bs depth nLocals) tag = none
  | [], _ => rfl
  | entry :: rest, h => by
    unfold lookupBorrow at h
    unfold disableFrameBorrows
    cases hTag : Nat.beq entry.tag tag with
    | true => rw [hTag] at h; cases h
    | false =>
      rw [hTag] at h
      cases Bool.and (Nat.beq entry.targetFrameDepth depth)
          (Nat.blt entry.targetLocal nLocals) with
      | true =>
        dsimp only
        unfold lookupBorrow
        rw [hTag]
        exact lookupBorrow_disableFrameBorrows_none h
      | false =>
        dsimp only
        unfold lookupBorrow
        rw [hTag]
        exact lookupBorrow_disableFrameBorrows_none h

/-- Complete root-frame return-memory contract governing ALL 14 fields of
`V2026_06_01` `Memory`: `globals`, `nextAllocId`, `nextTag`, `nextProtector`,
`callees`, `traitImpls`, `fnPtrs`, `callerLocals`, `exposedAllocIds`, and
`rootUnwindCeiling` via `FramedMemV2026 W`, plus `callStack`, `activeCallee`,
`activeProtectors`, and `borrows` (preserving every non-root or caller-referent
borrow while disabling every returning-frame local borrow `< nLocals`).

`FramedMemV2026 W` alone only bounds the fresh-id counters from below, lets
`exposedAllocIds` grow, and says nothing about borrow tags unresolved in
`memBefore`, so the lookup-style fields would still allow a `memAfter` holding
forged borrows, extra global allocations, or advanced counters. `memAfterEq`
closes that gap by pinning `memAfter` to the exact memory a root
`TerminatorKind.return_` produces; `borrowsEq`, `noForgedBorrows`, `globalsEq`,
and the exact counter equalities below are derived from it. -/
structure RootReturnMemV2026 (W : AllocId → Prop) (nLocals : Nat)
    (memBefore memAfter : Memory) : Prop where
  framed : FramedMemV2026 W memBefore memAfter
  callStackEq : memAfter.callStack = memBefore.callStack
  activeCalleeEq : memAfter.activeCallee = memBefore.activeCallee
  activeProtectorsEq : memAfter.activeProtectors = memBefore.activeProtectors
  callerReferentBorrowsPreserved :
    ∀ tag e,
      lookupBorrow memBefore.borrows tag = some e →
      (e.targetFrameDepth ≠ 0 ∨ nLocals ≤ e.targetLocal) →
      lookupBorrow memAfter.borrows tag = some e
  frameBorrowsDisabled :
    ∀ tag e,
      lookupBorrow memBefore.borrows tag = some e →
      e.targetFrameDepth = 0 →
      e.targetLocal < nLocals →
      lookupBorrow memAfter.borrows tag =
        some { e with perm := .disabled, allocDead := true }
  memAfterEq :
    memAfter =
      { memBefore with
        borrows := disableFrameBorrows memBefore.borrows 0 nLocals }

theorem RootReturnMemV2026.of_disableFrameBorrows (W : AllocId → Prop)
    (nLocals : Nat) (mem : Memory) :
    RootReturnMemV2026 W nLocals mem
      { mem with borrows := disableFrameBorrows mem.borrows 0 nLocals } :=
  ⟨FramedMemV2026.of_borrows_update W mem _,
   rfl, rfl, rfl,
   fun _ _ hLook hKeep =>
     match hKeep with
     | Or.inl hNe => lookupBorrow_disableFrameBorrows_other_depth hLook hNe
     | Or.inr hGe => lookupBorrow_disableFrameBorrows_caller_referent hLook hGe,
   fun _ _ hLook hD hLt =>
     lookupBorrow_disableFrameBorrows_frame_local hLook hD hLt,
   rfl⟩

theorem RootReturnMemV2026.weaken {W₁ W₂ : AllocId → Prop} {nLocals : Nat}
    {memBefore memAfter : Memory} (hSub : ∀ aid, W₁ aid → W₂ aid)
    (h : RootReturnMemV2026 W₁ nLocals memBefore memAfter) :
    RootReturnMemV2026 W₂ nLocals memBefore memAfter :=
  ⟨h.framed.weaken hSub, h.callStackEq, h.activeCalleeEq,
   h.activeProtectorsEq, h.callerReferentBorrowsPreserved,
   h.frameBorrowsDisabled, h.memAfterEq⟩

/-- Exact borrow table after a root return. -/
theorem RootReturnMemV2026.borrowsEq {W : AllocId → Prop} {nLocals : Nat}
    {memBefore memAfter : Memory}
    (h : RootReturnMemV2026 W nLocals memBefore memAfter) :
    memAfter.borrows = disableFrameBorrows memBefore.borrows 0 nLocals := by
  rw [h.memAfterEq]

/-- A root return forges no borrow: every tag unresolved before the return is
still unresolved afterwards. -/
theorem RootReturnMemV2026.noForgedBorrows {W : AllocId → Prop}
    {nLocals : Nat} {memBefore memAfter : Memory}
    (h : RootReturnMemV2026 W nLocals memBefore memAfter) (tag : Nat)
    (hNone : lookupBorrow memBefore.borrows tag = none) :
    lookupBorrow memAfter.borrows tag = none := by
  rw [h.borrowsEq]
  exact lookupBorrow_disableFrameBorrows_none hNone

/-- A root return leaves the global allocation list verbatim (no allocation is
added, removed, or rewritten, for every writable set `W`). -/
theorem RootReturnMemV2026.globalsEq {W : AllocId → Prop} {nLocals : Nat}
    {memBefore memAfter : Memory}
    (h : RootReturnMemV2026 W nLocals memBefore memAfter) :
    memAfter.globals = memBefore.globals := by
  rw [h.memAfterEq]

theorem RootReturnMemV2026.nextAllocIdEq {W : AllocId → Prop} {nLocals : Nat}
    {memBefore memAfter : Memory}
    (h : RootReturnMemV2026 W nLocals memBefore memAfter) :
    memAfter.nextAllocId = memBefore.nextAllocId := by
  rw [h.memAfterEq]

theorem RootReturnMemV2026.nextTagEq {W : AllocId → Prop} {nLocals : Nat}
    {memBefore memAfter : Memory}
    (h : RootReturnMemV2026 W nLocals memBefore memAfter) :
    memAfter.nextTag = memBefore.nextTag := by
  rw [h.memAfterEq]

theorem RootReturnMemV2026.nextProtectorEq {W : AllocId → Prop}
    {nLocals : Nat} {memBefore memAfter : Memory}
    (h : RootReturnMemV2026 W nLocals memBefore memAfter) :
    memAfter.nextProtector = memBefore.nextProtector := by
  rw [h.memAfterEq]

theorem RootReturnMemV2026.exposedAllocIdsEq {W : AllocId → Prop}
    {nLocals : Nat} {memBefore memAfter : Memory}
    (h : RootReturnMemV2026 W nLocals memBefore memAfter) :
    memAfter.exposedAllocIds = memBefore.exposedAllocIds := by
  rw [h.memAfterEq]

/-- When no borrow targets a local `< nLocals` of the returning root frame,
the root return is the identity on `Memory`. -/
theorem RootReturnMemV2026.memAfter_eq_of_disable_eq {W : AllocId → Prop}
    {nLocals : Nat} {memBefore memAfter : Memory}
    (h : RootReturnMemV2026 W nLocals memBefore memAfter)
    (hDis : disableFrameBorrows memBefore.borrows 0 nLocals =
      memBefore.borrows) :
    memAfter = memBefore := by
  rw [h.memAfterEq, hDis]

theorem RootReturnMemV2026.congr_mem {W : AllocId → Prop} {nLocals : Nat}
    {m₁ m₁' m₂ m₂' : Memory} (h₁ : m₁ = m₁') (h₂ : m₂ = m₂')
    (h : RootReturnMemV2026 W nLocals m₁ m₂) :
    RootReturnMemV2026 W nLocals m₁' m₂' := by
  subst h₁
  subst h₂
  exact h

/-- Opaque goal shield packaging root-frame `RootReturnMemV2026` (all 14
`Memory` fields) together with an arbitrary post-return proposition `extra`,
sealed behind `Firewall 2` + `@[irreducible]`. -/
def ReturnMemGoalV2026 (W : AllocId → Prop) (nLocals : Nat)
    (memBefore memAfter : Memory) (extra : Prop) : Prop :=
  Firewall 2 (RootReturnMemV2026 W nLocals memBefore memAfter ∧ extra)

theorem ReturnMemGoalV2026.intro {W : AllocId → Prop} {nLocals : Nat}
    {memBefore memAfter : Memory} {extra : Prop}
    (hRoot : RootReturnMemV2026 W nLocals memBefore memAfter)
    (hExtra : extra) :
    ReturnMemGoalV2026 W nLocals memBefore memAfter extra :=
  wrap 2 ⟨hRoot, hExtra⟩

theorem ReturnMemGoalV2026.elim {W : AllocId → Prop} {nLocals : Nat}
    {memBefore memAfter : Memory} {extra : Prop}
    (h : ReturnMemGoalV2026 W nLocals memBefore memAfter extra) :
    RootReturnMemV2026 W nLocals memBefore memAfter ∧ extra :=
  unwrap h

theorem ReturnMemGoalV2026.root {W : AllocId → Prop} {nLocals : Nat}
    {memBefore memAfter : Memory} {extra : Prop}
    (h : ReturnMemGoalV2026 W nLocals memBefore memAfter extra) :
    RootReturnMemV2026 W nLocals memBefore memAfter :=
  (unwrap h).1

theorem ReturnMemGoalV2026.framed {W : AllocId → Prop} {nLocals : Nat}
    {memBefore memAfter : Memory} {extra : Prop}
    (h : ReturnMemGoalV2026 W nLocals memBefore memAfter extra) :
    FramedMemV2026 W memBefore memAfter :=
  (unwrap h).1.framed

theorem ReturnMemGoalV2026.extra {W : AllocId → Prop} {nLocals : Nat}
    {memBefore memAfter : Memory} {extra : Prop}
    (h : ReturnMemGoalV2026 W nLocals memBefore memAfter extra) : extra :=
  (unwrap h).2

/-- Exact post-return memory exposed through the opaque goal shield. -/
theorem ReturnMemGoalV2026.memAfterEq {W : AllocId → Prop} {nLocals : Nat}
    {memBefore memAfter : Memory} {extra : Prop}
    (h : ReturnMemGoalV2026 W nLocals memBefore memAfter extra) :
    memAfter =
      { memBefore with
        borrows := disableFrameBorrows memBefore.borrows 0 nLocals } :=
  (unwrap h).1.memAfterEq

/-- No borrow is forged across the shielded root return. -/
theorem ReturnMemGoalV2026.noForgedBorrows {W : AllocId → Prop}
    {nLocals : Nat} {memBefore memAfter : Memory} {extra : Prop}
    (h : ReturnMemGoalV2026 W nLocals memBefore memAfter extra) (tag : Nat)
    (hNone : lookupBorrow memBefore.borrows tag = none) :
    lookupBorrow memAfter.borrows tag = none :=
  (unwrap h).1.noForgedBorrows tag hNone

theorem ReturnMemGoalV2026.of_root_return (W : AllocId → Prop)
    (nLocals : Nat) (mem : Memory) {extra : Prop} (hExtra : extra) :
    ReturnMemGoalV2026 W nLocals mem
      { mem with borrows := disableFrameBorrows mem.borrows 0 nLocals }
      extra :=
  wrap 2 ⟨RootReturnMemV2026.of_disableFrameBorrows W nLocals mem, hExtra⟩

theorem ReturnMemGoalV2026.mono {W₁ W₂ : AllocId → Prop} {nLocals : Nat}
    {memBefore memAfter : Memory} {extra₁ extra₂ : Prop}
    (hSub : ∀ aid, W₁ aid → W₂ aid) (hImp : extra₁ → extra₂)
    (h : ReturnMemGoalV2026 W₁ nLocals memBefore memAfter extra₁) :
    ReturnMemGoalV2026 W₂ nLocals memBefore memAfter extra₂ :=
  wrap 2 ⟨(unwrap h).1.weaken hSub, hImp (unwrap h).2⟩

theorem ReturnMemGoalV2026.congr_mem {W : AllocId → Prop} {nLocals : Nat}
    {m₁ m₁' m₂ m₂' : Memory} {extra : Prop}
    (h₁ : m₁ = m₁') (h₂ : m₂ = m₂')
    (h : ReturnMemGoalV2026 W nLocals m₁ m₂ extra) :
    ReturnMemGoalV2026 W nLocals m₁' m₂' extra :=
  wrap 2 ⟨(unwrap h).1.congr_mem h₁ h₂, (unwrap h).2⟩

theorem ReturnMemGoalV2026.to_hold {W : AllocId → Prop} {nLocals : Nat}
    {memBefore memAfter : Memory} {extra : Prop}
    (h : ReturnMemGoalV2026 W nLocals memBefore memAfter extra) :
    HoldGoalV2026 (RootReturnMemV2026 W nLocals memBefore memAfter ∧ extra) :=
  ⟨unwrap h⟩

theorem ReturnMemGoalV2026.of_hold {W : AllocId → Prop} {nLocals : Nat}
    {memBefore memAfter : Memory} {extra : Prop}
    (h : HoldGoalV2026
      (RootReturnMemV2026 W nLocals memBefore memAfter ∧ extra)) :
    ReturnMemGoalV2026 W nLocals memBefore memAfter extra :=
  wrap 2 h.val

/-- Combine two post-return predicates under the same opaque
`ReturnMemGoalV2026` shield. -/
theorem ReturnMemGoalV2026.and {W : AllocId → Prop} {nLocals : Nat}
    {memBefore memAfter : Memory} {extra₁ extra₂ : Prop}
    (h₁ : ReturnMemGoalV2026 W nLocals memBefore memAfter extra₁)
    (h₂ : ReturnMemGoalV2026 W nLocals memBefore memAfter extra₂) :
    ReturnMemGoalV2026 W nLocals memBefore memAfter (extra₁ ∧ extra₂) :=
  wrap 2 ⟨(unwrap h₁).1, (unwrap h₁).2, (unwrap h₂).2⟩

attribute [irreducible] ReturnMemGoalV2026

/-- Opaque goal shield packaging callee-to-caller `ReturnMemV2026` (all 14
`Memory` fields, return-slot write, sibling-local preservation, and caller
borrow preservation) together with `extra`. -/
def CalleeReturnMemGoalV2026 (caller : SavedCallerFrame)
    (restStack : List SavedCallerFrame) (retVal : Value)
    (memBefore memAfter : Memory) (localsAfter : List LocalSlot)
    (extra : Prop) : Prop :=
  Firewall 3
    (ReturnMemV2026 caller restStack retVal memBefore memAfter localsAfter ∧
      extra)

theorem CalleeReturnMemGoalV2026.intro {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {retVal : Value}
    {memBefore memAfter : Memory} {localsAfter : List LocalSlot}
    {extra : Prop}
    (hRet : ReturnMemV2026 caller restStack retVal memBefore memAfter
      localsAfter)
    (hExtra : extra) :
    CalleeReturnMemGoalV2026 caller restStack retVal memBefore memAfter
      localsAfter extra :=
  wrap 3 ⟨hRet, hExtra⟩

theorem CalleeReturnMemGoalV2026.elim {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {retVal : Value}
    {memBefore memAfter : Memory} {localsAfter : List LocalSlot}
    {extra : Prop}
    (h : CalleeReturnMemGoalV2026 caller restStack retVal memBefore memAfter
      localsAfter extra) :
    ReturnMemV2026 caller restStack retVal memBefore memAfter localsAfter ∧
      extra :=
  unwrap h

theorem CalleeReturnMemGoalV2026.returnMem {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {retVal : Value}
    {memBefore memAfter : Memory} {localsAfter : List LocalSlot}
    {extra : Prop}
    (h : CalleeReturnMemGoalV2026 caller restStack retVal memBefore memAfter
      localsAfter extra) :
    ReturnMemV2026 caller restStack retVal memBefore memAfter localsAfter :=
  (unwrap h).1

theorem CalleeReturnMemGoalV2026.extra {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {retVal : Value}
    {memBefore memAfter : Memory} {localsAfter : List LocalSlot}
    {extra : Prop}
    (h : CalleeReturnMemGoalV2026 caller restStack retVal memBefore memAfter
      localsAfter extra) : extra :=
  (unwrap h).2

theorem CalleeReturnMemGoalV2026.framed {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {retVal : Value}
    {memBefore memAfter : Memory} {localsAfter : List LocalSlot}
    {extra : Prop}
    (h : CalleeReturnMemGoalV2026 caller restStack retVal memBefore memAfter
      localsAfter extra) :
    FramedMemV2026 (fun _ => False) memBefore memAfter :=
  (unwrap h).1.globalsFramed

/-- Extract caller-borrow preservation directly through the opaque
`CalleeReturnMemGoalV2026` shield. -/
theorem CalleeReturnMemGoalV2026.callerBorrowsPreserved
    {caller : SavedCallerFrame} {restStack : List SavedCallerFrame}
    {retVal : Value} {memBefore memAfter : Memory}
    {localsAfter : List LocalSlot} {extra : Prop}
    (h : CalleeReturnMemGoalV2026 caller restStack retVal memBefore memAfter
      localsAfter extra)
    (hProj : caller.destination.projection = [])
    {tag : Nat} {e : BorrowEntry}
    (hLook : lookupBorrow memBefore.borrows tag = some e)
    (hKeep :
      e.targetFrameDepth < length restStack ∨
        (e.targetFrameDepth = length restStack ∧
          e.targetLocal ≠ caller.destination.local_)) :
    lookupBorrow memAfter.borrows tag = some e :=
  (unwrap h).1.callerBorrowsPreserved hProj tag e hLook hKeep

theorem CalleeReturnMemGoalV2026.to_hold {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {retVal : Value}
    {memBefore memAfter : Memory} {localsAfter : List LocalSlot}
    {extra : Prop}
    (h : CalleeReturnMemGoalV2026 caller restStack retVal memBefore memAfter
      localsAfter extra) :
    HoldGoalV2026
      (ReturnMemV2026 caller restStack retVal memBefore memAfter localsAfter ∧
        extra) :=
  ⟨unwrap h⟩

theorem CalleeReturnMemGoalV2026.of_hold {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {retVal : Value}
    {memBefore memAfter : Memory} {localsAfter : List LocalSlot}
    {extra : Prop}
    (h : HoldGoalV2026
      (ReturnMemV2026 caller restStack retVal memBefore memAfter localsAfter ∧
        extra)) :
    CalleeReturnMemGoalV2026 caller restStack retVal memBefore memAfter
      localsAfter extra :=
  wrap 3 h.val

/-- Combine two post-return predicates under the same opaque
`CalleeReturnMemGoalV2026` shield. -/
theorem CalleeReturnMemGoalV2026.and {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {retVal : Value}
    {memBefore memAfter : Memory} {localsAfter : List LocalSlot}
    {extra₁ extra₂ : Prop}
    (h₁ : CalleeReturnMemGoalV2026 caller restStack retVal memBefore memAfter
      localsAfter extra₁)
    (h₂ : CalleeReturnMemGoalV2026 caller restStack retVal memBefore memAfter
      localsAfter extra₂) :
    CalleeReturnMemGoalV2026 caller restStack retVal memBefore memAfter
      localsAfter (extra₁ ∧ extra₂) :=
  wrap 3 ⟨(unwrap h₁).1, (unwrap h₁).2, (unwrap h₂).2⟩

theorem CalleeReturnMemGoalV2026.mono {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {retVal : Value}
    {memBefore memAfter : Memory} {localsAfter : List LocalSlot}
    {extra₁ extra₂ : Prop} (hImp : extra₁ → extra₂)
    (h : CalleeReturnMemGoalV2026 caller restStack retVal memBefore memAfter
      localsAfter extra₁) :
    CalleeReturnMemGoalV2026 caller restStack retVal memBefore memAfter
      localsAfter extra₂ :=
  wrap 3 ⟨(unwrap h).1, hImp (unwrap h).2⟩

theorem CalleeReturnMemGoalV2026.congr {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {retVal : Value}
    {m₁ m₁' m₂ m₂' : Memory} {ls ls' : List LocalSlot} {extra : Prop}
    (h₁ : m₁ = m₁') (h₂ : m₂ = m₂') (hLs : ls = ls')
    (h : CalleeReturnMemGoalV2026 caller restStack retVal m₁ m₂ ls extra) :
    CalleeReturnMemGoalV2026 caller restStack retVal m₁' m₂' ls' extra := by
  subst h₁
  subst h₂
  subst hLs
  exact h

/-- Semantic introduction: a real callee-to-caller `TerminatorKind.return_`
step into an unprojected live caller local yields the sealed `StepShieldV2026`
transition together with its `CalleeReturnMemGoalV2026` (grounded directly in
`v2026Step` via `v2026Step_return_caller_local_ok`). -/
theorem CalleeReturnMemGoalV2026.of_return_step
    {rootBody calleeBody : CapturedMir} {bb : BasicBlockData}
    {s : MachineState} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {retVal : Value} {slot : LocalSlot}
    {localsAfter : List LocalSlot} {extra : Prop}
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
        some localsAfter)
    (hExtra : extra) :
    let popMem := popCalleeFrameV2026 s caller restStack
    let memAfter : Memory :=
      { popMem with
        borrows :=
          invalidateConflictingBorrows popMem.borrows caller.destination.local_
            .none (length restStack) }
    StepShieldV2026 rootBody s
        (.step (stateV2026 (headFrameV2026 caller.returnTarget localsAfter)
          memAfter)) ∧
      CalleeReturnMemGoalV2026 caller restStack retVal s.memory memAfter
        localsAfter extra := by
  intro popMem memAfter
  have h :=
    v2026Step_return_caller_local_ok hCur hPhase hBB hStmt hEnd hTerm hStack
      hNonDiv hRet hProtCallee hInit hDstProj hDstSlot hDstLive hProtCaller hSet
  exact ⟨StepShieldV2026.seal h.1, wrap 3 ⟨h.2, hExtra⟩⟩

attribute [irreducible] CalleeReturnMemGoalV2026

/-- Opaque goal shield packaging projected-field callee-to-caller
`ReturnMemFieldV2026` (all 14 `Memory` fields, exact field write, sibling-field
and sibling-local preservation, and sibling-field borrow preservation) together
with `extra`. -/
def CalleeReturnMemFieldGoalV2026 (caller : SavedCallerFrame)
    (restStack : List SavedCallerFrame) (vIdx : VariantIdx)
    (oldFields newFields : List Value) (fIdx : FieldIdx) (fTy : Ty)
    (retVal : Value) (memBefore memAfter : Memory)
    (localsAfter : List LocalSlot) (extra : Prop) : Prop :=
  Firewall 4
    (ReturnMemFieldV2026 caller restStack vIdx oldFields newFields fIdx fTy
        retVal memBefore memAfter localsAfter ∧
      extra)

theorem CalleeReturnMemFieldGoalV2026.intro {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {vIdx : VariantIdx}
    {oldFields newFields : List Value} {fIdx : FieldIdx} {fTy : Ty}
    {retVal : Value} {memBefore memAfter : Memory}
    {localsAfter : List LocalSlot} {extra : Prop}
    (hRet : ReturnMemFieldV2026 caller restStack vIdx oldFields newFields fIdx
      fTy retVal memBefore memAfter localsAfter)
    (hExtra : extra) :
    CalleeReturnMemFieldGoalV2026 caller restStack vIdx oldFields newFields
      fIdx fTy retVal memBefore memAfter localsAfter extra :=
  wrap 4 ⟨hRet, hExtra⟩

theorem CalleeReturnMemFieldGoalV2026.elim {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {vIdx : VariantIdx}
    {oldFields newFields : List Value} {fIdx : FieldIdx} {fTy : Ty}
    {retVal : Value} {memBefore memAfter : Memory}
    {localsAfter : List LocalSlot} {extra : Prop}
    (h : CalleeReturnMemFieldGoalV2026 caller restStack vIdx oldFields
      newFields fIdx fTy retVal memBefore memAfter localsAfter extra) :
    ReturnMemFieldV2026 caller restStack vIdx oldFields newFields fIdx fTy
        retVal memBefore memAfter localsAfter ∧
      extra :=
  unwrap h

theorem CalleeReturnMemFieldGoalV2026.returnMem {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {vIdx : VariantIdx}
    {oldFields newFields : List Value} {fIdx : FieldIdx} {fTy : Ty}
    {retVal : Value} {memBefore memAfter : Memory}
    {localsAfter : List LocalSlot} {extra : Prop}
    (h : CalleeReturnMemFieldGoalV2026 caller restStack vIdx oldFields
      newFields fIdx fTy retVal memBefore memAfter localsAfter extra) :
    ReturnMemFieldV2026 caller restStack vIdx oldFields newFields fIdx fTy
      retVal memBefore memAfter localsAfter :=
  (unwrap h).1

theorem CalleeReturnMemFieldGoalV2026.extra {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {vIdx : VariantIdx}
    {oldFields newFields : List Value} {fIdx : FieldIdx} {fTy : Ty}
    {retVal : Value} {memBefore memAfter : Memory}
    {localsAfter : List LocalSlot} {extra : Prop}
    (h : CalleeReturnMemFieldGoalV2026 caller restStack vIdx oldFields
      newFields fIdx fTy retVal memBefore memAfter localsAfter extra) : extra :=
  (unwrap h).2

theorem CalleeReturnMemFieldGoalV2026.framed {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {vIdx : VariantIdx}
    {oldFields newFields : List Value} {fIdx : FieldIdx} {fTy : Ty}
    {retVal : Value} {memBefore memAfter : Memory}
    {localsAfter : List LocalSlot} {extra : Prop}
    (h : CalleeReturnMemFieldGoalV2026 caller restStack vIdx oldFields
      newFields fIdx fTy retVal memBefore memAfter localsAfter extra) :
    FramedMemV2026 (fun _ => False) memBefore memAfter :=
  (unwrap h).1.globalsFramed

/-- Extract caller-borrow preservation directly through the opaque
`CalleeReturnMemFieldGoalV2026` shield. -/
theorem CalleeReturnMemFieldGoalV2026.callerBorrowsPreserved
    {caller : SavedCallerFrame} {restStack : List SavedCallerFrame}
    {vIdx : VariantIdx} {oldFields newFields : List Value} {fIdx : FieldIdx}
    {fTy : Ty} {retVal : Value} {memBefore memAfter : Memory}
    {localsAfter : List LocalSlot} {extra : Prop}
    (h : CalleeReturnMemFieldGoalV2026 caller restStack vIdx oldFields
      newFields fIdx fTy retVal memBefore memAfter localsAfter extra)
    {tag : Nat} {e : BorrowEntry}
    (hLook : lookupBorrow memBefore.borrows tag = some e)
    (hKeep :
      e.targetFrameDepth < length restStack ∨
        (e.targetFrameDepth = length restStack ∧
          e.targetLocal ≠ caller.destination.local_)) :
    lookupBorrow memAfter.borrows tag = some e :=
  (unwrap h).1.callerBorrowsPreserved tag e hLook hKeep

/-- Extract sibling-field borrow preservation directly through the opaque
`CalleeReturnMemFieldGoalV2026` shield. -/
theorem CalleeReturnMemFieldGoalV2026.siblingFieldBorrowsPreserved
    {caller : SavedCallerFrame} {restStack : List SavedCallerFrame}
    {vIdx : VariantIdx} {oldFields newFields : List Value} {fIdx : FieldIdx}
    {fTy : Ty} {retVal : Value} {memBefore memAfter : Memory}
    {localsAfter : List LocalSlot} {extra : Prop}
    (h : CalleeReturnMemFieldGoalV2026 caller restStack vIdx oldFields
      newFields fIdx fTy retVal memBefore memAfter localsAfter extra)
    {tag : Nat} {e : BorrowEntry} {otherIdx : FieldIdx} {otherTy : Ty}
    (hLook : lookupBorrow memBefore.borrows tag = some e)
    (hDepth : e.targetFrameDepth = length restStack)
    (hLocal : e.targetLocal = caller.destination.local_)
    (hProj : e.targetProjection = [.field otherIdx otherTy])
    (hNe : otherIdx ≠ fIdx) :
    lookupBorrow memAfter.borrows tag = some e :=
  (unwrap h).1.siblingFieldBorrowsPreserved tag e otherIdx otherTy hLook hDepth
    hLocal hProj hNe

theorem CalleeReturnMemFieldGoalV2026.to_hold {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {vIdx : VariantIdx}
    {oldFields newFields : List Value} {fIdx : FieldIdx} {fTy : Ty}
    {retVal : Value} {memBefore memAfter : Memory}
    {localsAfter : List LocalSlot} {extra : Prop}
    (h : CalleeReturnMemFieldGoalV2026 caller restStack vIdx oldFields
      newFields fIdx fTy retVal memBefore memAfter localsAfter extra) :
    HoldGoalV2026
      (ReturnMemFieldV2026 caller restStack vIdx oldFields newFields fIdx fTy
          retVal memBefore memAfter localsAfter ∧
        extra) :=
  ⟨unwrap h⟩

theorem CalleeReturnMemFieldGoalV2026.of_hold {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {vIdx : VariantIdx}
    {oldFields newFields : List Value} {fIdx : FieldIdx} {fTy : Ty}
    {retVal : Value} {memBefore memAfter : Memory}
    {localsAfter : List LocalSlot} {extra : Prop}
    (h : HoldGoalV2026
      (ReturnMemFieldV2026 caller restStack vIdx oldFields newFields fIdx fTy
          retVal memBefore memAfter localsAfter ∧
        extra)) :
    CalleeReturnMemFieldGoalV2026 caller restStack vIdx oldFields newFields
      fIdx fTy retVal memBefore memAfter localsAfter extra :=
  wrap 4 h.val

/-- Combine two post-return predicates under the same opaque
`CalleeReturnMemFieldGoalV2026` shield. -/
theorem CalleeReturnMemFieldGoalV2026.and {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {vIdx : VariantIdx}
    {oldFields newFields : List Value} {fIdx : FieldIdx} {fTy : Ty}
    {retVal : Value} {memBefore memAfter : Memory}
    {localsAfter : List LocalSlot} {extra₁ extra₂ : Prop}
    (h₁ : CalleeReturnMemFieldGoalV2026 caller restStack vIdx oldFields
      newFields fIdx fTy retVal memBefore memAfter localsAfter extra₁)
    (h₂ : CalleeReturnMemFieldGoalV2026 caller restStack vIdx oldFields
      newFields fIdx fTy retVal memBefore memAfter localsAfter extra₂) :
    CalleeReturnMemFieldGoalV2026 caller restStack vIdx oldFields newFields
      fIdx fTy retVal memBefore memAfter localsAfter (extra₁ ∧ extra₂) :=
  wrap 4 ⟨(unwrap h₁).1, (unwrap h₁).2, (unwrap h₂).2⟩

theorem CalleeReturnMemFieldGoalV2026.mono {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {vIdx : VariantIdx}
    {oldFields newFields : List Value} {fIdx : FieldIdx} {fTy : Ty}
    {retVal : Value} {memBefore memAfter : Memory}
    {localsAfter : List LocalSlot} {extra₁ extra₂ : Prop}
    (hImp : extra₁ → extra₂)
    (h : CalleeReturnMemFieldGoalV2026 caller restStack vIdx oldFields
      newFields fIdx fTy retVal memBefore memAfter localsAfter extra₁) :
    CalleeReturnMemFieldGoalV2026 caller restStack vIdx oldFields newFields
      fIdx fTy retVal memBefore memAfter localsAfter extra₂ :=
  wrap 4 ⟨(unwrap h).1, hImp (unwrap h).2⟩

theorem CalleeReturnMemFieldGoalV2026.congr {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {vIdx : VariantIdx}
    {oldFields newFields : List Value} {fIdx : FieldIdx} {fTy : Ty}
    {retVal : Value} {m₁ m₁' m₂ m₂' : Memory} {ls ls' : List LocalSlot}
    {extra : Prop} (h₁ : m₁ = m₁') (h₂ : m₂ = m₂') (hLs : ls = ls')
    (h : CalleeReturnMemFieldGoalV2026 caller restStack vIdx oldFields
      newFields fIdx fTy retVal m₁ m₂ ls extra) :
    CalleeReturnMemFieldGoalV2026 caller restStack vIdx oldFields newFields
      fIdx fTy retVal m₁' m₂' ls' extra := by
  subst h₁
  subst h₂
  subst hLs
  exact h

/-- Semantic introduction: a real callee-to-caller `TerminatorKind.return_`
step into a non-union projected field `⟨lid, [.field fIdx fTy]⟩` yields the
sealed `StepShieldV2026` transition together with its
`CalleeReturnMemFieldGoalV2026` (grounded directly in `v2026Step` via
`v2026Step_return_caller_proj_field_ok`). -/
theorem CalleeReturnMemFieldGoalV2026.of_return_step
    {rootBody calleeBody : CapturedMir} {bb : BasicBlockData}
    {s : MachineState} {caller : SavedCallerFrame}
    {restStack : List SavedCallerFrame} {vIdx : VariantIdx}
    {oldFields newFields : List Value} {fIdx : FieldIdx} {fTy : Ty}
    {oldFieldVal retVal : Value} {localsAfter : List LocalSlot}
    {extra : Prop}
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
        { local_ := caller.destination.local_
          projection := [.field fIdx fTy] } = false)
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
        some localsAfter)
    (hExtra : extra) :
    let popMem := popCalleeFrameV2026 s caller restStack
    let memAfter : Memory :=
      { popMem with
        borrows :=
          invalidateConflictingBorrowsAtProj popMem.borrows
            caller.destination.local_ .none [.field fIdx fTy] 0 0
            (length restStack) }
    StepShieldV2026 rootBody s
        (.step (stateV2026 (headFrameV2026 caller.returnTarget localsAfter)
          memAfter)) ∧
      CalleeReturnMemFieldGoalV2026 caller restStack vIdx oldFields newFields
        fIdx fTy retVal s.memory memAfter localsAfter extra := by
  intro popMem memAfter
  have h :=
    v2026Step_return_caller_proj_field_ok hCur hPhase hBB hStmt hEnd hTerm
      hStack hNonDiv hRet hProtCallee hInit hDstProj hNoUnion hProtCaller hAgg
      hOldField hSetField hSetLocal
  exact ⟨StepShieldV2026.seal h.1, wrap 4 ⟨h.2, hExtra⟩⟩

attribute [irreducible] CalleeReturnMemFieldGoalV2026

/-! ## Part III: Global-Allocation Prefix-Skip, Byte-Write, & Filter Lemmas -/

/-- `lookupGlobalAlloc` returns the head allocation when its id matches. -/
theorem lookupGlobalAlloc_cons_eq {aid : AllocId} {g : CapturedAllocation}
    {gs : List CapturedAllocation} (h : Nat.beq g.allocId aid = true) :
    lookupGlobalAlloc (g :: gs) aid = some g := by
  unfold lookupGlobalAlloc
  rw [h]

/-- `lookupGlobalAlloc` skips a head allocation whose id is boolean-unequal. -/
theorem lookupGlobalAlloc_cons_ne_beq {aid : AllocId} {g : CapturedAllocation}
    {gs : List CapturedAllocation} (h : Nat.beq g.allocId aid = false) :
    lookupGlobalAlloc (g :: gs) aid = lookupGlobalAlloc gs aid := by
  change (match Nat.beq g.allocId aid with
    | true => some g
    | false => lookupGlobalAlloc gs aid) = lookupGlobalAlloc gs aid
  rw [h]

/-- `lookupGlobalAlloc` skips a head allocation with a distinct id. -/
theorem lookupGlobalAlloc_cons_ne {aid : AllocId} {g : CapturedAllocation}
    {gs : List CapturedAllocation} (hNe : g.allocId ≠ aid) :
    lookupGlobalAlloc (g :: gs) aid = lookupGlobalAlloc gs aid :=
  lookupGlobalAlloc_cons_ne_beq (nat_beq_false_of_ne_v2026 hNe)

/-- `replaceGlobalAlloc` replaces the head when its id matches. -/
theorem replaceGlobalAlloc_cons_eq {a' g : CapturedAllocation}
    {gs : List CapturedAllocation} (h : Nat.beq g.allocId a'.allocId = true) :
    replaceGlobalAlloc a' (g :: gs) = a' :: replaceGlobalAlloc a' gs := by
  change (match Nat.beq g.allocId a'.allocId with | true => a' | false => g) ::
      replaceGlobalAlloc a' gs = a' :: replaceGlobalAlloc a' gs
  rw [h]

/-- `replaceGlobalAlloc` skips a head allocation whose id is boolean-unequal. -/
theorem replaceGlobalAlloc_cons_ne {a' g : CapturedAllocation}
    {gs : List CapturedAllocation}
    (h : Nat.beq g.allocId a'.allocId = false) :
    replaceGlobalAlloc a' (g :: gs) = g :: replaceGlobalAlloc a' gs := by
  change (match Nat.beq g.allocId a'.allocId with | true => a' | false => g) ::
      replaceGlobalAlloc a' gs = g :: replaceGlobalAlloc a' gs
  rw [h]

/-- `replaceGlobalAlloc` skips a head allocation with a distinct id. -/
theorem replaceGlobalAlloc_cons_ne_prop {a' g : CapturedAllocation}
    {gs : List CapturedAllocation} (hNe : g.allocId ≠ a'.allocId) :
    replaceGlobalAlloc a' (g :: gs) = g :: replaceGlobalAlloc a' gs :=
  replaceGlobalAlloc_cons_ne (nat_beq_false_of_ne_v2026 hNe)

/-- `replaceGlobalAlloc` is the identity if no element matches `a'.allocId`. -/
theorem replaceGlobalAlloc_eq_self_of_forall_ne {a' : CapturedAllocation} :
    ∀ {gs : List CapturedAllocation},
      (∀ g, g ∈ gs → g.allocId ≠ a'.allocId) →
      replaceGlobalAlloc a' gs = gs
  | [], _ => rfl
  | g :: gs, hAll => by
    rw [replaceGlobalAlloc_cons_ne_prop (hAll g (.head _)),
      replaceGlobalAlloc_eq_self_of_forall_ne (fun x hx => hAll x (.tail _ hx))]

/-- `lookupGlobalAlloc` skips any prefix in which `aid` is unresolved
(complements `lookupGlobalAlloc_append_left`). -/
theorem lookupGlobalAlloc_append_none_left {aid : AllocId} :
    ∀ {pref ext : List CapturedAllocation},
      lookupGlobalAlloc pref aid = none →
      lookupGlobalAlloc (pref ++ ext) aid = lookupGlobalAlloc ext aid
  | [], _, _ => rfl
  | x :: xs, ext, hNone => by
    unfold lookupGlobalAlloc at hNone
    cases hEq : Nat.beq x.allocId aid with
    | true => rw [hEq] at hNone; cases hNone
    | false =>
      rw [hEq] at hNone
      dsimp only [List.cons_append]
      rw [lookupGlobalAlloc_cons_ne_beq hEq]
      exact lookupGlobalAlloc_append_none_left hNone

/-- `lookupGlobalAlloc` skips any prefix whose allocation ids are strictly
below `aid`. -/
theorem lookupGlobalAlloc_append_of_lt {aid : AllocId}
    {pref ext : List CapturedAllocation}
    (hLt : ∀ a, a ∈ pref → a.allocId < aid) :
    lookupGlobalAlloc (pref ++ ext) aid = lookupGlobalAlloc ext aid := by
  induction pref with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.cons_append]
    rw [lookupGlobalAlloc_cons_ne (Nat.ne_of_lt (hLt x (.head _)))]
    exact ih (fun a ha => hLt a (.tail _ ha))

/-- `replaceGlobalAlloc` skips any prefix whose allocation ids are strictly
below `a'.allocId`. -/
theorem replaceGlobalAlloc_append_of_lt {a' : CapturedAllocation}
    {pref ext : List CapturedAllocation}
    (hLt : ∀ a, a ∈ pref → a.allocId < a'.allocId) :
    replaceGlobalAlloc a' (pref ++ ext) =
      pref ++ replaceGlobalAlloc a' ext := by
  induction pref with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.cons_append]
    rw [replaceGlobalAlloc_cons_ne_prop (Nat.ne_of_lt (hLt x (.head _)))]
    exact congrArg (x :: ·) (ih (fun a ha => hLt a (.tail _ ha)))

/-- Well-founded tail relation on `List α`, enabling computable paramorphic
list recursion via `@Acc.rec` without `._unsafe_rec` or `List.rec` codegen
errors. -/
inductive ListTailSubV2026 {α : Type} : List α → List α → Prop where
  | tail (x : α) (xs : List α) : ListTailSubV2026 xs (x :: xs)

/-- Transparent accessibility proof for `List α` under `ListTailSubV2026`
(erased at runtime since `Acc` lives in `Prop`). -/
abbrev listTailSubAccV2026 {α : Type} :
    (xs : List α) → Acc (@ListTailSubV2026 α) xs :=
  @List.rec α (fun xs => Acc (@ListTailSubV2026 α) xs)
    (Acc.intro _ (fun _ h => nomatch h))
    (fun _ _ ih => Acc.intro _ (fun _ h => by cases h; exact ih))

/-- Computable extraction of allocation identifiers from global allocations
(`List.map`, zero `._unsafe_rec`, zero `_sparseCasesOn`). -/
def allocIdsOfGlobals : List CapturedAllocation → List AllocId :=
  List.map (fun a => a.allocId)

theorem allocIdsOfGlobals_append :
    ∀ (xs ys : List CapturedAllocation),
      allocIdsOfGlobals (xs ++ ys) =
        allocIdsOfGlobals xs ++ allocIdsOfGlobals ys
  | [], _ => rfl
  | a :: rest, ys =>
    congrArg (a.allocId :: ·) (allocIdsOfGlobals_append rest ys)

/-- Every element of `gs` has its `allocId` in `allocIdsOfGlobals gs`. -/
theorem mem_allocIdsOfGlobals :
    ∀ {gs : List CapturedAllocation} {a : CapturedAllocation},
      a ∈ gs → a.allocId ∈ allocIdsOfGlobals gs
  | [], _, h => by cases h
  | x :: xs, a, h => by
    cases h with
    | head _ => exact .head _
    | tail _ hIn => exact .tail x.allocId (mem_allocIdsOfGlobals hIn)

/-- Membership in `allocIdsOfGlobals gs` witnesses a matching allocation in
`gs`. -/
theorem mem_allocIdsOfGlobals_inv {aid : AllocId} :
    ∀ {gs : List CapturedAllocation},
      aid ∈ allocIdsOfGlobals gs → ∃ a, a ∈ gs ∧ a.allocId = aid
  | [], h => by cases h
  | a :: rest, h => by
    cases h with
    | head _ => exact ⟨a, .head rest, rfl⟩
    | tail _ hIn =>
      let ⟨b, hb, hEq⟩ := mem_allocIdsOfGlobals_inv hIn
      exact ⟨b, .tail a hb, hEq⟩

/-- Total computable non-membership check on `List AllocId` (`List.foldr`,
zero `._unsafe_rec`, zero `_sparseCasesOn`). -/
def natNotElemV2026 (x : AllocId) : List AllocId → Bool :=
  List.foldr
    (fun y ih =>
      match Nat.beq x y with
      | true => false
      | false => ih)
    true

private theorem natNotElemV2026_cons (x y : AllocId) (rest : List AllocId) :
    natNotElemV2026 x (y :: rest) =
      (match Nat.beq x y with
       | true => false
       | false => natNotElemV2026 x rest) := rfl

theorem natNotElemV2026_iff_forall_ne (x : AllocId) :
    ∀ l : List AllocId, natNotElemV2026 x l = true ↔ ∀ y, y ∈ l → y ≠ x
  | [] => Iff.intro (fun _ _ h => nomatch h) (fun _ => rfl)
  | y :: rest => by
    constructor
    · intro h z hz
      rw [natNotElemV2026_cons] at h
      cases hEq : Nat.beq x y with
      | true => rw [hEq] at h; cases h
      | false =>
        rw [hEq] at h
        cases hz with
        | head _ =>
          intro hYx
          have hBeq : Nat.beq x y = true := by
            rw [hYx]
            exact nat_beq_refl x
          rw [hBeq] at hEq
          cases hEq
        | tail _ hIn =>
          exact (natNotElemV2026_iff_forall_ne x rest).mp h z hIn
    · intro hAll
      rw [natNotElemV2026_cons]
      have hNe : x ≠ y := fun hEq => hAll y (.head _) hEq.symm
      rw [nat_beq_false_of_ne_v2026 hNe]
      exact (natNotElemV2026_iff_forall_ne x rest).mpr
        (fun z hz => hAll z (.tail _ hz))

/-- `natNotElemV2026 x l = true` whenever every element of `l` is strictly
below `x`. -/
theorem natNotElemV2026_true_of_forall_lt {x : AllocId} :
    ∀ {l : List AllocId}, (∀ s, s ∈ l → s < x) → natNotElemV2026 x l = true
  | [], _ => rfl
  | l0 :: ls, h => by
    rw [natNotElemV2026_cons]
    have hNe : Nat.beq x l0 = false :=
      nat_beq_false_of_ne_v2026 (Nat.ne_of_gt (h l0 (.head ls)))
    rw [hNe]
    exact natNotElemV2026_true_of_forall_lt (fun s hs => h s (.tail l0 hs))

theorem natNotElemV2026_eq_false_of_mem {x : AllocId} :
    ∀ {l : List AllocId}, x ∈ l → natNotElemV2026 x l = false
  | [], h => by cases h
  | y :: rest, h => by
    rw [natNotElemV2026_cons]
    cases h with
    | head _ => rw [nat_beq_refl x]
    | tail _ hIn =>
      cases Nat.beq x y with
      | true => rfl
      | false => exact natNotElemV2026_eq_false_of_mem hIn

/-- `replaceGlobalAlloc` preserves the exact list of allocation ids in `gs`. -/
theorem allocIdsOfGlobals_replaceGlobalAlloc (a' : CapturedAllocation) :
    ∀ gs : List CapturedAllocation,
      allocIdsOfGlobals (replaceGlobalAlloc a' gs) = allocIdsOfGlobals gs
  | [] => rfl
  | g :: rest => by
    cases hEq : Nat.beq g.allocId a'.allocId with
    | true =>
      rw [replaceGlobalAlloc_cons_eq hEq]
      dsimp only [allocIdsOfGlobals, List.map]
      rw [Nat.eq_of_beq_eq_true hEq]
      exact congrArg (a'.allocId :: ·)
        (allocIdsOfGlobals_replaceGlobalAlloc a' rest)
    | false =>
      rw [replaceGlobalAlloc_cons_ne hEq]
      dsimp only [allocIdsOfGlobals, List.map]
      exact congrArg (g.allocId :: ·)
        (allocIdsOfGlobals_replaceGlobalAlloc a' rest)

/-- `replaceGlobalAlloc` preserves membership of every allocation id. -/
theorem mem_replaceGlobalAlloc_ids {a' : CapturedAllocation}
    {ids : List AllocId} {gs : List CapturedAllocation}
    (hGs : ∀ b, b ∈ gs → b.allocId ∈ ids) :
    ∀ b, b ∈ replaceGlobalAlloc a' gs → b.allocId ∈ ids := by
  intro b hb
  have hIn : b.allocId ∈ allocIdsOfGlobals (replaceGlobalAlloc a' gs) :=
    mem_allocIdsOfGlobals hb
  rw [allocIdsOfGlobals_replaceGlobalAlloc] at hIn
  let ⟨c, hc, hEq⟩ := mem_allocIdsOfGlobals_inv hIn
  rw [← hEq]
  exact hGs c hc

/-- Splice `newBytes` into `oldBytes` starting at byte offset `offset`,
keeping the length of `oldBytes` (`List.foldr`, zero `._unsafe_rec`, zero
`_sparseCasesOn`).

Deliberately NOT written with `@Acc.rec` over `ListTailSubV2026`: the
accessibility witness `listTailSubAccV2026 (α := Option UInt8) oldBytes` has a
non-atomic type argument, so Lean abstracts it into an opaque auxiliary theorem
and the elaborator can no longer unfold the definition, which made every
equation about the splice (and hence about `writeGlobalAllocBytesV2026`)
unprovable by `rfl`. -/
def spliceOptionBytesAt (offset : Nat) (oldBytes newBytes : List (Option UInt8)) :
    List (Option UInt8) :=
  List.foldr
    (fun o ih off nb =>
      match off with
      | 0 =>
        match nb with
        | [] => o :: ih 0 []
        | b :: restNew => b :: ih 0 restNew
      | off' + 1 => o :: ih off' nb)
    (fun _ _ => [])
    oldBytes offset newBytes

theorem spliceOptionBytesAt_nil (offset : Nat)
    (newBytes : List (Option UInt8)) :
    spliceOptionBytesAt offset [] newBytes = [] := rfl

theorem spliceOptionBytesAt_cons_zero_cons (o b : Option UInt8)
    (rest newRest : List (Option UInt8)) :
    spliceOptionBytesAt 0 (o :: rest) (b :: newRest) =
      b :: spliceOptionBytesAt 0 rest newRest := rfl

theorem spliceOptionBytesAt_cons_succ (o : Option UInt8)
    (rest newBytes : List (Option UInt8)) (offset : Nat) :
    spliceOptionBytesAt (offset + 1) (o :: rest) newBytes =
      o :: spliceOptionBytesAt offset rest newBytes := rfl

/-- An empty write is the identity on the allocation bytes. -/
theorem spliceOptionBytesAt_nil_new :
    ∀ (oldBytes : List (Option UInt8)) (offset : Nat),
      spliceOptionBytesAt offset oldBytes [] = oldBytes
  | [], _ => rfl
  | o :: rest, 0 =>
    congrArg (o :: ·) (spliceOptionBytesAt_nil_new rest 0)
  | o :: rest, offset + 1 =>
    congrArg (o :: ·) (spliceOptionBytesAt_nil_new rest offset)

theorem spliceOptionBytesAt_cons_zero_nil (o : Option UInt8)
    (rest : List (Option UInt8)) :
    spliceOptionBytesAt 0 (o :: rest) [] = o :: rest :=
  spliceOptionBytesAt_nil_new (o :: rest) 0

/-- Splicing never changes the allocation's byte length (no out-of-bounds
growth and no truncation, even for an over-long `newBytes`). -/
theorem spliceOptionBytesAt_length :
    ∀ (oldBytes : List (Option UInt8)) (offset : Nat)
      (newBytes : List (Option UInt8)),
      (spliceOptionBytesAt offset oldBytes newBytes).length = oldBytes.length
  | [], _, _ => rfl
  | _ :: rest, 0, [] =>
    congrArg Nat.succ (spliceOptionBytesAt_length rest 0 [])
  | _ :: rest, 0, _ :: newRest =>
    congrArg Nat.succ (spliceOptionBytesAt_length rest 0 newRest)
  | _ :: rest, offset + 1, newBytes =>
    congrArg Nat.succ (spliceOptionBytesAt_length rest offset newBytes)

/-- Read-back at the written offset: the first spliced byte is observable. -/
theorem spliceOptionBytesAt_get?_written (b : Option UInt8)
    (newRest : List (Option UInt8)) :
    ∀ (oldBytes : List (Option UInt8)) (offset : Nat),
      offset < oldBytes.length →
      get? (spliceOptionBytesAt offset oldBytes (b :: newRest)) offset = some b
  | [], _, h => nomatch h
  | _ :: _, 0, _ => rfl
  | _ :: rest, offset + 1, h =>
    spliceOptionBytesAt_get?_written b newRest rest offset
      (Nat.lt_of_succ_lt_succ h)

/-- Bytes strictly before the write offset are untouched. -/
theorem spliceOptionBytesAt_get?_before (newBytes : List (Option UInt8)) :
    ∀ (oldBytes : List (Option UInt8)) (offset i : Nat),
      i < offset →
      get? (spliceOptionBytesAt offset oldBytes newBytes) i = get? oldBytes i
  | [], _, _, _ => rfl
  | _ :: _, 0, _, h => nomatch h
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: rest, offset + 1, i + 1, h =>
    spliceOptionBytesAt_get?_before newBytes rest offset i
      (Nat.lt_of_succ_lt_succ h)

/-- Full in-range read-back: every byte at `offset + k` within both `newBytes`
and `oldBytes` reads back `get? newBytes k`. -/
theorem spliceOptionBytesAt_get?_in_range :
    ∀ (oldBytes newBytes : List (Option UInt8)) (offset k : Nat),
      k < newBytes.length →
      offset + k < oldBytes.length →
      get? (spliceOptionBytesAt offset oldBytes newBytes) (offset + k) =
        get? newBytes k
  | [], _, _, _, _, hLt => nomatch hLt
  | _ :: _, [], _, _, hK, _ => nomatch hK
  | _ :: _, _ :: _, 0, 0, _, _ => rfl
  | _ :: restOld, _ :: restNew, 0, k + 1, hK, hLt => by
    rw [Nat.zero_add] at hLt ⊢
    have hLt' : 0 + k < restOld.length := by
      rw [Nat.zero_add]
      exact Nat.lt_of_succ_lt_succ hLt
    have ih := spliceOptionBytesAt_get?_in_range restOld restNew 0 k
      (Nat.lt_of_succ_lt_succ hK) hLt'
    rw [Nat.zero_add] at ih
    exact ih
  | _ :: restOld, newBytes, offset + 1, k, hK, hLt => by
    have hAdd : offset + 1 + k = (offset + k) + 1 := by
      rw [Nat.add_comm (offset + 1) k, Nat.add_succ, Nat.add_comm k offset]
    rw [hAdd] at hLt ⊢
    exact spliceOptionBytesAt_get?_in_range restOld newBytes offset k hK
      (Nat.lt_of_succ_lt_succ hLt)

/-- Bytes at or after `offset + newBytes.length` are untouched. -/
theorem spliceOptionBytesAt_get?_after :
    ∀ (oldBytes newBytes : List (Option UInt8)) (offset i : Nat),
      offset + newBytes.length ≤ i →
      get? (spliceOptionBytesAt offset oldBytes newBytes) i = get? oldBytes i
  | [], _, _, _, _ => rfl
  | o :: restOld, [], 0, i, _ => by
    rw [spliceOptionBytesAt_cons_zero_nil]
  | _ :: restOld, _ :: restNew, 0, 0, hGe => by
    rw [Nat.zero_add] at hGe
    exact False.elim (Nat.not_lt_of_ge hGe (Nat.zero_lt_succ _))
  | _ :: restOld, _ :: restNew, 0, i + 1, hGe => by
    have hLe : 0 + restNew.length ≤ i := by
      rw [Nat.zero_add] at hGe ⊢
      exact Nat.le_of_succ_le_succ hGe
    exact spliceOptionBytesAt_get?_after restOld restNew 0 i hLe
  | _ :: restOld, newBytes, offset + 1, 0, hGe => by
    have hPos : 0 < offset + 1 + newBytes.length := by
      rw [Nat.add_comm (offset + 1) newBytes.length, Nat.add_succ]
      exact Nat.zero_lt_succ _
    exact False.elim (Nat.not_lt_of_ge hGe hPos)
  | _ :: restOld, newBytes, offset + 1, i + 1, hGe => by
    have hAdd :
        offset + 1 + newBytes.length = (offset + newBytes.length) + 1 := by
      rw [Nat.add_comm (offset + 1) newBytes.length, Nat.add_succ,
        Nat.add_comm newBytes.length offset]
    rw [hAdd] at hGe
    exact spliceOptionBytesAt_get?_after restOld newBytes offset i
      (Nat.le_of_succ_le_succ hGe)

/-- Computable checked byte write into a mutable global `CapturedAllocation`
in `m.globals`: checks existence, `.mut` mutability, alignment, and bounds,
then replaces the allocation via `replaceGlobalAlloc`. -/
def writeGlobalAllocBytesV2026 (m : Memory) (aid : AllocId) (offset : Nat)
    (newBytes : List (Option UInt8)) : Option Memory :=
  match lookupGlobalAlloc m.globals aid with
  | none => none
  | some alloc =>
    match alloc.mutability with
    | .not => none
    | .mut =>
      match Nat.ble (Nat.add offset newBytes.length) alloc.bytes.length with
      | false => none
      | true =>
        let alignOk : Bool :=
          match Nat.beq alloc.align.bytes 0 with
          | true => false
          | false => Nat.beq (Nat.mod offset alloc.align.bytes) 0
        match alignOk with
        | false => none
        | true =>
          let alloc' : CapturedAllocation :=
            { alloc with
              bytes := spliceOptionBytesAt offset alloc.bytes newBytes }
          some { m with globals := replaceGlobalAlloc alloc' m.globals }

/-- Global byte writes preserve the exact global allocation-id list. -/
theorem writeGlobalAllocBytes_allocIds_eq {m m' : Memory} {aid offset : Nat}
    {newBytes : List (Option UInt8)}
    (h : writeGlobalAllocBytesV2026 m aid offset newBytes = some m') :
    allocIdsOfGlobals m'.globals = allocIdsOfGlobals m.globals := by
  unfold writeGlobalAllocBytesV2026 at h
  cases hL : lookupGlobalAlloc m.globals aid with
  | none => rw [hL] at h; cases h
  | some alloc =>
    rw [hL] at h
    dsimp only at h
    cases hMut : alloc.mutability with
    | not => rw [hMut] at h; cases h
    | «mut» =>
      rw [hMut] at h
      dsimp only at h
      cases hBnd : Nat.ble (Nat.add offset newBytes.length) alloc.bytes.length with
      | false => rw [hBnd] at h; cases h
      | true =>
        rw [hBnd] at h
        dsimp only at h
        cases hAl :
            (match Nat.beq alloc.align.bytes 0 with
             | true => false
             | false => Nat.beq (Nat.mod offset alloc.align.bytes) 0) with
        | false => rw [hAl] at h; cases h
        | true =>
          rw [hAl] at h
          cases h
          exact allocIdsOfGlobals_replaceGlobalAlloc _ m.globals

/-- Global byte writes preserve membership of all global allocation ids in
`ids` and preserve `FramedMemV2026 W` whenever `W aid`. -/
theorem writeGlobalAllocBytes_allocIds {ids : List AllocId}
    {W : AllocId → Prop} {m m' : Memory} {aid offset : Nat}
    {newBytes : List (Option UInt8)}
    (h : writeGlobalAllocBytesV2026 m aid offset newBytes = some m')
    (hW : W aid)
    (hm : ∀ b, b ∈ m.globals → b.allocId ∈ ids) :
    (∀ b, b ∈ m'.globals → b.allocId ∈ ids) ∧ FramedMemV2026 W m m' := by
  unfold writeGlobalAllocBytesV2026 at h
  cases hL : lookupGlobalAlloc m.globals aid with
  | none => rw [hL] at h; cases h
  | some alloc =>
    rw [hL] at h
    dsimp only at h
    have hId : alloc.allocId = aid := lookupGlobalAlloc_allocId_eq hL
    cases hMut : alloc.mutability with
    | not => rw [hMut] at h; cases h
    | «mut» =>
      rw [hMut] at h
      dsimp only at h
      cases hBnd : Nat.ble (Nat.add offset newBytes.length) alloc.bytes.length with
      | false => rw [hBnd] at h; cases h
      | true =>
        rw [hBnd] at h
        dsimp only at h
        cases hAl :
            (match Nat.beq alloc.align.bytes 0 with
             | true => false
             | false => Nat.beq (Nat.mod offset alloc.align.bytes) 0) with
        | false => rw [hAl] at h; cases h
        | true =>
          rw [hAl] at h
          cases h
          refine ⟨mem_replaceGlobalAlloc_ids hm, ?_⟩
          exact FramedMemV2026.of_replaceGlobalAlloc m _ (hId.symm ▸ hW)

/-- Negative check: `writeGlobalAllocBytesV2026` rejects writes to an unmapped
allocation id. -/
theorem writeGlobalAllocBytes_rejects_missing {m : Memory} {aid offset : Nat}
    {newBytes : List (Option UInt8)}
    (hNone : lookupGlobalAlloc m.globals aid = none) :
    writeGlobalAllocBytesV2026 m aid offset newBytes = none := by
  unfold writeGlobalAllocBytesV2026
  rw [hNone]

/-- Negative check: `writeGlobalAllocBytesV2026` rejects writes to an immutable
(`.not`) global allocation. -/
theorem writeGlobalAllocBytes_rejects_immutable {m : Memory} {aid offset : Nat}
    {alloc : CapturedAllocation} {newBytes : List (Option UInt8)}
    (hL : lookupGlobalAlloc m.globals aid = some alloc)
    (hImm : alloc.mutability = .not) :
    writeGlobalAllocBytesV2026 m aid offset newBytes = none := by
  unfold writeGlobalAllocBytesV2026
  rw [hL]
  dsimp only
  rw [hImm]

/-- Negative check: `writeGlobalAllocBytesV2026` rejects out-of-bounds writes
whose end offset exceeds `alloc.bytes.length`. -/
theorem writeGlobalAllocBytes_rejects_oob {m : Memory} {aid offset : Nat}
    {alloc : CapturedAllocation} {newBytes : List (Option UInt8)}
    (hL : lookupGlobalAlloc m.globals aid = some alloc)
    (hOob : alloc.bytes.length < Nat.add offset newBytes.length) :
    writeGlobalAllocBytesV2026 m aid offset newBytes = none := by
  unfold writeGlobalAllocBytesV2026
  rw [hL]
  dsimp only
  cases alloc.mutability with
  | not => rfl
  | «mut» =>
    dsimp only
    have hBleF :
        Nat.ble (Nat.add offset newBytes.length) alloc.bytes.length = false := by
      cases hB : Nat.ble (Nat.add offset newBytes.length) alloc.bytes.length with
      | false => rfl
      | true =>
        exact False.elim
          (Nat.not_lt_of_ge ((nat_ble_iff _ _).mp hB) hOob)
    rw [hBleF]

/-- Negative check: `writeGlobalAllocBytesV2026` rejects zero-alignment or
misaligned writes. -/
theorem writeGlobalAllocBytes_rejects_unaligned {m : Memory} {aid offset : Nat}
    {alloc : CapturedAllocation} {newBytes : List (Option UInt8)}
    (hL : lookupGlobalAlloc m.globals aid = some alloc)
    (hBad : alloc.align.bytes = 0 ∨ Nat.mod offset alloc.align.bytes ≠ 0) :
    writeGlobalAllocBytesV2026 m aid offset newBytes = none := by
  unfold writeGlobalAllocBytesV2026
  rw [hL]
  dsimp only
  cases alloc.mutability with
  | not => rfl
  | «mut» =>
    dsimp only
    cases Nat.ble (Nat.add offset newBytes.length) alloc.bytes.length with
    | false => rfl
    | true =>
      dsimp only
      cases hBad with
      | inl hZ => rw [hZ]
      | inr hModNe =>
        cases hZ : Nat.beq alloc.align.bytes 0 with
        | true => rfl
        | false =>
          dsimp only
          rw [nat_beq_false_of_ne_v2026 hModNe]

/-- Exact effect of a successful global byte write: the target allocation is
mutable, aligned (`alloc.align.bytes ≠ 0` and `offset % alloc.align.bytes = 0`),
and in-bounds; it resolves afterwards to itself with only its bytes spliced
(same id, alignment, mutability, and relocations), every other allocation id
resolves verbatim, and all 13 non-`globals` `Memory` fields are untouched. -/
theorem writeGlobalAllocBytes_exact {m m' : Memory} {aid offset : Nat}
    {newBytes : List (Option UInt8)}
    (h : writeGlobalAllocBytesV2026 m aid offset newBytes = some m') :
    ∃ alloc,
      lookupGlobalAlloc m.globals aid = some alloc ∧
      alloc.mutability = .mut ∧
      Nat.add offset newBytes.length ≤ alloc.bytes.length ∧
      alloc.align.bytes ≠ 0 ∧
      Nat.mod offset alloc.align.bytes = 0 ∧
      lookupGlobalAlloc m'.globals aid =
        some { alloc with
          bytes := spliceOptionBytesAt offset alloc.bytes newBytes } ∧
      (∀ aid', aid' ≠ aid →
        lookupGlobalAlloc m'.globals aid' = lookupGlobalAlloc m.globals aid') ∧
      m' = { m with globals := m'.globals } := by
  unfold writeGlobalAllocBytesV2026 at h
  cases hL : lookupGlobalAlloc m.globals aid with
  | none => rw [hL] at h; cases h
  | some alloc =>
    rw [hL] at h
    dsimp only at h
    have hId : alloc.allocId = aid := lookupGlobalAlloc_allocId_eq hL
    subst hId
    cases hMut : alloc.mutability with
    | not => rw [hMut] at h; cases h
    | «mut» =>
      rw [hMut] at h
      dsimp only at h
      cases hBnd : Nat.ble (Nat.add offset newBytes.length) alloc.bytes.length with
      | false => rw [hBnd] at h; cases h
      | true =>
        rw [hBnd] at h
        dsimp only at h
        cases hAl0 : Nat.beq alloc.align.bytes 0 with
        | true => rw [hAl0] at h; cases h
        | false =>
          rw [hAl0] at h
          dsimp only at h
          cases hMod : Nat.beq (Nat.mod offset alloc.align.bytes) 0 with
          | false => rw [hMod] at h; cases h
          | true =>
            rw [hMod] at h
            cases h
            have hAlNe : alloc.align.bytes ≠ 0 := fun hZ => by
              rw [hZ] at hAl0
              cases hAl0
            have hModEq : Nat.mod offset alloc.align.bytes = 0 :=
              Nat.eq_of_beq_eq_true hMod
            refine ⟨alloc, rfl, hMut, (nat_ble_iff _ _).mp hBnd, hAlNe, hModEq,
              ?_,
              fun aid' hNe =>
                lookupGlobalAlloc_replace_ne
                  (a' := { alloc with
                    bytes := spliceOptionBytesAt offset alloc.bytes newBytes
                    mutability := .mut })
                  (fun hEq => hNe hEq.symm) m.globals,
              rfl⟩
            rw [hMut]
            exact lookupGlobalAlloc_replace_eq
              (a' := { alloc with
                bytes := spliceOptionBytesAt offset alloc.bytes newBytes
                mutability := .mut })
              hL

/-- Positive introduction / completeness for `writeGlobalAllocBytesV2026`:
whenever the target allocation exists, is mutable, has non-zero alignment
dividing `offset`, and holds the written byte window, the write succeeds and
replaces only that allocation's bytes. -/
theorem writeGlobalAllocBytes_some_of {m : Memory} {aid offset : Nat}
    {alloc : CapturedAllocation} {newBytes : List (Option UInt8)}
    (hL : lookupGlobalAlloc m.globals aid = some alloc)
    (hMut : alloc.mutability = .mut)
    (hBnd : Nat.add offset newBytes.length ≤ alloc.bytes.length)
    (hAlignNe : alloc.align.bytes ≠ 0)
    (hMod : Nat.mod offset alloc.align.bytes = 0) :
    writeGlobalAllocBytesV2026 m aid offset newBytes =
      some
        { m with
          globals :=
            replaceGlobalAlloc
              { alloc with
                bytes := spliceOptionBytesAt offset alloc.bytes newBytes }
              m.globals } := by
  unfold writeGlobalAllocBytesV2026
  rw [hL]
  dsimp only
  rw [hMut]
  dsimp only
  rw [(nat_ble_iff _ _).mpr hBnd]
  dsimp only
  rw [nat_beq_false_of_ne_v2026 hAlignNe]
  dsimp only
  have hModT : Nat.beq (Nat.mod offset alloc.align.bytes) 0 = true := by
    rw [hMod]; rfl
  rw [hModT]

/-- A successful global byte write preserves the byte length of the written
allocation. -/
theorem writeGlobalAllocBytes_length_eq {m m' : Memory} {aid offset : Nat}
    {newBytes : List (Option UInt8)}
    (h : writeGlobalAllocBytesV2026 m aid offset newBytes = some m') :
    ∃ alloc alloc',
      lookupGlobalAlloc m.globals aid = some alloc ∧
      lookupGlobalAlloc m'.globals aid = some alloc' ∧
      alloc'.bytes.length = alloc.bytes.length := by
  let ⟨alloc, hL, _, _, _, _, hL', _, _⟩ := writeGlobalAllocBytes_exact h
  exact ⟨alloc, _, hL, hL', spliceOptionBytesAt_length alloc.bytes offset newBytes⟩

/-- Byte-level read-back inside the written window of a successful
`writeGlobalAllocBytesV2026`. -/
theorem writeGlobalAllocBytes_readback_in_range {m m' : Memory}
    {aid offset k : Nat} {newBytes : List (Option UInt8)}
    (h : writeGlobalAllocBytesV2026 m aid offset newBytes = some m')
    (hK : k < newBytes.length) :
    ∃ alloc',
      lookupGlobalAlloc m'.globals aid = some alloc' ∧
      get? alloc'.bytes (offset + k) = get? newBytes k := by
  let ⟨alloc, _, _, hBnd, _, _, hL', _, _⟩ := writeGlobalAllocBytes_exact h
  have hOffLt : offset + k < alloc.bytes.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hK offset) hBnd
  refine ⟨_, hL', ?_⟩
  exact spliceOptionBytesAt_get?_in_range alloc.bytes newBytes offset k hK hOffLt

/-- Byte-level preservation strictly before the written window of a successful
`writeGlobalAllocBytesV2026`. -/
theorem writeGlobalAllocBytes_readback_before {m m' : Memory}
    {aid offset i : Nat} {newBytes : List (Option UInt8)}
    (h : writeGlobalAllocBytesV2026 m aid offset newBytes = some m')
    (hLt : i < offset) :
    ∃ alloc alloc',
      lookupGlobalAlloc m.globals aid = some alloc ∧
      lookupGlobalAlloc m'.globals aid = some alloc' ∧
      get? alloc'.bytes i = get? alloc.bytes i := by
  let ⟨alloc, hL, _, _, _, _, hL', _, _⟩ := writeGlobalAllocBytes_exact h
  exact ⟨alloc, _, hL, hL',
    spliceOptionBytesAt_get?_before newBytes alloc.bytes offset i hLt⟩

/-- Byte-level preservation at or after the written window of a successful
`writeGlobalAllocBytesV2026`. -/
theorem writeGlobalAllocBytes_readback_after {m m' : Memory}
    {aid offset i : Nat} {newBytes : List (Option UInt8)}
    (h : writeGlobalAllocBytesV2026 m aid offset newBytes = some m')
    (hGe : offset + newBytes.length ≤ i) :
    ∃ alloc alloc',
      lookupGlobalAlloc m.globals aid = some alloc ∧
      lookupGlobalAlloc m'.globals aid = some alloc' ∧
      get? alloc'.bytes i = get? alloc.bytes i := by
  let ⟨alloc, hL, _, _, _, _, hL', _, _⟩ := writeGlobalAllocBytes_exact h
  exact ⟨alloc, _, hL, hL',
    spliceOptionBytesAt_get?_after alloc.bytes newBytes offset i hGe⟩

/-- Appending a single allocation with id `n` preserves the `< n + 1` upper
bound on allocation ids. -/
theorem allocId_lt_append_single {gs : List CapturedAllocation} {n : Nat}
    {a' : CapturedAllocation}
    (hLt : ∀ a, a ∈ gs → a.allocId < n) (hId : a'.allocId = n) :
    ∀ a, a ∈ gs ++ [a'] → a.allocId < n + 1 := by
  intro a ha
  induction gs with
  | nil =>
    cases ha with
    | head _ => rw [hId]; exact Nat.lt_succ_self n
    | tail _ hNil => cases hNil
  | cons x xs ih =>
    cases ha with
    | head _ => exact Nat.lt_trans (hLt a (.head _)) (Nat.lt_succ_self n)
    | tail _ hIn => exact ih (fun y hy => hLt y (.tail _ hy)) hIn

/-- Looking up a fresh id `n` strictly above `gs` resolves to the appended
allocation `a'`. -/
theorem lookupGlobalAlloc_append_fresh_lt {gs : List CapturedAllocation}
    {n : Nat} {a' : CapturedAllocation}
    (hLt : ∀ a, a ∈ gs → a.allocId < n) (hId : a'.allocId = n) :
    lookupGlobalAlloc (gs ++ [a']) n = some a' := by
  rw [lookupGlobalAlloc_append_of_lt hLt]
  exact lookupGlobalAlloc_cons_eq (by rw [hId]; exact nat_beq_refl n)

/-- Replacing a fresh id `n` strictly above `gs` skips `gs` verbatim. -/
theorem replaceGlobalAlloc_append_fresh_lt {gs ext : List CapturedAllocation}
    {n : Nat} {a' : CapturedAllocation}
    (hLt : ∀ a, a ∈ gs → a.allocId < n) (hId : a'.allocId = n) :
    replaceGlobalAlloc a' (gs ++ ext) = gs ++ replaceGlobalAlloc a' ext :=
  replaceGlobalAlloc_append_of_lt (fun a ha => hId.symm ▸ hLt a ha)

/-- Filter `gs` to callee-allocated live mutable global allocations not
present in `callerIds` or `unliveIds` (`List.foldr`, zero `._unsafe_rec`, zero
`_sparseCasesOn`). -/
def calleeLiveGlobalAllocsV2026 (callerIds unliveIds : List AllocId) :
    List CapturedAllocation → List CapturedAllocation :=
  List.foldr
    (fun a ih =>
      let keep : Bool :=
        match a.mutability with
        | .not => false
        | .mut =>
          Bool.and (natNotElemV2026 a.allocId callerIds)
            (natNotElemV2026 a.allocId unliveIds)
      match keep with
      | true => a :: ih
      | false => ih)
    []

/-- `calleeLiveGlobalAllocsV2026` distributes over list append. -/
theorem calleeLiveGlobalAllocsV2026_append (callerIds unliveIds : List AllocId) :
    ∀ l₁ l₂ : List CapturedAllocation,
      calleeLiveGlobalAllocsV2026 callerIds unliveIds (l₁ ++ l₂) =
        calleeLiveGlobalAllocsV2026 callerIds unliveIds l₁ ++
          calleeLiveGlobalAllocsV2026 callerIds unliveIds l₂
  | [], _ => rfl
  | a :: rest, l₂ => by
    dsimp only [List.cons_append, calleeLiveGlobalAllocsV2026, List.foldr]
    cases a.mutability with
    | not => exact calleeLiveGlobalAllocsV2026_append callerIds unliveIds rest l₂
    | «mut» =>
      cases Bool.and (natNotElemV2026 a.allocId callerIds)
          (natNotElemV2026 a.allocId unliveIds) with
      | true =>
        exact congrArg (a :: ·)
          (calleeLiveGlobalAllocsV2026_append callerIds unliveIds rest l₂)
      | false =>
        exact calleeLiveGlobalAllocsV2026_append callerIds unliveIds rest l₂

/-- `calleeLiveGlobalAllocsV2026` keeps a mutable non-caller live head. -/
theorem calleeLiveGlobalAllocsV2026_cons_keep
    {callerIds unliveIds : List AllocId} {a : CapturedAllocation}
    {rest : List CapturedAllocation} (hMut : a.mutability = .mut)
    (hC : natNotElemV2026 a.allocId callerIds = true)
    (hU : natNotElemV2026 a.allocId unliveIds = true) :
    calleeLiveGlobalAllocsV2026 callerIds unliveIds (a :: rest) =
      a :: calleeLiveGlobalAllocsV2026 callerIds unliveIds rest := by
  change (match
      (match a.mutability with
       | .not => false
       | .mut =>
         Bool.and (natNotElemV2026 a.allocId callerIds)
           (natNotElemV2026 a.allocId unliveIds)) with
    | true => a :: calleeLiveGlobalAllocsV2026 callerIds unliveIds rest
    | false => calleeLiveGlobalAllocsV2026 callerIds unliveIds rest) = _
  rw [hMut, hC, hU]
  rfl

/-- `calleeLiveGlobalAllocsV2026` drops a caller-owned head allocation. -/
theorem calleeLiveGlobalAllocsV2026_cons_caller
    {callerIds unliveIds : List AllocId} {a : CapturedAllocation}
    {rest : List CapturedAllocation}
    (hC : natNotElemV2026 a.allocId callerIds = false) :
    calleeLiveGlobalAllocsV2026 callerIds unliveIds (a :: rest) =
      calleeLiveGlobalAllocsV2026 callerIds unliveIds rest := by
  change (match
      (match a.mutability with
       | .not => false
       | .mut =>
         Bool.and (natNotElemV2026 a.allocId callerIds)
           (natNotElemV2026 a.allocId unliveIds)) with
    | true => a :: calleeLiveGlobalAllocsV2026 callerIds unliveIds rest
    | false => calleeLiveGlobalAllocsV2026 callerIds unliveIds rest) = _
  cases a.mutability with
  | not => rfl
  | «mut» => rw [hC]; rfl

/-- `calleeLiveGlobalAllocsV2026` drops an immutable (`.not`) head entry. -/
theorem calleeLiveGlobalAllocsV2026_cons_immutable
    {callerIds unliveIds : List AllocId} {a : CapturedAllocation}
    {rest : List CapturedAllocation} (hImm : a.mutability = .not) :
    calleeLiveGlobalAllocsV2026 callerIds unliveIds (a :: rest) =
      calleeLiveGlobalAllocsV2026 callerIds unliveIds rest := by
  change (match
      (match a.mutability with
       | .not => false
       | .mut =>
         Bool.and (natNotElemV2026 a.allocId callerIds)
           (natNotElemV2026 a.allocId unliveIds)) with
    | true => a :: calleeLiveGlobalAllocsV2026 callerIds unliveIds rest
    | false => calleeLiveGlobalAllocsV2026 callerIds unliveIds rest) = _
  rw [hImm]

/-- `calleeLiveGlobalAllocsV2026` drops an unlive head allocation. -/
theorem calleeLiveGlobalAllocsV2026_cons_unlive
    {callerIds unliveIds : List AllocId} {a : CapturedAllocation}
    {rest : List CapturedAllocation}
    (hU : natNotElemV2026 a.allocId unliveIds = false) :
    calleeLiveGlobalAllocsV2026 callerIds unliveIds (a :: rest) =
      calleeLiveGlobalAllocsV2026 callerIds unliveIds rest := by
  change (match
      (match a.mutability with
       | .not => false
       | .mut =>
         Bool.and (natNotElemV2026 a.allocId callerIds)
           (natNotElemV2026 a.allocId unliveIds)) with
    | true => a :: calleeLiveGlobalAllocsV2026 callerIds unliveIds rest
    | false => calleeLiveGlobalAllocsV2026 callerIds unliveIds rest) = _
  cases a.mutability with
  | not => rfl
  | «mut» =>
    rw [hU, Bool.and_false]

/-- If every allocation id in `gs` already belongs to `callerIds`, then
`calleeLiveGlobalAllocsV2026` returns `[]`. -/
theorem calleeLiveGlobalAllocsV2026_nil_of_sub
    {callerIds unliveIds : List AllocId} :
    ∀ {gs : List CapturedAllocation},
      (∀ a, a ∈ gs → a.allocId ∈ callerIds) →
      calleeLiveGlobalAllocsV2026 callerIds unliveIds gs = []
  | [], _ => rfl
  | a :: rest, hSub => by
    rw [calleeLiveGlobalAllocsV2026_cons_caller
      (natNotElemV2026_eq_false_of_mem (hSub a (.head _)))]
    exact calleeLiveGlobalAllocsV2026_nil_of_sub
      (fun x hx => hSub x (.tail _ hx))

/-- Exact membership characterization of `calleeLiveGlobalAllocsV2026`: an
allocation survives the filter iff it belongs to `gs`, is mutable (`.mut`), and
its `allocId` appears in neither `callerIds` nor `unliveIds`. -/
theorem mem_calleeLiveGlobalAllocsV2026_iff
    {callerIds unliveIds : List AllocId} {a : CapturedAllocation} :
    ∀ {gs : List CapturedAllocation},
      a ∈ calleeLiveGlobalAllocsV2026 callerIds unliveIds gs ↔
        a ∈ gs ∧ a.mutability = .mut ∧
        (∀ x, x ∈ callerIds → x ≠ a.allocId) ∧
        (∀ x, x ∈ unliveIds → x ≠ a.allocId)
  | [] =>
    Iff.intro
      (fun h => by cases h)
      (fun ⟨hIn, _, _, _⟩ => by cases hIn)
  | g :: rest => by
    have ih := mem_calleeLiveGlobalAllocsV2026_iff
      (callerIds := callerIds) (unliveIds := unliveIds) (a := a) (gs := rest)
    cases hMut : g.mutability with
    | not =>
      rw [calleeLiveGlobalAllocsV2026_cons_immutable hMut]
      refine Iff.intro (fun h => ?_) (fun ⟨hIn, hAMut, hC, hU⟩ => ?_)
      · let ⟨hR, hAMut, hC, hU⟩ := ih.mp h
        exact ⟨.tail g hR, hAMut, hC, hU⟩
      · cases hIn with
        | head _ => rw [hAMut] at hMut; cases hMut
        | tail _ hR => exact ih.mpr ⟨hR, hAMut, hC, hU⟩
    | «mut» =>
      cases hNC : natNotElemV2026 g.allocId callerIds with
      | false =>
        rw [calleeLiveGlobalAllocsV2026_cons_caller hNC]
        refine Iff.intro (fun h => ?_) (fun ⟨hIn, hAMut, hC, hU⟩ => ?_)
        · let ⟨hR, hAMut, hC, hU⟩ := ih.mp h
          exact ⟨.tail g hR, hAMut, hC, hU⟩
        · cases hIn with
          | head _ =>
            have hT := (natNotElemV2026_iff_forall_ne a.allocId callerIds).mpr hC
            rw [hT] at hNC; cases hNC
          | tail _ hR => exact ih.mpr ⟨hR, hAMut, hC, hU⟩
      | true =>
        cases hNU : natNotElemV2026 g.allocId unliveIds with
        | false =>
          rw [calleeLiveGlobalAllocsV2026_cons_unlive hNU]
          refine Iff.intro (fun h => ?_) (fun ⟨hIn, hAMut, hC, hU⟩ => ?_)
          · let ⟨hR, hAMut, hC, hU⟩ := ih.mp h
            exact ⟨.tail g hR, hAMut, hC, hU⟩
          · cases hIn with
            | head _ =>
              have hT := (natNotElemV2026_iff_forall_ne a.allocId unliveIds).mpr hU
              rw [hT] at hNU; cases hNU
            | tail _ hR => exact ih.mpr ⟨hR, hAMut, hC, hU⟩
        | true =>
          rw [calleeLiveGlobalAllocsV2026_cons_keep hMut hNC hNU]
          refine Iff.intro (fun h => ?_) (fun ⟨hIn, hAMut, hC, hU⟩ => ?_)
          · cases h with
            | head _ =>
              exact ⟨.head _, hMut,
                (natNotElemV2026_iff_forall_ne a.allocId callerIds).mp hNC,
                (natNotElemV2026_iff_forall_ne a.allocId unliveIds).mp hNU⟩
            | tail _ hR =>
              let ⟨hInR, hAMut, hC, hU⟩ := ih.mp hR
              exact ⟨.tail g hInR, hAMut, hC, hU⟩
          · cases hIn with
            | head _ => exact .head _
            | tail _ hR => exact .tail g (ih.mpr ⟨hR, hAMut, hC, hU⟩)

/-! ## Part IV: Single-Frame Stepping & Deterministic Outcome Uniqueness -/

/-- Explicit predicate for a single-frame entry root `MachineState`
(`callStack = []` and `activeCallee = none`). -/
def IsSingleFrameV2026 (s : MachineState) : Prop :=
  s.memory.callStack = [] ∧ s.memory.activeCallee = none

/-- Resumable root-frame predicate for `body`: `callStack = []` and
`activeCallee` is either `none` (initial entry) or `some body` (after an
inlined callee returns to the root frame). -/
def IsRootFrameV2026 (body : CapturedMir) (s : MachineState) : Prop :=
  s.memory.callStack = [] ∧
    (s.memory.activeCallee = none ∨ s.memory.activeCallee = some body)

theorem IsSingleFrameV2026.toRoot {s : MachineState}
    (h : IsSingleFrameV2026 s) (body : CapturedMir) :
    IsRootFrameV2026 body s :=
  ⟨h.1, Or.inl h.2⟩

theorem IsRootFrameV2026.activeBody_eq {body : CapturedMir}
    {s : MachineState} (h : IsRootFrameV2026 body s) :
    activeBodyV2026 body s = body := by
  unfold activeBodyV2026
  cases h.2 with
  | inl hNone => rw [hNone]; rfl
  | inr hSome => rw [hSome]; rfl

/-- Total computable check identifying call / tail-call / drop terminators that
may push a callee frame (zero `_sparseCasesOn`). -/
def isCallTerminatorV2026 : TerminatorKind → Bool
  | .goto _ => false
  | .switchInt _ _ => false
  | .unwindResume => false
  | .unwindTerminate => false
  | .return_ => false
  | .unreachable => false
  | .drop _ _ _ => true
  | .call _ _ _ _ _ => true
  | .tailCall _ _ => true
  | .assert _ _ _ _ => false
  | .inlineAsm _ _ _ => false

/-- Root-frame statement step over an explicit `s : MachineState` satisfying
`IsRootFrameV2026 body s` (valid both at initial entry and after callee
return). -/
theorem v2026Step_stmt_root {body : CapturedMir} {bb : BasicBlockData}
    {s : MachineState} {stmt : Statement}
    (hRoot : IsRootFrameV2026 body s)
    (hPhase : isSupportedPhaseV2026 body.phase = true)
    (hBB : get? body.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = some stmt) :
    v2026Step body s =
      ofV2026MirStepNode (evalStmt s stmt body.localDecls body.layouts) :=
  v2026Step_stmt hRoot.activeBody_eq hPhase hBB hStmt

/-- Single-frame statement step over an explicit `s : MachineState` with
`s.memory.callStack = []` and `s.memory.activeCallee = none`. -/
theorem v2026Step_stmt_single {body : CapturedMir} {bb : BasicBlockData}
    {s : MachineState} {stmt : Statement}
    (hSingle : IsSingleFrameV2026 s)
    (hPhase : isSupportedPhaseV2026 body.phase = true)
    (hBB : get? body.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = some stmt) :
    v2026Step body s =
      ofV2026MirStepNode (evalStmt s stmt body.localDecls body.layouts) :=
  v2026Step_stmt_root (hSingle.toRoot body) hPhase hBB hStmt

/-- Root-frame terminator step over an explicit `s : MachineState` satisfying
`IsRootFrameV2026 body s`. -/
theorem v2026Step_term_root {body : CapturedMir} {bb : BasicBlockData}
    {s : MachineState}
    (hRoot : IsRootFrameV2026 body s)
    (hPhase : isSupportedPhaseV2026 body.phase = true)
    (hBB : get? body.basicBlocks s.frame.blockIdx = some bb)
    (hEnd : s.frame.stmtIdx = length bb.statements) :
    v2026Step body s =
      ofV2026MirStepNode (evalTerminator s bb.terminator (some body)) := by
  have hNone : get? bb.statements s.frame.stmtIdx = none := by
    rw [hEnd]
    exact seqGet?_length_none bb.statements
  have hBeq : Nat.beq s.frame.stmtIdx (length bb.statements) = true := by
    rw [hEnd]
    exact nat_beq_refl (length bb.statements)
  exact v2026Step_term hRoot.activeBody_eq hPhase hBB hNone hBeq

/-- Single-frame terminator step over an explicit `s : MachineState` with
`s.memory.callStack = []` and `s.memory.activeCallee = none`. -/
theorem v2026Step_term_single {body : CapturedMir} {bb : BasicBlockData}
    {s : MachineState}
    (hSingle : IsSingleFrameV2026 s)
    (hPhase : isSupportedPhaseV2026 body.phase = true)
    (hBB : get? body.basicBlocks s.frame.blockIdx = some bb)
    (hEnd : s.frame.stmtIdx = length bb.statements) :
    v2026Step body s =
      ofV2026MirStepNode (evalTerminator s bb.terminator (some body)) :=
  v2026Step_term_root (hSingle.toRoot body) hPhase hBB hEnd

/-- Non-call, non-drop terminators in a root frame (`callStack = []`) never
push a callee frame and leave `s.memory` verbatim on any `.step` transition
(hence preserve both `IsSingleFrameV2026` and `IsRootFrameV2026`). -/
theorem v2026Step_nonCall_step_preserves_memory {body : CapturedMir}
    {bb : BasicBlockData} {s s' : MachineState}
    (hRoot : IsRootFrameV2026 body s)
    (hPhase : isSupportedPhaseV2026 body.phase = true)
    (hBB : get? body.basicBlocks s.frame.blockIdx = some bb)
    (hEnd : s.frame.stmtIdx = length bb.statements)
    (hNotCall : isCallTerminatorV2026 bb.terminator.kind = false)
    (hStep : v2026Step body s = .step s') :
    s'.memory = s.memory := by
  rw [v2026Step_term_root hRoot hPhase hBB hEnd] at hStep
  unfold evalTerminator at hStep
  cases hKind : bb.terminator.kind with
  | goto target =>
    rw [hKind] at hStep
    dsimp only [ofV2026MirStepNode, MirStepNode.step] at hStep
    injection hStep with hEq
    rw [← hEq]
  | switchInt discr targets =>
    rw [hKind] at hStep
    dsimp only at hStep
    cases hEv : evalOperandWithBodyCast s.frame.locals discr s.memory.borrows
        s.memory.globals body.layouts s.memory.callerLocals
        (bodyLocalDeclsOf (some body)) s.memory.callStack with
    | ub => rw [hEv] at hStep; cases hStep
    | unsupported => rw [hEv] at hStep; cases hStep
    | ok v ls' =>
      rw [hEv] at hStep
      cases v with
      | scalar sc =>
        dsimp only [ofV2026MirStepNode, MirStepNode.emitStep] at hStep
        injection hStep with hEq
        rw [← hEq]
      | unit => cases hStep
      | ptr _ _ => cases hStep
      | aggregate _ _ => cases hStep
      | uninit => cases hStep
  | unwindResume =>
    rw [hKind] at hStep
    dsimp only at hStep
    rw [hRoot.1] at hStep
    dsimp only [unwindFromCallStack] at hStep
    cases hCeil : s.memory.rootUnwindCeiling <;> (rw [hCeil] at hStep; cases hStep)
  | unwindTerminate =>
    rw [hKind] at hStep
    cases hStep
  | return_ =>
    rw [hKind] at hStep
    dsimp only at hStep
    cases hGet : get? s.frame.locals 0 with
    | none => rw [hGet] at hStep; cases hStep
    | some sl =>
      rw [hGet] at hStep
      cases sl with
      | dead => cases hStep
      | uninit => cases hStep
      | init rv =>
        cases hProt : hasFrameDeallocProtectorConflict s.memory.borrows
            s.memory.activeProtectors (length s.memory.callStack)
            (length s.frame.locals) with
        | true => rw [hProt] at hStep; cases hStep
        | false =>
          rw [hProt] at hStep
          dsimp only at hStep
          rw [hRoot.1] at hStep
          cases hUn : valueContainsUninit rv with
          | true => rw [hUn] at hStep; cases hStep
          | false => rw [hUn] at hStep; cases hStep
  | unreachable =>
    rw [hKind] at hStep
    cases hStep
  | drop _ _ _ =>
    rw [hKind] at hNotCall
    cases hNotCall
  | call _ _ _ _ _ =>
    rw [hKind] at hNotCall
    cases hNotCall
  | tailCall _ _ =>
    rw [hKind] at hNotCall
    cases hNotCall
  | assert cond expected target unwind =>
    rw [hKind] at hStep
    dsimp only at hStep
    cases hEv : evalOperandWithBodyCast s.frame.locals cond s.memory.borrows
        s.memory.globals body.layouts s.memory.callerLocals
        (bodyLocalDeclsOf (some body)) s.memory.callStack with
    | ub => rw [hEv] at hStep; cases hStep
    | unsupported => rw [hEv] at hStep; cases hStep
    | ok v ls' =>
      rw [hEv] at hStep
      cases v with
      | scalar sc =>
        dsimp only at hStep
        cases expected with
        | true =>
          dsimp only at hStep
          cases hBeq : Nat.beq sc.bits 1 with
          | true =>
            rw [hBeq] at hStep
            dsimp only [ofV2026MirStepNode, MirStepNode.step] at hStep
            injection hStep with hEq
            rw [← hEq]
          | false =>
            rw [hBeq] at hStep
            cases unwind with
            | unreachable => cases hStep
            | terminate => cases hStep
            | continue_ =>
              dsimp only [applyUnwindAction] at hStep
              rw [hRoot.1] at hStep
              dsimp only [unwindFromCallStack] at hStep
              cases hCeil : s.memory.rootUnwindCeiling <;> (rw [hCeil] at hStep; cases hStep)
            | cleanup cleanupBb =>
              dsimp only [applyUnwindAction, ofV2026MirStepNode,
                MirStepNode.step] at hStep
              injection hStep with hEq
              rw [← hEq]
        | false =>
          dsimp only at hStep
          cases hBeq : Nat.beq sc.bits 0 with
          | true =>
            rw [hBeq] at hStep
            dsimp only [ofV2026MirStepNode, MirStepNode.step] at hStep
            injection hStep with hEq
            rw [← hEq]
          | false =>
            rw [hBeq] at hStep
            cases unwind with
            | unreachable => cases hStep
            | terminate => cases hStep
            | continue_ =>
              dsimp only [applyUnwindAction] at hStep
              rw [hRoot.1] at hStep
              dsimp only [unwindFromCallStack] at hStep
              cases hCeil : s.memory.rootUnwindCeiling <;> (rw [hCeil] at hStep; cases hStep)
            | cleanup cleanupBb =>
              dsimp only [applyUnwindAction, ofV2026MirStepNode,
                MirStepNode.step] at hStep
              injection hStep with hEq
              rw [← hEq]
      | unit => cases hStep
      | ptr _ _ => cases hStep
      | aggregate _ _ => cases hStep
      | uninit => cases hStep
  | inlineAsm _ _ _ =>
    rw [hKind] at hStep
    cases hStep

/-- Non-call, non-drop terminators preserve `IsRootFrameV2026`. -/
theorem v2026Step_nonCall_step_preserves_isRootFrame {body : CapturedMir}
    {bb : BasicBlockData} {s s' : MachineState}
    (hRoot : IsRootFrameV2026 body s)
    (hPhase : isSupportedPhaseV2026 body.phase = true)
    (hBB : get? body.basicBlocks s.frame.blockIdx = some bb)
    (hEnd : s.frame.stmtIdx = length bb.statements)
    (hNotCall : isCallTerminatorV2026 bb.terminator.kind = false)
    (hStep : v2026Step body s = .step s') :
    IsRootFrameV2026 body s' := by
  have hMem :=
    v2026Step_nonCall_step_preserves_memory hRoot hPhase hBB hEnd hNotCall hStep
  exact ⟨by rw [hMem]; exact hRoot.1, by rw [hMem]; exact hRoot.2⟩

/-- Non-call, non-drop terminators preserve `IsSingleFrameV2026`. -/
theorem v2026Step_nonCall_step_preserves_isSingleFrame {body : CapturedMir}
    {bb : BasicBlockData} {s s' : MachineState}
    (hSingle : IsSingleFrameV2026 s)
    (hPhase : isSupportedPhaseV2026 body.phase = true)
    (hBB : get? body.basicBlocks s.frame.blockIdx = some bb)
    (hEnd : s.frame.stmtIdx = length bb.statements)
    (hNotCall : isCallTerminatorV2026 bb.terminator.kind = false)
    (hStep : v2026Step body s = .step s') :
    IsSingleFrameV2026 s' := by
  have hMem :=
    v2026Step_nonCall_step_preserves_memory (hSingle.toRoot body) hPhase hBB
      hEnd hNotCall hStep
  exact ⟨by rw [hMem]; exact hSingle.1, by rw [hMem]; exact hSingle.2⟩

/-- Seal a root-frame statement step directly into `StepShieldV2026`. -/
theorem StepShieldV2026.of_stmt_root {body : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {stmt : Statement}
    {r : StepResult MachineState MirOutcome V2026StepFault}
    (hRoot : IsRootFrameV2026 body s)
    (hPhase : isSupportedPhaseV2026 body.phase = true)
    (hBB : get? body.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = some stmt)
    (hEval : ofV2026MirStepNode
      (evalStmt s stmt body.localDecls body.layouts) = r) :
    StepShieldV2026 body s r :=
  StepShieldV2026.seal
    ((v2026Step_stmt_root hRoot hPhase hBB hStmt).trans hEval)

/-- Seal a single-frame statement step directly into `StepShieldV2026`. -/
theorem StepShieldV2026.of_stmt_single {body : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {stmt : Statement}
    {r : StepResult MachineState MirOutcome V2026StepFault}
    (hSingle : IsSingleFrameV2026 s)
    (hPhase : isSupportedPhaseV2026 body.phase = true)
    (hBB : get? body.basicBlocks s.frame.blockIdx = some bb)
    (hStmt : get? bb.statements s.frame.stmtIdx = some stmt)
    (hEval : ofV2026MirStepNode
      (evalStmt s stmt body.localDecls body.layouts) = r) :
    StepShieldV2026 body s r :=
  StepShieldV2026.of_stmt_root (hSingle.toRoot body) hPhase hBB hStmt hEval

/-- Seal a root-frame terminator step directly into `StepShieldV2026`. -/
theorem StepShieldV2026.of_term_root {body : CapturedMir}
    {bb : BasicBlockData} {s : MachineState}
    {r : StepResult MachineState MirOutcome V2026StepFault}
    (hRoot : IsRootFrameV2026 body s)
    (hPhase : isSupportedPhaseV2026 body.phase = true)
    (hBB : get? body.basicBlocks s.frame.blockIdx = some bb)
    (hEnd : s.frame.stmtIdx = length bb.statements)
    (hEval : ofV2026MirStepNode
      (evalTerminator s bb.terminator (some body)) = r) :
    StepShieldV2026 body s r :=
  StepShieldV2026.seal
    ((v2026Step_term_root hRoot hPhase hBB hEnd).trans hEval)

/-- Seal a single-frame terminator step directly into `StepShieldV2026`. -/
theorem StepShieldV2026.of_term_single {body : CapturedMir}
    {bb : BasicBlockData} {s : MachineState}
    {r : StepResult MachineState MirOutcome V2026StepFault}
    (hSingle : IsSingleFrameV2026 s)
    (hPhase : isSupportedPhaseV2026 body.phase = true)
    (hBB : get? body.basicBlocks s.frame.blockIdx = some bb)
    (hEnd : s.frame.stmtIdx = length bb.statements)
    (hEval : ofV2026MirStepNode
      (evalTerminator s bb.terminator (some body)) = r) :
    StepShieldV2026 body s r :=
  StepShieldV2026.of_term_root (hSingle.toRoot body) hPhase hBB hEnd hEval

/-- Rewrite the machine state inside an opaque `StepShieldV2026` barrier. -/
theorem StepShieldV2026.congr_state {body : CapturedMir}
    {s₁ s₂ : MachineState}
    {r : StepResult MachineState MirOutcome V2026StepFault}
    (hEq : s₁ = s₂) (h : StepShieldV2026 body s₁ r) :
    StepShieldV2026 body s₂ r :=
  hEq ▸ h

/-- Rewrite the step result inside an opaque `StepShieldV2026` barrier. -/
theorem StepShieldV2026.congr_result {body : CapturedMir} {s : MachineState}
    {r₁ r₂ : StepResult MachineState MirOutcome V2026StepFault}
    (hEq : r₁ = r₂) (h : StepShieldV2026 body s r₁) :
    StepShieldV2026 body s r₂ :=
  hEq ▸ h

/-- Lift a single `v2026Step` transition to `RunsToV2026`. -/
theorem runsToV2026_of_step {body : CapturedMir} {s s' : MachineState}
    (hStep : v2026Step body s = .step s') : RunsToV2026 body s s' :=
  .step hStep (.refl s')

/-- Derive `RunsV2026` by chaining `RunsToV2026` with a final `.done` step. -/
theorem runsV2026_of_runsTo_done {body : CapturedMir} {s s' : MachineState}
    {out : MirOutcome} {post : MirOutcome → Prop}
    (hRun : RunsToV2026 body s s') (hDone : v2026Step body s' = .done out)
    (hPost : post out) : RunsV2026 body post s :=
  RunsToV2026.runsV2026 hRun (runsV2026_done hDone hPost)

/-- Functional determinism of `v2026Step`. -/
theorem v2026Step_deterministic {body : CapturedMir} {s : MachineState}
    {r₁ r₂ : StepResult MachineState MirOutcome V2026StepFault}
    (h₁ : v2026Step body s = r₁) (h₂ : v2026Step body s = r₂) : r₁ = r₂ :=
  h₁.symm.trans h₂

/-- Stepping a `ReachesDoneWithinV2026` derivation along an observed `.step`
transition yields a `ReachesDoneWithinV2026` derivation at the successor. -/
theorem reachesDoneWithinV2026_step_inv {body : CapturedMir}
    {post : MirOutcome → Prop} {b : Nat} {s s' : MachineState}
    (hRun : ReachesDoneWithinV2026 body post b s)
    (hStep : v2026Step body s = .step s') :
    ∃ b', ReachesDoneWithinV2026 body post b' s' := by
  cases b with
  | zero => exact False.elim hRun
  | succ b' =>
    cases hRun with
    | inl hDone =>
      let ⟨_, hD, _⟩ := hDone
      have hEq := v2026Step_deterministic hStep hD
      cases hEq
    | inr hSt =>
      let ⟨s₁, hS₁, hRest⟩ := hSt
      have hEq : s' = s₁ := by
        have h := v2026Step_deterministic hStep hS₁
        injection h
      subst hEq
      exact ⟨b', hRest⟩

/-- Any `RunsToV2026` prefix preserves existence of a `ReachesDoneWithinV2026`
suffix. -/
theorem reachesDoneWithinV2026_of_runsTo {body : CapturedMir}
    {post : MirOutcome → Prop} {s s' : MachineState}
    (hPrefix : RunsToV2026 body s s') :
    (∃ b, ReachesDoneWithinV2026 body post b s) →
    ∃ b', ReachesDoneWithinV2026 body post b' s' := by
  induction hPrefix with
  | refl _ => intro h; exact h
  | step hStep _ ih =>
    intro ⟨b, hR⟩
    exact ih (reachesDoneWithinV2026_step_inv hR hStep)

/-- Two `ReachesDoneWithinV2026` derivations from the same state `s` reach the
same terminal `MirOutcome`, so their postconditions are jointly inhabited. -/
theorem reachesDoneWithinV2026_joint_post {body : CapturedMir}
    {post₁ post₂ : MirOutcome → Prop} :
    ∀ {b₁ b₂ : Nat} {s : MachineState},
      ReachesDoneWithinV2026 body post₁ b₁ s →
      ReachesDoneWithinV2026 body post₂ b₂ s →
      ∃ out, post₁ out ∧ post₂ out
  | 0, _, _, h₁, _ => False.elim h₁
  | _, 0, _, _, h₂ => False.elim h₂
  | _ + 1, _ + 1, _, h₁, h₂ => by
    cases h₁ with
    | inl hD₁ =>
      let ⟨out₁, hEq₁, hP₁⟩ := hD₁
      cases h₂ with
      | inl hD₂ =>
        let ⟨out₂, hEq₂, hP₂⟩ := hD₂
        have hOut : out₁ = out₂ := by
          have h := v2026Step_deterministic hEq₁ hEq₂
          injection h
        subst hOut
        exact ⟨out₁, hP₁, hP₂⟩
      | inr hS₂ =>
        let ⟨_, hEq₂, _⟩ := hS₂
        have h := v2026Step_deterministic hEq₁ hEq₂
        cases h
    | inr hS₁ =>
      let ⟨s₁, hEq₁, hR₁⟩ := hS₁
      cases h₂ with
      | inl hD₂ =>
        let ⟨_, hEq₂, _⟩ := hD₂
        have h := v2026Step_deterministic hEq₁ hEq₂
        cases h
      | inr hS₂ =>
        let ⟨s₂, hEq₂, hR₂⟩ := hS₂
        have hSt : s₁ = s₂ := by
          have h := v2026Step_deterministic hEq₁ hEq₂
          injection h
        subst hSt
        exact reachesDoneWithinV2026_joint_post hR₁ hR₂

/-- Conjunction rule for `ReachesDoneWithinV2026` (by determinism of
`v2026Step`): two derivations from the same state establish BOTH
postconditions on the single reachable terminal outcome, within the fuel of
the first derivation. -/
theorem reachesDoneWithinV2026_and {body : CapturedMir}
    {post₁ post₂ : MirOutcome → Prop} :
    ∀ {b₁ b₂ : Nat} {s : MachineState},
      ReachesDoneWithinV2026 body post₁ b₁ s →
      ReachesDoneWithinV2026 body post₂ b₂ s →
      ReachesDoneWithinV2026 body (fun out => post₁ out ∧ post₂ out) b₁ s
  | 0, _, _, h₁, _ => False.elim h₁
  | _, 0, _, _, h₂ => False.elim h₂
  | _ + 1, _ + 1, _, h₁, h₂ => by
    cases h₁ with
    | inl hD₁ =>
      let ⟨out₁, hEq₁, hP₁⟩ := hD₁
      cases h₂ with
      | inl hD₂ =>
        let ⟨out₂, hEq₂, hP₂⟩ := hD₂
        have hOut : out₁ = out₂ := by
          have h := v2026Step_deterministic hEq₁ hEq₂
          injection h
        subst hOut
        exact Or.inl ⟨out₁, hEq₁, hP₁, hP₂⟩
      | inr hS₂ =>
        let ⟨_, hEq₂, _⟩ := hS₂
        have h := v2026Step_deterministic hEq₁ hEq₂
        cases h
    | inr hS₁ =>
      let ⟨s₁, hEq₁, hR₁⟩ := hS₁
      cases h₂ with
      | inl hD₂ =>
        let ⟨_, hEq₂, _⟩ := hD₂
        have h := v2026Step_deterministic hEq₁ hEq₂
        cases h
      | inr hS₂ =>
        let ⟨s₂, hEq₂, hR₂⟩ := hS₂
        have hSt : s₁ = s₂ := by
          have h := v2026Step_deterministic hEq₁ hEq₂
          injection h
        subst hSt
        exact reachesDoneWithinV2026_of_step hEq₁
          (reachesDoneWithinV2026_and hR₁ hR₂)

/-- Conjunction rule for `RunsV2026` (by determinism of `v2026Step`): two
independently proven postconditions of the same run hold jointly for its
single terminal outcome. This lets an exact real-semantics outcome be combined
with a postcondition proven by symbolic execution. -/
theorem runsV2026_and {body : CapturedMir} {post₁ post₂ : MirOutcome → Prop}
    {s : MachineState} (h₁ : RunsV2026 body post₁ s)
    (h₂ : RunsV2026 body post₂ s) :
    RunsV2026 body (fun out => post₁ out ∧ post₂ out) s := by
  let ⟨_, hR₁⟩ := RunsV2026.to_reachesDone h₁
  let ⟨_, hR₂⟩ := RunsV2026.to_reachesDone h₂
  exact RunsV2026.of_reachesDone (reachesDoneWithinV2026_and hR₁ hR₂)

/-- Deterministic outcome uniqueness for `ReachesDoneWithinV2026`: any two
terminal outcomes reached from the same state `s` are equal. -/
theorem reachesDoneWithinV2026_outcome_unique {body : CapturedMir}
    {b₁ b₂ : Nat} {s : MachineState} {out₁ out₂ : MirOutcome}
    (h₁ : ReachesDoneWithinV2026 body (fun o => o = out₁) b₁ s)
    (h₂ : ReachesDoneWithinV2026 body (fun o => o = out₂) b₂ s) :
    out₁ = out₂ := by
  let ⟨out, hEq₁, hEq₂⟩ := reachesDoneWithinV2026_joint_post h₁ h₂
  exact hEq₁.symm.trans hEq₂

/-- Deterministic outcome uniqueness for `RunsV2026`: any two `RunsV2026`
derivations from `s` targeting exact outcomes agree. -/
theorem runsV2026_outcome_unique {body : CapturedMir} {s : MachineState}
    {out₁ out₂ : MirOutcome}
    (h₁ : RunsV2026 body (fun o => o = out₁) s)
    (h₂ : RunsV2026 body (fun o => o = out₂) s) : out₁ = out₂ := by
  let ⟨_, hR₁⟩ := RunsV2026.to_reachesDone h₁
  let ⟨_, hR₂⟩ := RunsV2026.to_reachesDone h₂
  exact reachesDoneWithinV2026_outcome_unique hR₁ hR₂

/-- Any terminal outcome reachable via `RunsToV2026` from a state satisfying
`RunsV2026 body post s` must satisfy `post`. -/
theorem runsV2026_post_of_runsTo_done {body : CapturedMir}
    {post : MirOutcome → Prop} {s s' : MachineState} {out : MirOutcome}
    (hRuns : RunsV2026 body post s) (hReach : RunsToV2026 body s s')
    (hDone : v2026Step body s' = .done out) : post out := by
  let ⟨_, hR⟩ :=
    reachesDoneWithinV2026_of_runsTo hReach (RunsV2026.to_reachesDone hRuns)
  let ⟨out', hP, hEq⟩ :=
    reachesDoneWithinV2026_joint_post hR
      (reachesDoneWithinV2026_of_done (post := fun o => o = out) hDone rfl)
  exact hEq ▸ hP

/-- Fault exclusion: a non-faulting `RunsV2026` derivation excludes every
reachable `v2026Step` fault along any `RunsToV2026` prefix. -/
theorem no_fault_of_runsV2026 {body : CapturedMir} {post : MirOutcome → Prop}
    {s s' : MachineState} (hRuns : RunsV2026 body post s)
    (hReach : RunsToV2026 body s s') (f : V2026StepFault) :
    v2026Step body s' ≠ .fault f := by
  intro hFault
  let ⟨b', hR⟩ :=
    reachesDoneWithinV2026_of_runsTo hReach (RunsV2026.to_reachesDone hRuns)
  cases b' with
  | zero => exact False.elim hR
  | succ _ =>
    cases hR with
    | inl hD =>
      let ⟨_, hEq, _⟩ := hD
      have hContra := v2026Step_deterministic hFault hEq
      cases hContra
    | inr hS =>
      let ⟨_, hEq, _⟩ := hS
      have hContra := v2026Step_deterministic hFault hEq
      cases hContra

/-! ## Part V: Bridges into `ExecWithinStepsV2026` & Verification Claims -/

/-- Resumable root-frame `.return_` step bundled directly with
`ReturnMemGoalV2026` (valid both at initial entry and after an inlined callee
returns with `activeCallee = some body`). -/
theorem runsV2026_root_return_with_memGoal_of_root {body : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {retVal : Value}
    {W : AllocId → Prop} {extra : Prop}
    (hRoot : IsRootFrameV2026 body s)
    (hPhase : isSupportedPhaseV2026 body.phase = true)
    (hBB : get? body.basicBlocks s.frame.blockIdx = some bb)
    (hEnd : s.frame.stmtIdx = length bb.statements)
    (hTerm : bb.terminator.kind = .return_)
    (hRet : get? s.frame.locals 0 = some (.init retVal))
    (hProt :
      hasFrameDeallocProtectorConflict s.memory.borrows
        s.memory.activeProtectors 0 (length s.frame.locals) = false)
    (hInit : valueContainsUninit retVal = false) (hExtra : extra) :
    let memAfter : Memory :=
      { s.memory with
        borrows :=
          disableFrameBorrows s.memory.borrows 0 (length s.frame.locals) }
    RunsV2026 body
      (fun out =>
        out = .normal (retVal, memAfter) ∧
        ReturnMemGoalV2026 W (length s.frame.locals) s.memory memAfter extra)
      s := by
  have hNone : get? bb.statements s.frame.stmtIdx = none := by
    rw [hEnd]
    exact seqGet?_length_none bb.statements
  have hBeq : Nat.beq s.frame.stmtIdx (length bb.statements) = true := by
    rw [hEnd]
    exact nat_beq_refl (length bb.statements)
  have hStep :=
    v2026Step_return_ok hRoot.activeBody_eq hPhase hBB hNone hBeq hTerm hRoot.1
      hRet hProt hInit
  exact runsV2026_done hStep
    ⟨rfl, ReturnMemGoalV2026.of_root_return W (length s.frame.locals)
      s.memory hExtra⟩

/-- Root-frame `.return_` step bundled directly with `ReturnMemGoalV2026`. -/
theorem runsV2026_root_return_with_memGoal {body : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {retVal : Value}
    {W : AllocId → Prop} {extra : Prop}
    (hSingle : IsSingleFrameV2026 s)
    (hPhase : isSupportedPhaseV2026 body.phase = true)
    (hBB : get? body.basicBlocks s.frame.blockIdx = some bb)
    (hEnd : s.frame.stmtIdx = length bb.statements)
    (hTerm : bb.terminator.kind = .return_)
    (hRet : get? s.frame.locals 0 = some (.init retVal))
    (hProt :
      hasFrameDeallocProtectorConflict s.memory.borrows
        s.memory.activeProtectors 0 (length s.frame.locals) = false)
    (hInit : valueContainsUninit retVal = false) (hExtra : extra) :
    let memAfter : Memory :=
      { s.memory with
        borrows :=
          disableFrameBorrows s.memory.borrows 0 (length s.frame.locals) }
    RunsV2026 body
      (fun out =>
        out = .normal (retVal, memAfter) ∧
        ReturnMemGoalV2026 W (length s.frame.locals) s.memory memAfter extra)
      s :=
  runsV2026_root_return_with_memGoal_of_root (hSingle.toRoot body) hPhase hBB
    hEnd hTerm hRet hProt hInit hExtra

theorem execWithinStepsV2026_of_stepGoalShield {body : CapturedMir}
    {args : List Value} {callees : List CapturedMir}
    {post : MirOutcome → Prop}
    (h : StepGoalShieldV2026 body post
      (initMachineStateWithCallees body args callees)) :
    ∃ bound : Nat, ExecWithinStepsV2026 body args callees post bound :=
  execWithinStepsV2026_of_runsV2026 (StepGoalShieldV2026.unseal h)

theorem execStatefulWithinStepsV2026_of_stepGoalShield {body : CapturedMir}
    {args : List Value} {mem : Memory} {callees : List CapturedMir}
    {post : MirOutcome → Prop}
    (h : StepGoalShieldV2026 body post
      (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
        body args mem callees)) :
    ∃ bound : Nat,
      ExecStatefulWithinStepsV2026 body args mem callees post bound :=
  execStatefulWithinStepsV2026_of_runsV2026 (StepGoalShieldV2026.unseal h)

theorem mirWpConverges_of_stepGoalShield {body : CapturedMir}
    {post : MirOutcome → Prop} {s : MachineState}
    (h : StepGoalShieldV2026 body post s) : MirWpConverges body s post :=
  runsV2026_to_mirWpConverges (StepGoalShieldV2026.unseal h)

/-- Shielded conjunction rule: two sealed step goals over the same state
combine into one sealed goal for the conjoined postcondition. -/
theorem StepGoalShieldV2026.and {body : CapturedMir}
    {post₁ post₂ : MirOutcome → Prop} {s : MachineState}
    (h₁ : StepGoalShieldV2026 body post₁ s)
    (h₂ : StepGoalShieldV2026 body post₂ s) :
    StepGoalShieldV2026 body (fun out => post₁ out ∧ post₂ out) s :=
  StepGoalShieldV2026.seal
    (runsV2026_and (StepGoalShieldV2026.unseal h₁)
      (StepGoalShieldV2026.unseal h₂))

/-- Fault exclusion directly from an opaque `StepGoalShieldV2026`. -/
theorem StepGoalShieldV2026.no_fault {body : CapturedMir}
    {post : MirOutcome → Prop} {s s' : MachineState}
    (h : StepGoalShieldV2026 body post s) (hReach : RunsToV2026 body s s')
    (f : V2026StepFault) : v2026Step body s' ≠ .fault f :=
  no_fault_of_runsV2026 (StepGoalShieldV2026.unseal h) hReach f

/-- Deterministic outcome uniqueness directly from opaque `StepGoalShieldV2026`
derivations. -/
theorem StepGoalShieldV2026.outcome_unique {body : CapturedMir}
    {s : MachineState} {out₁ out₂ : MirOutcome}
    (h₁ : StepGoalShieldV2026 body (fun o => o = out₁) s)
    (h₂ : StepGoalShieldV2026 body (fun o => o = out₂) s) : out₁ = out₂ :=
  runsV2026_outcome_unique (StepGoalShieldV2026.unseal h₁)
    (StepGoalShieldV2026.unseal h₂)

/-- Any terminal outcome reachable from an opaque `StepGoalShieldV2026` state
satisfies its shielded postcondition. -/
theorem StepGoalShieldV2026.post_of_runsTo_done {body : CapturedMir}
    {post : MirOutcome → Prop} {s s' : MachineState} {out : MirOutcome}
    (h : StepGoalShieldV2026 body post s) (hReach : RunsToV2026 body s s')
    (hDone : v2026Step body s' = .done out) : post out :=
  runsV2026_post_of_runsTo_done (StepGoalShieldV2026.unseal h) hReach hDone

/-- Directly seal a resumable root-frame `.return_` step bundled with
`ReturnMemGoalV2026` into `StepGoalShieldV2026`. -/
theorem StepGoalShieldV2026.of_root_return {body : CapturedMir}
    {bb : BasicBlockData} {s : MachineState} {retVal : Value}
    {W : AllocId → Prop} {extra : Prop}
    (hRoot : IsRootFrameV2026 body s)
    (hPhase : isSupportedPhaseV2026 body.phase = true)
    (hBB : get? body.basicBlocks s.frame.blockIdx = some bb)
    (hEnd : s.frame.stmtIdx = length bb.statements)
    (hTerm : bb.terminator.kind = .return_)
    (hRet : get? s.frame.locals 0 = some (.init retVal))
    (hProt :
      hasFrameDeallocProtectorConflict s.memory.borrows
        s.memory.activeProtectors 0 (length s.frame.locals) = false)
    (hInit : valueContainsUninit retVal = false) (hExtra : extra) :
    let memAfter : Memory :=
      { s.memory with
        borrows :=
          disableFrameBorrows s.memory.borrows 0 (length s.frame.locals) }
    StepGoalShieldV2026 body
      (fun out =>
        out = .normal (retVal, memAfter) ∧
        ReturnMemGoalV2026 W (length s.frame.locals) s.memory memAfter extra)
      s :=
  StepGoalShieldV2026.seal
    (runsV2026_root_return_with_memGoal_of_root hRoot hPhase hBB hEnd hTerm
      hRet hProt hInit hExtra)

/-- Non-vacuity witness exercising `writeGlobalAllocBytesV2026` (positive write,
exact in-range / before / after byte read-back, `FramedMemV2026` sibling
preservation, `allocIdsOfGlobals` preservation, and negative rejections for
missing id, immutable, out-of-bounds, misaligned, and zero-alignment writes)
and `calleeLiveGlobalAllocsV2026` (filtering caller, immutable, and unlive
globals while keeping live mutable callee globals). -/
theorem stepShield_globalWrite_and_filter_nonvacuous :
    let aCaller : CapturedAllocation :=
      { allocId := 1, bytes := [some 10, some 20], relocations := [],
        align := ⟨2⟩, mutability := .mut }
    let aImm : CapturedAllocation :=
      { allocId := 2, bytes := [some 30, some 40], relocations := [],
        align := ⟨1⟩, mutability := .not }
    let aUnlive : CapturedAllocation :=
      { allocId := 3, bytes := [some 50], relocations := [],
        align := ⟨1⟩, mutability := .mut }
    let aLive : CapturedAllocation :=
      { allocId := 4, bytes := [some 1, some 2, some 3, some 4],
        relocations := [], align := ⟨2⟩, mutability := .mut }
    let aZeroAlign : CapturedAllocation :=
      { allocId := 5, bytes := [some 60], relocations := [],
        align := ⟨0⟩, mutability := .mut }
    let m0 : Memory :=
      { emptyMemory with
        globals := [aCaller, aImm, aUnlive, aLive, aZeroAlign] }
    (∃ m1 alloc',
      writeGlobalAllocBytesV2026 m0 4 2 [some 99] = some m1 ∧
      FramedMemV2026 (fun aid => aid = 4) m0 m1 ∧
      allocIdsOfGlobals m1.globals = allocIdsOfGlobals m0.globals ∧
      lookupGlobalAlloc m1.globals 4 = some alloc' ∧
      get? alloc'.bytes 2 = some (some 99) ∧
      get? alloc'.bytes 0 = some (some 1) ∧
      get? alloc'.bytes 3 = some (some 4)) ∧
    writeGlobalAllocBytesV2026 m0 99 0 [some 7] = none ∧
    writeGlobalAllocBytesV2026 m0 2 0 [some 7] = none ∧
    writeGlobalAllocBytesV2026 m0 4 3 [some 7, some 8] = none ∧
    writeGlobalAllocBytesV2026 m0 4 1 [some 7] = none ∧
    writeGlobalAllocBytesV2026 m0 5 0 [some 7] = none ∧
    calleeLiveGlobalAllocsV2026 [1] [3, 5] m0.globals = [aLive] := by
  intro aCaller aImm aUnlive aLive aZeroAlign m0
  have hOk :
      writeGlobalAllocBytesV2026 m0 4 2 [some 99] =
        some
          { m0 with
            globals :=
              replaceGlobalAlloc
                { aLive with bytes := spliceOptionBytesAt 2 aLive.bytes [some 99] }
                m0.globals } :=
    writeGlobalAllocBytes_some_of (m := m0) (aid := 4) (offset := 2)
      (alloc := aLive) (newBytes := [some 99]) rfl rfl (Nat.le_succ 3)
      (fun h => by cases h) (Nat.mod_self 2)
  have hIdsEq :
      allocIdsOfGlobals
          { m0 with
            globals :=
              replaceGlobalAlloc
                { aLive with bytes := spliceOptionBytesAt 2 aLive.bytes [some 99] }
                m0.globals }.globals =
        allocIdsOfGlobals m0.globals :=
    writeGlobalAllocBytes_allocIds_eq hOk
  have hFramed :
      FramedMemV2026 (fun aid => aid = 4) m0
        { m0 with
          globals :=
            replaceGlobalAlloc
              { aLive with bytes := spliceOptionBytesAt 2 aLive.bytes [some 99] }
              m0.globals } :=
    (writeGlobalAllocBytes_allocIds (ids := allocIdsOfGlobals m0.globals)
      (W := fun aid => aid = 4) hOk rfl (fun _ hb => mem_allocIdsOfGlobals hb)).2
  let ⟨alloc', hLk', hReadIn⟩ :=
    writeGlobalAllocBytes_readback_in_range (k := 0) hOk (Nat.zero_lt_succ 0)
  let ⟨allocOldB, allocB, hLkOldB, hLkB, hReadBef⟩ :=
    writeGlobalAllocBytes_readback_before (i := 0) hOk (Nat.zero_lt_succ 1)
  let ⟨allocOldA, allocA, hLkOldA, hLkA, hReadAft⟩ :=
    writeGlobalAllocBytes_readback_after (i := 3) hOk (Nat.le_refl 3)
  have hEqB : allocB = alloc' := by
    rw [hLk'] at hLkB; injection hLkB with h; exact h.symm
  have hEqA : allocA = alloc' := by
    rw [hLk'] at hLkA; injection hLkA with h; exact h.symm
  have hOldB : aLive = allocOldB := by
    change some aLive = some allocOldB at hLkOldB; injection hLkOldB
  have hOldA : aLive = allocOldA := by
    change some aLive = some allocOldA at hLkOldA; injection hLkOldA
  rw [hEqB, ← hOldB] at hReadBef
  rw [hEqA, ← hOldA] at hReadAft
  refine ⟨⟨_, alloc', hOk, hFramed, hIdsEq, hLk', hReadIn, hReadBef, hReadAft⟩,
    ?_, ?_, ?_, ?_, ?_, rfl⟩
  · exact writeGlobalAllocBytes_rejects_missing (m := m0) (aid := 99) rfl
  · exact writeGlobalAllocBytes_rejects_immutable (m := m0) (aid := 2)
      (alloc := aImm) rfl rfl
  · exact writeGlobalAllocBytes_rejects_oob (m := m0) (aid := 4) (offset := 3)
      (alloc := aLive) (newBytes := [some 7, some 8]) rfl (Nat.lt_succ_self 4)
  · exact writeGlobalAllocBytes_rejects_unaligned (m := m0) (aid := 4)
      (offset := 1) (alloc := aLive) (newBytes := [some 7]) rfl
      (Or.inr (fun h => by cases h))
  · exact writeGlobalAllocBytes_rejects_unaligned (m := m0) (aid := 5)
      (offset := 0) (alloc := aZeroAlign) (newBytes := [some 7]) rfl
      (Or.inl rfl)

/-- Thin allow-listed `VerificationResult` bridge from `StepGoalShieldV2026`
(inherits `Quot.sound` from
`Anneal.StepBound.verifyMirNoPanic_of_execWithinStepsV2026`). -/
theorem verifyMirNoPanic_of_stepGoalShield (c : Claim)
    (h : ∀ args : List Value, c.pre args →
      StepGoalShieldV2026 c.body (mirNormalPost (fun r _ => c.post args r))
        (initMachineStateWithCallees c.body args c.callees)) :
    VerificationResult c :=
  verifyMirNoPanic_of_runsV2026 c
    (fun args hPre => StepGoalShieldV2026.unseal (h args hPre))

/-- Thin allow-listed `StatefulVerificationResult` bridge from
`StepGoalShieldV2026` (inherits `Quot.sound` from
`Anneal.StepBound.verifyStatefulMirNoPanic_of_execWithinStepsV2026`). -/
theorem verifyStatefulMirNoPanic_of_stepGoalShield (c : StatefulClaim)
    (h : ∀ (args : List Value) (mem : Memory), c.pre args mem →
      StepGoalShieldV2026 c.body (mirNormalPost (c.post args mem))
        (Trusted.VerificationResult.initMachineStateWithMemoryAndCallees
          c.body args mem c.callees)) :
    StatefulVerificationResult c :=
  verifyStatefulMirNoPanic_of_runsV2026 c
    (fun args mem hPre => StepGoalShieldV2026.unseal (h args mem hPre))

end Anneal.MirWp
