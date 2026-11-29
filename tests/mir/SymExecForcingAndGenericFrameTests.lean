-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Anneal.MirSymExec.ChunkedCallV2026
import Anneal.Mir.ScalarShiftLemmasV2026
import Anneal.PureLift.BlockCfg
import Anneal.Generic.FuelCut
import Anneal.Generic.MemFrameExtV2026
import Anneal.Generic.TraitCallFrameV2026
import Anneal.Generic.TraitCallFrame.Canaries

/-!
# Unified `<5000`-Heartbeat Symbolic-Execution Forcing, Scalar-Shift, BlockCfg,
& Generic Trait-Call Frame Regression Suite

Covers all converged Episode 1 & Episode 2 pillars:

1. **Pillar 1 (`Anneal.MirSymExec.ChunkedCallV2026`):**
   - `set_option maxHeartbeats 5000 in` single-`rfl` >=29-step (34-step)
     symbolic execution regression canary.
   - `set_option maxHeartbeats 5000 in` open-term `∀ b : SymScalar` 34-step
     eager-forcing regression canary, plus a tightness companion proving the
     run has not yet returned after 33 steps.
   - `set_option maxHeartbeats 5000 in` multi-frame inline-callee call canary
     with end-to-end soundness via `symProgRunSteps_ret_sound`.
2. **Pillar 2 (`Anneal.Mir.ScalarShiftLemmasV2026`):**
   - `set_option maxHeartbeats 5000 in` `u128` wrapping subtraction, `usize`
     `mulUnchecked` (both ok and UB), symbolic `i64` / `i128` signed arithmetic,
     `u8` shifted by signed `i32` literal `4` (plus negative `i32` shift
     `rem_euclid` / unchecked UB), and closed-term concrete extreme-width
     `rfl` evaluation (`u128`, `i128`, `u8` by `i32`, `usize` UB).
3. **Pillar 3 (`Anneal.PureLift.BlockCfg`):**
   - Public API compatibility checks across `runWhileFlowSteps_cutpoint_sound`,
     `stepBasicBlock`, `runBlockCfg`, `modular_block_cfg_sound`,
     `cfg_certificate_while_sound`, `findConvergenceBlock`, `evalArmToJoin`,
     `finishConvergedBranch`, and `runBlockCfg_stepBasicBlock_handleFree`.
4. **Pillar 4 (`Anneal.Generic.{FuelCut,MemFrameExtV2026,TraitCallFrameV2026,
   TraitCallFrame.Canaries}`):**
   - Positive arity-generic framing, global-allocation bridge, callee-agnostic
     read-only (`MemFrameExtV2026 keepAll`) and mutable-head
     (`MemFrameExtV2026 (keepExcept aidH)` + post-call validity + window
     confinement) frame rules, byte-level write confinement across all caller
     allocations, single- & multi-allocation fresh-callee provenance remapping
     with forged-provenance rejection, `FuelCut` checked-subtraction guard
     absorption & exact two's-complement underflow law on `u8` / `u128` guard
     blocks driven by `evalScalarBinOp`, `call_bracket` / `bind_*` /
     `insert_checked_block` / `trace_safe` / deterministic loop combinators,
     `MemFrameExtV2026` typed load/store & padding mask, and all **6 negative
     guard-refutation canaries** (each paired with an accepting contrast
     witness).
5. **Pillar 5 (`#print axioms` + `run_cmd` Kernel-Hygiene Audit):**
   - Verifies 0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 `._unsafe_rec`, 0 declared
     axioms, strict `⊆ [propext]` across `FuelCut`, `MemFrameExtV2026`,
     `TraitCallFrameV2026`, `Canaries`, `ScalarShiftLemmasV2026`, `BlockCfg`,
     and `⊆ [propext, Quot.sound]` across `ChunkedCallV2026` (with core
     soundness theorems strictly `⊆ [propext]`).
-/

namespace Anneal.Tests.SymExecForcingAndGenericFrame

open Trusted.Sequence
open Trusted.Rustc.V2026_06_01.Layout
open Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics
open Anneal.InitLemmas
open Anneal.Framework.StepWp
open Anneal.StepBound
open Anneal.Rustc.V2026_06_01.SymbolicEval (mirNormalPost)
open Anneal.MirSymExec.ChunkedCallV2026
open Anneal.Mir.ScalarShiftLemmasV2026
open Anneal.PureLift
open Anneal.PureLift.SpatialMemV2026
open Anneal.Generic
open Anneal.Generic.TraitCallFrame.Canaries

/-! ## Pillar 1: `<5000`-Heartbeat Eager-Forcing Symbolic Execution (`ChunkedCallV2026`) -/

private def u8Layout : TypeLayout :=
  { size := { bytes := 1 }
    align := { bytes := 1 }
    backendRepr := .scalar (.initialized (.int 8 false) { start := 0, end_ := 255 })
    fields := .primitive
    variants := .single 0
    isUninhabited := false }

private def usizeLayout : TypeLayout :=
  { size := { bytes := 8 }
    align := { bytes := 8 }
    backendRepr :=
      .scalar (.initialized (.int 64 false) { start := 0, end_ := 18446744073709551615 })
    fields := .primitive
    variants := .single 0
    isUninhabited := false }

private def i32Layout : TypeLayout :=
  { size := { bytes := 4 }
    align := { bytes := 4 }
    backendRepr :=
      .scalar (.initialized (.int 32 true) { start := 0, end_ := 4294967295 })
    fields := .primitive
    variants := .single 0
    isUninhabited := false }

private def u8Ty : Ty := { kind := .uint .u8, layoutIdx := 0 }
private def usizeTy : Ty := { kind := .uint .usize, layoutIdx := 1 }
private def i32Ty : Ty := { kind := .int .i32, layoutIdx := 2 }

private def testLayouts : LayoutTable :=
  { pointerBits := 64, isLittleEndian := true, entries := [u8Layout, usizeLayout, i32Layout] }

private def locPlace (i : Nat) : Place := { local_ := i, projection := [] }
private def mkStmt (k : StatementKind) : Statement := { kind := k, span := "SymExecForcingTests" }
private def mkTerm (k : TerminatorKind) : Terminator := { kind := k, span := "SymExecForcingTests" }
private def mkDecl (ty : Ty) (name : String) : LocalDecl :=
  { mutability := .mut, ty := ty, debugName := some name }
private def mkConstI32 (n : Nat) : Operand :=
  .constant { ty := i32Ty, val := .scalar (.int ⟨n, 4⟩) }
private def mkConstU8 (n : Nat) : Operand :=
  .constant { ty := u8Ty, val := .scalar (.int ⟨n, 1⟩) }
private def mkFnOp (path : DefPath) (typeArgs : List RigidTy := []) : Operand :=
  .constant { ty := { kind := .fnDef path typeArgs, layoutIdx := 0 }, val := .zeroSized }

/-- 33-step `u8` nibble-and-bit parity kernel (`b ^ (b >> 4) ^ ... & 1`) with
storage-live/dead churn and signed `i32` shift literals: guards eager forcing
on >=29-step single-`rfl` runs under `maxHeartbeats = 5000`. -/
private def parity33Body : CapturedMir :=
  { defPath := "forcing_canary::parity33"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls :=
      [ mkDecl u8Ty "_0", mkDecl u8Ty "b", mkDecl u8Ty "_2", mkDecl u8Ty "_3"
      , mkDecl u8Ty "_4", mkDecl u8Ty "_5", mkDecl u8Ty "_6", mkDecl u8Ty "_7"
      , mkDecl u8Ty "_8", mkDecl u8Ty "_9" ]
    basicBlocks :=
      [ { statements :=
            [ mkStmt (.storageLive 2)
            , mkStmt (.assign (locPlace 2) (.binaryOp .shr (.copy (locPlace 1)) (mkConstI32 4)))
            , mkStmt (.storageLive 3)
            , mkStmt (.assign (locPlace 3) (.binaryOp .bitXor (.copy (locPlace 1)) (.move (locPlace 2))))
            , mkStmt (.storageDead 2)
            , mkStmt (.storageLive 4)
            , mkStmt (.assign (locPlace 4) (.binaryOp .shr (.copy (locPlace 3)) (mkConstI32 2)))
            , mkStmt (.storageLive 5)
            , mkStmt (.assign (locPlace 5) (.binaryOp .bitXor (.copy (locPlace 3)) (.move (locPlace 4))))
            , mkStmt (.storageDead 4)
            , mkStmt (.storageDead 3) ]
          terminator := mkTerm (.goto 1)
          isCleanup := false }
      , { statements :=
            [ mkStmt (.storageLive 6)
            , mkStmt (.assign (locPlace 6) (.binaryOp .shr (.copy (locPlace 5)) (mkConstI32 1)))
            , mkStmt (.storageLive 7)
            , mkStmt (.assign (locPlace 7) (.binaryOp .bitXor (.copy (locPlace 5)) (.move (locPlace 6))))
            , mkStmt (.storageDead 6)
            , mkStmt (.storageDead 5)
            , mkStmt (.storageLive 8)
            , mkStmt (.assign (locPlace 8) (.binaryOp .bitAnd (.copy (locPlace 7)) (mkConstU8 1)))
            , mkStmt (.storageLive 9)
            , mkStmt (.assign (locPlace 9) (.binaryOp .add (.copy (locPlace 8)) (mkConstU8 0)))
            , mkStmt (.storageDead 8)
            , mkStmt (.storageDead 7) ]
          terminator := mkTerm (.goto 2)
          isCleanup := false }
      , { statements :=
            [ mkStmt (.storageLive 2)
            , mkStmt (.assign (locPlace 2) (.use (.copy (locPlace 9))))
            , mkStmt (.storageLive 3)
            , mkStmt (.assign (locPlace 3) (.binaryOp .bitXor (.copy (locPlace 2)) (mkConstU8 0)))
            , mkStmt (.assign (locPlace 0) (.use (.move (locPlace 3))))
            , mkStmt (.storageDead 3)
            , mkStmt (.storageDead 2)
            , mkStmt (.storageDead 9) ]
          terminator := mkTerm .return_
          isCleanup := false } ]
    fnAbi :=
      { args := [{ layout := u8Layout, mode := .direct }]
        ret := { layout := u8Layout, mode := .direct }
        conv := .rust
        canUnwind := false }
    layouts := testLayouts
    allocations := [] }

private def parity33Cfg : SymConfig := { body := parity33Body, callees := [] }

private def parityOut (b : SymScalar) : SymScalar :=
  let s4 : SymScalar := .binOp .shr false b (.const ⟨4, 4⟩)
  let x4 : SymScalar := .binOp .bitXor false b s4
  let s2 : SymScalar := .binOp .shr false x4 (.const ⟨2, 4⟩)
  let x2 : SymScalar := .binOp .bitXor false x4 s2
  let s1 : SymScalar := .binOp .shr false x2 (.const ⟨1, 4⟩)
  let x1 : SymScalar := .binOp .bitXor false x2 s1
  let m1 : SymScalar := .binOp .bitAnd false x1 (.const ⟨1, 1⟩)
  let a0 : SymScalar := .binOp .add false m1 (.const ⟨0, 1⟩)
  .binOp .bitXor false a0 (.const ⟨0, 1⟩)

private def parity33Conds (b : SymScalar) : List SymCond :=
  let s4 : SymScalar := .binOp .shr false b (.const ⟨4, 4⟩)
  let x4 : SymScalar := .binOp .bitXor false b s4
  let s2 : SymScalar := .binOp .shr false x4 (.const ⟨2, 4⟩)
  let x2 : SymScalar := .binOp .bitXor false x4 s2
  let s1 : SymScalar := .binOp .shr false x2 (.const ⟨1, 4⟩)
  let x1 : SymScalar := .binOp .bitXor false x2 s1
  let m1 : SymScalar := .binOp .bitAnd false x1 (.const ⟨1, 1⟩)
  let a0 : SymScalar := .binOp .add false m1 (.const ⟨0, 1⟩)
  [ .widthNonzero b, .widthNonzero (.const ⟨4, 4⟩)
  , .widthsMatch b s4
  , .widthNonzero x4, .widthNonzero (.const ⟨2, 4⟩)
  , .widthsMatch x4 s2
  , .widthNonzero x2, .widthNonzero (.const ⟨1, 4⟩)
  , .widthsMatch x2 s1
  , .widthsMatch x1 (.const ⟨1, 1⟩)
  , .widthsMatch m1 (.const ⟨0, 1⟩)
  , .widthsMatch a0 (.const ⟨0, 1⟩) ]

private def parity33Fin (b : SymScalar) : SymProg :=
  { frame :=
      { blockIdx := 2
        stmtIdx := 8
        locals :=
          [ .init (.scalar (parityOut b)), .init (.scalar b)
          , .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead ] }
    stack := []
    active := none }

private def symB0 : SymScalar := .var 0 1

set_option maxHeartbeats 5000 in
/-- Single-`rfl` 34-step (>=29-step) symbolic execution regression canary under
`maxHeartbeats = 5000`. -/
theorem symExec_parity34_single_rfl_under_5000hb :
    symProgRunSteps parity33Cfg 34 (symProgEntry parity33Cfg [.scalar symB0]) =
      .ret (.scalar (parityOut symB0)) (parity33Fin symB0) (parity33Conds symB0) := rfl

set_option maxHeartbeats 5000 in
/-- Open-term `∀ b : SymScalar` 34-step eager-forcing regression canary in a
single `rfl` under `maxHeartbeats = 5000`. -/
theorem symExec_parity34_forall_b_under_5000hb (b : SymScalar) :
    symProgRunSteps parity33Cfg 34 (symProgEntry parity33Cfg [.scalar b]) =
      .ret (.scalar (parityOut b)) (parity33Fin b) (parity33Conds b) := rfl

set_option maxHeartbeats 5000 in
/-- Tightness companion of the 34-step canary: after only 33 steps the open-term
run has *not* returned yet (`.step _ _`), so the canary genuinely executes all
34 (>= 29) symbolic steps in a single `rfl` under `maxHeartbeats = 5000`. -/
theorem symExec_parity34_not_returned_at_33_under_5000hb (b : SymScalar) :
    ∃ p cs, symProgRunSteps parity33Cfg 33 (symProgEntry parity33Cfg [.scalar b]) =
      .step p cs := ⟨_, _, rfl⟩

/-- Inline callee `inc_mul(x: usize, k: usize) -> usize` computing
`unchecked_mul(x, k)` for the multi-frame call canary. -/
private def scaleCalleeBody : CapturedMir :=
  { defPath := "forcing_canary::scale_callee"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 2
    localDecls := [mkDecl usizeTy "_0", mkDecl usizeTy "x", mkDecl usizeTy "k"]
    basicBlocks :=
      [ { statements := []
          terminator := mkTerm (.call (mkFnOp "core::intrinsics::unchecked_mul" [.uint .usize])
            [.copy (locPlace 1), .copy (locPlace 2)] (locPlace 0) (some 1) .continue_)
          isCleanup := false }
      , { statements := []
          terminator := mkTerm .return_
          isCleanup := false } ]
    fnAbi :=
      { args := [{ layout := usizeLayout, mode := .direct }, { layout := usizeLayout, mode := .direct }]
        ret := { layout := usizeLayout, mode := .direct }
        conv := .rust
        canUnwind := true }
    layouts := testLayouts
    allocations := [] }

/-- Multi-frame caller calling `scale_callee(a, k)` and adding `base` via
`unchecked_add`. -/
private def scaleCallerBody : CapturedMir :=
  { defPath := "forcing_canary::scale_caller"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 3
    localDecls :=
      [ mkDecl usizeTy "_0", mkDecl usizeTy "base", mkDecl usizeTy "a", mkDecl usizeTy "k"
      , mkDecl usizeTy "_4" ]
    basicBlocks :=
      [ { statements := [mkStmt (.storageLive 4)]
          terminator := mkTerm (.call (mkFnOp "forcing_canary::scale_callee")
            [.copy (locPlace 2), .copy (locPlace 3)] (locPlace 4) (some 1) .continue_)
          isCleanup := false }
      , { statements := []
          terminator := mkTerm (.call (mkFnOp "core::intrinsics::unchecked_add" [.uint .usize])
            [.copy (locPlace 1), .copy (locPlace 4)] (locPlace 0) (some 2) .continue_)
          isCleanup := false }
      , { statements := [mkStmt (.storageDead 4)]
          terminator := mkTerm .return_
          isCleanup := false } ]
    fnAbi :=
      { args := [{ layout := usizeLayout, mode := .direct },
                 { layout := usizeLayout, mode := .direct },
                 { layout := usizeLayout, mode := .direct }]
        ret := { layout := usizeLayout, mode := .direct }
        conv := .rust
        canUnwind := true }
    layouts := testLayouts
    allocations := [] }

private def scaleCallCfg : SymConfig :=
  { body := scaleCallerBody, callees := [scaleCalleeBody] }

private def scaleCallFin (b a k : SymScalar) : SymProg :=
  let prod : SymScalar := .uncheckedOp .mul false false a k
  let res : SymScalar := .uncheckedOp .add false false b prod
  { frame :=
      { blockIdx := 2
        stmtIdx := 1
        locals := [.init (.scalar res), .init (.scalar b), .init (.scalar a), .init (.scalar k), .dead] }
    stack := []
    active := some scaleCallerBody }

set_option maxHeartbeats 5000 in
/-- Multi-frame inline-callee call canary for open symbolic scalars `(b, a, k)`
in a single `rfl` under `maxHeartbeats = 5000`. -/
theorem symExec_multiFrame_call_forall_under_5000hb (b a k : SymScalar) :
    let prod : SymScalar := .uncheckedOp .mul false false a k
    let res : SymScalar := .uncheckedOp .add false false b prod
    symProgRunSteps scaleCallCfg 7
        (symProgEntry scaleCallCfg [.scalar b, .scalar a, .scalar k]) =
      .ret (.scalar res) (scaleCallFin b a k)
        [.noOverflowMul false a k, .noOverflowAdd false b prod] := rfl

/-- End-to-end soundness of the multi-frame call canary over unmodified trusted
`V2026_06_01` `stepMirFn` via `symProgRunSteps_ret_sound`. -/
theorem symExec_multiFrame_call_sound (base a k : Nat)
    (hBase : base < scalarModulus 8)
    (hA : a < scalarModulus 8)
    (hK : k < scalarModulus 8)
    (hMul : a * k < scalarModulus 8)
    (hAdd : base + a * k < scalarModulus 8) :
    let env : SymEnv := fun i => match i with | 0 => base | 1 => a | _ => k
    let bVar : SymScalar := .var 0 8
    let aVar : SymScalar := .var 1 8
    let kVar : SymScalar := .var 2 8
    ReachesDoneWithinV2026 scaleCallerBody
      (mirNormalPost (fun r _ => r = .scalar ⟨base + a * k, 8⟩)) 7
      ((symProgEntry scaleCallCfg [.scalar bVar, .scalar aVar, .scalar kVar]).toMachineState
        scaleCallCfg env) := by
  intro env bVar aVar kVar
  have h8 : (8 : Nat) ≠ 0 := Nat.succ_ne_zero 7
  have hMulEval :
      (SymScalar.uncheckedOp .mul false false aVar kVar).eval env = ⟨a * k, 8⟩ := by
    show (evalUncheckedMul ⟨a, 8⟩ ⟨k, 8⟩ false).getD symDefaultScalar = ⟨a * k, 8⟩
    rw [evalUncheckedMul_unsigned_of_lt h8 hA hK hMul]
    rfl
  have hAddEval :
      (SymScalar.uncheckedOp .add false false bVar
        (.uncheckedOp .mul false false aVar kVar)).eval env = ⟨base + a * k, 8⟩ := by
    show (evalUncheckedAdd ⟨base, 8⟩
      ((SymScalar.uncheckedOp .mul false false aVar kVar).eval env) false).getD
        symDefaultScalar = ⟨base + a * k, 8⟩
    rw [hMulEval, evalUncheckedAdd_unsigned_of_lt h8 hAdd]
    rfl
  have hConds :
      condsHold env
        [.noOverflowMul false aVar kVar,
         .noOverflowAdd false bVar (.uncheckedOp .mul false false aVar kVar)] := by
    refine ⟨?_, ?_, trivial⟩
    · refine ⟨⟨h8, rfl⟩, ?_⟩
      show wrapScalarBits a (scalarModulus 8) * wrapScalarBits k (scalarModulus 8) <
        scalarModulus 8
      rw [Anneal.Mir.ScalarShiftLemmasV2026.wrapScalarBits_of_lt hA,
          Anneal.Mir.ScalarShiftLemmasV2026.wrapScalarBits_of_lt hK]
      exact hMul
    · show ScWidthsOk (bVar.eval env)
          ((SymScalar.uncheckedOp .mul false false aVar kVar).eval env) ∧
        scBits (bVar.eval env) +
          scBitsAt (bVar.eval env)
            ((SymScalar.uncheckedOp .mul false false aVar kVar).eval env) <
          scalarModulus (bVar.eval env).sizeBytes
      rw [hMulEval]
      refine ⟨⟨h8, rfl⟩, ?_⟩
      show wrapScalarBits base (scalarModulus 8) + wrapScalarBits (a * k) (scalarModulus 8) <
        scalarModulus 8
      rw [Anneal.Mir.ScalarShiftLemmasV2026.wrapScalarBits_of_lt hBase,
          Anneal.Mir.ScalarShiftLemmasV2026.wrapScalarBits_of_lt hMul]
      exact hAdd
  have hPost :
      mirNormalPost (fun r _ => r = .scalar ⟨base + a * k, 8⟩)
        (.normal ((SymVal.scalar (.uncheckedOp .add false false bVar
          (.uncheckedOp .mul false false aVar kVar))).eval env,
          ((scaleCallFin bVar aVar kVar).toMachineState scaleCallCfg env).memory)) := by
    show Value.scalar
      ((SymScalar.uncheckedOp .add false false bVar
        (.uncheckedOp .mul false false aVar kVar)).eval env) = .scalar ⟨base + a * k, 8⟩
    rw [hAddEval]
  exact symProgRunSteps_ret_sound
    (symExec_multiFrame_call_forall_under_5000hb bVar aVar kVar)
    env hConds hPost

/-! ## Pillar 2: `<5000`-Heartbeat Scalar & Signed-Shift Regressions (`ScalarShiftLemmasV2026`) -/

set_option maxHeartbeats 5000 in
/-- `u128` wrapping `.sub` & `evalWrappingSub` over abstract `scalarModulus 16`
under `maxHeartbeats = 5000`. -/
theorem scalar_u128_wrapping_sub_under_5000hb {a b : Nat}
    (ha : a < scalarModulus 16) (hb : b < scalarModulus 16)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .sub ⟨a, 16⟩ ⟨b, 16⟩ locals mem false =
      .ok (.scalar ⟨Nat.mod (a + (scalarModulus 16 - b)) (scalarModulus 16), 16⟩)
        locals mem ∧
    evalWrappingSub ⟨a, 16⟩ ⟨b, 16⟩ =
      some ⟨Nat.mod (a + (scalarModulus 16 - b)) (scalarModulus 16), 16⟩ :=
  ⟨evalScalarBinOp_sub_unsigned_eq (by decide) ha hb locals mem,
   evalWrappingSub_unsigned_eq (by decide) ha hb⟩

set_option maxHeartbeats 5000 in
/-- `usize` (`sizeBytes = 8`) `mulUnchecked` both non-overflowing and UB on
overflow under `maxHeartbeats = 5000`. -/
theorem scalar_usize_mulUnchecked_under_5000hb {a b c d : Nat}
    (ha : a < scalarModulus 8) (hb : b < scalarModulus 8)
    (hab : a * b < scalarModulus 8)
    (hGe : scalarModulus 8 ≤ c * d)
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .mulUnchecked ⟨a, 8⟩ ⟨b, 8⟩ locals mem false =
      .ok (.scalar ⟨a * b, 8⟩) locals mem ∧
    evalUncheckedMul ⟨a, 8⟩ ⟨b, 8⟩ false = some ⟨a * b, 8⟩ ∧
    evalScalarBinOp .mulUnchecked ⟨c, 8⟩ ⟨d, 8⟩ locals mem false = .ub :=
  ⟨evalScalarBinOp_mulUnchecked_unsigned_of_lt (by decide) hab locals mem,
   evalUncheckedMul_unsigned_of_lt (by decide) ha hb hab,
   evalScalarBinOp_mulUnchecked_unsigned_ub_of_ge (by decide) hGe locals mem⟩

set_option maxHeartbeats 5000 in
/-- Symbolic `i64` (`sizeBytes = 8`) and `i128` (`sizeBytes = 16`) signed
arithmetic (`add`, `sub`, `addWithOverflow`, `shr`, `lt`) under
`maxHeartbeats = 5000`. -/
theorem scalar_symbolic_i64_i128_signed_arith_under_5000hb {a b x y : Nat}
    (hGe64 : signedHalfModulus 8 ≤ a) (ha64 : a < scalarModulus 8)
    (hb64 : b < signedHalfModulus 8)
    (hGe128 : signedHalfModulus 16 ≤ x) (hx128 : x < scalarModulus 16)
    (hy128 : y < signedHalfModulus 16)
    (hRange128 : inSignedRange 16 (decodeScalar true ⟨x, 16⟩ + decodeScalar true ⟨y, 16⟩))
    (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .add ⟨a, 8⟩ ⟨b, 8⟩ locals mem true =
      .ok (.scalar ⟨encodeScalarBits 8
        (Int.negSucc (scalarModulus 8 - a - 1) + Int.ofNat b), 8⟩)
        locals mem ∧
    evalScalarBinOp .sub ⟨a, 8⟩ ⟨b, 8⟩ locals mem true =
      .ok (.scalar ⟨encodeScalarBits 8
        (Int.negSucc (scalarModulus 8 - a - 1) - Int.ofNat b), 8⟩)
        locals mem ∧
    evalScalarBinOp .addWithOverflow ⟨x, 16⟩ ⟨y, 16⟩ locals mem true =
      .ok (.aggregate 0
        [.scalar ⟨encodeScalarBits 16
          (decodeScalar true ⟨x, 16⟩ + decodeScalar true ⟨y, 16⟩), 16⟩,
         .scalar ⟨0, 1⟩]) locals mem ∧
    evalScalarBinOp .shr ⟨x, 16⟩ ⟨4, 4⟩ locals mem true =
      .ok (.scalar ⟨scalarModulus 16 -
        (Nat.div (scalarModulus 16 - x - 1) (scalarPow2 4) + 1), 16⟩)
        locals mem ∧
    evalScalarBinOp .lt ⟨x, 16⟩ ⟨y, 16⟩ locals mem true =
      .ok (.scalar ⟨1, 1⟩) locals mem :=
  ⟨by rw [evalScalarBinOp_add_signed_eq (by decide),
          decodeScalar_signed_of_ge_half (by decide) hGe64 ha64,
          decodeScalar_signed_of_lt_half (by decide) hb64],
   by rw [evalScalarBinOp_sub_signed_eq (by decide),
          decodeScalar_signed_of_ge_half (by decide) hGe64 ha64,
          decodeScalar_signed_of_lt_half (by decide) hb64],
   evalScalarBinOp_addWithOverflow_signed_of_inSignedRange (by decide) hRange128 locals mem,
   evalScalarBinOp_shr_signed_of_ge_half (by decide) (by decide) hGe128 hx128 locals mem,
   evalScalarBinOp_lt_signed_of_neg_nonneg (by decide) hGe128 hx128 hy128 locals mem⟩

set_option maxHeartbeats 5000 in
/-- Symbolic `u8` shifted right/left by signed `i32` literal `4` (plus negative
`i32` `-1` unchecked-shift UB) under `maxHeartbeats = 5000`. -/
theorem scalar_u8_shift_by_signed_i32_literal_4_under_5000hb {a : Nat}
    (ha : a < scalarModulus 1) (locals : List LocalSlot) (mem : Memory) :
    evalScalarBinOp .shr ⟨a, 1⟩ ⟨4, 4⟩ locals mem false =
      .ok (.scalar ⟨Nat.shiftRight a 4, 1⟩) locals mem ∧
    evalScalarBinOp .shl ⟨a, 1⟩ ⟨4, 4⟩ locals mem false =
      .ok (.scalar ⟨Nat.mod (Nat.shiftLeft a 4) (scalarModulus 1), 1⟩) locals mem ∧
    evalUncheckedShr ⟨a, 1⟩ ⟨4, 4⟩ false true = some ⟨Nat.shiftRight a 4, 1⟩ ∧
    evalUncheckedShl ⟨a, 1⟩ ⟨4, 4⟩ true =
      some ⟨Nat.mod (Nat.shiftLeft a 4) (scalarModulus 1), 1⟩ ∧
    evalUncheckedShl ⟨a, 1⟩ ⟨4294967295, 4⟩ true = none ∧
    evalUncheckedShr ⟨a, 1⟩ ⟨4294967295, 4⟩ false true = none :=
  ⟨evalScalarBinOp_shr_unsigned_signed_rhs_eq (by decide) (by decide) ha (by decide) locals mem,
   evalScalarBinOp_shl_unsigned_signed_rhs_eq (by decide) (by decide) ha (by decide) locals mem,
   evalUncheckedShr_unsigned_signed_rhs_of_lt (by decide) (by decide) ha (by decide) (by decide),
   evalUncheckedShl_unsigned_signed_rhs_of_lt (by decide) (by decide) ha (by decide) (by decide),
   evalUncheckedShl_ub_of_neg_rhs (by decide) (by decide) (by decide) (by decide),
   evalUncheckedShr_ub_of_neg_rhs false (by decide) (by decide) (by decide) (by decide)⟩

set_option maxHeartbeats 5000 in
/-- Concrete closed-term single-`rfl` evaluation of the trusted
`evalScalarBinOp` at the extreme widths under `maxHeartbeats = 5000`: `u128`
wrapping `3 - 5 = 2^128 - 2` and its `subWithOverflow` underflow flag, signed
`i128` `-1 + 2 = 1`, `-1 < 2`, and arithmetic `-1 >> 4 = -1`, `u8 0xF0 >> 4`
by the signed `i32` literal `4`, `u8 0xF0 >> (-1 : i32)` (masked to `7`), and
`usize` `2^32 * 2^32` unchecked-multiply UB. Guards against unary
`Nat`/`Int` recursion traps (e.g. `Int.subNatNat (2^128) k`) creeping into the
kernel evaluation path. -/
theorem scalar_concrete_extreme_width_rfl_under_5000hb :
    evalScalarBinOp .sub ⟨3, 16⟩ ⟨5, 16⟩ [] emptyMemory false =
      .ok (.scalar ⟨340282366920938463463374607431768211454, 16⟩) [] emptyMemory ∧
    evalScalarBinOp .subWithOverflow ⟨3, 16⟩ ⟨5, 16⟩ [] emptyMemory false =
      .ok (.aggregate 0
        [.scalar ⟨340282366920938463463374607431768211454, 16⟩, .scalar ⟨1, 1⟩])
        [] emptyMemory ∧
    evalScalarBinOp .add ⟨340282366920938463463374607431768211455, 16⟩ ⟨2, 16⟩
        [] emptyMemory true =
      .ok (.scalar ⟨1, 16⟩) [] emptyMemory ∧
    evalScalarBinOp .lt ⟨340282366920938463463374607431768211455, 16⟩ ⟨2, 16⟩
        [] emptyMemory true =
      .ok (.scalar ⟨1, 1⟩) [] emptyMemory ∧
    evalScalarBinOp .shr ⟨340282366920938463463374607431768211455, 16⟩ ⟨4, 4⟩
        [] emptyMemory true =
      .ok (.scalar ⟨340282366920938463463374607431768211455, 16⟩) [] emptyMemory ∧
    evalScalarBinOp .shr ⟨0xF0, 1⟩ ⟨4, 4⟩ [] emptyMemory false =
      .ok (.scalar ⟨0x0F, 1⟩) [] emptyMemory ∧
    evalScalarBinOp .shr ⟨0xF0, 1⟩ ⟨4294967295, 4⟩ [] emptyMemory false =
      .ok (.scalar ⟨1, 1⟩) [] emptyMemory ∧
    evalScalarBinOp .mulUnchecked ⟨4294967296, 8⟩ ⟨4294967296, 8⟩
        [] emptyMemory false = .ub :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Pillar 3: `Anneal.PureLift.BlockCfg` Public API Compatibility Checks -/

private def countdownStepBb (bb : Nat) (st : Nat) : BlockStepResult Nat Nat :=
  match bb with
  | 0 => if Nat.beq st 0 then .jump 2 st else .jump 1 (st - 1)
  | 1 => .jump 0 st
  | 2 => .ret (st + 42)
  | _ => .fault

/-- Exercises `modular_block_cfg_sound`, `LocalBlockVC`, `BlockCfgPartialSpec`,
`runBlockCfg`, and `test_blockCfg_jumpWrapped_and_symbolic_branchJump`
directly from `Anneal.PureLift.BlockCfg`. -/
theorem blockCfg_public_api_compat (n fuel : Nat) :
    BlockCfgPartialSpec (runBlockCfg countdownStepBb 0 n fuel) (fun r => r = 42) ∧
    runBlockCfg countdownStepBb 0 2 8 = .ret 42 ∧
    runBlockCfg countdownStepBb 0 2 1 = .diverged := by
  have hVc : LocalBlockVC countdownStepBb
      (fun bb st => bb = 0 ∨ bb = 1 ∨ (bb = 2 ∧ st = 0))
      (fun r => r = 42) := by
    intro bb st hInv
    cases hInv with
    | inl h0 =>
      subst h0
      dsimp only [countdownStepBb]
      cases hZ : Nat.beq st 0 with
      | true =>
        have hSt0 : st = 0 := Nat.eq_of_beq_eq_true hZ
        exact Or.inr (Or.inr ⟨rfl, hSt0⟩)
      | false => exact Or.inr (Or.inl rfl)
    | inr hRest =>
      cases hRest with
      | inl h1 => subst h1; exact Or.inl rfl
      | inr h2 =>
        rcases h2 with ⟨rfl, rfl⟩
        rfl
  exact ⟨modular_block_cfg_sound countdownStepBb _ _ hVc fuel 0 n (Or.inl rfl), rfl, rfl⟩

/-- Exercises `runWhileFlowSteps_cutpoint_sound`, `cfg_certificate_while_sound`,
`stepBasicBlock`, `findConvergenceBlock`, `evalArmToJoin`,
`finishConvergedBranch`, and `runBlockCfg_stepBasicBlock_handleFree` signatures
and concrete behavior on `Anneal.PureLift.BlockCfg`. -/
theorem blockCfg_while_and_handleFree_api_compat :
    (∀ {Val : Type} (alg : ValAlgebra Val) (blocks : List (BasicBlock Val))
       (bb : Nat) (st : SymState Val) (fuel : Nat) (out : FuncOut Val),
       runBlockCfg (stepBasicBlock alg blocks) bb st fuel = .ret out →
         handleFreeOut alg out = true) ∧
    (∀ {Val : Type} (alg : ValAlgebra Val) (cond : RvalOp Val)
       (body : FlowPlan Val) (retExpr : RvalOp Val) (fuel : Nat)
       (st stFinal : SymState Val) (retVal : Val),
       runWhileFlowSteps alg cond (evalPlan alg body) fuel st =
         .ok (.continuing stFinal) →
       stateCleanAtReturn stFinal = true →
       evalRval alg retExpr stFinal = some retVal →
       handleFreeOut alg ⟨retVal, collectRootMutVals stFinal.loans⟩ = true →
       runBlockCfg
         (stepBasicBlock alg
           [⟨.skip, .branch cond 1 2⟩,
            ⟨body, .goto 0⟩,
            ⟨.skip, .ret retExpr⟩])
         0 st (2 * fuel + 2) =
         .ret ⟨retVal, collectRootMutVals stFinal.loans⟩) ∧
    (∀ {Val : Type} (alg : ValAlgebra Val) (cond : RvalOp Val)
       (evalBody : SymState Val → EvalOutcome (ExecFlow Val))
       (Inv : SymState Val → Prop) (rank : SymState Val → Nat),
       (∀ s, Inv s →
         ∃ cv, evalRval alg cond s = some cv ∧
           (alg.asBool cv = some false ∨
            (alg.asBool cv = some true ∧
              ∃ s', evalBody s = .ok (.continuing s') ∧
                Inv s' ∧ rank s' < rank s))) →
       ∀ fuel s, Inv s → rank s ≤ fuel →
         ∃ sFinal,
           runWhileFlowSteps alg cond evalBody fuel s = .ok (.continuing sFinal) ∧
           Inv sFinal ∧
           ∃ cv, evalRval alg cond sFinal = some cv ∧ alg.asBool cv = some false) ∧
    (findConvergenceBlock (Val := Nat)
       [⟨.skip, .branch (.constVal 0) 1 2⟩,
        ⟨.skip, .goto 3⟩,
        ⟨.skip, .goto 3⟩,
        ⟨.skip, .ret (.constVal 0)⟩] 4 1 2 [] = some 3) ∧
    (∀ {Val : Type} (alg : ValAlgebra Val) (blocks : List (BasicBlock Val))
       (fuel joinBb : Nat) (st : SymState Val),
       evalArmToJoin alg blocks (fuel + 1) joinBb joinBb st =
         .ok (0, .continuing st)) ∧
    (∀ {Val : Type} (alg : ValAlgebra Val) (joinBb : Nat) (st : SymState Val),
       finishConvergedBranch alg 2 none joinBb (.continuing st) =
         some (.convergedJump 2 (fun out => handleFreeOutOpt alg out) joinBb st)) :=
  ⟨fun alg blocks bb st fuel out h =>
     runBlockCfg_stepBasicBlock_handleFree alg blocks fuel bb st out h,
   fun alg cond body retExpr fuel st stFinal retVal hW hC hR hF =>
     cfg_certificate_while_sound alg cond body retExpr fuel st stFinal retVal
       hW hC hR hF,
   fun alg cond evalBody Inv rank hStep fuel s hInv hRank =>
     runWhileFlowSteps_cutpoint_sound alg cond evalBody Inv rank hStep fuel s hInv hRank,
   rfl,
   fun _ _ _ joinBb st => by
     have hSelf : (joinBb == joinBb) = true := by
       change decide (joinBb = joinBb) = true
       exact decide_eq_true rfl
     show (if (joinBb == joinBb) = true then EvalOutcome.ok (0, ExecFlow.continuing st) else _) = _
     rw [hSelf]
     rfl,
   fun _ _ _ => rfl⟩

/-! ## Pillar 4: `Anneal.Generic` Positive & All 6 Negative Guard Refutations -/

/-- Control points of a minimal 2-step checked-subtraction guard block
(`subWithOverflow` + `assert(!ovf)`) followed by a single finishing step. -/
private inductive SubGuardSt where
  | start
  | mid (sv : ScalarInt) (ovf : Bool)
  | ok (n : Nat)

/-- Step relation of the guard block at byte width `sz` for `a - b`: the
`.start` transition is driven *by the trusted* `evalScalarBinOp .subWithOverflow`
result, `assert` aborts with `.done none` on overflow, and `.ok n` finishes
with `.done (some n)`. -/
private inductive SubGuardStep (sz a b : Nat) :
    SubGuardSt → StepResult SubGuardSt (Option Nat) Unit → Prop where
  | arith {sv : ScalarInt} {ovfBit : Nat}
      (h : evalScalarBinOp .subWithOverflow ⟨a, sz⟩ ⟨b, sz⟩ [] emptyMemory false =
        .ok (.aggregate 0 [.scalar sv, .scalar ⟨ovfBit, 1⟩]) [] emptyMemory) :
      SubGuardStep sz a b .start (.step (.mid sv (!Nat.beq ovfBit 0)))
  | assertOk {sv : ScalarInt} :
      SubGuardStep sz a b (.mid sv false) (.step (.ok sv.bits))
  | assertAbort {sv : ScalarInt} :
      SubGuardStep sz a b (.mid sv true) (.done none)
  | finish {n : Nat} :
      SubGuardStep sz a b (.ok n) (.done (some n))

/-- Exact postcondition of the checked-subtraction guard block: returns
`some (a - b)` iff `b ≤ a`, and aborts with `none` iff `a < b`. -/
private def subGuardExactPost (a b : Nat) (out : Option Nat) : Prop :=
  (b ≤ a → out = some (a - b)) ∧ (a < b → out = none)

/-- `WpWithinFuel.step_subWithOverflow_assert` on the guard block: for every
nonzero width and in-range minuend, either the block reaches `.ok (a - b)`
under `b ≤ a`, or it aborts with `none` under `a < b` (never vacuously weak). -/
private theorem subGuard_wp (sz a b : Nat) (hsz : 0 < sz)
    (ha : a < scalarModulus sz) :
    WpWithinFuel (SubGuardStep sz a b)
      (fun s => b ≤ a ∧ s = .ok (a - b))
      (subGuardExactPost a b) .start :=
  WpWithinFuel.step_subWithOverflow_assert (step := SubGuardStep sz a b)
    (stop := fun s => b ≤ a ∧ s = .ok (a - b))
    (post := subGuardExactPost a b)
    [] emptyMemory (fun sv ovf => SubGuardSt.mid sv ovf) (fun n => SubGuardSt.ok n)
    none hsz ha
    (fun sv ovfBit hEval =>
      ⟨⟨_, .arith hEval⟩, fun r hr => by
        cases hr with
        | arith h' =>
          rw [hEval] at h'
          injection h' with hValEq _ _
          injection hValEq with _ hListEq
          injection hListEq with hSvEq hTailEq
          injection hTailEq with hFlagEq _
          injection hSvEq with hSv
          injection hFlagEq with hFlagSc
          injection hFlagSc with hOvf _
          subst hSv hOvf
          rfl⟩)
    (fun sv ovf => by
      cases ovf with
      | false =>
        exact ⟨⟨_, .assertOk⟩, fun r hr => by cases hr; exact rfl⟩
      | true =>
        exact ⟨⟨_, .assertAbort⟩, fun r hr => by cases hr; exact rfl⟩)
    (fun hLe => ⟨0, hLe, rfl⟩)
    (fun hLt => ⟨fun hLe => False.elim (Nat.not_lt_of_ge hLe hLt), fun _ => rfl⟩)

/-- Guard-block insertion (`UniformWpWithinFuel.insert_checked_block`): the
checked block `{start} → {b ≤ a ∧ ok (a - b)}` composed with the downstream
finishing step `{b ≤ a ∧ ok (a - b)} → ⊥` yields a total specification
`{start} → ⊥` with the **exact** non-tautological postcondition
`subGuardExactPost a b` (`some (a - b)` iff `b ≤ a`, `none` iff `a < b`). -/
private theorem subGuard_total (sz a b : Nat) (hsz : 0 < sz)
    (ha : a < scalarModulus sz) :
    UniformWpWithinFuel (SubGuardStep sz a b) (fun s => s = .start)
      (fun _ => False) (subGuardExactPost a b) := by
  have ⟨f, hf⟩ := subGuard_wp sz a b hsz ha
  have hGuard :
      UniformWpWithinFuel (SubGuardStep sz a b) (fun s => s = .start)
        (fun s => b ≤ a ∧ s = .ok (a - b)) (subGuardExactPost a b) :=
    ⟨f, fun s hs => by subst hs; exact hf⟩
  have hDown :
      UniformWpWithinFuel (SubGuardStep sz a b)
        (fun s => b ≤ a ∧ s = .ok (a - b))
        (fun _ => False) (subGuardExactPost a b) :=
    ⟨1, fun s ⟨hLe, hEq⟩ => by
      subst hEq
      refine .inr ⟨⟨_, .finish⟩, fun r hr => ?_⟩
      cases hr
      exact ⟨fun _ => rfl, fun hLt => False.elim (Nat.not_lt_of_ge hLe hLt)⟩⟩
  exact UniformWpWithinFuel.insert_checked_block hGuard hDown

set_option maxHeartbeats 5000 in
/-- Exact two's-complement underflow law
(`evalScalarBinOp_subWithOverflow_unsigned_underflow_eq`) at symbolic `u128`
and `u8` operands, cross-checked against the closed-term `rfl` value
`3 - 5 = 2^128 - 2` from `scalar_concrete_extreme_width_rfl_under_5000hb`. -/
theorem generic_subWithOverflow_underflow_exact_check :
    (∀ a b : Nat, a < b → b < scalarModulus 16 →
      evalScalarBinOp .subWithOverflow ⟨a, 16⟩ ⟨b, 16⟩ [] emptyMemory false =
        .ok (.aggregate 0 [.scalar ⟨scalarModulus 16 - (b - a), 16⟩, .scalar ⟨1, 1⟩])
          [] emptyMemory) ∧
    (∀ a b : Nat, a < b → b < scalarModulus 1 →
      evalScalarBinOp .subWithOverflow ⟨a, 1⟩ ⟨b, 1⟩ [] emptyMemory false =
        .ok (.aggregate 0 [.scalar ⟨scalarModulus 1 - (b - a), 1⟩, .scalar ⟨1, 1⟩])
          [] emptyMemory) ∧
    scalarModulus 16 - (5 - 3) = 340282366920938463463374607431768211454 :=
  ⟨fun _ _ hLt hb =>
     evalScalarBinOp_subWithOverflow_unsigned_underflow_eq (by decide) hLt hb [] emptyMemory,
   fun _ _ hLt hb =>
     evalScalarBinOp_subWithOverflow_unsigned_underflow_eq (by decide) hLt hb [] emptyMemory,
   rfl⟩

/-- Deterministic countdown evaluator for `StepWithinFuel` tests. -/
private def evalDec : Nat → StepResult Nat Nat Unit := fun k =>
  match k with
  | 0 => .done 0
  | m + 1 => .step m

/-- Direct test of `FuelCut`: `WpWithinFuel.step_subWithOverflow_assert` on
`u8` (`sz = 1`) and `u128` (`sz = 16`) guard blocks (both the non-underflow
`some (a - b)` and the underflow-abort `none` outcome),
`UniformWpWithinFuel.insert_checked_block` with exact `subGuardExactPost`,
`TerminatesWithinFuel.trace_safe` on the `ZcScanStep` loop, and
`StepWithinFuel.loop_nat` + `stepWithinFuel_false_iff_exists_execStepOutcome`. -/
theorem generic_fuelCut_combinators_check (a b : Nat) (ha : a < scalarModulus 16) :
    (b ≤ a →
      evalScalarBinOp .subWithOverflow ⟨a, 16⟩ ⟨b, 16⟩ [] emptyMemory false =
        .ok (.aggregate 0 [.scalar ⟨a - b, 16⟩, .scalar ⟨0, 1⟩]) [] emptyMemory) ∧
    (a < b →
      ∃ wrapped : ScalarInt,
        wrapped.sizeBytes = 16 ∧
        evalScalarBinOp .subWithOverflow ⟨a, 16⟩ ⟨b, 16⟩ [] emptyMemory false =
          .ok (.aggregate 0 [.scalar wrapped, .scalar ⟨1, 1⟩]) [] emptyMemory) ∧
    WpWithinFuel (SubGuardStep 16 a b) (fun s => b ≤ a ∧ s = .ok (a - b))
      (subGuardExactPost a b) .start ∧
    TerminatesWithinFuel (SubGuardStep 1 200 7) (fun out => out = some 193) .start ∧
    TerminatesWithinFuel (SubGuardStep 1 7 200) (fun out => out = none) .start ∧
    UniformWpWithinFuel (SubGuardStep 16 a b) (fun s => s = .start)
      (fun _ => False) (subGuardExactPost a b) ∧
    (∀ (oc : Bool) (n : Nat) (s : ZcScanState),
      n < scalarModulus 8 →
      RelStepStar (ZcScanStep oc) ⟨.loopHead, n, entryMemWithCallerV2026 demoCallerMem⟩ s →
      (∃ r, ZcScanStep oc s r) ∧
        (∀ r, ZcScanStep oc s r → ∀ k, r ≠ .fault k) ∧
        (∀ out, ZcScanStep oc s (.done out) → zcPost out)) ∧
    (∀ n, StepWithinFuel evalDec (fun _ => False) (fun out => out = 0) n) ∧
    (∀ n, ∃ fuel, execStepOutcome evalDec (fun out => out = 0) (fun _ => False) fuel n) := by
  have hLoop : ∀ n, StepWithinFuel evalDec (fun _ => False) (fun out => out = 0) n :=
    fun n =>
      StepWithinFuel.loop_nat (eval := evalDec)
        (inv := fun k s => s = k) (exitInv := fun _ => False) (post := fun out => out = 0)
        (fun s hs => by rw [hs]; exact StepWithinFuel.det_done rfl rfl)
        (fun k s hs => by
          rw [hs]
          exact StepWithinFuel.det_step rfl ⟨0, Or.inl rfl⟩)
        n n rfl
  have hOk200 :
      TerminatesWithinFuel (SubGuardStep 1 200 7) (fun out => out = some 193) .start := by
    have ⟨f, hf⟩ := subGuard_total 1 200 7 (by decide) (by decide)
    exact (terminatesWithinFuel_iff _ _ _).mpr
      ⟨f, WpUntilFuel.mono (fun _ h => h) (fun out hout => hout.1 (by decide)) (hf .start rfl)⟩
  have hAbort7 :
      TerminatesWithinFuel (SubGuardStep 1 7 200) (fun out => out = none) .start := by
    have ⟨f, hf⟩ := subGuard_total 1 7 200 (by decide) (by decide)
    exact (terminatesWithinFuel_iff _ _ _).mpr
      ⟨f, WpUntilFuel.mono (fun _ h => h) (fun out hout => hout.2 (by decide)) (hf .start rfl)⟩
  exact ⟨fun hLe =>
           evalScalarBinOp_subWithOverflow_unsigned_ok (by decide : 0 < 16) hLe ha
             [] emptyMemory,
         fun hLt =>
           evalScalarBinOp_subWithOverflow_unsigned_underflow (by decide : 0 < 16) hLt
             [] emptyMemory,
         subGuard_wp 16 a b (by decide) ha,
         hOk200,
         hAbort7,
         subGuard_total 16 a b (by decide) ha,
         fun oc n s hn hReach =>
           ((canary_zerocopy_try_from_bytes_overflow_insertion_invariance oc).2 n hn).trace_safe
             hReach,
         hLoop,
         fun n => (stepWithinFuel_false_iff_exists_execStepOutcome evalDec _ n).mp (hLoop n)⟩

/-- Exercises `MemFrameExtV2026` typed store/load (`storeV2026Typed_unkept_memFrameExt`,
`MemFrameExtV2026.loadV2026Typed_some`), `writeV2026Uninit_unkept_memFrameExt`,
`clearPaddingByMask`, `MemFrameExtV2026.antitone_keep`, and `TraitCallFrameV2026`
`spansCompatible`, `mergeTraitCallMem_preserves_unprojected`,
`mergeTraitCallMem_preserves_readonly_spans`, and
`mergeTraitCallMem_memFrameExt_unprojected`. -/
theorem generic_memFrameExt_and_traitCallFrame_positive_suite
    (newWindow : List AbstractByte)
    (hWinLen : newWindow.length = 16)
    (hWinProv : bytesProvInTraitAllocs [] newWindow = true) :
    (clearPaddingByMask [true, false, true, false]
      [.init 0xAA none, .init 0xBB none, .init 0xCC none, .init 0xDD none] =
      [.init 0xAA none, .uninit, .init 0xCC none, .uninit]) ∧
    (let m₀ := entryMemWithCallerV2026 demoCallerMem
     ∃ mStored mUninit,
       storeV2026Typed testLayouts u8Ty m₀ ⟨12, 0⟩ 1 (.scalar ⟨0x5A, 1⟩) = some mStored ∧
       writeV2026Uninit mStored ⟨12, 1⟩ 1 1 = some mUninit ∧
       MemFrameExtV2026 (keepExcept 12) m₀ mUninit ∧
       MemFrameExtV2026 (keepInAllocs [callerParamAlloc]) m₀ mUninit ∧
       loadV2026Typed testLayouts u8Ty mUninit ⟨10, 0⟩ 1 1 = some (.scalar ⟨0xAA, 1⟩)) ∧
    (let m₀ := entryMemWithCallerV2026 demoCallerMem
     let (m₁, placeTmp) := promoteStackBytes m₀ 8 (sampleInitBytes 8 0x01)
     let ds1 : List OpenCallArgDesc := [.sharedParamRef 16 8 false ptrParamP]
     let spans := descListSpans ds1
     let callCm := projectTraitCallMem m₁ spans
     spansCompatible spans = true ∧
       mergeTraitCallMem m₁ spans callCm callCm (.scalar ⟨64, 8⟩) =
         some (m₁, callCm, .scalar ⟨64, 8⟩) ∧
       ∃ m₂, deallocateV2026Stack m₁ placeTmp = some m₂ ∧
         MemFrameExtV2026 (keepBelow m₀.nextAllocId) m₀ m₂) ∧
    (∀ overflowChecks : Bool,
      ∀ n, n < scalarModulus 8 →
        TerminatesWithinFuel (ZcScanStep overflowChecks) zcPost
          ⟨.loopHead, n, entryMemWithCallerV2026 demoCallerMem⟩) ∧
    (let m₀ := entryMemWithCallerV2026 demoCallerMem
     let dsMut : List OpenCallArgDesc :=
       [.mutParamRef 16 8 ptrMutH, .closedSliceRef false 1 1 ptrSliceB 16]
     let spans := descListSpans dsMut
     let callCm := projectTraitCallMem m₀ spans
     let cm' := updateCallerAllocWindow callCm 12 8 newWindow
     ∃ m₂,
       mergeTraitCallMem m₀ spans callCm cm' .unit = some (m₂, cm', .unit) ∧
       CanonicalMemV2026 m₂ ∧
       MemFrameExtV2026
         (fun aid => !spans.any (fun sp => Nat.beq sp.allocId aid)) m₀ m₂ ∧
       MemFrameExtV2026 (keepExcept 12) m₀ m₂ ∧
       findV2026Alloc 13 m₂.allocs = some callerUnprojectedAlloc ∧
       (∃ a a2,
         findV2026Alloc 11 m₀.allocs = some a ∧
         findV2026Alloc 11 m₂.allocs = some a2 ∧
         a2.live = a.live ∧
         (a2.bytes.drop 4).take 16 = (a.bytes.drop 4).take 16)) := by
  have h1 := canary_unary_shared_ref_frame_lifecycle
  have h3 := canary_mut_hasher_and_slice_window_splice newWindow hWinLen hWinProv
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · let m₀ := entryMemWithCallerV2026 demoCallerMem
    have hCan₀ : CanonicalMemV2026 m₀ :=
      canonicalMemV2026_entryMemWithCallerV2026 demoCallerMem_valid
    have hStore :
        ∃ mStored,
          storeV2026Typed testLayouts u8Ty m₀ ⟨12, 0⟩ 1 (.scalar ⟨0x5A, 1⟩) =
            some mStored := ⟨_, rfl⟩
    have ⟨mStored, hS⟩ := hStore
    have hExt1 : MemFrameExtV2026 (keepExcept 12) m₀ mStored :=
      storeV2026Typed_unkept_memFrameExt hCan₀ rfl hS
    have hUninit :
        ∃ mUninit, writeV2026Uninit mStored ⟨12, 1⟩ 1 1 = some mUninit := by
      -- Since `mStored` is concrete via `rfl`, write at offset 1 succeeds.
      have hW :=
        (by
          cases hS
          exact ⟨_, rfl⟩ :
          ∃ mUninit, writeV2026Uninit mStored ⟨12, 1⟩ 1 1 = some mUninit)
      exact hW
    have ⟨mUninit, hU⟩ := hUninit
    have hExt2 : MemFrameExtV2026 (keepExcept 12) mStored mUninit :=
      writeV2026Uninit_unkept_memFrameExt hExt1.canonRight rfl hU
    have hExt02 : MemFrameExtV2026 (keepExcept 12) m₀ mUninit := hExt1.trans hExt2
    have hAnti : MemFrameExtV2026 (keepInAllocs [callerParamAlloc]) m₀ mUninit :=
      hExt02.antitone_keep (fun aid hIn => by
        dsimp only [keepInAllocs, findV2026Alloc, callerParamAlloc] at hIn
        cases hEq : Nat.beq 10 aid with
        | false => rw [hEq] at hIn; nomatch hIn
        | true =>
          have h10 : aid = 10 := (Nat.eq_of_beq_eq_true hEq).symm
          subst h10; rfl)
    have hLoad0 :
        loadV2026Typed testLayouts u8Ty m₀ ⟨10, 0⟩ 1 1 = some (.scalar ⟨0xAA, 1⟩) := rfl
    have hLoad2 := hAnti.loadV2026Typed_some rfl hLoad0
    exact ⟨mStored, mUninit, hS, hU, hExt02, hAnti, hLoad2⟩
  · exact ⟨h1.2.2.1, h1.2.2.2.2.2.1,
           let ⟨m₂, hD, hExt, _, _⟩ := h1.2.2.2.2.2.2
           ⟨m₂, hD, hExt⟩⟩
  · intro oc n hn
    exact (canary_zerocopy_try_from_bytes_overflow_insertion_invariance oc).2 n hn
  · let m₀ := entryMemWithCallerV2026 demoCallerMem
    have hCan₀ : CanonicalMemV2026 m₀ :=
      canonicalMemV2026_entryMemWithCallerV2026 demoCallerMem_valid
    let ⟨m₂, hM, hExt, h13, _, _⟩ := h3.2.2
    have ⟨hCan₂, hExtUnproj⟩ := mergeTraitCallMem_memFrameExt_unprojected hCan₀ hM
    have hRoSlice :=
      mergeTraitCallMem_preserves_readonly_spans hCan₀ hM
        { isMut := false, isWritable := false, isOwnedHeap := false
          allocId := 11, offset := 4, size := 16 }
        (.tail _ (.head _)) rfl
        (fun sp2 hIn _ => by
          cases hIn with
          | head _ => rfl
          | tail _ ht =>
            cases ht with
            | head _ => rfl
            | tail _ hn => nomatch hn)
    exact ⟨m₂, hM, hCan₂, hExtUnproj, hExt, h13, hRoSlice⟩

/-- Descriptor-level read-only frame soundness
(`mergeTraitCallMem_preserves_readonly_descList`) on the `[&mut H, &[u8]]`
signature for an arbitrary symbolic window write-back: every read-only span
of the signature (the `&[u8]` slice on allocation `11`) keeps its liveness
and exact bytes, with no owned-heap side condition. -/
theorem generic_readonly_descList_frame_check
    (newWindow : List AbstractByte)
    (hWinLen : newWindow.length = 16)
    (hWinProv : bytesProvInTraitAllocs [] newWindow = true) :
    let m₀ := entryMemWithCallerV2026 demoCallerMem
    let dsMut : List OpenCallArgDesc :=
      [.mutParamRef 16 8 ptrMutH, .closedSliceRef false 1 1 ptrSliceB 16]
    let spans := descListSpans dsMut
    let callCm := projectTraitCallMem m₀ spans
    let cm' := updateCallerAllocWindow callCm 12 8 newWindow
    ∃ m₂,
      mergeTraitCallMem m₀ spans callCm cm' .unit = some (m₂, cm', .unit) ∧
      ∀ sp, sp ∈ spans → sp.isWritable = false →
        ∃ a a2,
          findV2026Alloc sp.allocId m₀.allocs = some a ∧
          findV2026Alloc sp.allocId m₂.allocs = some a2 ∧
          a.live = true ∧
          a2.live = true ∧
          (a2.bytes.drop sp.offset).take sp.size =
            (a.bytes.drop sp.offset).take sp.size := by
  intro m₀ dsMut spans callCm cm'
  have hCan₀ : CanonicalMemV2026 m₀ :=
    canonicalMemV2026_entryMemWithCallerV2026 demoCallerMem_valid
  have hValid : descListValidInMem m₀ dsMut = true := rfl
  have h3 := canary_mut_hasher_and_slice_window_splice newWindow hWinLen hWinProv
  let ⟨m₂, hM, _⟩ := h3.2.2
  exact ⟨m₂, hM, mergeTraitCallMem_preserves_readonly_descList hCan₀ hValid hM⟩

/-- Exercises `UniformWpWithinFuel.call_bracket`, `WpWithinFuel.bind_uniform`,
`WpWithinFuel.bind_state`, `WpWithinFuel.step_rel`, and
`StepWithinFuel.bind_block` on a 3-stage deterministic/relational transition
chain (`0 → 1 → 2 → done 42`). -/
theorem generic_fuelCut_call_bracket_and_bind_check :
    let stepFn : Nat → StepResult Nat Nat Unit := fun s =>
      match s with
      | 0 => .step 1
      | 1 => .step 2
      | _ => .done 42
    StepWithinFuel stepFn (fun _ => False) (fun out => out = 42) 0 ∧
      WpWithinFuel (fun s r => r = stepFn s) (fun _ => False) (fun out => out = 42) 0 ∧
      UniformWpWithinFuel (fun s r => r = stepFn s)
        (fun s => s = 0) (fun _ => False) (fun out => out = 42) := by
  intro stepFn
  have h01 : StepWithinFuel stepFn (fun s => s = 1) (fun out => out = 42) 0 :=
    StepWithinFuel.det_step rfl ⟨0, rfl⟩
  have h12 : StepWithinFuel stepFn (fun s => s = 2) (fun out => out = 42) 1 :=
    StepWithinFuel.det_step rfl ⟨0, rfl⟩
  have h2Done : StepWithinFuel stepFn (fun _ => False) (fun out => out = 42) 2 :=
    StepWithinFuel.det_done rfl rfl
  have hDet : StepWithinFuel stepFn (fun _ => False) (fun out => out = 42) 0 :=
    StepWithinFuel.bind_block h01 (fun s hs => by
      rw [hs]
      exact StepWithinFuel.bind_block h12 (fun t ht => by rw [ht]; exact h2Done))
  have hW01 :
      WpWithinFuel (fun s r => r = stepFn s) (fun s => s = 1) (fun out => out = 42) 0 :=
    WpWithinFuel.step_rel (mid := fun s => s = 1)
      ⟨.step 1, rfl⟩
      (fun r hr => by rw [hr]; exact rfl)
      ⟨0, fun _ hs => hs⟩
  have hW12 :
      WpWithinFuel (fun s r => r = stepFn s) (fun s => s = 2) (fun out => out = 42) 1 :=
    WpWithinFuel.step_rel (mid := fun s => s = 2)
      ⟨.step 2, rfl⟩
      (fun r hr => by rw [hr]; exact rfl)
      ⟨0, fun _ hs => hs⟩
  have hW2Done :
      WpWithinFuel (fun s r => r = stepFn s) (fun _ => False) (fun out => out = 42) 2 :=
    WpWithinFuel.step_rel (mid := fun _ => False)
      ⟨.done 42, rfl⟩
      (fun r hr => by rw [hr]; exact rfl)
      ⟨0, fun _ h => False.elim h⟩
  have hU01 :
      UniformWpWithinFuel (fun s r => r = stepFn s)
        (fun s => s = 0) (fun s => s = 1) (fun out => out = 42) :=
    let ⟨f, hf⟩ := hW01
    ⟨f, fun s hs => by rw [hs]; exact hf⟩
  have hU12 :
      UniformWpWithinFuel (fun s r => r = stepFn s)
        (fun s => s = 1) (fun s => s = 2) (fun out => out = 42) :=
    let ⟨f, hf⟩ := hW12
    ⟨f, fun s hs => by rw [hs]; exact hf⟩
  have hU2Done :
      UniformWpWithinFuel (fun s r => r = stepFn s)
        (fun s => s = 2) (fun _ => False) (fun out => out = 42) :=
    let ⟨f, hf⟩ := hW2Done
    ⟨f, fun s hs => by rw [hs]; exact hf⟩
  have hCall :
      UniformWpWithinFuel (fun s r => r = stepFn s)
        (fun s => s = 0) (fun _ => False) (fun out => out = 42) :=
    UniformWpWithinFuel.call_bracket hU01
      (fun s hs => by
        rw [hs]
        exact ⟨⟨.step 2, rfl⟩, fun r hr => by rw [hr]; exact rfl⟩)
      hU2Done
  have hRelBind :
      WpWithinFuel (fun s r => r = stepFn s) (fun _ => False) (fun out => out = 42) 0 :=
    WpWithinFuel.bind_state hW01 (WpWithinFuel.bind_uniform hW12 hU2Done)
  exact ⟨hDet, hRelBind, hCall⟩

/-- Exercises byte-level write-confinement soundness
(`mergeTraitCallMem_writes_confined_descList`) on `[&mut H, &[u8]]` with an
arbitrary symbolic window write-back: verifies that allocation `12` (`24` bytes)
preserves every prefix byte `i < 8` outside the writable `[8, 24)` window, and
immutable allocation `10` preserves every byte index `i`. -/
theorem generic_write_confinement_check
    (newWindow : List AbstractByte)
    (hWinLen : newWindow.length = 16)
    (hWinProv : bytesProvInTraitAllocs [] newWindow = true) :
    let m₀ := entryMemWithCallerV2026 demoCallerMem
    let dsMut : List OpenCallArgDesc :=
      [.mutParamRef 16 8 ptrMutH, .closedSliceRef false 1 1 ptrSliceB 16]
    let spans := descListSpans dsMut
    let callCm := projectTraitCallMem m₀ spans
    let cm' := updateCallerAllocWindow callCm 12 8 newWindow
    ∃ m₂ a12 a10,
      mergeTraitCallMem m₀ spans callCm cm' .unit = some (m₂, cm', .unit) ∧
      findV2026Alloc 12 m₂.allocs = some a12 ∧
      a12.bytes.length = 24 ∧
      (∀ i : Nat, i < 8 →
        (a12.bytes.drop i).head? = (callerHasherAlloc.bytes.drop i).head?) ∧
      findV2026Alloc 10 m₂.allocs = some a10 ∧
      ∀ i : Nat, (a10.bytes.drop i).head? = (callerParamAlloc.bytes.drop i).head? := by
  intro m₀ dsMut spans callCm cm'
  have hCan₀ : CanonicalMemV2026 m₀ :=
    canonicalMemV2026_entryMemWithCallerV2026 demoCallerMem_valid
  have hValid : descListValidInMem m₀ dsMut = true := rfl
  have h3 := canary_mut_hasher_and_slice_window_splice newWindow hWinLen hWinProv
  let ⟨m₂, hM, _⟩ := h3.2.2
  have hConf := mergeTraitCallMem_writes_confined_descList hCan₀ hValid hM
  have ⟨a12, hF12, _, _, _, _, hLen12, hB12⟩ := hConf 12 callerHasherAlloc rfl
  have ⟨a10, hF10, _, _, _, _, _, hB10⟩ := hConf 10 callerParamAlloc rfl
  refine ⟨m₂, a12, a10, hM, hF12, hLen12.trans rfl, ?_,
          hF10, fun i => hB10 i (.inl rfl)⟩
  intro i hi
  apply hB12 i (.inr ?_)
  change (true && true && Nat.ble 8 i && Nat.blt i 24 || false) = false
  rw [(nat_ble_false_iff 8 i).mpr hi]
  rfl

/-- Multi-allocation fresh callee remapping with inter-allocation provenance
bytes (`remapTraitAllocBytes`), paired with a forged-provenance rejection
check (`bytesProvInTraitAllocs`):
- Two colliding fresh callee allocations (`id = 3` and `id = 5`, where alloc
  `5` holds a byte with provenance `(3, 7)`) are relocated to `14` and `15`,
  alloc `5`'s byte provenance is rewritten `(3, 7) → (14, 7)`, and the merged
  memory satisfies `CanonicalMemV2026 m₂`.
- A fresh callee allocation carrying forged provenance `(99, 0)` (not present
  in `cm'`) is rejected (`none`), while the identical allocation with valid
  caller provenance `(12, 0)` is accepted. -/
theorem generic_multi_fresh_alloc_prov_remap_and_forged_prov_check :
    let m₀ := entryMemWithCallerV2026 demoCallerMem
    let spans := descListSpans [.mutParamRef 16 8 ptrMutH]
    let callCm := projectTraitCallMem m₀ spans
    let allocA : V2026ByteAlloc :=
      { allocId := 3, alignBytes := 8, mutability := .mut
      , bytes := [.init 0x11 none], live := true }
    let allocB : V2026ByteAlloc :=
      { allocId := 5, alignBytes := 8, mutability := .mut
      , bytes := [.init 0x22 (some (3, 7))], live := true }
    let allocForged : V2026ByteAlloc :=
      { allocId := 5, alignBytes := 8, mutability := .mut
      , bytes := [.init 0x22 (some (99, 0))], live := true }
    let allocValidProv : V2026ByteAlloc :=
      { allocId := 5, alignBytes := 8, mutability := .mut
      , bytes := [.init 0x22 (some (12, 0))], live := true }
    (∃ m₂ cm₂,
      mergeTraitCallMem m₀ spans callCm ⟨callCm.allocs ++ [allocA, allocB]⟩
          (.ptr ⟨5, 0⟩ 8) = some (m₂, cm₂, .ptr ⟨15, 0⟩ 8) ∧
      findV2026Alloc 14 m₂.allocs = some { allocA with allocId := 14 } ∧
      findV2026Alloc 15 m₂.allocs =
        some { allocB with allocId := 15, bytes := [.init 0x22 (some (14, 7))] } ∧
      CanonicalMemV2026 m₂) ∧
    mergeTraitCallMem m₀ spans callCm ⟨callCm.allocs ++ [allocForged]⟩ .unit = none ∧
    (∃ m₃ cm₃,
      mergeTraitCallMem m₀ spans callCm ⟨callCm.allocs ++ [allocValidProv]⟩ .unit =
        some (m₃, cm₃, .unit)) := by
  intro m₀ spans callCm allocA allocB allocForged allocValidProv
  have hCan₀ : CanonicalMemV2026 m₀ :=
    canonicalMemV2026_entryMemWithCallerV2026 demoCallerMem_valid
  have hMergeAB :
      ∃ m₂ cm₂,
        mergeTraitCallMem m₀ spans callCm ⟨callCm.allocs ++ [allocA, allocB]⟩
          (.ptr ⟨5, 0⟩ 8) = some (m₂, cm₂, .ptr ⟨15, 0⟩ 8) := ⟨_, _, rfl⟩
  have ⟨m₂, cm₂, hM⟩ := hMergeAB
  have hCan₂ := (mergeTraitCallMem_memFrameExt_unprojected hCan₀ hM).1
  refine ⟨⟨m₂, cm₂, hM, ?_, ?_, hCan₂⟩, rfl, ⟨_, _, rfl⟩⟩
  · cases hM; rfl
  · cases hM; rfl

/-- Callee-agnostic mutable-head frame rule
(`mergeTraitCallMem_mut_head_descList_memFrameExt_keepExcept`, Theorem 6h) on
`[&mut H, &[u8]]`: for ANY callee post-state accepted by `mergeTraitCallMem`,
caller memory is a `MemFrameExtV2026 (keepExcept 12)` extension, both arguments
stay valid, and allocation `12` preserves every byte outside `[8, 24)`, with
non-vacuity witnesses for both window-mutating and fresh-allocating callees. -/
theorem generic_callee_agnostic_mut_head_call_check :
    let m₀ := entryMemWithCallerV2026 demoCallerMem
    let dsMut : List OpenCallArgDesc :=
      [ .mutParamRef 16 8 ptrMutH
      , .closedSliceRef false 1 1 ptrSliceB 16 ]
    let spans := descListSpans dsMut
    let callCm := projectTraitCallMem m₀ spans
    (∀ (cm' cm₂ : V2026CallerMem) (retVal ret₂ : Value) (m₂ : V2026ByteMem),
      mergeTraitCallMem m₀ spans callCm cm' retVal = some (m₂, cm₂, ret₂) →
      MemFrameExtV2026 (keepExcept 12) m₀ m₂ ∧
        descListValidInMem m₂ dsMut = true ∧
        ∃ aH2,
          findV2026Alloc 12 m₂.allocs = some aH2 ∧
          aH2.bytes.length = 24 ∧
          ∀ i : Nat, (i < 8 ∨ 24 ≤ i) →
            (aH2.bytes.drop i).head? = (callerHasherAlloc.bytes.drop i).head?) ∧
      (∃ m₂ cm₂,
        mergeTraitCallMem m₀ spans callCm
          ⟨(updateCallerAllocWindow callCm 12 8 (sampleInitBytes 16 0x7E)).allocs ++
            [calleeFreshAlloc]⟩ (.ptr ⟨3, 0⟩ 8) =
          some (m₂, cm₂, .ptr ⟨14, 0⟩ 8)) :=
  ⟨canary_callee_agnostic_mut_head_trait_call.1,
   canary_callee_agnostic_mut_head_trait_call.2.2⟩

/-- Callee-agnostic read-only trait-call frame rule
(`mergeTraitCallMem_readOnly_descList_memFrameExt_keepAll`, Theorem 6g) on the
5-argument read-only signature `[&P, u64, usize, usize, usize]`: for ANY callee
post-state accepted by the merge, caller memory is a `MemFrameExtV2026 keepAll`
extension (all pre-existing allocations byte-identical), plus the
`[&P, &[u8], usize]` canary's caller-snapshot invariance. -/
theorem generic_callee_agnostic_readonly_call_check :
    (let m₀ := entryMemWithCallerV2026 demoCallerMem
     let ds5 : List OpenCallArgDesc :=
       [ .sharedParamRef 16 8 false ptrParamP
       , .closedScalar u64TyV2026 (.scalar ⟨7, 8⟩)
       , .closedScalar usizeTyV2026 (.scalar ⟨0, 8⟩)
       , .closedScalar usizeTyV2026 (.scalar ⟨512, 8⟩)
       , .closedScalar usizeTyV2026 (.scalar ⟨1024, 8⟩) ]
     ∀ (cm' cm₂ : V2026CallerMem) (retVal ret₂ : Value) (m₂ : V2026ByteMem),
       mergeTraitCallMem m₀ (descListSpans ds5)
           (projectTraitCallMem m₀ (descListSpans ds5)) cm' retVal =
         some (m₂, cm₂, ret₂) →
       MemFrameExtV2026 keepAll m₀ m₂) ∧
    (let m₀ := entryMemWithCallerV2026 demoCallerMem
     let dsRo : List OpenCallArgDesc :=
       [ .sharedParamRef 16 8 false ptrParamP
       , .closedSliceRef false 1 1 ptrSliceB 16
       , .closedScalar usizeTyV2026 (.scalar ⟨512, 8⟩) ]
     ∀ (cm' cm₂ : V2026CallerMem) (retVal ret₂ : Value) (m₂ : V2026ByteMem),
       mergeTraitCallMem m₀ (descListSpans dsRo)
           (projectTraitCallMem m₀ (descListSpans dsRo)) cm' retVal =
         some (m₂, cm₂, ret₂) →
       extractCallerMemoryV2026 demoCallerMem m₂ = demoCallerMem) := by
  refine ⟨fun cm' cm₂ retVal ret₂ m₂ hM =>
            mergeTraitCallMem_readOnly_descList_memFrameExt_keepAll
              (canonicalMemV2026_entryMemWithCallerV2026 demoCallerMem_valid)
              rfl rfl hM,
          fun cm' cm₂ retVal ret₂ m₂ hM =>
            (canary_callee_agnostic_readonly_trait_call.1 cm' cm₂ retVal ret₂ m₂
              hM).2.1⟩

/-- Fresh callee allocation remapping in `mergeTraitCallMem`: a callee
allocation with colliding id `3` is relocated to the fresh caller id `14`, both
thin pointer and aggregate fat-pointer return values are rewritten accordingly,
and the merged memory is a canonical `MemFrameExtV2026 keepAll` extension of
the entry memory. -/
theorem generic_fresh_callee_alloc_remap_check :
    let m₀ := entryMemWithCallerV2026 demoCallerMem
    let spans := descListSpans [.mutParamRef 16 8 ptrMutH]
    let callCm := projectTraitCallMem m₀ spans
    ∃ m₂ cm₂,
      mergeTraitCallMem m₀ spans callCm ⟨callCm.allocs ++ [calleeFreshAlloc]⟩
          (.ptr ⟨3, 0⟩ 8) = some (m₂, cm₂, .ptr ⟨14, 0⟩ 8) ∧
        mergeTraitCallMem m₀ spans callCm ⟨callCm.allocs ++ [calleeFreshAlloc]⟩
          (.aggregate 0 [.ptr ⟨3, 0⟩ 8, .scalar ⟨4, 8⟩]) =
          some (m₂, cm₂, .aggregate 0 [.ptr ⟨14, 0⟩ 8, .scalar ⟨4, 8⟩]) ∧
        findV2026Alloc 3 m₂.allocs = none ∧
        findV2026Alloc 14 m₂.allocs = some { calleeFreshAlloc with allocId := 14 } ∧
        CanonicalMemV2026 m₂ ∧
        MemFrameExtV2026 keepAll m₀ m₂ := by
  intro m₀ spans callCm
  have ⟨_, ⟨cm₂, hM, hMAgg⟩, h14, h3, hCan, hExt⟩ := canary_fresh_callee_alloc_remapped
  exact ⟨_, cm₂, hM, hMAgg, h3, h14, hCan, hExt⟩

/-- All 6 negative guard-refutation canaries bundled and re-checked, each
paired with its accepting contrast witness (so every rejection is pinned to
the guarded feature rather than to an unrelated failure). -/
theorem generic_all_six_negative_guard_refutations :
    (let dsBad : List OpenCallArgDesc :=
       [.mutParamRef 16 8 ⟨12, 8⟩, .closedSliceRef false 1 1 ⟨12, 16⟩ 4]
     let dsAdj : List OpenCallArgDesc :=
       [.mutParamRef 16 8 ⟨12, 8⟩, .closedSliceRef false 1 1 ⟨12, 24⟩ 4]
     openTraitSpansCompatible (descListSpans dsBad) = false ∧
       openTraitSpansCompatible (descListSpans dsAdj) = true) ∧
    (let dsWrRo : List OpenCallArgDesc :=
       [.sharedParamRef 16 8 true ⟨10, 0⟩, .closedSliceRef false 1 1 ⟨10, 8⟩ 4]
     let dsRoRo : List OpenCallArgDesc :=
       [.sharedParamRef 16 8 false ⟨10, 0⟩, .closedSliceRef false 1 1 ⟨10, 8⟩ 4]
     openTraitSpansHasWrRoOverlap (descListSpans dsWrRo) = true ∧
       openTraitSpansHasWrRoOverlap (descListSpans dsRoRo) = false) ∧
    (let m₀ := entryMemWithCallerV2026 demoCallerMem
     let dsRo : List OpenCallArgDesc := [.sharedParamRef 16 8 false ptrParamP]
     let spans := descListSpans dsRo
     let callCm := projectTraitCallMem m₀ spans
     let cmBad := updateCallerAllocWindow callCm 10 0 [.init 0xFF none]
     let cmSame := updateCallerAllocWindow callCm 10 0 [.init 0xAA none]
     mergeTraitCallMem m₀ spans callCm cmBad .unit = none ∧
       mergeTraitCallMem m₀ spans callCm cmSame .unit = some (m₀, cmSame, .unit)) ∧
    (let m₀ := entryMemWithCallerV2026 demoCallerMem
     let dsMut : List OpenCallArgDesc := [.mutParamRef 16 8 ptrMutH]
     let spans := descListSpans dsMut
     let callCm := projectTraitCallMem m₀ spans
     let cmOut := updateCallerAllocWindow callCm 12 0 [.init 0x99 none]
     let cmIn := updateCallerAllocWindow callCm 12 8 [.init 0x99 none]
     mergeTraitCallMem m₀ spans callCm cmOut .unit = none ∧
       ∃ m₂, mergeTraitCallMem m₀ spans callCm cmIn .unit = some (m₂, cmIn, .unit)) ∧
    (let m₀ := entryMemWithCallerV2026 demoCallerMem
     (∃ mWrite,
       writeV2026Bytes m₀ ⟨12, 0⟩ 1 [.init 0x77 none] = some mWrite ∧
         ¬ MemFrameExtV2026 keepAll m₀ mWrite ∧
         MemFrameExtV2026 (keepExcept 12) m₀ mWrite) ∧
     (∃ mDead,
       deallocateV2026Stack m₀ ⟨12, 0⟩ = some mDead ∧
         ¬ MemFrameExtV2026 keepAll m₀ mDead ∧
         MemFrameExtV2026 (keepExcept 12) m₀ mDead)) ∧
    ((∃ wrapped : ScalarInt,
       wrapped.sizeBytes = 8 ∧
       evalScalarBinOp .subWithOverflow ⟨0, 8⟩ ⟨1, 8⟩ [] emptyMemory false =
         .ok (.aggregate 0 [.scalar wrapped, .scalar ⟨1, 1⟩]) [] emptyMemory) ∧
     ∀ (sv : ScalarInt) (ovfBit : Nat),
       evalScalarBinOp .subWithOverflow ⟨0, 8⟩ ⟨1, 8⟩ [] emptyMemory false =
           .ok (.aggregate 0 [.scalar sv, .scalar ⟨ovfBit, 1⟩]) [] emptyMemory →
       ¬ TerminatesWithinFuel (ZcScanStep true)
           (fun out => ∃ v cm, out = .returned v cm)
           ⟨.afterSub sv (!Nat.beq ovfBit 0), 0,
             entryMemWithCallerV2026 demoCallerMem⟩) :=
  ⟨neg_aliasing_mut_and_slice_rejected,
   neg_shared_unsafeCell_and_ro_overlap_flagged,
   neg_mutating_readonly_span_rejected_by_merge,
   neg_mutating_outside_mut_window_rejected_by_merge,
   neg_memFrameExt_refuted_on_kept_mutation_or_dealloc,
   neg_subWithOverflow_underflow_refutes_non_abort_post⟩

/-! ## Pillar 5: `#print axioms` + `run_cmd` Kernel Hygiene Audit -/

#print axioms symExec_parity34_single_rfl_under_5000hb
#print axioms symExec_parity34_forall_b_under_5000hb
#print axioms symExec_parity34_not_returned_at_33_under_5000hb
#print axioms symExec_multiFrame_call_forall_under_5000hb
#print axioms symExec_multiFrame_call_sound
#print axioms scalar_u128_wrapping_sub_under_5000hb
#print axioms scalar_usize_mulUnchecked_under_5000hb
#print axioms scalar_symbolic_i64_i128_signed_arith_under_5000hb
#print axioms scalar_u8_shift_by_signed_i32_literal_4_under_5000hb
#print axioms scalar_concrete_extreme_width_rfl_under_5000hb
#print axioms blockCfg_public_api_compat
#print axioms blockCfg_while_and_handleFree_api_compat
#print axioms generic_fuelCut_combinators_check
#print axioms generic_subWithOverflow_underflow_exact_check
#print axioms generic_fuelCut_call_bracket_and_bind_check
#print axioms generic_memFrameExt_and_traitCallFrame_positive_suite
#print axioms generic_readonly_descList_frame_check
#print axioms generic_write_confinement_check
#print axioms generic_multi_fresh_alloc_prov_remap_and_forged_prov_check
#print axioms generic_callee_agnostic_readonly_call_check
#print axioms generic_callee_agnostic_mut_head_call_check
#print axioms generic_fresh_callee_alloc_remap_check
#print axioms generic_all_six_negative_guard_refutations
#print axioms canary_unary_shared_ref_frame_lifecycle
#print axioms canary_five_arg_and_aliasing_shared_signatures
#print axioms canary_mut_hasher_and_slice_window_splice
#print axioms canary_global_alloc_bridge_frame_read
#print axioms canary_zerocopy_try_from_bytes_overflow_insertion_invariance
#print axioms canary_fresh_callee_alloc_remapped
#print axioms canary_callee_agnostic_readonly_trait_call
#print axioms canary_callee_agnostic_mut_head_trait_call

open Lean Elab Command in
/-- Fails unless every constant in `names` depends only on `allowed` axioms. -/
def auditAxioms (names : Array Name) (allowed : Array Name) : CommandElabM Unit := do
  for n in names do
    let axs ← liftCoreM (Lean.collectAxioms n)
    for a in axs do
      unless allowed.contains a do
        throwError m!"trust audit failed: {n} depends on {a}"

/-- Suffix of compiler-generated unsafe recursive auxiliaries. -/
def unsafeRecSuffix : String := "_unsafe" ++ "_rec"

open Lean Elab Command in
/-- Exhaustively audits every declaration in module `mod`: rejects postulates,
compiler-generated unsafe recursive auxiliaries, `noncomputable` defs (when
`forbidNoncomputable = true`), and any axiom outside `allowed`. -/
def auditModule (mod : Name) (allowed : Array Name)
    (forbidNoncomputable : Bool := false) : CommandElabM Unit := do
  let env ← getEnv
  let some idx := env.getModuleIdx? mod
    | throwError m!"module {mod} not imported"
  let names := (env.header.moduleData[idx.toNat]!).constNames
  let mut checked : Array Name := #[]
  let mut thmCount : Nat := 0
  let mut defCount : Nat := 0
  for n in names do
    if n.toString.endsWith unsafeRecSuffix then
      throwError m!"hygiene audit failed: {n} is an unsafe recursive auxiliary"
    if forbidNoncomputable && Lean.isNoncomputable env n then
      throwError m!"hygiene audit failed: {n} is noncomputable"
    match env.find? n with
    | some (.axiomInfo _) => throwError m!"hygiene audit failed: {n} is postulated"
    | some (.thmInfo _) =>
      checked := checked.push n
      thmCount := thmCount + 1
    | some (.defnInfo _) =>
      checked := checked.push n
      defCount := defCount + 1
    | _ => pure ()
  auditAxioms checked allowed
  logInfo m!"audited {mod}: {names.size} constants, {thmCount} theorems, {defCount} defs (allowed: {allowed})"

/-- Strict `propext`-only axiom bound (0 `Classical.choice`, 0 `Quot.sound`,
0 `sorryAx`, 0 `Lean.ofReduceBool`). -/
def propextOnly : Array Lean.Name := #[``propext]

/-- Choice-free axiom bound (`⊆ [propext, Quot.sound]`). -/
def choiceFreeAxioms : Array Lean.Name := #[``propext, ``Quot.sound]

-- Episode 2 modules: EVERY theorem and computable def strictly `⊆ [propext]`.
run_cmd auditModule `Anneal.Generic.FuelCut propextOnly (forbidNoncomputable := true)
run_cmd auditModule `Anneal.Generic.MemFrameExtV2026 propextOnly (forbidNoncomputable := true)
run_cmd auditModule `Anneal.Generic.TraitCallFrameV2026 propextOnly (forbidNoncomputable := true)
run_cmd auditModule `Anneal.Generic.TraitCallFrame.Canaries propextOnly (forbidNoncomputable := true)

-- Episode 1 `ScalarShiftLemmasV2026` & `BlockCfg`: strictly `⊆ [propext]`.
run_cmd auditModule `Anneal.Mir.ScalarShiftLemmasV2026 propextOnly
run_cmd auditModule `Anneal.PureLift.BlockCfg propextOnly

-- Episode 1 `ChunkedCallV2026`: every def/thm `⊆ [propext, Quot.sound]` & computable,
-- with core soundness theorems strictly `⊆ [propext]`.
run_cmd auditModule `Anneal.MirSymExec.ChunkedCallV2026 choiceFreeAxioms (forbidNoncomputable := true)

def coreChunkedSoundnessTheorems : Array Lean.Name :=
  #[``symProgStep_sound, ``symProgStep_ret_sound, ``symProgStep_branch_sound,
    ``symProgRunSteps_sound, ``symProgRunSteps_step_sound, ``symProgRunSteps_ret_sound,
    ``symExplore_sound]

run_cmd auditAxioms coreChunkedSoundnessTheorems propextOnly
run_cmd auditAxioms #[``symRunChunks_sound, ``symExploreChunks_sound] choiceFreeAxioms

-- All test theorems in this suite strictly `⊆ [propext]`.
def suiteTheorems : Array Lean.Name :=
  #[``symExec_parity34_single_rfl_under_5000hb,
    ``symExec_parity34_forall_b_under_5000hb,
    ``symExec_parity34_not_returned_at_33_under_5000hb,
    ``symExec_multiFrame_call_forall_under_5000hb,
    ``symExec_multiFrame_call_sound,
    ``scalar_u128_wrapping_sub_under_5000hb,
    ``scalar_usize_mulUnchecked_under_5000hb,
    ``scalar_symbolic_i64_i128_signed_arith_under_5000hb,
    ``scalar_u8_shift_by_signed_i32_literal_4_under_5000hb,
    ``scalar_concrete_extreme_width_rfl_under_5000hb,
    ``blockCfg_public_api_compat,
    ``blockCfg_while_and_handleFree_api_compat,
    ``generic_fuelCut_combinators_check,
    ``generic_subWithOverflow_underflow_exact_check,
    ``generic_fuelCut_call_bracket_and_bind_check,
    ``generic_memFrameExt_and_traitCallFrame_positive_suite,
    ``generic_readonly_descList_frame_check,
    ``generic_write_confinement_check,
    ``generic_multi_fresh_alloc_prov_remap_and_forged_prov_check,
    ``generic_callee_agnostic_readonly_call_check,
    ``generic_callee_agnostic_mut_head_call_check,
    ``generic_fresh_callee_alloc_remap_check,
    ``generic_all_six_negative_guard_refutations]

run_cmd auditAxioms suiteTheorems propextOnly

end Anneal.Tests.SymExecForcingAndGenericFrame
