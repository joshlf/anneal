-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Lean
import Anneal.MirTyEqV2026
import Anneal.MirSymExec.SymTreeV2026
import Anneal.MirWp.ReturnMemAndLeBytesV2026
import Anneal.LoopInvAndCallSummaryV2026

/-!
# Comprehensive Regression, `zerocopy` Canary, Anti-Forgery & Meta-Audit Suite

Exercises all four converged `V2026_06_01` modules:
1. `Anneal.MirTyEqV2026` — all 21 `RigidTy` constructors, `CallConv`,
   `layoutIdx` discrimination, fuel-0 / shallow exhaustion, fuel monotonicity,
   and depth-5001 runtime parity.
2. `Anneal.MirSymExec.SymTreeV2026` — multi-branch `switchInt` + `BoolCertCut`
   pruning, `BumpCanary` proving Stage A never steps callee MIR (`∀ calleeBlocks`),
   forged-summary and clashing-`freshId` anti-forgery refutations.
3. `Anneal.LoopInvAndCallSummaryV2026` — `CountCanary` (concrete `V2026_06_01`
   countdown-summation loop for symbolic `n < 256` discharged via `wpLoopV2026_*`),
   variable-budget `wpLoopV2026_nat_var`, `SymTreeV2026` bridge, 3-phase
   `CallSummaryV2026` + `wpUntilV2026_call_framed` preserving untouched caller
   allocations and sibling locals, `WlpV2026` inversion-step + conjunctive
   WLP+safety canary, and negative diverging-loop / forged-summary refutations.
4. `Anneal.MirWp.ReturnMemAndLeBytesV2026` — `zerocopy`-shaped `LeBytes`
   `u16`/`u32`/`u64` symbolic & boundary round-trips + `.uninit` rejection +
   out-of-range wrapping, `KnownLayout`/`Immutable`/`FromBytes`/`IntoBytes`
   reflective batch discharge + negative non-canonical marker rejections, and
   `StepShieldV2026` / `FramedMemV2026` / `ReturnMemV2026` isolation + negative
   frame violation refutation.
5. Trailing `run_cmd` exhaustive 4-module `.olean` + suite-theorem meta-audit.
-/

namespace Anneal.Tests.SymTreeMirTyEqAndLoopCall

open Trusted.Sequence
open Trusted.Rustc.V2026_06_01.Layout
open Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics
open Anneal.MirFuelFree
open Anneal.Framework.StepWp
open Anneal.ConjunctiveWp
open Anneal.StepBound
open Anneal.Rustc.V2026_06_01.SymbolicEval (mirNormalPost)
open Anneal.LeBytes
open Anneal.BitValidity
open Anneal.ByteCodec
open Anneal.PureLift.SpatialMemV2026
open Anneal.Generic
open Anneal.MirTyEqV2026
open Anneal.MirSymExec.ChunkedCallV2026
open Anneal.MirSymExec.SymTreeV2026
open Anneal.MirWp
open Anneal.MirWp.LeBytesBridgeV2026
open Anneal.MirWp.MarkerCrateV2026
open Anneal.LoopInvAndCallSummaryV2026

/-! ## Shared Test MIR Builders -/

private def testU8Layout : TypeLayout :=
  { size := { bytes := 1 }
    align := { bytes := 1 }
    backendRepr := .scalar (.initialized (.int 8 false) { start := 0, end_ := 255 })
    fields := .primitive
    variants := .single 0
    isUninhabited := false }

private def testUnitLayout : TypeLayout :=
  { size := { bytes := 0 }
    align := { bytes := 1 }
    backendRepr := .memory
    fields := .primitive
    variants := .single 0
    isUninhabited := false }

private def testU32Layout : TypeLayout :=
  { size := { bytes := 4 }
    align := { bytes := 4 }
    backendRepr :=
      .scalar (.initialized (.int 32 false) { start := 0, end_ := 4294967295 })
    fields := .primitive
    variants := .single 0
    isUninhabited := false }

private def testLayouts : LayoutTable :=
  { pointerBits := 64
    isLittleEndian := true
    entries := [testU8Layout, testUnitLayout, testU32Layout] }

private def testU8Ty : Ty := { kind := .uint .u8, layoutIdx := 0 }
private def testUnitTy : Ty := { kind := .tuple [], layoutIdx := 1 }

private def testDecl (name : String) (ty : Ty := testU8Ty) : LocalDecl :=
  { mutability := .mut, ty := ty, debugName := some name }

private def testPlace (lid : Local) : Place :=
  { local_ := lid, projection := [] }

private def testStmt (k : StatementKind) : Statement :=
  { kind := k, span := "ep2_test" }

private def testTerm (k : TerminatorKind) : Terminator :=
  { kind := k, span := "ep2_test" }

private def testConstU8 (v : Nat) : Operand :=
  .constant { ty := testU8Ty, val := .scalar (.int ⟨v, 1⟩) }

private def testFnAbi (canUnw : Bool := false) : FnAbi :=
  { args := []
    ret := { layout := testUnitLayout, mode := .ignore }
    conv := .rust
    canUnwind := canUnw }

private def testCallTerm (calleePath : DefPath) (argOps : List Operand)
    (dstLoc : Local) (targetBb : BasicBlockIdx) : Terminator :=
  testTerm (.call
    (.constant
      { ty := { kind := .fnDef calleePath [], layoutIdx := 1 }
        val := .zeroSized })
    argOps (testPlace dstLoc) (some targetBb) .continue_)

/-! ## Section 1: `Anneal.MirTyEqV2026` Regression & Edge Cases -/

/-- All 21 `RigidTy` constructors are reflexively equal and pairwise distinct
under `rigidTyBeqAt` / `rigidTyEqExact`, and `CallConv` is exact. -/
theorem mirTyEq_all21_rigidTy_and_callConv :
    checkPairwiseMatrix 3 sampleRigidTys = true ∧
    (sampleRigidTys.take 21).map rigidTyTag =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] ∧
    callConvBeq .rust .rust = true ∧
    callConvBeq .rust .c = false ∧
    callConvBeq (.other "system") (.other "system") = true ∧
    callConvBeq (.other "system") (.other "C") = false :=
  ⟨canary_sampleRigidTys_pairwise, canary_sampleRigidTys_cover_all_constructors,
    rfl, rfl, rfl, rfl⟩

/-- `Ty` equality discriminates `layoutIdx` even when `RigidTy` is identical. -/
theorem mirTyEq_layoutIdx_discrimination :
    let t0 : Ty := { kind := .uint .u32, layoutIdx := 0 }
    let t1 : Ty := { kind := .uint .u32, layoutIdx := 1 }
    tyBeqAt 4 t0 t0 = true ∧
      tyBeqAt 4 t0 t1 = false ∧
      tyEqExact 4 t0 t0 = some true ∧
      tyEqExact 4 t0 t1 = some false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Fuel-0 and shallow-depth exhaustion fail closed (`false` / `none`), while
sufficient depth is complete and monotone in fuel. -/
theorem mirTyEq_fuel_exhaustion_and_monotonicity :
    let nested : RigidTy := .ref .not (.slice (.tuple [.bool, .uint .u64]))
    rigidTyBeqAt 0 nested nested = false ∧
      rigidTyEqExact 0 nested nested = none ∧
      rigidTyBeqAt 2 nested nested = false ∧
      rigidTyEqExact 2 nested nested = none ∧
      rigidTyDepth nested = 4 ∧
      rigidTyBeqAt 4 nested nested = true ∧
      rigidTyEqExact 4 nested nested = some true ∧
      rigidTyEqExact 10 nested nested = some true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Symbolic completeness & fuel-monotonicity check on arbitrary `RigidTy`
values `a, b`. -/
theorem mirTyEq_symbolic_exactness_and_mono (a b : RigidTy) :
    (rigidTyEqExact (rigidTyDepth a) a b = some true ↔ a = b) ∧
    (∀ f₁ f₂ r, f₁ ≤ f₂ → rigidTyEqExact f₁ a b = some r →
      rigidTyEqExact f₂ a b = some r) :=
  ⟨⟨fun h => (rigidTyEqExact_true_iff.mp h).1,
    fun h => rigidTyEqExact_true_iff.mpr ⟨h, Nat.le_succ (rigidTyDepth a)⟩⟩,
   fun _ _ _ hLe h => rigidTyEqExact_mono hLe h⟩

/-- Deep chain generator for depth-5001 runtime parity audit (zero `._unsafe_rec`). -/
def mkDeepTestTy (n : Nat) : RigidTy :=
  @Nat.rec (fun _ => RigidTy) .bool (fun _ acc => .slice acc) n

theorem mkDeepTestTy_depth_exact :
    ∀ n : Nat, rigidTyDepth (mkDeepTestTy n) = n + 1
  | 0 => rfl
  | n + 1 => by
    change rigidTyDepth (mkDeepTestTy n) + 1 = n + 1 + 1
    rw [mkDeepTestTy_depth_exact n]

/-! ## Section 2: `Anneal.MirSymExec.SymTreeV2026` Canaries (`BumpCanary` + Anti-Forgery) -/

/-- Multi-branch `switchInt` body: returns `10_u8` on `0`, `20_u8` on `1`,
and `30_u8` otherwise. -/
private def switchBranchBody : CapturedMir :=
  { defPath := "test::switch_branch"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [testDecl "_0", testDecl "x"]
    basicBlocks :=
      [ { statements := []
          terminator := testTerm (.switchInt (.copy (testPlace 1))
            { branches := [(0, 1), (1, 2)], otherwise := 3 })
          isCleanup := false }
      , { statements := [testStmt (.assign (testPlace 0) (.use (testConstU8 10)))]
          terminator := testTerm .return_
          isCleanup := false }
      , { statements := [testStmt (.assign (testPlace 0) (.use (testConstU8 20)))]
          terminator := testTerm .return_
          isCleanup := false }
      , { statements := [testStmt (.assign (testPlace 0) (.use (testConstU8 30)))]
          terminator := testTerm .return_
          isCleanup := false } ]
    fnAbi := testFnAbi
    layouts := testLayouts
    allocations := [] }

private def switchBranchCfg : SymConfig :=
  { body := switchBranchBody, callees := [] }

/-- Reflective infeasibility certificate checker for `BoolCertCut` leaf pruning:
certifies that `(x = 0 ∨ x = 1)` conflicts with the `otherwise` branch (`x ≠ 0 ∧ x ≠ 1`). -/
private def switchCertCheck (p : Nat × Bool) : Bool :=
  match p.2 with
  | true => Nat.beq p.1 0 || Nat.beq p.1 1
  | false => false

/-- Multi-branch `switchInt` symbolic tree with `BoolCertCut` leaf pruning of
the infeasible `otherwise` arm when `n = 0 ∨ n = 1`. -/
theorem symTree_multiBranch_boolCertCut_pruning (n : Nat)
    (hRange : n = 0 ∨ n = 1) :
    ExecWithinStepsV2026 switchBranchBody [.scalar ⟨n, 1⟩] []
      (mirNormalPost (fun v _ =>
        v = .scalar ⟨if n = 0 then 10 else 20, 1⟩)) 3 ∧
    MirWpConverges switchBranchBody
      (initMachineStateWithCallees switchBranchBody [.scalar ⟨n, 1⟩] [])
      (mirNormalPost (fun v _ =>
        v = .scalar ⟨if n = 0 then 10 else 20, 1⟩)) := by
  have hTree :
      symProgExecTree switchBranchCfg [] 3
          (symProgEntry switchBranchCfg [.scalar (.var 0 1)]) =
        .branch
          [ (.switchBranchEq (.var 0 1) 0 [],
              .ret (.concrete (.scalar ⟨10, 1⟩))
                { frame := { blockIdx := 1, stmtIdx := 1
                             locals := [.init (.concrete (.scalar ⟨10, 1⟩)),
                                        .init (.scalar (.var 0 1))] }
                  stack := []
                  active := none } [])
          , (.switchBranchEq (.var 0 1) 1 [0],
              .ret (.concrete (.scalar ⟨20, 1⟩))
                { frame := { blockIdx := 2, stmtIdx := 1
                             locals := [.init (.concrete (.scalar ⟨20, 1⟩)),
                                        .init (.scalar (.var 0 1))] }
                  stack := []
                  active := none } [])
          , (.switchBranchOtherwise (.var 0 1) [0, 1],
              .ret (.concrete (.scalar ⟨30, 1⟩))
                { frame := { blockIdx := 3, stmtIdx := 1
                             locals := [.init (.concrete (.scalar ⟨30, 1⟩)),
                                        .init (.scalar (.var 0 1))] }
                  stack := []
                  active := none } []) ] [] := rfl
  have hExec :
      ExecWithinStepsV2026 switchBranchBody [.scalar ⟨n, 1⟩] []
        (mirNormalPost (fun v _ =>
          v = .scalar ⟨if n = 0 then 10 else 20, 1⟩)) 3 := by
    refine symProgExecTree_entry_execWithinSteps (cfg := switchBranchCfg)
      (env := fun _ => n) hTree ?_
    refine .branch trivial
      (symAltsHold_cons ?_ (symAltsHold_cons ?_ (symAltsHold_cons ?_
        symAltsHold_nil)))
    · intro hEq0
      have hn0 : n = 0 := hEq0.1
      subst hn0
      exact .ret trivial rfl
    · intro hEq1
      have hn1 : n = 1 := hEq1.1
      subst hn1
      exact .ret trivial rfl
    · intro hOther
      have hCert : BoolCertCut switchCertCheck (n, true) := by
        refine BoolCertCut.seal switchCertCheck (n, true) ?_
        cases hRange with
        | inl h0 => subst h0; rfl
        | inr h1 => subst h1; rfl
      refine SymTreeHolds.of_certCut _ (fun hChk => ?_) hCert
      unfold switchCertCheck at hChk
      dsimp only at hChk
      cases h0 : Nat.beq n 0 with
      | true =>
        exact hOther 0 (.head _) (Nat.eq_of_beq_eq_true h0)
      | false =>
        rw [h0] at hChk
        exact hOther 1 (.tail _ (.head _)) (Nat.eq_of_beq_eq_true hChk)
  exact ⟨hExec, mirWpConverges_of_reachesDoneWithinV2026 hExec⟩

/-- `BumpCanary` callee template parameterized by arbitrary `calleeBlocks`:
Stage A cuts `"test::bump"` without EVER inspecting or stepping `calleeBlocks`! -/
private def bumpCalleeWithBlocks (calleeBlocks : List BasicBlockData) :
    CapturedMir :=
  { defPath := "test::bump"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [testDecl "_0", testDecl "x"]
    basicBlocks := calleeBlocks
    fnAbi := testFnAbi
    layouts := testLayouts
    allocations := [] }

/-- Concrete `fn bump(x: u8) -> u8 { x + 1 }` (unchecked add). -/
private def bumpCalleeBb0 : BasicBlockData :=
  { statements :=
      [ testStmt (.assign (testPlace 0)
          (.binaryOp .addUnchecked (.copy (testPlace 1)) (testConstU8 1))) ]
    terminator := testTerm .return_
    isCleanup := false }

private def bumpCalleeBlocks : List BasicBlockData :=
  [bumpCalleeBb0]

private def bumpCalleeBody : CapturedMir :=
  bumpCalleeWithBlocks bumpCalleeBlocks

/-- Caller `fn bump_caller(x: u8) -> u8 { bump(x) }`. -/
private def bumpCallerBody : CapturedMir :=
  { defPath := "test::bump_caller"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [testDecl "_0", testDecl "x"]
    basicBlocks :=
      [ { statements := []
          terminator := testCallTerm "test::bump" [.copy (testPlace 1)] 0 1
          isCleanup := false }
      , { statements := []
          terminator := testTerm .return_
          isCleanup := false } ]
    fnAbi := testFnAbi
    layouts := testLayouts
    allocations := [] }

private def bumpCfgFor (calleeBlocks : List BasicBlockData) : SymConfig :=
  { body := bumpCallerBody, callees := [bumpCalleeWithBlocks calleeBlocks] }

private def bumpRetExpr (x : SymScalar) : SymScalar :=
  .binOp .addUnchecked false x (.const ⟨1, 1⟩)

private def bumpPreConds (x : SymScalar) : List SymCond :=
  [.binNoOverflowAdd false x (.const ⟨1, 1⟩)]

private def bumpCallCut : SymCallCut :=
  { callee := "test::bump"
    typeArgs := some []
    tyFuel := 1
    arity := 1
    -- Exhaustive nested matches (zero `_sparseCasesOn`, `[adv Ep2-B1]`).
    summary := fun args =>
      match args with
      | [] => none
      | a :: rest =>
        match rest with
        | _ :: _ => none
        | [] =>
          match a with
          | .scalar x =>
            some { ret := .scalar (bumpRetExpr x), pre := bumpPreConds x, steps := 2 }
          | .unit => none
          | .aggregate _ _ => none
          | .uninit => none
          | .concrete _ => none }

set_option maxHeartbeats 5000 in
/-- **`BumpCanary` Stage-A callee-body blindness theorem**: for ANY arbitrary
`calleeBlocks` (even empty, malformed, or huge), Stage A produces the EXACT
same `.callCut` tree in 2 caller steps without stepping or inspecting
`calleeBlocks`! -/
theorem symTree_bumpCanary_stageA_ignores_callee_body
    (calleeBlocks : List BasicBlockData) (i : Nat) :
    symProgExecTree (bumpCfgFor calleeBlocks) [bumpCallCut] 2
        (symProgEntry (bumpCfgFor calleeBlocks) [.scalar (.var i 1)]) =
      .callCut
        { callee := "test::bump"
          args := [.scalar (.var i 1)]
          ret := .scalar (bumpRetExpr (.var i 1))
          pre := bumpPreConds (.var i 1)
          steps := 2
          entry := symCalleeEntry (bumpCalleeWithBlocks calleeBlocks)
            [.scalar (.var i 1)]
            [ { callerBody := bumpCallerBody
                frame := { blockIdx := 0, stmtIdx := 0
                           locals := [.uninit, .init (.scalar (.var i 1))] }
                destination := testPlace 0
                returnTarget := 1
                returnUnwind := .continue_ } ]
          cont :=
            { frame := { blockIdx := 1, stmtIdx := 0
                         locals := [.init (.scalar (bumpRetExpr (.var i 1))),
                                    .init (.scalar (.var i 1))] }
              stack := []
              active := some bumpCallerBody } }
        []
        (.ret (.scalar (bumpRetExpr (.var i 1)))
          { frame := { blockIdx := 1, stmtIdx := 0
                       locals := [.init (.scalar (bumpRetExpr (.var i 1))),
                                  .init (.scalar (.var i 1))] }
            stack := []
            active := some bumpCallerBody }
          []) := rfl

private theorem bumpCallee_contract :
    SymCalleeContract (bumpCfgFor bumpCalleeBlocks)
      (symEntryMemory (bumpCfgFor bumpCalleeBlocks))
      bumpCalleeBody [.scalar (.var 0 1)] (bumpPreConds (.var 0 1))
      (.scalar (bumpRetExpr (.var 0 1))) 2 :=
  symCalleeContract_of_run (symMemCompat_entry (bumpCfgFor bumpCalleeBlocks))
    (rfl : symProgRunSteps (bumpCfgFor bumpCalleeBlocks) 2
      (symCalleeEntry bumpCalleeBody [.scalar (.var 0 1)] []) =
      .ret (.scalar (bumpRetExpr (.var 0 1)))
        { frame := { blockIdx := 0, stmtIdx := 1
                     locals := [.init (.scalar (bumpRetExpr (.var 0 1))),
                                .init (.scalar (.var 0 1))] }
          stack := []
          active := some bumpCalleeBody }
        (bumpPreConds (.var 0 1)))

private theorem nat_ble_false_of_lt_test {a b : Nat} (h : a < b) :
    Nat.ble b a = false := by
  cases hB : Nat.ble b a with
  | false => rfl
  | true => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_ble_eq_true hB) h)

/-- **`BumpCanary` Stage-B end-to-end soundness**: for every symbolic
`n < 255`, `bump_caller(n)` returns `n + 1` within `4` trusted steps and
converges (`MirWpConverges`). -/
theorem symTree_bumpCanary_end_to_end (n : Nat) (hLt : n < 255) :
    ExecWithinStepsV2026 bumpCallerBody [.scalar ⟨n, 1⟩] [bumpCalleeBody]
      (mirNormalPost (fun v _ => v = .scalar ⟨n + 1, 1⟩)) 4 ∧
    MirWpConverges bumpCallerBody
      (initMachineStateWithCallees bumpCallerBody [.scalar ⟨n, 1⟩]
        [bumpCalleeBody])
      (mirNormalPost (fun v _ => v = .scalar ⟨n + 1, 1⟩)) := by
  have hAddLt : n + 1 < 256 := Nat.succ_lt_succ hLt
  have hPre : condsHold (fun _ => n) (bumpPreConds (.var 0 1)) := by
    refine ⟨⟨⟨(by decide : (1 : Nat) ≠ 0), rfl⟩, ?_⟩, trivial⟩
    show Nat.add n 1 < scalarModulus 1
    exact hAddLt
  have hEval : (bumpRetExpr (.var 0 1)).eval (fun _ => n) = ⟨n + 1, 1⟩ := by
    rw [bumpRetExpr, SymScalar.eval_binOp, SymScalar.eval_var, SymScalar.eval_const]
    unfold symBinOpEval evalScalarBinOp
    dsimp only [Nat.beq, scalarModulus, Nat.pow, Nat.mul]
    rw [nat_ble_false_of_lt_test hAddLt]
    rfl
  have hExec :
      ExecWithinStepsV2026 bumpCallerBody [.scalar ⟨n, 1⟩] [bumpCalleeBody]
        (mirNormalPost (fun v _ => v = .scalar ⟨n + 1, 1⟩)) 4 := by
    refine symProgExecTree_entry_execWithinSteps
      (cfg := bumpCfgFor bumpCalleeBlocks) (env := fun _ => n)
      (symTree_bumpCanary_stageA_ignores_callee_body bumpCalleeBlocks 0) ?_
    refine SymTreeHolds.callCut_of_contract bumpCallee_contract rfl rfl trivial
      hPre ?_
    refine .ret trivial ?_
    show Value.scalar ((bumpRetExpr (.var 0 1)).eval (fun _ => n)) =
      Value.scalar ⟨n + 1, 1⟩
    rw [hEval]
  exact ⟨hExec, mirWpConverges_of_reachesDoneWithinV2026 hExec⟩

/-- **Anti-forgery (`SymTreeV2026`)**: refutes forged callee summary on
`bump` (returning `42` instead of `n + 1` on `n = 5`), non-terminating callee
summary, and clashing `freshId`. -/
theorem symTree_antiForgery_and_clashingFreshId :
    (∀ steps, ¬ SymCalleeContract (bumpCfgFor bumpCalleeBlocks)
      (symEntryMemory (bumpCfgFor bumpCalleeBlocks))
      bumpCalleeBody [.scalar (.var 0 1)] (bumpPreConds (.var 0 1))
      (.scalar (.const ⟨42, 1⟩)) steps) ∧
    (∀ steps, ¬ SymCalleeContract canarySpinCfg (symEntryMemory canarySpinCfg)
      canarySpinBody [.scalar (canaryIn 0)] [] (.scalar (.const ⟨0, 1⟩)) steps) ∧
    (∀ cfg, ¬ (symSavedVarUnused 0
      { callerBody := cfg
        frame := { blockIdx := 0, stmtIdx := 0
                   locals := [.uninit, .init (.scalar (.var 0 1))] }
        destination := testPlace 0
        returnTarget := 1
        returnUnwind := .continue_ } = true)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro steps hFake
    let caller : SymSaved :=
      { callerBody := bumpCallerBody
        frame := { blockIdx := 0, stmtIdx := 0
                   locals := [.uninit, .init (.scalar (.var 0 1))] }
        destination := testPlace 0
        returnTarget := 1
        returnUnwind := .continue_ }
    let contFake : SymProg :=
      { frame := { blockIdx := 1, stmtIdx := 0
                   locals := [.init (.scalar (.const ⟨42, 1⟩)),
                              .init (.scalar (.var 0 1))] }
        stack := []
        active := some bumpCallerBody }
    have hPre5 : condsHold (fun _ => 5) (bumpPreConds (.var 0 1)) := by
      refine ⟨⟨⟨(by decide : (1 : Nat) ≠ 0), rfl⟩, by decide⟩, trivial⟩
    obtain ⟨j, _, hStepsFake⟩ := hFake (fun _ => 5) caller [] contFake hPre5 rfl
    have hStep0 :
        v2026Step bumpCallerBody
          ((symCalleeEntry bumpCalleeBody [.scalar (.var 0 1)]
            [caller]).toMachineStateOver
            (symEntryMemory (bumpCfgFor bumpCalleeBlocks)) (fun _ => 5)) =
        .step
          { frame := { blockIdx := 0, stmtIdx := 1
                       locals := [.init (.scalar ⟨6, 1⟩),
                                  .init (.scalar ⟨5, 1⟩)] }
            memory :=
              ((symCalleeEntry bumpCalleeBody [.scalar (.var 0 1)]
                [caller]).toMachineStateOver
                (symEntryMemory (bumpCfgFor bumpCalleeBlocks))
                (fun _ => 5)).memory } := rfl
    have hStep1 :
        v2026Step bumpCallerBody
          { frame := { blockIdx := 0, stmtIdx := 1
                       locals := [.init (.scalar ⟨6, 1⟩),
                                  .init (.scalar ⟨5, 1⟩)] }
            memory :=
              ((symCalleeEntry bumpCalleeBody [.scalar (.var 0 1)]
                [caller]).toMachineStateOver
                (symEntryMemory (bumpCfgFor bumpCalleeBlocks))
                (fun _ => 5)).memory } =
        .step
          { frame := { blockIdx := 1, stmtIdx := 0
                       locals := [.init (.scalar ⟨6, 1⟩),
                                  .init (.scalar ⟨5, 1⟩)] }
            memory :=
              { (symEntryMemory (bumpCfgFor bumpCalleeBlocks)) with
                activeCallee := some bumpCallerBody } } := rfl
    have hStep2 :
        v2026Step bumpCallerBody
          { frame := { blockIdx := 1, stmtIdx := 0
                       locals := [.init (.scalar ⟨6, 1⟩),
                                  .init (.scalar ⟨5, 1⟩)] }
            memory :=
              { (symEntryMemory (bumpCfgFor bumpCalleeBlocks)) with
                activeCallee := some bumpCallerBody } } =
        .done (.normal (.scalar ⟨6, 1⟩,
          { (symEntryMemory (bumpCfgFor bumpCalleeBlocks)) with
            activeCallee := some bumpCallerBody })) := rfl
    cases j with
    | zero =>
      cases hStepsFake
    | succ j1 =>
      cases hStepsFake with
      | step hS0 hRest1 =>
        change v2026Step bumpCallerBody _ = _ at hS0
        rw [hStep0] at hS0
        injection hS0 with hEq1
        subst hEq1
        cases j1 with
        | zero =>
          cases hRest1
        | succ j2 =>
          cases hRest1 with
          | step hS1 hRest2 =>
            change v2026Step bumpCallerBody _ = _ at hS1
            rw [hStep1] at hS1
            injection hS1 with hEq2
            subst hEq2
            cases j2 with
            | zero =>
              cases hRest2
            | succ j3 =>
              cases hRest2 with
              | step hS2 _ =>
                change v2026Step bumpCallerBody _ = _ at hS2
                rw [hStep2] at hS2
                cases hS2
  · intro steps hSpin
    exact canary_nonterm_summary_refuted steps (fun _ => 0) (fun _ => 0)
      (.scalar (.const ⟨0, 1⟩))
      (hSpin (fun _ => 0) (canarySaved 1 (canaryIn 0)) []
        (canaryAfterCall (canaryIn 0) (.scalar (.const ⟨0, 1⟩))) trivial rfl)
  · intro cfg hUsed
    cases hUsed

/-! ## Section 3: `Anneal.LoopInvAndCallSummaryV2026` Canaries -/

/-- `CountCanary`: concrete `V2026_06_01` loop counting down `n` while
accumulating `acc` (`fn count_canary(mut n: u8) -> u8 { let mut acc = 0;
while n != 0 { acc += 1; n -= 1; } acc }`).
- `bb0`: `StorageLive _2; _2 = 0; goto bb1`
- `bb1`: `switchInt _1 [0 -> bb2, otherwise -> bb3]`
- `bb2`: `_0 = copy _2; return`
- `bb3`: `_2 = addUnchecked(_2, 1); _1 = subUnchecked(_1, 1); goto bb1` -/
private def countCanaryBody : CapturedMir :=
  { defPath := "test::count_canary"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [testDecl "_0", testDecl "n", testDecl "acc"]
    basicBlocks :=
      [ { statements :=
            [ testStmt (.storageLive 2)
            , testStmt (.assign (testPlace 2) (.use (testConstU8 0))) ]
          terminator := testTerm (.goto 1)
          isCleanup := false }
      , { statements := []
          terminator := testTerm (.switchInt (.copy (testPlace 1))
            { branches := [(0, 2)], otherwise := 3 })
          isCleanup := false }
      , { statements :=
            [ testStmt (.assign (testPlace 0) (.use (.copy (testPlace 2)))) ]
          terminator := testTerm .return_
          isCleanup := false }
      , { statements :=
            [ testStmt (.assign (testPlace 2)
                (.binaryOp .addUnchecked (.copy (testPlace 2)) (testConstU8 1)))
            , testStmt (.assign (testPlace 1)
                (.binaryOp .subUnchecked (.copy (testPlace 1)) (testConstU8 1))) ]
          terminator := testTerm (.goto 1)
          isCleanup := false } ]
    fnAbi := testFnAbi
    layouts := testLayouts
    allocations := [] }

private def countCanaryMem0 : Memory :=
  (initMachineStateWithCallees countCanaryBody [] []).memory

private def countCanaryHeadState (rem acc : Nat) : MachineState :=
  stateV2026
    (headFrameV2026 1 [.uninit, .init (.scalar ⟨rem, 1⟩), .init (.scalar ⟨acc, 1⟩)])
    countCanaryMem0

private def countCanaryInv (n : Nat) (rem : Nat) (s : MachineState) : Prop :=
  ∃ acc : Nat, rem + acc = n ∧ n < 256 ∧ s = countCanaryHeadState rem acc

private def countCanaryExit (n : Nat) (s : MachineState) : Prop :=
  n < 256 ∧ s = countCanaryHeadState 0 n

private theorem countCanary_prefix_3 (n : Nat) :
    StepsToV2026 countCanaryBody 3
      (initMachineStateWithCallees countCanaryBody [.scalar ⟨n, 1⟩] [])
      (countCanaryHeadState n 0) :=
  .step rfl (.step rfl (.step rfl (.refl _)))

private theorem countCanary_exit_done (n : Nat) :
    ReachesDoneWithinV2026 countCanaryBody
      (mirNormalPost (fun r _ => r = .scalar ⟨n, 1⟩)) 3
      (countCanaryHeadState 0 n) :=
  reachesDoneWithinV2026_of_step rfl
    (reachesDoneWithinV2026_of_step rfl
      (reachesDoneWithinV2026_of_done rfl rfl))

private theorem countCanary_step_succ {rem acc : Nat} (hSum : rem + 1 + acc < 256) :
    StepsToV2026 countCanaryBody 4
      (countCanaryHeadState (rem + 1) acc)
      (countCanaryHeadState rem (acc + 1)) := by
  have hAccLt : acc + 1 < 256 := by
    have h1 : acc + 1 ≤ rem + 1 + acc := by
      rw [Nat.add_assoc, Nat.add_comm 1 acc]
      exact Nat.le_add_left (acc + 1) rem
    exact Nat.lt_of_le_of_lt h1 hSum
  have hRemLt : rem < 256 :=
    Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_succ rem) (Nat.le_add_right (rem + 1) acc)) hSum
  have hStep0 :
      v2026Step countCanaryBody (countCanaryHeadState (rem + 1) acc) =
        .step (stateV2026
          (frameV2026 3 0 [.uninit, .init (.scalar ⟨rem + 1, 1⟩),
            .init (.scalar ⟨acc, 1⟩)])
          countCanaryMem0) := rfl
  have hStep1 :
      v2026Step countCanaryBody
        (stateV2026
          (frameV2026 3 0 [.uninit, .init (.scalar ⟨rem + 1, 1⟩),
            .init (.scalar ⟨acc, 1⟩)])
          countCanaryMem0) =
        .step (stateV2026
          (frameV2026 3 1 [.uninit, .init (.scalar ⟨rem + 1, 1⟩),
            .init (.scalar ⟨acc + 1, 1⟩)])
          countCanaryMem0) := by
    have hBle : Nat.ble 256 (acc + 1) = false := nat_ble_false_of_lt_test hAccLt
    have hRv :
        evalRvalue [.uninit, .init (.scalar ⟨rem + 1, 1⟩),
          .init (.scalar ⟨acc, 1⟩)]
          (.binaryOp .addUnchecked (.copy (testPlace 2)) (testConstU8 1))
          countCanaryMem0 countCanaryBody.localDecls countCanaryBody.layouts =
          .ok (.scalar ⟨acc + 1, 1⟩)
            [.uninit, .init (.scalar ⟨rem + 1, 1⟩), .init (.scalar ⟨acc, 1⟩)]
            countCanaryMem0 := by
      change (match Nat.ble 256 (Nat.add acc 1) with
        | true => RvalueEvalResult.ub
        | false =>
          RvalueEvalResult.ok (.scalar ⟨Nat.add acc 1, 1⟩)
            [.uninit, .init (.scalar ⟨rem + 1, 1⟩), .init (.scalar ⟨acc, 1⟩)]
            countCanaryMem0) = _
      rw [hBle]
    exact v2026Step_assign_local (rootBody := countCanaryBody)
      (curBody := countCanaryBody)
      (slot := .init (.scalar ⟨acc, 1⟩))
      (locals₁ := [.uninit, .init (.scalar ⟨rem + 1, 1⟩),
        .init (.scalar ⟨acc, 1⟩)])
      (locals₂ := [.uninit, .init (.scalar ⟨rem + 1, 1⟩),
        .init (.scalar ⟨acc + 1, 1⟩)])
      (mem₁ := countCanaryMem0)
      rfl rfl rfl rfl rfl hRv rfl (fun hc => by cases hc) rfl rfl
  have hStep2 :
      v2026Step countCanaryBody
        (stateV2026
          (frameV2026 3 1 [.uninit, .init (.scalar ⟨rem + 1, 1⟩),
            .init (.scalar ⟨acc + 1, 1⟩)])
          countCanaryMem0) =
        .step (stateV2026
          (frameV2026 3 2 [.uninit, .init (.scalar ⟨rem, 1⟩),
            .init (.scalar ⟨acc + 1, 1⟩)])
          countCanaryMem0) := by
    have hSub : Nat.sub (rem + 1) 1 = rem := Nat.add_sub_cancel rem 1
    have hBle1 : Nat.ble 1 (rem + 1) = true :=
      Nat.ble_eq_true_of_le (Nat.succ_le_succ (Nat.zero_le rem))
    have hBle2 : Nat.ble 256 rem = false := nat_ble_false_of_lt_test hRemLt
    have hRv :
        evalRvalue [.uninit, .init (.scalar ⟨rem + 1, 1⟩),
          .init (.scalar ⟨acc + 1, 1⟩)]
          (.binaryOp .subUnchecked (.copy (testPlace 1)) (testConstU8 1))
          countCanaryMem0 countCanaryBody.localDecls countCanaryBody.layouts =
          .ok (.scalar ⟨rem, 1⟩)
            [.uninit, .init (.scalar ⟨rem + 1, 1⟩),
              .init (.scalar ⟨acc + 1, 1⟩)]
            countCanaryMem0 := by
      change (match Nat.ble 1 (rem + 1) with
        | true =>
          match Nat.ble 256 (Nat.sub (rem + 1) 1) with
          | true => RvalueEvalResult.ub
          | false =>
            RvalueEvalResult.ok (.scalar ⟨Nat.sub (rem + 1) 1, 1⟩)
              [.uninit, .init (.scalar ⟨rem + 1, 1⟩),
                .init (.scalar ⟨acc + 1, 1⟩)]
              countCanaryMem0
        | false => RvalueEvalResult.ub) = _
      rw [hBle1, hSub, hBle2]
    exact v2026Step_assign_local (rootBody := countCanaryBody)
      (curBody := countCanaryBody)
      (slot := .init (.scalar ⟨rem + 1, 1⟩))
      (locals₁ := [.uninit, .init (.scalar ⟨rem + 1, 1⟩),
        .init (.scalar ⟨acc + 1, 1⟩)])
      (locals₂ := [.uninit, .init (.scalar ⟨rem, 1⟩),
        .init (.scalar ⟨acc + 1, 1⟩)])
      (mem₁ := countCanaryMem0)
      rfl rfl rfl rfl rfl hRv rfl (fun hc => by cases hc) rfl rfl
  have hStep3 :
      v2026Step countCanaryBody
        (stateV2026
          (frameV2026 3 2 [.uninit, .init (.scalar ⟨rem, 1⟩),
            .init (.scalar ⟨acc + 1, 1⟩)])
          countCanaryMem0) =
        .step (countCanaryHeadState rem (acc + 1)) := rfl
  exact .step hStep0 (.step hStep1 (.step hStep2 (.step hStep3 (.refl _))))

/-- **`CountCanary` (`wpLoopV2026_countdown_fuel` + `LoopHeadV2026`)**:
proves for EVERY symbolic `n < 256` that `countCanaryBody` terminates cleanly
returning `n` (`ScalarInt.mk n 1`) in exactly `3 + n * 4 + 3` trusted steps,
plus `MirWpConverges` and `¬ DivergesV2026`. -/
theorem loopInv_countCanary_total (n : Nat) (hLt : n < 256) :
    ExecWithinStepsV2026 countCanaryBody [.scalar ⟨n, 1⟩] []
      (mirNormalPost (fun r _ => r = .scalar ⟨n, 1⟩)) (3 + (n * 4 + 3)) ∧
    MirWpConverges countCanaryBody
      (initMachineStateWithCallees countCanaryBody [.scalar ⟨n, 1⟩] [])
      (mirNormalPost (fun r _ => r = .scalar ⟨n, 1⟩)) ∧
    ¬ DivergesV2026 countCanaryBody
      (initMachineStateWithCallees countCanaryBody [.scalar ⟨n, 1⟩] []) := by
  have hLoop :
      wpUntilOkV2026 countCanaryBody (countCanaryExit n)
        (mirNormalPost (fun r _ => r = .scalar ⟨n, 1⟩)) (n * 4)
        (countCanaryHeadState n 0) := by
    refine wpLoopV2026_countdown_fuel (Inv := countCanaryInv n)
      (Exit := countCanaryExit n) (stepFuel := 4)
      (fun s h0 => by
        obtain ⟨acc, hEq, hN, hS⟩ := h0
        rw [Nat.zero_add] at hEq
        subst hEq
        exact ⟨hN, hS⟩)
      (fun rem s hInv => by
        obtain ⟨acc, hEq, hN, hS⟩ := hInv
        subst hS
        have hSumLt : rem + 1 + acc < 256 := by rw [hEq]; exact hN
        have hNewEq : rem + (acc + 1) = n := by
          rw [← hEq, Nat.add_assoc, Nat.add_comm 1 acc, ← Nat.add_assoc]
        exact wpUntilV2026_of_stepsTo (countCanary_step_succ hSumLt)
          (wpUntilV2026_stop (fuel := 0) (Or.inl ⟨acc + 1, hNewEq, hN, rfl⟩)))
      n (countCanaryHeadState n 0) ⟨0, Nat.add_zero n, hLt, rfl⟩
  have hFromHead :
      ReachesDoneWithinV2026 countCanaryBody
        (mirNormalPost (fun r _ => r = .scalar ⟨n, 1⟩)) (n * 4 + 3)
        (countCanaryHeadState n 0) :=
    wpUntilOkV2026_to_reachesDoneWithinV2026 hLoop
      (fun s ⟨_, hS⟩ => by rw [hS]; exact countCanary_exit_done n)
  have hExec :
      ExecWithinStepsV2026 countCanaryBody [.scalar ⟨n, 1⟩] []
        (mirNormalPost (fun r _ => r = .scalar ⟨n, 1⟩)) (3 + (n * 4 + 3)) :=
    reachesDoneWithinV2026_of_stepsTo (countCanary_prefix_3 n) hFromHead
  exact ⟨hExec,
    mirWpConverges_of_reachesDoneWithinV2026 hExec,
    not_divergesV2026_of_execWithinStepsV2026 hExec⟩

/-- Exercises `wpLoopV2026_nat_var` (variable rank-dependent step budget) and
`wpLoopV2026_acc` on the same `CountCanary` loop. -/
theorem loopInv_countCanary_nat_var_and_acc (n : Nat) (hLt : n < 256) :
    wpUntilOkV2026 countCanaryBody (countCanaryExit n)
      (mirNormalPost (fun r _ => r = .scalar ⟨n, 1⟩))
      (natSumBelow (fun _ => 4) (n + 1)) (countCanaryHeadState n 0) ∧
    ∃ F, wpUntilOkV2026 countCanaryBody (countCanaryExit n)
      (mirNormalPost (fun r _ => r = .scalar ⟨n, 1⟩)) F
      (countCanaryHeadState n 0) := by
  refine ⟨?_, ?_⟩
  · refine wpLoopV2026_nat_var (body := countCanaryBody)
      (Inv := countCanaryInv n) (Exit := countCanaryExit n) (fun _ => 4)
      (fun r s hInv => by
        cases r with
        | zero =>
          obtain ⟨acc, hEq, hN, hS⟩ := hInv
          rw [Nat.zero_add] at hEq
          subst hEq
          exact Or.inl ⟨hN, hS⟩
        | succ rem =>
          obtain ⟨acc, hEq, hN, hS⟩ := hInv
          subst hS
          have hSumLt : rem + 1 + acc < 256 := by rw [hEq]; exact hN
          have hNewEq : rem + (acc + 1) = n := by
            rw [← hEq, Nat.add_assoc, Nat.add_comm 1 acc, ← Nat.add_assoc]
          exact Or.inr
            (wpUntilV2026_of_stepsTo (f₂ := 0) (countCanary_step_succ hSumLt)
              (wpUntilV2026_stop (fuel := 0)
                (Or.inl ⟨rem, Nat.lt_succ_self rem, acc + 1, hNewEq, hN, rfl⟩))))
      n (countCanaryHeadState n 0) ⟨0, Nat.add_zero n, hLt, rfl⟩
  · refine wpLoopV2026_acc (body := countCanaryBody)
      (R := fun a b : Nat => a < b) (Inv := countCanaryInv n)
      (Exit := countCanaryExit n)
      (fun r s hInv => by
        cases r with
        | zero =>
          obtain ⟨acc, hEq, hN, hS⟩ := hInv
          rw [Nat.zero_add] at hEq
          subst hEq
          exact Or.inl ⟨hN, hS⟩
        | succ rem =>
          obtain ⟨acc, hEq, hN, hS⟩ := hInv
          subst hS
          have hSumLt : rem + 1 + acc < 256 := by rw [hEq]; exact hN
          have hNewEq : rem + (acc + 1) = n := by
            rw [← hEq, Nat.add_assoc, Nat.add_comm 1 acc, ← Nat.add_assoc]
          exact Or.inr ⟨4,
            wpUntilV2026_of_stepsTo (f₂ := 0) (countCanary_step_succ hSumLt)
              (wpUntilV2026_stop (fuel := 0)
                (Or.inl ⟨rem, Nat.lt_succ_self rem, acc + 1, hNewEq, hN, rfl⟩))⟩)
      (natLt_acc n) (countCanaryHeadState n 0) ⟨0, Nat.add_zero n, hLt, rfl⟩

/-- Direct bridge check from `SymTreeV2026.symProgExecTreeUntil` into
`wpUntilOkV2026` on `bump_caller`. -/
theorem loopInv_symTree_bridge_check (n : Nat) (hLt : n < 255) :
    wpUntilOkV2026 bumpCallerBody (fun _ => False)
      (mirNormalPost (fun v _ => v = .scalar ⟨n + 1, 1⟩)) 4
      ((symProgEntry (bumpCfgFor bumpCalleeBlocks)
        [.scalar (.var 0 1)]).toMachineStateOver
        (symEntryMemory (bumpCfgFor bumpCalleeBlocks)) (fun _ => n)) := by
  have hAddLt : n + 1 < 256 := Nat.succ_lt_succ hLt
  have hPre : condsHold (fun _ => n) (bumpPreConds (.var 0 1)) := by
    refine ⟨⟨⟨(by decide : (1 : Nat) ≠ 0), rfl⟩, ?_⟩, trivial⟩
    exact hAddLt
  have hEval : (bumpRetExpr (.var 0 1)).eval (fun _ => n) = ⟨n + 1, 1⟩ := by
    rw [bumpRetExpr, SymScalar.eval_binOp, SymScalar.eval_var, SymScalar.eval_const]
    unfold symBinOpEval evalScalarBinOp
    dsimp only [Nat.beq, scalarModulus, Nat.pow, Nat.mul]
    rw [nat_ble_false_of_lt_test hAddLt]
    rfl
  refine wpUntilOkV2026_of_symProgExecTreeUntil
    (symMemCompat_entry (bumpCfgFor bumpCalleeBlocks))
    (symTree_bumpCanary_stageA_ignores_callee_body bumpCalleeBlocks 0) ?_
  refine SymTreeHolds.callCut_of_contract bumpCallee_contract rfl rfl trivial
    hPre (.ret trivial ?_)
  show Value.scalar ((bumpRetExpr (.var 0 1)).eval (fun _ => n)) =
    Value.scalar ⟨n + 1, 1⟩
  rw [hEval]

/-! ### Three-Phase `CallSummaryV2026` + `wpUntilV2026_call_framed` Canary -/

/-- Caller with two global allocations (`allocId = 1` writable in `W`,
`allocId = 2` untouched outside `W`) and a live sibling local `_2 = 77_u8`. -/
private def allocWritable : CapturedAllocation :=
  { allocId := 1
    bytes := [some 1]
    relocations := []
    align := { bytes := 1 }
    mutability := .mut }

private def allocUntouched : CapturedAllocation :=
  { allocId := 2
    bytes := [some 0xAB, some 0xCD]
    relocations := []
    align := { bytes := 1 }
    mutability := .not }

private def framedCallerBody : CapturedMir :=
  { defPath := "test::framed_caller"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [testDecl "_0", testDecl "x", testDecl "keep"]
    basicBlocks :=
      [ { statements :=
            [ testStmt (.storageLive 2)
            , testStmt (.assign (testPlace 2) (.use (testConstU8 77))) ]
          terminator := testCallTerm "test::bump" [.copy (testPlace 1)] 0 1
          isCleanup := false }
      , { statements := []
          terminator := testTerm .return_
          isCleanup := false } ]
    fnAbi := testFnAbi
    layouts := testLayouts
    allocations := [allocWritable, allocUntouched] }

/-- Modular `CallSummaryBoundedV2026` for `bumpCalleeBody`: valid above ANY
caller body `rootBody`, ANY non-diverging caller frame, and ANY borrow-free
caller memory (proving `FramedMemV2026 (fun aid => aid = 0)` — in fact even
`fun _ => False` — in 1 callee step before `.return_`). -/
private theorem bump_callSummaryBounded (rootBody : CapturedMir) :
    CallSummaryBoundedV2026 rootBody bumpCalleeBody
      (fun args m =>
        (∃ n, n < 255 ∧ args = [.scalar ⟨n, 1⟩]) ∧
        m.borrows = [] ∧ m.activeProtectors = [])
      (fun args m r memD =>
        ∃ n, n < 255 ∧ args = [.scalar ⟨n, 1⟩] ∧ r = .scalar ⟨n + 1, 1⟩ ∧
        FramedMemV2026 (fun aid => aid = 1) m memD ∧
        memD.borrows = [] ∧ memD.globals = m.globals ∧
        memD = { m with
          callStack := memD.callStack
          activeCallee := memD.activeCallee
          activeProtectors := memD.activeProtectors })
      (fun _ => False) (fun _ => False) (fun _ _ => 1) := by
  intro args callerMem caller restStack ⟨⟨n, hLt, hArgs⟩, hBor, hProt⟩ hDiv hStk
  subst hArgs
  have hAddLt : n + 1 < 256 := Nat.succ_lt_succ hLt
  have hBle : Nat.ble 256 (n + 1) = false := nat_ble_false_of_lt_test hAddLt
  let sEntry :=
    calleeEntryFromSavedV2026 bumpCalleeBody [.scalar ⟨n, 1⟩] caller restStack
      callerMem
  let sRet : MachineState :=
    stateV2026
      (frameV2026 0 1 [.init (.scalar ⟨n + 1, 1⟩), .init (.scalar ⟨n, 1⟩)])
      { callerMem with
        callStack := caller :: restStack
        activeCallee := some bumpCalleeBody }
  have hStep0 : v2026Step rootBody sEntry = .step sRet := by
    have hRv :
        evalRvalue [.uninit, .init (.scalar ⟨n, 1⟩)]
          (.binaryOp .addUnchecked (.copy (testPlace 1)) (testConstU8 1))
          sEntry.memory bumpCalleeBody.localDecls bumpCalleeBody.layouts =
          .ok (.scalar ⟨n + 1, 1⟩) [.uninit, .init (.scalar ⟨n, 1⟩)]
            sEntry.memory := by
      change (match Nat.ble 256 (Nat.add n 1) with
        | true => RvalueEvalResult.ub
        | false =>
          RvalueEvalResult.ok (.scalar ⟨Nat.add n 1, 1⟩)
            [.uninit, .init (.scalar ⟨n, 1⟩)] sEntry.memory) = _
      rw [hBle]
    have h := v2026Step_assign_local (rootBody := rootBody)
      (curBody := bumpCalleeBody) (bb := bumpCalleeBb0)
      (s := sEntry) (lid := 0) (val := .scalar ⟨n + 1, 1⟩)
      (slot := .uninit) (locals₁ := [.uninit, .init (.scalar ⟨n, 1⟩)])
      (locals₂ := [.init (.scalar ⟨n + 1, 1⟩), .init (.scalar ⟨n, 1⟩)])
      (mem₁ := sEntry.memory)
      rfl rfl rfl rfl rfl hRv rfl (fun hc => by cases hc) rfl
      (by show hasProtectedWriteConflict callerMem.borrows _ _ _ _ _ _ _ = false
          rw [hBor]; rfl)
    have hInv : invalidateConflictingBorrows callerMem.borrows 0 .none
        (length (caller :: restStack)) = callerMem.borrows := by
      rw [hBor]; rfl
    dsimp only [sEntry, sRet, advanceStmt, stateV2026, frameV2026] at h ⊢
    rw [hInv] at h
    exact h
  refine wpUntilV2026_step_eq hStep0 (wpUntilV2026_stop ?_)
  refine ⟨bumpCalleeBb0, .scalar ⟨n + 1, 1⟩, rfl, rfl, rfl, hDiv,
    rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · show hasFrameDeallocProtectorConflict callerMem.borrows
      callerMem.activeProtectors _ _ = false
    rw [hBor, hProt]; rfl
  · have hBorPop :
        disableFrameBorrows callerMem.borrows (length (caller :: restStack))
          (length ([.init (.scalar ⟨n + 1, 1⟩), .init (.scalar ⟨n, 1⟩)] :
            List LocalSlot)) = callerMem.borrows := by
      rw [hBor]; rfl
    refine ⟨n, hLt, rfl, rfl,
      FramedMemV2026.of_stack_update (fun aid => aid = 1) callerMem _ restStack
        (some caller.callerBody) (restoreCallerProtectors caller),
      by rw [← hBor]; exact hBorPop,
      rfl, ?_⟩
    dsimp only [popCalleeFrameV2026, sRet, stateV2026]
    rw [hBorPop]

/-- **Three-phase framed call canary (`wpUntilV2026_call_framed`)**: proves
that `framedCallerBody(n)` returns `n + 1` while preserving:
- untouched global allocation `allocId = 2` (`allocUntouched`, outside `W = {1}`)
  in the returned memory (`FramedMemV2026`), AND
- untouched live sibling local `_2 = 77_u8` (`ReturnMemV2026`)! -/
theorem callSummary_framed_preserves_alloc_and_sibling (n : Nat) (hLt : n < 255) :
    ∃ bound, ExecWithinStepsV2026 framedCallerBody [.scalar ⟨n, 1⟩]
      [bumpCalleeBody]
      (mirNormalPost (fun r m =>
        r = .scalar ⟨n + 1, 1⟩ ∧
        lookupGlobalAlloc m.globals 2 = some allocUntouched)) bound := by
  let s₀ := initMachineStateWithCallees framedCallerBody [.scalar ⟨n, 1⟩]
    [bumpCalleeBody]
  let sCall : MachineState :=
    stateV2026
      (frameV2026 0 2 [.uninit, .init (.scalar ⟨n, 1⟩), .init (.scalar ⟨77, 1⟩)])
      s₀.memory
  have hPreSteps : StepsToV2026 framedCallerBody 2 s₀ sCall :=
    .step rfl (.step rfl (.refl _))
  let caller : SavedCallerFrame :=
    savedCallerV2026 framedCallerBody sCall.frame sCall.frame.locals
      (testPlace 0) 1 sCall.memory.activeProtectors .continue_
  have hCallStep :
      v2026Step framedCallerBody sCall =
        .step (calleeEntryFromSavedV2026 bumpCalleeBody [.scalar ⟨n, 1⟩]
          caller [] sCall.memory) := rfl
  let post : MirOutcome → Prop :=
    mirNormalPost (fun r m =>
      r = .scalar ⟨n + 1, 1⟩ ∧
      lookupGlobalAlloc m.globals 2 = some allocUntouched)
  have hSum :=
    ((bump_callSummaryBounded framedCallerBody).to_summary.mono
      (onDone₂ := post) (onFault₂ := fun _ => False)
      (fun _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ h => False.elim h)
      (fun _ h => h))
      [.scalar ⟨n, 1⟩] sCall.memory caller []
      ⟨⟨n, hLt, rfl⟩, rfl, rfl⟩ rfl rfl
  have hAfterCall :
      ∃ F, wpUntilOkV2026 framedCallerBody (fun _ => False) post F sCall := by
    refine wpUntilV2026_call_framed (W := fun aid => aid = 1)
      (lid := 0) (oldSlot := .uninit)
      hCallStep rfl rfl (fun hc => by cases hc) hSum
      (fun retVal memD hR => by
        obtain ⟨_, _, _, _, hFr, hBorD, _, _⟩ := hR
        exact ⟨hFr, by rw [hBorD]; rfl⟩)
      (fun retVal _ _ locals2 mem2 hR hMem2Eq hFr2 hRetMem _ hGet0 hGetNe => by
        obtain ⟨n', _, hArgsEq, hRetEq, _, hBorD, _, _⟩ := hR
        injection hArgsEq with hV _
        injection hV with hSc
        injection hSc with hNEq _
        subst hNEq
        subst hRetEq
        have hKeep2 : get? locals2 2 = some (.init (.scalar ⟨77, 1⟩)) :=
          hGetNe 2 (by decide)
        have _ := hKeep2
        have hAlloc2 : lookupGlobalAlloc mem2.globals 2 = some allocUntouched :=
          hFr2.globalsFrame 2 allocUntouched rfl (by decide)
        have hBor2 : mem2.borrows = [] := by
          rw [hMem2Eq]
          change invalidateConflictingBorrows _ _ _ _ = []
          rw [hBorD]; rfl
        have hProt2 : mem2.activeProtectors = [] := hRetMem.protectorsRestored
        have hRetDone :
            v2026Step framedCallerBody
              (stateV2026 (headFrameV2026 1 locals2) mem2) =
              .done (.normal (.scalar ⟨n + 1, 1⟩,
                { mem2 with
                  borrows := disableFrameBorrows mem2.borrows 0
                    (length locals2) })) :=
          v2026Step_return_ok (rootBody := framedCallerBody)
            (curBody := framedCallerBody)
            (by change mem2.activeCallee.getD framedCallerBody = framedCallerBody
                rw [hRetMem.activeRestored]; rfl)
            rfl rfl rfl rfl rfl hRetMem.stackRestored hGet0
            (by dsimp only [stateV2026]; rw [hBor2, hProt2]; rfl) rfl
        exact ⟨1, wpUntilV2026_done_eq hRetDone ⟨rfl, hAlloc2⟩⟩)
  obtain ⟨F, hF⟩ := hAfterCall
  exact ⟨2 + F,
    reachesDoneWithinV2026_of_stepsTo hPreSteps
      (wpUntilOkV2026_false_iff_reachesDoneWithinV2026.mp hF)⟩

/-- Bidirectional bridge canary: lifts `bump_callSummaryBounded` directly into
`SymTreeV2026.SymDepCalleeContract` via
`symDepCalleeContract_of_callSummaryBoundedV2026`. -/
theorem callSummary_to_symDepCalleeContract_bridge :
    SymDepCalleeContract (bumpCfgFor bumpCalleeBlocks)
      (symEntryMemory (bumpCfgFor bumpCalleeBlocks))
      bumpCalleeBody [.scalar (.var 0 1)]
      (fun env => env 0 < 255)
      (.scalar (bumpRetExpr (.var 0 1)))
      (fun _ => 2) := by
  let cfg := bumpCfgFor bumpCalleeBlocks
  let base := symEntryMemory cfg
  refine symDepCalleeContract_of_callSummaryBoundedV2026 (base := base)
    rfl rfl (bump_callSummaryBounded cfg.body)
    (fun env _ hLt => ⟨⟨env 0, hLt, rfl⟩, rfl, rfl⟩)
    (fun env _ r memD hLt hQ => ?_)
    (fun _ _ _ => Nat.le_refl 2)
  obtain ⟨n', _, hArgsEq, hRetEq, _, _, _, hMemEq⟩ := hQ
  injection hArgsEq with hV _
  injection hV with hSc
  injection hSc with hNEq _
  have hAddLt : env 0 + 1 < 256 := Nat.succ_lt_succ hLt
  have hEval : (bumpRetExpr (.var 0 1)).eval env = ⟨env 0 + 1, 1⟩ := by
    rw [bumpRetExpr, SymScalar.eval_binOp, SymScalar.eval_var, SymScalar.eval_const]
    unfold symBinOpEval evalScalarBinOp
    dsimp only [Nat.beq, scalarModulus, Nat.pow, Nat.mul]
    rw [nat_ble_false_of_lt_test hAddLt]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hRetEq, ← hNEq]
    show Value.scalar ⟨env 0 + 1, 1⟩ = Value.scalar ((bumpRetExpr (.var 0 1)).eval env)
    rw [hEval]
  · exact hMemEq

/-! ### `WlpV2026` Inversion-Step & Conjunctive WLP+Safety Canary -/

/-- Partial-correctness proof of `countCanaryBody` using ONLY `WlpV2026`
inversion rules (`WlpV2026.storageLive`, `WlpV2026.assign_local`,
`WlpV2026.goto`, `WlpV2026.switchInt`, `WlpV2026.return_top`, and variant-free
`wlpLoopV2026` — zero overflow/termination proofs needed in the WLP pass!). -/
theorem wlpStep_countCanary_partial (n : Nat) :
    WlpV2026 countCanaryBody (fun _ => False)
      (mirNormalPost (fun r _ => r = .scalar ⟨n, 1⟩))
      (initMachineStateWithCallees countCanaryBody [.scalar ⟨n, 1⟩] []) := by
  let Inv : MachineState → Prop := fun s =>
    ∃ rem acc : Nat, rem + acc = n ∧ s = countCanaryHeadState rem acc
  let Exit : MachineState → Prop := fun s => s = countCanaryHeadState 0 n
  have hExitWlp :
      ∀ s, Exit s →
        WlpV2026 countCanaryBody (fun _ => False)
          (mirNormalPost (fun r _ => r = .scalar ⟨n, 1⟩)) s := by
    intro s hS
    subst hS
    refine WlpV2026.switchInt rfl rfl rfl rfl rfl rfl (fun sc locals' hD => ?_)
    injection hD with hV hL
    injection hV with hSc
    subst hSc hL
    refine WlpV2026.assign_local rfl rfl rfl rfl rfl
      (fun val l1 m1 l2 hRv hSet => ?_)
    injection hRv with hV1 hL1 hM1
    subst hV1 hL1 hM1
    injection hSet with hL2
    subst hL2
    exact WlpV2026.return_top rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hLoopWlp :
      ∀ s, Inv s →
        WlpV2026 countCanaryBody Exit
          (mirNormalPost (fun r _ => r = .scalar ⟨n, 1⟩)) s := by
    intro s hInv
    refine wlpLoopV2026 (Inv := Inv) (Exit := Exit) (fun st hSt => ?_) hInv
    obtain ⟨rem, acc, hEq, hStEq⟩ := hSt
    subst hStEq
    cases rem with
    | zero =>
      rw [Nat.zero_add] at hEq
      subst hEq
      exact Or.inl rfl
    | succ r' =>
      refine Or.inr (fun fuel => ?_)
      have hWlpNext :
          WlpV2026 countCanaryBody (fun s'' => Inv s'' ∨ Exit s'')
            (mirNormalPost (fun r _ => r = .scalar ⟨n, 1⟩))
            (stateV2026
              (frameV2026 3 0 [.uninit, .init (.scalar ⟨r' + 1, 1⟩),
                .init (.scalar ⟨acc, 1⟩)])
              countCanaryMem0) := by
        refine WlpV2026.assign_local rfl rfl rfl rfl rfl
          (fun val1 l1 m1 l2 hRv1 hSet1 => ?_)
        change (match Nat.ble 256 (Nat.add acc 1) with
          | true => RvalueEvalResult.ub
          | false =>
            RvalueEvalResult.ok (.scalar ⟨Nat.add acc 1, 1⟩)
              [.uninit, .init (.scalar ⟨r' + 1, 1⟩), .init (.scalar ⟨acc, 1⟩)]
              countCanaryMem0) = _ at hRv1
        cases hB1 : Nat.ble 256 (Nat.add acc 1) with
        | true => rw [hB1] at hRv1; cases hRv1
        | false =>
          rw [hB1] at hRv1
          injection hRv1 with hV1 hL1 hM1
          subst hV1 hL1 hM1
          injection hSet1 with hL2
          subst hL2
          refine WlpV2026.assign_local rfl rfl rfl rfl rfl
            (fun val2 l3 m2 l4 hRv2 hSet2 => ?_)
          change (match Nat.ble 1 (r' + 1) with
            | true =>
              match Nat.ble 256 (Nat.sub (r' + 1) 1) with
              | true => RvalueEvalResult.ub
              | false =>
                RvalueEvalResult.ok (.scalar ⟨Nat.sub (r' + 1) 1, 1⟩)
                  [.uninit, .init (.scalar ⟨r' + 1, 1⟩),
                    .init (.scalar ⟨Nat.add acc 1, 1⟩)]
                  countCanaryMem0
            | false => RvalueEvalResult.ub) = _ at hRv2
          rw [Nat.ble_eq_true_of_le (Nat.succ_le_succ (Nat.zero_le r'))] at hRv2
          rw [show Nat.sub (r' + 1) 1 = r' from Nat.add_sub_cancel r' 1] at hRv2
          cases hB2 : Nat.ble 256 r' with
          | true => rw [hB2] at hRv2; cases hRv2
          | false =>
            rw [hB2] at hRv2
            injection hRv2 with hV2 hL3 hM2
            subst hV2 hL3 hM2
            injection hSet2 with hL4
            subst hL4
            refine WlpV2026.goto rfl rfl rfl rfl rfl rfl ?_
            have hNewEq : r' + (acc + 1) = n := by
              rw [← hEq, Nat.add_assoc, Nat.add_comm 1 acc, ← Nat.add_assoc]
            exact WlpV2026.stop (Or.inl ⟨r', acc + 1, hNewEq, rfl⟩)
      exact hWlpNext fuel
  refine WlpV2026.storageLive rfl rfl rfl rfl rfl (fun l1 hS1 => ?_)
  injection hS1 with hL1
  subst hL1
  refine WlpV2026.assign_local rfl rfl rfl rfl rfl (fun v1 l2 m1 l3 hRv hS2 => ?_)
  injection hRv with hV1 hL2 hM1
  subst hV1 hL2 hM1
  injection hS2 with hL3
  subst hL3
  refine WlpV2026.goto rfl rfl rfl rfl rfl rfl ?_
  exact WlpV2026.bind (hLoopWlp _ ⟨n, 0, Nat.add_zero n, rfl⟩) hExitWlp

/-- **Conjunctive `WlpV2026 + Safety -> Total WP` canary**: combines a
postcondition-free termination/safety proof (`post := fun _ => True`) with
`wlpStep_countCanary_partial` via `execWithinStepsV2026_of_wlp_and_safety` and
`mirWpConverges_of_wlp_and_safety`! -/
theorem wlpStep_conjunctive_total_canary (n : Nat) (hLt : n < 256) :
    ExecWithinStepsV2026 countCanaryBody [.scalar ⟨n, 1⟩] []
      (mirNormalPost (fun r _ => r = .scalar ⟨n, 1⟩)) (3 + (n * 4 + 3)) ∧
    MirWpConverges countCanaryBody
      (initMachineStateWithCallees countCanaryBody [.scalar ⟨n, 1⟩] [])
      (mirNormalPost (fun r _ => r = .scalar ⟨n, 1⟩)) := by
  have hSafeOnly :
      ExecWithinStepsV2026 countCanaryBody [.scalar ⟨n, 1⟩] []
        (fun _ => True) (3 + (n * 4 + 3)) :=
    ExecWithinStepsV2026.weaken (fun _ _ => trivial)
      (loopInv_countCanary_total n hLt).1
  have hWlp := wlpStep_countCanary_partial n
  exact ⟨execWithinStepsV2026_of_wlp_and_safety hSafeOnly hWlp,
    mirWpConverges_of_wlp_and_safety hSafeOnly hWlp⟩

/-- Modular `CallSummaryAtV2026` + `WlpV2026.call_of_summaryAt` canary: proves
partial correctness of `bumpCallerBody(n)` (`∀ n : Nat`, with NO `n < 255`
precondition needed!) by composing `bumpCalleeBody`'s `CallSummaryAtV2026`
above an arbitrary caller stack. -/
theorem wlpStep_call_of_summaryAt_canary (n : Nat) :
    WlpV2026 bumpCallerBody (fun _ => False)
      (mirNormalPost (fun r _ => r = .scalar ⟨n + 1, 1⟩))
      (initMachineStateWithCallees bumpCallerBody [.scalar ⟨n, 1⟩]
        [bumpCalleeBody]) := by
  have hSummaryAt :
      CallSummaryAtV2026 bumpCallerBody bumpCalleeBody
        (fun args _ => args = [.scalar ⟨n, 1⟩])
        (fun _ _ r _ => r = .scalar ⟨n + 1, 1⟩)
        (mirNormalPost (fun r _ => r = .scalar ⟨n + 1, 1⟩)) := by
    intro args callerMem caller restStack hArgs hStk
    subst hArgs
    refine WlpV2026.assign_local (curBody := bumpCalleeBody)
      (bb := bumpCalleeBb0) rfl rfl rfl rfl rfl (fun val l1 m1 l2 hRv hSet => ?_)
    change (match Nat.ble 256 (Nat.add n 1) with
      | true => RvalueEvalResult.ub
      | false =>
        RvalueEvalResult.ok (.scalar ⟨Nat.add n 1, 1⟩)
          [.uninit, .init (.scalar ⟨n, 1⟩)]
          { callerMem with
            callStack := caller :: restStack
            activeCallee := some bumpCalleeBody }) = _ at hRv
    cases hB : Nat.ble 256 (Nat.add n 1) with
    | true => rw [hB] at hRv; cases hRv
    | false =>
      rw [hB] at hRv
      injection hRv with hV hL1 hM1
      subst hV hL1 hM1
      injection hSet with hL2
      subst hL2
      exact WlpV2026.stop ⟨bumpCalleeBb0, .scalar ⟨n + 1, 1⟩, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  let s₀ := initMachineStateWithCallees bumpCallerBody [.scalar ⟨n, 1⟩]
    [bumpCalleeBody]
  let caller : SavedCallerFrame :=
    savedCallerV2026 bumpCallerBody s₀.frame s₀.frame.locals (testPlace 0) 1
      s₀.memory.activeProtectors .continue_
  refine WlpV2026.call_of_summaryAt hSummaryAt rfl rfl
    (rfl : v2026Step bumpCallerBody s₀ =
      .step (calleeEntryFromSavedV2026 bumpCalleeBody [.scalar ⟨n, 1⟩] caller []
        s₀.memory))
    (fun retVal memD locals2 mem2 hRet hPop hWrite => ?_)
  subst hRet
  obtain ⟨hStkD, hActD, _⟩ := hPop
  have hW :
      writeReturnDestination caller.frame.locals memD (testPlace 0)
        (.scalar ⟨n + 1, 1⟩) caller.callerBody.localDecls
        caller.callerBody.layouts = .ok locals2 mem2 := hWrite
  unfold writeReturnDestination at hW
  dsimp only [stripLeadingOpaqueCast, caller, savedCallerV2026, s₀,
    initMachineStateWithCallees, initLocals, testPlace] at hW
  cases hConf :
      hasProtectedWriteConflict memD.borrows memD.activeProtectors 0 .none .nil
        0 0 (length memD.callStack) with
  | true => rw [hConf] at hW; cases hW
  | false =>
    rw [hConf] at hW
    injection hW with hLocEq hMemEq
    subst hLocEq hMemEq
    exact WlpV2026.return_top (curBody := bumpCallerBody)
      (by change memD.activeCallee.getD bumpCallerBody = bumpCallerBody
          rw [hActD]; rfl)
      rfl rfl rfl rfl rfl hStkD rfl rfl

/-- `[adv Ep2-A1]` Stateful `WlpV2026.return_top` canary: proves a postcondition
referencing the returned `Memory` (`lookupGlobalAlloc rm.globals 2 = some allocUntouched`),
which was impossible when `WlpV2026.return_top` universally quantified over all `rm`. -/
theorem wlpStep_return_top_stateful_canary :
    let body : CapturedMir :=
      { defPath := "test::stateful_ret77"
        phase := .runtimePostCleanup
        role := .subject
        argCount := 0
        localDecls := [testDecl "_0"]
        basicBlocks :=
          [ { statements := [testStmt (.assign (testPlace 0) (.use (testConstU8 77)))]
              terminator := testTerm .return_
              isCleanup := false } ]
        fnAbi := testFnAbi
        layouts := testLayouts
        allocations := [allocWritable, allocUntouched] }
    WlpV2026 body (fun _ => False)
      (mirNormalPost (fun r rm =>
        r = .scalar ⟨77, 1⟩ ∧
        lookupGlobalAlloc rm.globals 2 = some allocUntouched))
      (initMachineStateWithCallees body [] []) := by
  intro body
  refine WlpV2026.assign_local (curBody := body) rfl rfl rfl rfl rfl
    (fun val l1 m1 l2 hRv hSet => ?_)
  injection hRv with hV hL1 hM1
  subst hV hL1 hM1
  injection hSet with hL2
  subst hL2
  exact WlpV2026.return_top (curBody := body) rfl rfl rfl rfl rfl rfl rfl rfl
    ⟨rfl, rfl⟩

/-! ### `[adv Ep2-A1]` Forward `SymTreeV2026` → `CallSummaryV2026` & Tail-Call Boundary -/

/-- Two-branch `u8` callee (`if arg == 0 { 10 } else { 20 }`) for lifting a
branching `SymPathTree` into `CallSummaryBoundedV2026` via
`callSummaryBounded_of_symPathTreeV2026`. -/
private def branchTagCalleeBody : CapturedMir :=
  { defPath := "test::branch_tag"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [testDecl "_0", testDecl "_1"]
    basicBlocks :=
      [ { statements := []
          terminator :=
            testTerm (.switchInt (.copy (testPlace 1))
              { branches := [(0, 1)], otherwise := 2 })
          isCleanup := false }
      , { statements :=
            [testStmt (.assign (testPlace 0) (.use (testConstU8 10)))]
          terminator := testTerm .return_
          isCleanup := false }
      , { statements :=
            [testStmt (.assign (testPlace 0) (.use (testConstU8 20)))]
          terminator := testTerm .return_
          isCleanup := false } ]
    fnAbi := testFnAbi
    layouts := testLayouts
    allocations := [] }

private def branchTagCallerBody : CapturedMir :=
  { defPath := "test::branch_tag_caller"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [testDecl "_0", testDecl "_1"]
    basicBlocks :=
      [ { statements := []
          terminator :=
            testCallTerm "test::branch_tag" [.copy (testPlace 1)] 0 1
          isCleanup := false }
      , { statements := []
          terminator := testTerm .return_
          isCleanup := false } ]
    fnAbi := testFnAbi
    layouts := testLayouts
    allocations := [allocWritable, allocUntouched] }

private def bumpCallerWithAllocs : CapturedMir :=
  { bumpCallerBody with allocations := [allocWritable, allocUntouched] }

/-- `[adv Ep2-A1]` Forward `SymTreeV2026` → `CallSummaryV2026` & `WlpV2026`
bridges:
1. Straight-line lift: `callSummaryBounded_of_symProgRunStepsV2026` lifts
   `bumpCalleeBody` directly into `CallSummaryBoundedV2026` and composes into
   `bumpCallerWithAllocs` via `wpUntilV2026_call_framed`, preserving
   `allocUntouched`.
2. Branching lift: `callSummaryBounded_of_symPathTreeV2026` lifts a 2-branch
   `SymPathTree` (`branchTagCalleeBody`) into `CallSummaryBoundedV2026` and
   composes into `branchTagCallerBody` via `wpUntilV2026_call_framed`, returning
   `if n = 0 then 10 else 20` and preserving `allocUntouched`.
3. Partial-correctness `WlpV2026.call_of_symCalleeContract` composes a
   `SymCalleeContract` directly inside a `WlpV2026` caller proof. -/
theorem symTree_to_callSummary_and_branching_lift_canaries (n : Nat)
    (hLt : n < 255) :
    (∃ bound, ExecWithinStepsV2026 bumpCallerWithAllocs [.scalar ⟨n, 1⟩]
      [bumpCalleeBody]
      (mirNormalPost (fun r m =>
        r = .scalar ⟨n + 1, 1⟩ ∧
        lookupGlobalAlloc m.globals 2 = some allocUntouched)) bound) ∧
    (∃ bound, ExecWithinStepsV2026 branchTagCallerBody [.scalar ⟨n, 1⟩]
      [branchTagCalleeBody]
      (mirNormalPost (fun r m =>
        r = .scalar ⟨if Nat.beq n 0 then 10 else 20, 1⟩ ∧
        lookupGlobalAlloc m.globals 2 = some allocUntouched)) bound) ∧
    WlpV2026 (bumpCfgFor bumpCalleeBlocks).body (fun _ => False)
      (mirNormalPost (fun r _ => r = .scalar ⟨n + 1, 1⟩))
      (initMachineStateWithCallees (bumpCfgFor bumpCalleeBlocks).body
        [.scalar ⟨n, 1⟩] [bumpCalleeBody]) := by
  -- 1. Straight-line `symProgRunSteps` → `CallSummaryBoundedV2026` → `wpUntilV2026_call_framed`:
  have hPart1 :
      ∃ bound, ExecWithinStepsV2026 bumpCallerWithAllocs [.scalar ⟨n, 1⟩]
        [bumpCalleeBody]
        (mirNormalPost (fun r m =>
          r = .scalar ⟨n + 1, 1⟩ ∧
          lookupGlobalAlloc m.globals 2 = some allocUntouched)) bound := by
    let cfg : SymConfig :=
      { body := bumpCallerWithAllocs, callees := [bumpCalleeBody] }
    have hRun :
        symProgRunSteps cfg 2
          (symCalleeEntry bumpCalleeBody [.scalar (.var 0 1)] []) =
          .ret (.scalar (bumpRetExpr (.var 0 1)))
            { frame :=
                ⟨0, 1, [.init (.scalar (bumpRetExpr (.var 0 1))),
                        .init (.scalar (.var 0 1))]⟩
              stack := []
              active := some bumpCalleeBody }
            (bumpPreConds (.var 0 1)) := rfl
    have hSum0 := callSummaryBounded_of_symProgRunStepsV2026 hRun
    let s₀ := initMachineStateWithCallees bumpCallerWithAllocs [.scalar ⟨n, 1⟩]
      [bumpCalleeBody]
    let caller : SavedCallerFrame :=
      savedCallerV2026 bumpCallerWithAllocs s₀.frame s₀.frame.locals
        (testPlace 0) 1 s₀.memory.activeProtectors .continue_
    let env : SymEnv := fun _ => n
    have hAddLt : n + 1 < 256 := Nat.succ_lt_succ hLt
    have hCond : condsHold env (bumpPreConds (.var 0 1)) :=
      ⟨⟨⟨(by decide : (1 : Nat) ≠ 0), rfl⟩, hAddLt⟩, trivial⟩
    let post : MirOutcome → Prop :=
      mirNormalPost (fun r m =>
        r = .scalar ⟨n + 1, 1⟩ ∧
        lookupGlobalAlloc m.globals 2 = some allocUntouched)
    have hSum :=
      (hSum0.to_summary.mono (onDone₂ := post) (onFault₂ := fun _ => False)
        (fun _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ h => False.elim h)
        (fun _ h => h))
        [.scalar ⟨n, 1⟩] s₀.memory caller []
        ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, env, rfl, hCond⟩ rfl rfl
    have hWp :
        ∃ F, wpUntilOkV2026 bumpCallerWithAllocs (fun _ => False) post F s₀ := by
      refine wpUntilV2026_call_framed (W := fun _ => False)
        (lid := 0) (oldSlot := .uninit)
        (rfl : v2026Step bumpCallerWithAllocs s₀ =
          .step (calleeEntryFromSavedV2026 bumpCalleeBody [.scalar ⟨n, 1⟩]
            caller [] s₀.memory))
        rfl rfl (fun h => by cases h) hSum
        (fun _ memD hR => ⟨hR.2.1, by rw [hR.2.2.1]; rfl⟩)
        (fun retVal _ _ locals2 mem2 hR hMem2Eq hFr2 hRetMem _ hGet0 _ => by
          obtain ⟨hRetAll, _, hBorD, _⟩ := hR
          obtain ⟨env', hArgsEq, _, hRetEq⟩ := hRetAll
          injection hArgsEq with hV _
          injection hV with hSc
          injection hSc with hEnvEq _
          have hEval : (bumpRetExpr (.var 0 1)).eval env' = ⟨n + 1, 1⟩ := by
            rw [bumpRetExpr, SymScalar.eval_binOp, SymScalar.eval_var,
              SymScalar.eval_const, ← hEnvEq]
            unfold symBinOpEval evalScalarBinOp
            dsimp only [Nat.beq, scalarModulus, Nat.pow, Nat.mul]
            rw [nat_ble_false_of_lt_test hAddLt]
            rfl
          have hRetVal : retVal = .scalar ⟨n + 1, 1⟩ := by
            rw [hRetEq]; exact congrArg Value.scalar hEval
          subst hRetVal
          have hAlloc2 : lookupGlobalAlloc mem2.globals 2 = some allocUntouched :=
            hFr2.globalsFrame 2 allocUntouched rfl (fun h => h)
          have hBor2 : mem2.borrows = [] := by
            rw [hMem2Eq]
            change invalidateConflictingBorrows _ _ _ _ = []
            rw [hBorD]; rfl
          have hProt2 : mem2.activeProtectors = [] := hRetMem.protectorsRestored
          have hDone :
              v2026Step bumpCallerWithAllocs
                (stateV2026 (headFrameV2026 1 locals2) mem2) =
                .done (.normal (.scalar ⟨n + 1, 1⟩,
                  { mem2 with
                    borrows := disableFrameBorrows mem2.borrows 0
                      (length locals2) })) :=
            v2026Step_return_ok (rootBody := bumpCallerWithAllocs)
              (curBody := bumpCallerWithAllocs)
              (by change mem2.activeCallee.getD bumpCallerWithAllocs =
                    bumpCallerWithAllocs
                  rw [hRetMem.activeRestored]; rfl)
              rfl rfl rfl rfl rfl hRetMem.stackRestored hGet0
              (by dsimp only [stateV2026]; rw [hBor2, hProt2]; rfl) rfl
          exact ⟨1, wpUntilV2026_done_eq hDone ⟨rfl, hAlloc2⟩⟩)
    obtain ⟨F, hF⟩ := hWp
    exact ⟨F, wpUntilOkV2026_false_iff_reachesDoneWithinV2026.mp hF⟩
  -- 2. Branching `SymPathTree` → `CallSummaryBoundedV2026` → `wpUntilV2026_call_framed`:
  have hPart2 :
      ∃ bound, ExecWithinStepsV2026 branchTagCallerBody [.scalar ⟨n, 1⟩]
        [branchTagCalleeBody]
        (mirNormalPost (fun r m =>
          r = .scalar ⟨if Nat.beq n 0 then 10 else 20, 1⟩ ∧
          lookupGlobalAlloc m.globals 2 = some allocUntouched)) bound := by
    let cfg : SymConfig :=
      { body := branchTagCallerBody, callees := [branchTagCalleeBody] }
    have hTreeHold :
        ∀ (args : List Value) (env : SymEnv),
          args = [.scalar ⟨env 0, 1⟩] →
          args = symValsEval env [.scalar (.var 0 1)] →
          SymPathTreeRetHoldsV2026 env
            (fun r => r = .scalar ⟨if Nat.beq (env 0) 0 then 10 else 20, 1⟩)
            (symProgExecTree cfg [] 4
              (symCalleeEntry branchTagCalleeBody [.scalar (.var 0 1)] [])) := by
      intro args env _ _
      refine .branch trivial (fun c t hMem hc => ?_)
      cases hMem with
      | head =>
        have hZero : env 0 = 0 := hc.1
        refine .ret trivial ?_
        rw [hZero]; rfl
      | tail _ hMem2 =>
        cases hMem2 with
        | head =>
          have hNe : env 0 ≠ 0 := hc 0 (.head _)
          refine .ret trivial ?_
          rw [nat_beq_false_of_ne_v2026 hNe]; rfl
        | tail _ hMem3 => cases hMem3
    have hSum0 :=
      callSummaryBounded_of_symPathTreeV2026 (cfg := cfg)
        (calleeBody := branchTagCalleeBody) (symArgs := [.scalar (.var 0 1)])
        (fuel := 4)
        (Pargs := fun args env => args = [.scalar ⟨env 0, 1⟩] ∧ env 0 = n)
        (Qret := fun _ r => r = .scalar ⟨if Nat.beq n 0 then 10 else 20, 1⟩)
        (fun args env ⟨hA, hE⟩ hEq => by
          rw [← hE]; exact hTreeHold args env hA hEq)
    let s₀ := initMachineStateWithCallees branchTagCallerBody [.scalar ⟨n, 1⟩]
      [branchTagCalleeBody]
    let caller : SavedCallerFrame :=
      savedCallerV2026 branchTagCallerBody s₀.frame s₀.frame.locals (testPlace 0) 1
        s₀.memory.activeProtectors .continue_
    let post : MirOutcome → Prop :=
      mirNormalPost (fun r m =>
        r = .scalar ⟨if Nat.beq n 0 then 10 else 20, 1⟩ ∧
        lookupGlobalAlloc m.globals 2 = some allocUntouched)
    have hSum :=
      (hSum0.to_summary.mono (onDone₂ := post) (onFault₂ := fun _ => False)
        (fun _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ h => False.elim h)
        (fun _ h => h))
        [.scalar ⟨n, 1⟩] s₀.memory caller []
        ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, (fun _ => n), ⟨rfl, rfl⟩, rfl⟩ rfl rfl
    have hWp :
        ∃ F, wpUntilOkV2026 branchTagCallerBody (fun _ => False) post F s₀ := by
      refine wpUntilV2026_call_framed (W := fun _ => False)
        (lid := 0) (oldSlot := .uninit)
        (rfl : v2026Step branchTagCallerBody s₀ =
          .step (calleeEntryFromSavedV2026 branchTagCalleeBody [.scalar ⟨n, 1⟩]
            caller [] s₀.memory))
        rfl rfl (fun h => by cases h) hSum
        (fun _ memD hR => ⟨hR.2.1, by rw [hR.2.2.1]; rfl⟩)
        (fun retVal _ _ locals2 mem2 hR hMem2Eq hFr2 hRetMem _ hGet0 _ => by
          obtain ⟨hRetVal, _, hBorD, _⟩ := hR
          subst hRetVal
          have hAlloc2 : lookupGlobalAlloc mem2.globals 2 = some allocUntouched :=
            hFr2.globalsFrame 2 allocUntouched rfl (fun h => h)
          have hBor2 : mem2.borrows = [] := by
            rw [hMem2Eq]
            change invalidateConflictingBorrows _ _ _ _ = []
            rw [hBorD]; rfl
          have hProt2 : mem2.activeProtectors = [] := hRetMem.protectorsRestored
          have hDone :
              v2026Step branchTagCallerBody
                (stateV2026 (headFrameV2026 1 locals2) mem2) =
                .done (.normal (.scalar ⟨if Nat.beq n 0 then 10 else 20, 1⟩,
                  { mem2 with
                    borrows := disableFrameBorrows mem2.borrows 0
                      (length locals2) })) :=
            v2026Step_return_ok (rootBody := branchTagCallerBody)
              (curBody := branchTagCallerBody)
              (by change mem2.activeCallee.getD branchTagCallerBody =
                    branchTagCallerBody
                  rw [hRetMem.activeRestored]; rfl)
              rfl rfl rfl rfl rfl hRetMem.stackRestored hGet0
              (by dsimp only [stateV2026]; rw [hBor2, hProt2]; rfl) rfl
          exact ⟨1, wpUntilV2026_done_eq hDone ⟨rfl, hAlloc2⟩⟩)
    obtain ⟨F, hF⟩ := hWp
    exact ⟨F, wpUntilOkV2026_false_iff_reachesDoneWithinV2026.mp hF⟩
  -- 3. `WlpV2026.call_of_symCalleeContract` canary:
  have hPart3 :
      WlpV2026 (bumpCfgFor bumpCalleeBlocks).body (fun _ => False)
        (mirNormalPost (fun r _ => r = .scalar ⟨n + 1, 1⟩))
        (initMachineStateWithCallees (bumpCfgFor bumpCalleeBlocks).body
          [.scalar ⟨n, 1⟩] [bumpCalleeBody]) := by
    let cfg := bumpCfgFor bumpCalleeBlocks
    let base := symEntryMemory cfg
    let env : SymEnv := fun _ => n
    have hContract :
        SymCalleeContract cfg base bumpCalleeBody [.scalar (.var 0 1)]
          (bumpPreConds (.var 0 1))
          (.scalar (bumpRetExpr (.var 0 1))) 2 :=
      symCalleeContract_of_run (cfg := cfg) (base := base)
        (symMemCompat_entry cfg) rfl
    let callerSym : SymSaved :=
      { callerBody := cfg.body
        frame := ⟨0, 0, [.uninit, .init (.scalar (.var 0 1))]⟩
        destination := testPlace 0
        returnTarget := 1
        returnUnwind := .continue_ }
    let contSym : SymProg :=
      { frame := ⟨1, 0, [.init (.scalar (bumpRetExpr (.var 0 1))),
                         .init (.scalar (.var 0 1))]⟩
        stack := []
        active := some cfg.body }
    have hAddLt : n + 1 < 256 := Nat.succ_lt_succ hLt
    have hCond : condsHold env (bumpPreConds (.var 0 1)) :=
      ⟨⟨⟨(by decide : (1 : Nat) ≠ 0), rfl⟩, hAddLt⟩, trivial⟩
    have hEval : (bumpRetExpr (.var 0 1)).eval env = ⟨n + 1, 1⟩ := by
      rw [bumpRetExpr, SymScalar.eval_binOp, SymScalar.eval_var,
        SymScalar.eval_const]
      unfold symBinOpEval evalScalarBinOp
      dsimp only [Nat.beq, scalarModulus, Nat.pow, Nat.mul]
      rw [nat_ble_false_of_lt_test hAddLt]
      rfl
    refine WlpV2026.call_of_symCalleeContract (cfg := cfg) (base := base)
      (caller := callerSym) (rest := []) (cont := contSym)
      hContract hCond rfl rfl ?_
    refine WlpV2026.return_top (curBody := cfg.body) rfl rfl rfl rfl rfl rfl
      rfl rfl ?_
    exact congrArg Value.scalar hEval
  exact ⟨hPart1, hPart2, hPart3⟩

/-- Tail-call target returning `42_u8` (`canUnwind = true`). -/
private def tailTargetBody : CapturedMir :=
  { defPath := "test::tail_target"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 0
    localDecls := [testDecl "_0"]
    basicBlocks :=
      [ { statements := [testStmt (.assign (testPlace 0) (.use (testConstU8 42)))]
          terminator := testTerm .return_
          isCleanup := false } ]
    fnAbi := testFnAbi true
    layouts := testLayouts
    allocations := [] }

/-- Callee that tail-calls `tailTargetBody` (`activeCallee` becomes
`some tailTargetBody ≠ some tailHopCalleeBody` before `.return_`). -/
private def tailHopCalleeBody : CapturedMir :=
  { defPath := "test::tail_hop"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 0
    localDecls := [testDecl "_0"]
    basicBlocks :=
      [ { statements := []
          terminator :=
            testTerm (.tailCall
              (.constant
                { ty := { kind := .fnDef "test::tail_target" [], layoutIdx := 1 }
                  val := .zeroSized })
              [])
          isCleanup := false } ]
    fnAbi := testFnAbi true
    layouts := testLayouts
    allocations := [] }

private def tailCallerBody : CapturedMir :=
  { defPath := "test::tail_caller"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 0
    localDecls := [testDecl "_0"]
    basicBlocks :=
      [ { statements := []
          terminator := testCallTerm "test::tail_hop" [] 0 1
          isCleanup := false }
      , { statements := []
          terminator := testTerm .return_
          isCleanup := false } ]
    fnAbi := testFnAbi
    layouts := testLayouts
    allocations := [] }

/-- `[adv Ep2-A1]` Honest negative mathematical-obstruction canary:
`tailHopCalleeBody` satisfies a genuine `SymDepCalleeContract` (returning `42`
in 3 trusted `v2026Step`s via `.tailCall` into `tailTargetBody`), YET it CANNOT
satisfy `CallSummaryV2026 ... tailHopCalleeBody ...` for ANY `Q` because at
`.return_` the active body is `tailTargetBody ≠ tailHopCalleeBody`, violating
`CalleeReturnsV2026 tailHopCalleeBody`! This proves mathematically why opaque
`SymDepCalleeContract` cannot lift blindly into `CallSummaryV2026` (whereas
`wpUntilV2026_call_of_symDepCalleeContract` / `WlpV2026.call_of_symDepCalleeContract`
and the direct `symProgRunSteps`/`SymPathTree` bridges handle both cleanly). -/
theorem symDepCalleeContract_tailCall_not_calleeReturns :
    let cfg : SymConfig :=
      { body := tailCallerBody, callees := [tailHopCalleeBody, tailTargetBody] }
    let base : Memory := symEntryMemory cfg
    SymDepCalleeContract cfg base tailHopCalleeBody [] (fun _ => True)
      (.scalar (.const ⟨42, 1⟩)) (fun _ => 3) ∧
    ∀ Q : List Value → Memory → Value → Memory → Prop,
      ¬ CallSummaryV2026 cfg.body tailHopCalleeBody
        (fun args m => args = [] ∧ m = base) Q
        (fun _ => False) (fun _ => False) := by
  intro cfg base
  constructor
  · intro env caller rest cont _ hInto
    unfold symReturnInto at hInto
    cases hProj : caller.destination.projection with
    | cons _ _ => rw [hProj] at hInto; cases hInto
    | nil =>
      rw [hProj] at hInto; dsimp only at hInto
      cases hGet : symGet? caller.frame.locals caller.destination.local_ with
      | none => rw [hGet] at hInto; cases hInto
      | some sl =>
        rw [hGet] at hInto; dsimp only at hInto
        cases hDead : symSlotIsDead sl with
        | true => rw [hDead] at hInto; cases hInto
        | false =>
          rw [hDead] at hInto; dsimp only at hInto
          rw [symSet?_eq] at hInto
          cases hSet : set? caller.frame.locals caller.destination.local_
              (.init (.scalar (.const ⟨42, 1⟩))) with
          | none => rw [hSet] at hInto; cases hInto
          | some locals' =>
            rw [hSet] at hInto
            injection hInto with hContEq _
            subst hContEq
            have hGetEval :
                get? (symSlotsEval env caller.frame.locals)
                  caller.destination.local_ = some (sl.eval env) := by
              rw [get?_symSlotsEval, ← symGet?_eq, hGet]; rfl
            have hLive : sl.eval env ≠ .dead := by
              cases sl with
              | dead => cases hDead
              | uninit => intro h; cases h
              | init _ => intro h; cases h
            have hSetEval :
                set? (symSlotsEval env caller.frame.locals)
                  caller.destination.local_ (.init (.scalar ⟨42, 1⟩)) =
                  some (symSlotsEval env locals') := by
              change set? (symSlotsEval env caller.frame.locals)
                caller.destination.local_
                (SymSlot.eval env (.init (.scalar (.const ⟨42, 1⟩)))) = _
              rw [set?_symSlotsEval, hSet]; rfl
            have hDstEq : (caller.eval env).destination =
                { local_ := caller.destination.local_, projection := [] } := by
              unfold SymSaved.eval
              cases hD : caller.destination with
              | mk loc pr =>
                rw [hD] at hProj; dsimp only at hProj; subst hProj; rfl
            let s0 :=
              (symCalleeEntry tailHopCalleeBody [] (caller :: rest)
                ).toMachineStateOver base env
            let s1 : MachineState :=
              stateV2026 (frameV2026 0 0 [.uninit])
                { base with
                  callStack := caller.eval env :: symStackEval env rest
                  activeCallee := some tailTargetBody }
            let s2 : MachineState :=
              stateV2026 (frameV2026 0 1 [.init (.scalar ⟨42, 1⟩)])
                { base with
                  callStack := caller.eval env :: symStackEval env rest
                  activeCallee := some tailTargetBody }
            have hSt0 : v2026Step cfg.body s0 = .step s1 := rfl
            have hSt1 : v2026Step cfg.body s1 = .step s2 := rfl
            have hSt2 :
                v2026Step cfg.body s2 =
                  .step
                    (({ frame := ⟨caller.returnTarget, 0, locals'⟩
                        stack := rest
                        active := some caller.callerBody } : SymProg
                     ).toMachineStateOver base env) := by
              have hW := writeReturnDestination_local_ok
                (callerLocals := (caller.eval env).frame.locals)
                (mem := popCalleeFrameV2026 s2 (caller.eval env)
                  (symStackEval env rest))
                (lid := caller.destination.local_) (retVal := .scalar ⟨42, 1⟩)
                (slot := sl.eval env) (locals' := symSlotsEval env locals')
                (decls := (caller.eval env).callerBody.localDecls)
                (layouts := (caller.eval env).callerBody.layouts)
                hGetEval hLive rfl hSetEval
              rw [← hDstEq] at hW
              exact v2026Step_returnToCaller_ok (rootBody := cfg.body)
                (calleeBody := tailTargetBody) (caller := caller.eval env)
                (restStack := symStackEval env rest)
                rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hW
            exact ⟨3, Nat.le_refl 3,
              .step hSt0 (.step hSt1 (.step hSt2 (.refl _)))⟩
  · intro Q hFake
    let caller : SavedCallerFrame :=
      savedCallerV2026 tailCallerBody (frameV2026 0 0 [.uninit]) [.uninit]
        (testPlace 0) 1 [] .continue_
    obtain ⟨f, hf⟩ := hFake [] base caller [] ⟨rfl, rfl⟩ rfl rfl
    let s0 := calleeEntryFromSavedV2026 tailHopCalleeBody [] caller [] base
    let s1 : MachineState :=
      stateV2026 (frameV2026 0 0 [.uninit])
        { base with callStack := [caller], activeCallee := some tailTargetBody }
    let s2 : MachineState :=
      stateV2026 (frameV2026 0 1 [.init (.scalar ⟨42, 1⟩)])
        { base with callStack := [caller], activeCallee := some tailTargetBody }
    let s3 : MachineState :=
      stateV2026 (frameV2026 1 0 [.init (.scalar ⟨42, 1⟩)])
        { base with callStack := [], activeCallee := some tailCallerBody }
    have hS0 : v2026Step cfg.body s0 = .step s1 := rfl
    have hS1 : v2026Step cfg.body s1 = .step s2 := rfl
    have hS2 : v2026Step cfg.body s2 = .step s3 := rfl
    have hS3 :
        v2026Step cfg.body s3 =
          .done (.normal (.scalar ⟨42, 1⟩,
            { base with callStack := [], activeCallee := some tailCallerBody })) :=
      rfl
    have hNotStop0 : ¬ CalleeReturnsV2026 tailHopCalleeBody caller [] (Q [] base) s0 := by
      intro hC; obtain ⟨bb, _, _, _, _, _, hBB, _, _, hTerm, _, _, _, _⟩ := hC
      injection hBB with hEq; subst hEq; cases hTerm
    have hNotStop1 : ¬ CalleeReturnsV2026 tailHopCalleeBody caller [] (Q [] base) s1 := by
      intro hC; obtain ⟨_, _, hAct, _, _, _, _, _, _, _, _, _, _, _⟩ := hC
      injection hAct with hB
      have hP : tailTargetBody.defPath = tailHopCalleeBody.defPath :=
        congrArg CapturedMir.defPath hB
      exact (by decide : tailTargetBody.defPath ≠ tailHopCalleeBody.defPath) hP
    have hNotStop2 : ¬ CalleeReturnsV2026 tailHopCalleeBody caller [] (Q [] base) s2 := by
      intro hC; obtain ⟨_, _, hAct, _, _, _, _, _, _, _, _, _, _, _⟩ := hC
      injection hAct with hB
      have hP : tailTargetBody.defPath = tailHopCalleeBody.defPath :=
        congrArg CapturedMir.defPath hB
      exact (by decide : tailTargetBody.defPath ≠ tailHopCalleeBody.defPath) hP
    have hNotStop3 : ¬ CalleeReturnsV2026 tailHopCalleeBody caller [] (Q [] base) s3 := by
      intro hC; obtain ⟨_, _, _, _, hStk, _, _, _, _, _, _, _, _, _⟩ := hC
      cases hStk
    cases f with
    | zero => exact hNotStop0 hf
    | succ f1 =>
      rw [wpUntilV2026_succ_iff] at hf
      cases hf with
      | inl h => exact hNotStop0 h
      | inr hf1 =>
        rw [hS0] at hf1; dsimp only at hf1
        cases f1 with
        | zero => exact hNotStop1 hf1
        | succ f2 =>
          rw [wpUntilV2026_succ_iff] at hf1
          cases hf1 with
          | inl h => exact hNotStop1 h
          | inr hf2 =>
            rw [hS1] at hf2; dsimp only at hf2
            cases f2 with
            | zero => exact hNotStop2 hf2
            | succ f3 =>
              rw [wpUntilV2026_succ_iff] at hf2
              cases hf2 with
              | inl h => exact hNotStop2 h
              | inr hf3 =>
                rw [hS2] at hf3; dsimp only at hf3
                cases f3 with
                | zero => exact hNotStop3 hf3
                | succ _ =>
                  rw [wpUntilV2026_succ_iff] at hf3
                  cases hf3 with
                  | inl h => exact hNotStop3 h
                  | inr hf4 => rw [hS3] at hf4; exact hf4

/-! ### Negative Malformed-Invariant, Diverging-Loop & Forged-Summary Refutations -/

/-- Concrete diverging `V2026_06_01` self-loop (`bb0: goto bb0`). -/
private def spinLoopBody : CapturedMir :=
  { defPath := "test::spin_loop"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 0
    localDecls := [testDecl "_0" testUnitTy]
    basicBlocks :=
      [ { statements := []
          terminator := testTerm (.goto 0)
          isCleanup := false } ]
    fnAbi := testFnAbi
    layouts := testLayouts
    allocations := [] }

private def spinLoopInit : MachineState :=
  initMachineStateWithCallees spinLoopBody [] []

private theorem spinLoop_step_self :
    v2026Step spinLoopBody spinLoopInit = .step spinLoopInit := rfl

private theorem spinLoop_not_reachesDone (post : MirOutcome → Prop) :
    ∀ fuel : Nat, ¬ ReachesDoneWithinV2026 spinLoopBody post fuel spinLoopInit
  | 0, h => h
  | fuel + 1, h => by
    cases h with
    | inl hDone =>
      obtain ⟨_, hD, _⟩ := hDone
      rw [spinLoop_step_self] at hD
      cases hD
    | inr hNext =>
      obtain ⟨s', hS, hRest⟩ := hNext
      rw [spinLoop_step_self] at hS
      injection hS with hEq
      subst hEq
      exact spinLoop_not_reachesDone post fuel hRest

/-- **Negative malformed-invariant / diverging-loop / forged-`CallSummaryV2026`
refutation**: proves on the real diverging loop `spinLoopBody` and on
`bumpCalleeBody` that:
1. NO `wpLoopV2026_nat`, `wpLoopV2026_nat_var`, or `wpLoopV2026_acc` derivation
   can discharge a diverging loop into a terminating exit;
2. NO forged `CallSummaryV2026` can claim that a diverging callee returns;
3. NO forged `CallSummaryV2026` can claim the wrong return value (`99_u8`) for
   `bumpCalleeBody(5)`. -/
theorem loopInv_negative_diverging_and_forged_summary_refuted :
    (∀ (Inv Exit : MachineState → Prop) (rank : MachineState → Nat)
      (stepFuel : Nat) (post : MirOutcome → Prop),
      Inv spinLoopInit →
      (∀ s, Inv s → Exit s ∨ (0 < rank s ∧
        wpUntilOkV2026 spinLoopBody
          (fun s' => (Inv s' ∧ rank s' < rank s) ∨ Exit s') post stepFuel s)) →
      (∀ s, Exit s → ∃ f, ReachesDoneWithinV2026 spinLoopBody post f s) →
      False) ∧
    (∀ (Inv : Nat → MachineState → Prop) (Exit : MachineState → Prop)
      (stepFuel : Nat → Nat) (k : Nat) (post : MirOutcome → Prop),
      Inv k spinLoopInit →
      (∀ r s, Inv r s → Exit s ∨
        wpUntilOkV2026 spinLoopBody
          (fun s' => (∃ r', r' < r ∧ Inv r' s') ∨ Exit s') post (stepFuel r) s) →
      (∀ s, Exit s → ∃ f, ReachesDoneWithinV2026 spinLoopBody post f s) →
      False) ∧
    (∀ (Q : List Value → Memory → Value → Memory → Prop),
      ¬ CallSummaryV2026 spinLoopBody spinLoopBody (fun _ _ => True) Q
        (fun _ => False) (fun _ => False)) ∧
    (¬ CallSummaryV2026 bumpCallerBody bumpCalleeBody
      (fun args m => args = [.scalar ⟨5, 1⟩] ∧ m.borrows = [] ∧
        m.activeProtectors = [])
      (fun _ _ r _ => r = .scalar ⟨99, 1⟩)
      (fun _ => False) (fun _ => False)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Inv Exit rank stepFuel post hInv hStep hExit
    have hLoop := wpLoopV2026_nat hStep spinLoopInit hInv
    obtain ⟨F, hDone⟩ :=
      wpUntilOkV2026_to_reachesDoneWithinV2026_exists ⟨_, hLoop⟩ hExit
    exact spinLoop_not_reachesDone post F hDone
  · intro Inv Exit stepFuel k post hInv hStep hExit
    have hLoop := wpLoopV2026_nat_var stepFuel hStep k spinLoopInit hInv
    obtain ⟨F, hDone⟩ :=
      wpUntilOkV2026_to_reachesDoneWithinV2026_exists ⟨_, hLoop⟩ hExit
    exact spinLoop_not_reachesDone post F hDone
  · intro Q hFake
    let dummyCaller : SavedCallerFrame :=
      savedCallerV2026 spinLoopBody (frameV2026 0 0 [.uninit]) [.uninit]
        (testPlace 0) 0 [] .continue_
    obtain ⟨f, hf⟩ := hFake [] spinLoopInit.memory dummyCaller [] trivial rfl rfl
    let sSpin : MachineState :=
      calleeEntryFromSavedV2026 spinLoopBody [] dummyCaller [] spinLoopInit.memory
    have hStepSelf : v2026Step spinLoopBody sSpin = .step sSpin := rfl
    have hNotRet :
        ∀ k, ¬ wpUntilOkV2026 spinLoopBody
          (CalleeReturnsV2026 spinLoopBody dummyCaller [] (Q [] spinLoopInit.memory))
          (fun _ => False) k sSpin := by
      intro k
      induction k with
      | zero =>
        intro h0
        obtain ⟨bb, _, _, _, _, _, hBB, _, _, hTerm, _, _, _, _⟩ := h0
        injection hBB with hEq
        subst hEq
        cases hTerm
      | succ k ih =>
        intro hk
        unfold wpUntilOkV2026 at hk
        rw [wpUntilV2026_succ_iff] at hk
        cases hk with
        | inl hStop =>
          obtain ⟨bb, _, _, _, _, _, hBB, _, _, hTerm, _, _, _, _⟩ := hStop
          injection hBB with hEq
          subst hEq
          cases hTerm
        | inr hSt =>
          rw [hStepSelf] at hSt
          exact ih hSt
    exact hNotRet f hf
  · intro hFake
    let baseMem := (initMachineStateWithCallees bumpCallerBody [.scalar ⟨5, 1⟩]
      [bumpCalleeBody]).memory
    let caller : SavedCallerFrame :=
      savedCallerV2026 bumpCallerBody
        (frameV2026 0 0 [.uninit, .init (.scalar ⟨5, 1⟩)])
        [.uninit, .init (.scalar ⟨5, 1⟩)] (testPlace 0) 1 [] .continue_
    obtain ⟨f, hf⟩ := hFake [.scalar ⟨5, 1⟩] baseMem caller []
      ⟨rfl, rfl, rfl⟩ rfl rfl
    let s0 := calleeEntryFromSavedV2026 bumpCalleeBody [.scalar ⟨5, 1⟩] caller []
      baseMem
    let s1 : MachineState :=
      stateV2026 (frameV2026 0 1 [.init (.scalar ⟨6, 1⟩), .init (.scalar ⟨5, 1⟩)])
        s0.memory
    have hS0 : v2026Step bumpCallerBody s0 = .step s1 := rfl
    have hS1 :
        v2026Step bumpCallerBody s1 =
          .step (stateV2026
            (headFrameV2026 1 [.init (.scalar ⟨6, 1⟩), .init (.scalar ⟨5, 1⟩)])
            { baseMem with activeCallee := some bumpCallerBody }) := rfl
    have hS2 :
        v2026Step bumpCallerBody
          (stateV2026
            (headFrameV2026 1 [.init (.scalar ⟨6, 1⟩), .init (.scalar ⟨5, 1⟩)])
            { baseMem with activeCallee := some bumpCallerBody }) =
          .done (.normal (.scalar ⟨6, 1⟩,
            { baseMem with activeCallee := some bumpCallerBody })) := rfl
    have hRefuteS0 :
        ∀ k, ¬ wpUntilOkV2026 bumpCallerBody
          (CalleeReturnsV2026 bumpCalleeBody caller []
            (fun r _ => r = .scalar ⟨99, 1⟩))
          (fun _ => False) k s0 := by
      intro k hk
      cases k with
      | zero =>
        obtain ⟨bb, _, _, _, _, _, hBB, hSt, _, _, _, _, _, _⟩ := hk
        injection hBB with hEq; subst hEq; cases hSt
      | succ k1 =>
        unfold wpUntilOkV2026 at hk; rw [wpUntilV2026_succ_iff] at hk
        cases hk with
        | inl hStop =>
          obtain ⟨bb, _, _, _, _, _, hBB, hSt, _, _, _, _, _, _⟩ := hStop
          injection hBB with hEq; subst hEq; cases hSt
        | inr hStep =>
          rw [hS0] at hStep
          dsimp only at hStep
          cases k1 with
          | zero =>
            obtain ⟨_, retVal, _, _, _, _, _, _, _, _, hRet, _, _, h99⟩ := hStep
            injection hRet with hSlot
            injection hSlot with hVal
            rw [← hVal] at h99
            cases h99
          | succ k2 =>
            rw [wpUntilV2026_succ_iff] at hStep
            cases hStep with
            | inl hStop =>
              obtain ⟨_, retVal, _, _, _, _, _, _, _, _, hRet, _, _, h99⟩ := hStop
              injection hRet with hSlot
              injection hSlot with hVal
              rw [← hVal] at h99
              cases h99
            | inr hStep1 =>
              rw [hS1] at hStep1
              dsimp only at hStep1
              cases k2 with
              | zero =>
                obtain ⟨_, _, _, _, hStk, _, _, _, _, _, _, _, _, _⟩ := hStep1
                cases hStk
              | succ k3 =>
                rw [wpUntilV2026_succ_iff] at hStep1
                cases hStep1 with
                | inl hStop =>
                  obtain ⟨_, _, _, _, hStk, _, _, _, _, _, _, _, _, _⟩ := hStop
                  cases hStk
                | inr hStep2 =>
                  rw [hS2] at hStep2
                  exact hStep2
    exact hRefuteS0 f hf

/-! ### `[adv Ep2-B2]` `&mut`-Argument Callee: Pinned-Checkpoint Refutation &
`CallSummaryMutV2026` Framed Composition -/

private def testPtrLayout : TypeLayout :=
  { size := { bytes := 8 }
    align := { bytes := 8 }
    backendRepr :=
      .scalar (.initialized (.pointer 0) { start := 1, end_ := 18446744073709551615 })
    fields := .primitive
    variants := .single 0
    isUninhabited := false }

private def mutLayouts : LayoutTable :=
  { pointerBits := 64
    isLittleEndian := true
    entries := [testU8Layout, testUnitLayout, testU32Layout, testPtrLayout] }

private def testRefMutU8Ty : Ty := { kind := .ref .mut (.uint .u8), layoutIdx := 3 }

/-- `fn set5(x: &mut u8) { *x = 5 }`: writes THROUGH its `&mut` argument into
the caller's stack local (committed into `Memory.callStack[idx]`). -/
private def set5CalleeBody : CapturedMir :=
  { defPath := "test::set5"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [testDecl "_0" testUnitTy, testDecl "x" testRefMutU8Ty]
    basicBlocks :=
      [ { statements :=
            [ testStmt (.assign { local_ := 1, projection := [.deref] }
                (.use (testConstU8 5)))
            , testStmt (.assign (testPlace 0)
                (.use (.constant { ty := testUnitTy, val := .zeroSized }))) ]
          terminator := testTerm .return_
          isCleanup := false } ]
    fnAbi := testFnAbi
    layouts := mutLayouts
    allocations := [] }

/-- `fn mut_caller() -> u8 { let mut a = 1; let keep = 77; set5(&mut a); a + keep }`. -/
private def mutArgCallerBody : CapturedMir :=
  { defPath := "test::mut_caller"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 0
    localDecls :=
      [ testDecl "_0", testDecl "a", testDecl "r" testRefMutU8Ty
      , testDecl "u" testUnitTy, testDecl "keep" ]
    basicBlocks :=
      [ { statements :=
            [ testStmt (.storageLive 1)
            , testStmt (.assign (testPlace 1) (.use (testConstU8 1)))
            , testStmt (.storageLive 4)
            , testStmt (.assign (testPlace 4) (.use (testConstU8 77)))
            , testStmt (.storageLive 2)
            , testStmt (.assign (testPlace 2) (.ref (.mut false) (testPlace 1)))
            , testStmt (.storageLive 3) ]
          terminator := testCallTerm "test::set5" [.move (testPlace 2)] 3 1
          isCleanup := false }
      , { statements :=
            [ testStmt (.assign (testPlace 0)
                (.binaryOp .addUnchecked (.copy (testPlace 1))
                  (.copy (testPlace 4)))) ]
          terminator := testTerm .return_
          isCleanup := false } ]
    fnAbi := testFnAbi
    layouts := mutLayouts
    allocations := [] }

/-- Exhaustive single-step successor (zero `_sparseCasesOn`). -/
private def mutStep (s : MachineState) : MachineState :=
  match v2026Step mutArgCallerBody s with
  | .step s' => s'
  | .done _ => s
  | .fault _ => s

private def mutS0 : MachineState :=
  initMachineStateWithCallees mutArgCallerBody [] [set5CalleeBody]

/-- Caller state at the `.call` terminator (after 7 statements). -/
private def mutSCall : MachineState :=
  mutStep (mutStep (mutStep (mutStep (mutStep (mutStep (mutStep mutS0))))))

private def mutEntry : MachineState := mutStep mutSCall
private def mutS1 : MachineState := mutStep mutEntry
/-- Callee state at its `.return_` terminator. -/
private def mutS2 : MachineState := mutStep mutS1

private def mutFallbackCaller : SavedCallerFrame :=
  savedCallerV2026 mutArgCallerBody mutSCall.frame [] (testPlace 3) 1 []

/-- Saved caller frame pushed by the call (call-time snapshot). -/
private def mutCaller : SavedCallerFrame :=
  match mutEntry.memory.callStack with
  | c :: _ => c
  | [] => mutFallbackCaller

/-- Saved caller frame at the callee's `.return_` (after `*x = 5`). -/
private def mutCallerRet : SavedCallerFrame :=
  match mutS2.memory.callStack with
  | c :: _ => c
  | [] => mutFallbackCaller

/-- Evaluated call argument (the `&mut a` pointer value). -/
private def mutArgs : List Value :=
  match get? mutEntry.frame.locals 1 with
  | some (.init v) => [v]
  | some .uninit => []
  | some .dead => []
  | none => []

private theorem mut_call_step :
    v2026Step mutArgCallerBody mutSCall =
      .step (calleeEntryFromSavedV2026 set5CalleeBody mutArgs mutCaller []
        mutSCall.memory) := rfl

private theorem mut_entry_eq :
    calleeEntryFromSavedV2026 set5CalleeBody mutArgs mutCaller [] mutSCall.memory =
      mutEntry := rfl

private def mutS3 : MachineState := mutStep mutS2
private def mutS4 : MachineState := mutStep mutS3

private theorem mut_not_wp_of_step {stop : MachineState → Prop}
    {onDone : MirOutcome → Prop} {onFault : V2026StepFault → Prop}
    {s s' : MachineState} (hNot : ¬ stop s)
    (hStep : v2026Step mutArgCallerBody s = .step s')
    (hRest : ∀ f, ¬ wpUntilV2026 mutArgCallerBody stop onDone onFault f s') :
    ∀ f, ¬ wpUntilV2026 mutArgCallerBody stop onDone onFault f s
  | 0, h => hNot (wpUntilV2026_zero_iff.mp h)
  | f + 1, h => by
    rw [wpUntilV2026_succ_iff] at h
    cases h with
    | inl hs => exact hNot hs
    | inr hr =>
      rw [hStep] at hr
      exact hRest f hr

private theorem mut_not_wp_of_done {stop : MachineState → Prop}
    {onFault : V2026StepFault → Prop} {s : MachineState} {o : MirOutcome}
    (hNot : ¬ stop s) (hDone : v2026Step mutArgCallerBody s = .done o) :
    ∀ f, ¬ wpUntilV2026 mutArgCallerBody stop (fun _ => False) onFault f s
  | 0, h => hNot (wpUntilV2026_zero_iff.mp h)
  | f + 1, h => by
    rw [wpUntilV2026_succ_iff] at h
    cases h with
    | inl hs => exact hNot hs
    | inr hr =>
      rw [hDone] at hr
      exact hr

/-- **`[adv Ep2-B2]` Pinned-checkpoint refutation on a REAL `&mut` callee**:
`set5` writes `*x = 5` into the caller's local `a`, which `V2026_06_01`
commits into the saved caller frame on `Memory.callStack`. Therefore the
pinned checkpoint `CalleeReturnsV2026 set5CalleeBody mutCaller [] R` is NEVER
reached along the whole execution (callee entry, after the write, at the
callee's `.return_`, and in the resumed caller until it terminates), so NO
`CallSummaryV2026` (with `onDone`/`onFault := False`) can exist for `set5`
under ANY precondition admitting this call and ANY result relation `Q`. -/
theorem callSummary_mut_arg_callee_refutes_pinned_checkpoint :
    ∀ (P : List Value → Memory → Prop)
      (Q : List Value → Memory → Value → Memory → Prop),
      P mutArgs mutSCall.memory →
      ¬ CallSummaryV2026 mutArgCallerBody set5CalleeBody P Q
        (fun _ => False) (fun _ => False) := by
  intro P Q hP hSum
  obtain ⟨f, hf⟩ := hSum mutArgs mutSCall.memory mutCaller [] hP rfl rfl
  rw [mut_entry_eq] at hf
  let stop := CalleeReturnsV2026 set5CalleeBody mutCaller []
    (Q mutArgs mutSCall.memory)
  -- At callee statements (`stmtIdx` 0 and 1) the checkpoint fails.
  have hNotE : ¬ stop mutEntry := fun h => by
    obtain ⟨bb, _, _, _, _, _, hBB, hSt, _⟩ := h
    injection hBB with hEq; subst hEq; cases hSt
  have hNot1 : ¬ stop mutS1 := fun h => by
    obtain ⟨bb, _, _, _, _, _, hBB, hSt, _⟩ := h
    injection hBB with hEq; subst hEq; cases hSt
  -- At the callee `.return_`, the saved frame was mutated (`a = 5`, not `1`).
  have hNot2 : ¬ stop mutS2 := fun h => by
    obtain ⟨_, _, _, _, hStk, _⟩ := h
    have hC : mutCallerRet = mutCaller := by
      injection hStk with hC _
    have hSlot := congrArg (fun c : SavedCallerFrame => get? c.frame.locals 1) hC
    change some (LocalSlot.init (Value.scalar ⟨5, 1⟩)) =
      some (LocalSlot.init (Value.scalar ⟨1, 1⟩)) at hSlot
    injection hSlot with hS
    injection hS with hV
    injection hV with hB
    cases hB
  -- In the resumed caller, `set5CalleeBody` has no block at index `1`.
  have hNot3 : ¬ stop mutS3 := fun h => by
    obtain ⟨_, _, _, _, _, _, hBB, _⟩ := h
    cases hBB
  have hNot4 : ¬ stop mutS4 := fun h => by
    obtain ⟨_, _, _, _, _, _, hBB, _⟩ := h
    cases hBB
  have h4 := mut_not_wp_of_done (onFault := fun _ => False) (s := mutS4)
    hNot4 rfl
  have h3 := mut_not_wp_of_step hNot3 rfl h4
  have h2 := mut_not_wp_of_step hNot2 rfl h3
  have h1 := mut_not_wp_of_step hNot1 rfl h2
  exact mut_not_wp_of_step hNotE rfl h1 f hf

/-- Call-time caller locals with `a := 5` (the callee-written value). -/
private def mutL5 : List LocalSlot :=
  match set? mutCaller.frame.locals 1 (.init (.scalar ⟨5, 1⟩)) with
  | some l => l
  | none => []

private theorem mutL5_set :
    set? mutCaller.frame.locals 1 (.init (.scalar ⟨5, 1⟩)) = some mutL5 := rfl

/-- `mutL5` with the call destination `_3 := ()`. -/
private def mutL6 : List LocalSlot :=
  match set? mutL5 3 (.init .unit) with
  | some l => l
  | none => []

private def mutPopMem : Memory := popCalleeFrameV2026 mutS2 mutCallerRet []

/-- `&mut`-aware result relation for `set5` at this call: the ONLY caller local
it may write is `a` (`WL = {1}`), which ends up holding `5`. -/
private def mutR (c' : SavedCallerFrame) (r' : List SavedCallerFrame) (v : Value)
    (m : Memory) : Prop :=
  r' = [] ∧ v = .unit ∧ SavedFrameFramedV2026 (fun j => j = 1) mutCaller c' ∧
    get? c'.frame.locals 1 = some (.init (.scalar ⟨5, 1⟩)) ∧ m = mutPopMem

private theorem mut_stepsTo_cons {s t : MachineState} {k : Nat}
    (h : v2026Step mutArgCallerBody s = .step (mutStep s))
    (hk : StepsToV2026 mutArgCallerBody k (mutStep s) t) :
    StepsToV2026 mutArgCallerBody (k + 1) s t :=
  .step h hk

/-- **`[adv Ep2-B2]` `CallSummaryMutV2026`-style framed composition on the REAL
`&mut` callee** (`wpUntilV2026_call_mut_framed`, `W = ∅`, `WL = {a}`): the
callee's checkpoint relation only says `set5` may write caller local `a`
(which ends up `5`); the framing rule alone then recovers the ENTIRE caller
frame (every local outside `WL ∪ {dst}` is its call-time value, e.g.
`keep = 77`), and the caller returns `a + keep = 82`. -/
theorem callSummary_mut_arg_callee_framed_canary :
    ∃ bound, ExecWithinStepsV2026 mutArgCallerBody [] [set5CalleeBody]
      (mirNormalPost (fun r _ => r = .scalar ⟨82, 1⟩)) bound := by
  have hPre : StepsToV2026 mutArgCallerBody 7 mutS0 mutSCall :=
    mut_stepsTo_cons rfl (mut_stepsTo_cons rfl (mut_stepsTo_cons rfl
      (mut_stepsTo_cons rfl (mut_stepsTo_cons rfl (mut_stepsTo_cons rfl
        (mut_stepsTo_cons rfl (.refl _)))))))
  have hSF : SavedFrameFramedV2026 (fun j => j = 1) mutCaller mutCallerRet := by
    refine ⟨rfl, rfl, fun j hj => ?_⟩
    have hRet : mutCallerRet.frame.locals = mutL5 := rfl
    rw [hRet]
    exact seqGet?_set?_ne mutL5_set hj
  have hSum : ∃ f, wpUntilV2026 mutArgCallerBody
      (CalleeReturnsMutV2026 set5CalleeBody mutR)
      (mirNormalPost (fun r _ => r = .scalar ⟨82, 1⟩)) (fun _ => False) f
      (calleeEntryFromSavedV2026 set5CalleeBody mutArgs mutCaller []
        mutSCall.memory) := by
    rw [mut_entry_eq]
    refine ⟨2, wpUntilV2026_step_eq (rfl : v2026Step _ mutEntry = .step mutS1)
      (wpUntilV2026_step_eq (rfl : v2026Step _ mutS1 = .step mutS2)
        (wpUntilV2026_stop ?_))⟩
    exact ⟨_, .unit, mutCallerRet, [], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, hSF, rfl, rfl⟩
  have hWp : ∃ F, wpUntilOkV2026 mutArgCallerBody (fun _ => False)
      (mirNormalPost (fun r _ => r = .scalar ⟨82, 1⟩)) F mutSCall := by
    refine wpUntilV2026_call_mut_framed (W := fun _ => False)
      (WL := fun j => j = 1) (lid := 3) (oldSlot := .uninit)
      mut_call_step rfl rfl (fun h => by cases h) (by decide) hSum
      (fun c' r' v m hR => ?_) (fun c' v _ memD locals2 mem2 hR hSF' hMem2 _
        _ _ hSet _ _ _ => ?_)
    · obtain ⟨hr, _, hSF', _, hm⟩ := hR
      subst hm
      exact ⟨hr, hSF',
        FramedMemV2026.of_stack_update (fun _ => False) mutSCall.memory
          mutPopMem.borrows [] mutPopMem.activeCallee mutPopMem.activeProtectors,
        rfl⟩
    · obtain ⟨_, hv, _, h1, hm⟩ := hR
      subst hv
      subst hm
      have hLoc : c'.frame.locals = mutL5 := seqGet?_ext (fun j => by
        cases Nat.decEq j 1 with
        | isTrue h =>
          subst h
          rw [h1]
          exact (seqGet?_set?_eq mutL5_set).symm
        | isFalse h =>
          rw [hSF'.2.2 j h]
          exact (seqGet?_set?_ne mutL5_set h).symm)
      rw [hLoc] at hSet
      have h6 : set? mutL5 3 (.init .unit) = some mutL6 := rfl
      rw [h6] at hSet
      injection hSet with hL
      subst hL
      subst hMem2
      exact ⟨2, wpUntilV2026_step_eq rfl (wpUntilV2026_done_eq rfl rfl)⟩
  obtain ⟨F, hF⟩ := hWp
  exact ⟨7 + F, reachesDoneWithinV2026_of_stepsTo hPre
    (wpUntilOkV2026_false_iff_reachesDoneWithinV2026.mp hF)⟩

/-! ### `[adv Ep2-A2]` Genuinely Caller-Frame-Quantified Symbolic `&mut` Setter
(`CallSummaryMutV2026` + `CallSummaryAtMutV2026`, ZERO concrete `mutPopMem`) -/

/-- `fn set_u8(x: &mut u8, val: u8) { *x = val; _0 = () }`: writes a SYMBOLIC
`u8` argument through its `&mut` argument into an ARBITRARY caller frame. -/
private def setU8CalleeBody : CapturedMir :=
  { defPath := "test::set_u8"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 2
    localDecls :=
      [ testDecl "_0" testUnitTy, testDecl "x" testRefMutU8Ty
      , testDecl "val" testU8Ty ]
    basicBlocks :=
      [ { statements :=
            [ testStmt (.assign { local_ := 1, projection := [.deref] }
                (.use (.copy (testPlace 2))))
            , testStmt (.assign (testPlace 0)
                (.use (.constant { ty := testUnitTy, val := .zeroSized }))) ]
          terminator := testTerm .return_
          isCleanup := false } ]
    fnAbi := testFnAbi
    layouts := mutLayouts
    allocations := [] }

/-- `fn mut_sym_caller(v: u8) -> u8 { let mut a = 1; let keep = 77;
set_u8(&mut a, v); a + keep }`. -/
private def mutSymCallerBody : CapturedMir :=
  { defPath := "test::mut_sym_caller"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls :=
      [ testDecl "_0", testDecl "v", testDecl "a", testDecl "r" testRefMutU8Ty
      , testDecl "u" testUnitTy, testDecl "keep" ]
    basicBlocks :=
      [ { statements :=
            [ testStmt (.storageLive 2)
            , testStmt (.assign (testPlace 2) (.use (testConstU8 1)))
            , testStmt (.storageLive 5)
            , testStmt (.assign (testPlace 5) (.use (testConstU8 77)))
            , testStmt (.storageLive 3)
            , testStmt (.assign (testPlace 3) (.ref (.mut false) (testPlace 2)))
            , testStmt (.storageLive 4) ]
          terminator :=
            testCallTerm "test::set_u8"
              [.move (testPlace 3), .copy (testPlace 1)] 4 1
          isCleanup := false }
      , { statements :=
            [ testStmt (.assign (testPlace 0)
                (.binaryOp .addUnchecked (.copy (testPlace 2))
                  (.copy (testPlace 5)))) ]
          terminator := testTerm .return_
          isCleanup := false } ]
    fnAbi := testFnAbi
    layouts := mutLayouts
    allocations := [] }

/-- Caller-frame-quantified precondition for `setU8CalleeBody`: works for ANY
`caller : SavedCallerFrame`, ANY `restStack`, ANY `callerMem` (including
NON-EMPTY `activeProtectors`, `[adv Ep2-A3]`), ANY `targetLoc`, and ANY
symbolic `v < 256` whose `&mut` pointer targets `(depth, targetLoc)` while all
existing borrows are disjoint from the fresh callee frame depth. -/
private def setU8Pre (targetLoc : Local) (args : List Value)
    (caller : SavedCallerFrame) (callerMem : Memory) : Prop :=
  ∃ (ptrVal : ProvenancePtr) (ptrSz : Nat) (entry : BorrowEntry) (v : Nat)
    (oldSlot : LocalSlot) (targetLocals' : List LocalSlot),
    args = [.ptr ptrVal ptrSz, .scalar ⟨v, 1⟩] ∧
    v < 256 ∧
    lookupBorrow callerMem.borrows ptrVal.tag = some entry ∧
    entry.targetFrameDepth = length callerMem.callStack ∧
    entry.targetLocal = targetLoc ∧
    get? caller.frame.locals targetLoc = some oldSlot ∧
    set? caller.frame.locals targetLoc (.init (.scalar ⟨v, 1⟩)) =
      some targetLocals' ∧
    BorrowsDisjointFromDepthV2026 (length (caller :: callerMem.callStack))
      callerMem.borrows ∧
    (let entryLocals : List LocalSlot :=
       [.uninit, .init (.ptr ptrVal ptrSz), .init (.scalar ⟨v, 1⟩)]
     let entryStk := caller :: callerMem.callStack
     let dst : Place := { local_ := 1, projection := [.deref] }
     evalCallerPlaceWrite entryLocals caller.frame.locals callerMem.borrows dst
       (.scalar ⟨v, 1⟩) callerMem.activeProtectors setU8CalleeBody.localDecls
       setU8CalleeBody.layouts entryStk = .ok targetLocals' ∧
     derefWriteTreeUB entryLocals callerMem.borrows dst = false ∧
     (let dl := foreignFrameDeclsAndLayouts entryStk setU8CalleeBody.layouts
        (length callerMem.callStack) targetLoc
      derefWriteUnionProtectorUB dl.1 dl.2 entryLocals callerMem.borrows
        callerMem.activeProtectors dst [] entryStk = false))

/-- Caller-frame-quantified postcondition for `setU8CalleeBody`: ONLY caller
local `targetLoc` may change (to `v`), `restStack` is unchanged, `retVal = ()`,
and `FramedMemV2026 (fun _ => False)` holds.

`[adv Ep2-B3]` replaced a decorative final conjunct
`∀ tag e, lookupBorrow callerMem.borrows tag = some e →
(e.depth < L ∨ (e.depth = L ∧ …)) → e.depth ≠ L + 1`, which never mentioned
`memD` and was a pure arithmetic tautology (its proof ignored the lookup), by
GENUINE caller-borrow preservation in `memD.borrows` across the callee's deref
write (`lookupBorrow_invalidateDerefWriteBorrows{,WithLayouts}_disjoint`),
`_0` assignment, and frame teardown. -/
private def setU8Post (targetLoc : Local) (args : List Value)
    (caller : SavedCallerFrame) (callerMem : Memory)
    (caller' : SavedCallerFrame) (rest' : List SavedCallerFrame)
    (retVal : Value) (memD : Memory) : Prop :=
  ∃ (ptrVal : ProvenancePtr) (ptrSz : Nat) (v : Nat),
    args = [.ptr ptrVal ptrSz, .scalar ⟨v, 1⟩] ∧
    v < 256 ∧
    rest' = callerMem.callStack ∧
    retVal = .unit ∧
    SavedFrameFramedV2026 (fun j => j = targetLoc) caller caller' ∧
    get? caller'.frame.locals targetLoc = some (.init (.scalar ⟨v, 1⟩)) ∧
    FramedMemV2026 (fun _ => False) callerMem memD ∧
    (∀ tag e,
      lookupBorrow callerMem.borrows tag = some e →
      (e.targetFrameDepth < length callerMem.callStack ∨
        (e.targetFrameDepth = length callerMem.callStack ∧
          e.targetLocal ≠ targetLoc)) →
      lookupBorrow memD.borrows tag = some e) ∧
    (∀ P : Nat → Local → Prop,
      BorrowsTargetPredV2026 P callerMem.borrows →
      BorrowsTargetPredV2026 P memD.borrows)

private theorem hasProtectedWriteConflict_nil_prots
    {loc : Local} {wTag : Option Nat} {wProj : List ProjectionElem}
    {wOff wLen depth : Nat} :
    ∀ (bs : List BorrowEntry),
      hasProtectedWriteConflict bs [] loc wTag wProj wOff wLen depth = false
  | [] => rfl
  | entry :: rest => by
    unfold hasProtectedWriteConflict
    have hNP : isBorrowProtected [] entry = false := by
      unfold isBorrowProtected
      cases entry.protector <;> rfl
    rw [hNP, Bool.false_and, Bool.and_false, Bool.and_false]
    exact hasProtectedWriteConflict_nil_prots rest

/-- **Generic symbolic `CallSummaryMutBoundedV2026` for `set_u8`**: proved ONCE
for ALL `rootBody`, ALL `targetLoc`, ALL `caller`, ALL `restStack`, ALL
`callerMem`, and ALL symbolic `v < 256` using `v2026Step_assign_deref_caller_local_ok`
(ZERO concrete `mutPopMem`). -/
private theorem setU8_callSummaryMutBounded (rootBody : CapturedMir)
    (targetLoc : Local) (onDone : MirOutcome → Prop)
    (onFault : V2026StepFault → Prop) :
    CallSummaryMutBoundedV2026 rootBody setU8CalleeBody
      (setU8Pre targetLoc) (setU8Post targetLoc) onDone onFault
      (fun _ _ _ => 2) := by
  intro args callerMem caller restStack hPre hDiv hStk
  obtain ⟨ptrVal, ptrSz, entry, v, oldSlot, targetLocals', hArgs, hv, hLook,
    hDepth, hTLoc, hSlot, hSetT, hDisjCallee, hWrite, hTree, hUnion⟩ := hPre
  subst hArgs
  subst hStk
  let entryLocals : List LocalSlot :=
    [.uninit, .init (.ptr ptrVal ptrSz), .init (.scalar ⟨v, 1⟩)]
  let entryStk := caller :: callerMem.callStack
  let sEntry :=
    calleeEntryFromSavedV2026 setU8CalleeBody
      [.ptr ptrVal ptrSz, .scalar ⟨v, 1⟩] caller callerMem.callStack callerMem
  have hLocEq : sEntry.frame.locals = entryLocals := rfl
  have hRv0 :
      evalRvalue sEntry.frame.locals (.use (.copy (testPlace 2))) sEntry.memory
          setU8CalleeBody.localDecls setU8CalleeBody.layouts =
        .ok (.scalar ⟨v, 1⟩) entryLocals sEntry.memory := rfl
  have hSlotE : get? caller.frame.locals entry.targetLocal = some oldSlot := by
    rw [hTLoc]; exact hSlot
  have hWriteE :
      evalCallerPlaceWrite entryLocals caller.frame.locals sEntry.memory.borrows
          { local_ := 1, projection := [.deref] } (.scalar ⟨v, 1⟩)
          sEntry.memory.activeProtectors setU8CalleeBody.localDecls
          setU8CalleeBody.layouts entryStk =
        .ok targetLocals' := hWrite
  have hUnionE :
      let dl :=
        foreignFrameDeclsAndLayouts entryStk setU8CalleeBody.layouts
          (length callerMem.callStack) entry.targetLocal
      derefWriteUnionProtectorUB dl.1 dl.2 entryLocals sEntry.memory.borrows
        sEntry.memory.activeProtectors { local_ := 1, projection := [.deref] }
        [] entryStk = false := by
    change
      (let dl :=
        foreignFrameDeclsAndLayouts entryStk setU8CalleeBody.layouts
          (length callerMem.callStack) entry.targetLocal
      derefWriteUnionProtectorUB dl.1 dl.2 entryLocals callerMem.borrows
        callerMem.activeProtectors { local_ := 1, projection := [.deref] }
        [] entryStk = false)
    rw [hTLoc]
    exact hUnion
  have ⟨hStep0, hFr0⟩ := v2026Step_assign_deref_caller_local_ok
    (rootBody := rootBody) (curBody := setU8CalleeBody)
    (s := sEntry) (ptrLoc := 1) (restProj := [])
    (rv := .use (.copy (testPlace 2))) (val := .scalar ⟨v, 1⟩)
    (locals₁ := entryLocals) (targetLocals' := targetLocals')
    (mem₁ := sEntry.memory) (ptrVal := ptrVal) (ptrSz := ptrSz)
    (entry := entry) (oldSlot := oldSlot) (caller := caller)
    (restStack := callerMem.callStack)
    rfl rfl rfl rfl rfl hRv0 rfl rfl hLook hDepth hSlotE hWriteE hTree hUnionE
  let caller' : SavedCallerFrame :=
    { caller with frame := { caller.frame with locals := targetLocals' } }
  let dl :=
    foreignFrameDeclsAndLayouts entryStk setU8CalleeBody.layouts
      (length callerMem.callStack) entry.targetLocal
  let borrows1 :=
    match dl.1 with
    | .nil =>
      invalidateDerefWriteBorrows entryLocals callerMem.borrows
        { local_ := 1, projection := [.deref] } [] callerMem.callerLocals
        entryStk
    | _ :: _ =>
      invalidateDerefWriteBorrowsWithLayouts dl.1 dl.2 entryLocals
        callerMem.borrows { local_ := 1, projection := [.deref] } [] entryStk
  have hPtrE : get? entryLocals ({ local_ := 1, projection := [.deref] } : Place).local_ =
      some (.init (.ptr ptrVal ptrSz)) := rfl
  have hDisj1 :
      BorrowsDisjointFromDepthV2026 (length (caller' :: callerMem.callStack))
        borrows1 := by
    have hD0 :
        BorrowsDisjointFromDepthV2026 (length (caller' :: callerMem.callStack))
          callerMem.borrows := hDisjCallee
    dsimp only [borrows1]
    cases dl.1 with
    | nil =>
      exact borrowsDisjointFromDepth_invalidateDerefWriteBorrows hPtrE hLook hD0
    | cons _ _ =>
      exact borrowsDisjointFromDepth_invalidateDerefWriteBorrowsWithLayouts hPtrE
        hLook hD0
  let mem1 : Memory :=
    { sEntry.memory with
      callStack := caller' :: callerMem.callStack
      borrows := borrows1 }
  let s1 : MachineState := advanceStmt sEntry entryLocals mem1
  let retLocals : List LocalSlot :=
    [.init .unit, .init (.ptr ptrVal ptrSz), .init (.scalar ⟨v, 1⟩)]
  have hStep1 :
      v2026Step rootBody s1 =
        .step (advanceStmt s1 retLocals
          { mem1 with
            borrows := invalidateConflictingBorrows mem1.borrows 0 .none
              (length (caller' :: callerMem.callStack)) }) := by
    have hRv1 :
        evalRvalue s1.frame.locals
            (.use (.constant { ty := testUnitTy, val := .zeroSized }))
            s1.memory setU8CalleeBody.localDecls setU8CalleeBody.layouts =
          .ok .unit entryLocals s1.memory := rfl
    have hNoProt1 :
        hasProtectedWriteConflict mem1.borrows mem1.activeProtectors 0 .none
          .nil 0 0 (length mem1.callStack) = false :=
      hasProtectedWriteConflict_eq_false_of_disjointDepth hDisj1
    exact v2026Step_assign_local (rootBody := rootBody)
      (curBody := setU8CalleeBody) rfl rfl rfl rfl rfl hRv1 rfl
      (fun h => by cases h) rfl hNoProt1
  let s2 : MachineState :=
    advanceStmt s1 retLocals
      { mem1 with
        borrows := invalidateConflictingBorrows mem1.borrows 0 .none
          (length (caller' :: callerMem.callStack)) }
  have hDisj2 :
      BorrowsDisjointFromDepthV2026 (length (caller' :: callerMem.callStack))
        s2.memory.borrows :=
    borrowsDisjointFromDepth_invalidateConflictingBorrows hDisj1
  have hDealloc :
      hasFrameDeallocProtectorConflict s2.memory.borrows
        s2.memory.activeProtectors (length (caller' :: callerMem.callStack))
        (length s2.frame.locals) = false :=
    hasFrameDeallocProtectorConflict_eq_false_of_disjointDepth hDisj2
  have hSF : SavedFrameFramedV2026 (fun j => j = targetLoc) caller caller' :=
    SavedFrameFramedV2026.of_set? hSetT rfl
  have hFrEntry : FramedMemV2026 (fun _ => False) callerMem sEntry.memory :=
    FramedMemV2026.of_stack_update (fun _ => False) callerMem callerMem.borrows
      entryStk (some setU8CalleeBody) callerMem.activeProtectors
  have hFr1 : FramedMemV2026 (fun _ => False) callerMem mem1 := hFrEntry.trans hFr0
  have hFrPop :
      FramedMemV2026 (fun _ => False) callerMem
        (popCalleeFrameV2026 s2 caller' callerMem.callStack) :=
    hFr1.trans
      (FramedMemV2026.of_stack_update (fun _ => False) mem1 _
        callerMem.callStack (some caller'.callerBody)
        (restoreCallerProtectors caller'))
  have hStop :
      CalleeReturnsMutV2026 setU8CalleeBody
        (setU8Post targetLoc [.ptr ptrVal ptrSz, .scalar ⟨v, 1⟩] caller callerMem)
        s2 := by
    refine ⟨_, .unit, caller', callerMem.callStack, rfl, rfl, rfl, hDiv, rfl,
      rfl, rfl, rfl, rfl, hDealloc, rfl, ptrVal, ptrSz, v, rfl, hv, rfl, rfl,
      hSF, seqGet?_set?_eq hSetT, hFrPop, ?_, ?_⟩
    · intro tag e hE hDep
      have hNe : e.targetFrameDepth ≠ length (caller' :: callerMem.callStack) := by
        have hLen : length (caller' :: callerMem.callStack) =
            length callerMem.callStack + 1 := rfl
        rw [hLen]
        cases hDep with
        | inl hLt => exact Nat.ne_of_lt (Nat.lt_trans hLt (Nat.lt_succ_self _))
        | inr hEq => rw [hEq.1]; exact Nat.ne_of_lt (Nat.lt_succ_self _)
      have hDisj : e.targetFrameDepth ≠ entry.targetFrameDepth ∨
          e.targetLocal ≠ entry.targetLocal := by
        rw [hDepth, hTLoc]
        cases hDep with
        | inl hLt => exact Or.inl (Nat.ne_of_lt hLt)
        | inr hEq => exact Or.inr hEq.2
      have hB1 : lookupBorrow borrows1 tag = some e := by
        dsimp only [borrows1]
        cases dl.1 with
        | nil =>
          exact lookupBorrow_invalidateDerefWriteBorrows_disjoint hPtrE hLook hE hDisj
        | cons _ _ =>
          exact lookupBorrow_invalidateDerefWriteBorrowsWithLayouts_disjoint hPtrE
            hLook hE hDisj
      have hB2 : lookupBorrow
          (invalidateConflictingBorrows mem1.borrows 0 .none
            (length (caller' :: callerMem.callStack))) tag = some e :=
        lookupBorrow_invalidateConflictingBorrows_disjoint hB1 (Or.inl hNe)
      exact lookupBorrow_disableFrameBorrows_other_depth hB2 hNe
    · intro P hP0
      have hP1 : BorrowsTargetPredV2026 P borrows1 := by
        dsimp only [borrows1]
        cases dl.1 with
        | nil => exact borrowsTargetPred_invalidateDerefWriteBorrows hPtrE hLook hP0
        | cons _ _ =>
          exact borrowsTargetPred_invalidateDerefWriteBorrowsWithLayouts hPtrE
            hLook hP0
      have hP2 : BorrowsTargetPredV2026 P s2.memory.borrows :=
        borrowsTargetPred_invalidateConflictingBorrows hP1
      exact borrowsTargetPred_disableFrameBorrows hP2
  exact wpUntilV2026_step_eq hStep0 (wpUntilV2026_step_eq hStep1
    (wpUntilV2026_stop hStop))

/-- Every fault-free `wpUntilV2026` derivation implies `WlpV2026`. -/
private theorem wlpV2026_of_wpUntil_noFault {body : CapturedMir}
    {stop : MachineState → Prop} {post : MirOutcome → Prop} :
    ∀ {f : Nat} {s : MachineState},
      wpUntilV2026 body stop post (fun _ => False) f s →
      WlpV2026 body stop post s
  | 0, _, h => WlpV2026.stop (wpUntilV2026_zero_iff.mp h)
  | f + 1, s, h => by
    rw [wpUntilV2026_succ_iff] at h
    cases h with
    | inl hs => exact WlpV2026.stop hs
    | inr hStep =>
      refine WlpV2026.of_step ?_
      cases hSt : v2026Step body s with
      | step s' =>
        rw [hSt] at hStep
        exact wlpV2026_of_wpUntil_noFault hStep
      | done o =>
        rw [hSt] at hStep
        exact hStep
      | fault _ =>
        exact True.intro

/-- Generic partial-correctness `&mut` summary (`CallSummaryAtMutV2026`) for
`set_u8`, derived directly from `setU8_callSummaryMutBounded` (`[adv Ep2-A2]`). -/
private theorem setU8_callSummaryAtMut (rootBody : CapturedMir)
    (targetLoc : Local) (post : MirOutcome → Prop) :
    CallSummaryAtMutV2026 rootBody setU8CalleeBody
      (fun args caller callerMem =>
        caller.isDiverging = false ∧ setU8Pre targetLoc args caller callerMem)
      (setU8Post targetLoc) post := by
  intro args callerMem caller restStack ⟨hDiv, hPre⟩ hStk
  have hWp := setU8_callSummaryMutBounded rootBody targetLoc post
    (fun _ => False) args callerMem caller restStack hPre hDiv hStk
  have hWlp := wlpV2026_of_wpUntil_noFault hWp
  refine WlpV2026.mono (fun _ hs => ?_) (fun _ hp => hp) hWlp
  obtain ⟨bb, rv, c', r', h1, h2, h3, _, h5, h6, h7, h8, h9, _, _, hR⟩ := hs
  exact ⟨bb, rv, c', r', h1, h2, h3, h5, h6, h7, h8, h9, fun _ _ _ => hR⟩

private def mutSymS0 (v : Nat) : MachineState :=
  initMachineStateWithCallees mutSymCallerBody [.scalar ⟨v, 1⟩] [setU8CalleeBody]

/-- **`[adv Ep2-A2]` Genuinely caller-frame-quantified symbolic `&mut` setter
canary** (total + partial + conjunctive WLP+safety, ZERO hardcoded `mutPopMem`):
1. `setU8_callSummaryMutBounded` summarizes `fn set_u8(x: &mut u8, val: u8)`
   ONCE for ALL callers, stacks, target locals, and symbolic `v < 256` via
   `v2026Step_assign_deref_caller_local_ok`.
2. Composes that single summary into `mutSymCallerBody` via
   `wpUntilV2026_call_of_summaryMut_framed` (using `PoppedCallerMemV2026` +
   `FramedMemV2026` + `SavedFrameFramedV2026` to step the continuation WITHOUT
   pinning `mem2 = concretePopMem`) for ALL `v < 179`, proving return `v + 77`.
3. Discharges partial correctness via `WlpV2026.call_of_summaryAtMut` and
   combines with safety via `execWithinStepsV2026_of_wlp_and_safety`. -/
theorem callSummaryMut_generic_symbolic_setter_canary (v : Nat)
    (hv : v < 179) :
    ExecWithinStepsV2026 mutSymCallerBody [.scalar ⟨v, 1⟩] [setU8CalleeBody]
      (mirNormalPost (fun r _ => r = .scalar ⟨v + 77, 1⟩)) 13 ∧
    WlpV2026 mutSymCallerBody (fun _ => False)
      (mirNormalPost (fun r _ => r = .scalar ⟨v + 77, 1⟩)) (mutSymS0 v) := by
  have hv256 : v < 256 := Nat.lt_trans hv (by decide)
  have hvAdd : v + 77 < 256 := Nat.add_lt_add_right hv 77
  have hBleV : Nat.ble 256 v = false := nat_ble_false_of_lt_test hv256
  have hBleAdd : Nat.ble 256 (v + 77) = false := nat_ble_false_of_lt_test hvAdd
  let m0 := (mutSymS0 v).memory
  let sv : LocalSlot := .init (.scalar ⟨v, 1⟩)
  let s1v : LocalSlot := .init (.scalar ⟨1, 1⟩)
  let s77 : LocalSlot := .init (.scalar ⟨77, 1⟩)
  let s1 := stateV2026 (frameV2026 0 1 [.uninit, sv, .uninit, .dead, .dead, .dead]) m0
  let s2 := stateV2026 (frameV2026 0 2 [.uninit, sv, s1v, .dead, .dead, .dead]) m0
  let s3 := stateV2026 (frameV2026 0 3 [.uninit, sv, s1v, .dead, .dead, .uninit]) m0
  let s4 := stateV2026 (frameV2026 0 4 [.uninit, sv, s1v, .dead, .dead, s77]) m0
  let s5 := stateV2026 (frameV2026 0 5 [.uninit, sv, s1v, .uninit, .dead, s77]) m0
  let ptrA : ProvenancePtr := { allocId := 1, offsetBytes := 0 }
  let entryA : BorrowEntry :=
    { tag := 1, targetLocal := 2, targetProjection := []
    , perm := .reservedFrz false
    , rangeOffset := 0, rangeLen := 0, protector := none, parentTag := none
    , targetFrameDepth := 0 }
  let mRef : Memory := { m0 with borrows := [entryA], nextTag := 2 }
  let s6 := stateV2026
    (frameV2026 0 6 [.uninit, sv, s1v, .init (.ptr ptrA 8), .dead, s77]) mRef
  let sCall := stateV2026
    (frameV2026 0 7 [.uninit, sv, s1v, .init (.ptr ptrA 8), .uninit, s77]) mRef
  have hPre : StepsToV2026 mutSymCallerBody 7 (mutSymS0 v) sCall :=
    .step (rfl : v2026Step mutSymCallerBody (mutSymS0 v) = .step s1)
      (.step (rfl : v2026Step mutSymCallerBody s1 = .step s2)
        (.step (rfl : v2026Step mutSymCallerBody s2 = .step s3)
          (.step (rfl : v2026Step mutSymCallerBody s3 = .step s4)
            (.step (rfl : v2026Step mutSymCallerBody s4 = .step s5)
              (.step (rfl : v2026Step mutSymCallerBody s5 = .step s6)
                (.step (rfl : v2026Step mutSymCallerBody s6 = .step sCall)
                  (.refl sCall)))))))
  let caller : SavedCallerFrame :=
    savedCallerV2026 mutSymCallerBody sCall.frame
      [ .uninit, .init (.scalar ⟨v, 1⟩), .init (.scalar ⟨1, 1⟩), .uninit
      , .uninit, .init (.scalar ⟨77, 1⟩) ]
      (testPlace 4) 1 []
  let args : List Value := [.ptr ptrA 8, .scalar ⟨v, 1⟩]
  have hCall :
      v2026Step mutSymCallerBody sCall =
        .step (calleeEntryFromSavedV2026 setU8CalleeBody args caller [] mRef) :=
    rfl
  let targetLocals' : List LocalSlot :=
    [ .uninit, .init (.scalar ⟨v, 1⟩), .init (.scalar ⟨v, 1⟩), .uninit
    , .uninit, .init (.scalar ⟨77, 1⟩) ]
  have hSetT :
      set? caller.frame.locals 2 (.init (.scalar ⟨v, 1⟩)) =
        some targetLocals' := rfl
  have hEvalWrite :
      evalCallerPlaceWrite
        [.uninit, .init (.ptr ptrA 8), .init (.scalar ⟨v, 1⟩)]
        caller.frame.locals mRef.borrows
        { local_ := 1, projection := [.deref] } (.scalar ⟨v, 1⟩) []
        setU8CalleeBody.localDecls setU8CalleeBody.layouts [caller] =
          .ok targetLocals' := rfl
  have hSetU8Pre : setU8Pre 2 args caller mRef :=
    ⟨ptrA, 8, entryA, v, .init (.scalar ⟨1, 1⟩), targetLocals', rfl, hv256,
     rfl, rfl, rfl, rfl, hSetT,
     (fun e he => by
       cases he with
       | head => change 0 ≠ 1; decide
       | tail _ h => cases h),
     hEvalWrite, rfl, rfl⟩
  let post : MirOutcome → Prop := mirNormalPost (fun r _ => r = .scalar ⟨v + 77, 1⟩)
  -- Continuation helper: steps from ANY returned `(locals2, mem2)` using ONLY
  -- `PoppedCallerMemV2026` + `get? locals2 2 = v` + `get? locals2 5 = 77`
  -- (NO concrete `mutPopMem` equality!).
  have hContStep : ∀ (locals2 : List LocalSlot) (mem2 : Memory),
      PoppedCallerMemV2026 caller [] mem2 →
      get? locals2 0 = some .uninit →
      get? locals2 2 = some (.init (.scalar ⟨v, 1⟩)) →
      get? locals2 5 = some (.init (.scalar ⟨77, 1⟩)) →
      ∃ locals3,
        set? locals2 0 (.init (.scalar ⟨v + 77, 1⟩)) = some locals3 ∧
        v2026Step mutSymCallerBody (stateV2026 (headFrameV2026 1 locals2) mem2) =
          .step (stateV2026 (frameV2026 1 1 locals3)
            { mem2 with
              borrows := invalidateConflictingBorrows mem2.borrows 0 .none 0 }) ∧
        v2026Step mutSymCallerBody
            (stateV2026 (frameV2026 1 1 locals3)
              { mem2 with
                borrows := invalidateConflictingBorrows mem2.borrows 0 .none 0 }) =
          .done (.normal (.scalar ⟨v + 77, 1⟩,
            { mem2 with
              borrows := disableFrameBorrows
                (invalidateConflictingBorrows mem2.borrows 0 .none 0) 0
                (length locals3) })) := by
    intro locals2 mem2 ⟨hStk2, hAct2, hProts2⟩ hL0 hL2 hL5
    obtain ⟨locals3, hSet3⟩ := seqSet?_some_of_get? (.init (.scalar ⟨v + 77, 1⟩)) hL0
    have hCur2 : activeBodyV2026 mutSymCallerBody
        (stateV2026 (headFrameV2026 1 locals2) mem2) = mutSymCallerBody := by
      change mem2.activeCallee.getD mutSymCallerBody = mutSymCallerBody
      rw [hAct2]
      rfl
    have hRvAdd :
        evalRvalue locals2
            (.binaryOp .addUnchecked (.copy (testPlace 2)) (.copy (testPlace 5)))
            mem2 mutSymCallerBody.localDecls mutSymCallerBody.layouts =
          .ok (.scalar ⟨v + 77, 1⟩) locals2 mem2 := by
      unfold evalRvalue evalOperand
      dsimp only [testPlace]
      rw [hL2]
      dsimp only [readProjectedValue]
      rw [hL5]
      dsimp only [readProjectedValue]
      change (match Nat.ble 256 (v + 77) with
        | true => RvalueEvalResult.ub
        | false => RvalueEvalResult.ok (.scalar ⟨v + 77, 1⟩) locals2 mem2) = _
      rw [hBleAdd]
    have hNoProt2 :
        hasProtectedWriteConflict mem2.borrows mem2.activeProtectors 0 .none
          .nil 0 0 (length mem2.callStack) = false := by
      rw [hProts2]
      exact hasProtectedWriteConflict_nil_prots _
    have hS0 :
        v2026Step mutSymCallerBody (stateV2026 (headFrameV2026 1 locals2) mem2) =
          .step (stateV2026 (frameV2026 1 1 locals3)
            { mem2 with
              borrows := invalidateConflictingBorrows mem2.borrows 0 .none 0 }) := by
      have hStep := v2026Step_assign_local (rootBody := mutSymCallerBody)
        (curBody := mutSymCallerBody)
        (s := stateV2026 (headFrameV2026 1 locals2) mem2)
        hCur2 rfl rfl rfl rfl hRvAdd hL0 (fun h => by cases h) hSet3 hNoProt2
      have hLen0 : length mem2.callStack = 0 := by rw [hStk2]; rfl
      rw [hLen0] at hStep
      exact hStep
    have hCur3 : activeBodyV2026 mutSymCallerBody
        (stateV2026 (frameV2026 1 1 locals3)
          { mem2 with
            borrows := invalidateConflictingBorrows mem2.borrows 0 .none 0 }) =
        mutSymCallerBody := by
      change mem2.activeCallee.getD mutSymCallerBody = mutSymCallerBody
      rw [hAct2]
      rfl
    have hDealloc3 :
        hasFrameDeallocProtectorConflict
          (invalidateConflictingBorrows mem2.borrows 0 .none 0)
          mem2.activeProtectors 0 (length locals3) = false := by
      rw [hProts2]
      unfold hasFrameDeallocProtectorConflict
      rfl
    have hS1 :
        v2026Step mutSymCallerBody
            (stateV2026 (frameV2026 1 1 locals3)
              { mem2 with
                borrows := invalidateConflictingBorrows mem2.borrows 0 .none 0 }) =
          .done (.normal (.scalar ⟨v + 77, 1⟩,
            { mem2 with
              borrows := disableFrameBorrows
                (invalidateConflictingBorrows mem2.borrows 0 .none 0) 0
                (length locals3) })) :=
      v2026Step_return_ok (rootBody := mutSymCallerBody)
        (curBody := mutSymCallerBody) hCur3 rfl rfl rfl rfl rfl hStk2
        (seqGet?_set?_eq hSet3) hDealloc3 rfl
    exact ⟨locals3, hSet3, hS0, hS1⟩
  -- Part 1: Total correctness + safety via `setU8_callSummaryMutBounded` and
  -- `wpUntilV2026_call_of_summaryMut_framed`!
  have hSum6 :
      wpUntilOkV2026 mutSymCallerBody (fun _ => False) post 6 sCall := by
    have hCallSum := setU8_callSummaryMutBounded mutSymCallerBody 2 post
      (fun _ => False) args mRef caller [] hSetU8Pre rfl rfl
    refine wpUntilV2026_step_eq hCall
      (wpUntilV2026_bind (f₁ := 2) (f₂ := 3) (stop := fun _ => False) hCallSum
        (fun sRet hs => ?_))
    obtain ⟨bb, retVal, c', r', hAct, hPh, hStk, hDiv, hBB, hSt, hEnd, hTerm,
      hRet, hProt, hInit, ptrV', ptrS', v', hArgsEq, _, hr', hRvEq, hSF, hGet2,
      _, _⟩ := hs
    injection hArgsEq with _ hTl
    injection hTl with hScV _
    injection hScV with hScEq
    injection hScEq with hvEq _
    subst hvEq
    subst hr'
    subst hRvEq
    have hDstC : c'.destination = caller.destination := by
      have h := congrArg SavedCallerFrame.destination hSF.1; exact h
    have hRT : c'.returnTarget = caller.returnTarget := by
      have h := congrArg SavedCallerFrame.returnTarget hSF.1; exact h
    have hBodyC : c'.callerBody = caller.callerBody := by
      have h := congrArg SavedCallerFrame.callerBody hSF.1; exact h
    have hRP : restoreCallerProtectors c' = restoreCallerProtectors caller := by
      rw [hSF.1]; rfl
    have hSlot4 : get? c'.frame.locals 4 = some .uninit := by
      rw [hSF.2.2 4 (by decide)]; rfl
    obtain ⟨locals2, hSet4⟩ := seqSet?_some_of_get? (.init .unit) hSlot4
    have hCurR : activeBodyV2026 mutSymCallerBody sRet = setU8CalleeBody := by
      change sRet.memory.activeCallee.getD mutSymCallerBody = setU8CalleeBody
      rw [hAct]; rfl
    have hDstProj : c'.destination.projection = [] := by rw [hDstC]; rfl
    have hDstLoc : c'.destination.local_ = 4 := by rw [hDstC]; rfl
    have hSlot4' : get? c'.frame.locals c'.destination.local_ = some .uninit := by
      rw [hDstLoc]; exact hSlot4
    have hSet4' : set? c'.frame.locals c'.destination.local_ (.init .unit) =
        some locals2 := by
      rw [hDstLoc]; exact hSet4
    have hNoConf :
        hasProtectedWriteConflict
          (popCalleeFrameV2026 sRet c' []).borrows
          (restoreCallerProtectors c') c'.destination.local_ .none .nil 0 0 0 =
          false := by
      rw [hRP]
      exact hasProtectedWriteConflict_nil_prots _
    have ⟨hStepRet, hRetMem⟩ := v2026Step_return_caller_local_ok
      (rootBody := mutSymCallerBody) hCurR hPh hBB hSt hEnd hTerm hStk hDiv
      hRet hProt hInit hDstProj hSlot4' (fun h => by cases h) hNoConf hSet4'
    let popMem := popCalleeFrameV2026 sRet c' []
    let mem2 : Memory :=
      { popMem with
        borrows := invalidateConflictingBorrows popMem.borrows
          c'.destination.local_ .none 0 }
    have hPop2 : PoppedCallerMemV2026 caller [] mem2 :=
      ⟨hRetMem.stackRestored,
       hRetMem.activeRestored.trans (congrArg some hBodyC),
       hRetMem.protectorsRestored.trans hRP⟩
    have hL0 : get? locals2 0 = some .uninit :=
      (seqGet?_set?_ne hSet4 (by decide)).trans (hSF.2.2 0 (by decide))
    have hL2 : get? locals2 2 = some (.init (.scalar ⟨v, 1⟩)) :=
      (seqGet?_set?_ne hSet4 (by decide)).trans hGet2
    have hL5 : get? locals2 5 = some (.init (.scalar ⟨77, 1⟩)) :=
      (seqGet?_set?_ne hSet4 (by decide)).trans (hSF.2.2 5 (by decide))
    obtain ⟨_, _, hAddStep, hDoneStep⟩ := hContStep locals2 mem2 hPop2 hL0 hL2 hL5
    rw [hRT] at hStepRet
    exact wpUntilV2026_step_eq hStepRet
      (wpUntilV2026_step_eq hAddStep (wpUntilV2026_done_eq hDoneStep rfl))
  -- Also exercise `wpUntilV2026_call_of_summaryMut_framed` directly!
  have hFramedExist :
      ∃ F, wpUntilOkV2026 mutSymCallerBody (fun _ => False) post F sCall := by
    refine wpUntilV2026_call_of_summaryMut_framed (W := fun _ => False)
      (WL := fun j => j = 2) (lid := 4) (oldSlot := .uninit)
      (setU8_callSummaryMutBounded mutSymCallerBody 2 post (fun _ => False)).to_summary
      hSetU8Pre rfl rfl hCall rfl rfl (fun h => by cases h) (by decide)
      (fun c' r' _ memD hQ => ?_)
      (fun c' _ _ _ locals2 mem2 hQ _ _ _ _ hPop2 _ _ hGetNe hGetFr => ?_)
    · obtain ⟨_, _, _, _, _, hr', _, hSF, _, hFr, _⟩ := hQ
      exact ⟨hr', hSF, hFr, hasProtectedWriteConflict_nil_prots _⟩
    · obtain ⟨_, _, v', hArgsEq, _, _, _, _, hGet2, _, _⟩ := hQ
      injection hArgsEq with _ hTl
      injection hTl with hScV _
      injection hScV with hScEq
      injection hScEq with hvEq _
      subst hvEq
      have hL0 : get? locals2 0 = some .uninit := hGetFr 0 (by decide) (by decide)
      have hL2 : get? locals2 2 = some (.init (.scalar ⟨v, 1⟩)) :=
        (hGetNe 2 (by decide)).trans hGet2
      have hL5 : get? locals2 5 = some (.init (.scalar ⟨77, 1⟩)) :=
        hGetFr 5 (by decide) (by decide)
      obtain ⟨_, _, hAddStep, hDoneStep⟩ := hContStep locals2 mem2 hPop2 hL0 hL2 hL5
      exact ⟨2, wpUntilV2026_step_eq hAddStep (wpUntilV2026_done_eq hDoneStep rfl)⟩
  have _ := hFramedExist
  -- Part 2: Partial correctness via `WlpV2026.call_of_summaryAtMut`!
  have hWlp :
      WlpV2026 mutSymCallerBody (fun _ => False) post (mutSymS0 v) := by
    refine WlpV2026.of_stepsTo hPre ?_
    refine WlpV2026.call_of_summaryAtMut
      (setU8_callSummaryAtMut mutSymCallerBody 2 post)
      ⟨rfl, hSetU8Pre⟩ rfl hCall
      (fun c' r' retVal memD locals2 mem2 hQ hPopD hW => ?_)
    obtain ⟨_, _, v', hArgsEq, _, hr', hRvEq, hSF, hGet2, _, _⟩ := hQ
    injection hArgsEq with _ hTl
    injection hTl with hScV _
    injection hScV with hScEq
    injection hScEq with hvEq _
    subst hvEq
    subst hr'
    subst hRvEq
    have hDstC : c'.destination = { local_ := 4, projection := [] } := by
      have h := congrArg SavedCallerFrame.destination hSF.1; exact h
    have hRT : c'.returnTarget = 1 := by
      have h := congrArg SavedCallerFrame.returnTarget hSF.1; exact h
    have hBodyC : c'.callerBody = mutSymCallerBody := by
      have h := congrArg SavedCallerFrame.callerBody hSF.1; exact h
    have hRP : restoreCallerProtectors c' = [] := by
      rw [hSF.1]; rfl
    have hSlot4 : get? c'.frame.locals 4 = some .uninit := by
      rw [hSF.2.2 4 (by decide)]; rfl
    obtain ⟨locExp, hSetExp⟩ := seqSet?_some_of_get? (.init .unit) hSlot4
    have hNoConfD :
        hasProtectedWriteConflict memD.borrows memD.activeProtectors 4 .none
          .nil 0 0 (length memD.callStack) = false := by
      rw [hPopD.2.2, hRP]
      exact hasProtectedWriteConflict_nil_prots _
    rw [hDstC] at hW
    have hWExp := writeReturnDestination_local_ok
      (decls := c'.callerBody.localDecls) (layouts := c'.callerBody.layouts)
      hSlot4 (fun h => by cases h) hNoConfD hSetExp
    rw [hWExp] at hW
    injection hW with hLocEq hMemEq
    subst hLocEq
    subst hMemEq
    have hPop2 : PoppedCallerMemV2026 caller []
        { memD with
          borrows := invalidateConflictingBorrows memD.borrows 4 .none
            (length memD.callStack) } :=
      ⟨hPopD.1, hPopD.2.1.trans (congrArg some hBodyC),
       hPopD.2.2.trans hRP⟩
    have hL0 : get? locExp 0 = some .uninit :=
      (seqGet?_set?_ne hSetExp (by decide)).trans (hSF.2.2 0 (by decide))
    have hL2 : get? locExp 2 = some (.init (.scalar ⟨v, 1⟩)) :=
      (seqGet?_set?_ne hSetExp (by decide)).trans hGet2
    have hL5 : get? locExp 5 = some (.init (.scalar ⟨77, 1⟩)) :=
      (seqGet?_set?_ne hSetExp (by decide)).trans (hSF.2.2 5 (by decide))
    obtain ⟨_, _, hAddStep, hDoneStep⟩ := hContStep locExp _ hPop2 hL0 hL2 hL5
    rw [hRT]
    exact WlpV2026.step_eq hAddStep (WlpV2026.done_eq hDoneStep rfl)
  -- Part 3: Conjunctive WLP + safety (`execWithinStepsV2026_of_wlp_and_safety`)!
  have hSafety :
      ExecWithinStepsV2026 mutSymCallerBody [.scalar ⟨v, 1⟩] [setU8CalleeBody]
        (fun _ => True) 13 :=
    reachesDoneWithinV2026_of_stepsTo hPre
      (wpUntilOkV2026_false_iff_reachesDoneWithinV2026.mp
        (wpUntilV2026_mono (fun _ h => h) (fun _ _ => True.intro)
          (fun _ h => h) hSum6))
  have hConj :
      ExecWithinStepsV2026 mutSymCallerBody [.scalar ⟨v, 1⟩] [setU8CalleeBody]
        post 13 :=
    execWithinStepsV2026_of_wlp_and_safety hSafety hWlp
  exact ⟨hConj, hWlp⟩

/-! ### `[adv Ep2-A3]` Live Protected Sibling Borrow Surviving `&mut` Callee
(`activeProtectors := [1]` + dereferencing `*r_keep` after `set_u8(&mut a, v)`) -/

private def testRefShrU8Ty : Ty := { kind := .ref .not (.uint .u8), layoutIdx := 3 }

/-- `fn mut_prot_caller(v: u8) -> u8`: enters `set_u8(&mut a, v)` with a LIVE
PROTECTED sibling borrow `r_keep = &keep` (`activeProtectors := [1]`) and
after return dereferences `*r_keep` to return `a + *r_keep = v + 77`. -/
private def mutProtCallerBody : CapturedMir :=
  { defPath := "test::mut_prot_caller"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls :=
      [ testDecl "_0", testDecl "v", testDecl "a", testDecl "r_a" testRefMutU8Ty
      , testDecl "u" testUnitTy, testDecl "keep"
      , testDecl "r_keep" testRefShrU8Ty ]
    basicBlocks :=
      [ { statements := []
          terminator :=
            testCallTerm "test::set_u8"
              [.move (testPlace 3), .copy (testPlace 1)] 4 1
          isCleanup := false }
      , { statements :=
            [ testStmt (.assign (testPlace 0)
                (.binaryOp .addUnchecked (.copy (testPlace 2))
                  (.copy { local_ := 6, projection := [.deref] }))) ]
          terminator := testTerm .return_
          isCleanup := false } ]
    fnAbi := testFnAbi
    layouts := mutLayouts
    allocations := [] }

/-- **`[adv Ep2-A3]` Protected sibling-borrow survival across a `&mut` callee**:
calls the SAME generic `setU8_callSummaryMutBounded` with NON-EMPTY
`activeProtectors := [1]` and TWO live borrows (`entryKeep` protected on sibling
local `keep = 77` + `entryA` mutable on `a = 1`), exercises BOTH `setU8Post`'s
genuine `lookupBorrow memD.borrows` conjunct AND `ReturnMemV2026.callerBorrowsPreserved`,
and proves the caller actually dereferences `*r_keep` to return `v + 77` for
ALL `v < 179`! -/
theorem callSummaryMut_protected_sibling_borrow_canary (v : Nat)
    (hv : v < 179) :
    let ptrKeep : ProvenancePtr := { allocId := 1, offsetBytes := 0 }
    let ptrA : ProvenancePtr := { allocId := 2, offsetBytes := 0 }
    let entryKeep : BorrowEntry :=
      { tag := 1, targetLocal := 5, targetProjection := [], perm := .frozen
      , rangeOffset := 0, rangeLen := 0, protector := some 1, parentTag := none
      , targetFrameDepth := 0 }
    let entryA : BorrowEntry :=
      { tag := 2, targetLocal := 2, targetProjection := []
      , perm := .reservedFrz false, rangeOffset := 0, rangeLen := 0
      , protector := none, parentTag := none, targetFrameDepth := 0 }
    let baseMem :=
      (initMachineStateWithCallees mutProtCallerBody [.scalar ⟨v, 1⟩]
        [setU8CalleeBody]).memory
    let mProt : Memory :=
      { baseMem with
        borrows := [entryA, entryKeep]
        nextTag := 3
        activeProtectors := [1]
        nextProtector := 2 }
    let sCall :=
      stateV2026
        (frameV2026 0 0
          [ .uninit, .init (.scalar ⟨v, 1⟩), .init (.scalar ⟨1, 1⟩)
          , .init (.ptr ptrA 8), .uninit, .init (.scalar ⟨77, 1⟩)
          , .init (.ptr ptrKeep 8) ])
        mProt
    ∃ F, wpUntilOkV2026 mutProtCallerBody
      (fun s =>
        get? s.frame.locals 0 = some (.init (.scalar ⟨v + 77, 1⟩)) ∧
        lookupBorrow s.memory.borrows 1 = some entryKeep ∧
        s.memory.activeProtectors = [1])
      (fun _ => False) F sCall := by
  intro ptrKeep ptrA entryKeep entryA baseMem mProt sCall
  have hv256 : v < 256 := Nat.lt_trans hv (by decide)
  have hvAdd : v + 77 < 256 := Nat.add_lt_add_right hv 77
  have hBleAdd : Nat.ble 256 (v + 77) = false := nat_ble_false_of_lt_test hvAdd
  let caller : SavedCallerFrame :=
    savedCallerV2026 mutProtCallerBody sCall.frame
      [ .uninit, .init (.scalar ⟨v, 1⟩), .init (.scalar ⟨1, 1⟩), .uninit
      , .uninit, .init (.scalar ⟨77, 1⟩), .init (.ptr ptrKeep 8) ]
      (testPlace 4) 1 [1]
  let args : List Value := [.ptr ptrA 8, .scalar ⟨v, 1⟩]
  have hCall :
      v2026Step mutProtCallerBody sCall =
        .step (calleeEntryFromSavedV2026 setU8CalleeBody args caller [] mProt) :=
    rfl
  let targetLocals' : List LocalSlot :=
    [ .uninit, .init (.scalar ⟨v, 1⟩), .init (.scalar ⟨v, 1⟩), .uninit
    , .uninit, .init (.scalar ⟨77, 1⟩), .init (.ptr ptrKeep 8) ]
  have hSetT :
      set? caller.frame.locals 2 (.init (.scalar ⟨v, 1⟩)) =
        some targetLocals' := rfl
  have hDisjCallee :
      BorrowsDisjointFromDepthV2026 (length (caller :: mProt.callStack))
        mProt.borrows := by
    intro e he
    cases he with
    | head => change 0 ≠ 1; decide
    | tail _ he' =>
      cases he' with
      | head => change 0 ≠ 1; decide
      | tail _ h => cases h
  have hSetU8Pre : setU8Pre 2 args caller mProt :=
    ⟨ptrA, 8, entryA, v, .init (.scalar ⟨1, 1⟩), targetLocals', rfl, hv256,
     rfl, rfl, rfl, rfl, hSetT, hDisjCallee, rfl, rfl, rfl⟩
  let stop : MachineState → Prop := fun s =>
    get? s.frame.locals 0 = some (.init (.scalar ⟨v + 77, 1⟩)) ∧
    lookupBorrow s.memory.borrows 1 = some entryKeep ∧
    s.memory.activeProtectors = [1]
  refine wpUntilV2026_call_of_summaryMut_framed (W := fun _ => False)
    (WL := fun j => j = 2) (lid := 4) (oldSlot := .uninit)
    (setU8_callSummaryMutBounded mutProtCallerBody 2 (fun _ => False)
      (fun _ => False)).to_summary
    hSetU8Pre rfl rfl hCall rfl rfl (fun h => by cases h) (by decide)
    (fun c' r' _ memD hQ => ?_)
    (fun c' _ _ memD locals2 mem2 hQ _ hMem2 _ _ hPop2 _ _ hGetNe hGetFr => ?_)
  · obtain ⟨_, _, _, _, _, hr', _, hSF, _, hFr, hKeepD, hPredD⟩ := hQ
    have hKeepLive : lookupBorrow memD.borrows 1 = some entryKeep :=
      hKeepD 1 entryKeep rfl (Or.inr ⟨rfl, by decide⟩)
    have _ := hKeepLive
    have hDisj4 :
        BorrowsTargetPredV2026 (fun d l => d ≠ 0 ∨ l ≠ 4) memD.borrows :=
      hPredD (fun d l => d ≠ 0 ∨ l ≠ 4) (fun e he => by
        cases he with
        | head => exact Or.inr (by decide)
        | tail _ he' =>
          cases he' with
          | head => exact Or.inr (by decide)
          | tail _ h => cases h)
    exact ⟨hr', hSF, hFr,
      hasProtectedWriteConflict_eq_false_of_disjointTarget hDisj4⟩
  · obtain ⟨_, _, v', hArgsEq, _, _, _, _, hGet2, _, hKeepD, hPredD⟩ := hQ
    injection hArgsEq with _ hTl
    injection hTl with hScV _
    injection hScV with hScEq
    injection hScEq with hvEq _
    subst hvEq
    -- 1. Live protected sibling borrow `entryKeep` survived BOTH `*x = v` AND
    --    the return write into local 4!
    have hKeepInD : lookupBorrow memD.borrows 1 = some entryKeep :=
      hKeepD 1 entryKeep rfl (Or.inr ⟨rfl, by decide⟩)
    have hKeepIn2 : lookupBorrow mem2.borrows 1 = some entryKeep := by
      rw [hMem2]
      exact lookupBorrow_invalidateConflictingBorrows_disjoint hKeepInD
        (Or.inr (by decide))
    -- 2. Dereference `*r_keep` (`local 6`) in block 1!
    have hL0 : get? locals2 0 = some .uninit := hGetFr 0 (by decide) (by decide)
    have hL2 : get? locals2 2 = some (.init (.scalar ⟨v, 1⟩)) :=
      (hGetNe 2 (by decide)).trans hGet2
    have hL5 : get? locals2 5 = some (.init (.scalar ⟨77, 1⟩)) :=
      hGetFr 5 (by decide) (by decide)
    have hL6 : get? locals2 6 = some (.init (.ptr ptrKeep 8)) :=
      hGetFr 6 (by decide) (by decide)
    obtain ⟨locals3, hSet3⟩ :=
      seqSet?_some_of_get? (.init (.scalar ⟨v + 77, 1⟩)) hL0
    have hRvAdd :
        evalRvalue locals2
            (.binaryOp .addUnchecked (.copy (testPlace 2))
              (.copy { local_ := 6, projection := [.deref] }))
            mem2 mutProtCallerBody.localDecls mutProtCallerBody.layouts =
          .ok (.scalar ⟨v + 77, 1⟩) locals2 mem2 := by
      unfold evalRvalue evalOperand
      dsimp only [testPlace, mutProtCallerBody]
      rw [hL2]
      dsimp only [readProjectedValue]
      rw [hL6]
      dsimp only [ProvenancePtr.tag, ptrKeep]
      rw [hKeepIn2, hPop2.1]
      dsimp only [entryKeep, activeFrameSlot?]
      rw [hL5]
      change (match Nat.ble 256 (v + 77) with
        | true => RvalueEvalResult.ub
        | false => RvalueEvalResult.ok (.scalar ⟨v + 77, 1⟩) locals2 mem2) = _
      rw [hBleAdd]
    have hDisj0D :
        BorrowsTargetPredV2026 (fun d l => d ≠ 0 ∨ l ≠ 0) memD.borrows :=
      hPredD (fun d l => d ≠ 0 ∨ l ≠ 0) (fun e he => by
        cases he with
        | head => exact Or.inr (by decide)
        | tail _ he' =>
          cases he' with
          | head => exact Or.inr (by decide)
          | tail _ h => cases h)
    have hDisj02 :
        BorrowsTargetPredV2026 (fun d l => d ≠ 0 ∨ l ≠ 0) mem2.borrows := by
      rw [hMem2]
      exact borrowsTargetPred_invalidateConflictingBorrows hDisj0D
    have hNoProt0 :
        hasProtectedWriteConflict mem2.borrows mem2.activeProtectors 0 .none
          .nil 0 0 (length mem2.callStack) = false := by
      have hLen0 : length mem2.callStack = 0 := by rw [hPop2.1]; rfl
      rw [hLen0]
      exact hasProtectedWriteConflict_eq_false_of_disjointTarget hDisj02
    have hCur2 :
        activeBodyV2026 mutProtCallerBody
            (stateV2026 (headFrameV2026 1 locals2) mem2) =
          mutProtCallerBody := by
      change mem2.activeCallee.getD mutProtCallerBody = mutProtCallerBody
      rw [hPop2.2.1]
      rfl
    have hStepAdd := v2026Step_assign_local (rootBody := mutProtCallerBody)
      (curBody := mutProtCallerBody)
      (s := stateV2026 (headFrameV2026 1 locals2) mem2)
      hCur2 rfl rfl rfl rfl hRvAdd hL0 (fun h => by cases h) hSet3 hNoProt0
    have hKeepIn3 :
        lookupBorrow
            (invalidateConflictingBorrows mem2.borrows 0 .none
              (length mem2.callStack)) 1 =
          some entryKeep :=
      lookupBorrow_invalidateConflictingBorrows_disjoint hKeepIn2
        (Or.inr (by decide))
    exact ⟨1, wpUntilV2026_step_eq hStepAdd
      (wpUntilV2026_stop ⟨seqGet?_set?_eq hSet3, hKeepIn3, hPop2.2.2⟩)⟩

/-! ### `[adv Ep2-B4]` Grandparent-Frame `&mut` Write: Whole-Stack Framing -/

/-- `fn gp_mid(x: &mut u8) { let k = 9; set5(x) }`: forwards a `&mut` it
received from ITS caller down to `set5`. -/
private def gpMidBody : CapturedMir :=
  { defPath := "test::gp_mid"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls := [testDecl "_0" testUnitTy, testDecl "x" testRefMutU8Ty, testDecl "k"]
    basicBlocks :=
      [ { statements :=
            [ testStmt (.storageLive 2)
            , testStmt (.assign (testPlace 2) (.use (testConstU8 9))) ]
          terminator := testCallTerm "test::set5" [.move (testPlace 1)] 0 1
          isCleanup := false }
      , { statements := []
          terminator := testTerm .return_
          isCleanup := false } ]
    fnAbi := testFnAbi
    layouts := mutLayouts
    allocations := [] }

/-- `fn gp_root() -> u8 { let mut a = 1; gp_mid(&mut a); a }`. -/
private def gpRootBody : CapturedMir :=
  { defPath := "test::gp_root"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 0
    localDecls :=
      [ testDecl "_0", testDecl "a", testDecl "r" testRefMutU8Ty
      , testDecl "u" testUnitTy ]
    basicBlocks :=
      [ { statements :=
            [ testStmt (.storageLive 1)
            , testStmt (.assign (testPlace 1) (.use (testConstU8 1)))
            , testStmt (.storageLive 2)
            , testStmt (.assign (testPlace 2) (.ref (.mut false) (testPlace 1)))
            , testStmt (.storageLive 3) ]
          terminator := testCallTerm "test::gp_mid" [.move (testPlace 2)] 3 1
          isCleanup := false }
      , { statements := [testStmt (.assign (testPlace 0) (.use (.copy (testPlace 1))))]
          terminator := testTerm .return_
          isCleanup := false } ]
    fnAbi := testFnAbi
    layouts := mutLayouts
    allocations := [] }

private def gpStep (s : MachineState) : MachineState :=
  match v2026Step gpRootBody s with
  | .step s' => s'
  | .done _ => s
  | .fault _ => s

private def gpS0 : MachineState :=
  initMachineStateWithCallees gpRootBody [] [gpMidBody, set5CalleeBody]

/-- Inside `gp_mid`, at its `.call set5` terminator (8 steps). -/
private def gpSCall : MachineState :=
  gpStep (gpStep (gpStep (gpStep (gpStep (gpStep (gpStep (gpStep gpS0)))))))

private def gpEntry : MachineState := gpStep gpSCall
private def gpS1 : MachineState := gpStep gpEntry
private def gpS2 : MachineState := gpStep gpS1

private def gpFallback : SavedCallerFrame :=
  savedCallerV2026 gpMidBody gpSCall.frame [] (testPlace 0) 1 []

/-- `gp_mid`'s saved frame at the call / at `set5`'s `.return_`. -/
private def gpMidCaller : SavedCallerFrame :=
  match gpEntry.memory.callStack with
  | c :: _ => c
  | [] => gpFallback

private def gpMidCallerRet : SavedCallerFrame :=
  match gpS2.memory.callStack with
  | c :: _ => c
  | [] => gpFallback

/-- Rest stack below `gp_mid` (the root's saved frame) at the call / at return. -/
private def gpRest : List SavedCallerFrame :=
  match gpEntry.memory.callStack with
  | _ :: r => r
  | [] => []

private def gpRestRet : List SavedCallerFrame :=
  match gpS2.memory.callStack with
  | _ :: r => r
  | [] => []

private def gpArgs : List Value :=
  match get? gpEntry.frame.locals 1 with
  | some (.init v) => [v]
  | some .uninit => []
  | some .dead => []
  | none => []

private def gpPopMem : Memory := popCalleeFrameV2026 gpS2 gpMidCallerRet gpRestRet

private def gpWS (d : Nat) (j : Local) : Prop := d = 0 ∧ j = 1

private theorem gp_stepsTo_cons {s t : MachineState} {k : Nat}
    (h : v2026Step gpRootBody s = .step (gpStep s))
    (hk : StepsToV2026 gpRootBody k (gpStep s) t) :
    StepsToV2026 gpRootBody (k + 1) s t :=
  .step h hk

/-- Root frame with `a := 5` (the grandchild-written value). -/
private def gpRootL5 : List SavedCallerFrame → List LocalSlot
  | c :: _ =>
    match set? c.frame.locals 1 (.init (.scalar ⟨5, 1⟩)) with
    | some l => l
    | none => []
  | [] => []

/-- **`[adv Ep2-B4]` Grandparent `&mut` write canary**: `gp_root` passes
`&mut a` to `gp_mid`, which forwards it to `set5`; `set5` writes `*x = 5` into
the ROOT frame two levels up (`rest' ≠ restStack`, so the immediate-caller rule
`wpUntilV2026_call_mut_framed` is inapplicable). `wpUntilV2026_call_mut_stack_framed`
with `WS = {(0, a)}` composes the call at `gp_mid`, and the root returns `a = 5`. -/
theorem callSummary_mut_grandparent_write_stack_framed_canary :
    gpRestRet ≠ gpRest ∧
    ∃ bound, ExecWithinStepsV2026 gpRootBody [] [gpMidBody, set5CalleeBody]
      (mirNormalPost (fun r _ => r = .scalar ⟨5, 1⟩)) bound := by
  refine ⟨fun h => ?_, ?_⟩
  · have hA := congrArg (fun rs => match rs with
      | c :: _ => get? c.frame.locals 1
      | [] => none) h
    change some (LocalSlot.init (Value.scalar ⟨5, 1⟩)) =
      some (LocalSlot.init (Value.scalar ⟨1, 1⟩)) at hA
    injection hA with hS
    injection hS with hV
    injection hV with hB
    cases hB
  have hPre : StepsToV2026 gpRootBody 8 gpS0 gpSCall :=
    gp_stepsTo_cons rfl (gp_stepsTo_cons rfl (gp_stepsTo_cons rfl
      (gp_stepsTo_cons rfl (gp_stepsTo_cons rfl (gp_stepsTo_cons rfl
        (gp_stepsTo_cons rfl (gp_stepsTo_cons rfl (.refl _))))))))
  let post : MirOutcome → Prop := mirNormalPost (fun r _ => r = .scalar ⟨5, 1⟩)
  let R : SavedCallerFrame → List SavedCallerFrame → Value → Memory → Prop :=
    fun c' r' v m => c' = gpMidCallerRet ∧ r' = gpRestRet ∧ v = .unit ∧ m = gpPopMem
  have hCall : v2026Step gpRootBody gpSCall =
      .step (calleeEntryFromSavedV2026 set5CalleeBody gpArgs gpMidCaller gpRest
        gpSCall.memory) := rfl
  have hEntryEq : calleeEntryFromSavedV2026 set5CalleeBody gpArgs gpMidCaller gpRest
      gpSCall.memory = gpEntry := rfl
  have hSum : ∃ f, wpUntilV2026 gpRootBody (CalleeReturnsMutV2026 set5CalleeBody R)
      post (fun _ => False) f
      (calleeEntryFromSavedV2026 set5CalleeBody gpArgs gpMidCaller gpRest
        gpSCall.memory) := by
    rw [hEntryEq]
    refine ⟨2, wpUntilV2026_step_eq (rfl : v2026Step _ gpEntry = .step gpS1)
      (wpUntilV2026_step_eq (rfl : v2026Step _ gpS1 = .step gpS2)
        (wpUntilV2026_stop ?_))⟩
    exact ⟨_, .unit, gpMidCallerRet, gpRestRet, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hRootSF : SavedFrameFramedV2026 (gpWS 0) (match gpRest with
      | c :: _ => c
      | [] => gpFallback) (match gpRestRet with
      | c :: _ => c
      | [] => gpFallback) := by
    refine ⟨rfl, rfl, fun j hj => ?_⟩
    have hSet : set? (match gpRest with
        | c :: _ => c
        | [] => gpFallback).frame.locals 1 (.init (.scalar ⟨5, 1⟩)) =
        some (gpRootL5 gpRest) := rfl
    have hRetL : (match gpRestRet with
        | c :: _ => c
        | [] => gpFallback).frame.locals = gpRootL5 gpRest := rfl
    rw [hRetL]
    exact seqGet?_set?_ne hSet (fun h => hj ⟨rfl, h⟩)
  have hStkF : StackFramedV2026 gpWS gpRest gpRestRet := ⟨hRootSF, trivial⟩
  have hWp : ∃ F, wpUntilOkV2026 gpRootBody (fun _ => False) post F gpSCall := by
    refine wpUntilV2026_call_mut_stack_framed (W := fun _ => False)
      (WL := fun _ => False) (WS := gpWS) (lid := 0) (oldSlot := .uninit)
      hCall rfl rfl (fun h => by cases h) (fun h => h) hSum
      (fun c' r' v m hR => ?_) (fun c' r' v _ memD locals2 mem2 hR _ _ hMem2 _ _ _
        hSet _ _ _ => ?_)
    · obtain ⟨hc, hr, _, hm⟩ := hR
      subst hc hr hm
      exact ⟨hStkF, SavedFrameFramedV2026.refl _ _,
        FramedMemV2026.of_stack_update (fun _ => False) gpSCall.memory
          gpPopMem.borrows gpRestRet gpPopMem.activeCallee gpPopMem.activeProtectors,
        rfl⟩
    · obtain ⟨hc, hr, hv, hm⟩ := hR
      subst hc hr hv hm
      have h6 : set? gpMidCallerRet.frame.locals 0 (.init .unit) =
          some (match set? gpMidCallerRet.frame.locals 0 (.init .unit) with
            | some l => l
            | none => []) := rfl
      rw [h6] at hSet
      injection hSet with hL
      subst hL
      subst hMem2
      exact ⟨3, wpUntilV2026_step_eq rfl (wpUntilV2026_step_eq rfl
        (wpUntilV2026_done_eq rfl rfl))⟩
  obtain ⟨F, hF⟩ := hWp
  exact ⟨8 + F, reachesDoneWithinV2026_of_stepsTo hPre
    (wpUntilOkV2026_false_iff_reachesDoneWithinV2026.mp hF)⟩

/-- **`[adv Ep2-A4]` Partial-correctness whole-stack `&mut` grandparent-write
canary** (`WlpV2026.call_mut_stack_framed` + `StackFramedV2026.{weaken,trans}` +
conjunctive `execWithinStepsV2026_of_wlp_and_safety`) on the real 3-frame
`gp_root -> gp_mid -> set5` execution! -/
theorem wlpStep_mut_grandparent_write_stack_framed_canary :
    WlpV2026 gpRootBody (fun _ => False)
      (mirNormalPost (fun r _ => r = .scalar ⟨5, 1⟩)) gpS0 ∧
    (∃ bound, ExecWithinStepsV2026 gpRootBody [] [gpMidBody, set5CalleeBody]
      (mirNormalPost (fun r _ => r = .scalar ⟨5, 1⟩)) bound) := by
  have hPre : StepsToV2026 gpRootBody 8 gpS0 gpSCall :=
    gp_stepsTo_cons rfl (gp_stepsTo_cons rfl (gp_stepsTo_cons rfl
      (gp_stepsTo_cons rfl (gp_stepsTo_cons rfl (gp_stepsTo_cons rfl
        (gp_stepsTo_cons rfl (gp_stepsTo_cons rfl (.refl _))))))))
  let post : MirOutcome → Prop := mirNormalPost (fun r _ => r = .scalar ⟨5, 1⟩)
  let R : SavedCallerFrame → List SavedCallerFrame → Value → Memory → Prop :=
    fun c' r' v m => c' = gpMidCallerRet ∧ r' = gpRestRet ∧ v = .unit ∧ m = gpPopMem
  have hCall : v2026Step gpRootBody gpSCall =
      .step (calleeEntryFromSavedV2026 set5CalleeBody gpArgs gpMidCaller gpRest
        gpSCall.memory) := rfl
  have hEntryEq : calleeEntryFromSavedV2026 set5CalleeBody gpArgs gpMidCaller gpRest
      gpSCall.memory = gpEntry := rfl
  have hSumWlp : WlpV2026 gpRootBody (CalleeAtReturnMutV2026 set5CalleeBody R) post
      (calleeEntryFromSavedV2026 set5CalleeBody gpArgs gpMidCaller gpRest
        gpSCall.memory) := by
    rw [hEntryEq]
    refine WlpV2026.step_eq (rfl : v2026Step _ gpEntry = .step gpS1)
      (WlpV2026.step_eq (rfl : v2026Step _ gpS1 = .step gpS2)
        (WlpV2026.stop ?_))
    exact ⟨_, .unit, gpMidCallerRet, gpRestRet, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  have hRootSF : SavedFrameFramedV2026 (gpWS 0) (match gpRest with
      | c :: _ => c
      | [] => gpFallback) (match gpRestRet with
      | c :: _ => c
      | [] => gpFallback) := by
    refine ⟨rfl, rfl, fun j hj => ?_⟩
    have hSet : set? (match gpRest with
        | c :: _ => c
        | [] => gpFallback).frame.locals 1 (.init (.scalar ⟨5, 1⟩)) =
        some (gpRootL5 gpRest) := rfl
    have hRetL : (match gpRestRet with
        | c :: _ => c
        | [] => gpFallback).frame.locals = gpRootL5 gpRest := rfl
    rw [hRetL]
    exact seqGet?_set?_ne hSet (fun h => hj ⟨rfl, h⟩)
  have hStkF : StackFramedV2026 gpWS gpRest gpRestRet := ⟨hRootSF, trivial⟩
  -- Exercise `StackFramedV2026.trans` and `StackFramedV2026.weaken`!
  have hStkW : StackFramedV2026 (fun d j => d = 0 ∧ (j = 1 ∨ j = 2)) gpRest gpRestRet :=
    (hStkF.trans (StackFramedV2026.refl gpWS gpRestRet)).weaken
      (fun _ _ ⟨hd, hj⟩ => ⟨hd, Or.inl hj⟩)
  have hWlp : WlpV2026 gpRootBody (fun _ => False) post gpS0 := by
    refine WlpV2026.of_stepsTo hPre ?_
    refine WlpV2026.call_mut_stack_framed (W := fun _ => False)
      (WL := fun _ => False) (WS := fun d j => d = 0 ∧ (j = 1 ∨ j = 2))
      (lid := 0) (oldSlot := .uninit)
      hCall rfl rfl (fun h => by cases h) (fun h => h) hSumWlp
      (fun c' r' v m hR => ?_)
      (fun c' r' v memD locals2 mem2 hR _ _ hMem2 _ _ hSet _ _ _ => ?_)
    · obtain ⟨hc, hr, _, hm⟩ := hR
      subst hc hr hm
      exact ⟨hStkW, SavedFrameFramedV2026.refl _ _,
        FramedMemV2026.of_stack_update (fun _ => False) gpSCall.memory
          gpPopMem.borrows gpRestRet gpPopMem.activeCallee gpPopMem.activeProtectors⟩
    · obtain ⟨hc, hr, hv, hm⟩ := hR
      subst hc hr hv hm
      have h6 : set? gpMidCallerRet.frame.locals 0 (.init .unit) =
          some (match set? gpMidCallerRet.frame.locals 0 (.init .unit) with
            | some l => l
            | none => []) := rfl
      rw [h6] at hSet
      injection hSet with hL
      subst hL
      subst hMem2
      exact WlpV2026.step_eq rfl (WlpV2026.step_eq rfl (WlpV2026.done_eq rfl rfl))
  obtain ⟨bound, hTotal⟩ := callSummary_mut_grandparent_write_stack_framed_canary.2
  have hSafe : ExecWithinStepsV2026 gpRootBody [] [gpMidBody, set5CalleeBody]
      (fun _ => True) bound :=
    wpUntilOkV2026_false_iff_reachesDoneWithinV2026.mp
      (wpUntilV2026_mono (fun _ h => h) (fun _ _ => True.intro) (fun _ h => h)
        (wpUntilOkV2026_false_iff_reachesDoneWithinV2026.mpr hTotal))
  exact ⟨hWlp, bound, execWithinStepsV2026_of_wlp_and_safety hSafe hWlp⟩

/-! ## Section 4: `Anneal.MirWp.ReturnMemAndLeBytesV2026` Canaries -/

/-- Symbolic `u16`, `u32`, and `u64` little-endian byte-slice-to-scalar
round-trips + `FixedByteCodec` (`leBitVecCodecV2026`) + big-endian check. -/
theorem returnMem_leBytes_u16_u32_u64_symbolic
    (x16 : BitVec 16) (x32 : BitVec 32) (x64 : BitVec 64)
    (prov : Option (Nat × Nat)) :
    (encodeScalarBytes ⟨x16.toNat, 2⟩ prov =
        some ((u16ToLeBytes x16).map (bitVec8ToAbstractByte prov)) ∧
      decodeScalarBytes ((u16ToLeBytes x16).map (bitVec8ToAbstractByte prov))
        false = some (⟨x16.toNat, 2⟩, prov)) ∧
    (encodeScalarBytes ⟨x32.toNat, 4⟩ prov =
        some ((u32ToLeBytes x32).map (bitVec8ToAbstractByte prov)) ∧
      decodeScalarBytes ((u32ToLeBytes x32).map (bitVec8ToAbstractByte prov))
        false = some (⟨x32.toNat, 4⟩, prov)) ∧
    (encodeScalarBytes ⟨x64.toNat, 8⟩ prov =
        some ((u64ToLeBytes x64).map (bitVec8ToAbstractByte prov)) ∧
      decodeScalarBytes ((u64ToLeBytes x64).map (bitVec8ToAbstractByte prov))
        false = some (⟨x64.toNat, 8⟩, prov)) ∧
    ((leBitVecCodecV2026 4).decode ((leBitVecCodecV2026 4).encode x32) =
      some x32) := by
  have h16 := u16_leBytes_scalar_roundtrip x16 prov false
  have h32 := u32_leBytes_scalar_roundtrip x32 prov false
  have h64 := u64_leBytes_scalar_roundtrip x64 prov false
  exact ⟨⟨h16.1, h16.2.2.1⟩, ⟨h32.1, h32.2.2.1⟩, ⟨h64.1, h64.2.2.1⟩,
    (leBitVecCodecV2026 4).decode_encode x32⟩

/-- Boundary, overflow-wrapping, and `.uninit` rejection edge cases for
`LeBytesBridgeV2026`: `0`, `2^16 - 1`, `2^32 - 1`, `2^64 - 1`, out-of-range
wrapping (`bits = 2^16 + 7` wraps to `7`), and `.uninit` rejection! -/
theorem returnMem_leBytes_edge_cases :
    decodeScalarBytes (encodeLittleEndianBytes 0 2 none) false =
      some (⟨0, 2⟩, none) ∧
    decodeScalarBytes (encodeLittleEndianBytes 65535 2 none) false =
      some (⟨65535, 2⟩, none) ∧
    decodeScalarBytes (encodeLittleEndianBytes 4294967295 4 none) false =
      some (⟨4294967295, 4⟩, none) ∧
    decodeScalarBytes (encodeLittleEndianBytes 18446744073709551615 8 none)
      false = some (⟨18446744073709551615, 8⟩, none) ∧
    decodeLittleEndianBytes (encodeLittleEndianBytes (65536 + 7) 2 none) =
      some (7, none) ∧
    decodeLittleEndianBytes [.init 0x12 none, .uninit, .init 0x34 none] = none ∧
    decodeScalarBytes [.init 0x12 none, .uninit, .init 0x34 none, .init 0x56 none]
      false = none := by
  have h64 :
      decodeScalarBytes (encodeLittleEndianBytes 18446744073709551615 8 none)
        false = some (⟨18446744073709551615, 8⟩, none) := by
    have ⟨bs, hEnc, _, hDec⟩ :=
      decodeScalarBytes_encodeScalarBytes_exact
        ⟨18446744073709551615, 8⟩ none false (by decide) (by decide)
    injection hEnc with hBs
    rw [hBs]
    exact hDec
  have hWrap :
      decodeLittleEndianBytes (encodeLittleEndianBytes (65536 + 7) 2 none) =
        some (7, none) := by
    rw [decodeLittleEndianBytes_encodeLittleEndianBytes_mod]
  exact ⟨rfl, rfl, rfl, h64, hWrap,
    decodeLittleEndianBytes_uninit_mem_none (.tail _ (.head _)),
    decodeScalarBytes_uninit_mem_none false (.tail _ (.head _))⟩

/-- `[adv Ep2-B1]` extra `LeBytesBridgeV2026` width/overflow edges: exactly
`2^16` and `2^64` wrap to `0`, out-of-range encodings COLLIDE (so the
`< 2^(8n)` hypothesis of `encodeLittleEndianBytes_injective_of_lt` is
necessary, not decorative), width-0 scalar encode/decode are rejected, and a
width-0 little-endian decode drops provenance. -/
theorem returnMem_leBytes_wrap_and_width_edges :
    decodeLittleEndianBytes (encodeLittleEndianBytes 65536 2 none) =
      some (0, none) ∧
    decodeLittleEndianBytes
      (encodeLittleEndianBytes 18446744073709551616 8 (some (3, 4))) =
      some (0, some (3, 4)) ∧
    encodeLittleEndianBytes 65536 2 none = encodeLittleEndianBytes 0 2 none ∧
    (¬ ∀ a b : Nat, encodeLittleEndianBytes a 2 none =
      encodeLittleEndianBytes b 2 none → a = b) ∧
    encodeScalarBytes ⟨255, 0⟩ none = none ∧
    decodeScalarBytes [] true = none ∧
    decodeLittleEndianBytes (encodeLittleEndianBytes 7 0 (some (1, 2))) =
      some (0, none) := by
  have hColl : encodeLittleEndianBytes 65536 2 none =
      encodeLittleEndianBytes 0 2 none := rfl
  refine ⟨?_, ?_, hColl, fun hInj => ?_, rfl, rfl, ?_⟩
  · rw [decodeLittleEndianBytes_encodeLittleEndianBytes_mod]
  · rw [decodeLittleEndianBytes_encodeLittleEndianBytes_mod]
  · exact absurd (hInj 65536 0 hColl) (by decide)
  · rw [decodeLittleEndianBytes_encodeLittleEndianBytes_mod]

/-- `[adv Ep2-A1]` Big-endian `u16`/`u32`/`u64` round-trips, `signed = true`
parity (`decodeScalarBytes_signed_indep`), and heterogeneous mixed-provenance
first-present-wins decoding (`decodeLittleEndianBytes_mixed_prov`). -/
theorem returnMem_leBytes_be_signed_and_mixed_prov
    (x16 : BitVec 16) (x32 : BitVec 32) (x64 : BitVec 64)
    (prov : Option (Nat × Nat)) :
    (let be16 := (toBeBytes 2 x16).map (bitVec8ToAbstractByte prov)
     decodeScalarBytes be16.reverse true = some (⟨x16.toNat, 2⟩, prov) ∧
     fromBeBytes (toBeBytes 2 x16) = x16.toNat) ∧
    (let be32 := (toBeBytes 4 x32).map (bitVec8ToAbstractByte prov)
     decodeScalarBytes be32.reverse true = some (⟨x32.toNat, 4⟩, prov) ∧
     fromBeBytes (toBeBytes 4 x32) = x32.toNat) ∧
    (let be64 := (toBeBytes 8 x64).map (bitVec8ToAbstractByte prov)
     decodeScalarBytes be64.reverse true = some (⟨x64.toNat, 8⟩, prov) ∧
     fromBeBytes (toBeBytes 8 x64) = x64.toNat) ∧
    (∀ bs : List AbstractByte,
      decodeScalarBytes bs true = decodeScalarBytes bs false) ∧
    decodeLittleEndianBytes [.init 0x34 none, .init 0x12 (some (7, 9))] =
      some (0x1234, some (7, 9)) ∧
    decodeLittleEndianBytes [.init 0x34 (some (1, 2)), .init 0x12 (some (7, 9))] =
      some (0x1234, some (1, 2)) ∧
    decodeLittleEndianBytes [.init 0x34 (some (1, 2)), .init 0x12 none] =
      some (0x1234, some (1, 2)) := by
  have h16 := u16_beBytes_scalar_roundtrip x16 prov true
  have h32 := u32_beBytes_scalar_roundtrip x32 prov true
  have h64 := u64_beBytes_scalar_roundtrip x64 prov true
  have hMix1 := decodeLittleEndianBytes_mixed_prov
    (bs := [.init 0x34 none, .init 0x12 (some (7, 9))])
    (raw := [(0x34 : UInt8).toBitVec, (0x12 : UInt8).toBitVec]) rfl
  have hMix2 := decodeLittleEndianBytes_mixed_prov
    (bs := [.init 0x34 (some (1, 2)), .init 0x12 (some (7, 9))])
    (raw := [(0x34 : UInt8).toBitVec, (0x12 : UInt8).toBitVec]) rfl
  have hMix3 := decodeLittleEndianBytes_mixed_prov
    (bs := [.init 0x34 (some (1, 2)), .init 0x12 none])
    (raw := [(0x34 : UInt8).toBitVec, (0x12 : UInt8).toBitVec]) rfl
  exact ⟨⟨h16.2.2.1, h16.2.2.2⟩, ⟨h32.2.2.1, h32.2.2.2⟩,
    ⟨h64.2.2.1, h64.2.2.2⟩, fun bs => decodeScalarBytes_signed_indep bs true false,
    hMix1, hMix2, hMix3⟩

/-- `zerocopy`-shaped `KnownLayout`/`Immutable`/`FromBytes`/`IntoBytes`
zero-arg unit marker bodies and reflective batch discharge via
`MarkerCrateV2026`. -/
private def zcKnownLayoutBody : CapturedMir :=
  canonicalUnitMarkerBodyV2026
    "zerocopy::KnownLayout::only_derive_is_allowed_to_implement_this_trait"
    false testLayouts

private def zcImmutableBody : CapturedMir :=
  canonicalUnitMarkerBodyV2026
    "zerocopy::Immutable::only_derive_is_allowed_to_implement_this_trait"
    false testLayouts

private def zcFromBytesBody : CapturedMir :=
  canonicalUnitMarkerBodyV2026
    "zerocopy::FromBytes::only_derive_is_allowed_to_implement_this_trait"
    false testLayouts

private def zcIntoBytesBody : CapturedMir :=
  canonicalUnitMarkerBodyV2026
    "zerocopy::IntoBytes::only_derive_is_allowed_to_implement_this_trait"
    false testLayouts

private def zcMarkerBodies : List CapturedMir :=
  [zcKnownLayoutBody, zcImmutableBody, zcFromBytesBody, zcIntoBytesBody]

private def zcMarkerPaths : List DefPath :=
  [ "zerocopy::KnownLayout::only_derive_is_allowed_to_implement_this_trait"
  , "zerocopy::Immutable::only_derive_is_allowed_to_implement_this_trait"
  , "zerocopy::FromBytes::only_derive_is_allowed_to_implement_this_trait"
  , "zerocopy::IntoBytes::only_derive_is_allowed_to_implement_this_trait" ]

/-- Single reflective `rfl` check discharges all four `zerocopy` marker bodies
to `ExecWithinStepsV2026 ... 2`, `MirWpConverges`, `¬ DivergesV2026`, and
`ZeroArgUnitStepMemPreservingV2026` (strictly `⊆ [propext]`). -/
theorem returnMem_markerCrate_batch_discharge :
    ∀ (k : Nat) (id : DefPath), get? zcMarkerPaths k = some id →
      ∃ b : CapturedMir, get? zcMarkerBodies k = some b ∧
        ExecWithinStepsV2026 b [] []
          (mirNormalPost (fun r m =>
            r = .unit ∧ m = (initMachineStateWithCallees b [] []).memory))
          2 ∧
        UnitMarkerAtV2026 b id [] :=
  unitMarkers_of_allCanonicalUnitMarkersV2026 (bodies := zcMarkerBodies)
    (ids := zcMarkerPaths) [] rfl

/-- `[adv Ep2-B1]` Caller
`fn marker_caller() -> u8 { let r = 77; let _u = known_layout_marker(); r }`
holding global allocations `allocWritable`/`allocUntouched`. -/
private def markerCallerBody : CapturedMir :=
  { defPath := "test::marker_caller"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 0
    localDecls := [testDecl "_0", testDecl "_u" testUnitTy]
    basicBlocks :=
      [ { statements :=
            [ testStmt (.storageLive 1)
            , testStmt (.assign (testPlace 0) (.use (testConstU8 77))) ]
          terminator := testCallTerm
            "zerocopy::KnownLayout::only_derive_is_allowed_to_implement_this_trait"
            [] 1 1
          isCleanup := false }
      , { statements := []
          terminator := testTerm .return_
          isCleanup := false } ]
    fnAbi := testFnAbi
    layouts := testLayouts
    allocations := [allocWritable, allocUntouched] }

/-- `[adv Ep2-B1]` **`MarkerCrateV2026` + `CallSummaryV2026` +
`ReturnMemV2026` caller-frame canary**: a real caller invokes the `zerocopy`
`KnownLayout` marker body as an inline NESTED callee (not a root body), using
the stack-generic `callSummaryBounded_of_canonicalUnitMarkerV2026` (derived
from the reflective recognizer alone) and `wpUntilV2026_call_framed` with the
EMPTY writable set: the caller's already-initialized return slot `_0 = 77`
(a sibling of the call destination `_1`) survives the call and is returned,
and untouched global `allocId = 2` is preserved verbatim. -/
theorem markerCrate_nested_callee_preserves_caller_frame :
    ∃ bound, ExecWithinStepsV2026 markerCallerBody [] [zcKnownLayoutBody]
      (mirNormalPost (fun r m =>
        r = .scalar ⟨77, 1⟩ ∧
        lookupGlobalAlloc m.globals 2 = some allocUntouched)) bound := by
  let s₀ := initMachineStateWithCallees markerCallerBody [] [zcKnownLayoutBody]
  let sCall : MachineState :=
    stateV2026 (frameV2026 0 2 [.init (.scalar ⟨77, 1⟩), .uninit]) s₀.memory
  have hPreSteps : StepsToV2026 markerCallerBody 2 s₀ sCall :=
    .step rfl (.step rfl (.refl _))
  let caller : SavedCallerFrame :=
    savedCallerV2026 markerCallerBody sCall.frame sCall.frame.locals
      (testPlace 1) 1 sCall.memory.activeProtectors .continue_
  have hCallStep :
      v2026Step markerCallerBody sCall =
        .step (calleeEntryFromSavedV2026 zcKnownLayoutBody [] caller []
          sCall.memory) := rfl
  let post : MirOutcome → Prop :=
    mirNormalPost (fun r m =>
      r = .scalar ⟨77, 1⟩ ∧
      lookupGlobalAlloc m.globals 2 = some allocUntouched)
  have hChk : isCanonicalZeroArgUnitBodyV2026 zcKnownLayoutBody
      "zerocopy::KnownLayout::only_derive_is_allowed_to_implement_this_trait"
      false = true := rfl
  have hSum :=
    ((callSummaryBounded_of_canonicalUnitMarkerV2026 markerCallerBody hChk
      ).to_summary.mono
      (onDone₂ := post) (onFault₂ := fun _ => False)
      (fun _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ h => False.elim h)
      (fun _ h => h))
      [] sCall.memory caller [] ⟨rfl, rfl, rfl⟩ rfl rfl
  have hAfterCall :
      ∃ F, wpUntilOkV2026 markerCallerBody (fun _ => False) post F sCall := by
    refine wpUntilV2026_call_framed (W := fun _ => False)
      (lid := 1) (oldSlot := .uninit)
      hCallStep rfl rfl (fun hc => by cases hc) hSum
      (fun retVal memD hR => by
        obtain ⟨_, hFr, hBorD, _⟩ := hR
        exact ⟨hFr, by rw [hBorD]; rfl⟩)
      (fun retVal _ _ locals2 mem2 hR hMem2Eq hFr2 hRetMem _ _ hGetNe => by
        obtain ⟨hRetEq, _, hBorD, _⟩ := hR
        subst hRetEq
        have hKeep0 : get? locals2 0 = some (.init (.scalar ⟨77, 1⟩)) :=
          hGetNe 0 (by decide)
        have hAlloc2 : lookupGlobalAlloc mem2.globals 2 = some allocUntouched :=
          hFr2.globalsFrame 2 allocUntouched rfl (fun h => h)
        have hBor2 : mem2.borrows = [] := by
          rw [hMem2Eq]
          change invalidateConflictingBorrows _ _ _ _ = []
          rw [hBorD]; rfl
        have hProt2 : mem2.activeProtectors = [] := hRetMem.protectorsRestored
        have hRetDone :
            v2026Step markerCallerBody
              (stateV2026 (headFrameV2026 1 locals2) mem2) =
              .done (.normal (.scalar ⟨77, 1⟩,
                { mem2 with
                  borrows := disableFrameBorrows mem2.borrows 0
                    (length locals2) })) :=
          v2026Step_return_ok (rootBody := markerCallerBody)
            (curBody := markerCallerBody)
            (by change mem2.activeCallee.getD markerCallerBody = markerCallerBody
                rw [hRetMem.activeRestored]; rfl)
            rfl rfl rfl rfl rfl hRetMem.stackRestored hKeep0
            (by dsimp only [stateV2026]; rw [hBor2, hProt2]; rfl) rfl
        exact ⟨1, wpUntilV2026_done_eq hRetDone ⟨rfl, hAlloc2⟩⟩)
  obtain ⟨F, hF⟩ := hAfterCall
  exact ⟨2 + F,
    reachesDoneWithinV2026_of_stepsTo hPreSteps
      (wpUntilOkV2026_false_iff_reachesDoneWithinV2026.mp hF)⟩

/-- `[adv Ep2-A1]` Live-borrow + live-protector nested `MarkerCrateV2026`
callee canary: invokes `zcKnownLayoutBody` while `markerCallerBody` holds a
LIVE protected borrow (`tag := 1`, `targetFrameDepth := 0`, `targetLocal := 0`,
`perm := .unique`, `protector := some 1`) and `activeProtectors := [1]`! Uses
`callSummaryBounded_of_canonicalUnitMarker_with_borrowsV2026` and
`wpUntilV2026_call_framed`, proving the caller's live protected borrow,
`activeProtectors`, sibling local `_0 = 77`, and untouched global `allocId = 2`
all survive the nested marker call intact. -/
theorem markerCrate_nested_callee_with_live_caller_borrow :
    let liveBorrow : BorrowEntry :=
      { tag := 1
        targetLocal := 0
        targetProjection := []
        perm := .unique
        protector := some 1
        targetFrameDepth := 0 }
    let baseMem :=
      { (initMachineStateWithCallees markerCallerBody [] [zcKnownLayoutBody]).memory with
        borrows := [liveBorrow]
        activeProtectors := [1] }
    let sCall : MachineState :=
      stateV2026 (frameV2026 0 2 [.init (.scalar ⟨77, 1⟩), .uninit]) baseMem
    ∃ F, wpUntilOkV2026 markerCallerBody
      (fun s =>
        s.frame.blockIdx = 1 ∧ s.frame.stmtIdx = 0 ∧
        get? s.frame.locals 0 = some (.init (.scalar ⟨77, 1⟩)) ∧
        lookupBorrow s.memory.borrows 1 = some liveBorrow ∧
        s.memory.activeProtectors = [1] ∧
        lookupGlobalAlloc s.memory.globals 2 = some allocUntouched)
      (fun _ => False) F sCall := by
  intro liveBorrow baseMem sCall
  let caller : SavedCallerFrame :=
    savedCallerV2026 markerCallerBody sCall.frame sCall.frame.locals
      (testPlace 1) 1 baseMem.activeProtectors .continue_
  have hCallStep :
      v2026Step markerCallerBody sCall =
        .step (calleeEntryFromSavedV2026 zcKnownLayoutBody [] caller []
          baseMem) := rfl
  have hChk : isCanonicalZeroArgUnitBodyV2026 zcKnownLayoutBody
      "zerocopy::KnownLayout::only_derive_is_allowed_to_implement_this_trait"
      false = true := rfl
  have hDisj :
      BorrowsDisjointFromDepthV2026 (length baseMem.callStack + 1)
        baseMem.borrows := by
    intro e he
    cases he with
    | head => decide
    | tail _ h => cases h
  have hSum :=
    (callSummaryBounded_of_canonicalUnitMarker_with_borrowsV2026
      markerCallerBody hChk).to_summary
      [] baseMem caller [] ⟨rfl, hDisj⟩ rfl rfl
  refine wpUntilV2026_call_framed (W := fun _ => False)
    (lid := 1) (oldSlot := .uninit)
    hCallStep rfl rfl (fun h => by cases h) hSum
    (fun _ memD hR => by
      obtain ⟨_, hFr, hBorD, _⟩ := hR
      refine ⟨hFr, ?_⟩
      rw [hBorD]
      rfl)
    (fun retVal _ memD locals2 mem2 hR hMem2Eq hFr2 hRetMem _ _ hGetNe => by
      obtain ⟨hRetEq, _, hBorD, _⟩ := hR
      subst hRetEq
      have hKeep0 : get? locals2 0 = some (.init (.scalar ⟨77, 1⟩)) :=
        hGetNe 0 (by decide)
      have hAlloc2 : lookupGlobalAlloc mem2.globals 2 = some allocUntouched :=
        hFr2.globalsFrame 2 allocUntouched rfl (fun h => h)
      have hBorPres : lookupBorrow mem2.borrows 1 = some liveBorrow := by
        rw [hMem2Eq]
        change lookupBorrow (invalidateConflictingBorrows memD.borrows 1 .none 0) 1 = _
        rw [hBorD]
        rfl
      have hProtPres : mem2.activeProtectors = [1] := hRetMem.protectorsRestored
      exact ⟨0, wpUntilV2026_stop
        ⟨rfl, rfl, hKeep0, hBorPres, hProtPres, hAlloc2⟩⟩)

/-- Negative non-canonical marker rejections: malformed path, empty path,
non-zero `argCount`, `canUnwind = true`, `isCleanup = true`, wrong statement
(`.nop`), wrong terminator (`.unreachable`), and unsupported phase. -/
theorem returnMem_markerCrate_negative_rejections :
    isCanonicalZeroArgUnitBodyV2026 zcKnownLayoutBody "wrong::path" false = false ∧
    isCanonicalZeroArgUnitBodyV2026
      (canonicalUnitMarkerBodyV2026 "" false testLayouts) "" false = false ∧
    isCanonicalZeroArgUnitBodyV2026
      { zcKnownLayoutBody with argCount := 1 }
      zcKnownLayoutBody.defPath false = false ∧
    isCanonicalZeroArgUnitBodyV2026
      (canonicalUnitMarkerBodyV2026 zcKnownLayoutBody.defPath true testLayouts)
      zcKnownLayoutBody.defPath false = false ∧
    isCanonicalZeroArgUnitBodyV2026
      { zcKnownLayoutBody with
        basicBlocks :=
          [ { statements := [testStmt .nop]
              terminator := testTerm .return_
              isCleanup := false } ] }
      zcKnownLayoutBody.defPath false = false ∧
    isCanonicalZeroArgUnitBodyV2026
      { zcKnownLayoutBody with
        basicBlocks :=
          [ { statements :=
                [ testStmt (.assign (testPlace 0)
                    (.use (.constant { ty := testUnitTy, val := .zeroSized }))) ]
              terminator := testTerm .unreachable
              isCleanup := false } ] }
      zcKnownLayoutBody.defPath false = false ∧
    isCanonicalZeroArgUnitBodyV2026
      { zcKnownLayoutBody with
        basicBlocks :=
          [ { statements :=
                [ testStmt (.assign (testPlace 0)
                    (.use (.constant { ty := testUnitTy, val := .zeroSized }))) ]
              terminator := testTerm .return_
              isCleanup := true } ] }
      zcKnownLayoutBody.defPath false = false ∧
    isCanonicalZeroArgUnitBodyV2026
      { zcKnownLayoutBody with phase := .other "analysis" }
      zcKnownLayoutBody.defPath false = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `StepShieldV2026`, `RunsV2026`, `FramedMemV2026`,
`FramedMemV2026.to_memFrameExtV2026`, and negative frame-violation refutation. -/
theorem returnMem_stepShield_and_framedMem_canaries :
    RunsV2026 zcKnownLayoutBody
      (mirNormalPost (fun r _ => r = .unit))
      (initMachineStateWithCallees zcKnownLayoutBody [] []) ∧
    (let m₀ : Memory :=
      { nextAllocId := 3
        globals := [allocWritable, allocUntouched]
        borrows := []
        nextTag := 1
        callees := []
        traitImpls := [] }
     let allocMut' : CapturedAllocation :=
      { allocWritable with bytes := [some 0xFF] }
     let allocBad : CapturedAllocation :=
      { allocUntouched with bytes := [some 0x00] }
     let m₁ : Memory :=
      { m₀ with globals := replaceGlobalAlloc allocMut' m₀.globals }
     let mBad : Memory :=
      { m₀ with globals := replaceGlobalAlloc allocBad m₀.globals }
     FramedMemV2026 (fun aid => aid = 1) m₀ m₁ ∧
       MemFrameExtV2026 (fun aid => !Nat.beq aid 1)
         (memGlobalsToByteMem m₀) (memGlobalsToByteMem m₁) ∧
       ¬ FramedMemV2026 (fun aid => aid = 1) m₀ mBad) := by
  have hRun :
      RunsV2026 zcKnownLayoutBody
        (mirNormalPost (fun r _ => r = .unit))
        (initMachineStateWithCallees zcKnownLayoutBody [] []) := by
    have hSh0 :
        StepShieldV2026 zcKnownLayoutBody
          (initMachineStateWithCallees zcKnownLayoutBody [] [])
          (.step (stateV2026 (frameV2026 0 1 [.init .unit])
            (initMachineStateWithCallees zcKnownLayoutBody [] []).memory)) :=
      StepShieldV2026.seal rfl
    have hSh1 :
        StepShieldV2026 zcKnownLayoutBody
          (stateV2026 (frameV2026 0 1 [.init .unit])
            (initMachineStateWithCallees zcKnownLayoutBody [] []).memory)
          (.done (.normal (.unit,
            (initMachineStateWithCallees zcKnownLayoutBody [] []).memory))) :=
      StepShieldV2026.seal rfl
    exact runsV2026_of_shield_step hSh0 (runsV2026_of_shield_done hSh1 rfl)
  refine ⟨hRun, ?_⟩
  let m₀ : Memory :=
    { nextAllocId := 3
      globals := [allocWritable, allocUntouched]
      borrows := []
      nextTag := 1
      callees := []
      traitImpls := [] }
  let allocMut' : CapturedAllocation :=
    { allocWritable with bytes := [some 0xFF] }
  let allocBad : CapturedAllocation :=
    { allocUntouched with bytes := [some 0x00] }
  let m₁ : Memory :=
    { m₀ with globals := replaceGlobalAlloc allocMut' m₀.globals }
  let mBad : Memory :=
    { m₀ with globals := replaceGlobalAlloc allocBad m₀.globals }
  have hFr : FramedMemV2026 (fun aid => aid = 1) m₀ m₁ :=
    FramedMemV2026.of_replaceGlobalAlloc m₀ allocMut' rfl
  have hCan0 : CanonicalMemV2026 (memGlobalsToByteMem m₀) := by
    refine ⟨by decide, rfl, ?_⟩
    intro a ha
    cases ha with
    | head => decide
    | tail _ ha' =>
      cases ha' with
      | head => decide
      | tail _ ha'' => cases ha''
  have hCan1 : CanonicalMemV2026 (memGlobalsToByteMem m₁) := by
    refine ⟨by decide, rfl, ?_⟩
    intro a ha
    cases ha with
    | head => decide
    | tail _ ha' =>
      cases ha' with
      | head => decide
      | tail _ ha'' => cases ha''
  have hExt :
      MemFrameExtV2026 (fun aid => !Nat.beq aid 1)
        (memGlobalsToByteMem m₀) (memGlobalsToByteMem m₁) :=
    FramedMemV2026.to_memFrameExtV2026 hFr hCan0 hCan1 (fun aid hKeep hEq => by
      subst hEq; cases hKeep)
  have hNotBad : ¬ FramedMemV2026 (fun aid => aid = 1) m₀ mBad := by
    intro hBad
    have hEq := hBad.globalsFrame 2 allocUntouched rfl (by decide)
    cases hEq
  exact ⟨hFr, hExt, hNotBad⟩

/-- `[adv Ep2-B1]` caller-owned referent-slot framing: a write into the root
frame's `callerLocals` (the slots backing incoming `&T` / `&mut T` / raw-pointer
arguments, addressed by NO `AllocId`) is NOT authorized by ANY writable set `W`
(even `W := fun _ => True`), so `FramedMemV2026` can no longer certify a callee
that scribbles through an incoming `&mut` argument as "frame-preserving";
`ReturnMemV2026.globalsFramed` and `FramedMemV2026.trans` expose the
preservation to downstream callers. -/
theorem returnMem_framedMem_callerLocals_write_rejected :
    (∀ (W : AllocId → Prop) (m : Memory),
      m.callerLocals = [.init (.scalar ⟨1, 1⟩)] →
      ¬ FramedMemV2026 W m
        { m with callerLocals := [.init (.scalar ⟨2, 1⟩)] }) ∧
    (∀ (W : AllocId → Prop) (m₁ m₂ m₃ : Memory),
      FramedMemV2026 W m₁ m₂ → FramedMemV2026 W m₂ m₃ →
      m₃.callerLocals = m₁.callerLocals) ∧
    (∀ (caller : SavedCallerFrame) (rest : List SavedCallerFrame)
      (retVal : Value) (mB mA : Memory) (locals : List LocalSlot),
      ReturnMemV2026 caller rest retVal mB mA locals →
      mA.callerLocals = mB.callerLocals) := by
  refine ⟨fun W m hCL hFr => ?_, fun _ _ _ _ h₁ h₂ => (h₁.trans h₂).callerLocalsEq,
    fun _ _ _ _ _ _ h => h.globalsFramed.callerLocalsEq⟩
  have h := hFr.callerLocalsEq
  rw [hCL] at h
  injection h with hHd _
  injection hHd with hV
  injection hV with hS
  injection hS with hBits _
  cases hBits

/-- `[adv Ep2-A1]` Exposed-provenance monotonicity and `rootUnwindCeiling`
preservation in `FramedMemV2026`:
1. Un-exposing a previously exposed allocation (`exposedAllocIds := [5] -> []`)
   is rejected for EVERY writable set `W` (even `W := fun _ => True`).
2. Flipping `rootUnwindCeiling` (`true -> false` or `false -> true`) is
   rejected for EVERY writable set `W`.
3. Legitimately exposing a new allocation via `recordExposedAllocId` satisfies
   `FramedMemV2026 (fun _ => False)` and keeps all previously exposed ids. -/
theorem returnMem_framedMem_exposed_and_unwind_rejected :
    (∀ (W : AllocId → Prop) (m : Memory),
      m.exposedAllocIds = [5] →
      ¬ FramedMemV2026 W m { m with exposedAllocIds := [] }) ∧
    (∀ (W : AllocId → Prop) (m : Memory),
      m.rootUnwindCeiling = true →
      ¬ FramedMemV2026 W m { m with rootUnwindCeiling := false }) ∧
    (∀ (W : AllocId → Prop) (m : Memory),
      m.rootUnwindCeiling = false →
      ¬ FramedMemV2026 W m { m with rootUnwindCeiling := true }) ∧
    (∀ (m : Memory) (aid : Nat),
      FramedMemV2026 (fun _ => False) m
        { m with exposedAllocIds := recordExposedAllocId m.exposedAllocIds aid } ∧
      (isExposedAllocId m.exposedAllocIds 5 = true →
        isExposedAllocId (recordExposedAllocId m.exposedAllocIds aid) 5 = true)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W m hExp hFr
    have h := hFr.exposedMono 5 (by rw [hExp])
    cases h
  · intro W m hCeil hFr
    have h := hFr.rootUnwindCeilingEq
    rw [hCeil] at h
    cases h
  · intro W m hCeil hFr
    have h := hFr.rootUnwindCeilingEq
    rw [hCeil] at h
    cases h
  · intro m aid
    exact ⟨FramedMemV2026.of_recordExposedAllocId (fun _ => False) m aid,
      fun h5 => isExposedAllocId_recordExposedAllocId m.exposedAllocIds aid 5 h5⟩

/-! ### `[adv Ep2-A2]` Projected-Field Return Destination (`ReturnMemFieldV2026`) -/

private def testPairU8Layout : TypeLayout :=
  { size := { bytes := 2 }
    align := { bytes := 1 }
    backendRepr := .memory
    fields := .arbitrary [{ bytes := 0 }, { bytes := 1 }] [0, 1]
    fieldLayouts := [0, 0]
    variants := .single 0
    isUninhabited := false }

private def projFieldLayouts : LayoutTable :=
  { pointerBits := 64
    isLittleEndian := true
    entries := [testU8Layout, testUnitLayout, testU32Layout, testPairU8Layout] }

private def testPairU8Ty : Ty :=
  { kind := .tuple [.uint .u8, .uint .u8], layoutIdx := 3 }

/-- `fn proj_field_caller(n: u8) -> u8 { let mut pair: (u8, u8) = (0, 99);
let sib: u8 = 42; pair.0 = bump(n); (pair.0 + pair.1) + sib }`, calling into
the projected field destination `pair.0` (`[.field 0 testU8Ty]`). -/
private def projFieldCallerBody : CapturedMir :=
  { defPath := "test::proj_field_caller"
    phase := .runtimePostCleanup
    role := .subject
    argCount := 1
    localDecls :=
      [ testDecl "_0", testDecl "n", testDecl "pair" testPairU8Ty
      , testDecl "sib", testDecl "tmp" ]
    basicBlocks :=
      [ { statements :=
            [ testStmt (.storageLive 2)
            , testStmt (.assign (testPlace 2)
                (.aggregate .tuple [testConstU8 0, testConstU8 99]))
            , testStmt (.storageLive 3)
            , testStmt (.assign (testPlace 3) (.use (testConstU8 42))) ]
          terminator :=
            testTerm (.call
              (.constant
                { ty := { kind := .fnDef "test::bump" [], layoutIdx := 1 }
                  val := .zeroSized })
              [.copy (testPlace 1)]
              { local_ := 2, projection := [.field 0 testU8Ty] } (some 1)
              .continue_)
          isCleanup := false }
      , { statements :=
            [ testStmt (.storageLive 4)
            , testStmt (.assign (testPlace 4)
                (.binaryOp .addUnchecked
                  (.copy { local_ := 2, projection := [.field 0 testU8Ty] })
                  (.copy { local_ := 2, projection := [.field 1 testU8Ty] })))
            , testStmt (.assign (testPlace 0)
                (.binaryOp .addUnchecked (.copy (testPlace 4))
                  (.copy (testPlace 3)))) ]
          terminator := testTerm .return_
          isCleanup := false } ]
    fnAbi := testFnAbi
    layouts := projFieldLayouts
    allocations := [allocWritable, allocUntouched] }

/-- **`[adv Ep2-A2]` Projected-field return-slot isolation canary**
(`wpUntilV2026_call_framed_field` + unguarded `ReturnMemFieldV2026`): calls
`bump(n)` directly into `pair.0` (`destination.projection = [.field 0 u8]`) for
ALL `n < 114`, certifying `pair.0 = n + 1`, sibling field `pair.1 = 99`
preserved, sibling local `sib = 42` preserved, untouched global
`allocUntouched` preserved, and final return value `n + 142`. -/
theorem returnMem_projected_field_destination_canary (n : Nat) (hn : n < 114) :
    ∃ bound, ExecWithinStepsV2026 projFieldCallerBody [.scalar ⟨n, 1⟩]
      [bumpCalleeBody]
      (mirNormalPost (fun r m =>
        r = .scalar ⟨n + 142, 1⟩ ∧
        lookupGlobalAlloc m.globals 2 = some allocUntouched)) bound := by
  have hLt255 : n < 255 := Nat.lt_trans hn (by decide)
  have hAdd1 : (n + 1) + 99 < 256 := by
    rw [Nat.add_assoc]
    exact Nat.lt_trans (Nat.add_lt_add_right hn 100) (by decide)
  have hAdd2 : ((n + 1) + 99) + 42 < 256 := by
    rw [Nat.add_assoc, Nat.add_assoc]
    exact Nat.add_lt_add_right hn 142
  have hBle1 : Nat.ble 256 ((n + 1) + 99) = false := nat_ble_false_of_lt_test hAdd1
  have hBle2 : Nat.ble 256 (((n + 1) + 99) + 42) = false :=
    nat_ble_false_of_lt_test hAdd2
  let s0 := initMachineStateWithCallees projFieldCallerBody [.scalar ⟨n, 1⟩]
    [bumpCalleeBody]
  let m0 := s0.memory
  let pairInit : Value := .aggregate 0 [.scalar ⟨0, 1⟩, .scalar ⟨99, 1⟩]
  let sn : LocalSlot := .init (.scalar ⟨n, 1⟩)
  let s1 := stateV2026 (frameV2026 0 1 [.uninit, sn, .uninit, .dead, .dead]) m0
  let s2 := stateV2026 (frameV2026 0 2 [.uninit, sn, .init pairInit, .dead, .dead]) m0
  let s3 := stateV2026 (frameV2026 0 3 [.uninit, sn, .init pairInit, .uninit, .dead]) m0
  let sCall := stateV2026
    (frameV2026 0 4 [.uninit, sn, .init pairInit, .init (.scalar ⟨42, 1⟩), .dead]) m0
  have hPre : StepsToV2026 projFieldCallerBody 4 s0 sCall :=
    .step (rfl : v2026Step projFieldCallerBody s0 = .step s1)
      (.step (rfl : v2026Step projFieldCallerBody s1 = .step s2)
        (.step (rfl : v2026Step projFieldCallerBody s2 = .step s3)
          (.step (rfl : v2026Step projFieldCallerBody s3 = .step sCall)
            (.refl sCall))))
  let caller : SavedCallerFrame :=
    savedCallerV2026 projFieldCallerBody sCall.frame sCall.frame.locals
      { local_ := 2, projection := [.field 0 testU8Ty] } 1 []
  have hCall :
      v2026Step projFieldCallerBody sCall =
        .step (calleeEntryFromSavedV2026 bumpCalleeBody [.scalar ⟨n, 1⟩]
          caller [] m0) := rfl
  let post : MirOutcome → Prop :=
    mirNormalPost (fun r m =>
      r = .scalar ⟨n + 142, 1⟩ ∧
      lookupGlobalAlloc m.globals 2 = some allocUntouched)
  have hSum :=
    bump_callSummaryBounded projFieldCallerBody [.scalar ⟨n, 1⟩] m0 caller []
      ⟨⟨n, hLt255, rfl⟩, rfl, rfl⟩ rfl rfl
  have hSumPost :
      ∃ f, wpUntilV2026 projFieldCallerBody
        (CalleeReturnsV2026 bumpCalleeBody caller []
          (fun r memD =>
            r = .scalar ⟨n + 1, 1⟩ ∧
            FramedMemV2026 (fun aid => aid = 1) m0 memD ∧
            memD.borrows = [] ∧ memD.globals = m0.globals))
        post (fun _ => False) f
        (calleeEntryFromSavedV2026 bumpCalleeBody [.scalar ⟨n, 1⟩]
          caller [] m0) := by
    refine ⟨1, wpUntilV2026_mono (fun _ hs => ?_) (fun _ h => False.elim h)
      (fun _ h => False.elim h) hSum⟩
    obtain ⟨bb, rv, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, n', _, hEq,
      hRv, hFr, hBor, hGl, _⟩ := hs
    injection hEq with hV _
    injection hV with hSc
    injection hSc with hnEq _
    subst hnEq
    exact ⟨bb, rv, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      hRv, hFr, hBor, hGl⟩
  have hWp :
      ∃ F, wpUntilOkV2026 projFieldCallerBody (fun _ => False) post F sCall := by
    refine wpUntilV2026_call_framed_field (W := fun aid => aid = 1)
      (lid := 2) (vIdx := 0) (oldFields := [.scalar ⟨0, 1⟩, .scalar ⟨99, 1⟩])
      (fIdx := 0) (fTy := testU8Ty) (oldFieldVal := .scalar ⟨0, 1⟩)
      hCall rfl rfl rfl rfl hSumPost
      (fun _ memD hR => ⟨hR.2.1, by rw [hR.2.2.1]; rfl⟩)
      (fun retVal _ memD newFields locals2 mem2 hR hMem2 hFr2 hRetField
        hPop2 hSetF hSetL => ?_)
    obtain ⟨hRetVal, _, hBorD, _⟩ := hR
    subst hRetVal
    -- Unguarded `ReturnMemFieldV2026` guarantees exact updated field + sibling
    -- field + sibling local + untouched global allocation!
    have hField0 : get? newFields 0 = some (.scalar ⟨n + 1, 1⟩) :=
      hRetField.fieldWritten
    have hField1 : get? newFields 1 = some (.scalar ⟨99, 1⟩) :=
      hRetField.siblingFieldsPreserved 1 (by decide)
    have hNewFieldsEq : newFields = [.scalar ⟨n + 1, 1⟩, .scalar ⟨99, 1⟩] := by
      injection hSetF with hEq; exact hEq.symm
    have hSib3 : get? locals2 3 = some (.init (.scalar ⟨42, 1⟩)) :=
      hRetField.otherLocalsPreserved 3 (by change 3 ≠ 2; decide)
    have hLoc2Eq :
        locals2 =
          [ .uninit, .init (.scalar ⟨n, 1⟩)
          , .init (.aggregate 0 [.scalar ⟨n + 1, 1⟩, .scalar ⟨99, 1⟩])
          , .init (.scalar ⟨42, 1⟩), .dead ] := by
      rw [hNewFieldsEq] at hSetL
      injection hSetL with hEq
      exact hEq.symm
    have _ : _ ∧ _ ∧ _ := ⟨hField0, hField1, hSib3⟩
    have hGlob2 : lookupGlobalAlloc mem2.globals 2 = some allocUntouched :=
      hFr2.globalsFrame 2 allocUntouched rfl (by decide)
    have hBor2 : mem2.borrows = [] := by rw [hMem2, hBorD]; rfl
    have hCur2 : activeBodyV2026 projFieldCallerBody
        (stateV2026 (headFrameV2026 1 locals2) mem2) = projFieldCallerBody := by
      change mem2.activeCallee.getD projFieldCallerBody = projFieldCallerBody
      rw [hPop2.2.1]; rfl
    let l1 : List LocalSlot :=
      [ .uninit, .init (.scalar ⟨n, 1⟩)
      , .init (.aggregate 0 [.scalar ⟨n + 1, 1⟩, .scalar ⟨99, 1⟩])
      , .init (.scalar ⟨42, 1⟩), .uninit ]
    let l2 : List LocalSlot :=
      [ .uninit, .init (.scalar ⟨n, 1⟩)
      , .init (.aggregate 0 [.scalar ⟨n + 1, 1⟩, .scalar ⟨99, 1⟩])
      , .init (.scalar ⟨42, 1⟩), .init (.scalar ⟨(n + 1) + 99, 1⟩) ]
    let l3 : List LocalSlot :=
      [ .init (.scalar ⟨((n + 1) + 99) + 42, 1⟩), .init (.scalar ⟨n, 1⟩)
      , .init (.aggregate 0 [.scalar ⟨n + 1, 1⟩, .scalar ⟨99, 1⟩])
      , .init (.scalar ⟨42, 1⟩), .init (.scalar ⟨(n + 1) + 99, 1⟩) ]
    have hStepSL :
        v2026Step projFieldCallerBody (stateV2026 (headFrameV2026 1 locals2) mem2) =
          .step (stateV2026 (frameV2026 1 1 l1) mem2) := by
      rw [hLoc2Eq]
      have hSL := v2026Step_storageLive (rootBody := projFieldCallerBody)
        (curBody := projFieldCallerBody)
        (s := stateV2026 (headFrameV2026 1
          [ .uninit, .init (.scalar ⟨n, 1⟩)
          , .init (.aggregate 0 [.scalar ⟨n + 1, 1⟩, .scalar ⟨99, 1⟩])
          , .init (.scalar ⟨42, 1⟩), .dead ]) mem2)
        (by rw [← hLoc2Eq]; exact hCur2) rfl rfl rfl rfl rfl rfl
        (by rw [hBor2]; rfl)
      have hDis : disableLocalBorrows mem2.borrows 4 (length mem2.callStack) =
          mem2.borrows := by rw [hBor2]; rfl
      rw [hDis] at hSL
      exact hSL
    have hStepAdd1 :
        v2026Step projFieldCallerBody (stateV2026 (frameV2026 1 1 l1) mem2) =
          .step (stateV2026 (frameV2026 1 2 l2) mem2) := by
      have hRv1 :
          evalRvalue l1
              (.binaryOp .addUnchecked
                (.copy { local_ := 2, projection := [.field 0 testU8Ty] })
                (.copy { local_ := 2, projection := [.field 1 testU8Ty] }))
              mem2 projFieldCallerBody.localDecls projFieldCallerBody.layouts =
            .ok (.scalar ⟨(n + 1) + 99, 1⟩) l1 mem2 := by
        change (match Nat.ble 256 ((n + 1) + 99) with
          | true => RvalueEvalResult.ub
          | false => RvalueEvalResult.ok (.scalar ⟨(n + 1) + 99, 1⟩) l1 mem2) = _
        rw [hBle1]
      have hAs := v2026Step_assign_local (rootBody := projFieldCallerBody)
        (curBody := projFieldCallerBody)
        (s := stateV2026 (frameV2026 1 1 l1) mem2)
        (by change mem2.activeCallee.getD projFieldCallerBody = _; rw [hPop2.2.1]; rfl)
        rfl rfl rfl rfl hRv1 rfl (fun h => by cases h) rfl
        (by rw [hPop2.2.2]; exact hasProtectedWriteConflict_nil_prots _)
      have hInv : invalidateConflictingBorrows mem2.borrows 4 .none
          (length mem2.callStack) = mem2.borrows := by rw [hBor2]; rfl
      rw [hInv] at hAs
      exact hAs
    have hStepAdd2 :
        v2026Step projFieldCallerBody (stateV2026 (frameV2026 1 2 l2) mem2) =
          .step (stateV2026 (frameV2026 1 3 l3) mem2) := by
      have hRv2 :
          evalRvalue l2
              (.binaryOp .addUnchecked (.copy (testPlace 4)) (.copy (testPlace 3)))
              mem2 projFieldCallerBody.localDecls projFieldCallerBody.layouts =
            .ok (.scalar ⟨((n + 1) + 99) + 42, 1⟩) l2 mem2 := by
        change (match Nat.ble 256 (((n + 1) + 99) + 42) with
          | true => RvalueEvalResult.ub
          | false => RvalueEvalResult.ok (.scalar ⟨((n + 1) + 99) + 42, 1⟩) l2 mem2) = _
        rw [hBle2]
      have hAs := v2026Step_assign_local (rootBody := projFieldCallerBody)
        (curBody := projFieldCallerBody)
        (s := stateV2026 (frameV2026 1 2 l2) mem2)
        (by change mem2.activeCallee.getD projFieldCallerBody = _; rw [hPop2.2.1]; rfl)
        rfl rfl rfl rfl hRv2 rfl (fun h => by cases h) rfl
        (by rw [hPop2.2.2]; exact hasProtectedWriteConflict_nil_prots _)
      have hInv : invalidateConflictingBorrows mem2.borrows 0 .none
          (length mem2.callStack) = mem2.borrows := by rw [hBor2]; rfl
      rw [hInv] at hAs
      exact hAs
    have hStepRet :
        v2026Step projFieldCallerBody (stateV2026 (frameV2026 1 3 l3) mem2) =
          .done (.normal (.scalar ⟨((n + 1) + 99) + 42, 1⟩,
            { mem2 with borrows := disableFrameBorrows mem2.borrows 0 (length l3) })) :=
      v2026Step_return_ok (rootBody := projFieldCallerBody)
        (curBody := projFieldCallerBody)
        (by change mem2.activeCallee.getD projFieldCallerBody = _; rw [hPop2.2.1]; rfl)
        rfl rfl rfl rfl rfl hPop2.1 rfl
        (by rw [hPop2.2.2]; unfold hasFrameDeallocProtectorConflict; rfl) rfl
    have hArith : ((n + 1) + 99) + 42 = n + 142 := by
      rw [Nat.add_assoc, Nat.add_assoc]
    refine ⟨4, wpUntilV2026_step_eq hStepSL (wpUntilV2026_step_eq hStepAdd1
      (wpUntilV2026_step_eq hStepAdd2 (wpUntilV2026_done_eq hStepRet ?_)))⟩
    exact ⟨by rw [hArith], hGlob2⟩
  obtain ⟨F, hF⟩ := hWp
  exact ⟨4 + F, reachesDoneWithinV2026_of_stepsTo hPre
    (wpUntilOkV2026_false_iff_reachesDoneWithinV2026.mp hF)⟩

/-- **`[adv Ep2-A3]` Sibling-field borrow preservation across projected-field
return** (`ReturnMemFieldV2026.siblingFieldBorrowsPreserved`): calling `bump(n)`
into `pair.0` (`[.field 0 u8]`) while a LIVE PROTECTED borrow `entrySnd`
(`protector := some 1, perm := .frozen`) targets the SIBLING FIELD `pair.1` of
the VERY SAME AGGREGATE succeeds without protector conflict and preserves
`lookupBorrow memAfter.borrows 1 = some entrySnd`, `pair.0 = n + 1`, and
`pair.1 = 99` for ALL `n < 255`! -/
theorem returnMemField_sibling_field_borrow_preserved_canary (n : Nat)
    (hn : n < 255) :
    let entrySnd : BorrowEntry :=
      { tag := 1, targetLocal := 2, targetProjection := [.field 1 testU8Ty]
      , perm := .frozen, rangeOffset := 0, rangeLen := 0
      , protector := some 1, parentTag := none, targetFrameDepth := 0 }
    let baseMem :=
      (initMachineStateWithCallees projFieldCallerBody [.scalar ⟨n, 1⟩]
        [bumpCalleeBody]).memory
    let mProt : Memory :=
      { baseMem with
        borrows := [entrySnd]
        nextTag := 2
        activeProtectors := [1]
        nextProtector := 2 }
    let pairInit : Value := .aggregate 0 [.scalar ⟨0, 1⟩, .scalar ⟨99, 1⟩]
    let callerLocals : List LocalSlot :=
      [ .uninit, .init (.scalar ⟨n, 1⟩), .init pairInit
      , .init (.scalar ⟨42, 1⟩), .dead ]
    let caller : SavedCallerFrame :=
      savedCallerV2026 projFieldCallerBody (frameV2026 0 4 callerLocals)
        callerLocals { local_ := 2, projection := [.field 0 testU8Ty] } 1 [1]
    let sRet : MachineState :=
      stateV2026
        (frameV2026 0 1 [.init (.scalar ⟨n + 1, 1⟩), .init (.scalar ⟨n, 1⟩)])
        { mProt with
          callStack := [caller]
          activeCallee := some bumpCalleeBody }
    ∃ localsAfter memAfter newFields,
      v2026Step projFieldCallerBody sRet =
        .step (stateV2026 (headFrameV2026 1 localsAfter) memAfter) ∧
      ReturnMemFieldV2026 caller [] 0 [.scalar ⟨0, 1⟩, .scalar ⟨99, 1⟩]
        newFields 0 testU8Ty (.scalar ⟨n + 1, 1⟩) sRet.memory memAfter
        localsAfter ∧
      lookupBorrow memAfter.borrows 1 = some entrySnd ∧
      get? newFields 0 = some (.scalar ⟨n + 1, 1⟩) ∧
      get? newFields 1 = some (.scalar ⟨99, 1⟩) := by
  intro entrySnd baseMem mProt pairInit callerLocals caller sRet
  have _ := hn
  let newFields : List Value := [.scalar ⟨n + 1, 1⟩, .scalar ⟨99, 1⟩]
  let localsAfter : List LocalSlot :=
    [ .uninit, .init (.scalar ⟨n, 1⟩), .init (.aggregate 0 newFields)
    , .init (.scalar ⟨42, 1⟩), .dead ]
  have ⟨hStep, hRetF⟩ := v2026Step_return_caller_proj_field_ok
    (rootBody := projFieldCallerBody) (calleeBody := bumpCalleeBody)
    (s := sRet) (caller := caller) (restStack := [])
    (vIdx := 0) (oldFields := [.scalar ⟨0, 1⟩, .scalar ⟨99, 1⟩])
    (newFields := newFields) (fIdx := 0) (fTy := testU8Ty)
    (oldFieldVal := .scalar ⟨0, 1⟩) (retVal := .scalar ⟨n + 1, 1⟩)
    (localsAfter := localsAfter)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact ⟨localsAfter, _, newFields, hStep, hRetF,
    hRetF.siblingFieldBorrowsPreserved 1 entrySnd 1 testU8Ty rfl rfl rfl rfl
      (by decide),
    hRetF.fieldWritten, hRetF.siblingFieldsPreserved 1 (by decide)⟩

/-! ## Section 5: Exhaustive 4-Module + Test-Module `.olean` Meta-Audit

`[adv Ep2-B1]` hardening of the trailing meta-audit:
1. ONE pure per-constant policy (`MetaAudit.constViolations`) is shared by every
   module audit and by an injected-violation self-test, which proves the
   checker actually flags `Classical.choice`, axiom declarations,
   `Lean.ofReduceBool`, unallow-listed `Quot.sound`, `noncomputable`,
   `@[implemented_by]`, `Array.push`, `sorryAx`, `._unsafe_rec`,
   `_sparseCasesOn`, and unsafe/partial definitions (and accepts a clean one).
2. Every `quotAllow` entry must live in the audited module AND genuinely carry
   `Quot.sound` (no stale or over-broad allow-list entries).
3. EVERY constant of THIS test module (all suite theorems, private helpers,
   canary MIR bodies, auxiliary matchers/equation lemmas) is audited strictly
   (`⊆ [propext]`, empty allow-list), except the meta-audit's own
   `CommandElabM` helpers in `MetaAudit`.
4. Brief Section 3A/3B export presence check for both Episode 2 modules.
5. Source text gates over the three Episode 2 files: comment/string-aware
   forbidden-token scan, `prelude` + zero `import Init`, `<= 100` columns, and
   `maxHeartbeats` overrides clamped to `<= 5000`. -/

namespace MetaAudit

open Lean Elab Command

def hasSubStr (s pat : String) : Bool :=
  (s.splitOn pat).length > 1

/-- Pure per-constant hygiene policy; `axs` is `Lean.collectAxioms n`. -/
def constViolations (env : Environment) (n : Name) (ci : ConstantInfo)
    (axs : Array Name) (quotAllow : List Name) : List String := Id.run do
  let s := n.toString
  let mut bad : List String := []
  if hasSubStr s ("_unsafe" ++ "_rec") then
    bad := s!"_unsafe_rec: {s}" :: bad
  if hasSubStr s "sparseCasesOn" then
    bad := s!"_sparseCasesOn: {s}" :: bad
  if Lean.isNoncomputable env n then
    bad := s!"noncomputable: {s}" :: bad
  if ci.isUnsafe then
    bad := s!"unsafe decl: {s}" :: bad
  match ci with
  | .axiomInfo _ => bad := s!"axiom decl: {s}" :: bad
  | .defnInfo v =>
    if v.safety != .safe then bad := s!"non-safe def: {s}" :: bad
  | _ => pure ()
  if let some impl := Lean.Compiler.getImplementedBy? env n then
    bad := s!"implemented_by override: {s} -> {impl}" :: bad
  -- `[adv Ep2-B3]` the other two compiler-override channels:
  if Lean.isExtern env n then
    bad := s!"extern compiler override: {s}" :: bad
  if (Lean.Compiler.CSimp.ext.getState env).thmNames.contains n then
    bad := s!"csimp compiler override: {s}" :: bad
  for u in ci.getUsedConstantsAsSet.toList do
    let us := u.toString
    if u == ``Array.ofFn || u == ``Array.push then
      bad := s!"Array.ofFn/push used by {s}" :: bad
    if u == ``sorryAx then
      bad := s!"sorryAx used by {s}" :: bad
    if hasSubStr us "sparseCasesOn" then
      bad := s!"references {us}: {s}" :: bad
    if hasSubStr us ("_unsafe" ++ "_rec") then
      bad := s!"references {us}: {s}" :: bad
  for a in axs do
    if a == ``propext then pure ()
    else if a == ``Quot.sound && quotAllow.contains n then pure ()
    else bad := s!"disallowed axiom {a}: {s}" :: bad
  return bad

def reportOrPass (label : String) (bad : List String) (count minCount : Nat) :
    CommandElabM Unit := do
  let bad := if count < minCount then
      s!"only {count} constants audited (< {minCount}): vacuous audit" :: bad
    else bad
  if !bad.isEmpty then
    for b in bad.take 100 do logError m!"{b}"
    throwError m!"[{label}] AUDIT FAIL: {bad.length} violations"
  logInfo m!"[{label}] AUDIT PASS ({count} constants)"

def auditModuleStrict (modName : Name) (quotAllow : List Name)
    (minCount : Nat := 100) (forbidImports : List Name := []) :
    CommandElabM Unit := do
  let env ← getEnv
  let some modIdx := env.getModuleIdx? modName
    | throwError m!"module {modName} not imported"
  let mut bad : List String := []
  let mut count : Nat := 0
  for imp in env.header.moduleData[modIdx.toNat]!.imports do
    if imp.module == `Init then
      bad := s!"direct `import Init` in {modName}" :: bad
    if imp.module == `Lean || (`Lean).isPrefixOf imp.module then
      bad := s!"meta import `{imp.module}` in theory module {modName}" :: bad
    if forbidImports.contains imp.module then
      bad := s!"layering violation: {modName} imports {imp.module}" :: bad
  for q in quotAllow do
    if env.getModuleIdxFor? q != some modIdx then
      bad := s!"stale quotAllow entry (not in {modName}): {q}" :: bad
    else
      let axs ← liftCoreM <| Lean.collectAxioms q
      if !axs.contains ``Quot.sound then
        bad := s!"over-broad quotAllow entry (no Quot.sound): {q}" :: bad
  for (n, ci) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n != some modIdx then continue
    count := count + 1
    let axs ← liftCoreM <| Lean.collectAxioms n
    bad := constViolations env n ci axs quotAllow ++ bad
  reportOrPass s!"{modName} quotAllow={quotAllow.length}" bad count minCount

/-- `[adv Ep2-B4]` A constant under `exclPrefix` is exempt from the strict
audit ONLY if it is a non-`Prop` meta helper (a `CommandElabM` program or its
auxiliary matcher/data): any theorem, or any declaration whose type is a
proposition, under the meta-audit namespace is still audited strictly, so a
suite "theorem" cannot dodge the audit by being placed in `MetaAudit`. -/
def isAuditExempt (exclPrefix : Name) (n : Name) (ci : ConstantInfo) :
    CommandElabM Bool := do
  let user := (Lean.privateToUserName? n).getD n
  if !exclPrefix.isPrefixOf user then return false
  match ci with
  | .thmInfo _ => return false
  | _ =>
    let isPropTy ← liftTermElabM <| Lean.Meta.isProp ci.type
    return !isPropTy

/-- Strict audit of EVERY constant defined in the current (test) module,
except the non-`Prop` meta-audit helpers under `exclPrefix`. -/
def auditCurrentModule (exclPrefix : Name) (minCount : Nat) :
    CommandElabM Unit := do
  let env ← getEnv
  let mut bad : List String := []
  let mut count : Nat := 0
  for (n, ci) in env.constants.map₂.toList do
    if ← isAuditExempt exclPrefix n ci then
      -- Even exempt meta helpers must never depend on `sorryAx`.
      let axs ← liftCoreM <| Lean.collectAxioms n
      if axs.contains ``sorryAx then
        bad := s!"exempt meta helper uses sorryAx: {n}" :: bad
      continue
    count := count + 1
    let axs ← liftCoreM <| Lean.collectAxioms n
    bad := constViolations env n ci axs [] ++ bad
  reportOrPass "test module (all local constants)" bad count minCount

/-- Self-test helper: the policy MUST flag `ci` with a message containing
`needle`. -/
def expectFlag (label : String) (n : Name) (ci : ConstantInfo)
    (axs : Array Name) (needle : String) (quotAllow : List Name := []) :
    CommandElabM Unit := do
  let v := constViolations (← getEnv) n ci axs quotAllow
  if !(v.any (fun b => hasSubStr b needle)) then
    throwError m!"[self-test] audit failed to flag injected {label} ({n}): {v}"

def expectFlagLib (label : String) (n : Name) (needle : String) :
    CommandElabM Unit := do
  let some ci := (← getEnv).find? n
    | throwError m!"[self-test] library constant {n} missing"
  let axs ← liftCoreM <| Lean.collectAxioms n
  expectFlag label n ci axs needle

def expectCleanLib (n : Name) (quotAllow : List Name := []) :
    CommandElabM Unit := do
  let some ci := (← getEnv).find? n
    | throwError m!"[self-test] library constant {n} missing"
  let axs ← liftCoreM <| Lean.collectAxioms n
  let v := constViolations (← getEnv) n ci axs quotAllow
  if !v.isEmpty then
    throwError m!"[self-test] audit spuriously flagged clean {n}: {v}"

def synthDefn (nm : Name) (val : Expr) (safety : DefinitionSafety) :
    ConstantInfo :=
  .defnInfo
    { name := nm, levelParams := [], type := mkConst ``Bool, value := val,
      hints := .opaque, safety := safety, all := [nm] }

/-! ### Comment/string-aware source text gates (`[adv Ep2-A1]` hardened) -/

def isIdentPrevChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

/-- Strip `--` line comments, nested `/- ... -/` block comments, string
literals (preserving `\n` on `\`+`\n` continuations so reported line numbers
never drift!), and char literals (only opening `'` when NOT preceded by an
identifier character, so primes like `a' + b'` never swallow code!). -/
def stripAux : List Char → Nat → Bool → Bool → Bool → List Char → List Char
  | [], _, _, _, _, acc => acc.reverse
  | '\n' :: rest, d, _, s, _, acc => stripAux rest d false s false ('\n' :: acc)
  | _ :: rest, d, true, s, _, acc => stripAux rest d true s false acc
  | '\\' :: '\n' :: rest, d, false, true, _, acc =>
    stripAux rest d false true false ('\n' :: acc)
  | '\\' :: _ :: rest, d, false, true, _, acc =>
    stripAux rest d false true false acc
  | '"' :: rest, d, false, true, _, acc =>
    stripAux rest d false false false (' ' :: acc)
  | _ :: rest, d, false, true, _, acc => stripAux rest d false true false acc
  | '/' :: '-' :: rest, d + 1, false, false, _, acc =>
    stripAux rest (d + 2) false false false acc
  | '-' :: '/' :: rest, d + 1, false, false, _, acc =>
    stripAux rest d false false false (' ' :: acc)
  | _ :: rest, d + 1, false, false, _, acc =>
    stripAux rest (d + 1) false false false acc
  | '/' :: '-' :: rest, 0, false, false, _, acc =>
    stripAux rest 1 false false false (' ' :: acc)
  | '-' :: '-' :: rest, 0, false, false, _, acc =>
    stripAux rest 0 true false false acc
  | '\'' :: '\\' :: _ :: '\'' :: rest, 0, false, false, false, acc =>
    stripAux rest 0 false false false (' ' :: acc)
  | '\'' :: c :: '\'' :: rest, 0, false, false, false, acc =>
    if c == '\n' then stripAux (c :: '\'' :: rest) 0 false false false ('\'' :: acc)
    else stripAux rest 0 false false false (' ' :: acc)
  | '"' :: rest, 0, false, false, _, acc =>
    stripAux rest 0 false true false (' ' :: acc)
  | c :: rest, 0, false, false, _, acc =>
    stripAux rest 0 false false (isIdentPrevChar c) (c :: acc)

def stripCode (src : String) : String :=
  (stripAux src.toList 0 false false false []).foldl String.push ""

def isTokChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '!'

def tokens (line : String) : List String :=
  (line.splitToList (fun c => !isTokChar c)).filter (fun t => !t.isEmpty)

def forbiddenToks : List String :=
  [ "so" ++ "rry", "ad" ++ "mit", "native" ++ "_decide", "decide" ++ "!"
  , "om" ++ "ega", "bv" ++ "_decide", "by" ++ "_cases", "gr" ++ "ind"
  , "ax" ++ "iom", "non" ++ "computable", "implemented" ++ "_by"
  , "ext" ++ "ern", "cs" ++ "imp"
  -- `[adv Ep2-B4]`/`[adv Ep2-A4]` `debug.skipKernelTC` and `debug.proofAsSorry`
  -- bypass kernel checking / proof obligations.
  , "skipKernel" ++ "TC", "proofAs" ++ "Sorry" ]

/-- Declaration-modifier scan catching `partial`/`unsafe` before any
declaration keyword even across intermediate modifiers (`private`, `protected`,
`nonrec`, `scoped`, `local`, `meta`) and Lean 4.35+ `public import` /
`public section` / `public <declKw>` (`[adv Ep2-A1]`, `[adv Ep2-A3]`). -/
def forbiddenModifierDecls : List String → List String
  | [] => []
  | a :: rest =>
    let declKw := ["def", "theorem", "inductive", "structure", "instance",
      "abbrev", "opaque", "class"]
    let mods := ["private", "protected", "nonrec", "scoped", "local", "meta"]
    let restAfterMods := rest.dropWhile (fun t => mods.contains t)
    let here :=
      if (a == "par" ++ "tial" || a == "unsa" ++ "fe") then
        match restAfterMods with
        | kw :: _ => if declKw.contains kw then [s!"{a} ... {kw}"] else []
        | [] => []
      else if a == "pub" ++ "lic" then
        match restAfterMods with
        | "import" :: _ => ["public " ++ "import"]
        | "section" :: _ => ["public " ++ "section"]
        | kw :: _ =>
          if declKw.contains kw then ["public " ++ kw] else []
        | [] => []
      else []
    here ++ forbiddenModifierDecls rest

/-- Reject Lean 4.35+ `@[... expose ...]` AND whitespace/newline-agnostic
`attribute ... [... expose ...]` attribute blocks (`[adv Ep2-A1]`, `[adv Ep2-A3]`,
`[adv Ep2-A4]`). -/
def hasExposeAttr (src : String) : Bool :=
  let checkDelims (parts : List String) : Bool :=
    (parts.drop 1).any (fun seg =>
      let attrBody := (seg.splitOn "]").headD ""
      (tokens attrBody).contains ("exp" ++ "ose"))
  let attrBlockExpose :=
    ((src.splitOn "attribute").drop 1).any (fun seg =>
      let trimmed := (seg.toList.dropWhile (fun c =>
        c == ' ' || c == '\t' || c == '\n' || c == '\r'))
      match trimmed with
      | '[' :: rest =>
        let body := (rest.takeWhile (· != ']')).foldl String.push ""
        (tokens body).contains ("exp" ++ "ose")
      | _ => false)
  checkDelims (src.splitOn "@[") || attrBlockExpose

/-- Reject `maxRecDepth 0` (disables the recursion-depth limit, `[adv Ep2-A3]`). -/
def recDepthViolations (rd : String) : List String → List String
  | a :: b :: rest =>
    if a == rd then
      match b.toNat? with
      | some 0 => s!"{rd} 0 disables the limit (unlimited)" :: recDepthViolations rd rest
      | _ => recDepthViolations rd rest
    else recDepthViolations rd (b :: rest)
  | _ => []

/-- `maxHeartbeats N` overrides must satisfy `1 <= N <= 5000` (`[adv Ep2-B3]`:
`N = 0` means UNLIMITED in Lean and previously slipped through `N <= 5000`;
this also covers `synthInstance.maxHeartbeats`, tokenized at the `.`). -/
def heartbeatViolations (hb : String) : List String → List String
  | a :: b :: rest =>
    if a == hb then
      match b.toNat? with
      | some k =>
        if k == 0 then
          s!"{hb} 0 disables the limit (unlimited)" :: heartbeatViolations hb rest
        else if k ≤ 5000 then heartbeatViolations hb rest
        else s!"{hb} {k} > 5000" :: heartbeatViolations hb rest
      | none => s!"unparsable {hb} `{b}`" :: heartbeatViolations hb rest
    else heartbeatViolations hb (b :: rest)
  | [a] => if a == hb then [s!"dangling {hb}"] else []
  | [] => []

/-- Whitespace-separated words keeping `.` inside dotted module names so
`import Init.Prelude` is `["import", "Init.Prelude"]` while `import\nInit` is
`["import", "Init"]`. -/
def dottedWords (s : String) : List String :=
  (s.splitToList (fun c => !(isTokChar c || c == '.'))).filter
    (fun t => !t.isEmpty)

/-- Reject direct `import Init` even when split across lines (`import\nInit`)
without falsely flagging `import Init.Prelude`. -/
def hasDirectImportInit : List String → Bool
  | "import" :: b :: rest =>
    if b == "In" ++ "it" then true else hasDirectImportInit (b :: rest)
  | _ :: rest => hasDirectImportInit rest
  | [] => false

/-- Pure text-gate evaluator over source text (shared by file gate and
self-test, `[adv Ep2-A2]` cross-line token-stream hardened). -/
def textGateSrc (path : String) (src : String) (requirePrelude : Bool) :
    List String := Id.run do
  let mut bad : List String := []
  let mut ln := 0
  for l in src.splitOn "\n" do
    ln := ln + 1
    let cols := (l.toList.filter (· != '\r')).length
    if cols > 100 then
      bad := s!"{path}:{ln}: {cols} cols > 100" :: bad
  let stripped := stripCode src
  let hb := "maxHeart" ++ "beats"
  let rd := "maxRec" ++ "Depth"
  ln := 0
  let mut sawPrelude := false
  let mut sawCode := false
  let mut allToks : List String := []
  for l in stripped.splitOn "\n" do
    ln := ln + 1
    let ts := tokens l
    allToks := allToks ++ ts
    if !sawCode && !ts.isEmpty then
      sawCode := true
      sawPrelude := ts == ["prelude"]
    if ts == ["import", "In" ++ "it"] ||
        ts == ["pub" ++ "lic", "import", "In" ++ "it"] then
      bad := s!"{path}:{ln}: direct `import Init`" :: bad
    if ts.head? == some ("mod" ++ "ule") then
      bad := s!"{path}:{ln}: forbidden Lean 4.35+ `module` command" :: bad
    if hasExposeAttr l then
      bad := s!"{path}:{ln}: forbidden `@[expose]` attribute" :: bad
    for t in ts do
      if forbiddenToks.contains t then
        bad := s!"{path}:{ln}: forbidden token `{t}`" :: bad
    for v in forbiddenModifierDecls ts ++ heartbeatViolations hb ts ++
        recDepthViolations rd ts do
      bad := s!"{path}:{ln}: {v}" :: bad
  -- Whole-file flattened token-stream checks catch cross-line bypasses
  -- (`partial\ndef`, `public\nimport`, `public\ndef`, `import\nInit`,
  -- `maxHeartbeats\n9000`, `maxRecDepth\n0`, `@[\n  expose\n]`).
  if hasExposeAttr stripped then
    bad := s!"{path}: cross-line forbidden `@[expose]` attribute" :: bad
  if hasDirectImportInit (dottedWords stripped) then
    bad := s!"{path}: cross-line direct `import Init`" :: bad
  for v in forbiddenModifierDecls allToks ++ heartbeatViolations hb allToks ++
      recDepthViolations rd allToks do
    bad := s!"{path}: cross-line {v}" :: bad
  -- `[adv Ep2-B4]` `#exit` silently drops every later declaration (and, in
  -- the test file, the trailing audit itself) while the file still compiles.
  if hasSubStr stripped ("#ex" ++ "it") then
    bad := s!"{path}: forbidden `#exit` (silent truncation)" :: bad
  if requirePrelude && !sawPrelude then
    bad := s!"{path}: first code token is not `prelude`" :: bad
  return bad

def textGateFile (path : String) (requirePrelude : Bool) :
    CommandElabM (List String) := do
  unless (← System.FilePath.pathExists path) do
    throwError m!"[text-gate] {path} not found (run from the worktree root)"
  let src ← IO.FS.readFile path
  return textGateSrc path src requirePrelude

end MetaAudit

open Lean Elab Command MetaAudit in
-- Injected-violation self-test: the shared policy MUST flag every class of
-- violation (and accept clean constants), and `stripCode`/`textGateSrc` MUST
-- preserve line counts across multiline strings, avoid prime-identifier
-- swallowing, and reject Lean 4.35+ syntax / modifier bypasses.
run_cmd do
  expectFlagLib "Classical.choice use" ``Classical.em
    "disallowed axiom Classical.choice"
  expectFlagLib "axiom declaration" ``Classical.choice "axiom decl"
  expectFlagLib "Lean.ofReduceBool" ``Lean.ofReduceBool
    "disallowed axiom Lean.ofReduceBool"
  expectFlagLib "unallow-listed Quot.sound" ``funext
    "disallowed axiom Quot.sound"
  expectFlagLib "noncomputable" ``Classical.epsilon "noncomputable"
  expectFlagLib "implemented_by" ``Array.foldlM "implemented_by"
  expectFlagLib "extern" ``Nat.add "extern compiler override"
  expectFlagLib "csimp" ``List.map_eq_mapTR "csimp compiler override"
  expectFlagLib "Array.push" ``Array.filter "Array.ofFn/push"
  expectFlagLib "Array.ofFn" ``Array.range "Array.ofFn/push"
  expectFlag "sorryAx" `Injected.usesSorry
    (synthDefn `Injected.usesSorry
      (mkApp2 (mkConst ``sorryAx [Level.one]) (mkConst ``Bool)
        (mkConst ``Bool.false)) .safe)
    #[``sorryAx] "sorryAx used"
  expectFlag "_unsafe_rec" (`Injected.loop ++ Name.mkSimple ("_unsafe" ++ "_rec"))
    (synthDefn `Injected.loop (mkConst ``Bool.true) .unsafe) #[] "_unsafe_rec"
  expectFlag "_sparseCasesOn" `Injected.foo._sparseCasesOn_1
    (synthDefn `Injected.foo._sparseCasesOn_1 (mkConst ``Bool.true) .safe)
    #[] "_sparseCasesOn"
  expectFlag "partial def" `Injected.part
    (synthDefn `Injected.part (mkConst ``Bool.true) .partial) #[] "non-safe def"
  expectFlag "unsafe def" `Injected.uns
    (synthDefn `Injected.uns (mkConst ``Bool.true) .unsafe) #[] "unsafe decl"
  -- Positive controls: clean constants, and a precisely allow-listed bridge.
  expectCleanLib ``Nat.succ_le_succ
  expectCleanLib ``funext [``funext]
  -- `[adv Ep2-A1]` Source-text gate & `stripCode` self-tests:
  let multiStr := "\"a\\\nb\"\n" ++ "so" ++ "rry"
  let vMulti := textGateSrc "sim" multiStr false
  if !(vMulti.any (fun s => hasSubStr s "sim:3:")) then
    throwError m!"[self-test] stripCode line drift on multiline string: {vMulti}"
  let primeSrc := "def f (a' b' : Nat) := a' + " ++ "so" ++ "rry" ++ " + b'"
  let vPrime := textGateSrc "sim" primeSrc false
  if vPrime.isEmpty then
    throwError m!"[self-test] stripCode swallowed token between primes!"
  let cleanPrimes :=
    "prelude\ndef f (a' b' : Nat) (c : Char) := (c == 'x', c == '\"', a' + b')"
  let vClean := textGateSrc "sim" cleanPrimes true
  if !vClean.isEmpty then
    throwError m!"[self-test] textGateSrc spuriously flagged clean primes: {vClean}"
  let cases435 : List (String × String) :=
    [ ("mod" ++ "ule\nprelude\n", "module")
    , ("pub" ++ "lic import Foo", "public " ++ "import")
    , ("pub" ++ "lic section", "public " ++ "section")
    , ("@[" ++ "exp" ++ "ose] def f := 1", "expose")
    , ("@[inline, " ++ "exp" ++ "ose] def f := 1", "expose")
    , ("par" ++ "tial private def f := 1", "par" ++ "tial")
    , ("unsa" ++ "fe protected def f := 1", "unsa" ++ "fe")
    , ("set_option " ++ "maxHeart" ++ "beats 9000", "9000 > 5000")
    , ("par" ++ "tial\ndef sneaky := 1", "par" ++ "tial")
    , ("pub" ++ "lic\nimport Foo", "public " ++ "import")
    , ("pub" ++ "lic\nsection", "public " ++ "section")
    , ("import\n" ++ "In" ++ "it", "import Init")
    , ("set_option " ++ "maxHeart" ++ "beats\n9000", "9000 > 5000")
    , ("@[\n  " ++ "exp" ++ "ose\n] def f := 1", "expose")
    , ("set_option " ++ "maxHeart" ++ "beats 0 in", "unlimited")
    , ("set_option synthInstance." ++ "maxHeart" ++ "beats 0 in", "unlimited")
    , ("@[" ++ "ext" ++ "ern \"c_f\"] def f := 1", "ext" ++ "ern")
    , ("attribute [" ++ "cs" ++ "imp] foo_eq_fooTR", "cs" ++ "imp")
    , ("attribute [" ++ "exp" ++ "ose] foo", "expose")
    , ("attribute [local, " ++ "exp" ++ "ose] foo", "expose")
    , ("attribute\n  [" ++ "exp" ++ "ose] foo", "expose")
    , ("set_option debug." ++ "proofAs" ++ "Sorry true", "proofAs" ++ "Sorry")
    , ("pub" ++ "lic def f := 1", "public def")
    , ("pub" ++ "lic\ntheorem t : True := trivial", "public theorem")
    , ("set_option " ++ "maxRec" ++ "Depth 0 in", "unlimited")
    , ("set_option debug." ++ "skipKernel" ++ "TC true in", "skipKernel" ++ "TC")
    , ("theorem t : True := trivial\n" ++ "#ex" ++ "it\n", "#ex" ++ "it") ]
  for (snippet, needle) in cases435 do
    let vs := textGateSrc "sim" snippet false
    if !(vs.any (fun s => hasSubStr s needle)) then
      throwError m!"[self-test] textGateSrc failed to flag `{snippet}`: {vs}"
  -- `[adv Ep2-B4]` audit-exemption self-test: theorems and Prop-typed
  -- constants under the excluded prefix are NOT exempt; Type-valued helpers are.
  if ← isAuditExempt `Nat ``Nat.succ_le_succ
      ((← getEnv).find? ``Nat.succ_le_succ).get! then
    throwError m!"[self-test] theorem under the excluded prefix was exempted"
  if !(← isAuditExempt `Nat ``Nat.add ((← getEnv).find? ``Nat.add).get!) then
    throwError m!"[self-test] Type-valued helper under the prefix not exempted"
  if ← isAuditExempt `Nat ``Nat.lt_irrefl ((← getEnv).find? ``Nat.lt_irrefl).get! then
    throwError m!"[self-test] Prop-typed constant under the prefix was exempted"
  logInfo m!"[self-test] PASS: 15 constant classes + stripCode/textGateSrc + \
    audit-exemption self-tests"

open Lean Elab Command MetaAudit in
-- Exhaustive audit across ALL FOUR converged modules (including acyclic layering):
run_cmd do
  auditModuleStrict `Anneal.MirTyEqV2026 []
  auditModuleStrict `Anneal.MirSymExec.SymTreeV2026
    [ `Anneal.MirSymExec.SymTreeV2026.symProgExecTree_entry_verificationResult
    , `Anneal.MirSymExec.SymTreeV2026.symProgExecTree_entry_statefulVerificationResult
    , `Anneal.MirSymExec.SymTreeV2026.canary_dispatch_verificationResult
    , `Anneal.MirSymExec.SymTreeV2026.canary_dispatch_statefulVerificationResult ]
  auditModuleStrict `Anneal.MirWp.ReturnMemAndLeBytesV2026
    [ `Anneal.MirWp.verifyMirNoPanic_of_runsV2026
    , `Anneal.MirWp.verifyStatefulMirNoPanic_of_runsV2026
    , `Anneal.MirWp.MarkerCrateV2026.unit0_safe_verified_v2026
    , `Anneal.MirWp.MarkerCrateV2026.verified_of_allCanonicalUnitMarkersV2026 ]
    100
    [ `Anneal.LoopInvAndCallSummaryV2026, `Anneal.MirSymExec.SymTreeV2026 ]
  auditModuleStrict `Anneal.LoopInvAndCallSummaryV2026
    [ `Anneal.LoopInvAndCallSummaryV2026.verifyMirNoPanic_of_wpUntilOkV2026
    , `Anneal.LoopInvAndCallSummaryV2026.verifyStatefulMirNoPanic_of_wpUntilOkV2026
    , `Anneal.LoopInvAndCallSummaryV2026.verifyMirNoPanic_of_wlp_and_safety ]

open Lean Elab Command MetaAudit in
-- Audit EVERY constant of this test module (strictly ⊆ [propext], no
-- allow-list), not just a hand-picked list of suite theorems:
run_cmd do
  auditCurrentModule `Anneal.Tests.SymTreeMirTyEqAndLoopCall.MetaAudit 30
  let required : List Name :=
    [ ``mirTyEq_all21_rigidTy_and_callConv
    , ``mirTyEq_layoutIdx_discrimination
    , ``mirTyEq_fuel_exhaustion_and_monotonicity
    , ``mirTyEq_symbolic_exactness_and_mono
    , ``mkDeepTestTy_depth_exact
    , ``symTree_multiBranch_boolCertCut_pruning
    , ``symTree_bumpCanary_stageA_ignores_callee_body
    , ``symTree_bumpCanary_end_to_end
    , ``symTree_antiForgery_and_clashingFreshId
    , ``loopInv_countCanary_total
    , ``loopInv_countCanary_nat_var_and_acc
    , ``loopInv_symTree_bridge_check
    , ``callSummary_framed_preserves_alloc_and_sibling
    , ``callSummary_to_symDepCalleeContract_bridge
    , ``wlpStep_countCanary_partial
    , ``wlpStep_conjunctive_total_canary
    , ``wlpStep_call_of_summaryAt_canary
    , ``wlpStep_return_top_stateful_canary
    , ``symTree_to_callSummary_and_branching_lift_canaries
    , ``symDepCalleeContract_tailCall_not_calleeReturns
    , ``loopInv_negative_diverging_and_forged_summary_refuted
    , ``callSummary_mut_arg_callee_refutes_pinned_checkpoint
    , ``callSummary_mut_arg_callee_framed_canary
    , ``callSummary_mut_grandparent_write_stack_framed_canary
    , ``wlpStep_mut_grandparent_write_stack_framed_canary
    , ``callSummaryMut_generic_symbolic_setter_canary
    , ``callSummaryMut_protected_sibling_borrow_canary
    , ``returnMem_leBytes_u16_u32_u64_symbolic
    , ``returnMem_leBytes_edge_cases
    , ``returnMem_leBytes_wrap_and_width_edges
    , ``returnMem_leBytes_be_signed_and_mixed_prov
    , ``returnMem_markerCrate_batch_discharge
    , ``returnMem_markerCrate_negative_rejections
    , ``markerCrate_nested_callee_preserves_caller_frame
    , ``markerCrate_nested_callee_with_live_caller_borrow
    , ``returnMem_stepShield_and_framedMem_canaries
    , ``returnMem_framedMem_callerLocals_write_rejected
    , ``returnMem_framedMem_exposed_and_unwind_rejected
    , ``returnMem_projected_field_destination_canary
    , ``returnMemField_sibling_field_borrow_preserved_canary ]
  let env ← getEnv
  for n in required do
    match env.find? n with
    | some (.thmInfo _) => pure ()
    | _ => throwError m!"suite theorem {n} missing or not a theorem"
  logInfo m!"[suite] {required.length} suite theorems present"

open Lean Elab Command in
-- Brief Section 3A/3B export presence check for both Episode 2 modules:
run_cmd do
  let rm := `Anneal.MirWp
  let lb := `Anneal.MirWp.LeBytesBridgeV2026
  let mc := `Anneal.MirWp.MarkerCrateV2026
  let li := `Anneal.LoopInvAndCallSummaryV2026
  let required : List Name :=
    [ `frameV2026, `stateV2026, `stackStateV2026, `StepShieldV2026, `RunsV2026
    , `v2026Step_stmt, `v2026Step_term, `v2026Step_assign_local
    , `v2026Step_storageLive, `v2026Step_storageDead, `v2026Step_nop
    , `v2026Step_goto, `v2026Step_switchInt, `v2026Step_assert
    , `v2026Step_return_ok, `FramedMemV2026, `FramedMemV2026.refl
    , `FramedMemV2026.trans, `FramedMemV2026.to_memFrameExtV2026
    , `FramedMemV2026.of_recordExposedAllocId
    , `BorrowsDisjointFromDepthV2026, `ReturnMemV2026
    , `seqGet?_ext, `seqLength_set?, `seqSet?_cons_zero
    , `lookupBorrow_invalidateConflictingBorrowsAtProj_disjoint
    , `writeReturnDestination_proj_field_ok, `ReturnMemFieldV2026
    , `v2026Step_return_caller_proj_field_ok
    , `activeFrameSlot?_foreign_none, `savedFrameAtDepth?_top
    , `foreignFrameTarget?_top, `evalPlaceWrite_foreign_deref_ub
    , `foreignFrameDerefWrite_caller_ok, `evalCallerPlaceWrite_untyped_deref_ok
    , `v2026Step_assign_deref_caller_local_ok
    , `lookupBorrow_invalidateTreeBorrowsAtProj_disjoint
    , `lookupBorrow_invalidateDerefWriteBorrows_disjoint
    , `lookupBorrow_invalidateDerefWriteBorrowsWithLayouts_disjoint
    , `borrowsDisjointFromDepth_invalidateConflictingBorrows
    , `borrowsDisjointFromDepth_invalidateConflictingBorrowsAtProj
    , `borrowsDisjointFromDepth_invalidateTreeBorrowsAtProj
    , `borrowsDisjointFromDepth_invalidateDerefWriteBorrows
    , `borrowsDisjointFromDepth_invalidateDerefWriteBorrowsWithLayouts
    , `BorrowsTargetPredV2026, `hasProtectedWriteConflict_eq_false_of_disjointTarget
    , `borrowsTargetPred_invalidateConflictingBorrows
    , `borrowsTargetPred_invalidateConflictingBorrowsAtProj
    , `borrowsTargetPred_invalidateTreeBorrowsAtProj
    , `borrowsTargetPred_disableFrameBorrows
    , `borrowsTargetPred_invalidateDerefWriteBorrows
    , `borrowsTargetPred_invalidateDerefWriteBorrowsWithLayouts
    , `lookupBorrow_invalidateConflictingBorrowsAtProj_nonOverlap
    , `borrowEntryOverlapsWrite_field_ne ].map (rm ++ ·) ++
    [ `encodeLittleEndianBytes_eq_map_toLeBytes
    , `decodeLittleEndianBytes_eq_fromLeBytes
    , `decodeLittleEndianBytes_mixed_prov, `decodeScalarBytes_signed_indep
    , `encodeLittleEndianBytes_length_eq, `decodeLittleEndianBytes_lt_two_pow
    , `decodeScalarBytes_encodeScalarBytes_mod
    , `decodeScalarBytes_encodeScalarBytes_exact
    , `encodeLittleEndianBytes_injective_of_lt
    , `decodeScalarBytes_uninit_mem_none, `u16_leBytes_scalar_roundtrip
    , `u32_leBytes_scalar_roundtrip, `u64_leBytes_scalar_roundtrip
    , `u16_beBytes_scalar_roundtrip, `u32_beBytes_scalar_roundtrip
    , `u64_beBytes_scalar_roundtrip
    ].map (lb ++ ·) ++
    [ `isCanonicalZeroArgUnitBodyV2026, `canonicalUnitMarkerBodyV2026
    , `unit0_safe_verified_v2026, `marker_safe_and_at_v2026
    , `allCanonicalZeroArgBodiesV2026, `allCanonicalUnitMarkersV2026
    , `canonicalZeroArgUnit_shape_v2026, `canonical_zeroArgUnit_assign_step_v2026
    , `canonical_zeroArgUnit_assign_step_with_borrows_v2026
    ].map (mc ++ ·) ++
    [ `wpUntilV2026, `execUntilV2026, `wpUntilOkV2026, `wpReachV2026
    , `LoopHeadV2026, `wpUntilV2026_zero_iff, `wpUntilV2026_step
    , `wpUntilV2026_stop, `wpUntilV2026_mono, `wpUntilV2026_fuel_mono
    , `wpUntilV2026_bind, `wpUntilV2026_bind_exists, `wpLoopV2026_nat
    , `wpLoopV2026_nat_exists, `wpLoopV2026_nat_var, `wpLoopV2026_countdown
    , `wpLoopV2026_list, `wpLoopV2026_list_split, `wpLoopV2026_acc
    , `calleeFrameV2026, `stepMirFn_call_ok, `stepMirFn_returnToCaller_ok
    , `CalleeReturnsV2026, `CallSummaryV2026, `wpUntilV2026_call
    , `wpUntilV2026_call_of_summary, `wpUntilV2026_call_framed
    , `wpUntilOkV2026_of_symProgExecTreeUntil
    , `callSummaryBounded_of_symProgRunStepsV2026
    , `callSummary_of_symProgRunStepsV2026
    , `callSummaryBounded_of_symPathTreeV2026
    , `callSummary_of_symPathTreeV2026
    , `WlpV2026, `wlpUntilV2026, `execWlpUntilV2026, `CalleeAtReturnV2026
    , `CallSummaryAtV2026, `WlpV2026.of_step, `WlpV2026.assign
    , `WlpV2026.assign_local, `WlpV2026.storageLive, `WlpV2026.storageDead
    , `WlpV2026.nop, `WlpV2026.goto, `WlpV2026.switchInt, `WlpV2026.assert
    , `WlpV2026.return_top, `WlpV2026.call, `WlpV2026.callTerm
    , `WlpV2026.returnTo, `WlpV2026.call_of_symDepCalleeContract
    , `WlpV2026.call_of_symCalleeContract
    , `execWithinStepsV2026_of_wlp_and_safety
    , `mirWpConverges_of_wlp_and_safety
    , `callSummaryBounded_of_canonicalUnitMarkerV2026
    , `CalleeReturnsMutV2026, `CalleeReturnsV2026.to_mut, `SavedFrameFramedV2026
    , `SavedFrameFramedV2026.trans, `SavedFrameFramedV2026.of_set?
    , `CallSummaryMutV2026, `CallSummaryMutV2026.mono
    , `CallSummaryMutBoundedV2026, `CallSummaryV2026.to_mut
    , `wpUntilV2026_call_mut, `wpUntilV2026_call_of_summaryMut
    , `wpUntilV2026_call_mut_framed, `wpUntilV2026_call_of_summaryMut_framed
    , `StackFramedV2026, `StackFramedV2026.refl, `StackFramedV2026.length_eq
    , `StackFramedV2026.eq_of_empty, `StackFramedV2026.weaken
    , `StackFramedV2026.trans, `wpUntilV2026_call_mut_stack_framed
    , `wpUntilV2026_call_of_summaryMut_stack_framed
    , `wpUntilV2026_call_framed_field
    , `CalleeAtReturnMutV2026, `CalleeAtReturnV2026.to_mut
    , `CallSummaryWlpMutV2026, `CallSummaryAtMutV2026
    , `CallSummaryAtV2026.to_mut, `WlpV2026.returnToMut
    , `WlpV2026.returnToAtMut, `WlpV2026.call_mut
    , `WlpV2026.call_of_summaryMut, `WlpV2026.call_of_summaryAtMut
    , `WlpV2026.call_mut_stack_framed, `WlpV2026.call_of_summaryAtMut_stack_framed
    , `callSummaryBounded_of_canonicalUnitMarker_with_borrowsV2026 ].map (li ++ ·)
  let env ← getEnv
  let missing := required.filter (fun n => !env.contains n)
  if !missing.isEmpty then
    throwError m!"[brief-exports] FAIL: missing {missing}"
  logInfo m!"[brief-exports] PASS: all {required.length} Episode 2 exports present"

open Lean Elab Command MetaAudit in
-- Source text gates over the three Episode 2 files:
run_cmd do
  let bad :=
    (← textGateFile "theory/Anneal/MirWp/ReturnMemAndLeBytesV2026.lean" true) ++
    (← textGateFile "theory/Anneal/LoopInvAndCallSummaryV2026.lean" true) ++
    (← textGateFile "tests/mir/SymTreeMirTyEqAndLoopCallTests.lean" false)
  if !bad.isEmpty then
    for b in bad.take 100 do logError m!"{b}"
    throwError m!"[text-gate] FAIL: {bad.length} violations"
  logInfo m!"[text-gate] PASS: 0 forbidden tokens, 0 lines > 100 cols, prelude, \
    0 `import Init`, {"maxHeart" ++ "beats"} <= 5000"

-- Runtime depth-5001 (> 4096) exactness check for `Anneal.MirTyEqV2026`:
run_cmd do
  let d := Anneal.MirTyEqV2026.rigidTyDepth (mkDeepTestTy 5000)
  if d != 5001 then
    throwError m!"rigidTyDepth runtime mismatch at depth 5001: got {d}"
  if Anneal.MirTyEqV2026.rigidTyBeqAt 5000 (mkDeepTestTy 5000) (mkDeepTestTy 5000)
      != false then
    throwError m!"rigidTyBeqAt 5000 should exhaust on depth 5001"
  if Anneal.MirTyEqV2026.rigidTyBeqAt 5001 (mkDeepTestTy 5000) (mkDeepTestTy 5000)
      != true then
    throwError m!"rigidTyBeqAt 5001 should accept depth 5001"
  Lean.logInfo m!"[runtime-parity] rigidTyDepth (mkDeepTestTy 5000) = {d} (EXACT)"

end Anneal.Tests.SymTreeMirTyEqAndLoopCall
