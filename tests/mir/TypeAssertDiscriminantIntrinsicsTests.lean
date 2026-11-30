/-
Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms.
-/

import Lean
import Anneal.Mir.TypeAssertDiscriminantBundle
import MiniRustSpec.TypeAssertDiscriminantMR
import LeanMiriSpec.TypeAssertDiscriminantLM

/-!
# Episode 2 Integration, First-Customer `zerocopy` Tests, and Anti-Forgery Audit
(`tests/mir/TypeAssertDiscriminantIntrinsicsTests.lean`)

Composes the frozen Episode 1 interface (`Anneal.Mir.TypeAssertDiscriminantBundle`) with BOTH real
Episode 2 authorities directly in the `examples/` Lake root:
* Shard A — `MiniRustSpec.TypeAssertDiscriminantMR.mrTadAuthority` (unmodified `MiniRustSpec.Interp`
  over `BasicMemory` `Mach` and `TreeBorrowsMemory` `MachTB`);
* Shard B — `LeanMiriSpec.TypeAssertDiscriminantLM.lmTadAuthority` (unmodified vendored
  `Miri.Interpreter.Intrinsics.eval`, `readImmediate`, `Discriminant`, `ValidityVisitor`,
  `IntrinsicFloat`, and `BorrowTree`).

Contents:
1. **§1 Real Dual-Authority Bundle Instantiation**: `tadUnifiedDualBundle`, `tadAssertionDualBundle`,
   `tadDiscriminantDualBundle`, `tad_unified_bundle_witnesses`, `tad_domain_bundle_witnesses`,
   `tad_exactBehaviorEq`, `lmTypeQuerySide_check`, `lmAbortAndFloatSide_check`, `mrAbort_threeWay`,
   full 3-way agreement across all `.threeWay` cells (both modes), Trusted = LM on all `.trustedLm`
   cells, Trusted = MR-abort + LM-F2-split on all `.assertSplit` cells, V06 ↔ V08 lockstep parity,
   exact Tree Borrows mode-sensitivity on case `63` across all three authorities, and out-of-range
   fail-closed closure.
2. **§2 First-Customer `zerocopy` Test Theorems** covering all eleven compiler intrinsics:
   `byteorder`/`DstLayout` (`size_of`, `align_of`, `offset_of`), `FromZeros::new_zeroed`/`mem::zeroed`
   (`assert_zero_valid`, `assert_inhabited`), `try_read_from`/`MaybeUninit::uninit`+`assume_init`
   (`assert_inhabited`, `assert_mem_uninitialized_valid`), `verus#3633` raw-pointer `needs_drop` &
   `variant_count`, `discriminant_value`, `abort_immediate` & `core::intrinsics::abort`, and
   `float_to_int_unchecked`.
3. **§3 Comprehensive `run_cmd` Audit**:
   * Kernel anti-forgery control suite (well-typed `Prop` forged controls across Trusted, MR, LM,
     codec, mode-sensitivity case `63`, F2 split, and dual bundle — every forged control rejected
     by the kernel with `type mismatch`, every paired honest twin accepted!);
   * Mutual 3-way import-isolation, anti-contamination, and definition-only execution-path
     reachability across Bundle, MR, and LM;
   * Exhaustive axiom & zero-`_unsafe_rec` audit across ALL 4 modules (Bundle strictly
     `[propext, Quot.sound]`; MR, LM, Tests strictly ⊆ `[propext, Quot.sound, Classical.choice]`),
     with auditor self-tests.
-/

namespace Anneal.Mir.TypeAssertDiscriminantIntrinsicsTests

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Anneal.DualCorrespondenceBundle
open Anneal.Mir.TypeAssertDiscriminantBundle
open MiniRustSpec.TypeAssertDiscriminantMR
open LeanMiriSpec.TypeAssertDiscriminantLM

/-! ## §1. Real Dual-Authority Bundle Instantiation & Full Matrix Closure -/

/-- **Unified dual-authority bundle** instantiated on the REAL MiniRust and LeanMiri authorities
(`mrTadAuthority` and `lmTadAuthority`, NOT `frozenMrAuthority`/`frozenLmAuthority`). -/
def tadUnifiedDualBundle : TadBundle :=
  mkTadDualBundle mrTadAuthority lmTadAuthority
    mrTadAuthority_tableCheck lmTadAuthority_tableCheck

/-- **Per-domain dual-authority bundle for validity assertions** (`assert_inhabited`,
`assert_zero_valid`, `assert_mem_uninitialized_valid`). -/
def tadAssertionDualBundle : TadBundle :=
  mkTadDomainBundle .assertion mrTadAuthority lmTadAuthority
    mrTadAuthority_tableCheck lmTadAuthority_tableCheck

/-- **Per-domain dual-authority bundle for `discriminant_value`** (carrying the Tree Borrows
mode-sensitivity witness on case `63` for BOTH real authorities). -/
def tadDiscriminantDualBundle : TadBundle :=
  mkTadDomainBundle .discriminant mrTadAuthority lmTadAuthority
    mrTadAuthority_tableCheck lmTadAuthority_tableCheck

/-- Unified bundle witness instantiation on the REAL authorities. -/
theorem tad_real_unified_bundle_witnesses :
    tadUnifiedDualBundle.mrPositive.p = 57 ∧
    tadUnifiedDualBundle.lmPositive.p = 0 ∧
    tadUnifiedDualBundle.mrFault.p = 62 ∧
    tadUnifiedDualBundle.lmFault.p = 62 ∧
    tadUnifiedDualBundle.mrFault.kind = .undefined ∧
    tadUnifiedDualBundle.lmFault.kind = .undefined ∧
    (∃ w, tadUnifiedDualBundle.mrFlip.modeSensitivity? = some w ∧
      w.m₁ = false ∧ w.m₂ = true ∧ w.p = 63) ∧
    (∃ w, tadUnifiedDualBundle.lmFlip.modeSensitivity? = some w ∧
      w.m₁ = false ∧ w.m₂ = true ∧ w.p = 63) :=
  tad_unified_bundle_witnesses mrTadAuthority lmTadAuthority
    mrTadAuthority_tableCheck lmTadAuthority_tableCheck

/-- Per-domain bundle witness instantiation on the REAL authorities. -/
theorem tad_real_domain_bundle_witnesses :
    (∀ s : TadDualSel,
      let B := mkTadDomainBundle s mrTadAuthority lmTadAuthority
        mrTadAuthority_tableCheck lmTadAuthority_tableCheck
      B.mrPositive.p = mrOkOf s.toSel ∧ B.lmPositive.p = lmOkOf s.toSel ∧
      B.mrFault.p = mrFaultOf s.toSel ∧ B.lmFault.p = lmFaultOf s.toSel ∧
      B.mrFault.kind = .undefined ∧ B.lmFault.kind = .undefined ∧
      CorrespondenceClaim B.mrRel ∧ FaultEquivClaim B.mrRel ∧
      CorrespondenceClaim B.lmRel ∧ FaultEquivClaim B.lmRel) ∧
    (∃ w, tadDiscriminantDualBundle.mrFlip.modeSensitivity? = some w ∧ w.p = 63) ∧
    tadAssertionDualBundle.mrFlip.modeSensitivity? = none :=
  tad_domain_bundle_witnesses mrTadAuthority lmTadAuthority
    mrTadAuthority_tableCheck lmTadAuthority_tableCheck

/-- Exact behavioral equivalence on every gated cell across both real authorities. -/
theorem tad_real_exactBehaviorEq (i : TadCase) (tb : Bool) :
    (mrGateIdx i.val = true → ExactBehaviorEq tadUnifiedDualBundle.mrRel tb i ()) ∧
    (lmGateIdx i.val = true → ExactBehaviorEq tadUnifiedDualBundle.lmRel tb i ()) :=
  tad_exactBehaviorEq mrTadAuthority lmTadAuthority
    mrTadAuthority_tableCheck lmTadAuthority_tableCheck i tb

/-- Real side checks for LeanMiri-only domains (`typeQuery`, `abortAndFloat`) and MiniRust
three-way abort correspondence (`69..72`). -/
theorem tad_real_domain_side_checks (tb : Bool) :
    (lmSideOf (some .typeQuery) lmTadAuthority).check tadModel = true ∧
    (lmSideOf (some .abortAndFloat) lmTadAuthority).check tadModel = true ∧
    mrTadAuthority.verdict tb 69 = some (.returns .abort) ∧
    mrTadAuthority.verdict tb 70 = some (.returns .abort) ∧
    mrTadAuthority.verdict tb 71 = some (.returns .abort) ∧
    mrTadAuthority.verdict tb 72 = some (.returns .abort) :=
  ⟨lmTypeQuerySide_check lmTadAuthority lmTadAuthority_tableCheck,
   lmAbortAndFloatSide_check lmTadAuthority lmTadAuthority_tableCheck,
   mrAbort_threeWay mrTadAuthority mrTadAuthority_tableCheck tb⟩

/-- **Full 3-way agreement across ALL `.threeWay` cells in BOTH modes**: Trusted = MR = LM! -/
theorem tad_threeWay_full_agreement (tb : Bool) (idx : Nat) (hi : idx < tadCaseCount)
    (hc : tadClassOf idx = .threeWay) :
    mrTadAuthority.verdict tb idx = some (tadTrustedObserve tb idx) ∧
    lmTadAuthority.verdict tb idx = some (tadTrustedObserve tb idx) ∧
    mrTadAuthority.verdict tb idx = lmTadAuthority.verdict tb idx := by
  have hmrGate : mrGateIdx idx = true := by unfold mrGateIdx; rw [hc]
  have hlmGate : lmGateIdx idx = true := by unfold lmGateIdx; rw [hc]
  have hmr := mrTableCheckOf_sound mrTadAuthority mrTadAuthority_tableCheck tb idx hi hmrGate
  have hlm := lmTableCheckOf_sound lmTadAuthority lmTadAuthority_tableCheck tb idx hi hlmGate
  rw [← tadTrustedObserve_cell tb idx hi] at hmr hlm
  exact ⟨hmr, hlm, hmr.trans hlm.symm⟩

/-- **Full Trusted = LeanMiri agreement across ALL `.trustedLm` cells in BOTH modes**. -/
theorem tad_trustedLm_full_agreement (tb : Bool) (idx : Nat) (hi : idx < tadCaseCount)
    (hc : tadClassOf idx = .trustedLm) :
    lmTadAuthority.verdict tb idx = some (tadTrustedObserve tb idx) := by
  have hlmGate : lmGateIdx idx = true := by unfold lmGateIdx; rw [hc]
  have hlm := lmTableCheckOf_sound lmTadAuthority lmTadAuthority_tableCheck tb idx hi hlmGate
  rwa [← tadTrustedObserve_cell tb idx hi] at hlm

/-- **Full F2 split closure across ALL 13 `.assertSplit` cells in BOTH modes**:
Trusted aborts = MiniRust aborts (via `Type.decodeM`/`checkValueM`), AND LeanMiri explicitly
witnesses BOTH `Intrinsics.eval` returning NOP AND `ValidityVisitor.visit` rejecting the fill! -/
theorem tad_assertSplit_full_closure (tb : Bool) (idx : Nat) (hi : idx < tadCaseCount)
    (hc : tadClassOf idx = .assertSplit) :
    mrTadAuthority.verdict tb idx = some (tadTrustedObserve tb idx) ∧
    tadTrustedObserve tb idx = .returns .abort ∧
    lmCheckAssertSplitCell tb idx = true := by
  have hmrGate : mrGateIdx idx = true := by unfold mrGateIdx; rw [hc]
  have hmr := mrTableCheckOf_sound mrTadAuthority mrTadAuthority_tableCheck tb idx hi hmrGate
  rw [← tadTrustedObserve_cell tb idx hi] at hmr
  have hAbort :
      (allTbModes.all fun tb' => (List.range tadCaseCount).all fun i =>
        !(tadClassOf i == .assertSplit) ||
          decide (cellOf (tadExpectedV06 tb') i = .returns .abort)) = true := by
    decide +kernel
  have h1 := List.all_eq_true.mp hAbort tb (allTbModes_complete tb)
  have h2 := List.all_eq_true.mp h1 idx (List.mem_range.mpr hi)
  rw [hc] at h2
  have hTr : tadTrustedObserve tb idx = .returns .abort := by
    rw [tadTrustedObserve_cell tb idx hi]
    exact of_decide_eq_true h2
  exact ⟨hmr, hTr, lmTad_f2_assert_split_witness.1 tb idx hi hc⟩

/-- **Three-authority fail-closed out-of-range closure** (Trusted V06, Trusted V08, MiniRust,
LeanMiri) and V06 ↔ V08 lockstep parity. -/
theorem tad_failClosed_and_v06_v08_lockstep :
    (∀ tb idx, tadCaseCount ≤ idx →
      tadTrustedObserve tb idx = .unsupported ∧
      tadTrustedV08Observe tb idx = .unsupported ∧
      mrTadAuthority.verdict tb idx = some .unsupported ∧
      lmTadAuthority.verdict tb idx = some .unsupported) ∧
    (∀ tb idx, idx < tadCaseCount →
      (tadV06OnlyCase idx = false → TadV06.observe tb idx = TadV08.observe tb idx) ∧
      (tadV06OnlyCase idx = true → TadV08.observe tb idx = .unsupported ∧
        TadV06.observe tb idx ≠ .unsupported)) :=
  ⟨fun tb idx hge =>
    ⟨(tad_out_of_range tb idx hge).1,
     (tad_out_of_range tb idx hge).2,
     mrTadAuthority_failClosed tb idx hge,
     lmTadAuthority_failClosed tb idx hge⟩,
   tad_v06_v08_lockstep⟩

/-- **Three-authority Tree Borrows mode-sensitivity flip on case `63`** (the unique mode-sensitive
cell across the entire 116-case catalog in Trusted V06/V08, MiniRust `Mach`/`MachTB`, and LeanMiri
`BorrowTree`). -/
theorem tad_three_authority_mode_sensitivity_case63 :
    tadTrustedObserve false 63 = .returns (.scalar 255 1) ∧
    tadTrustedObserve true 63 = .undefinedBehavior ∧
    mrTadAuthority.verdict false 63 = some (.returns (.scalar 255 1)) ∧
    mrTadAuthority.verdict true 63 = some .undefinedBehavior ∧
    lmTadAuthority.verdict false 63 = some (.returns (.scalar 255 1)) ∧
    lmTadAuthority.verdict true 63 = some .undefinedBehavior ∧
    (∀ idx, idx < tadCaseCount →
      (mrTadObserve false idx ≠ mrTadObserve true idx ↔ idx = 63) ∧
      (lmTadObserve false idx ≠ lmTadObserve true idx ↔ idx = 63)) := by
  refine ⟨?_, ?_, mrTad_mode_sensitivity_case63.2.2.1, mrTad_mode_sensitivity_case63.2.2.2.1,
    lmTad_mode_sensitivity_case63.2.2.1, lmTad_mode_sensitivity_case63.2.2.2.1, fun idx hi => ?_⟩
  · rw [tadTrustedObserve_cell false 63 (by decide)]; rfl
  · rw [tadTrustedObserve_cell true 63 (by decide)]; rfl
  · constructor
    · rw [mrTad_mode_sensitivity_exact idx hi]; unfold tadCaseModeSensitive; simp
    · rw [lmTad_mode_sensitivity_exact idx hi]; unfold tadCaseModeSensitive; simp

/-- **Cross-authority case-`63` causality**: in BOTH real authorities the Tree Borrows UB is the
protector violation of a foreign read (MiniRust exact reason; vendored `BorrowTree`
`ProtectedDisabled Unique`), and the SAME one-bit controls — reading through the child `&mut`, or
dropping the `FnEntry` protector — return `Ordering::Less` (`255`) under Tree Borrows in both
`MachTB` and vendored `BorrowTree`. Together with the frozen Trusted flip this rules out any
`if tb then .ub` fake-out on any of the three sides of the case-`63` correspondence. -/
theorem tad_case63_causality_both_authorities :
    mrRawStop true mrProg63 =
      some (.ub "Tree Borrows: foreign read of protected Unique reference") ∧
    mrRun true (mrProg63With true true) = .okScalar 255 1 ∧
    mrRun true (mrProg63With false false) = .okScalar 255 1 ∧
    tadCase63ProtectedDisabled tadSetupCase63 true = true ∧
    tadRunWithSetup true (tadSetupCase63Control true .FnEntry) "discriminant_value" #[tyOrdering] layI8 =
      .okScalar 255 1 ∧
    tadRunWithSetup true (tadSetupCase63Control false .Default) "discriminant_value" #[tyOrdering] layI8 =
      .okScalar 255 1 ∧
    mrProg63With false true = mrProg63 ∧
    tadSetupCase63Control false .FnEntry = tadSetupCase63 :=
  ⟨mrTad_case63_tree_borrows_causality.1, mrTad_case63_tree_borrows_causality.2.2.1,
   mrTad_case63_tree_borrows_causality.2.2.2.2.1,
   lmTad_case63_tree_borrows_causality.1, lmTad_case63_tree_borrows_causality.2.1,
   lmTad_case63_tree_borrows_causality.2.2.2.1,
   mrProg63With_canonical, tadSetupCase63Control_canonical⟩

/-- **F2 split closure with non-vacuity and exact rejection-stage locks**: on every `assertSplit`
cell (both modes), Trusted and MiniRust abort, MiniRust records the EXACT `Type.decodeM` or
`checkValueM` rejection stage (`mrAssertSplitReasonOk`), LeanMiri's dispatcher is a NOP while
`ValidityVisitor.visit` rejects the fill for the expected reason, and on every inhabited layout
the SAME layout under a valid representation (byte fill or live provenance pointer) is accepted. -/
theorem tad_assertSplit_nonvacuous_closure (tb : Bool) (idx : Nat) (hi : idx < tadCaseCount)
    (hc : tadClassOf idx = .assertSplit) :
    mrTadAuthority.verdict tb idx = some (.returns .abort) ∧
    mrAssertSplitReasonOk tb idx = true ∧
    lmCheckAssertSplitCell tb idx = true ∧
    lmAssertSplitNonVacuous tb idx = true := by
  have h := tad_assertSplit_full_closure tb idx hi hc
  exact ⟨h.1.trans (congrArg some h.2.1), mrTad_assertSplit_reason_locks tb idx hi hc,
    h.2.2, lmTad_f2_assert_split_nonvacuity tb idx hi hc⟩

/-! ## §2. First-Customer `zerocopy` Test Theorems (All 11 Intrinsics) -/

/-- **First-customer `zerocopy` `byteorder` / `DstLayout` tests** (BOTH `basic` and `treeBorrows`
modes): `size_of`, `align_of`, and `offset_of` across primitives, `Align64Zst`, reordered tuples,
unions (`MaybeUninit<u32>`), enum variants (`Option<u32>`), unsized fail-closed `[u8]` / `str`, and
uninitialized `offset_of` operand UB (`89`), verified across Trusted and real LeanMiri. -/
theorem zerocopy_byteorder_dstLayout_size_align_offset_tests (tb : Bool) :
    -- `size_of` (`u32 = 4`, `(u8, u32) = 8`, `Align64Zst = 0`, unsized `[u8]` unsupported)
    tadTrustedObserve tb 0 = .returns (.scalar 4 8) ∧
    lmTadAuthority.verdict tb 0 = some (.returns (.scalar 4 8)) ∧
    tadTrustedObserve tb 1 = .returns (.scalar 8 8) ∧
    lmTadAuthority.verdict tb 1 = some (.returns (.scalar 8 8)) ∧
    tadTrustedObserve tb 2 = .returns (.scalar 0 8) ∧
    lmTadAuthority.verdict tb 2 = some (.returns (.scalar 0 8)) ∧
    tadTrustedObserve tb 3 = .unsupported ∧
    -- `align_of` (`u64 = 8`, `Align64Zst = 64`, `(u8, u32) = 4`, unsized `str` unsupported)
    tadTrustedObserve tb 5 = .returns (.scalar 8 8) ∧
    lmTadAuthority.verdict tb 5 = some (.returns (.scalar 8 8)) ∧
    tadTrustedObserve tb 6 = .returns (.scalar 64 8) ∧
    lmTadAuthority.verdict tb 6 = some (.returns (.scalar 64 8)) ∧
    tadTrustedObserve tb 7 = .returns (.scalar 4 8) ∧
    lmTadAuthority.verdict tb 7 = some (.returns (.scalar 4 8)) ∧
    tadTrustedObserve tb 8 = .unsupported ∧
    -- `offset_of` (reordered tuple `(u8, Guarded, u8)` field 2 = 5, `(u8, u32)` field 0 = 4,
    -- `MaybeUninit<u32>` field 1 = 0, `Option<u32>` variant 1 field 0 = 4, uninit operand UB 89)
    tadTrustedObserve tb 9 = .returns (.scalar 5 8) ∧
    lmTadAuthority.verdict tb 9 = some (.returns (.scalar 5 8)) ∧
    tadTrustedObserve tb 10 = .returns (.scalar 4 8) ∧
    lmTadAuthority.verdict tb 10 = some (.returns (.scalar 4 8)) ∧
    tadTrustedObserve tb 11 = .returns (.scalar 0 8) ∧
    lmTadAuthority.verdict tb 11 = some (.returns (.scalar 0 8)) ∧
    tadTrustedObserve tb 14 = .returns (.scalar 4 8) ∧
    lmTadAuthority.verdict tb 14 = some (.returns (.scalar 4 8)) ∧
    tadTrustedObserve tb 89 = .undefinedBehavior ∧
    lmTadAuthority.verdict tb 89 = some .undefinedBehavior := by
  have hLM := fun idx hi hg => lmTableCheckOf_sound lmTadAuthority lmTadAuthority_tableCheck tb idx hi hg
  have hTr := fun idx hi => tadTrustedObserve_cell tb idx hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [hTr _ (by decide)]; cases tb <;> rfl)
    | (rw [hLM _ (by decide) (by decide)]; cases tb <;> rfl)

/-- **First-customer `zerocopy` `FromZeros::new_zeroed` / `mem::zeroed` tests** (BOTH modes):
`assert_zero_valid` and `assert_inhabited` across valid types (`u8`, `u32`, `bool`, `char`, `f32`,
`*const u8`, `MaybeUninit<u32>`, `Align64Zst`), aborting types (`!`, `(u8, !)`, `ZstUninhabited`,
`NonZero<u8>`, `&u32`, `fn()`, `(u32, NonZero<u8>)`, `*const dyn Trait`), Class-3 fail-closed
`.unsupported` boundaries (`[NonZero<u8>; 1]`, `Result<NonZero<u8>, NonZero<u8>>`, `*const T`,
`OpaqueAdt`), diverging passing UB (`29`), and F18 (`&!`, `Box<!>`). -/
theorem zerocopy_fromZeros_newZeroed_tests (tb : Bool) :
    -- Valid zero / inhabited across 3-way and Trusted+LM
    (mrTadAuthority.verdict tb 25 = some (.returns .unit) ∧
     lmTadAuthority.verdict tb 25 = some (.returns .unit)) ∧
    (mrTadAuthority.verdict tb 32 = some (.returns .unit) ∧
     lmTadAuthority.verdict tb 32 = some (.returns .unit)) ∧
    (mrTadAuthority.verdict tb 33 = some (.returns .unit) ∧
     lmTadAuthority.verdict tb 33 = some (.returns .unit)) ∧
    (tadTrustedObserve tb 34 = .returns .unit ∧
     lmTadAuthority.verdict tb 34 = some (.returns .unit)) ∧
    (mrTadAuthority.verdict tb 41 = some (.returns .unit) ∧
     lmTadAuthority.verdict tb 41 = some (.returns .unit)) ∧
    (mrTadAuthority.verdict tb 42 = some (.returns .unit) ∧
     lmTadAuthority.verdict tb 42 = some (.returns .unit)) ∧
    (mrTadAuthority.verdict tb 44 = some (.returns .unit) ∧
     lmTadAuthority.verdict tb 44 = some (.returns .unit)) ∧
    (tadTrustedObserve tb 45 = .returns .unit ∧
     lmTadAuthority.verdict tb 45 = some (.returns .unit)) ∧
    -- Aborting zero / uninhabited (Trusted + MR abort + LM F2 ValidityVisitor split)
    (tadTrustedObserve tb 26 = .returns .abort ∧ mrTadAuthority.verdict tb 26 = some (.returns .abort) ∧ lmCheckAssertSplitCell tb 26 = true) ∧
    (tadTrustedObserve tb 28 = .returns .abort ∧ mrTadAuthority.verdict tb 28 = some (.returns .abort) ∧ lmCheckAssertSplitCell tb 28 = true) ∧
    (tadTrustedObserve tb 31 = .returns .abort ∧ mrTadAuthority.verdict tb 31 = some (.returns .abort) ∧ lmCheckAssertSplitCell tb 31 = true) ∧
    (tadTrustedObserve tb 35 = .returns .abort ∧ mrTadAuthority.verdict tb 35 = some (.returns .abort) ∧ lmCheckAssertSplitCell tb 35 = true) ∧
    (tadTrustedObserve tb 36 = .returns .abort ∧ mrTadAuthority.verdict tb 36 = some (.returns .abort) ∧ lmCheckAssertSplitCell tb 36 = true) ∧
    (tadTrustedObserve tb 37 = .returns .abort) ∧
    (tadTrustedObserve tb 38 = .returns .abort ∧ mrTadAuthority.verdict tb 38 = some (.returns .abort) ∧ lmCheckAssertSplitCell tb 38 = true) ∧
    (tadTrustedObserve tb 43 = .returns .abort ∧ mrTadAuthority.verdict tb 43 = some (.returns .abort) ∧ lmCheckAssertSplitCell tb 43 = true) ∧
    (tadTrustedObserve tb 91 = .returns .abort) ∧
    -- Class-3 honest fail-closed `.unsupported`
    (tadTrustedObserve tb 30 = .unsupported ∧ tadTrustedObserve tb 39 = .unsupported ∧
     tadTrustedObserve tb 40 = .unsupported ∧ tadTrustedObserve tb 90 = .unsupported) ∧
    -- Diverging passing `assert_inhabited::<u8>()` is UB across all 3 authorities
    (tadTrustedObserve tb 29 = .undefinedBehavior ∧
     mrTadAuthority.verdict tb 29 = some .undefinedBehavior ∧
     lmTadAuthority.verdict tb 29 = some .undefinedBehavior) ∧
    -- F18 `&!` (27) and `Box<!>` (96): layout-inhabited in Trusted + LM, rejected by ValidityVisitor & MiniRust `checkValueM`
    (tadTrustedObserve tb 27 = .returns .unit ∧ lmTadAuthority.verdict tb 27 = some (.returns .unit) ∧
     tadTrustedObserve tb 96 = .returns .unit ∧ lmTadAuthority.verdict tb 96 = some (.returns .unit)) := by
  have hMR := fun idx hi hg => mrTableCheckOf_sound mrTadAuthority mrTadAuthority_tableCheck tb idx hi hg
  have hLM := fun idx hi hg => lmTableCheckOf_sound lmTadAuthority lmTadAuthority_tableCheck tb idx hi hg
  have hTr := fun idx hi => tadTrustedObserve_cell tb idx hi
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_, lmTad_f2_assert_split_witness.1 tb 26 (by decide) rfl⟩,
    ⟨?_, ?_, lmTad_f2_assert_split_witness.1 tb 28 (by decide) rfl⟩,
    ⟨?_, ?_, lmTad_f2_assert_split_witness.1 tb 31 (by decide) rfl⟩,
    ⟨?_, ?_, lmTad_f2_assert_split_witness.1 tb 35 (by decide) rfl⟩,
    ⟨?_, ?_, lmTad_f2_assert_split_witness.1 tb 36 (by decide) rfl⟩,
    ?_,
    ⟨?_, ?_, lmTad_f2_assert_split_witness.1 tb 38 (by decide) rfl⟩,
    ⟨?_, ?_, lmTad_f2_assert_split_witness.1 tb 43 (by decide) rfl⟩,
    ?_,
    ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals first
    | (rw [hTr _ (by decide)]; cases tb <;> rfl)
    | (rw [hMR _ (by decide) (by decide)]; cases tb <;> rfl)
    | (rw [hLM _ (by decide) (by decide)]; cases tb <;> rfl)

/-- **First-customer `zerocopy` `try_read_from` / `MaybeUninit::uninit` + `assume_init` tests**
(BOTH modes): `assert_mem_uninitialized_valid` across valid types (`MaybeUninit<u8>`,
`((), MaybeUninit<u8>)`, `[MaybeUninit<u8>; 4]`), aborting types (`char`, `&u32`, `Option<u32>`,
`&Align64Zst`, `PresentNever`, `TagAt4`, `Box<u32>`), and Class-3 fail-closed `.unsupported` (`u8`,
`&()`, `&!`, `bool`, `Box<()>`). -/
theorem zerocopy_tryReadFrom_maybeUninit_tests (tb : Bool) :
    -- Valid uninit across all 3 authorities
    (tadTrustedObserve tb 51 = .returns .unit ∧ mrTadAuthority.verdict tb 51 = some (.returns .unit) ∧ lmTadAuthority.verdict tb 51 = some (.returns .unit)) ∧
    (tadTrustedObserve tb 52 = .returns .unit ∧ mrTadAuthority.verdict tb 52 = some (.returns .unit) ∧ lmTadAuthority.verdict tb 52 = some (.returns .unit)) ∧
    (tadTrustedObserve tb 54 = .returns .unit ∧ mrTadAuthority.verdict tb 54 = some (.returns .unit) ∧ lmTadAuthority.verdict tb 54 = some (.returns .unit)) ∧
    -- Aborting uninit (Trusted + MR abort + LM F2 split; plus `char` 47 in Trusted)
    tadTrustedObserve tb 47 = .returns .abort ∧
    (tadTrustedObserve tb 48 = .returns .abort ∧ mrTadAuthority.verdict tb 48 = some (.returns .abort) ∧ lmCheckAssertSplitCell tb 48 = true) ∧
    (tadTrustedObserve tb 53 = .returns .abort ∧ mrTadAuthority.verdict tb 53 = some (.returns .abort) ∧ lmCheckAssertSplitCell tb 53 = true) ∧
    (tadTrustedObserve tb 56 = .returns .abort ∧ mrTadAuthority.verdict tb 56 = some (.returns .abort) ∧ lmCheckAssertSplitCell tb 56 = true) ∧
    (tadTrustedObserve tb 92 = .returns .abort ∧ mrTadAuthority.verdict tb 92 = some (.returns .abort) ∧ lmCheckAssertSplitCell tb 92 = true) ∧
    (tadTrustedObserve tb 93 = .returns .abort ∧ mrTadAuthority.verdict tb 93 = some (.returns .abort) ∧ lmCheckAssertSplitCell tb 93 = true) ∧
    (tadTrustedObserve tb 94 = .returns .abort ∧ mrTadAuthority.verdict tb 94 = some (.returns .abort) ∧ lmCheckAssertSplitCell tb 94 = true) ∧
    -- Class-3 honest fail-closed `.unsupported`
    (tadTrustedObserve tb 46 = .unsupported ∧ tadTrustedObserve tb 49 = .unsupported ∧
     tadTrustedObserve tb 50 = .unsupported ∧ tadTrustedObserve tb 55 = .unsupported ∧
     tadTrustedObserve tb 95 = .unsupported) := by
  have hMR := fun idx hi hg => mrTableCheckOf_sound mrTadAuthority mrTadAuthority_tableCheck tb idx hi hg
  have hLM := fun idx hi hg => lmTableCheckOf_sound lmTadAuthority lmTadAuthority_tableCheck tb idx hi hg
  have hTr := fun idx hi => tadTrustedObserve_cell tb idx hi
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_,
    ⟨?_, ?_, lmTad_f2_assert_split_witness.1 tb 48 (by decide) rfl⟩,
    ⟨?_, ?_, lmTad_f2_assert_split_witness.1 tb 53 (by decide) rfl⟩,
    ⟨?_, ?_, lmTad_f2_assert_split_witness.1 tb 56 (by decide) rfl⟩,
    ⟨?_, ?_, lmTad_f2_assert_split_witness.1 tb 92 (by decide) rfl⟩,
    ⟨?_, ?_, lmTad_f2_assert_split_witness.1 tb 93 (by decide) rfl⟩,
    ⟨?_, ?_, lmTad_f2_assert_split_witness.1 tb 94 (by decide) rfl⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals first
    | (rw [hTr _ (by decide)]; cases tb <;> rfl)
    | (rw [hMR _ (by decide) (by decide)]; cases tb <;> rfl)
    | (rw [hLM _ (by decide) (by decide)]; cases tb <;> rfl)

/-- **First-customer `zerocopy` / `verus#3633` raw-pointer `needs_drop` & `variant_count` tests**
(BOTH modes): `*mut OpaqueAdt` has `needs_drop = false` (`24`), `dyn Trait` (`19`) and
`(OpaqueAdt, dyn Trait)` (`20`) have `needs_drop = true`, `[OpaqueAdt; 0]` (`21`) and `u32` (`18`)
have `false`, opaque ADT (`22`) and generic `[T; 0]` (`23`) fail closed `.unsupported`;
`variant_count::<u32>() == 0` (`15`) while `Option<u32>` (`16`) and generic `T` (`17`) fail closed
`.unsupported`. -/
theorem zerocopy_verus3633_needsDrop_variantCount_tests (tb : Bool) :
    (tadTrustedObserve tb 24 = .returns (.scalar 0 1) ∧ lmTadAuthority.verdict tb 24 = some (.returns (.scalar 0 1))) ∧
    (tadTrustedObserve tb 18 = .returns (.scalar 0 1) ∧ lmTadAuthority.verdict tb 18 = some (.returns (.scalar 0 1))) ∧
    (tadTrustedObserve tb 19 = .returns (.scalar 1 1) ∧ lmTadAuthority.verdict tb 19 = some (.returns (.scalar 1 1))) ∧
    (tadTrustedObserve tb 20 = .returns (.scalar 1 1) ∧ lmTadAuthority.verdict tb 20 = some (.returns (.scalar 1 1))) ∧
    (tadTrustedObserve tb 21 = .returns (.scalar 0 1) ∧ lmTadAuthority.verdict tb 21 = some (.returns (.scalar 0 1))) ∧
    (tadTrustedObserve tb 22 = .unsupported ∧ tadTrustedObserve tb 23 = .unsupported) ∧
    (tadTrustedObserve tb 15 = .returns (.scalar 0 8) ∧ lmTadAuthority.verdict tb 15 = some (.returns (.scalar 0 8))) ∧
    (tadTrustedObserve tb 16 = .unsupported ∧ tadTrustedObserve tb 17 = .unsupported) := by
  have hLM := fun idx hi hg => lmTableCheckOf_sound lmTadAuthority lmTadAuthority_tableCheck tb idx hi hg
  have hTr := fun idx hi => tadTrustedObserve_cell tb idx hi
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals first
    | (rw [hTr _ (by decide)]; cases tb <;> rfl)
    | (rw [hLM _ (by decide) (by decide)]; cases tb <;> rfl)

/-- **First-customer `zerocopy` `discriminant_value` tests** (BOTH modes + case-63 flip):
positive enum/struct/ZST/tag-only reads (`57, 58, 59, 60, 65, 66, 97, 99, 106, 107, 113`),
invalid/uninit tag, uninhabited, null, misaligned, dangling UAF, and OOB UB
(`61, 62, 64, 68, 98, 100, 101, 103, 104, 108, 111, 114`), honest `.unsupported` boundaries
(`67, 102, 105, 109, 112, 115`), AND 3-way Tree Borrows mode flip case `63`! -/
theorem zerocopy_discriminant_value_tests (tb : Bool) :
    -- Positive 3-way cases (`Ordering::Less`, `NonZeroEnum::A`, `Neg16::B`, `Option<u32>` init & uninit payload, `TagAt4`, `[Ordering; 2]` offset 1)
    (mrTadAuthority.verdict tb 57 = some (.returns (.scalar 255 1)) ∧ lmTadAuthority.verdict tb 57 = some (.returns (.scalar 255 1))) ∧
    (mrTadAuthority.verdict tb 59 = some (.returns (.scalar 1 1)) ∧ lmTadAuthority.verdict tb 59 = some (.returns (.scalar 1 1))) ∧
    (mrTadAuthority.verdict tb 60 = some (.returns (.scalar 300 2)) ∧ lmTadAuthority.verdict tb 60 = some (.returns (.scalar 300 2))) ∧
    (mrTadAuthority.verdict tb 65 = some (.returns (.scalar 1 8)) ∧ lmTadAuthority.verdict tb 65 = some (.returns (.scalar 1 8))) ∧
    (mrTadAuthority.verdict tb 97 = some (.returns (.scalar 1 8)) ∧ lmTadAuthority.verdict tb 97 = some (.returns (.scalar 1 8))) ∧
    (mrTadAuthority.verdict tb 99 = some (.returns (.scalar 1 8)) ∧ lmTadAuthority.verdict tb 99 = some (.returns (.scalar 1 8))) ∧
    (mrTadAuthority.verdict tb 113 = some (.returns (.scalar 1 1)) ∧ lmTadAuthority.verdict tb 113 = some (.returns (.scalar 1 1))) ∧
    -- Positive Trusted + LM non-enum / ZST cases (`u32`, `Guarded`, `Option<!>` `1usize`, uninit `&u32`)
    (lmTadAuthority.verdict tb 58 = some (.returns (.scalar 0 1)) ∧ lmTadAuthority.verdict tb 66 = some (.returns (.scalar 0 1)) ∧
     lmTadAuthority.verdict tb 106 = some (.returns (.scalar 0 8)) ∧ lmTadAuthority.verdict tb 107 = some (.returns (.scalar 0 1))) ∧
    -- UB cases across 3-way & Trusted+LM (invalid tag, uninit tag, uninhabited, null, misaligned, UAF, OOB)
    (mrTadAuthority.verdict tb 61 = some .undefinedBehavior ∧ lmTadAuthority.verdict tb 61 = some .undefinedBehavior ∧
     mrTadAuthority.verdict tb 62 = some .undefinedBehavior ∧ lmTadAuthority.verdict tb 62 = some .undefinedBehavior ∧
     lmTadAuthority.verdict tb 64 = some .undefinedBehavior ∧
     mrTadAuthority.verdict tb 68 = some .undefinedBehavior ∧ lmTadAuthority.verdict tb 68 = some .undefinedBehavior ∧
     mrTadAuthority.verdict tb 98 = some .undefinedBehavior ∧ lmTadAuthority.verdict tb 98 = some .undefinedBehavior ∧
     lmTadAuthority.verdict tb 100 = some .undefinedBehavior ∧ lmTadAuthority.verdict tb 101 = some .undefinedBehavior ∧
     mrTadAuthority.verdict tb 103 = some .undefinedBehavior ∧ lmTadAuthority.verdict tb 103 = some .undefinedBehavior ∧
     mrTadAuthority.verdict tb 104 = some .undefinedBehavior ∧ lmTadAuthority.verdict tb 104 = some .undefinedBehavior ∧
     lmTadAuthority.verdict tb 108 = some .undefinedBehavior ∧ lmTadAuthority.verdict tb 111 = some .undefinedBehavior ∧
     mrTadAuthority.verdict tb 114 = some .undefinedBehavior ∧ lmTadAuthority.verdict tb 114 = some .undefinedBehavior) ∧
    -- Honest fail-closed `.unsupported` boundaries
    (tadTrustedObserve tb 67 = .unsupported ∧ tadTrustedObserve tb 102 = .unsupported ∧
     tadTrustedObserve tb 105 = .unsupported ∧ tadTrustedObserve tb 109 = .unsupported ∧
     tadTrustedObserve tb 112 = .unsupported ∧ tadTrustedObserve tb 115 = .unsupported) ∧
    -- 3-way Tree Borrows mode flip case `63`
    (tadTrustedObserve false 63 = .returns (.scalar 255 1) ∧ tadTrustedObserve true 63 = .undefinedBehavior ∧
     mrTadAuthority.verdict false 63 = some (.returns (.scalar 255 1)) ∧ mrTadAuthority.verdict true 63 = some .undefinedBehavior ∧
     lmTadAuthority.verdict false 63 = some (.returns (.scalar 255 1)) ∧ lmTadAuthority.verdict true 63 = some .undefinedBehavior) := by
  have hMR := fun m idx hi hg => mrTableCheckOf_sound mrTadAuthority mrTadAuthority_tableCheck m idx hi hg
  have hLM := fun m idx hi hg => lmTableCheckOf_sound lmTadAuthority lmTadAuthority_tableCheck m idx hi hg
  have hTr := fun m idx hi => tadTrustedObserve_cell m idx hi
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals first
    | (rw [hTr _ _ (by decide)]; cases tb <;> rfl)
    | (rw [hMR _ _ (by decide) (by decide)]; cases tb <;> rfl)
    | (rw [hLM _ _ (by decide) (by decide)]; cases tb <;> rfl)

/-- **First-customer `zerocopy` `abort_immediate` & `core::intrinsics::abort` tests**:
diverging (`69`, `72`) and non-diverging (`70`, `71`) abort across all 3 authorities, plus
wrong-arity UB (`73`) in Trusted. -/
theorem zerocopy_abort_intrinsics_tests (tb : Bool) :
    (tadTrustedObserve tb 69 = .returns .abort ∧ mrTadAuthority.verdict tb 69 = some (.returns .abort) ∧ lmTadAuthority.verdict tb 69 = some (.returns .abort)) ∧
    (tadTrustedObserve tb 70 = .returns .abort ∧ mrTadAuthority.verdict tb 70 = some (.returns .abort) ∧ lmTadAuthority.verdict tb 70 = some (.returns .abort)) ∧
    (tadTrustedObserve tb 71 = .returns .abort ∧ mrTadAuthority.verdict tb 71 = some (.returns .abort) ∧ lmTadAuthority.verdict tb 71 = some (.returns .abort)) ∧
    (tadTrustedObserve tb 72 = .returns .abort ∧ mrTadAuthority.verdict tb 72 = some (.returns .abort) ∧ lmTadAuthority.verdict tb 72 = some (.returns .abort)) ∧
    tadTrustedObserve tb 73 = .undefinedBehavior := by
  have hMR := mrAbort_threeWay mrTadAuthority mrTadAuthority_tableCheck tb
  have hLM := fun idx hi hg => lmTableCheckOf_sound lmTadAuthority lmTadAuthority_tableCheck tb idx hi hg
  have hTr := fun idx hi => tadTrustedObserve_cell tb idx hi
  refine ⟨⟨?_, hMR.1, ?_⟩, ⟨?_, hMR.2.1, ?_⟩, ⟨?_, hMR.2.2.1, ?_⟩, ⟨?_, hMR.2.2.2, ?_⟩, ?_⟩
  all_goals first
    | (rw [hTr _ (by decide)]; cases tb <;> rfl)
    | (rw [hLM _ (by decide) (by decide)]; cases tb <;> rfl)

/-- **First-customer `zerocopy` `float_to_int_unchecked` tests** (BOTH modes):
exact in-range truncation boundaries (`-0.9f32 -> u8 = 0`, `255.99f32 -> u8 = 255`,
`-128.99f32 -> i8 = -128`, `-2^31 f32 -> i32::MIN`, `-2^127 f64 -> i128::MIN`,
`2^127 f64 -> u128`, `-0.0f64 -> i64 = 0`), UB boundaries (`-2147483904.0f32 -> i32`,
`256.0f32 -> u8`, `-1.0f32 -> u8`, `NaN -> u8`, `+inf -> u8`, `2^127 f64 -> i128`, wrong arity
`87`, destination ABI mismatch `110`), and `f16` honest `.unsupported` (`86`), across Trusted and
real LeanMiri. -/
theorem zerocopy_float_to_int_unchecked_tests (tb : Bool) :
    (tadTrustedObserve tb 74 = .returns (.scalar 0 1) ∧ lmTadAuthority.verdict tb 74 = some (.returns (.scalar 0 1))) ∧
    (tadTrustedObserve tb 75 = .returns (.scalar 255 1) ∧ lmTadAuthority.verdict tb 75 = some (.returns (.scalar 255 1))) ∧
    (tadTrustedObserve tb 76 = .returns (.scalar 128 1) ∧ lmTadAuthority.verdict tb 76 = some (.returns (.scalar 128 1))) ∧
    (tadTrustedObserve tb 77 = .returns (.scalar 2147483648 4) ∧ lmTadAuthority.verdict tb 77 = some (.returns (.scalar 2147483648 4))) ∧
    (tadTrustedObserve tb 78 = .undefinedBehavior ∧ lmTadAuthority.verdict tb 78 = some .undefinedBehavior) ∧
    (tadTrustedObserve tb 79 = .undefinedBehavior ∧ lmTadAuthority.verdict tb 79 = some .undefinedBehavior) ∧
    (tadTrustedObserve tb 80 = .undefinedBehavior ∧ lmTadAuthority.verdict tb 80 = some .undefinedBehavior) ∧
    (tadTrustedObserve tb 81 = .undefinedBehavior ∧ lmTadAuthority.verdict tb 81 = some .undefinedBehavior) ∧
    (tadTrustedObserve tb 82 = .undefinedBehavior ∧ lmTadAuthority.verdict tb 82 = some .undefinedBehavior) ∧
    (tadTrustedObserve tb 83 = .returns (.scalar (2 ^ 127) 16) ∧ lmTadAuthority.verdict tb 83 = some (.returns (.scalar (2 ^ 127) 16))) ∧
    (tadTrustedObserve tb 84 = .undefinedBehavior ∧ lmTadAuthority.verdict tb 84 = some .undefinedBehavior) ∧
    (tadTrustedObserve tb 85 = .returns (.scalar (2 ^ 127) 16) ∧ lmTadAuthority.verdict tb 85 = some (.returns (.scalar (2 ^ 127) 16))) ∧
    (tadTrustedObserve tb 86 = .unsupported ∧ lmTadAuthority.verdict tb 86 = some .unsupported) ∧
    (tadTrustedObserve tb 87 = .undefinedBehavior ∧ lmTadAuthority.verdict tb 87 = some .undefinedBehavior) ∧
    (tadTrustedObserve tb 88 = .returns (.scalar 0 8) ∧ lmTadAuthority.verdict tb 88 = some (.returns (.scalar 0 8))) ∧
    tadTrustedObserve tb 110 = .undefinedBehavior := by
  have hLM := fun idx hi hg => lmTableCheckOf_sound lmTadAuthority lmTadAuthority_tableCheck tb idx hi hg
  have hTr := fun idx hi => tadTrustedObserve_cell tb idx hi
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  all_goals first
    | (rw [hTr _ (by decide)]; cases tb <;> rfl)
    | (rw [hLM _ (by decide) (by decide)]; cases tb <;> rfl)
    | (change lmTadToVerdict (lmTadObserve tb 86) = some .unsupported;
       rw [lmTad_ungated_failClosed tb 86 (by decide) rfl]; rfl)

/-- Lifted F1/F2/F10/F16/F18 & universal Tree Borrows `beforeMemoryRead` agreement companions from
both shards. -/
theorem tad_lifted_companions :
    type_of% mrTad_ub_and_abort_reason_locks ∧
    type_of% mrTad_f16_null_fnPtr_and_nonZero_companion ∧
    type_of% mrTad_f16_decodeDiscriminant_vs_typeDecode_companion ∧
    type_of% mrTad_f18_ref_and_box_never_companion ∧
    type_of% mrTad_validity_uninhabited_and_nonvacuity ∧
    type_of% @tadBeforeMemoryRead_agrees_with_vendored_beforeMemoryRead ∧
    type_of% lmTad_f2_assert_split_witness ∧
    type_of% lmTad_f18_ref_and_box_never_split ∧
    type_of% lmTad_f1_abort_and_f10_f16_companions ∧
    type_of% lmTad_ub_reason_locks ∧
    type_of% lmTad_nonzero_checkScalar_structured ∧
    type_of% lmTad_honest_unsupported_hook_companions ∧
    type_of% mrTad_case63_tree_borrows_causality ∧
    type_of% lmTad_case63_tree_borrows_causality ∧
    type_of% lmTad_f2_assert_split_nonvacuity ∧
    type_of% mrTad_ub_reason_locks_complete ∧
    type_of% mrTad_assertSplit_reason_locks ∧
    type_of% @mrPairU8NeverTy_decode_universal ∧
    type_of% @mrZstUninhabitedTy_decode_universal ∧
    type_of% mrTad_ungated_failClosed ∧
    type_of% lmTad_ub_reason_locks_complete ∧
    type_of% lmTad_align_checkPtrAlign_structured ∧
    type_of% lmTadObserve_rawErr_same_exec ∧
    type_of% lmTad_ungated_failClosed ∧
    type_of% mrTad_scalar_width_from_minirust_type :=
  ⟨mrTad_ub_and_abort_reason_locks,
   mrTad_f16_null_fnPtr_and_nonZero_companion,
   mrTad_f16_decodeDiscriminant_vs_typeDecode_companion,
   mrTad_f18_ref_and_box_never_companion,
   mrTad_validity_uninhabited_and_nonvacuity,
   @tadBeforeMemoryRead_agrees_with_vendored_beforeMemoryRead,
   lmTad_f2_assert_split_witness,
   lmTad_f18_ref_and_box_never_split,
   lmTad_f1_abort_and_f10_f16_companions,
   lmTad_ub_reason_locks,
   lmTad_nonzero_checkScalar_structured,
   lmTad_honest_unsupported_hook_companions,
   mrTad_case63_tree_borrows_causality,
   lmTad_case63_tree_borrows_causality,
   lmTad_f2_assert_split_nonvacuity,
   mrTad_ub_reason_locks_complete,
   mrTad_assertSplit_reason_locks,
   @mrPairU8NeverTy_decode_universal,
   @mrZstUninhabitedTy_decode_universal,
   mrTad_ungated_failClosed,
   lmTad_ub_reason_locks_complete,
   lmTad_align_checkPtrAlign_structured,
   lmTadObserve_rawErr_same_exec,
   lmTad_ungated_failClosed,
   mrTad_scalar_width_from_minirust_type⟩

/-- **Full 116 × 2 gate partition for BOTH real authorities**: on every catalog cell and mode, each
authority either matches the frozen Trusted verdict (gated) or honestly reports `.unsupported`
(ungated) — there is NO cell on which either authority asserts an uncertified verdict. -/
theorem tad_full_gate_partition (tb : Bool) (idx : Nat) (hi : idx < tadCaseCount) :
    (if mrGateIdx idx then mrTadAuthority.verdict tb idx = some (tadTrustedObserve tb idx)
     else mrTadAuthority.verdict tb idx = some .unsupported) ∧
    (if lmGateIdx idx then lmTadAuthority.verdict tb idx = some (tadTrustedObserve tb idx)
     else lmTadAuthority.verdict tb idx = some .unsupported) := by
  constructor
  · cases hg : mrGateIdx idx
    · simp only [Bool.false_eq_true, ↓reduceIte]
      show mrTadToVerdict (mrTadObserve tb idx) = _
      rw [mrTad_ungated_failClosed tb idx hi hg]; rfl
    · simp only [↓reduceIte]
      rw [tadTrustedObserve_cell tb idx hi]
      exact mrTableCheckOf_sound mrTadAuthority mrTadAuthority_tableCheck tb idx hi hg
  · cases hg : lmGateIdx idx
    · simp only [Bool.false_eq_true, ↓reduceIte]
      show lmTadToVerdict (lmTadObserve tb idx) = _
      rw [lmTad_ungated_failClosed tb idx hi hg]; rfl
    · simp only [↓reduceIte]
      rw [tadTrustedObserve_cell tb idx hi]
      exact lmTableCheckOf_sound lmTadAuthority lmTadAuthority_tableCheck tb idx hi hg

/-- **Every UB verdict on every gated cell is reason-locked in BOTH modes**: for each mode and each
cell where Trusted reports UB, if the cell is MR-gated then MiniRust stops with the exact expected
reason (and the real MR observer agrees), and if it is LM-gated then vendored Miri raises the
expected reason (and the real LM observer agrees). -/
theorem tad_all_gated_ub_cells_reason_locked (tb : Bool) (idx : Nat) (hi : idx < tadCaseCount)
    (hu : tadTrustedObserve tb idx = .undefinedBehavior) :
    (mrGateIdx idx = true → mrUbCellOk tb idx = true) ∧
    (lmGateIdx idx = true → lmUbCellOk tb idx = true) := by
  rw [tadTrustedObserve_cell tb idx hi] at hu
  exact ⟨fun hg => mrTad_ub_reason_locks_complete.2 tb idx
      (mrTad_ub_reason_locks_complete.1 tb idx hi hg hu),
    fun hg => lmTad_ub_reason_locks_complete.2 tb idx
      (lmTad_ub_reason_locks_complete.1 tb idx hi hg hu)⟩

/-! ## §3. Comprehensive `run_cmd` Anti-Forgery, Mutual Isolation, Reachability, & Axiom Audit -/

section ComprehensiveAudit
open Lean Meta Elab Command

run_cmd do
  let env ← getEnv
  let bNs := `Anneal.Mir.TypeAssertDiscriminantBundle
  let mrNs := `MiniRustSpec.TypeAssertDiscriminantMR
  let lmNs := `LeanMiriSpec.TypeAssertDiscriminantLM
  let tNs := `Anneal.Mir.TypeAssertDiscriminantIntrinsicsTests

  -- 1. KERNEL ANTI-FORGERY CONTROL SUITE:
  --    Every forged control MUST be a well-typed `Prop` REJECTED BY THE KERNEL (`type mismatch`),
  --    paired 1-for-1 with an honest twin ACCEPTED BY THE KERNEL!
  let tadObsTy := mkConst (bNs ++ `TadObs)
  let tadNormTy := mkConst (bNs ++ `TadNormalObs)
  let optTadObsTy := mkApp (mkConst ``Option [0]) tadObsTy
  let boolTy := mkConst ``Bool
  let natTy := mkConst ``Nat
  let mrObsTy := mkConst (mrNs ++ `MrTadObs)
  let lmObsTy := mkConst (lmNs ++ `LmTadObs)
  let obsScalar (b w : Nat) : Expr :=
    mkApp (mkConst (bNs ++ `TadObs.returns))
      (mkApp2 (mkConst (bNs ++ `TadNormalObs.scalar)) (mkNatLit b) (mkNatLit w))
  let obsUnit : Expr :=
    mkApp (mkConst (bNs ++ `TadObs.returns)) (mkConst (bNs ++ `TadNormalObs.unit))
  let obsAbort : Expr :=
    mkApp (mkConst (bNs ++ `TadObs.returns)) (mkConst (bNs ++ `TadNormalObs.abort))
  let obsUb : Expr := mkConst (bNs ++ `TadObs.undefinedBehavior)
  let obsUnsup : Expr := mkConst (bNs ++ `TadObs.unsupported)
  let someObs (e : Expr) : Expr := mkApp2 (mkConst ``Option.some [0]) tadObsTy e
  let mkEqExpr (ty lhs rhs : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) ty lhs rhs
  let mkReflExpr (ty lhs : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) ty lhs
  let mkThmD (name ty pf : Expr → Expr → Declaration) := (name, ty, pf)
  let _ := mkThmD
  let thmDecl (n : Name) (ty val : Expr) : Declaration :=
    .thmDecl { name := n, levelParams := [], type := ty, value := val }
  let eqCtl (label : String) (tag : Name) (ty lhs bad good : Expr) :
      String × Declaration × Declaration :=
    (label,
      thmDecl (tNs ++ `forged ++ tag) (mkEqExpr ty lhs bad) (mkReflExpr ty lhs),
      thmDecl (tNs ++ `honest ++ tag) (mkEqExpr ty lhs good) (mkReflExpr ty lhs))

  let trObs (tb : Bool) (i : Nat) : Expr :=
    mkApp2 (mkConst (bNs ++ `tadTrustedObserve)) (toExpr tb) (mkNatLit i)
  let mrObs (tb : Bool) (i : Nat) : Expr :=
    mkApp2 (mkConst (mrNs ++ `mrTadObserve)) (toExpr tb) (mkNatLit i)
  let lmObsU (tb : Bool) (i : Nat) : Expr :=
    mkApp2 (mkConst (lmNs ++ `lmTadObserveU)) (toExpr tb) (mkNatLit i)
  let f2SplitU (tb : Bool) (i : Nat) : Expr :=
    mkApp2 (mkConst (lmNs ++ `lmCheckAssertSplitCellU)) (toExpr tb) (mkNatLit i)
  let decodeMalformed : Expr :=
    mkApp (mkConst (bNs ++ `tadDecode))
      (mkAppN (mkConst ``Prod.mk [0, 0])
        #[natTy, mkApp2 (mkConst ``Prod [0, 0]) natTy natTy, mkNatLit 1,
          mkAppN (mkConst ``Prod.mk [0, 0]) #[natTy, natTy, mkNatLit 1, mkNatLit 0]])
  let optNormTy := mkApp (mkConst ``Option [0]) tadNormTy
  let noneNorm : Expr := mkApp (mkConst ``Option.none [0]) tadNormTy
  let someUnitNorm : Expr := mkApp2 (mkConst ``Option.some [0]) tadNormTy (mkConst (bNs ++ `TadNormalObs.unit))

  -- Mutated authority control: flip case 63 in `mrTadAuthority` so `mrTableCheckOf` MUST fail!
  let badMrAuth ← liftTermElabM <| MetaM.run' <| do
    let badObs ← withLocalDeclD `tb boolTy fun tb => withLocalDeclD `idx natTy fun idx => do
      let cond := mkApp2 (mkConst ``Nat.beq) idx (mkNatLit 63)
      let body := mkApp4 (mkConst ``cond [1]) mrObsTy cond
        (mkConst (mrNs ++ `MrTadObs.ub))
        (mkApp2 (mkConst (mrNs ++ `mrTadObserve)) tb idx)
      mkLambdaFVars #[tb, idx] body
    return mkApp3 (mkConst (bNs ++ `TadMrAuthority.mk))
      mrObsTy badObs (mkConst (mrNs ++ `mrTadToVerdict))
  let badLmAuth ← liftTermElabM <| MetaM.run' <| do
    let badObs ← withLocalDeclD `tb boolTy fun tb => withLocalDeclD `idx natTy fun idx => do
      let cond := mkApp2 (mkConst ``Nat.beq) idx (mkNatLit 0)
      let body := mkApp4 (mkConst ``cond [1]) lmObsTy cond
        (mkConst (lmNs ++ `LmTadObs.ub))
        (mkApp2 (mkConst (lmNs ++ `lmTadObserveU)) tb idx)
      mkLambdaFVars #[tb, idx] body
    return mkApp3 (mkConst (bNs ++ `TadLmAuthority.mk))
      lmObsTy badObs (mkConst (lmNs ++ `lmTadToVerdict))

  let controls : List (String × Declaration × Declaration) :=
    [ eqCtl "Trusted case 0 size_of::<u32>() forged as 8 instead of 4"
        `trCase0 tadObsTy (trObs false 0) (obsScalar 8 8) (obsScalar 4 8),
      eqCtl "Trusted case 63 Tree Borrows forged as 255 instead of UB"
        `trCase63Tb tadObsTy (trObs true 63) (obsScalar 255 1) obsUb,
      eqCtl "Trusted case 63 basic forged as UB instead of 255"
        `trCase63Basic tadObsTy (trObs false 63) obsUb (obsScalar 255 1),
      eqCtl "Trusted case 78 float_to_int UB forged as i32::MIN"
        `trCase78 tadObsTy (trObs false 78) (obsScalar 2147483648 4) obsUb,
      eqCtl "Trusted case 116 out-of-range forged as UB instead of unsupported"
        `trOob116 tadObsTy (trObs false 116) obsUb obsUnsup,
      eqCtl "Codec malformed wire (1, 1, 0) forged as some .unit instead of none"
        `codecMalformed optNormTy decodeMalformed someUnitNorm noneNorm,
      eqCtl "MR case 63 basic forged as UB instead of okScalar 255 1"
        `mrCase63Basic mrObsTy (mrObs false 63)
        (mkConst (mrNs ++ `MrTadObs.ub))
        (mkApp2 (mkConst (mrNs ++ `MrTadObs.okScalar)) (mkNatLit 255) (mkNatLit 1)),
      eqCtl "MR case 63 Tree Borrows forged as okScalar 255 1 instead of UB"
        `mrCase63Tb mrObsTy (mrObs true 63)
        (mkApp2 (mkConst (mrNs ++ `MrTadObs.okScalar)) (mkNatLit 255) (mkNatLit 1))
        (mkConst (mrNs ++ `MrTadObs.ub)),
      eqCtl "MR case 69 abort_immediate forged as okUnit instead of okAbort"
        `mrCase69 mrObsTy (mrObs false 69)
        (mkConst (mrNs ++ `MrTadObs.okUnit))
        (mkConst (mrNs ++ `MrTadObs.okAbort)),
      eqCtl "MR case 35 assert_zero_valid::<NonZero<u8>>() forged as okUnit instead of okAbort"
        `mrCase35 mrObsTy (mrObs false 35)
        (mkConst (mrNs ++ `MrTadObs.okUnit))
        (mkConst (mrNs ++ `MrTadObs.okAbort)),
      eqCtl "LM case 63 basic forged as UB instead of okScalar 255 1"
        `lmCase63Basic lmObsTy (lmObsU false 63)
        (mkConst (lmNs ++ `LmTadObs.ub))
        (mkApp2 (mkConst (lmNs ++ `LmTadObs.okScalar)) (mkNatLit 255) (mkNatLit 1)),
      eqCtl "LM case 63 Tree Borrows forged as okScalar 255 1 instead of UB"
        `lmCase63Tb lmObsTy (lmObsU true 63)
        (mkApp2 (mkConst (lmNs ++ `LmTadObs.okScalar)) (mkNatLit 255) (mkNatLit 1))
        (mkConst (lmNs ++ `LmTadObs.ub)),
      eqCtl "LM case 89 offset_of uninit operand forged as okScalar 4 8 instead of UB"
        `lmCase89 lmObsTy (lmObsU false 89)
        (mkApp2 (mkConst (lmNs ++ `LmTadObs.okScalar)) (mkNatLit 4) (mkNatLit 8))
        (mkConst (lmNs ++ `LmTadObs.ub)),
      eqCtl "LM F2 assertSplit case 35 forged as false instead of true"
        `lmF2Case35 boolTy (f2SplitU false 35) (toExpr false) (toExpr true),
      eqCtl "LM F2 assertSplit case 94 Box<u32> uninit forged as false instead of true"
        `lmF2Case94 boolTy (f2SplitU true 94) (toExpr false) (toExpr true),
      eqCtl "Mutated MR authority (case 63 corrupted) forged to pass mrTableCheckOf"
        `mutatedMrAuth boolTy
        (mkApp (mkConst (bNs ++ `mrTableCheckOf)) badMrAuth)
        (toExpr true) (toExpr false),
      eqCtl "Mutated LM authority (case 0 corrupted) forged to pass lmTableCheckOf"
        `mutatedLmAuth boolTy
        (mkApp (mkConst (bNs ++ `lmTableCheckOf)) badLmAuth)
        (toExpr true) (toExpr false) ]
  let bundleMrPosVal ← liftTermElabM <| MetaM.run' <| do
    let pos ← mkAppM ``DualCorrespondenceBundle.mrPositive #[mkConst (tNs ++ `tadUnifiedDualBundle)]
    let p ← mkAppM ``PositiveWitness.p #[pos]
    mkAppM ``Fin.val #[p]
  let elabT (stx : Term) : CommandElabM Expr := liftTermElabM do
    let e ← Term.elabTerm stx none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let mrChildTb ← elabT (← `(mrRun true (mrProg63With true true)))
  let mrUnprotTb ← elabT (← `(mrRun true (mrProg63With false false)))
  let lmChildTb ← elabT (← `(tadRunWithSetupU true (tadSetupCase63ControlU true .FnEntry)
    "discriminant_value" #[tyOrdering] layI8))
  let lmUnprotTb ← elabT (← `(tadRunWithSetupU true (tadSetupCase63ControlU false .Default)
    "discriminant_value" #[tyOrdering] layI8))
  let lmProtDisabled ← elabT (← `(tadCase63ProtectedDisabledU tadSetupCase63U true))
  let lmNonVac53 ← elabT (← `(lmAssertSplitNonVacuousU true 53))
  let lmNonVac94 ← elabT (← `(lmAssertSplitNonVacuousU false 94))
  let mrUbCell63 ← elabT (← `(mrUbCellOk true 63))
  let mrAssert36 ← elabT (← `(mrAssertSplitReasonOk false 36))
  let mrAssert94 ← elabT (← `(mrAssertSplitReasonOk true 94))
  let lmUbCell103 ← elabT (← `(lmUbCellOkU false 103))
  let lmUbCell108 ← elabT (← `(lmUbCellOkU true 108))
  let lmUbCell111 ← elabT (← `(lmUbCellOkU true 111))
  let lmUngated26 ← elabT (← `(lmTadObserveU true 26))
  let mrUngated74 ← elabT (← `(mrTadObserve false 74))
  let mrWidth57Bad ← elabT (← `(mrRun true (mrProg57WidthControl 2)))
  let mrFuel0 ← elabT (← `(mrRunM (M := MiniRustSpec.Interp.BM) () mrUnitReturnProg 0))
  let lmDivSplit28 ← elabT (← `(lmCheckAssertSplitCellU true 28))
  let lmDivCall43 ← elabT (← `((tadEvalIntrinsicRawU ⟨LeanMiriSpec.HeapAllocAndWidePtrLM.lmInit false, none⟩
    "assert_zero_valid" #[tyRefU32] #[] layUnit none true).obs))
  let lmRealObs (tb : Bool) (i : Nat) : Expr :=
    mkApp2 (mkConst (lmNs ++ `lmTadObserve)) (toExpr tb) (mkNatLit i)
  let assertBundleMrPosVal ← liftTermElabM <| MetaM.run' <| do
    let pos ← mkAppM ``DualCorrespondenceBundle.mrPositive #[mkConst (tNs ++ `tadAssertionDualBundle)]
    let p ← mkAppM ``PositiveWitness.p #[pos]
    mkAppM ``Fin.val #[p]
  let discrBundleMrPosVal ← liftTermElabM <| MetaM.run' <| do
    let pos ← mkAppM ``DualCorrespondenceBundle.mrPositive #[mkConst (tNs ++ `tadDiscriminantDualBundle)]
    let p ← mkAppM ``PositiveWitness.p #[pos]
    mkAppM ``Fin.val #[p]
  let mrOk255 : Expr := mkApp2 (mkConst (mrNs ++ `MrTadObs.okScalar)) (mkNatLit 255) (mkNatLit 1)
  let lmOk255 : Expr := mkApp2 (mkConst (lmNs ++ `LmTadObs.okScalar)) (mkNatLit 255) (mkNatLit 1)
  let controls := controls ++
    [ eqCtl "Dual bundle mrPositive.p.val forged as 0 instead of 57"
        `bundleMrPosVal natTy bundleMrPosVal (mkNatLit 0) (mkNatLit 57),
      eqCtl "Assertion dual bundle mrPositive.p.val forged as 57 instead of 25"
        `assertBundleMrPosVal natTy assertBundleMrPosVal (mkNatLit 57) (mkNatLit 25),
      eqCtl "Discriminant dual bundle mrPositive.p.val forged as 0 instead of 57"
        `discrBundleMrPosVal natTy discrBundleMrPosVal (mkNatLit 0) (mkNatLit 57),
      eqCtl "MR verdict case 57 forged as some .returns .abort instead of some (.returns (.scalar 255 1))"
        `mrVerdict57 optTadObsTy
        (mkApp3 (mkConst (bNs ++ `TadMrAuthority.verdict)) (mkConst (mrNs ++ `mrTadAuthority)) (toExpr false) (mkNatLit 57))
        (someObs obsAbort) (someObs (obsScalar 255 1)),
      eqCtl "LM verdict case 25 forged as some .returns .abort instead of some (.returns .unit)"
        `lmVerdict25 optTadObsTy
        (mkApp (mkConst (lmNs ++ `lmTadToVerdict)) (lmObsU false 25))
        (someObs obsAbort) (someObs obsUnit),
      -- Direct forged controls on NON-UNROLLED `lmTadObserve`!
      eqCtl "REAL non-unrolled lmTadObserve case 0 size_of::<u32>() forged as 8 instead of 4"
        `realLmCase0 lmObsTy (lmRealObs false 0)
        (mkApp2 (mkConst (lmNs ++ `LmTadObs.okScalar)) (mkNatLit 8) (mkNatLit 8))
        (mkApp2 (mkConst (lmNs ++ `LmTadObs.okScalar)) (mkNatLit 4) (mkNatLit 8)),
      eqCtl "REAL non-unrolled lmTadObserve case 6 align_of::<Align64Zst>() forged as 1 instead of 64"
        `realLmCase6 lmObsTy (lmRealObs false 6)
        (mkApp2 (mkConst (lmNs ++ `LmTadObs.okScalar)) (mkNatLit 1) (mkNatLit 8))
        (mkApp2 (mkConst (lmNs ++ `LmTadObs.okScalar)) (mkNatLit 64) (mkNatLit 8)),
      eqCtl "REAL non-unrolled lmTadObserve case 69 abort_immediate forged as okUnit instead of okAbort"
        `realLmCase69 lmObsTy (lmRealObs false 69)
        (mkConst (lmNs ++ `LmTadObs.okUnit)) (mkConst (lmNs ++ `LmTadObs.okAbort)),
      eqCtl "REAL non-unrolled lmTadObserve case 78 float_to_int UB forged as okScalar 0 4 instead of ub"
        `realLmCase78 lmObsTy (lmRealObs false 78)
        (mkApp2 (mkConst (lmNs ++ `LmTadObs.okScalar)) (mkNatLit 0) (mkNatLit 4))
        (mkConst (lmNs ++ `LmTadObs.ub)),
      eqCtl "REAL non-unrolled lmTadObserve case 116 out-of-range forged as ub instead of unsupported"
        `realLmOob116 lmObsTy (lmRealObs true 116)
        (mkConst (lmNs ++ `LmTadObs.ub)) (mkConst (lmNs ++ `LmTadObs.unsupported)),
      -- Case-63 causality: a `tb`-keyed fake-out would make these one-bit controls UB too.
      eqCtl "MR case-63 child-read control under MachTB forged as UB instead of 255"
        `mrCase63ChildTb mrObsTy mrChildTb (mkConst (mrNs ++ `MrTadObs.ub)) mrOk255,
      eqCtl "MR case-63 unprotected foreign-read control under MachTB forged as UB instead of 255"
        `mrCase63UnprotTb mrObsTy mrUnprotTb (mkConst (mrNs ++ `MrTadObs.ub)) mrOk255,
      eqCtl "LM case-63 child-read control under BorrowTree forged as UB instead of 255"
        `lmCase63ChildTb lmObsTy lmChildTb (mkConst (lmNs ++ `LmTadObs.ub)) lmOk255,
      eqCtl "LM case-63 unprotected foreign-read control under BorrowTree forged as UB instead of 255"
        `lmCase63UnprotTb lmObsTy lmUnprotTb (mkConst (lmNs ++ `LmTadObs.ub)) lmOk255,
      eqCtl "LM case-63 vendored ProtectedDisabled(Unique) status forged as absent"
        `lmCase63ProtDisabled boolTy lmProtDisabled (toExpr false) (toExpr true),
      eqCtl "LM F2 case 53 non-vacuity (reason + valid-fill control) forged as false"
        `lmF2NonVac53 boolTy lmNonVac53 (toExpr false) (toExpr true),
      eqCtl "LM F2 case 94 Box<u32> non-vacuity (uninit UB + live-ptr valid control) forged as false"
        `lmF2NonVac94 boolTy lmNonVac94 (toExpr false) (toExpr true),
      eqCtl "MR UB cell 63 (MachTB exact reason + observer consistency) forged as false"
        `mrUbCell63Tb boolTy mrUbCell63 (toExpr false) (toExpr true),
      eqCtl "MR assertSplit cell 36 (&u32 null safe pointer exact checkValueUb stage) forged as false"
        `mrAssertSplit36 boolTy mrAssert36 (toExpr false) (toExpr true),
      eqCtl "MR assertSplit cell 94 (Box<u32> uninit exact decodeRejected stage) forged as false"
        `mrAssertSplit94 boolTy mrAssert94 (toExpr false) (toExpr true),
      eqCtl "LM UB cell 103 (vendored checkPtrAlign misaligned Option<u32>) forged as false"
        `lmUbCell103Basic boolTy lmUbCell103 (toExpr false) (toExpr true),
      eqCtl "LM UB cell 108 (vendored checkPtrAlign misaligned &Align64Zst) forged as false"
        `lmUbCell108Tb boolTy lmUbCell108 (toExpr false) (toExpr true),
      eqCtl "LM UB cell 111 (treeBorrows UAF reason + observer consistency) forged as false"
        `lmUbCell111Tb boolTy lmUbCell111 (toExpr false) (toExpr true),
      eqCtl "LM ungated assertSplit case 26 forged as the Miri NOP okUnit instead of unsupported"
        `lmUngated26Tb lmObsTy lmUngated26 (mkConst (lmNs ++ `LmTadObs.okUnit))
        (mkConst (lmNs ++ `LmTadObs.unsupported)),
      eqCtl "MR ungated float case 74 forged as okScalar 0 1 instead of unsupported"
        `mrUngated74 mrObsTy mrUngated74
        (mkApp2 (mkConst (mrNs ++ `MrTadObs.okScalar)) (mkNatLit 0) (mkNatLit 1))
        (mkConst (mrNs ++ `MrTadObs.unsupported)),
      eqCtl "LM diverging F2 assertSplit case 28 (fCallDiv ret=none + ValidityVisitor) forged as false"
        `lmDivSplit28Tb boolTy lmDivSplit28 (toExpr false) (toExpr true),
      eqCtl "LM diverging assert_zero_valid::<&u32>() (case 43, ret=none) forged as okAbort instead of ub"
        `lmDivCall43 lmObsTy lmDivCall43
        (mkConst (lmNs ++ `LmTadObs.okAbort))
        (mkConst (lmNs ++ `LmTadObs.ub)),
      eqCtl "MR case-57 width literal 2 (disagreeing with MiniRust i8 size 1) forged as unsupported instead of specPanic"
        `mrWidth57Bad mrObsTy mrWidth57Bad
        (mkConst (mrNs ++ `MrTadObs.unsupported))
        (mkConst (mrNs ++ `MrTadObs.specPanic)),
      eqCtl "MR fuel-0 exhaustion on mrUnitReturnProg forged as unsupported instead of specPanic"
        `mrFuel0 mrObsTy mrFuel0
        (mkConst (mrNs ++ `MrTadObs.unsupported))
        (mkConst (mrNs ++ `MrTadObs.specPanic)) ]

  let savedEnv ← getEnv
  let tryKernelAdd (d : Declaration) : CoreM (Option String) := do
    let r ← try Lean.addDecl d; pure none
      catch ex => pure (some (← ex.toMessageData.toString))
    setEnv savedEnv
    return r
  let mut seenNames : NameSet := {}
  let mut rejectedCount : Nat := 0
  let mut honestCount : Nat := 0
  for (label, forgedD, honestD) in controls do
    let (.thmDecl fVal, .thmDecl hVal) := (forgedD, honestD)
      | throwError "anti-forgery control {label}: expected thmDecl pair"
    if seenNames.contains fVal.name || seenNames.contains hVal.name then
      throwError "anti-forgery control {label}: duplicate control name"
    seenNames := seenNames.insert fVal.name |>.insert hVal.name
    if fVal.type == hVal.type then
      throwError "anti-forgery control {label}: forged and honest types are identical"
    -- 1a. Verify forged statement is a well-typed `Prop`!
    let fSort ← liftTermElabM <| MetaM.run' <| inferType fVal.type
    unless fSort == mkSort 0 do
      throwError "anti-forgery control {label}: forged statement is not a well-typed Prop (got {fSort})"
    -- 1b. Verify kernel REJECTS forged decl with `(kernel)` + `type mismatch`!
    match ← liftCoreM <| tryKernelAdd forgedD with
    | none => throwError "anti-forgery FAILURE: kernel accepted forged control: {label}"
    | some msg =>
      unless (msg.splitOn "(kernel)").length > 1 && (msg.splitOn "type mismatch").length > 1 do
        throwError "anti-forgery FAILURE: forged control rejected for wrong reason (expected (kernel) type mismatch): {label} => {msg}"
      rejectedCount := rejectedCount + 1
    -- 1c. Verify kernel ACCEPTS honest twin!
    match ← liftCoreM <| tryKernelAdd honestD with
    | none => honestCount := honestCount + 1
    | some msg =>
      throwError "anti-forgery FAILURE: kernel rejected honest twin for {label}: {msg}"
  unless rejectedCount ≥ 46 && rejectedCount == honestCount do
    throwError "anti-forgery audit vacuous: rejected={rejectedCount}, honest={honestCount}"

  -- 2. MUTUAL 3-WAY IMPORT ISOLATION across Bundle, MR, and LM — over the full TRANSITIVE
  --    import closure of each module (a forbidden module smuggled in through an intermediate
  --    import is caught), with walker self-tests.
  let importClosure (root : Name) : CommandElabM (Array Name) := do
    let mut seen : NameSet := {}
    let mut order : Array Name := #[]
    let mut todo : Array Name := #[root]
    while !todo.isEmpty do
      let m := todo.back!
      todo := todo.pop
      if seen.contains m then continue
      seen := seen.insert m
      order := order.push m
      let some idx := env.getModuleIdx? m
        | throwError "missing module {m} in environment"
      for imp in env.header.moduleData[idx.toNat]!.imports do
        unless seen.contains imp.module do todo := todo.push imp.module
    return order
  let checkModuleImports (modName : Name) (forbiddenPrefixes : List Name) : CommandElabM (Array Name) := do
    let closure ← importClosure modName
    for m in closure do
      for pref in forbiddenPrefixes do
        if pref.isPrefixOf m then
          throwError "mutual import-isolation violation: {modName} transitively imports forbidden {m}"
    return closure
  let bClosure ← checkModuleImports bNs [`MiniRustSpec, `Miri, `LeanMiriSpec]
  let mrClosure ← checkModuleImports mrNs [`Miri, `LeanMiriSpec]
  let lmClosure ← checkModuleImports lmNs [`MiniRustSpec]
  -- Walker self-tests: the closures are genuinely transitive and non-vacuous.
  unless mrClosure.contains `MiniRustSpec.Interp && mrClosure.contains bNs && mrClosure.contains `Trusted do
    throwError "import-closure self-test failed: MR closure misses MiniRustSpec.Interp / Bundle / Trusted"
  unless lmClosure.contains `Miri.Interpreter.Intrinsics && lmClosure.contains `Miri.Interpreter.ValidityVisitor &&
      lmClosure.contains bNs do
    throwError "import-closure self-test failed: LM closure misses vendored Miri / Bundle"
  unless bClosure.contains `Trusted && !(bClosure.contains mrNs) && !(bClosure.contains lmNs) do
    throwError "import-closure self-test failed: Bundle closure malformed"

  -- 3. DEFINITION-ONLY EXECUTION-PATH REACHABILITY & ANTI-CONTAMINATION across all 3 authorities!
  let defReachFrom (root : Name) : NameSet := Id.run do
    let mut seen : NameSet := {}
    let mut todo : Array Name := #[root]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      if let some (.defnInfo v) := env.find? n then
        for d in v.value.getUsedConstants do
          if !seen.contains d then todo := todo.push d
    return seen
  let trReach := defReachFrom (bNs ++ `tadTrustedObserve)
  let tr08Reach := defReachFrom (bNs ++ `tadTrustedV08Observe)
  let mrReach := defReachFrom (mrNs ++ `mrTadObserve)
  let lmReach := defReachFrom (lmNs ++ `lmTadObserve)
  let valReach := defReachFrom (lmNs ++ `lmTadValidateFill)
  let livePtrReach := defReachFrom (lmNs ++ `lmTadValidateLivePtr)
  let bundleReach := defReachFrom (tNs ++ `tadUnifiedDualBundle)
  let assertBundleReach := defReachFrom (tNs ++ `tadAssertionDualBundle)
  let discrBundleReach := defReachFrom (tNs ++ `tadDiscriminantDualBundle)
  for (label, seen, reqs) in [
      ("Trusted V06", trReach, [`Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn]),
      ("Trusted V08", tr08Reach, [`Trusted.Rustc.V2026_08_01.MirSemantics.stepMirFn]),
      ("MR", mrReach,
        [`MiniRustSpec.Interp.stepM, `MiniRustSpec.Interp.evalValueM,
         `MiniRustSpec.Interp.evalIntrinsicM, `MiniRustSpec.Interp.decodeDiscriminantM,
         `MiniRustSpec.Interp.Type.layout, `MiniRustSpec.Interp.Type.decodeM,
         `MiniRustSpec.Interp.checkValueM, mrNs ++ `mrLocalTySizeM,
         `MiniRustSpec.Interp.TBM, `MiniRustSpec.Interp.BM]),
      ("LM", lmReach,
        [`Miri.Interpreter.Intrinsics.eval, `Miri.Interpreter.readImmediate,
         `Miri.Memory.AllocationAccess.getPtrAlloc, `Miri.Memory.checkPtrAlign,
         `Miri.TreeBorrows.BorrowTree.performBorrowAccessRange,
         `Miri.Interpreter.Discriminant.readDiscriminant, `Miri.Interpreter.IntrinsicFloat.toIntegerChecked]),
      ("LM Validity", valReach,
        [`Miri.Interpreter.ValidityVisitor.visit, `Miri.Memory.Validity.checkScalar,
         `Miri.Memory.checkPtrAlign, `Miri.Memory.isPtrMisaligned]),
      ("LM Live-Ptr Validity", livePtrReach,
        [`Miri.Memory.Allocation.writeScalar, `Miri.Interpreter.ValidityVisitor.visit,
         `Miri.Memory.Validity.checkScalar]),
      ("Unified Bundle", bundleReach,
        [bNs ++ `mkTadDualBundle, mrNs ++ `mrTadAuthority, lmNs ++ `lmTadAuthority]),
      ("Assertion Bundle", assertBundleReach,
        [bNs ++ `mkTadDomainBundle, mrNs ++ `mrTadAuthority, lmNs ++ `lmTadAuthority]),
      ("Discriminant Bundle", discrBundleReach,
        [bNs ++ `mkTadDomainBundle, mrNs ++ `mrTadAuthority, lmNs ++ `lmTadAuthority]) ] do
    for r in reqs do
      unless seen.contains r do
        throwError "execution-path reachability failure ({label}): missing {r}"
  -- Verify NONE of the three real bundles use `frozenMrAuthority` or `frozenLmAuthority`!
  for (label, seen) in [
      ("tadUnifiedDualBundle", bundleReach),
      ("tadAssertionDualBundle", assertBundleReach),
      ("tadDiscriminantDualBundle", discrBundleReach) ] do
    if seen.contains (bNs ++ `frozenMrAuthority) || seen.contains (bNs ++ `frozenLmAuthority) then
      throwError "anti-forgery violation: {label} references frozen reference authority!"
  -- Verify mutual anti-contamination!
  for f in [bNs ++ `tadExpectedV06, bNs ++ `tadTrustedObserve, `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn,
            lmNs ++ `lmTadObserve, `Miri.Interpreter.Intrinsics.eval] do
    if mrReach.contains f then
      throwError "anti-contamination violation: mrTadObserve reaches {f}"
  for f in [bNs ++ `tadExpectedV06, bNs ++ `tadTrustedObserve, `Trusted.Rustc.V2026_06_01.MirSemantics.stepMirFn,
            mrNs ++ `mrTadObserve, `MiniRustSpec.Interp.stepM] do
    if lmReach.contains f then
      throwError "anti-contamination violation: lmTadObserve reaches {f}"

  -- 4. EXHAUSTIVE AXIOM, ZERO-`_unsafe_rec`, & NON-TRIVIAL THEOREM AUDIT ACROSS ALL 4 MODULES!
  let isConstructiveAx (a : Name) : Bool := a == ``propext || a == ``Quot.sound
  let isStdAx (a : Name) : Bool := a == ``propext || a == ``Quot.sound || a == ``Classical.choice
  let rec isTrivialProp : Expr → Bool
    | .forallE _ dom body _ =>
      dom.isConstOf ``False ||
      (!body.hasLooseBVar 0 && body == dom.liftLooseBVars 0 1) ||
      isTrivialProp body
    | .letE _ _ _ body _ => isTrivialProp body
    | .mdata _ e => isTrivialProp e
    | e =>
      if e.isConstOf ``True then true
      else if e.isAppOfArity ``Eq 3 then
        e.appFn!.appArg!.consumeMData == e.appArg!.consumeMData
      else if e.isAppOfArity ``HEq 4 then
        e.appFn!.appFn!.appFn!.appArg!.consumeMData == e.appFn!.appArg!.consumeMData &&
          e.appFn!.appFn!.appArg!.consumeMData == e.appArg!.consumeMData
      else if e.isAppOfArity ``Iff 2 then
        e.appFn!.appArg!.consumeMData == e.appArg!.consumeMData
      else if e.isAppOfArity ``And 2 then
        isTrivialProp e.appFn!.appArg! && isTrivialProp e.appArg!
      else if e.isAppOfArity ``Or 2 then
        isTrivialProp e.appFn!.appArg! || isTrivialProp e.appArg!
      else false
  let checkModuleAxioms (modName : Name) (constructiveOnly : Bool) (checkTrivial : Bool) :
      CommandElabM Nat := do
    let some idx := env.getModuleIdx? modName
      | throwError "missing module {modName} for axiom audit"
    let mut count : Nat := 0
    for c in env.header.moduleData[idx.toNat]!.constNames do
      if c.toString.endsWith "_unsafe_rec" then
        throwError "module {modName}: {c} is an `_unsafe_rec` auxiliary"
      if checkTrivial && modName.isPrefixOf c && !c.isInternal then
        if let some (.thmInfo v) := env.find? c then
          if isTrivialProp v.type then
            throwError "module {modName}: public theorem {c} is syntactically trivial"
      for a in ← liftCoreM <| Lean.collectAxioms c do
        if a == ``sorryAx then throwError "module {modName}: {c} depends on sorryAx"
        if a == ``Lean.ofReduceBool || a == ``Lean.trustCompiler then
          throwError "module {modName}: {c} depends on forbidden axiom {a}"
        if constructiveOnly then
          unless isConstructiveAx a do
            throwError "module {modName}: {c} violates constructive purity with axiom {a}"
        else
          unless isStdAx a do
            throwError "module {modName}: {c} depends on non-standard axiom {a}"
      count := count + 1
    return count
  let bCnt ← checkModuleAxioms bNs true true
  let mrCnt ← checkModuleAxioms mrNs false true
  let lmCnt ← checkModuleAxioms lmNs false true
  -- Cross-module certification of ALL LM `*U` unrolled twins (`src = twin`, `src ≠ twin`).
  let some lmModIdx := env.getModuleIdx? lmNs
    | throwError "missing LM module for twin certification"
  let mut lmTwins : Nat := 0
  for c in env.header.moduleData[lmModIdx.toNat]!.constNames do
    if lmNs.isPrefixOf c && !c.isInternal then
      if let some (.defnInfo _) := env.find? c then
        if c.toString.endsWith "U" then
          let eqName := c ++ `eq_src
          match env.find? eqName with
          | some (.thmInfo tv) =>
            match tv.type.eq? with
            | some (_, lhs, rhs) =>
              match lhs.getAppFn, rhs.getAppFn with
              | .const src _, .const dst _ =>
                unless dst == c && src != c do
                  throwError "LM twin audit: {eqName} must equate distinct src = {c}"
                lmTwins := lmTwins + 1
              | _, _ => throwError "LM twin audit: {eqName} endpoints not constants"
            | none => throwError "LM twin audit: {eqName} is not an Eq"
          | _ => throwError "LM twin audit: missing {eqName}"
  if lmTwins < 25 then
    throwError "LM twin certification audit vacuous: only {lmTwins} twins checked"
  -- Also audit ALL local declarations in this test file (no namespace filter, catching `_private.*`!).
  let mut tCnt : Nat := 0
  let mut tThms : Nat := 0
  for (c, info) in env.constants.map₂.toList do
    if c.toString.endsWith "_unsafe_rec" then
      throwError "test module: {c} is an `_unsafe_rec` auxiliary"
    for a in ← liftCoreM <| Lean.collectAxioms c do
      if a == ``sorryAx then throwError "test module: {c} depends on sorryAx"
      if a == ``Lean.ofReduceBool || a == ``Lean.trustCompiler then
        throwError "test module: {c} depends on forbidden axiom {a}"
      unless isStdAx a do
        throwError "test module: {c} depends on non-standard axiom {a}"
    tCnt := tCnt + 1
    if tNs.isPrefixOf c && !c.isInternal then
      if let .thmInfo v := info then
        if isTrivialProp v.type then
          throwError "test module: public theorem {c} is syntactically trivial"
        tThms := tThms + 1
  if bCnt < 300 || mrCnt < 45 || lmCnt < 60 || tCnt < 15 || tThms < 14 then
    throwError "exhaustive axiom audit vacuous: bundle={bCnt}, mr={mrCnt}, lm={lmCnt}, tests={tCnt}, thms={tThms}"
  -- Auditor self-tests!
  if (← liftCoreM <| Lean.collectAxioms ``Classical.em).all isConstructiveAx then
    throwError "auditor self-test failed: Classical.em not caught by constructive filter"
  if (← liftCoreM <| Lean.collectAxioms ``sorryAx).all isStdAx then
    throwError "auditor self-test failed: sorryAx not caught"
  if (← liftCoreM <| Lean.collectAxioms ``Lean.ofReduceBool).all isStdAx then
    throwError "auditor self-test failed: Lean.ofReduceBool not caught"
  let trivEq := mkEqExpr natTy (mkNatLit 1) (mkNatLit 1)
  let eq12 := mkEqExpr natTy (mkNatLit 1) (mkNatLit 2)
  let forallEq := Expr.forallE `x natTy (mkEqExpr natTy (.bvar 0) (.bvar 0)) .default
  let implSelf := Expr.forallE `h eq12 eq12 .default
  let falseImpl := Expr.forallE `h (mkConst ``False) eq12 .default
  let trivAnd := mkApp2 (mkConst ``And) trivEq (mkConst ``True)
  let nonTrivAnd := mkApp2 (mkConst ``And) eq12 trivEq
  let trivOr := mkApp2 (mkConst ``Or) eq12 trivEq
  let nonTrivOr := mkApp2 (mkConst ``Or) eq12 eq12
  let trivIff := mkApp2 (mkConst ``Iff) eq12 eq12
  let nonTrivIff := mkApp2 (mkConst ``Iff) eq12 trivEq
  let trivHEq := mkApp4 (mkConst ``HEq [1]) natTy (mkNatLit 1) natTy (mkNatLit 1)
  let nonTrivHEq := mkApp4 (mkConst ``HEq [1]) natTy (mkNatLit 1) natTy (mkNatLit 2)
  unless isTrivialProp (mkConst ``True) && isTrivialProp trivEq && isTrivialProp forallEq &&
      isTrivialProp implSelf && isTrivialProp falseImpl &&
      isTrivialProp trivAnd && isTrivialProp trivOr && isTrivialProp trivIff && isTrivialProp trivHEq &&
      !isTrivialProp eq12 && !isTrivialProp nonTrivAnd && !isTrivialProp nonTrivOr &&
      !isTrivialProp nonTrivIff && !isTrivialProp nonTrivHEq do
    throwError "auditor self-test failed: isTrivialProp detector broken"

end ComprehensiveAudit

end Anneal.Mir.TypeAssertDiscriminantIntrinsicsTests
