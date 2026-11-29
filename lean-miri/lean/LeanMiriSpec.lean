/-
Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms.
-/

import LeanMiriSpec.Correspondence.Translate
import LeanMiriSpec.Correspondence.Relation
import LeanMiriSpec.Correspondence.Simulation
import LeanMiriSpec.Correspondence.SimLM1_2
import LeanMiriSpec.Correspondence.Witness
import LeanMiriSpec.Correspondence.WitLM1_2
import LeanMiriSpec.Correspondence.SimLM1_3
import LeanMiriSpec.Correspondence.WitLM1_3
import LeanMiriSpec.Correspondence.AllocLM1_4
import LeanMiriSpec.Correspondence.SimLM1_4
import LeanMiriSpec.Correspondence.WitLM1_4
import LeanMiriSpec.Correspondence.AllocLM2_1
import LeanMiriSpec.Correspondence.SimLM2_1
import LeanMiriSpec.Correspondence.WitLM2_1
import LeanMiriSpec.Correspondence.LayoutLM2_2
import LeanMiriSpec.Correspondence.ProjLM2_2
import LeanMiriSpec.Correspondence.SimLM2_2
import LeanMiriSpec.Correspondence.WitLM2_2
import LeanMiriSpec.Correspondence.EnumLM2_3
import LeanMiriSpec.Correspondence.SimLM2_3
import LeanMiriSpec.Correspondence.WitLM2_3
import LeanMiriSpec.Correspondence.UnionLM2_4
import LeanMiriSpec.Correspondence.SimLM2_4
import LeanMiriSpec.Correspondence.WitLM2_4
import LeanMiriSpec.Correspondence.PtrLM3_1
import LeanMiriSpec.Correspondence.SimLM3_1
import LeanMiriSpec.Correspondence.WitLM3_1
import LeanMiriSpec.Correspondence.RefLM3_2
import LeanMiriSpec.Correspondence.SimLM3_2
import LeanMiriSpec.Correspondence.WitLM3_2
import LeanMiriSpec.Correspondence.TreeBorrowsRel
import LeanMiriSpec.Correspondence.SimLM3_3
import LeanMiriSpec.Correspondence.WitLM3_3
import LeanMiriSpec.Correspondence.CallLM4_1
import LeanMiriSpec.Correspondence.SimLM4_1
import LeanMiriSpec.Correspondence.WitLM4_1
import LeanMiriSpec.Correspondence.BitsLM4_2
import LeanMiriSpec.Correspondence.IntrinsicLM4_2
import LeanMiriSpec.Correspondence.NumericLM4_2
import LeanMiriSpec.Correspondence.SaturatingLM4_2
import LeanMiriSpec.Correspondence.ExactDivLM4_2
import LeanMiriSpec.Correspondence.CallLM4_2
import LeanMiriSpec.Correspondence.OffsetLM4_2
import LeanMiriSpec.Correspondence.WriteBytesLM4_2
import LeanMiriSpec.Correspondence.CopyLM4_2
import LeanMiriSpec.Correspondence.SimLM4_2
import LeanMiriSpec.Correspondence.WitLM4_2
import LeanMiriSpec.Correspondence.Safety
import LeanMiriSpec.Correspondence.MiriDiffWitnesses
import LeanMiriSpec.Correspondence.WideSliceDstLM
import LeanMiriSpec.UnwindSetDiscrAndFnPtrLM
import LeanMiriSpec.FloatArithLM
import LeanMiriSpec.ClosureFnPtrLM
import LeanMiriSpec.PtrByteCoherenceLM
import LeanMiriSpec.UnalignedVolatileLM
import LeanMiriSpec.Audit

/-!
# `lean-miri` Correspondence with Anneal's MIR Semantics (`LeanMiriSpec`)

* `LeanMiriSpec.Correspondence.Translate`: syntax, type, and layout translation
  from Anneal's `Trusted.Rustc.V2026_06_01.MirAst` to `Miri.MIR`, together with
  single-threaded `AnnealMachine` and `annealStepHooks` (`RvalueHooks`,
  `ScalarOpsHooks`, `CastHooks`, `ControlHooks`, `TerminatorHooks`,
  `LocalStorageHooks`, `PlaceHooks`, `StepHooks`).
* `LeanMiriSpec.Correspondence.Relation`: dual immediate/indirect simulation
  relations (`ScalarRel`, `ImmediateRel`, `MemPlaceRel`, `LocalRel`, `FrameRel`,
  `MemoryAllocDisjoint`, `StateRel`, `RvalueResultRel`, `StepRel`,
  `StepObsRel`).
* `LeanMiriSpec.Correspondence.Simulation`: single-step and fuel-bounded
  multi-step lockstep simulation and bisimulation theorems for scalar constants,
  copies, arithmetic (wrapping, checked `WithOverflow`, and `Unchecked`),
  division/remainder, bitwise, shift (`Shl`/`Shr`/`ShlUnchecked`/`ShrUnchecked`),
  unary (`Neg`/`Not`), statement (`assign`, `storageLive`, `storageDead`, `nop`),
  and terminator (`goto`, `return_`, `unreachable`) execution.
* `LeanMiriSpec.Correspondence.Witness`: kernel-checked non-vacuity and
  behavioral fidelity witnesses across normal returns, UB traps (`Div` by zero,
  signed `INT_MIN / -1`, OOB and negative signed shifts, `AddUnchecked`
  overflow, `Unreachable`), `(u16, bool)` scalar pairs, Unicode `char`, indirect
  `MemPlaceRel` allocations, `IntToInt` casts, and `SwitchInt` hooks.
* `LeanMiriSpec.Correspondence.SimLM1_2`: `LM-1.2` value- and step-level
  correspondence for boolean `Not`, `Eq`..`Ge` on `bool`/signed/unsigned
  operands, three-way `Cmp`, `IntToInt` casts, and `SwitchInt`
  (`step_stmt_lm1_2_simulation`, `step_terminator_lm1_2_simulation`).
* `LeanMiriSpec.Correspondence.WitLM1_2`: `LM-1.2` non-vacuity witnesses and
  concrete runs on which both machines agree.
* `LeanMiriSpec.Correspondence.SimLM1_3`: `LM-1.3` correspondence for `Assert`
  terminators (`step_terminator_assert_simulation`), `Field` projections of
  scalar pairs, and checked `Add`/`Sub`/`Mul` followed by their overflow
  `Assert` (`checked_binop_then_assert_simulation`).
* `LeanMiriSpec.Correspondence.WitLM1_3`: `LM-1.3` witnesses that run a checked
  `(u16, bool)` `AddWithOverflow` body to the same result in both machines,
  with and without overflow.
* `LeanMiriSpec.Correspondence.AllocLM1_4`: fresh stack allocations of
  `forceAllocation` (shape, and the scalar write/read round trip).
* `LeanMiriSpec.Correspondence.SimLM1_4`: `StorageLive`/`StorageDead` of any
  local, `PlaceMention`, destructive moves, and the representation coalescing
  theorem `forceAllocation_preserves_StateRel` (`LM-1.4`).
* `LeanMiriSpec.Correspondence.WitLM1_4`: non-vacuity witnesses for `LM-1.4`.
* `LeanMiriSpec.Correspondence.AllocLM2_1`: contiguous scalar byte-slice round
  trips and `ArraySliceRel` preservation (`nil`, `readScalar_get`,
  `writeScalar_snoc`, `writeScalar_set`, `writeScalarRepeatedly_spec`) for
  `LM-2.1`.
* `LeanMiriSpec.Correspondence.SimLM2_1`: `LM-2.1` correspondence for homogeneous
  arrays `[T; N]`, `Aggregate (.array _)`, `Rvalue.Repeat`, `Rvalue.Len`, and
  `Index`/`ConstantIndex` projections (`fromEnd = false` and `fromEnd = true`),
  including out-of-bounds and uninitialized/dead index UB equivalence
  (`step_stmt_lm2_1_simulation`), with `step_stmt_lm2_1_array_simulation`
  re-establishing `LiveAllocsNodup` and local immediacy so that array statements
  chain.
* `LeanMiriSpec.Correspondence.WitLM2_1`: non-vacuity witnesses for `LM-2.1`.
* `LeanMiriSpec.Correspondence.LayoutLM2_2`: byte-level `InitMaskWordRel`,
  arbitrary-offset `Allocation.readScalar`/`writeScalar` round-trip,
  `ValidStructLayout`, field-write preservation across disjoint scalar fields
  and uninitialized padding bytes, and unpadded vs. padded byte-counting
  dichotomy (`LM-2.2`).
* `LeanMiriSpec.Correspondence.ProjLM2_2`: nested `Field` projection chains,
  `StructMemPlaceRel` / `ImmediateStructRel`, `StateRelLM2_2`, base `StateRel`
  bridge theorems (`StateRel.toLM2_2`, `StateRelLM2_2.toStateRel_of_flat_imm`),
  and nested `Field` read simulation (`LM-2.2`).
* `LeanMiriSpec.Correspondence.SimLM2_2`: state-independent `LM-2.2` typing
  judgments and lockstep simulation for `Rvalue.Aggregate` (`Tuple` / single-variant
  `Adt`), nested `Field` scalar and immediate sub-struct reads/writes (`.Scalar`
  wrappers and `.ScalarPair` sub-structs), whole-value `Use` copies/moves across
  both immediate-ABI and `.Memory`-ABI aggregates (`annealStructMemCopyOp`,
  including self-move `_idx = move _idx` lockstep simulation and self-copy
  `_idx = copy _idx` `copyRangesOverlap` UB characterization),
  `StorageLive`/`StorageDead`, block-level composition (`step_stmts_lm2_2_simulation`),
  and `Goto`/`Unreachable`/`Return` terminators (including tuple- and
  struct-returning root functions via `step_terminator_return_struct_lm2_2_simulation`)
  under `StateRelLM2_2`.
* `LeanMiriSpec.Correspondence.WitLM2_2`: seventeen kernel-checked `LM-2.2`
  execution witnesses covering `AbiRepr.ScalarPair` (`forceAllocation` +
  `StorageDead` + memory-backed reassignment), unpadded and padded
  `AbiRepr.Memory`, nested `AbiRepr.Scalar` wrapper (`_3 = copy _1.1`,
  `_1.1 = move _2`, plus immediate `ScalarPair` + `Scalar` wrapper
  `_4 = copy _3.1`) and `ScalarPair` (`_3 = copy _2.1`, `_2.1 = move _4`)
  sub-struct reads/writes, whole-value `.Memory` struct move/copy
  (`_3 = move _2`, `_4 = copy _3`), self-move (`_1 = move _1`) vs. self-copy
  (`_1 = copy _1` `copyRangesOverlap` UB), dangling/read-only/move-then-use UB,
  2-level 3-field `.Memory` sub-struct construction/mutation/read,
  tuple/struct-returning root functions (`fn() -> PaddedOuter`), root `return`
  with live padded memory, and `> 64`-byte multi-block `InitMask` `#[repr(C)]`
  structs (`80` bytes across two 64-bit `InitMask` words).
* `LeanMiriSpec.Correspondence.EnumLM2_3`: `LM-2.3` multi-variant direct-tagged
  enum overlay (`annealStepHooksLM2_3`, proved conservatively extending
  `annealStepHooks` via `step_LM2_3_eq_of_bodyFree`), `ValidEnumLayout`
  (`Variants.Multiple` + `TagEncoding.Direct`), `EnumMemRel`,
  `UninitEnumMemRel`, `EnumLocalByteUninit`, `StateRelLM2_3`, `StepRelLM2_3`,
  and entry bridges (`StateRel.toLM2_3_empty`, `StateRel.toLM2_3`).
* `LeanMiriSpec.Correspondence.SimLM2_3`: `LM-2.3` correspondence for
  multi-variant enum `Rvalue.Aggregate`
  (`evalRvalue_aggregate_enum_simulation`), `StatementKind.SetDiscriminant`
  (`step_setDiscriminant_simulation` and the `.uninit` lockstep
  `step_setDiscriminant_uninit_simulation`, resolving `DIV-LM-ENUM-SET-DISCR-UNINIT`),
  `Rvalue.Discriminant` (`evalRvalue_discriminant_simulation`), `Downcast` +
  `Field` reads and writes (`evalProjection_downcast_field_simulation`,
  `step_downcast_field_write_simulation`, plus inactive-initialized and
  inactive/`.uninit` write boundaries), `Terminator.SwitchInt`
  (`enum_match_switchInt_simulation`), `StorageLive`/`StorageDead`, whole-enum
  `Copy`/`Move` (`step_enum_copy_move_simulation`,
  `step_enum_self_move_simulation`,
  `step_enum_self_copy_dead_or_uninit_simulation`, plus unconditional self-copy
  `copyRangesOverlap` and `enumUninitInd` copy/move boundaries), and `Goto` plus
  scalar and enum-returning root-frame `Return`
  (`step_return_scalar_lm2_3_simulation`, `step_return_enum_lm2_3_simulation`,
  and `step_return_enum_uninitInd_divergence`).
* `LeanMiriSpec.Correspondence.WitLM2_3`: 19 kernel-checked `LM-2.3`
  multi-variant `Lm23Enum` execution, lockstep-UB, divergence, and
  `BodyFreeOfLM2_3` witnesses exercising every `SimLM2_3` theorem and boundary.
* `LeanMiriSpec.Correspondence.UnionLM2_4`: the `LM-2.4` union and `Subslice`
  hooks (`annealStepHooksLM2_4`, a conservative extension of `annealStepHooks`),
  the union initialization masks of `I-11` (`unionPrefixMask`, certified against
  the vendored chunk copy by `unionPrefixMask_vendoredCopy`), and the union state
  relation `StateRelLM2_4`.
* `LeanMiriSpec.Correspondence.SimLM2_4`: `LM-2.4` correspondence for union
  aggregates, union field reads (including reads of uninitialized bytes),
  whole-union copies that preserve the initialization mask, and `Subslice`
  projections, with the boundaries of the agreeing fragment.
* `LeanMiriSpec.Correspondence.WitLM2_4`: non-vacuity witnesses for `LM-2.4`.
* `LeanMiriSpec.Correspondence.PtrLM3_1`: raw pointer and allocation-map invariants
  (`AllocMapRel`, `PtrRel`), pointer resolution (`annealResolvePtr`), bounds/alignment
  validation (`checkAndDerefPtr`), and `Miri.Interpreter.ptrOffsetInbounds` (`LM-3.1`).
* `LeanMiriSpec.Correspondence.SimLM3_1`: `LM-3.1` correspondence for `Rvalue.RawPtr`
  (`&raw const`/`&raw mut` on locals and `*ptr` deref reborrows across zero/nonzero
  offsets, null/scalar pointers, and `.disabled`/`.frozen` tags) with `forceAllocation`,
  `PlaceElem.Deref` (`*ptr`) reads, writes, `PlaceMention(*ptr)`, and UB,
  `StorageLive`/`StorageDead` on address-taken locals, `BinOp.Offset` (`inbounds` vs.
  `wrapping`, including zero-count offsets on live/dangling/scalar pointers across all
  exact-layout pointee strides and nonzero-offset scalar UB), relational raw-pointer
  comparisons (`Eq`..`Ge` across same-allocation, `< 64` KiB cross-local `Eq`/`Ne`, and
  low `< 2 ^ 32` integer-vs-live regimes including null `0` and `NonNull::dangling()`;
  the exact two-address-model result formulas `step_rawPtr_cmp_ptr_ptr_exact`,
  `step_rawPtr_cmp_scalar_ptr_exact`, and `step_rawPtr_cmp_ptr_scalar_exact`, with
  concrete cross-local ordering, `≥ 64` KiB page-wrapping offset, and `≥ 2 ^ 32`
  integer-threshold divergences),
  `UnOp.PtrMetadata` on thin raw pointers, `CastKind.PtrToPtr` (pointer and scalar
  operands, `.copy` and `.move`), fail-closed provenance exposure boundaries, and
  unified `WellTypedLM3_1StateStmt` / `WellTypedLM3_1StateTerminator` /
  `step_mir_lm3_1_state_simulation` across `Goto`, scalar and raw-pointer `Return`,
  `Unreachable`, `SwitchInt`, and `Assert`.
* `LeanMiriSpec.Correspondence.WitLM3_1`: standalone and composed multi-step real-step
  (`Miri.Interpreter.Step.step` / `step_mir_lm3_1_state_simulation`) witnesses for `LM-3.1`,
  covering `D1..D12` simulations and genuine address/hook boundaries.
* `LeanMiriSpec.Correspondence.RefLM3_2`: reference-aware relations
  (`LocalRelLM3_2`, `StateRelLM3_2`), the vendored validity visitor instantiated
  for Anneal (`annealValidityHooks`), the eager safe-reference dereference checks
  (`annealSafeRefDerefCheck`), and the validity correspondence theorems
  `validityVisitor_scalar_bool_simulation` and
  `validityVisitor_ref_dereferenceable_simulation` (`LM-3.2`).
* `LeanMiriSpec.Correspondence.SimLM3_2`: `LM-3.2` real-step correspondence for
  `Rvalue.Ref` (`&_t`, `&mut _t`, with `forceAllocation`), reborrowing through raw
  pointers and safe references (`&*_p`, `&*_r`), safe-reference deref reads, writes,
  and `PlaceMention(*_r)` boundaries, plus the parent-preserving `StateRelLM3_2Tree` /
  `StepRelLM3_2Tree` / `StepObsRelLM3_2Tree` simulation hierarchy
  (`WellTypedLM3_2TreeStateStmt`, `WellTypedLM3_2TreeStateTerminator`,
  `step_stmt_lm3_2_tree_state_simulation`, `step_terminator_lm3_2_tree_state_simulation`,
  `step_mir_lm3_2_tree_state_simulation`) and `D14` hook-free vs. `SimLM3_3` boundary
  characterizations.
* `LeanMiriSpec.Correspondence.WitLM3_2`: `LM-3.2` witnesses, including end-to-end
  runs of `ValidityVisitor.validatePlace`, composed multi-step `StateRelLM3_2Tree`
  hierarchies driven through `step_mir_lm3_2_tree_state_simulation` across `SwitchInt`,
  `Assert`, and safe-reference root `Return`, and `D14` boundary traces.
* `LeanMiriSpec.Correspondence.TreeBorrowsRel`: exact six-state bijection
  (`TreeBorrowsBijection`), per-node, `LocationState`, `BorrowTree`,
  `RetagPipeline`, `MachineMemoryHooks`, `NormalTreeState`, and
  `RangedNormalTreeState` correspondence (`performAccess_permission_simulation`,
  `nodeAccess_locationState_simulation`, `unsafeCell_permission_simulation`,
  `reservedFrz_conflicted_bijection`, `retag_pipeline_simulation`,
  `retagPointerValue_8byte_reference_simulation`,
  `borrowTree_deallocateBorrowRange_simulation`,
  `machineMemoryHooks_beforeMemoryRead_simulation`,
  `machineMemoryHooks_beforeMemoryWrite_simulation`,
  `machineMemoryHooks_beforeMemoryDeallocation_simulation`,
  `normalTree_relative_access_simulation`,
  `basedNormalTree_performAccess_parent_child_simulation`,
  `basedNormalTree_performAccess_three_level_chain_prot_simulation`,
  `basedNormalTree_performAccess_branching_children_prot_simulation`,
  `rangedNormalTree_performAccessRange_simulation`), and `TreeBorrowsRel`
  (`LM-3.3`, certifying `I-10` & `I-11`).
* `LeanMiriSpec.Correspondence.SimLM3_3`: end-to-end MIR step simulations of
  dereferencing reads/writes, parent-child hierarchies, `StatementKind.retag`
  (references, raw pointers, ZSTs, standard wrapper `Freeze` / ZST / uninhabited
  classification across `PhantomData`, `MaybeUninit`, `ManuallyDrop`,
  `UnsafeCell`, `SyncUnsafeCell`, `Cell`, and `RefCell`, and uninhabited vs.
  inhabited `!`-container pointees), `StorageDead`/`StorageLive` protector UB
  vs. unprotected local-borrow disable (`sim_lm3_3_storage_dead_and_live_protector_step`,
  with protected-`Cell` deallocation now in lockstep,
  `sim_lm3_3_storage_dead_protected_cell_simulation`),
  deref reborrows, and general 6-state `Miri.Interpreter.Step.step` +
  `TreeBorrowsRel` lockstep (`LM-3.3`).
* `LeanMiriSpec.Correspondence.WitLM3_3`: real-step safe and undefined-behavior
  witnesses `(a)..(o)` for reborrow hierarchies, protector conflicts and return
  release, protected `Unique` disables, `UnsafeCell` (`Cell` & `ReservedIM`) vs.
  `Freeze`, non-`fnEntry`/raw retags, ZST & uninhabited-reference retags,
  disjoint vs. overlapping sub-projections, protected `Cell` chains surviving
  under `.disabled` ancestors, wrapper ZST/`Freeze`/uninhabited cell
  retags, and `StorageDead` protected UB vs. unprotected local-borrow disable
  (`LM-3.3`).
* `LeanMiriSpec.Correspondence.CallLM4_1`: `LM-4.1` multi-frame call-stack
  correspondence (`FrameStackRel`, `CallerDestinationRel`, `CallerStackLinksRel`
  linking `returnTarget`, `isDiverging`, and `returnUnwind`,
  `MultiFrameAllocDisjoint`, `MultiFrameStateRel` / `CallStackStateRel`,
  `UnwindingStateRel`, `MiriUnwindSteps`, `TreeBorrowsStateRel`,
  `BorrowTrackerStackRel`), bidirectional depth-1 bridges
  (`StateRel.iff_multiFrameStateRel_depth1`,
  `TreeBorrowsStateRel.iff_multiFrameStateRel_depth1`), arbitrary-depth `CallId`
  protector lifecycle (`ActiveProtectorsValid`, `ActiveProtectorsValid.push_fresh_callId`,
  `ActiveProtectorsValid.of_releaseCallProtectors`, `releaseCallProtectors`,
  `popFrameBorrowTrackerAtDepth`, `BorrowTrackerStackRel.of_releaseCallProtectors`,
  the Stage-1 multi-frame unwinding grounding
  `unwindFromCallStack_running_releaseCallProtectors`,
  `borrowTree_releaseProtector_full_simulation`,
  `basedNormalTree_releaseProtector_chain3_and_branch3_simulation`, and
  `cex_end_of_call_foreign_unique_frozen_divergence`), indirect `FnPtr` ABI
  and layout-compatibility checks ((`annealRigidTyLayoutCompat`,
  `annealRigidTyListLayoutCompat`,
  `annealRigidTyLayoutCompat_of_rigidTyEq`,
  `annealRigidTyLayoutCompat_strictly_coarser_than_rigidTyEq`,
  `annealRigidTyLayoutCompat_canonical_cases`: trivial-ABI 1-ZSTs, thin and wide
  pointers, and same-width integers including `char` ↔ `u32`, following canonical
  `LayoutCompat.layoutCompat` on the non-ADT fragment),
  `annealFnPtrAbiCompatible`,
  `annealFnPtrAbiCompatible_of_fnEntryCompatibleWithCallSite`,
  `annealCalleeAbiCompatible`, `annealEvalNonConstCallLM4_1`), canonical
  `Miri.Interpreter.FunctionPointers.Registry` bridging (`annealFnPtrRegistry`,
  `annealFnPtrRegistry_singleton_find_eq`, and the general
  `annealFnPtrRegistry_find_eq` for every `UInt64`-ranged table), `ReifyFnPointer` coercion hooks
  (`annealReifyFnPointerAlloc`, which, like canonical `Cast.cast`, performs no
  Stage-1 reify-time signature/safety validation; `annealCastHooksLM4_1`; and
  `annealRvalueHooksLM4_1`, which differs from `annealRvalueHooks` only on
  `ReifyFnPointer` casts: `annealRvalueHooksLM4_1_eq_annealRvalueHooks_with_cast`,
  `annealRvalueHooksLM4_1_cast_eq_of_not_reifyFnPointer`), and
  `annealStepHooksLM4_1` / `annealStepHooksForState` / `StepRelMultiFrame`, plus the
  explicitly non-canonical, lang-item-free `annealStepHooksWithDirectUnwind`
  (failed `Assert` unwinds directly and `UnwindTerminate` aborts directly, instead
  of calling the `core::panicking` lang items as canonical `lean-miri` does).
* `LeanMiriSpec.Correspondence.SimLM4_1`: `LM-4.1` multi-frame terminator and
  `ReifyFnPointer` simulations (`step_terminator_unreachable_ub_simulation`,
  `step_terminator_drop_noop_simulation`,
  `step_terminator_drop_projected_simulation`,
  `step_terminator_drop_projected_init_no_glue_divergence`,
  `canonical_drop_no_glue_preserves_local_divergence`,
  `step_terminator_drop_canonical_no_glue_step_divergence`,
  `step_terminator_return_root_simulation`,
  `step_terminator_return_callee_simulation`,
  `step_terminator_unwindResume_callee_simulation`,
  `step_terminator_unwindResume_root_panic_vs_ub_divergence`,
  `unwindFromCallStack_miri_multiStep_simulation`,
  `step_terminator_unwindResume_multiFrame_simulation`,
  `step_terminator_unwindTerminate_abort_vs_unsupported`,
  `step_terminator_unwindTerminate_termination_abort_simulation`,
  `step_terminator_assert_local_simulation`,
  `step_terminator_assert_failed_directUnwind_simulation`,
  `step_terminator_call_diverging_panic_vs_unlinked`,
  `step_terminator_call_linked_panic_unwind_simulation`,
  `step_terminator_call_unreachable_unchecked_ub_simulation`,
  `step_terminator_call_simulation`,
  `step_terminator_call_diverging_simulation`,
  `step_terminator_call_fnDef_local_simulation`,
  `step_terminator_call_fnPtr_dangling_or_uninit_ub_simulation`,
  `step_stmt_assign_reifyFnPointer_to_indirectFnPtrMovePre_simulation`,
  `step_terminator_call_indirect_fnPtr_move_simulation`,
  `step_terminator_call_indirect_unsafe_to_safe_fnPtr_divergence`, and
  `step_terminator_call_indirect_layoutCompat_fnPtr_divergence`).
* `LeanMiriSpec.Correspondence.WitLM4_1`: kernel-checked `LM-4.1` witnesses
  `(a)..(r)` covering multi-frame call/return with `GlobalState.endCall`
  protector release, `.uninit` `_0` UB, unprojected & projected `Drop` (live vs.
  `.dead` UB on a realistic `ScalarPair` layout, projected-`.uninit` and
  unprojected canonical no-glue `Drop` divergences), `Unreachable` and
  `unreachable_unchecked` call UB, `BorrowTree.releaseProtector` (`ReservedFrz true`
  vs. `Disabled`), ZST `()` returns, `.indirect` caller destinations, `copy` +
  `move` call arguments, cross-frame `BorrowEntry` scoping divergence,
  diverging caller frame (`isDiverging = true`) return UB, 3-step diverging call
  execution, step-level end-of-call foreign-`Unique` protector-release divergence,
  `UnwindResume` cleanup catch / `.unreachable` unwind ABI UB / root `.panic` vs. UB,
  3-frame `k = 2` `.continue_` unwinding + `UnwindTerminate` + `Assert` + diverging
  panic calls, non-constant `FnDef` local + indirect `FnPtr` calls +
  `Safety` divergence, the nounwind-callee unwinding divergence (`(q)`:
  Stage-1 ignores `FnAbi.canUnwind`, canonical `Call.initStackFrame` does not),
  and 2-step `MultiFrameStateRel` → `ReifyFnPointer` → `IndirectFnPtrMovePre` →
  indirect `FnPtr` call → `MultiFrameStateRel` + ABI mismatch UB +
  `LayoutCompat` (`usize` vs. `u64`) divergence + `FunctionPointers.Registry`
  bridge + linked `"core::panicking::panic"` unwind & direct-unwind failed
  `Assert` / `UnwindTerminate` (`(r)`).
* `LeanMiriSpec.Correspondence.BitsLM4_2`: `BitVec.ofNat` bit-level lemmas for
  `ctpop`, `ctlz`, `cttz`, `bswap`, and `bitreverse`, plus `stage1_evalIntegerBitIntrinsic_eq`
  equating Stage-1 `evalCtpop`..`evalBitreverse` to `evalIntegerBitIntrinsic` (`LM-4.2`).
* `LeanMiriSpec.Correspondence.IntrinsicLM4_2`: `AnnealIntrinsic` catalog,
  function-item type encoding (`encodeTyId`, `decodeFnItemIntrinsic?`), and
  `annealStepHooks` intrinsic wiring (`LM-4.2`).
* `LeanMiriSpec.Correspondence.NumericLM4_2`: `ScalarRel` agreement for integer
  bit-manipulation intrinsics across all 12 integer widths (`LM-4.2`).
* `LeanMiriSpec.Correspondence.SaturatingLM4_2`: `ScalarRel` agreement for
  signed and unsigned `saturating_add` and `saturating_sub`, plus `stage1_evalSaturating_eq`
  equating Stage-1 `evalSaturatingAdd`/`evalSaturatingSub` to `evalSaturatingArith` (`LM-4.2`).
* `LeanMiriSpec.Correspondence.ExactDivLM4_2`: `ScalarRel` and UB equivalence
  for signed and unsigned `exact_div` (`LM-4.2`).
* `LeanMiriSpec.Correspondence.CallLM4_2`: `TerminatorKind.Call` intrinsic
  plumbing, Stage-1 `evalTerminator` reductions (`evalTerminator_stage1_bitcount_call`,
  `evalTerminator_stage1_saturating_call`, `evalTerminator_stage1_exactDiv_call`,
  `evalTerminator_stage1_wrappingAdd_call`), the Stage-1 external-call boundary for
  intrinsics Stage-1 does not evaluate inline
  (`evalTerminator_stage1_unclassified_call_extCall`,
  `stepMirFn_stage1_unmodeled_intrinsic_extCall`,
  `stepMirFn_stage1_std_offset_alias_extCall`), the `Stage1ExtraIntrinsic`
  classification and `step_call_nonAnnealIntrinsic_miri_unsupported` boundary, the
  **pre-Stage-1 reference model** `stepMirFnLM4_2` (not Stage-1 `Trusted`), and
  `StateRelLM3_1` return-place write lemmas (`LM-4.2`).
* `LeanMiriSpec.Correspondence.OffsetLM4_2`: real-step `StateRelLM3_1`
  simulation and provenance-free `.scalar` pointer divergence for `arith_offset`
  over Stage-1 `stepMirFn` (`call_intrinsic_arithOffset_stage1_simulation`,
  `call_intrinsic_arithOffset_stage1_scalar_ptr_divergence`) and, over the
  pre-Stage-1 reference model only, `call_intrinsic_offset_simulation` (`LM-4.2`).
* `LeanMiriSpec.Correspondence.WriteBytesLM4_2`: `write_bytes` simulation and
  Tree Borrows divergence over the pre-Stage-1 reference model only (Stage-1
  executes `write_bytes` with its own, more restrictive `evalWriteBytesCall`)
  (`LM-4.2`).
* `LeanMiriSpec.Correspondence.CopyLM4_2`: `NonDivergingIntrinsic.CopyNonOverlapping`
  Stage-1 bridge (`stepMirFn_copyNonOverlapping_stage1_eq_lm4_2`,
  `stepMirFn_copyNonOverlapping_stage1_eq_lm4_2_of_live_targets` over arbitrary
  64-bit `LayoutTable`s, and `…_emptyLayout` deriving `resolveCopyElemLayout`
  and `hzero_align` purely semantically), Stage-1 lockstep simulation
  (`step_intrinsic_copyNonOverlapping_stage1_simulation_explicit`,
  `…_of_live_targets`, `…_of_live_targets_emptyLayout`,
  `step_intrinsic_copyNonOverlapping_stage1_simulation`,
  `step_intrinsic_copyNonOverlapping_stage1_simulation_same_allocMap`), Stage-1
  distinct-local full-byte multi-element `evalCopySubplaceMulti` / `copyBytesSubplace`
  evaluation (`evalCopyNonOverlappingPermOk_stage1_distinct_int_scalar_eq`,
  `stepMirFn_copyNonOverlapping_stage1_distinct_int_scalar_eq`,
  `stepMirFnLM4_2_copyNonOverlapping_full_bytes_distinct_int_scalar_eq`,
  `stepMirFn_copyNonOverlapping_stage1_full_bytes_distinct_int_eq_lm4_2`,
  `copyStage1FullBytesNextAllocMap`,
  `step_intrinsic_copyNonOverlapping_stage1_full_bytes_distinct_int_simulation`), Stage-1
  uninitialized-source and Tree Borrows divergences
  (`step_intrinsic_copyNonOverlapping_stage1_uninit_src_divergence`,
  `step_intrinsic_copyNonOverlapping_stage1_perm_divergence`), Stage-1
  provenance preservation across `evalCopySingleDirect` and the byte codec
  (`stepMirFn_copyNonOverlapping_rawPtr_preserves_provenance`,
  `encodeUntypedValueToBytes_ptr_decode_roundtrip`) plus the `TyId 80` boundary
  (`step_intrinsic_copyNonOverlapping_rawPtr_miri_unsupported`: `encodeRawPtrTyId`
  collapses pointer-to-pointer types to `TyId 80` and `StackScalarAllocShape` is
  scalar-only), and reference-model multi-byte range simulations (`LM-4.2`).
* `LeanMiriSpec.Correspondence.SimLM4_2`: unified `LM-4.2` simulation theorems,
  over Stage-1 `stepMirFn` for `Assume`, `CopyNonOverlapping` (single-element /
  aligned zero-count fragment), `exact_div`, `arith_offset`, integer
  bit-manipulation / saturating intrinsics, and the `rotate_left` / `rotate_right`
  boundary, and over the pre-Stage-1 reference model for multi-element / sub-range
  `CopyNonOverlapping`, `write_bytes`, and the non-canonical offset aliases
  (`core::intrinsics::wrapping_offset` and `std::intrinsics::*`, which
  `rustc-capture` never emits and Stage-1 routes to `MirStepNode.extCall`).
* `LeanMiriSpec.Correspondence.WitLM4_2`: concrete Stage-1 lockstep (including
  zero-count `copy_nonoverlapping` UB agreement on a misaligned pointer,
  positive zero-count lockstep through aligned dangling and aligned null
  pointers, non-zero-count null UB agreement,
  distinct-local out-of-bounds UB via `copyAccessFitsAlloc?` and full-byte
  multi-element `copyBytesSubplace`), Stage-1 boundary (`extCall`,
  `Stage1ExtraIntrinsic`, multi-byte partial scalar `copy_nonoverlapping`
  `MirStepNode.unsupported`, and 5-step lockstep `TyId 80` pointer-valued
  `copy_nonoverlapping` on initialized pointer operands), and Stage-1 divergence
  witnesses for `LM-4.2` (Stage-1 `Trusted` rejects same-tag disjoint copies, stores ill-sized values
  on cross-type copies, clobbers the whole destination on `count = 1` cross-width
  copies in 5-step lockstep, and rejects provenance-free `.scalar`
  pointers in `arith_offset`).
* `LeanMiriSpec.Correspondence.Safety`: whole-program `Miri.OperationalSafety.System`
  semantics of `lean-miri`'s `RunLoop` (`miriSystem`), the step-closed simulation
  engine (`StepClosedSim`) with `step_universal_simulation`,
  `runLoop_universal_simulation`, `treeSafe_iff_miriSafe`,
  `reachesUB_iff_miriReachesUB`, and `partialCorrect_iff_annealPostcondition`
  over Stage-1 `mirTree`, the unconditional closed fragment `InSafeScalarFragment`,
  bridges from the `LM-1` … `LM-4.2` step relations (including `StepRelUnionReturnLM2_4` /
  `stepClosedSim_of_stepRelLM2_4_unionReturn`, `StepObsRelLM3_2` / `StepObsRelLM3_2Tree`,
  `treeBorrowsStateRel_entry`, and `MiriUnwindSteps.toMiriPath_ok` /
  `MiriUnwindSteps.toMiriOutcome_error`), and the Stage-1 correspondence scope and
  divergence ledger (`LM-4.3`).
* `LeanMiriSpec.Correspondence.MiriDiffWitnesses`: kernel-checked whole-program
  safe, partial-correctness, undefined-behavior, infinite-run, and divergence
  witnesses (each witness of the `Safety` divergence ledger runs from program entry)
  across scalars, aggregates, unions (`w2_union_return`,
  `w2_union_overlay_type_punning_returns`), raw pointers (from-entry Stage-1
  `BinOp.Offset` stride `w3_ptr_offset_stride_read_returns`, RFC 2582 null
  place-to-pointer `w3_rawPtr_deref_null_reborrow_returns`, narrowing type-pun
  `w3_deref_type_pun_returns`, storage revive `w3_storage_revive_stale_deref_ub`,
  and null / out-of-bounds / misaligned / negative-offset / invalid-`bool` deref UB),
  references and Tree Borrows (`w4_reborrow_dangling_safeRef_ub`,
  `w4_invalid_bool_ref_read_ub`, `w4_storage_dead_protected_ub`,
  `w4_disabled_read_divergence`), multi-frame calls, unwinding, and indirect `FnPtr`
  calls (`w5_call_return`, `w5_unwind_cleanup_returns`, `w5_unwind_unreachable_ub`,
  `w5_unwind_root_panic_vs_ub_divergence`, `w5_indirect_fnPtr_call_returns`,
  `w5_panic_explicit_macro_extCall_boundary`), and
  intrinsics (`w6_copy_nonoverlapping_full_bytes_returns`,
  `w6_copy_nonoverlapping_rawPtr_tyId80_boundary`, the inline `write_bytes`
  agreements `w6_write_bytes_inline_lockstep`, `w6_write_bytes_read_returns`, and
  `w6_write_bytes_oob_ub`, and the Stage-1 external-call boundary of `rotate_left`,
  `w6_rotate_left_extCall_boundary`) (`LM-4.3`).
* `LeanMiriSpec.Correspondence.WideSliceDstLM`: wide-slice DST correspondence
  (`*const [T]`, `*mut [T]`, `&[T]`, `&mut [T]`, `*const str`, `*mut str`, `&str`,
  `&mut str` over fail-closed exact-layout `encodeSliceElemTyId?` elements),
  conservative hook overlays (`annealDynamicLayoutHooksWideSlice`,
  `annealPlaceProjectionHooksWideSlice`, `annealScalarOpsHooksWideSlice`,
  `annealCastHooksWideSlice`, `annealAggregateHooksWideSlice`,
  `annealIntrinsicHooksWideSlice`, `annealCallHooksWideSlice`,
  `annealStepHooksWideSlice`), lockstep simulation for `AggregateKind.RawPtr`,
  `UnaryOp.PtrMetadata` on raw wide pointers (`isWideRawPtrTyId`) and valid safe
  wide references, `CastKind.PtrToPtr` (wide-to-thin, wide-to-wide, and
  `to_raw_parts` → `from_raw_parts` round-trip), `PlaceElem.Deref` +
  `Index`/`ConstantIndex`/`Subslice` (`fromEnd = false`/`true`), `&*p` / `&mut *p`
  / `&raw const (*p)` / `&raw mut (*p)` reborrows and safe wide-reference validity,
  `Rvalue.len (*p)`, `core::intrinsics::{size_of_val, align_of_val}` (with exact
  `isize::MAX = 2^63 - 1` `InvalidMeta(SliceTooBig)` UB boundary), whole-step
  `Step.step` witnesses, and all 7 kernel-checked `Miri`/Anneal semantic
  divergences (`DIV-STAGE1-SCALAR-ADDR-WIDE-SLICE-SIZE-ALIGN`,
  `DIV-LM-PTR-METADATA-INVALID-SAFE-REF`, `DIV-LM-SHARED-REBORROW-FRESH-TAG`,
  `DIV-LM-PLACE-LEN-BORROW-BOUNDS`, `DIV-LM-RAW-SLICE-PARTIAL-OOB-LEN-INDEX`,
  `DIV-LM-ZERO-BYTE-DANGLING-REBORROW`, and
  `DIV-LM-CONSTANT-INDEX-NAT-SUB-SATURATION`).
* `LeanMiriSpec.UnwindSetDiscrAndFnPtrLM`: conservative step-hook overlay
  (`annealStepHooksUnwindFnPtrClosure`, `step_overlay_eq_base_of_free`),
  two-sided `stepMirFn` vs. `Miri.Interpreter.Step.step` simulations, and
  execution/UB/divergence witnesses for `SetDiscriminant`, `unwindResume`,
  `unwindTerminate`, `coverage`, `backwardIncompatibleDropHint`, `fnPtrToPtr`,
  `subtype` (scalars, thin/wide pointers, `dyn Trait`, range newtypes), all 5
  non-`Unsize` `pointerCoercion`s (`ReifyFnPointer`, `ClosureFnPointer`,
  `UnsafeFnPointer`, `MutToConstPointer`, `ArrayToPointer`),
  `unwrapUnsafeBinder`, and `AggregateKind.closure`; the Trusted strict checks
  the overlay does not enforce, and both sides' binder-read validity verdicts,
  are pinned by `w_ep2_strictCheck_and_validity`.
* `LeanMiriSpec.FloatArithLM`: IEEE-754 floating-point arithmetic (`add`, `sub`,
  `mul`, `div`, `rem`), bitwise negation (`neg`, preserving sNaN/qNaN payloads),
  comparisons (`eq`, `ne`, `lt`, `le`, `gt`, `ge`), ordered `nanChoices`
  correspondence (`f32`/`f64`, deterministic and nondeterministic modes, with
  both authorities passing the original un-negated rhs for `.sub`),
  `FloatOps.{unary, binary}` soundness and index-exact completeness
  (`floatOps_binary_arith_pure_index_exact`), the nonempty-valid default binary
  selector `annealChooseBinaryNaN` (contrasting with `annealChooseQuietedNaN`,
  which fails on 2-element `∞ - ∞` lists), conservative step-hook overlay
  (`annealStepHooksFloatArith`), real `Miri.Interpreter.Step.step` vs.
  `stepMirFn` / `EvalRvalueFloatRel` simulations (immediate and indirect locals;
  deterministic `copy/copy`, `const/const`, mixed `copy/const` & `const/copy`,
  and `move/copy` arithmetic; nondeterministic `copy/copy` AND `const/const`
  soundness + index-exact completeness plus index-exact mixed `const/copy` &
  `copy/const`; exact-message uninit unary & binary UB lockstep; and
  exact-message `f16`/`f128` + invalid-`BinOp` fail-closed boundaries),
  `Ptr2IntTransmutePolicy` (`ucg#630` CTFE rejection vs. `reference#1752`
  runtime provenance-stripping, provenance-free `{to,from}_bits` agreement,
  explicit raw-pointer `usize -> *const T` / `*const T -> *const U` acceptance
  vs. no-forgery `usize -> &T` / `usize -> fn()` and uninit UB under both
  policies via `miriTransmuteScalarCheck`), and concrete witnesses
  `w1_lm_finite_subnormal_overflow` .. `w12_lm_copy_const_nondet_sub_and_order_flip`
  (including the `%` dividend sign on exactly-zero remainders, all five
  IEEE-754 indeterminate forms, real `binary64` `Step.step`, and the mixed
  `const/copy` vs. `copy/const` `.sub` candidate order; 71 public theorems, all
  pinned by `axiomAudit_floatArithLM` and `#assert_float_arith_lm_standard_axioms`).
* `LeanMiriSpec.ClosureFnPtrLM`: Episode 2 dual-authority correspondence for
  non-capturing closure function pointers between the real `stepMirFn` and the
  unmodified vendored `Step.step` / `Cast.cast` / `Call.evalCallTerminator`:
  frame-directed closure-aware `CastHooks` / `CallHooks` (`resolve_closure` to
  the body item for `FnOnce` and to `ClosureOnceShim` for `Fn` / `FnMut`, the
  vendored `nonCapturingClosure`), universal vendored `nonCapturingClosure`,
  `Cast.cast` (`ClosureFnPointer`, `UnsafeFnPointer`, `FnPtrToPtr` pointer
  identity), `Call.passArgument`, and `Call.initStackFrame` laws (all
  instantiated on concrete states), the full-stack stuttering simulation
  `CfStutterSim` with exact receiver-mode `_1` checking (`cfClosureEnvRel`) and
  a universally sound certificate checker (`cfStutterCheck_sound`,
  `cfStutterSim_zero_lockstep`), kernel-checked `FnOnce` lockstep and
  `Fn` / `FnMut` stuttering simulations across `ClosureOnceShim` (including full
  reproducer parity `159` and `9147 : u32`, panic unwinding across
  `ClosureOnceShim` + cleanup blocks, and Episode 1's `w_c8` end-to-end
  closure), kernel-checked fail-closed negatives, boundaries, and the
  non-closure-specific thin-pointer / `usize`-vs-`u64` false-positive UB
  divergence witnesses, the correspondence-gap postmortem, and
  `#assert_closure_fn_ptr_lm_audit`.
* `LeanMiriSpec.PtrByteCoherenceLM`: Episode 2 dual-authority correspondence for
  pointer-byte fragment coherence (`UCG#558` / `rust#148259`) against the unmodified
  vendored `Miri.Memory.ProvenanceMap` (`fromParts`, `readPtr`, `inspectFragments`):
  byte-vector injectivity of `normPtrByteOffset`, universal `Trusted` ↔ vendored `readPtr`
  correspondence for 4- and 8-byte fragment streams in runtime and CTFE modes, three-way
  witnesses for every named attack, `Kani#5205` via vendored `Validity.checkPrimitive`,
  `V2026_06_01 ↔ V2026_08_01` parity, the correspondence-gap postmortem, and
  `#assert_ptr_byte_coherence_lm_audit`.
* `LeanMiriSpec.UnalignedVolatileLM`: Episode 2 dual-authority correspondence for
  volatile and unaligned raw-pointer intrinsics and helpers against the unmodified
  vendored `lean-miri` authority (`Miri.Interpreter.Intrinsics`,
  `Miri.Interpreter.IntegerOps`, `Miri.Memory.Allocation`, `Miri.Memory.ProvenanceMap`,
  `Miri.Memory.Validity`, `Miri.ABI.WrappingRange`, and `Miri.TreeBorrows.Permission`)
  in lockstep for `V2026_06_01` and `V2026_08_01`, including direct vendor-surface
  characterization, 64-bit & 32-bit `isize::MAX` overflow biconditionals, read-only
  and mutable global allocation laws, invalid niche/tag & uninhabited-type laws,
  Tree Borrows and overlap-safe `Allocation.copy` vs `copyRangesOverlap` witnesses,
  the mandatory correspondence-gap postmortem (`mir-correspondence-postmortem.md`)
  with theorem-backed postmortem witnesses, and `#assert_unaligned_volatile_lm_audit`.
* `LeanMiriSpec.Audit`: statement pins and axiom audit (`#assert_standard_axioms`
  plus exhaustive environment-wide verification across `LeanMiriSpec.*` and
  `Miri.*`).
-/
