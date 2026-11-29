/-
Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms.
-/

import Lean
import Miri.ABI.Size
import Miri.ABI.Align
import Miri.ABI.WrappingRange
import Miri.Memory.Allocation
import Miri.Memory.ProvenanceMap
import Miri.Memory.Identity
import Miri.Memory.CtfeProvenance
import Miri.Memory.Validity
import Miri.Interpreter.IntegerOps
import Miri.Interpreter.Discriminant
import Miri.Interpreter.Intrinsics
import Miri.TreeBorrows.Permissions
import LeanMiriSpec.PtrByteCoherenceLM
import LeanMiriSpec.Correspondence.TreeBorrowsRel
import LeanMiriSpec.Correspondence.RefLM3_2
import LeanMiriSpec.Correspondence.AllocLM2_1
import LeanMiriSpec.Correspondence.CopyLM4_2
import Trusted.Rustc.V2026_06_01.MirSemantics.Places
import Trusted.Rustc.V2026_06_01.MirSemantics.Statements
import Trusted.Rustc.V2026_06_01.MirSemantics.Terminators
import Trusted.Rustc.V2026_08_01.MirSemantics.Places
import Trusted.Rustc.V2026_08_01.MirSemantics.Statements
import Trusted.Rustc.V2026_08_01.MirSemantics.Terminators

/-!
# Episode 2 Dual-Authority Correspondence (`LeanMiriSpec` Authority):
# Volatile & Unaligned Raw-Pointer Operations over Unmodified Vendored `lean-miri`
# (`V2026_06_01` and `V2026_08_01`)

Direct correspondence and step-level simulation between Episode 1's hardened raw-pointer / volatile
MIR semantics in `Trusted.Rustc.V2026_{06,08}_01.MirSemantics` (`evalTerminator`,
`evalRawPtrLoadCall`, `evalRawPtrStoreCall`, `evalVolatileCopyCall`, `evalVolatileSetMemoryCall`,
`evalUnlinkedPtrAccessCall?`, `validateMultiVariantTagBytes`, `wrappingRangeContains`,
`checkKnownAllocAlign`, `readRawPtrEndpointBytes`, `writeRawPtrEndpointBytes`,
`writeRawPtrIntrinsicReturn`) and the **unmodified vendored** `lean-miri` authority
(`Miri.Interpreter.Intrinsics`, `Miri.Interpreter.Discriminant`, `Miri.Interpreter.IntegerOps`,
`Miri.Memory.Allocation`, `Miri.Memory.ProvenanceMap`, `Miri.Memory.Validity`,
`Miri.ABI.WrappingRange`, `Miri.ABI.Size.isAligned`, and `Miri.TreeBorrows.Permissions` bridged
through `LeanMiriSpec.Correspondence.TreeBorrowsRel`).
No vendored `lean-miri/vendor/` file is modified or copied.

## Strict Import Isolation
This module imports ONLY `Lean`, `Miri.*`, `LeanMiriSpec.{PtrByteCoherenceLM,
Correspondence.{TreeBorrowsRel, RefLM3_2, AllocLM2_1, CopyLM4_2}}`, and
`Trusted.Rustc.V2026_{06,08}_01.MirSemantics.{Places, Statements, Terminators}`.
It imports ZERO `MiniRustSpec.*` and ZERO `Anneal.*` modules (mechanically enforced by both
`#assert_unaligned_volatile_lm_audit` here and `#assert_unaligned_volatile_lm_import_isolation`
in `LeanMiriSpec/Audit.lean`).

## Vendored `Miri.Interpreter.Intrinsics.eval` Surface & Concrete `Allocation` Hooks
In unmodified `lean-miri/vendor/Miri/Interpreter/Intrinsics.lean`:
- `"volatile_load"`, `"volatile_store"`, `"volatile_set_memory"`, `"copy"`, and `"write_bytes"`
  are matched directly in `Intrinsics.eval` (and `.CopyNonOverlapping` in `evalNondiverging`),
  delegating to `derefPointer`, `copyOp`, `copyWith`, and `writeBytes`.
- Part 0 constructs two concrete `Allocation`-backed hook instances:
  * `volatileGlobalIntrinsicHooks` (`IntrinsicHooks AnnealProv VolatileGlobalState Unit
    VolatileGlobalPlace`) whose leaves execute directly against unmodified
    `Miri.Memory.Allocation.{readScalar, writeScalar, writeRepeatedByte, copy}` and
    `Miri.ABI.Size.isAligned`, and
  * `unalignedCopyHooks` (`MemoryIntrinsicHooks AnnealProv UnalignedCopyState Unit`) over a
    distinct global + stack-scratch allocation pair `(alloc, tmp)` modeling `core::ptr::read_unaligned`
    and `core::ptr::write_unaligned`'s `u8` `copy_nonoverlapping` (`sameAllocation := false`,
    `nonoverlapping := true`, alignment `1`).
  Parts 1–2 establish an explicit byte-, init-mask-, and `AllocId`-constrained relation
  `RelGlobalAlloc` (`aid.value.toNat = ga.allocId`) tying `Trusted`'s `CapturedAllocation` to
  Miri's `Allocation` across universal step-simulation theorems (`sim_volatile_load_intrinsics_eval`,
  `sim_volatile_store_intrinsics_eval`, `sim_volatile_set_memory_intrinsics_eval`,
  `sim_volatile_set_memory_isize_overflow_32`, `sim_volatile_copy_copyWith`,
  `sim_unaligned_load_copyWith`, `sim_unaligned_store_copyWith`), `evalUnlinkedPtrAccessCall?_dispatch`,
  and `RelBorrowNode`-linked `rawPtr_tb_access_ub_correspondence` in BOTH `V2026_06_01` and
  `V2026_08_01`.
- **Two distinct categories of unmatched names (`DIV-LM-VENDOR-UNMATCHED-NAMES`)**:
  1. `"unaligned_volatile_load"`, `"unaligned_volatile_store"`, `"volatile_copy_memory"`, and
     `"volatile_copy_nonoverlapping_memory"` are body-less `#[rustc_intrinsic]` declarations with
     NO arm in vendored `Miri.Interpreter.Intrinsics.eval` (which returns `.ok false` with no MIR
     body to fall back to): **Miri unsupported; Trusted extends**. Their underlying memory effects
     are related directly to unmodified `Intrinsics.copyWith` and `Allocation.{readScalar, copy}`.
  2. `core::ptr::{read,write}_{unaligned,volatile}` are ordinary Rust library functions, NOT
     standalone intrinsics — Miri executes their Rust library MIR bodies, which lower to `u8`
     `Intrinsics.copyWith ... nonoverlapping:=true` + `tmp.assume_init()` (`read_unaligned` /
     `write_unaligned`) and `Intrinsics.eval ... "volatile_load"` / `"volatile_store"`
     (`read_volatile` / `write_volatile`). On the Trusted side, `evalUnlinkedPtrAccessCall?_dispatch`
     dispatches all four to `evalRawPtr{Load,Store}Call`, bridged universally via
     `sim_unaligned_{load,store}_copyWith` (for `requiresAlign = false`, arbitrary alignment &
     odd offsets) and `sim_volatile_{load,store}_intrinsics_eval` (for `requiresAlign = true`).
- **Argument-order note (`DIV-LM-COPY-ARG-ORDER`)**: Miri's `"copy"` and `copyWith` take
  `(source, dest, count)` matching `core::intrinsics::copy`, whereas Rust's
  `volatile_copy_memory` / `volatile_copy_nonoverlapping_memory` take `(dst, src, count)`
  (Rust 1.98 `library/core/src/intrinsics/mod.rs:969-985`), which `sim_volatile_copy_copyWith`
  bridges universally and `w_volatile_copy_overlap_and_nonoverlapping_ub` witnesses end-to-end.

## Scoped & Classified Divergences (all witnessed below)
- `DIV-LM-VENDOR-UNMATCHED-NAMES`: Vendored `Miri.Interpreter.Intrinsics.eval` matches
  `"volatile_load"`, `"volatile_store"`, `"volatile_set_memory"`, `"copy"`, and `"write_bytes"`,
  and returns `.ok false` for `"unaligned_volatile_load"`, `"unaligned_volatile_store"`,
  `"volatile_copy_memory"`, and `"volatile_copy_nonoverlapping_memory"` (**Miri unsupported;
  Trusted extends**) as well as the 4 library helpers `core::ptr::{read,write}_{unaligned,volatile}`
  (whose library MIR lowers to `.CopyNonOverlapping` / `"volatile_load"` / `"volatile_store"`).
- `DIV-LM-VOLATILE-SET-ALIGN`: Vendored `Intrinsics.writeBytes` (`Intrinsics.lean:163-172`,
  matching `write_bytes_intrinsic` in `rustc_const_eval`) computes `computeSizeInBytes` and calls
  `h.writeBytes` without calling `h.checkAlign` on `layout.layout.align.abi` at ANY count
  (`count = 0` OR `count > 0`), whereas Trusted `evalVolatileSetMemoryCall` enforces
  `align_of::<T>()` at every count (matching Rust 1.98 `core::ptr::write_bytes` documentation).
  Witnessed for BOTH `count = 0` AND `count = 1` misaligned `volatile_set_memory::<u32>` in
  `w_divergences` (Trusted `.fail .ub` vs Miri `.ok true`). By contrast, unmodified
  `Intrinsics.copyWith` DOES call `h.checkAlign` on both `source` and `dest` even when `count = 0`
  (`Intrinsics.lean:155-156`, proven in `miri_copyWith_zero_count_misaligned_and_null_ub` and
  `sim_volatile_copy_copyWith`).
- `DIV-LM-VOLATILE-SET-ZERO-NULL`: On zero-count `volatile_set_memory::<T>(null, val, 0)`,
  Trusted `evalVolatileSetMemoryCall` (`Terminators.lean:8126-8127`) rejects null `dst` with
  `.fail .ub`, whereas Miri `write_bytes` treats size-0 writes as a no-op (`.ok true`) even on
  null (`WriteBytesLM4_2.lean:39-41`; Trusted is stricter / false-UB on zero-count null). On
  non-zero `count > 0` with null `dst`, BOTH Trusted and Miri fault UB (witnessed in
  `w_volatile_set_and_isize_overflow_ub` and `w_divergences`).
- `DIV-LM-VOLATILE-MMIO`: `Trusted` implements a two-regime provenance model where volatile
  operations on non-null aligned provenance-free integer addresses (`size > 0`) fail closed
  `MirStepNode.unsupported` (MMIO), while non-volatile provenance-free accesses without exposed
  provenance fault `.fail .ub`. Vendored `Miri.Memory` models Rust allocations and has no
  MMIO external-hardware regime.
- `DIV-LM-GLOBAL-DEREF-RETURN`: `Trusted` `writeRawPtrIntrinsicReturn` fails closed
  `MirStepNode.unsupported` on `.deref` return destinations targeting live `static mut` globals
  (and zero-sized immutable `static` globals), while faulting `.fail .ub` on non-zero-sized
  immutable `static` `.deref` return destinations.
- `DIV-LM-PAYLOAD-MULTI-VARIANT`: On `VariantsShape.multiple` enums with payloaded variants
  (e.g. `Option<bool>`), both `Trusted` and Miri reject invalid tag/niche bytes (`3u8`) with UB;
  on range-valid tags (`0u8`/`1u8`/`2u8`), `Trusted` fails closed `.unsupported` pending
  per-variant payload `TypeLayout` schema.
- `DIV-LM-V08-FIELDLESS-DECODE`: `V2026_08_01.Layout.TypeLayout` omits `variantDiscriminants`,
  so `V08` fails closed `.unsupported` on sparse fieldless tags (e.g. gap `1u8` in `{0, 2}`) and
  fieldless byte decoding, whereas `V06` and Miri `Discriminant.readDiscriminant` validate sparse
  discriminants and decode valid tags.

## Correspondence-Gap Postmortem (`mir-correspondence-postmortem.md`)

This postmortem answers the three mandatory questions for why prior `LeanMiriSpec` did not catch
the soundness bugs in `43cd02b0` (P0-1, P0-2, Wave 2 P1-1..P1-4), Episode 1's adversarial rounds
(B1–B4), and Episode 2 B1's P0-TCB empty-discriminant-table defect:

1. **Why did prior `LeanMiriSpec` not catch `43cd02b0`'s P0-1/P0-2/Wave 2 P1s, Episode 1's
   B1–B4 findings, and Episode 2 B1's P0-TCB defect?**
   - *Unbridged intrinsic family*: Prior `LeanMiriSpec` (`IntrinsicLM4_2`, `CopyLM4_2`,
     `WriteBytesLM4_2`, `SimLM4_2`) covered only `Assume`, `CopyNonOverlapping`, `exact_div`,
     `arith_offset`, integer bit-manipulation / saturating intrinsics, and a pre-Stage-1 reference
     model for `write_bytes`. None of the 7 `core::intrinsics::*volatile*` intrinsics or the 4
     unlinked `core::ptr::{read,write}_{unaligned,volatile}` helpers were bridged to Stage-1
     `Trusted` `evalTerminator`. Moreover, `annealIntrinsicHooks` (`Translate.lean:3296-3299`) left
     `copyOp`, `placeToOp`, and `derefPointer` as `annealUnsupportedLeaf`, and unmodified vendored
     `Intrinsics.lean` matches `"volatile_load"`, `"volatile_store"`, `"volatile_set_memory"`,
     `"copy"`, and `"write_bytes"`, while leaving `"unaligned_volatile_load"`,
     `"unaligned_volatile_store"`, `"volatile_copy_memory"`, and
     `"volatile_copy_nonoverlapping_memory"` unmatched (`pm_vendor_intrinsics_unmatched_arms`).
   - *Episode 1 B1 (multi-variant codecs, live `static mut`, zero-count & `isize::MAX`)*: Prior
     enum correspondence (`EnumLM2_3` / `SimLM2_3`) assumed direct-tagged aggregates built via
     `Rvalue.Aggregate`, and `RefLM3_2` validated `decodeValueFromBytes` only under `hv_fieldless`
     with dense `FieldsShape.arbitrary` layouts. Prior global-memory proofs (`PtrByteCoherenceLM`)
     only tested read-only `evalGlobalDerefRead` on `body.globals` relocations; no theorem wrote
     a live `static mut` global and reloaded it through `s.memory.globals` or tested immutable
     `static` write UB against `Miri.Memory.Allocation.{writeScalar, writeRepeatedByte}`. No
     theorem bridged 32-bit `isize::MAX` (`scalarModulus (layoutPointerBytes wLayouts32) / 2 - 1`)
     or zero-count misaligned pointer UB to `IntegerOps.computeSizeInBytes` / `Intrinsics.copyWith`.
   - *Episode 1 B2 (enum encoding, bare-scalar wrapper bypass, null-masking vs uninhabited)*:
     Prior `LeanMiriSpec` had no byte-codec test for fieldless enum encoding (`encodeFieldlessEnumValue`),
     no raw-pointer load/store witness through a bare-scalar wrapper over a `VariantsShape.multiple`
     enum, and no uninhabited-type (`!`) raw-pointer load/store correspondence proving that
     uninhabited UB (`Validity.checkPrimitive .never`) fires regardless of nullness.
   - *Episode 1 B3 (`MaybeUninit` / union false-UB and union byte-erasure)*: Prior `LeanMiriSpec`
     `CopyLM4_2` / `WriteBytesLM4_2` operated on `StackScalarAllocShape` (all-initialized primitive
     scalars) and explicitly noted that `LocalSlot` lacked per-byte uninit tracking; no witness
     tested raw-pointer loads of partially initialized `MaybeUninit<u32>` (`[0x42, U, U, U]`)
     against `Allocation.writeUninit` / `InitMask` to guard against false UB or byte erasure.
   - *Episode 1 B4 (`tyMayContainUnion` / `layoutMayContainUnion` & unaligned `PtrByteFrag`)*:
     No `LeanMiriSpec` proof exercised recursive union detection during raw-pointer roundtrip
     re-encoding or checked `PtrByteFrag` preservation across unaligned raw-pointer writes/reads
     and volatile copies/sets.
   - *Episode 2 B1 P0-TCB (`emptyDiscriminantTableDense` & `RefLM3_2` identity-map blind spot)*:
     `trusted/rustc-capture/src/lean_emit.rs` never emits `TypeLayout.variantDiscriminants` (so it
     defaults to `[]` in every real capture), and prior V06 `resolveEnumVariantIdxByTag [] tag`
     fell back to an identity map (`some tag`) — silently accepting sparse gap tag `1` as variant
     `1` and falsely rejecting tag `2` on `enum Sparse { A = 0, B = 2 }` (valid range `[0, 2]`).
     **Crucially, `LeanMiriSpec/Correspondence/RefLM3_2.lean:1174-1185` (`annealValidityHooks`)
     STILL has this identity-map hook** (`discriminantValue := variant` and
     `variantForDiscriminant := if discrBits.toNat < variantShapes.length then pure (some discrBits.toNat)
     else pure none` — it never consults `TypeLayout.variantDiscriminants`, so it is sound ONLY when
     the enum's *actual* discriminants are dense `0..k-1`; even a populated sparse `[0, 2]` table is
     mis-validated!).
     `sparseDiscriminantHooks` in this file is standalone (not wired into `RefLM3_2`/`Translate`),
     and hand-written fixtures in `wLayouts` still manually populate `variantDiscriminants`.
     The TCB fix in V06 (`emptyDiscriminantTableDense`, requiring `vr = [0, n-1]` when
     `variantDiscriminants = []` and failing closed otherwise) and the remaining `RefLM3_2` blind
     spot are witnessed on the **SAME** sparse `[0, 2]` layout in `pm_gap5_b1_empty_discriminant_table`.

2. **What exact gaps in `LeanMiriSpec` did these defects represent?**
   Five concrete coverage gaps across both `V2026_06_01` and `V2026_08_01`:
   - **Gap 1**: Missing `RelGlobalAlloc`-linked `Intrinsics.eval` / `Discriminant.readDiscriminant`
     correspondence for `VariantsShape.multiple` (niche out-of-range UB, sparse gap
     `"InvalidTag(no declared discriminant)"` vs V08 fail-closed, payloaded enum fail-closed) and
     unaligned `PtrByteFrag` roundtrips.
   - **Gap 2**: Missing `RelGlobalAlloc`-linked live `static mut` read-after-write simulation and
     immutable `static` `.readOnlyAllocation` write-UB bridge through unmodified
     `Intrinsics.eval` + `Miri.Memory.Allocation.{readScalar, writeScalar, writeRepeatedByte}`.
   - **Gap 3**: Missing zero-count misaligned/null checks against unmodified `Intrinsics.copyWith`,
     64-bit & 32-bit `Trusted.isizeMax` ↔ `IntegerOps.computeSizeInBytes` overflow biconditional,
     and uninhabited-type `.neverValue` UB bridge.
   - **Gap 4**: Missing `TreeBorrowsRel`-instantiated volatile/unaligned Tree Borrows UB bridge,
     overlap-safe `memmove` vs `copyRangesOverlap` + `(dst, src, count)` arg-order simulation via
     unmodified `Intrinsics.copyWith`, `MaybeUninit<u32>` `[0x42, U, U, U]` partial-init bridge,
     and two-regime MMIO `.unsupported` vs non-volatile `.ub` classification.
   - **Gap 5**: Missing regression guard against empty `variantDiscriminants` fail-open identity
     fallback (`emptyDiscriminantTableDense`), plus the still-present `RefLM3_2.lean:1174-1185`
     identity-map hook (never reads `variantDiscriminants`, so sound only when actual discriminants
     are dense `0..k-1`, failing on both empty and populated sparse `[0, 2]` layouts).

3. **What concrete theorems & witnesses in `UnalignedVolatileLM.lean` close these gaps
   (distinguishing universal correspondence/simulation laws from concrete regression witnesses)?**
   - **Universal simulation & correspondence theorems** (quantified over arbitrary in-scope states,
     offsets, bytes, counts, and allocations related by `RelGlobalAlloc`, across BOTH V06 & V08):
     * `V{06,08}.sim_volatile_load_intrinsics_eval` (`evalRawPtrLoadCall true true` ↔ unmodified
       `Intrinsics.eval (volatileGlobalIntrinsicHooks ...) () "volatile_load"`),
     * `V{06,08}.sim_volatile_store_intrinsics_eval` (`evalRawPtrStoreCall true true` ↔ unmodified
       `Intrinsics.eval ... "volatile_store"`),
     * `V{06,08}.sim_volatile_set_memory_intrinsics_eval` (`evalVolatileSetMemoryCall` ↔ unmodified
       `Intrinsics.eval ... "volatile_set_memory"`) and `V{06,08}.sim_volatile_set_memory_isize_overflow_32`
       (universal 32-bit `isizeMaxBytes` overflow over `wLayouts32`),
     * `V{06,08}.sim_volatile_copy_copyWith` (`evalVolatileCopyCall` `(dst, src, count)` ↔ unmodified
       `Intrinsics.copyWith` `(src, dst, count)` across the 7 non-overlapping/disjoint/in-bounds classes,
       including zero-count misaligned UB & overlap UB),
     * `V{06,08}.sim_unaligned_load_copyWith`, `V{06,08}.sim_unaligned_store_copyWith`, and
       `V{06,08}.evalUnlinkedPtrAccessCall?_dispatch` (universal `requiresAlign = false` simulation
       over arbitrary alignment/base/offset against unmodified `u8` `Intrinsics.copyWith` + `Allocation.readScalar`),
     * `V{06,08}.rawPtr_tb_access_ub_correspondence` (`RelBorrowNode`-linked Tree Borrows UB correspondence),
     * `miri_intrinsics_eval_{volatile_load, volatile_store, volatile_set_memory, copy_and_nonoverlapping,
       vendor_unmatched_names}`, `miri_copyWith_zero_count_misaligned_and_null_ub`,
     * `miri_computeSizeInBytes_iff`, `V{06,08}.isizeMax_overflow_iff_miri_{64,32}` (tied directly
       to Trusted's `Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts{,32})) 2) 1`),
     * `miri_alloc_writeScalar_readOnly_err`, `miri_alloc_writeRepeatedByte_readOnly_err`,
       `V{06,08}.immutable_static_write_correspondence` (over related `RelGlobalAlloc` with `bs ≠ []`),
     * `miri_validity_checkPrimitive_never_err`, `miri_validity_checkScalar_u8_range_iff`,
       `V{06,08}.wrappingRangeContains_iff_miri`, `V{06,08}.uninhabited_never_correspondence`,
       `V{06,08}.option_bool_invalid_niche_correspondence`, `miri_readDiscriminant_option_bool_niche`,
     * `V{06,08}.ptr_byte_unaligned_coherence_correspondence`, `miri_alloc_copy_overlap_eq_distinct`.
   - **Concrete end-to-end & postmortem regression witnesses** (instantiating `RelGlobalAlloc`,
     `volatileGlobalIntrinsicHooks`, `sparseDiscriminantHooks`, and `TreeBorrowsRel` on concrete
     `wBody` allocations and `evalTerminator` traces):
     * `miri_readDiscriminant_sparse_enum` (proving Miri rejects gap `1u8` with
       `"InvalidTag(no declared discriminant)"` and `3u8` with `"InvalidTag(outside valid range)"`),
     * `miri_partial_init_maybeuninit_u32_alloc` + `V{06,08}.w_maybeuninit_partial_init_union`,
     * `V{06,08}.w_unaligned_load_store_u32`, `V{06,08}.w_static_mut_volatile_store_then_load`,
       `V{06,08}.w_immutable_static_write_ub`, `V{06,08}.w_volatile_copy_overlap_and_nonoverlapping_ub`,
       `V{06,08}.w_volatile_set_and_isize_overflow_ub`, `V{06,08}.w_tb_disabled_frozen_protector_ub`
       (instantiating `TreeBorrowsRel.performAccess_permission_simulation` &
       `nodeAccess_locationState_simulation`), `V{06,08}.w_ptr_byte_unaligned_static_mut`,
       `V{06,08}.w_uninhabited_and_invalid_niche_and_non_vacuity`, `V{06,08}.w_divergences`,
     * `pm_vendor_intrinsics_unmatched_arms`, `pm_gap1_multi_variant_niche_and_sparse`,
       `pm_gap2_static_mut_live_and_readonly`, `pm_gap3_zero_count_isize_and_uninhabited`,
       `pm_gap4_tb_overlap_and_two_regime`, `pm_gap5_b1_empty_discriminant_table`,
     * `wrappingRange_and_isize_lockstep_parity`, `option_bool_invalid_niche_lm_parity`,
       `evalTerminator_outcome_class_lockstep_parity_lm`, `w_lm_lockstep_parity`.
   - **Residual documented scope**: Universal step simulation covers single-global `u8`/`u32`
     allocations (`RelGlobalAlloc`) with uniform `InitMask.new sz initAll`, two-allocation
     unaligned copy (`UnalignedCopyState` / `unalignedCopyHooks`), and `RelBorrowNode` Tree Borrows
     UB correspondence; arbitrary multi-allocation heap graphs, null/provenance-free integer
     pointers (`DIV-LM-VOLATILE-MMIO`), payloaded multi-variant layouts
     (`DIV-LM-PAYLOAD-MULTI-VARIANT`), `V08` fieldless decode (`DIV-LM-V08-FIELDLESS-DECODE`),
     `.deref` global return destinations (`DIV-LM-GLOBAL-DEREF-RETURN`), `volatile_set_memory`
     misalignment (`DIV-LM-VOLATILE-SET-ALIGN`, both `count = 0` and `count > 0`) and zero-count
     null (`DIV-LM-VOLATILE-SET-ZERO-NULL`), and the 4 unmatched vendored intrinsic names
     (`DIV-LM-VENDOR-UNMATCHED-NAMES`) remain explicitly classified boundaries.
-/

set_option Elab.async false
set_option maxRecDepth 20000

namespace LeanMiriSpec.UnalignedVolatileLM

open Miri.Memory Miri.Interpreter
open LeanMiriSpec.PtrByteCoherenceLM
open LeanMiriSpec.Correspondence

/-! ## Part 0. Concrete `Allocation`-Backed `IntrinsicHooks`, `DiscriminantHooks`, & Direct `Miri` Laws -/

section Shared

open Miri.ABI Miri.MIR

def lmTarget64 : TargetDataLayout := ⟨.little, .w64⟩
def lmTarget32 : TargetDataLayout := ⟨.little, .w32⟩
def lmAlign1 : Miri.ABI.Align := Miri.ABI.Align.ONE
def lmAlign4 : Miri.ABI.Align := ⟨2⟩
def lmAlign8 : Miri.ABI.Align := Miri.ABI.Align.EIGHT
def lmIsizeMax64 : Size := Size.ofBytes ((2 ^ 63 - 1 : Nat) |> UInt64.ofNat)
def lmIsizeMax32 : Size := Size.ofBytes ((2 ^ 31 - 1 : Nat) |> UInt64.ofNat)

/-- 32-bit little-endian target layout (`pointerWidth := .w32`) for universal 32-bit
`isize::MAX` overflow simulation against `wLayouts32`. -/
def annealTargetDataLayout32 : TargetDataLayout :=
  { annealTargetDataLayout with pointerWidth := .w32 }

/-- Little-endian byte decoding (matching both `Trusted` and `Miri.Memory.Allocation.readTargetUInt`). -/
def lmLeValue : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * lmLeValue bs

/-- Little-endian byte encoding (matching both `Trusted` and `Miri.Memory.Allocation.targetUIntBytes`). -/
def lmLeBytes (v : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 => UInt8.ofNat (v % 256) :: lmLeBytes (v / 256) n

theorem lmLeBytes_length (v n : Nat) : (lmLeBytes v n).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ k ih => simp [lmLeBytes, ih]

theorem lmLeValue_lt (bs : List UInt8) : lmLeValue bs < 2 ^ (8 * bs.length) := by
  induction bs with
  | nil => simp [lmLeValue]
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toFin.isLt
    simp only [lmLeValue, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.pow_add]
    have h256 : 2 ^ 8 = 256 := rfl
    rw [h256]
    omega

theorem lmLeBytes_eq_allocLeBytes (v n : Nat) :
    (lmLeBytes v n).toArray = allocLeBytes v n := by
  have aux : ∀ k start,
      lmLeBytes (v / 2 ^ (8 * start)) k =
        (List.range' start k).map (fun i => UInt8.ofNat ((v / 2 ^ (8 * i)) % 256)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro start
      simp only [lmLeBytes, List.range', List.map_cons]
      congr 1
      have hdiv : v / 2 ^ (8 * start) / 256 = v / 2 ^ (8 * (start + 1)) := by
        rw [Nat.div_div_eq_div_mul, show 2 ^ (8 * (start + 1)) = 2 ^ (8 * start) * 256 by
          rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]]
      rw [hdiv]
      exact ih (start + 1)
  unfold allocLeBytes
  have h := aux n 0
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h
  rw [h]

/-- Version-agnostic scalar agreement between a canonical `Trusted` integer `(v, width)` and a
`Miri.Memory.ScalarInt`. -/
def LMUintScalarRel (v width : Nat) (msc : Miri.Memory.ScalarInt) : Prop :=
  v < 2 ^ (8 * width) ∧
  msc.size = Size.ofBytes (UInt64.ofNat width) ∧
  msc.data = BitVec.ofNat 128 v

/-- Pointee unsigned integer types bridged universally through `volatileGlobalIntrinsicHooks`. -/
inductive LMUintTy where
  | u8
  | u32
  deriving DecidableEq, Repr

namespace LMUintTy

def width : LMUintTy → Nat
  | .u8 => 1
  | .u32 => 4

def tyId : LMUintTy → Miri.MIR.TyId
  | .u8 => 1
  | .u32 => 2

def ptrTyId : LMUintTy → Miri.MIR.TyId
  | .u8 => 11
  | .u32 => 12

def miriAlign : LMUintTy → Miri.ABI.Align
  | .u8 => ⟨0⟩
  | .u32 => ⟨2⟩

def miriLayout : LMUintTy → TyAndLayout Miri.MIR.TyId
  | .u8 => ⟨1, scalarLayoutData 1 false⟩
  | .u32 => ⟨2, scalarLayoutData 4 false⟩

def ptrLayout (target : TargetDataLayout) (u : LMUintTy) : TyAndLayout Miri.MIR.TyId :=
  ⟨u.ptrTyId, scalarLayoutData (Size.fromBits target.pointerWidth.bits).bytes.toNat false⟩

end LMUintTy

def vgUnitLayoutData : LayoutData :=
  { fields := .Arbitrary #[] #[]
    variants := .Single 0
    backendRepr := .Memory (sized := true)
    largestNiche := none
    uninhabited := false
    align := ⟨Align.ONE⟩
    size := Size.ZERO
    maxReprAlign := none
    unadjustedAbiAlign := Align.ONE
    reprC := false
    randomizationSeed := 0 }

def vgUnitLayout : TyAndLayout Miri.MIR.TyId := ⟨0, vgUnitLayoutData⟩

def vgUsizeLayout (target : TargetDataLayout) : TyAndLayout Miri.MIR.TyId :=
  ⟨20, scalarLayoutData (Size.fromBits target.pointerWidth.bits).bytes.toNat false⟩

/-- Concrete single-global Miri machine state executing unmodified `Miri.Interpreter.Intrinsics`
directly against a live `Miri.Memory.Allocation AnnealProv Unit`. -/
structure VolatileGlobalState where
  alloc : Allocation AnnealProv Unit
  allocId : Miri.Memory.AllocId
  baseAddr : UInt64
  retVal? : Option (Scalar AnnealProv) := none
  nextBlock? : Option BasicBlockId := none

/-- Destination/memory place for `volatileGlobalIntrinsicHooks`. -/
inductive VolatileGlobalPlace where
  | mem (ptr : Pointer (Option AnnealProv)) (layout : TyAndLayout Miri.MIR.TyId)
  | ret (layout : TyAndLayout Miri.MIR.TyId)
  deriving DecidableEq, Repr

def vgPlaceLayout : VolatileGlobalPlace → TyAndLayout Miri.MIR.TyId
  | .mem _ l => l
  | .ret l => l

def vgAllocErrToStepError : AllocError → StepError
  | .readOnlyAllocation => .undefinedBehavior "write to read-only allocation"
  | .outOfBounds _ _ => .undefinedBehavior "memory access out of bounds"
  | .invalidUninitBytes _ => .undefinedBehavior "reading uninitialized bytes"
  | .copyRangesOverlap => .undefinedBehavior "copy_nonoverlapping ranges overlap"
  | .readPointerAsInt _ => .undefinedBehavior "reading pointer bytes as integer"
  | .readPartialPointer _ => .undefinedBehavior "reading partial pointer provenance"
  | e => .invalidProgram (toString e)

/-- Unmodified `Miri.ABI.Size.isAligned` check (matching Miri's `check_ptr_align`, which checks
alignment only and accepts aligned null `0` on zero-length copies). -/
def vgCheckAlign (ptr : Pointer (Option AnnealProv)) (align : Miri.ABI.Align) :
    RvalueM VolatileGlobalState Unit :=
  match Size.isAligned ptr.offset align with
  | .ok true => pure ()
  | .ok false => throw (.undefinedBehavior "misaligned pointer")
  | .error e => throw (.invalidProgram (toString e))

def vgResolveOffset (st : VolatileGlobalState) (ptr : Pointer (Option AnnealProv)) :
    Except StepError Size :=
  match ptr.provenance with
  | some (.concrete aid _) =>
    if aid != st.allocId then
      .error (.undefinedBehavior "dangling or wrong allocation")
    else if ptr.offset.bytes < st.baseAddr then
      .error (.undefinedBehavior "pointer below allocation base")
    else
      .ok (Size.ofBytes (ptr.offset.bytes - st.baseAddr))
  | _ => .error (.undefinedBehavior "pointer lacks concrete provenance")

private def vgUnsup {A : Type} (leaf : String) : RvalueM VolatileGlobalState A :=
  throw (.unsupported s!"vg.{leaf}")

private def vgFloatOps : FloatOpsHooks AnnealProv VolatileGlobalState Unit where
  integerKindOf := fun _ _ => vgUnsup "float.integerKindOf"
  formatOf := fun _ _ => vgUnsup "float.formatOf"
  boolLayout := fun _ => pure ⟨3, scalarLayoutData 1 false 0 1⟩
  floatNondeterministic := false
  chooseNaN := fun _ _ => vgUnsup "float.chooseNaN"

private def vgScalarOps : ScalarOpsHooks AnnealProv VolatileGlobalState Unit where
  classify := fun _ _ => vgUnsup "scalar.classify"
  boolLayout := fun _ => pure ⟨3, scalarLayoutData 1 false 0 1⟩
  orderingLayout := fun _ => vgUnsup "scalar.orderingLayout"
  overflowLayout := fun _ _ => vgUnsup "scalar.overflowLayout"
  metadataLayout := fun _ _ => vgUnsup "scalar.metadataLayout"
  unitLayout := fun _ => pure vgUnitLayout
  floatBinary := fun _ _ _ _ => vgUnsup "scalar.floatBinary"
  pointerBinary := fun _ _ _ _ => vgUnsup "scalar.pointerBinary"
  floatUnary := fun _ _ _ => vgUnsup "scalar.floatUnary"
  derefValidity := fun _ _ => vgUnsup "scalar.derefValidity"

private def vgCastHooks (target : TargetDataLayout) :
    CastHooks AnnealProv VolatileGlobalState Unit VolatileGlobalPlace where
  target := target
  typeInfo := fun _ _ => vgUnsup "cast.typeInfo"
  layoutOf := fun _ _ => vgUnsup "cast.layoutOf"
  destLayout := vgPlaceLayout
  readImmediate := fun _ _ => vgUnsup "cast.readImmediate"
  writeImmediate := fun _ _ _ => vgUnsup "cast.writeImmediate"
  writePointer := fun _ _ _ => vgUnsup "cast.writePointer"
  enforceValidity := fun _ _ => pure true
  enforceValidityRecursively := fun _ _ => pure true
  validatePlace := fun _ _ _ _ => vgUnsup "cast.validatePlace"
  derefPointer := fun _ _ => vgUnsup "cast.derefPointer"
  checkFunctionPointer := fun _ _ => vgUnsup "cast.checkFunctionPointer"
  exposeProvenance := fun _ _ => vgUnsup "cast.exposeProvenance"
  pointerFromExposedAddress := fun _ _ => vgUnsup "cast.pointerFromExposedAddress"
  usizeLayout := fun _ => pure (vgUsizeLayout target)
  floatOps := vgFloatOps
  ensureMonomorphic := fun _ _ => pure ()
  requireNoBoundVars := fun _ _ => pure ()
  resolveFunction := fun _ _ _ => vgUnsup "cast.resolveFunction"
  resolveClosureFnOnce := fun _ _ _ => vgUnsup "cast.resolveClosureFnOnce"
  functionPointer := fun _ _ => vgUnsup "cast.functionPointer"
  builtinDeref := fun _ _ _ => vgUnsup "cast.builtinDeref"
  boxLayout := fun _ _ => vgUnsup "cast.boxLayout"
  validateImmediateABI := fun _ _ => .ok ()
  copyAllowTransmute := fun _ _ _ => vgUnsup "cast.copyAllowTransmute"
  copyNoValidate := fun _ _ _ _ => vgUnsup "cast.copyNoValidate"
  projectRead := fun _ _ _ => vgUnsup "cast.projectRead"
  projectWrite := fun _ _ _ => vgUnsup "cast.projectWrite"
  fieldLayout := fun _ _ _ => vgUnsup "cast.fieldLayout"
  lockstepTails := fun _ _ _ => vgUnsup "cast.lockstepTails"
  vtableType := fun _ _ _ => vgUnsup "cast.vtableType"
  vtablePointer := fun _ _ _ => vgUnsup "cast.vtablePointer"
  principal := fun _ _ => vgUnsup "cast.principal"
  vtableEntries := fun _ _ _ => vgUnsup "cast.vtableEntries"
  supertraitSlot := fun _ _ _ => vgUnsup "cast.supertraitSlot"
  eraseSelfTraitRef := fun _ _ => vgUnsup "cast.eraseSelfTraitRef"
  normalizePrincipal := fun _ _ => vgUnsup "cast.normalizePrincipal"

private def vgSimdHooks (target : TargetDataLayout) :
    IntrinsicSimdHooks AnnealProv VolatileGlobalState Unit VolatileGlobalPlace where
  target := target
  boolTy := 3
  u8Ty := 1
  isSimd := fun _ _ => pure false
  simdSizeAndType := fun _ _ => vgUnsup "simd.simdSizeAndType"
  forceAllocation := fun _ _ => vgUnsup "simd.forceAllocation"
  placeLayout := vgPlaceLayout
  placePointer := fun _ => .error (.unsupported "vg.simd.placePointer")
  fieldRead := fun _ _ _ => vgUnsup "simd.fieldRead"
  fieldWrite := fun _ _ _ => vgUnsup "simd.fieldWrite"
  fieldLayout := fun _ _ _ => vgUnsup "simd.fieldLayout"
  indexRead := fun _ _ _ => vgUnsup "simd.indexRead"
  indexWrite := fun _ _ _ => vgUnsup "simd.indexWrite"
  readImmediate := fun _ _ => vgUnsup "simd.readImmediate"
  writeImmediate := fun _ _ _ => vgUnsup "simd.writeImmediate"
  copyOp := fun _ _ _ => vgUnsup "simd.copyOp"
  derefImmediate := fun _ _ => vgUnsup "simd.derefImmediate"
  readPlaceImmediate := fun _ _ => vgUnsup "simd.readPlaceImmediate"
  unalignedPlace := fun _ _ _ => vgUnsup "simd.unalignedPlace"
  checkAlign := fun _ _ _ => vgUnsup "simd.checkAlign"
  readBytes := fun _ _ _ => vgUnsup "simd.readBytes"
  writeBytes := fun _ _ _ => vgUnsup "simd.writeBytes"
  shuffleConst := fun _ _ => vgUnsup "simd.shuffleConst"
  alignmentConst := fun _ _ => vgUnsup "simd.alignmentConst"
  scalarOps := vgScalarOps
  floatOps := vgFloatOps
  castHooks := vgCastHooks target
  chooseEqualFloatRight := fun _ _ _ => vgUnsup "simd.chooseEqualFloatRight"
  fuseMulAdd := fun _ => vgUnsup "simd.fuseMulAdd"
  mathLane := fun _ _ _ _ => vgUnsup "simd.mathLane"
  returnToBlock := fun _ targetBb => fun st => .ok () { st with nextBlock? := targetBb }

private def vgAtomicHooks (target : TargetDataLayout) :
    IntrinsicAtomicHooks AnnealProv VolatileGlobalState Unit VolatileGlobalPlace where
  target := target
  getGlobal := fun _ => none
  setGlobal := fun st _ => st
  threads := fun _ => Miri.Concurrency.ThreadManager.initial true
  getAtomic := fun _ _ => .error (.unsupported "vg.atomic.getAtomic")
  setAtomic := fun _ _ => vgUnsup "atomic.setAtomic"
  placeLayout := vgPlaceLayout
  placePointer := fun _ => .error (.unsupported "vg.atomic.placePointer")
  physicalRead := fun _ _ => vgUnsup "atomic.physicalRead"
  physicalWrite := fun _ _ _ => vgUnsup "atomic.physicalWrite"
  ghostRead := fun _ _ => vgUnsup "atomic.ghostRead"
  checkPointerAlign := fun _ _ _ => vgUnsup "atomic.checkPointerAlign"
  resolveAllocation := fun _ _ => vgUnsup "atomic.resolveAllocation"
  mutability := fun _ _ => vgUnsup "atomic.mutability"
  scalarOps := vgScalarOps
  loadChoiceRank := fun _ _ => vgUnsup "atomic.loadChoiceRank"
  weakPolicy := .neverFail
  weakSuccessChoice := fun _ => vgUnsup "atomic.weakSuccessChoice"
  diagnostic := fun _ _ => vgUnsup "atomic.diagnostic"
  classifyDispatchError := fun _ => .unsupported "vg.atomic"
  classifyGlobalError := fun _ => .unsupported "vg.atomic"
  orderingConst := fun _ _ => vgUnsup "atomic.orderingConst"
  volatileConst := fun _ _ => vgUnsup "atomic.volatileConst"
  derefPointer := fun _ _ => vgUnsup "atomic.derefPointer"
  readImmediate := fun _ _ => vgUnsup "atomic.readImmediate"
  writeImmediate := fun _ _ _ => vgUnsup "atomic.writeImmediate"
  returnToBlock := fun _ targetBb => fun st => .ok () { st with nextBlock? := targetBb }

private def vgTypeIdHooks (target : TargetDataLayout) :
    IntrinsicTypeIdHooks AnnealProv VolatileGlobalState Unit VolatileGlobalPlace where
  target := target
  hasErasableRegions := fun _ _ => vgUnsup "typeId.hasErasableRegions"
  typeHash := fun _ _ => vgUnsup "typeId.typeHash"
  u128Layout := fun _ => vgUnsup "typeId.u128Layout"
  unitLayout := fun _ => pure vgUnitLayout
  reserveTypeId := fun _ _ => vgUnsup "typeId.reserveTypeId"
  globalRootPointer := fun _ _ _ => vgUnsup "typeId.globalRootPointer"
  resolvePointer := fun _ _ => vgUnsup "typeId.resolvePointer"
  globalTypeId := fun _ _ => vgUnsup "typeId.globalTypeId"
  placeLayout := vgPlaceLayout
  copyAllowTransmute := fun _ _ _ => vgUnsup "typeId.copyAllowTransmute"
  projectFieldRead := fun _ _ _ => vgUnsup "typeId.projectFieldRead"
  projectFieldWrite := fun _ _ _ => vgUnsup "typeId.projectFieldWrite"
  elementLayout := fun _ _ => vgUnsup "typeId.elementLayout"
  offsetRead := fun _ _ _ _ _ => vgUnsup "typeId.offsetRead"
  offsetWrite := fun _ _ _ _ _ => vgUnsup "typeId.offsetWrite"
  readImmediate := fun _ _ => vgUnsup "typeId.readImmediate"
  readPlaceScalar := fun _ _ => vgUnsup "typeId.readPlaceScalar"
  writeScalar := fun _ _ _ => vgUnsup "typeId.writeScalar"

private def vgVarArgsHooks :
    IntrinsicVarArgsHooks AnnealProv VolatileGlobalState Unit VolatileGlobalPlace where
  getLists := fun _ => #[]
  setLists := fun st _ => st
  markDead := fun st _ _ _ => st
  reserveAllocId := fun _ => vgUnsup "varArgs.reserveAllocId"
  globalRootPointer := fun _ _ => vgUnsup "varArgs.globalRootPointer"
  resolvePointer := fun _ _ => vgUnsup "varArgs.resolvePointer"
  destLayout := vgPlaceLayout
  layoutOf := fun _ _ => vgUnsup "varArgs.layoutOf"
  typeInfo := fun _ _ => vgUnsup "varArgs.typeInfo"
  identicalCTypes := fun _ _ _ => vgUnsup "varArgs.identicalCTypes"
  isCVoid := fun _ _ => vgUnsup "varArgs.isCVoid"
  vaListFields := fun _ _ => vgUnsup "varArgs.vaListFields"
  isRawPointer := fun _ _ => vgUnsup "varArgs.isRawPointer"
  projectField := fun _ _ _ => vgUnsup "varArgs.projectField"
  derefPointer := fun _ _ => vgUnsup "varArgs.derefPointer"
  placePointer := fun _ => .error (.unsupported "vg.varArgs.placePointer")
  readPointer := fun _ _ => vgUnsup "varArgs.readPointer"
  readScalar := fun _ _ => vgUnsup "varArgs.readScalar"
  writePointer := fun _ _ _ => vgUnsup "varArgs.writePointer"
  forceAllocation := fun _ _ => vgUnsup "varArgs.forceAllocation"
  writeBytesPointer := fun _ _ _ _ => vgUnsup "varArgs.writeBytesPointer"
  copyAllowTransmute := fun _ _ _ => vgUnsup "varArgs.copyAllowTransmute"

/-- Concrete `Allocation`-backed `Miri.Interpreter.IntrinsicHooks` over `VolatileGlobalState`.
Every memory/volatile/copy/write_bytes leaf delegates directly to unmodified vendored
`Miri.Memory.Allocation.{readScalar, writeScalar, writeRepeatedByte, copy}` and
`Miri.ABI.Size.isAligned`, so `Miri.Interpreter.Intrinsics.{eval, copyWith, evalNondiverging}`
execute live end-to-end against `st.alloc`. -/
def volatileGlobalIntrinsicHooks (target : TargetDataLayout := annealTargetDataLayout)
    (maxSizeOfVal : Size := lmIsizeMax64) :
    IntrinsicHooks AnnealProv VolatileGlobalState Unit VolatileGlobalPlace where
  simdHooks := vgSimdHooks target
  atomicHooks := vgAtomicHooks target
  typeIdHooks := vgTypeIdHooks target
  varArgsHooks := vgVarArgsHooks
  varArgsFuel := 0
  target := target
  pointerOffset := Size.fromBits target.pointerWidth.bits
  maxSizeOfVal := maxSizeOfVal
  destLayout := vgPlaceLayout
  layoutOf := fun _ tyId =>
    match tyId with
    | 0 => pure vgUnitLayout
    | 1 => pure LMUintTy.u8.miriLayout
    | 2 => pure LMUintTy.u32.miriLayout
    | 11 => pure (LMUintTy.u8.ptrLayout target)
    | 12 => pure (LMUintTy.u32.ptrLayout target)
    | 20 => pure (vgUsizeLayout target)
    | _ => vgUnsup "layoutOf"
  pointeeType := fun _ tyId =>
    match tyId with
    | 11 => pure 1
    | 12 => pure 2
    | _ => vgUnsup "pointeeType"
  integerKind := fun _ tyId =>
    match tyId with
    | 1 => pure .u8
    | 2 => pure .u32
    | 20 => pure .usize
    | _ => vgUnsup "integerKind"
  usizeLayout := fun _ => pure (vgUsizeLayout target)
  isizeLayout := fun _ => pure ⟨21, scalarLayoutData (Size.fromBits target.pointerWidth.bits).bytes.toNat true⟩
  readImmediate := fun _ op => fun st =>
    match op.op with
    | .immediate imm => .ok ⟨imm, op.layout⟩ st
    | .indirect mp =>
      match vgResolveOffset st mp.ptr with
      | .error e => .error e st
      | .ok off =>
        match st.alloc.readScalar target (allocRange off op.layout.layout.size) false with
        | .ok sc => .ok ⟨.scalar sc, op.layout⟩ st
        | .error e => .error (vgAllocErrToStepError e) st
  evalOperand := fun _ _ => vgUnsup "evalOperand"
  writeImmediate := fun _ imm dest => fun st =>
    match imm, dest with
    | .scalar sc, .ret _ => .ok () { st with retVal? := some sc }
    | _, _ => .error (.unsupported "vg.writeImmediate") st
  writePointer := fun _ _ _ => vgUnsup "writePointer"
  copyOp := fun _ src dest => fun st =>
    match src.op, dest with
    | .indirect mp, .ret _ =>
      match vgResolveOffset st mp.ptr with
      | .error e => .error e st
      | .ok off =>
        match st.alloc.readScalar target (allocRange off src.layout.layout.size) false with
        | .ok sc => .ok () { st with retVal? := some sc }
        | .error e => .error (vgAllocErrToStepError e) st
    | .immediate (.scalar sc), .mem ptr lay =>
      match vgResolveOffset st ptr with
      | .error e => .error e st
      | .ok off =>
        match Allocation.writeScalar target (allocRange off lay.layout.size) sc st.alloc with
        | .ok () alloc' => .ok () { st with alloc := alloc' }
        | .error e _ => .error (vgAllocErrToStepError e) st
    | _, _ => .error (.unsupported "vg.copyOp") st
  placeToOp := fun _ place =>
    match place with
    | .mem ptr lay => pure ⟨.indirect ⟨ptr, .none, none⟩, lay⟩
    | .ret _ => vgUnsup "placeToOp"
  placePointer := fun place =>
    match place with
    | .mem ptr _ => .ok ptr
    | .ret _ => .error (.unsupported "vg.placePointer")
  derefPointer := fun _ op => do
    let imm ← match op.op with
      | .immediate imm => pure imm
      | .indirect _ => vgUnsup "derefPointer.indirect"
    let sc ← match imm.toScalar with
      | .ok sc => pure sc
      | .error e => throw (ScalarOps.immediateError e)
    let ptr ← match sc.toPointer target with
      | .ok ptr => pure ptr
      | .error e => throw (ScalarOps.scalarError e)
    if ptr.offset.bytes == 0 then
      throw (.undefinedBehavior "null pointer dereference")
    let ptLay ← match op.layout.ty with
      | 11 => pure LMUintTy.u8.miriLayout
      | 12 => pure LMUintTy.u32.miriLayout
      | _ => vgUnsup "derefPointer.pointee"
    vgCheckAlign ptr ptLay.layout.align.abi
    pure (.mem ptr ptLay)
  immPointerToPlace := fun _ _ => vgUnsup "immPointerToPlace"
  dynamicSizeAlign := fun _ _ => vgUnsup "dynamicSizeAlign"
  scalarOps := vgScalarOps
  floatOps := vgFloatOps
  applyFloatNondeterminism := fun _ _ => vgUnsup "applyFloatNondeterminism"
  chooseEqualFloatRight := fun _ _ _ => vgUnsup "chooseEqualFloatRight"
  fuseMulAdd := fun _ => vgUnsup "fuseMulAdd"
  floatFastError := fun _ _ _ => vgUnsup "floatFastError"
  checkAlign := fun _ ptr align => vgCheckAlign ptr align
  memCopy := fun _ src dst size nonoverlapping => fun st =>
    if size.bytes == 0 then
      .ok () st
    else
      match vgResolveOffset st src, vgResolveOffset st dst with
      | .error e, _ => .error e st
      | _, .error e => .error e st
      | .ok srcOff, .ok dstOff =>
        match Allocation.copy st.alloc (allocRange srcOff size) dstOff
            (Size.fromBits target.pointerWidth.bits) true nonoverlapping st.alloc with
        | .ok () alloc' => .ok () { st with alloc := alloc' }
        | .error e _ => .error (vgAllocErrToStepError e) st
  writeBytes := fun _ dst byte size => fun st =>
    if size.bytes == 0 then
      .ok () st
    else if dst.offset.bytes == 0 then
      .error (.undefinedBehavior "null pointer in write_bytes") st
    else
      match vgResolveOffset st dst with
      | .error e => .error e st
      | .ok dstOff =>
        match Allocation.writeRepeatedByte dstOff byte size.bytes
            (Size.fromBits target.pointerWidth.bits) st.alloc with
        | .ok () alloc' => .ok () { st with alloc := alloc' }
        | .error e _ => .error (vgAllocErrToStepError e) st
  readBytesStripProvenance := fun _ _ _ => vgUnsup "readBytesStripProvenance"
  allocateStack := fun _ _ => vgUnsup "allocateStack"
  deallocateStack := fun _ _ => vgUnsup "deallocateStack"
  enforceValidity := fun _ _ => pure true
  enforceValidityRecursively := fun _ _ => pure true
  validatePlace := fun _ _ _ _ => vgUnsup "validatePlace"
  tryAllocId := fun _ _ => vgUnsup "tryAllocId"
  checkSignedAccess := fun _ _ _ => vgUnsup "checkSignedAccess"
  vtableSizeAlign := fun _ _ _ => vgUnsup "vtableSizeAlign"
  readDiscriminant := fun _ _ => vgUnsup "readDiscriminant"
  discriminantForVariant := fun _ _ _ => vgUnsup "discriminantForVariant"
  variantLayout := fun _ _ _ => vgUnsup "variantLayout"
  ensureMonomorphic := fun _ _ => pure ()
  typeNameConstant := fun _ _ _ => vgUnsup "typeNameConstant"
  needsDrop := fun _ _ => vgUnsup "needsDrop"
  variantCount := fun _ _ => vgUnsup "variantCount"
  callerLocationConstant := fun _ _ => vgUnsup "callerLocationConstant"
  chooseStaticKnown := fun _ => vgUnsup "chooseStaticKnown"
  catchUnwind := fun _ _ _ _ _ _ => vgUnsup "catchUnwind"
  returnToBlock := fun _ targetBb => fun st => .ok () { st with nextBlock? := targetBb }
  mathHooks := none

/-- Public target-pointer-width `Miri.Memory.ScalarInt` constructor (without touching private `ScalarInt.mk`). -/
def vgPtrSizedScalarInt (w : PointerWidth) (n : UInt64) : ScalarInt :=
  match w with
  | .w16 => ScalarInt.ofUInt16 (UInt16.ofNat n.toNat)
  | .w32 => ScalarInt.ofUInt32 (UInt32.ofNat n.toNat)
  | .w64 => ScalarInt.ofUInt64 n

/-- Public `u8`/`u32` `Miri.Memory.ScalarInt` constructor (without touching private `ScalarInt.mk`). -/
def vgUintScalarInt : LMUintTy → Nat → ScalarInt
  | .u8, v => ScalarInt.ofUInt8 (UInt8.ofNat v)
  | .u32, v => ScalarInt.ofUInt32 (UInt32.ofNat v)

private theorem vgCheckAlign_eq (ptr : Miri.Memory.Pointer (Option AnnealProv)) (al : Align)
    (st : VolatileGlobalState) :
    vgCheckAlign ptr al st =
    match Size.isAligned ptr.offset al with
    | .ok true => .ok () st
    | .ok false => .error (.undefinedBehavior "misaligned pointer") st
    | .error e => .error (.invalidProgram (toString e)) st := by
  unfold vgCheckAlign
  cases Size.isAligned ptr.offset al with
  | error e => rfl
  | ok b => cases b <;> rfl

private theorem vg_scalar_fromPointer_toPointer (aid : Miri.Memory.AllocId) (addr : UInt64) :
    (Scalar.fromPointer annealTargetDataLayout ⟨Size.ofBytes addr, Provenance.concrete aid BorTag.one⟩).toPointer
        annealTargetDataLayout =
      .ok ⟨Size.ofBytes addr, some (Provenance.concrete aid BorTag.one)⟩ := by
  unfold Scalar.toPointer Scalar.fromPointer Scalar.toBitsOrPtrInternal Pointer.withOptionalProvenance
  delta_miri_private Miri.Memory.Scalar [Miri.Memory.Scalar.targetPointerSize]
  simp only [annealTargetDataLayout,
    show Size.fromBits PointerWidth.w64.bits = Size.ofBytes 8 from rfl,
    show (Size.ofBytes 8 != Size.ofBytes 8) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, Except.bind, Except.pure, bind, Bind.bind, pure, Pure.pure]

theorem vgUintScalarInt_size (u : LMUintTy) (v : Nat) :
    (vgUintScalarInt u v).size = Size.ofBytes (UInt64.ofNat u.width) := by
  cases u <;> rfl

theorem vgUintScalarInt_data (u : LMUintTy) (v : Nat) (hv : v < 2 ^ (8 * u.width)) :
    (vgUintScalarInt u v).data = BitVec.ofNat 128 v := by
  cases u with
  | u8 =>
    have hlt : v < 256 := by simpa [LMUintTy.width] using hv
    simp [vgUintScalarInt, ScalarInt.ofUInt8, ScalarInt.data, Nat.mod_eq_of_lt hlt]
  | u32 =>
    have hlt : v < 2 ^ 32 := by simpa [LMUintTy.width] using hv
    simp [vgUintScalarInt, ScalarInt.ofUInt32, ScalarInt.data, Nat.mod_eq_of_lt hlt]

/-- Construct a Miri `OpTy AnnealProv` carrying a concrete pointer `base + off` with provenance
`(aid, BorTag.one)` for pointee `u : LMUintTy`. -/
def vgPtrOp (target : TargetDataLayout) (u : LMUintTy) (aid : Miri.Memory.AllocId)
    (addr : UInt64) : OpTy AnnealProv :=
  ⟨.immediate (.scalar (Scalar.fromPointer target ⟨Size.ofBytes addr, .concrete aid BorTag.one⟩)),
   u.ptrLayout target⟩

/-- Construct a Miri `OpTy AnnealProv` carrying a provenance-free address (e.g. null `0`). -/
def vgRawAddrOp (target : TargetDataLayout) (u : LMUintTy) (addr : UInt64) : OpTy AnnealProv :=
  ⟨.immediate (.scalar (Scalar.fromScalarInt (vgPtrSizedScalarInt target.pointerWidth addr))),
   u.ptrLayout target⟩

/-- Construct a Miri `OpTy AnnealProv` carrying a `u8` scalar byte. -/
def vgU8Op (b : UInt8) : OpTy AnnealProv :=
  ⟨.immediate (.scalar (Scalar.fromScalarInt (ScalarInt.ofUInt8 b))), LMUintTy.u8.miriLayout⟩

/-- Construct a Miri `OpTy AnnealProv` carrying a `u8` or `u32` scalar integer. -/
def vgUintOp (u : LMUintTy) (v : Nat) : OpTy AnnealProv :=
  ⟨.immediate (.scalar (Scalar.fromScalarInt (vgUintScalarInt u v))),
   u.miriLayout⟩

/-- Construct a Miri `OpTy AnnealProv` carrying a `usize` count. -/
def vgUsizeOp (target : TargetDataLayout) (count : UInt64) : OpTy AnnealProv :=
  ⟨.immediate (.scalar (Scalar.fromScalarInt (vgPtrSizedScalarInt target.pointerWidth count))),
   vgUsizeLayout target⟩

/-! ### 0.1 Direct `Miri.Interpreter.Intrinsics` Dispatch & Zero-Count Laws -/

/-- Direct dispatch equation on unmodified vendored `Miri.Interpreter.Intrinsics.eval` for
`"volatile_load"` with 1 argument. -/
theorem miri_intrinsics_eval_volatile_load {P S C V : Type} [PointerProvenance P]
    (h : IntrinsicHooks P S C V) (choice : C) (types : Array TyId)
    (ptrOp : OpTy P) (dest : V) (ret : Option BasicBlockId) :
    Intrinsics.eval h choice "volatile_load" types #[ptrOp] dest ret =
      (do
        let place ← h.derefPointer choice ptrOp
        h.copyOp choice (← h.placeToOp choice place) dest
        h.returnToBlock choice ret
        return true) := by
  unfold Intrinsics.eval
  simp [bind, Bind.bind, pure, Pure.pure]
  rfl

/-- Direct dispatch equation on unmodified vendored `Miri.Interpreter.Intrinsics.eval` for
`"volatile_store"` with 2 arguments. -/
theorem miri_intrinsics_eval_volatile_store {P S C V : Type} [PointerProvenance P]
    (h : IntrinsicHooks P S C V) (choice : C) (types : Array TyId)
    (ptrOp valOp : OpTy P) (dest : V) (ret : Option BasicBlockId) :
    Intrinsics.eval h choice "volatile_store" types #[ptrOp, valOp] dest ret =
      (do
        let place ← h.derefPointer choice ptrOp
        h.copyOp choice valOp place
        h.returnToBlock choice ret
        return true) := by
  unfold Intrinsics.eval
  simp [bind, Bind.bind, pure, Pure.pure]
  rfl

/-- Direct dispatch equation on unmodified vendored `Miri.Interpreter.Intrinsics.eval` for
`"volatile_set_memory"` with 3 arguments. -/
theorem miri_intrinsics_eval_volatile_set_memory {P S C V : Type} [PointerProvenance P]
    (h : IntrinsicHooks P S C V) (choice : C) (types : Array TyId)
    (dstOp byteOp countOp : OpTy P) (dest : V) (ret : Option BasicBlockId) :
    Intrinsics.eval h choice "volatile_set_memory" types #[dstOp, byteOp, countOp] dest ret =
      (do
        Intrinsics.writeBytes h choice dstOp byteOp countOp
        h.returnToBlock choice ret
        return true) := by
  unfold Intrinsics.eval
  simp [bind, Bind.bind, pure, Pure.pure]
  rfl

/-- Direct dispatch equations on unmodified vendored `Miri.Interpreter.Intrinsics` for
`"copy"` and `.CopyNonOverlapping`. -/
theorem miri_intrinsics_eval_copy_and_nonoverlapping {P S C V : Type} [PointerProvenance P]
    (h : IntrinsicHooks P S C V) (choice : C) (types : Array TyId)
    (srcOp dstOp countOp : OpTy P) (dest : V) (ret : Option BasicBlockId)
    (cnoArgs : CopyNonOverlapping) :
    Intrinsics.eval h choice "copy" types #[srcOp, dstOp, countOp] dest ret =
      (do
        Intrinsics.copyWith h.memory choice srcOp dstOp countOp false
        h.returnToBlock choice ret
        return true) ∧
    Intrinsics.evalNondiverging h choice (.CopyNonOverlapping cnoArgs) =
      (do
        let source ← h.evalOperandAt choice (OperandPath.instruction "src") cnoArgs.source
        let destOp ← h.evalOperandAt choice (OperandPath.instruction "dst") cnoArgs.destination
        let count ← h.evalOperandAt choice (OperandPath.instruction "count") cnoArgs.count
        Intrinsics.copyWith h.memory choice source destOp count true) := by
  refine ⟨?_, rfl⟩
  unfold Intrinsics.eval Intrinsics.copy
  simp [bind, Bind.bind, pure, Pure.pure]
  rfl

private theorem eval_unmatched_aux {P S C V : Type} [PointerProvenance P]
    (h : IntrinsicHooks P S C V) (hNoMath : h.mathHooks = none) (choice : C)
    (name : String) (types : Array TyId) (args : Array (OpTy P)) (dest : V)
    (ret : Option BasicBlockId) (st : S)
    (hF16 : name.endsWith "f16" = false) (hF32 : name.endsWith "f32" = false)
    (hF64 : name.endsWith "f64" = false) (hF128 : name.endsWith "f128" = false)
    (hFall : Intrinsics.eval { h with mathHooks := none } choice name types args dest ret =
      (do
        if !(← Intrinsics.floatIntrinsic { h with mathHooks := none } choice name args dest) then
          return false
        h.returnToBlock choice ret
        return true)) :
    Intrinsics.eval h choice name types args dest ret st = .ok false st := by
  have hEq : h = { h with mathHooks := none } := by cases h; cases hNoMath; rfl
  have hFl : Intrinsics.floatIntrinsic { h with mathHooks := none } choice name args dest = pure false := by
    unfold Intrinsics.floatIntrinsic
    split
    · next base format hfl =>
      exfalso
      have hnone : ([("f16", FloatFormat.binary16), ("f32", .binary32), ("f64", .binary64),
          ("f128", .binary128)] : List (String × FloatFormat)).findSome?
          (fun (suffix, format) =>
            if name.endsWith suffix then some ((name.dropEnd suffix.length).toString, format) else none) = none := by
        simp only [List.findSome?, hF16, hF32, hF64, hF128, Bool.false_eq_true, ↓reduceIte]
      rw [show ([("f16", FloatFormat.binary16), ("f32", .binary32), ("f64", .binary64),
          ("f128", .binary128)] : List (String × FloatFormat)).findSome?
          (fun (suffix, format) =>
            if name.endsWith suffix then some ((name.dropEnd suffix.length).toString, format) else none) =
          some (base, format) from hfl] at hnone
      cases hnone
    · rfl
  rw [hEq, hFall, hFl]
  rfl

/-- Exact vendor-surface theorem (`DIV-LM-VENDOR-UNMATCHED-NAMES`): on unmodified vendored
`Miri.Interpreter.Intrinsics.eval` with `h.mathHooks = none`, all 8 names below return `.ok false`:
- The 4 body-less `#[rustc_intrinsic]` names (`"unaligned_volatile_load"`,
  `"unaligned_volatile_store"`, `"volatile_copy_memory"`, `"volatile_copy_nonoverlapping_memory"`)
  have no Miri intrinsic arm (**Miri unsupported; Trusted extends**).
- The 4 `core::ptr::*` library helpers (`"read_unaligned"`, `"write_unaligned"`, `"read_volatile"`,
  `"write_volatile"`) are Rust library functions whose bodies lower to `.CopyNonOverlapping` /
  `"volatile_load"` / `"volatile_store"`. -/
theorem miri_intrinsics_eval_vendor_unmatched_names {P S C V : Type} [PointerProvenance P]
    (h : IntrinsicHooks P S C V) (hNoMath : h.mathHooks = none) (choice : C)
    (types : Array TyId) (args : Array (OpTy P)) (dest : V) (ret : Option BasicBlockId) (st : S) :
    (∀ name ∈ ["unaligned_volatile_load", "unaligned_volatile_store",
               "volatile_copy_memory", "volatile_copy_nonoverlapping_memory",
               "read_unaligned", "write_unaligned", "read_volatile", "write_volatile"],
      Intrinsics.eval h choice name types args dest ret st = .ok false st) := by
  intro name hmem
  have solve_one (n : String)
      (hAt : n.startsWith "atomic_" = false) (hSi : n.startsWith "simd_" = false)
      (h16 : n.endsWith "f16" = false) (h32 : n.endsWith "f32" = false)
      (h64 : n.endsWith "f64" = false) (h128 : n.endsWith "f128" = false)
      (hFall : Intrinsics.eval { h with mathHooks := none } choice n types args dest ret =
        (do
          if !(← Intrinsics.floatIntrinsic { h with mathHooks := none } choice n args dest) then
            return false
          h.returnToBlock choice ret
          return true)) :
      Intrinsics.eval h choice n types args dest ret st = .ok false st :=
    eval_unmatched_aux h hNoMath choice n types args dest ret st h16 h32 h64 h128 hFall
  rcases List.mem_cons.mp hmem with rfl | hmem
  · have hAt : "unaligned_volatile_load".startsWith "atomic_" = false := by
      rw [String.startsWith, String.Slice.startsWith_string_eq_false_iff]; simp
    have hSi : "unaligned_volatile_load".startsWith "simd_" = false := by
      rw [String.startsWith, String.Slice.startsWith_string_eq_false_iff]; simp
    exact solve_one _ hAt hSi
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by unfold Intrinsics.eval; simp only [hAt, hSi, Bool.false_eq_true, ↓reduceIte]; rfl)
  rcases List.mem_cons.mp hmem with rfl | hmem
  · have hAt : "unaligned_volatile_store".startsWith "atomic_" = false := by
      rw [String.startsWith, String.Slice.startsWith_string_eq_false_iff]; simp
    have hSi : "unaligned_volatile_store".startsWith "simd_" = false := by
      rw [String.startsWith, String.Slice.startsWith_string_eq_false_iff]; simp
    exact solve_one _ hAt hSi
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by unfold Intrinsics.eval; simp only [hAt, hSi, Bool.false_eq_true, ↓reduceIte]; rfl)
  rcases List.mem_cons.mp hmem with rfl | hmem
  · have hAt : "volatile_copy_memory".startsWith "atomic_" = false := by
      rw [String.startsWith, String.Slice.startsWith_string_eq_false_iff]; simp
    have hSi : "volatile_copy_memory".startsWith "simd_" = false := by
      rw [String.startsWith, String.Slice.startsWith_string_eq_false_iff]; simp
    exact solve_one _ hAt hSi
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by unfold Intrinsics.eval; simp only [hAt, hSi, Bool.false_eq_true, ↓reduceIte]; rfl)
  rcases List.mem_cons.mp hmem with rfl | hmem
  · have hAt : "volatile_copy_nonoverlapping_memory".startsWith "atomic_" = false := by
      rw [String.startsWith, String.Slice.startsWith_string_eq_false_iff]; simp
    have hSi : "volatile_copy_nonoverlapping_memory".startsWith "simd_" = false := by
      rw [String.startsWith, String.Slice.startsWith_string_eq_false_iff]; simp
    exact solve_one _ hAt hSi
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by unfold Intrinsics.eval; simp only [hAt, hSi, Bool.false_eq_true, ↓reduceIte]; rfl)
  rcases List.mem_cons.mp hmem with rfl | hmem
  · have hAt : "read_unaligned".startsWith "atomic_" = false := by
      rw [String.startsWith, String.Slice.startsWith_string_eq_false_iff]; simp
    have hSi : "read_unaligned".startsWith "simd_" = false := by
      rw [String.startsWith, String.Slice.startsWith_string_eq_false_iff]; simp
    exact solve_one _ hAt hSi
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by unfold Intrinsics.eval; simp only [hAt, hSi, Bool.false_eq_true, ↓reduceIte]; rfl)
  rcases List.mem_cons.mp hmem with rfl | hmem
  · have hAt : "write_unaligned".startsWith "atomic_" = false := by
      rw [String.startsWith, String.Slice.startsWith_string_eq_false_iff]; simp
    have hSi : "write_unaligned".startsWith "simd_" = false := by
      rw [String.startsWith, String.Slice.startsWith_string_eq_false_iff]; simp
    exact solve_one _ hAt hSi
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by unfold Intrinsics.eval; simp only [hAt, hSi, Bool.false_eq_true, ↓reduceIte]; rfl)
  rcases List.mem_cons.mp hmem with rfl | hmem
  · have hAt : "read_volatile".startsWith "atomic_" = false := by
      rw [String.startsWith, String.Slice.startsWith_string_eq_false_iff]; simp
    have hSi : "read_volatile".startsWith "simd_" = false := by
      rw [String.startsWith, String.Slice.startsWith_string_eq_false_iff]; simp
    exact solve_one _ hAt hSi
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by unfold Intrinsics.eval; simp only [hAt, hSi, Bool.false_eq_true, ↓reduceIte]; rfl)
  rcases List.mem_cons.mp hmem with rfl | hmem
  · have hAt : "write_volatile".startsWith "atomic_" = false := by
      rw [String.startsWith, String.Slice.startsWith_string_eq_false_iff]; simp
    have hSi : "write_volatile".startsWith "simd_" = false := by
      rw [String.startsWith, String.Slice.startsWith_string_eq_false_iff]; simp
    exact solve_one _ hAt hSi
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by rw [String.endsWith, String.Slice.endsWith_string_eq_false_iff]; simp; decide)
      (by unfold Intrinsics.eval; simp only [hAt, hSi, Bool.false_eq_true, ↓reduceIte]; rfl)
  · cases hmem

/-- Exact universal characterization of unmodified vendored `Miri.ABI.Size.isAligned` for
`u8` (`⟨0⟩`) and `u32` (`⟨2⟩`). -/
theorem vg_size_isAligned_u8 (s : Size) : Size.isAligned s ⟨0⟩ = .ok true := by
  have h0 : UInt64.land s.bytes 0 = 0 := UInt64.toNat_inj.mp (by
    change (s.bytes &&& (0 : UInt64)).toNat = 0
    rw [UInt64.toNat_and]; simp)
  unfold Size.isAligned Align.bytes
  simp only [show (0 : Nat) >= 64 ↔ False by decide, ↓reduceIte,
    show UInt64.shiftLeft 1 (UInt64.ofNat 0) - 1 = (0 : UInt64) by decide,
    bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, h0]
  rfl

theorem vg_size_isAligned_u32 (s : Size) :
    Size.isAligned s ⟨2⟩ = .ok (decide (s.bytes.toNat % 4 = 0)) := by
  have hland : (UInt64.land s.bytes 3).toNat = s.bytes.toNat % 4 := by
    change (s.bytes &&& (3 : UInt64)).toNat = s.bytes.toNat % 4
    rw [UInt64.toNat_and]
    change s.bytes.toNat &&& (2 ^ 2 - 1) = s.bytes.toNat % 2 ^ 2
    exact Nat.and_two_pow_sub_one_eq_mod s.bytes.toNat 2
  have hbeq : (UInt64.land s.bytes 3 == 0) = decide (s.bytes.toNat % 4 = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h; rw [← hland, h]; rfl
    · intro h; exact UInt64.toNat_inj.mp (by rw [hland, h]; rfl)
  unfold Size.isAligned Align.bytes
  simp only [show (2 : Nat) >= 64 ↔ False by decide, ↓reduceIte,
    show UInt64.shiftLeft 1 (UInt64.ofNat 2) - 1 = (3 : UInt64) by decide,
    bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, hbeq]

theorem vg_size_isAligned_uint (u : LMUintTy) (s : Size) :
    Size.isAligned s u.miriAlign = .ok (decide (s.bytes.toNat % u.width = 0)) := by
  cases u with
  | u8 => simpa [LMUintTy.miriAlign, LMUintTy.width, Nat.mod_one] using vg_size_isAligned_u8 s
  | u32 => exact vg_size_isAligned_u32 s

/-- Universal zero-count alignment & null behavior on unmodified vendored
`Miri.Interpreter.Intrinsics.copyWith` and `Intrinsics.eval ... "volatile_set_memory"`:
1. `Intrinsics.copyWith` checks `h.checkAlign` on BOTH `source` and `dest` EVEN WHEN `count = 0`,
   so misaligned `u32` `source` or `dest` fails with `.undefinedBehavior "misaligned pointer"`
   for both `nonoverlapping = false` and `nonoverlapping = true`;
2. `Intrinsics.copyWith` at `count = 0` accepts aligned null `0` (matching Rust `ptr::copy` /
   `ptr::copy_nonoverlapping` `"or that number must be 0"` waiver);
3. `Intrinsics.eval ... "volatile_set_memory"` at `count = 0` treats size-0 writes as a no-op
   (`.ok true { st with nextBlock? := some 1 }`) even on null `dst` (matching Miri `write_bytes` /
   `WriteBytesLM4_2.lean:39-41`, classifying Trusted's stricter `.fail .ub` as
   `DIV-LM-VOLATILE-SET-ZERO-NULL`), while at `count = 1` null `dst` faults with
   `.undefinedBehavior "null pointer in write_bytes"`. -/
theorem miri_copyWith_zero_count_misaligned_and_null_ub
    (st : VolatileGlobalState) (nonoverlapping : Bool)
    (srcAddr dstAddr : UInt64) :
    let h := volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64
    let cnt0 := vgUsizeOp annealTargetDataLayout 0
    (srcAddr.toNat % 4 ≠ 0 →
      Intrinsics.copyWith h.memory () (vgPtrOp annealTargetDataLayout .u32 st.allocId srcAddr)
        (vgPtrOp annealTargetDataLayout .u32 st.allocId dstAddr) cnt0 nonoverlapping st =
        .error (.undefinedBehavior "misaligned pointer") st) ∧
    (srcAddr.toNat % 4 = 0 → dstAddr.toNat % 4 ≠ 0 →
      Intrinsics.copyWith h.memory () (vgPtrOp annealTargetDataLayout .u32 st.allocId srcAddr)
        (vgPtrOp annealTargetDataLayout .u32 st.allocId dstAddr) cnt0 nonoverlapping st =
        .error (.undefinedBehavior "misaligned pointer") st) ∧
    (Intrinsics.copyWith h.memory () (vgRawAddrOp annealTargetDataLayout .u32 0)
        (vgRawAddrOp annealTargetDataLayout .u32 0) cnt0 nonoverlapping st = .ok () st) ∧
    (Intrinsics.eval h () "volatile_set_memory" #[]
        #[vgRawAddrOp annealTargetDataLayout .u32 0, vgU8Op 0, cnt0]
        (.ret vgUnitLayout) (some 1) st =
        .ok true { st with nextBlock? := some 1 }) ∧
    (Intrinsics.eval h () "volatile_set_memory" #[]
        #[vgRawAddrOp annealTargetDataLayout .u32 0, vgU8Op 0, vgUsizeOp annealTargetDataLayout 1]
        (.ret vgUnitLayout) (some 1) st =
        .error (.undefinedBehavior "null pointer in write_bytes") st) := by
  dsimp only
  refine ⟨?hSrc, ?hDst, ?hNullCopy, ?hNullSet0, ?hNullSet1⟩
  · intro hMis
    have hAl : Size.isAligned (Size.ofBytes srcAddr) ⟨2⟩ = .ok false := by
      rw [vg_size_isAligned_u32]; simp [Size.ofBytes, hMis]
    unfold Intrinsics.copyWith
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.liftResult,
      Miri.Interpreter.Intrinsics.ub]
    simp only [IntrinsicHooks.memory, volatileGlobalIntrinsicHooks, vgPtrOp, vgUsizeOp,
      vgPtrSizedScalarInt, vgCheckAlign, LMUintTy.ptrLayout, LMUintTy.ptrTyId, LMUintTy.miriLayout,
      scalarLayoutData, translateSizeBytes, show translateAlignBytes 4 = ⟨2⟩ by decide, vgUsizeLayout,
      bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, throw, throwThe,
      MonadExceptOf.throw, Except.mapError,
      Miri.Interpreter.Immediate.toScalar, Miri.Memory.Scalar.toTargetUsize,
      Miri.Memory.Scalar.toUInt, Miri.Memory.Scalar.toBits, Miri.Memory.Scalar.toScalarInt,
      Miri.Memory.Scalar.tryToScalarInt, Miri.Memory.ScalarInt.toBits, Miri.Memory.ScalarInt.ofUInt64,
      Miri.Memory.ScalarInt.size, Miri.Memory.Scalar.toPointer, Miri.Memory.Scalar.toBitsOrPtrInternal,
      Miri.Memory.Pointer.withOptionalProvenance, Miri.Memory.Scalar.fromPointer,
      Miri.Memory.Scalar.fromScalarInt,
      Except.bind, Except.pure, show Size.fromBits PointerWidth.w64.bits = Size.ofBytes 8 from rfl,
      show ((Size.ofBytes 8).bytes == 0) = false from rfl,
      show ((BitVec.ofNat 128 (UInt64.toNat 0)).toNat > 18446744073709551615) ↔ False by decide,
      show IntegerOps.computeSizeInBytes (Size.ofBytes (UInt64.ofNat 4))
        (UInt64.ofNat (BitVec.ofNat 128 (UInt64.toNat 0)).toNat) lmIsizeMax64 = some (Size.ofBytes 0) by decide,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      annealTargetDataLayout, hAl]
    rfl
  · intro hSrcOk hDstMis
    have hAl1 : Size.isAligned (Size.ofBytes srcAddr) ⟨2⟩ = .ok true := by
      rw [vg_size_isAligned_u32]; simp [Size.ofBytes, hSrcOk]
    have hAl2 : Size.isAligned (Size.ofBytes dstAddr) ⟨2⟩ = .ok false := by
      rw [vg_size_isAligned_u32]; simp [Size.ofBytes, hDstMis]
    unfold Intrinsics.copyWith
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.liftResult,
      Miri.Interpreter.Intrinsics.ub]
    simp only [IntrinsicHooks.memory, volatileGlobalIntrinsicHooks, vgPtrOp, vgUsizeOp,
      vgPtrSizedScalarInt, vgCheckAlign, LMUintTy.ptrLayout, LMUintTy.ptrTyId, LMUintTy.miriLayout,
      scalarLayoutData, translateSizeBytes, show translateAlignBytes 4 = ⟨2⟩ by decide, vgUsizeLayout,
      bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, throw, throwThe,
      MonadExceptOf.throw, Except.mapError,
      Miri.Interpreter.Immediate.toScalar, Miri.Memory.Scalar.toTargetUsize,
      Miri.Memory.Scalar.toUInt, Miri.Memory.Scalar.toBits, Miri.Memory.Scalar.toScalarInt,
      Miri.Memory.Scalar.tryToScalarInt, Miri.Memory.ScalarInt.toBits, Miri.Memory.ScalarInt.ofUInt64,
      Miri.Memory.ScalarInt.size, Miri.Memory.Scalar.toPointer, Miri.Memory.Scalar.toBitsOrPtrInternal,
      Miri.Memory.Pointer.withOptionalProvenance, Miri.Memory.Scalar.fromPointer,
      Miri.Memory.Scalar.fromScalarInt,
      Except.bind, Except.pure, show Size.fromBits PointerWidth.w64.bits = Size.ofBytes 8 from rfl,
      show ((Size.ofBytes 8).bytes == 0) = false from rfl,
      show ((BitVec.ofNat 128 (UInt64.toNat 0)).toNat > 18446744073709551615) ↔ False by decide,
      show IntegerOps.computeSizeInBytes (Size.ofBytes (UInt64.ofNat 4))
        (UInt64.ofNat (BitVec.ofNat 128 (UInt64.toNat 0)).toNat) lmIsizeMax64 = some (Size.ofBytes 0) by decide,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      annealTargetDataLayout, hAl1, hAl2]
    rfl
  · unfold Intrinsics.copyWith
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.liftResult,
      Miri.Interpreter.Intrinsics.ub]
    simp only [IntrinsicHooks.memory, volatileGlobalIntrinsicHooks, vgRawAddrOp, vgUsizeOp,
      vgPtrSizedScalarInt, vgCheckAlign, LMUintTy.ptrLayout, LMUintTy.ptrTyId, LMUintTy.miriLayout,
      scalarLayoutData, translateSizeBytes, translateAlignBytes, vgUsizeLayout,
      bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure,
      Miri.Interpreter.Immediate.toScalar, Miri.Memory.Scalar.toTargetUsize,
      Miri.Memory.Scalar.toUInt, Miri.Memory.Scalar.toBits, Miri.Memory.Scalar.toScalarInt,
      Miri.Memory.Scalar.tryToScalarInt, Miri.Memory.ScalarInt.toBits, Miri.Memory.ScalarInt.ofUInt64,
      Miri.Memory.Scalar.toPointer, Miri.Memory.Scalar.toBitsOrPtrInternal,
      Miri.Memory.Pointer.withoutProvenance, Miri.Memory.Scalar.fromScalarInt,
      Miri.Memory.ScalarInt.size, Except.bind, Except.pure, Except.mapError,
      show Size.fromBits PointerWidth.w64.bits = Size.ofBytes 8 from rfl,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Miri.Interpreter.IntegerOps.computeSizeInBytes,
      annealTargetDataLayout, lmIsizeMax64]
    rfl
  · rw [miri_intrinsics_eval_volatile_set_memory]
    unfold Intrinsics.writeBytes
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.liftResult,
      Miri.Interpreter.Intrinsics.pointer, Miri.Interpreter.Intrinsics.scalar,
      Miri.Interpreter.Intrinsics.usize, Miri.Interpreter.Intrinsics.ub]
    simp only [volatileGlobalIntrinsicHooks, vgRawAddrOp, vgU8Op, vgUsizeOp, vgPtrSizedScalarInt,
      LMUintTy.ptrLayout, LMUintTy.ptrTyId, LMUintTy.miriLayout, scalarLayoutData,
      translateSizeBytes, translateAlignBytes, vgUsizeLayout,
      bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure,
      Miri.Interpreter.Immediate.toScalar, Miri.Memory.Scalar.toTargetUsize,
      Miri.Memory.Scalar.toUInt8, Miri.Memory.Scalar.toUInt, Miri.Memory.Scalar.toBits,
      Miri.Memory.Scalar.toScalarInt, Miri.Memory.Scalar.tryToScalarInt,
      Miri.Memory.ScalarInt.toBits, Miri.Memory.ScalarInt.ofUInt8, Miri.Memory.ScalarInt.ofUInt64,
      Miri.Memory.Scalar.toPointer, Miri.Memory.Scalar.toBitsOrPtrInternal,
      Miri.Memory.Pointer.withoutProvenance, Miri.Memory.Scalar.fromScalarInt,
      Miri.Memory.ScalarInt.size, Except.bind, Except.pure, Except.mapError,
      show Size.fromBits PointerWidth.w64.bits = Size.ofBytes 8 from rfl,
      Miri.Interpreter.IntegerOps.computeSizeInBytes,
      annealTargetDataLayout, lmIsizeMax64]
    rfl
  · rw [miri_intrinsics_eval_volatile_set_memory]
    unfold Intrinsics.writeBytes
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.liftResult,
      Miri.Interpreter.Intrinsics.pointer, Miri.Interpreter.Intrinsics.scalar,
      Miri.Interpreter.Intrinsics.usize, Miri.Interpreter.Intrinsics.ub]
    simp only [volatileGlobalIntrinsicHooks, vgRawAddrOp, vgU8Op, vgUsizeOp, vgPtrSizedScalarInt,
      LMUintTy.ptrLayout, LMUintTy.ptrTyId, LMUintTy.miriLayout, scalarLayoutData,
      translateSizeBytes, translateAlignBytes, vgUsizeLayout,
      bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure,
      Miri.Interpreter.Immediate.toScalar, Miri.Memory.Scalar.toTargetUsize,
      Miri.Memory.Scalar.toUInt8, Miri.Memory.Scalar.toUInt, Miri.Memory.Scalar.toBits,
      Miri.Memory.Scalar.toScalarInt, Miri.Memory.Scalar.tryToScalarInt,
      Miri.Memory.ScalarInt.toBits, Miri.Memory.ScalarInt.ofUInt8, Miri.Memory.ScalarInt.ofUInt64,
      Miri.Memory.Scalar.toPointer, Miri.Memory.Scalar.toBitsOrPtrInternal,
      Miri.Memory.Pointer.withoutProvenance, Miri.Memory.Scalar.fromScalarInt,
      Miri.Memory.ScalarInt.size, Except.bind, Except.pure, Except.mapError,
      show Size.fromBits PointerWidth.w64.bits = Size.ofBytes 8 from rfl,
      Miri.Interpreter.IntegerOps.computeSizeInBytes,
      annealTargetDataLayout, lmIsizeMax64]
    rfl

/-! ### 0.2 Direct `Miri.Interpreter.Discriminant.readDiscriminant` Sparse & Niche Witnesses -/

def vgEmptyVariantLayout : VariantLayout :=
  { size := Size.ofBytes 1
    backendRepr := .Scalar (.Initialized (value := .Int .I8 false) (validRange := ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 2⟩))
    fieldOffsets := #[]
    fieldsInMemoryOrder := #[]
    largestNiche := none
    uninhabited := false }

def vgSparseEnumLayout : TyAndLayout Miri.MIR.TyId :=
  let tagScalar : Miri.ABI.Scalar :=
    .Initialized (value := .Int .I8 false) (validRange := ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 2⟩)
  ⟨105,
   { fields := .Arbitrary #[Size.ZERO] #[0]
     variants := .Multiple tagScalar .Direct 0 #[vgEmptyVariantLayout, vgEmptyVariantLayout]
     backendRepr := .Scalar tagScalar
     largestNiche := none
     uninhabited := false
     align := ⟨Align.ONE⟩
     size := Size.ofBytes 1
     maxReprAlign := none
     unadjustedAbiAlign := Align.ONE
     reprC := false
     randomizationSeed := 0 }⟩

def vgOptionBoolNicheLayout : TyAndLayout Miri.MIR.TyId :=
  let tagScalar : Miri.ABI.Scalar :=
    .Initialized (value := .Int .I8 false) (validRange := ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 2⟩)
  ⟨106,
   { fields := .Arbitrary #[Size.ZERO] #[0]
     variants := .Multiple tagScalar (.Niche 1 0 0 (BitVec.ofNat 128 2)) 0
       #[vgEmptyVariantLayout, vgEmptyVariantLayout]
     backendRepr := .Scalar tagScalar
     largestNiche := none
     uninhabited := false
     align := ⟨Align.ONE⟩
     size := Size.ofBytes 1
     maxReprAlign := none
     unadjustedAbiAlign := Align.ONE
     reprC := false
     randomizationSeed := 0 }⟩

/-- Concrete `Miri.Interpreter.DiscriminantHooks` that consults the declared `variantDiscriminants`
list (fixing the `RefLM3_2.lean:1176-1185` identity-map blind spot for sparse enums). -/
def sparseDiscriminantHooks (discrs : List Nat) :
    DiscriminantHooks AnnealProv Unit Unit Unit where
  runtimeTarget := annealRuntimeDataLayout
  discriminantLayout := fun _ _ => pure ⟨1, scalarLayoutData 1 false⟩
  tagLayout := fun _ _ => pure ⟨1, scalarLayoutData 1 false⟩
  discriminantValue := fun _ _ variant =>
    match discrs[variant]? with
    | some d => pure (some (1, BitVec.ofNat 128 d))
    | none => pure none
  variantForDiscriminant := fun _ _ bits => pure (discrs.findIdx? (· == bits.toNat))
  adtVariantCount := fun _ _ => pure discrs.length
  projectRead := fun _ op _ => pure ⟨op.op, ⟨1, scalarLayoutData 1 false⟩⟩
  readImmediate := fun _ op =>
    match op.op with
    | .immediate imm => pure ⟨imm, op.layout⟩
    | .indirect _ => throw (.unsupported "indirect discriminant read")
  destLayout := fun _ => vgSparseEnumLayout
  projectWrite := fun _ _ _ => pure ()
  writeScalar := fun _ _ _ => pure ()
  toOp := fun _ _ => throw (.unsupported "toOp")
  scalarMayBeNull := fun _ _ => pure false

/-- Direct unmodified vendored `Miri.Interpreter.Discriminant.readDiscriminant` witness for
`enum Sparse { A = 0, B = 2 }` (valid range `[0, 2]`, declared discriminants `[0, 2]`):
- tag `0u8` -> `.ok 0` (`A`),
- tag `2u8` -> `.ok 1` (`B`),
- gap `1u8` -> `.error (.undefinedBehavior "InvalidTag(no declared discriminant)")` (`Discriminant.lean:125`) —
  whereas `Validity.checkScalar [0, 2]` alone accepts `1u8`!
- out-of-range `3u8` -> `.error (.undefinedBehavior "InvalidTag(outside valid range)")` (`Discriminant.lean:117`). -/
theorem miri_readDiscriminant_sparse_enum :
    let h := sparseDiscriminantHooks [0, 2]
    let mkOp (b : UInt8) : OpTy AnnealProv :=
      ⟨.immediate (.scalar (Scalar.fromScalarInt (ScalarInt.ofUInt8 b))), vgSparseEnumLayout⟩
    Discriminant.readDiscriminant h () (mkOp 0) () = .ok 0 () ∧
    Discriminant.readDiscriminant h () (mkOp 2) () = .ok 1 () ∧
    Discriminant.readDiscriminant h () (mkOp 1) () =
      .error (.undefinedBehavior "InvalidTag(no declared discriminant)") () ∧
    Discriminant.readDiscriminant h () (mkOp 3) () =
      .error (.undefinedBehavior "InvalidTag(outside valid range)") () := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Direct unmodified vendored `Miri.Interpreter.Discriminant.readDiscriminant` universal theorem
for `Option<bool>` niche encoding (`None = 2`, `Some(false) = 0`, `Some(true) = 1`):
for EVERY `b : UInt8` with `3 ≤ b.toNat`, `readDiscriminant` rejects with
`.error (.undefinedBehavior "InvalidTag(outside valid range)")` (`Discriminant.lean:153`)! -/
theorem miri_readDiscriminant_option_bool_niche (b : UInt8) (hge : 3 ≤ b.toNat) :
    let h := sparseDiscriminantHooks [0, 1]
    let op : OpTy AnnealProv :=
      ⟨.immediate (.scalar (Scalar.fromScalarInt (ScalarInt.ofUInt8 b))), vgOptionBoolNicheLayout⟩
    Discriminant.readDiscriminant h () op () =
      .error (.undefinedBehavior "InvalidTag(outside valid range)") () := by
  have hbLt : b.toNat < 256 := b.toFin.isLt
  have hSub : (BitVec.zeroExtend 128 (BitVec.extractLsb 7 0 (BitVec.ofNat 128 b.toNat - BitVec.ofNat 128 2))).toNat =
      b.toNat - 2 := by
    have h1 : (BitVec.ofNat 128 b.toNat - BitVec.ofNat 128 2).toNat = b.toNat - 2 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have hmb : b.toNat % 2 ^ 128 = b.toNat := Nat.mod_eq_of_lt (by omega)
      have hm2 : 2 % 2 ^ 128 = 2 := by decide
      rw [hmb, hm2]
      have : (2 ^ 128 - 2 + b.toNat) % 2 ^ 128 = b.toNat - 2 := by omega
      exact this
    have hm1 : (b.toNat - 2) % 2 ^ 8 = b.toNat - 2 := Nat.mod_eq_of_lt (by omega)
    have hm2 : (b.toNat - 2) % 2 ^ 128 = b.toNat - 2 := Nat.mod_eq_of_lt (by omega)
    simp [BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_setWidth, h1, hm1, hm2]
  have hRelFalse : ¬ (BitVec.zeroExtend 128 (BitVec.extractLsb 7 0
      (BitVec.ofNat 128 b.toNat - BitVec.ofNat 128 2))).toNat ≤ 0 := by
    rw [hSub]; omega
  have hContFalse : WrappingRange.contains ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 2⟩
      (BitVec.ofNat 128 b.toNat) = false := by
    unfold WrappingRange.contains
    have hb128 : (BitVec.ofNat 128 b.toNat).toNat = b.toNat := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    simp only [hb128, show (BitVec.ofNat 128 0).toNat = 0 from rfl,
      show (BitVec.ofNat 128 2).toNat = 2 from rfl, Nat.zero_le, ↓reduceIte,
      Bool.and_eq_false_iff, decide_eq_false_iff_not]
    right; omega
  have hFrom2 : Scalar.fromUInt (Prov := AnnealProv) (BitVec.ofNat 128 2) (Size.ofBytes 1) =
      .ok (Scalar.fromScalarInt (ScalarInt.ofUInt8 2)) := by decide
  have hCond0 : (decide ((0 : Nat) ≥ 2 ^ 32) || decide ((0 : Nat) ≥ 2 ^ 32) || decide ((0 : Nat) < 0)) = false := by
    decide
  have hTrunc1 : ∀ x : BitVec 128,
      Size.truncate (Size.ofBytes 1) x = .ok (BitVec.zeroExtend 128 (BitVec.extractLsb 7 0 x)) := by
    intro x
    unfold Size.truncate
    delta_miri_private Miri.ABI.Size [Miri.ABI.Size.integerWidth]
    rfl
  unfold Discriminant.readDiscriminant
  delta_miri_private Miri.Interpreter.Discriminant [Miri.Interpreter.Discriminant.scalarOf,
    Miri.Interpreter.Discriminant.scalarBits, Miri.Interpreter.Discriminant.sizeResult,
    Miri.Interpreter.Discriminant.signed, Miri.Interpreter.Discriminant.tagSize,
    Miri.Interpreter.Discriminant.validRange]
  delta_miri_private Miri.Interpreter.Discriminant [Miri.Interpreter.Discriminant.liftResult,
    Miri.Interpreter.Discriminant.invalid, Miri.Interpreter.Discriminant.ub]
  simp only [sparseDiscriminantHooks, vgOptionBoolNicheLayout, scalarLayoutData,
    translateSizeBytes, translateAlignBytes, annealRuntimeDataLayout,
    bind, Bind.bind, EStateM.bind, Except.bind, pure, Pure.pure, EStateM.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw, Except.mapError,
    bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
    Miri.Interpreter.Immediate.toScalar, Miri.Memory.Scalar.tryToScalarInt,
    Miri.Memory.Scalar.fromScalarInt, Miri.Memory.ScalarInt.ofUInt8,
    Miri.Memory.ScalarInt.toBits, 
    Miri.ABI.Scalar.validRange, 
    Miri.ABI.BackendRepr.isSigned, show Size.ofBytes (UInt64.ofNat 1) = Size.ofBytes 1 from rfl,
    hTrunc1, Nat.sub_self, hCond0, hFrom2, hRelFalse, hContFalse]
  rfl

/-! ### 0.3 Direct `IntegerOps`, `Allocation`, `Validity`, & `TreeBorrows` Laws -/

/-- Exact universal characterization of unmodified vendored `IntegerOps.computeSizeInBytes`. -/
theorem miri_computeSizeInBytes_iff (elementSize : Size) (count : UInt64) (maxSizeOfVal : Size) :
    (IntegerOps.computeSizeInBytes elementSize count maxSizeOfVal = none ↔
      elementSize.bytes.toNat * count.toNat ≥ 2 ^ 64 ∨
      elementSize.bytes.toNat * count.toNat > maxSizeOfVal.bytes.toNat) ∧
    (IntegerOps.computeSizeInBytes elementSize count maxSizeOfVal =
        some (Size.ofBytes (UInt64.ofNat (elementSize.bytes.toNat * count.toNat))) ↔
      elementSize.bytes.toNat * count.toNat < 2 ^ 64 ∧
      elementSize.bytes.toNat * count.toNat ≤ maxSizeOfVal.bytes.toNat) := by
  unfold IntegerOps.computeSizeInBytes
  dsimp only
  by_cases h : elementSize.bytes.toNat * count.toNat < 2 ^ 64 ∧
               elementSize.bytes.toNat * count.toNat ≤ maxSizeOfVal.bytes.toNat
  · have hcond : (decide (elementSize.bytes.toNat * count.toNat < 2 ^ 64) &&
                  decide (elementSize.bytes.toNat * count.toNat ≤ maxSizeOfVal.bytes.toNat)) = true := by
      simp [h.1, h.2]
    rw [hcond]
    simp only [↓reduceIte, reduceCtorEq, false_iff, true_iff]
    exact ⟨by omega, h⟩
  · have hcond : (decide (elementSize.bytes.toNat * count.toNat < 2 ^ 64) &&
                  decide (elementSize.bytes.toNat * count.toNat ≤ maxSizeOfVal.bytes.toNat)) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      omega
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, true_iff, false_iff]
    exact ⟨by omega, h⟩

/-- Universal read-only protection on unmodified vendored `Miri.Memory.Allocation.writeScalar`. -/
theorem miri_alloc_writeScalar_readOnly_err {Prov Extra : Type} [DecidableEq Prov]
    (layout : TargetDataLayout) (range : AllocRange) (val : Scalar Prov)
    (alloc : Allocation Prov Extra) (hRO : alloc.mutability = .Not) :
    Allocation.writeScalar layout range val alloc = .error .readOnlyAllocation alloc := by
  rcases alloc with ⟨rawBytes, size, prov, mask, align, mut_, extra, tag⟩
  dsimp only at hRO
  subst hRO
  rfl

/-- Universal read-only protection on unmodified vendored `Miri.Memory.Allocation.writeRepeatedByte`. -/
theorem miri_alloc_writeRepeatedByte_readOnly_err {Prov Extra : Type} [DecidableEq Prov]
    (start : Size) (byte : UInt8) (count : UInt64) (ptrSize : Size)
    (alloc : Allocation Prov Extra) (hRO : alloc.mutability = .Not)
    (hInBounds : ∃ bs, Allocation.getBytesUnchecked alloc (allocRange start (Size.ofBytes count)) = .ok bs) :
    (count ≠ 0 →
      Allocation.writeRepeatedByte start byte count ptrSize alloc = .error .readOnlyAllocation alloc) ∧
    (count = 0 →
      Allocation.writeRepeatedByte start byte count ptrSize alloc = .ok () alloc) := by
  rcases hInBounds with ⟨bs, hbs⟩
  unfold Allocation.getBytesUnchecked at hbs
  refine ⟨fun hne => ?_, fun h0 => ?_⟩
  · have hc0 : (count == 0) = false := by simp [hne]
    have hmut : (alloc.mutability != .Mut) = true := by rw [hRO]; rfl
    unfold Allocation.writeRepeatedByte
    simp [Id.run, hbs, hc0, hmut]
    rfl
  · subst h0
    unfold Allocation.writeRepeatedByte
    simp [Id.run, hbs]
    rfl

/-- Universal uninhabited-type validity rejection on unmodified vendored `Miri.Memory.Validity.checkPrimitive`. -/
theorem miri_validity_checkPrimitive_never_err {Prov MachineError HookState : Type}
    [PointerProvenance Prov] (lay : ScalarValidityLayout) (sc : Scalar Prov)
    (mayBeNull : Scalar Prov → HookState → EStateM.Result MachineError HookState Bool)
    (st : HookState) :
    Validity.checkPrimitive .never lay sc mayBeNull st = .error (.failure .neverValue) st := by
  unfold Validity.checkPrimitive
  rfl

/-- Universal scalar valid-range law on unmodified vendored `Miri.Memory.Validity.checkScalar`. -/
theorem miri_validity_checkScalar_u8_range_iff {Prov MachineError HookState : Type}
    [PointerProvenance Prov]
    (lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ 255)
    (b : UInt8)
    (mayBeNull : Scalar Prov → HookState → EStateM.Result MachineError HookState Bool)
    (st : HookState) :
    let lay : ScalarValidityLayout := ⟨Size.ofBytes 1, ⟨BitVec.ofNat 128 lo, BitVec.ofNat 128 hi⟩⟩
    let sc : Scalar Prov := Scalar.fromScalarInt (ScalarInt.ofUInt8 b)
    (lo ≤ b.toNat ∧ b.toNat ≤ hi →
      Validity.checkScalar lay sc mayBeNull st = .ok () st) ∧
    (¬ (lo ≤ b.toNat ∧ b.toNat ≤ hi) →
      Validity.checkScalar lay sc mayBeNull st =
        .error (.failure (.invalidScalarBits (BitVec.ofNat 128 b.toNat) lay)) st) := by
  dsimp only
  have h128_lo : (BitVec.ofNat 128 lo).toNat = lo := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h128_hi : (BitVec.ofNat 128 hi).toNat = hi := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h128_b : (BitVec.ofNat 128 b.toNat).toNat = b.toNat := by
    have hb := UInt8.toNat_lt b
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hmax : Size.unsignedIntMax (Size.ofBytes 1) = .ok (BitVec.ofNat 128 255) := rfl
  have h255 : (BitVec.ofNat 128 255).toNat = 255 := rfl
  have hlo255 : ¬ lo > (BitVec.ofNat 128 255).toNat := by rw [h255]; omega
  have hhi255 : ¬ hi > (BitVec.ofNat 128 255).toNat := by rw [h255]; omega
  have htr : Size.truncate (Size.ofBytes 1) (BitVec.ofNat 128 hi + 1) =
      .ok (BitVec.zeroExtend 128 (BitVec.extractLsb 7 0 (BitVec.ofNat 128 hi + 1))) := rfl
  have hIsFull :
      WrappingRange.isFullFor ⟨BitVec.ofNat 128 lo, BitVec.ofNat 128 hi⟩ (Size.ofBytes 1) =
        .ok (BitVec.ofNat 128 lo == BitVec.zeroExtend 128 (BitVec.extractLsb 7 0 (BitVec.ofNat 128 hi + 1))) := by
    unfold WrappingRange.isFullFor
    change (do
      let maximum ← (do
        let maximum ← (Size.unsignedIntMax (Size.ofBytes 1)).mapError WrappingRangeError.sizeFailure
        if (BitVec.ofNat 128 lo).toNat > maximum.toNat then
          throw (WrappingRangeError.valueOutOfRange (BitVec.ofNat 128 lo) maximum)
        if (BitVec.ofNat 128 hi).toNat > maximum.toNat then
          throw (WrappingRangeError.valueOutOfRange (BitVec.ofNat 128 hi) maximum)
        return maximum : Except WrappingRangeError U128)
      let next ← (Size.truncate (Size.ofBytes 1) (BitVec.ofNat 128 hi + 1)).mapError WrappingRangeError.sizeFailure
      let _ := maximum
      return BitVec.ofNat 128 lo == next : Except WrappingRangeError Bool) = _
    rw [hmax, htr]
    simp only [Except.mapError, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure,
      h128_lo, h128_hi, hlo255, hhi255, ↓reduceIte]
  have hContains :
      WrappingRange.contains ⟨BitVec.ofNat 128 lo, BitVec.ofNat 128 hi⟩ (BitVec.ofNat 128 b.toNat) =
        decide (lo ≤ b.toNat ∧ b.toNat ≤ hi) := by
    unfold WrappingRange.contains
    simp only [h128_lo, h128_hi, h128_b, hlo, ↓reduceIte]
    by_cases h1 : lo ≤ b.toNat <;> by_cases h2 : b.toNat ≤ hi <;> simp [h1, h2]
  have hChecked :
      (do
        let maximum ← ((Size.unsignedIntMax (Size.ofBytes 1)).mapError WrappingRangeError.sizeFailure).mapError
          (ValidityError.range (MachineError := MachineError))
        if (BitVec.ofNat 128 hi).toNat > maximum.toNat then
          throw (ValidityError.rangeInvariant "visit_scalar asserted that the valid-range end fits the scalar width")
        let alwaysValid ← (WrappingRange.isFullFor ⟨BitVec.ofNat 128 lo, BitVec.ofNat 128 hi⟩ (Size.ofBytes 1)).mapError
          (ValidityError.range (MachineError := MachineError))
        return (maximum, alwaysValid) : Except (ValidityError MachineError) (U128 × Bool)) =
      .ok (BitVec.ofNat 128 255,
           BitVec.ofNat 128 lo == BitVec.zeroExtend 128 (BitVec.extractLsb 7 0 (BitVec.ofNat 128 hi + 1))) := by
    rw [hmax, hIsFull]
    simp only [Except.mapError, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure,
      h128_hi, hhi255, ↓reduceIte]
  have hEqMain :
      Validity.checkScalar (Prov := Prov) (MachineError := MachineError) (HookState := HookState)
        ⟨Size.ofBytes 1, ⟨BitVec.ofNat 128 lo, BitVec.ofNat 128 hi⟩⟩
        (Scalar.fromScalarInt (ScalarInt.ofUInt8 b)) mayBeNull st =
      if WrappingRange.contains ⟨BitVec.ofNat 128 lo, BitVec.ofNat 128 hi⟩ (BitVec.ofNat 128 b.toNat) then
        EStateM.Result.ok () st
      else
        EStateM.Result.error (ValidityError.failure (.invalidScalarBits (BitVec.ofNat 128 b.toNat)
          ⟨Size.ofBytes 1, ⟨BitVec.ofNat 128 lo, BitVec.ofNat 128 hi⟩⟩)) st := by
    unfold Validity.checkScalar
    change (match (do
        let maximum ← ((Size.unsignedIntMax (Size.ofBytes 1)).mapError WrappingRangeError.sizeFailure).mapError
          (ValidityError.range (MachineError := MachineError))
        if (BitVec.ofNat 128 hi).toNat > maximum.toNat then
          throw (ValidityError.rangeInvariant "visit_scalar asserted that the valid-range end fits the scalar width")
        let alwaysValid ← (WrappingRange.isFullFor ⟨BitVec.ofNat 128 lo, BitVec.ofNat 128 hi⟩ (Size.ofBytes 1)).mapError
          (ValidityError.range (MachineError := MachineError))
        return (maximum, alwaysValid) : Except (ValidityError MachineError) (U128 × Bool)) with
      | .ok _ =>
        if WrappingRange.contains ⟨BitVec.ofNat 128 lo, BitVec.ofNat 128 hi⟩ (BitVec.ofNat 128 b.toNat) then
          EStateM.Result.ok () st
        else
          EStateM.Result.error (ValidityError.failure (.invalidScalarBits (BitVec.ofNat 128 b.toNat)
            ⟨Size.ofBytes 1, ⟨BitVec.ofNat 128 lo, BitVec.ofNat 128 hi⟩⟩)) st
      | .error reason => EStateM.Result.error reason st) = _
    rw [hChecked]
  refine ⟨fun hIn => ?_, fun hOut => ?_⟩
  · rw [hEqMain, hContains]; simp [hIn]
  · rw [hEqMain, hContains]; simp [hOut]

/-- Direct Tree Borrows UB correspondence on unmodified vendored `Miri.TreeBorrows`, explicitly
instantiating `LeanMiriSpec.Correspondence.TreeBorrowsRel.{performAccess_permission_simulation,
nodeAccess_locationState_simulation}` over Anneal's `.disabled` and `.frozen` permissions via
`annealPermToMiri`. -/
theorem miri_tb_disabled_frozen_protector_ub :
    annealTransitionToMiri (Trusted.Rustc.V2026_06_01.MirSemantics.treeBorrowPermTransition .read .localAccess .disabled false) =
      Miri.TreeBorrows.performAccess .Read .LocalAccess (annealPermToMiri .disabled) false ∧
    Miri.TreeBorrows.performAccess .Read .LocalAccess .Disabled false = .UndefinedBehavior ∧
    annealTransitionToMiri (Trusted.Rustc.V2026_06_01.MirSemantics.treeBorrowPermTransition .write .localAccess .frozen false) =
      Miri.TreeBorrows.performAccess .Write .LocalAccess (annealPermToMiri .frozen) false ∧
    Miri.TreeBorrows.performAccess .Write .LocalAccess .Frozen false = .UndefinedBehavior ∧
    annealTransitionToMiri (Trusted.Rustc.V2026_06_01.MirSemantics.treeBorrowPermTransition .write .localAccess .disabled false) =
      Miri.TreeBorrows.performAccess .Write .LocalAccess (annealPermToMiri .disabled) false ∧
    Miri.TreeBorrows.performAccess .Write .LocalAccess .Disabled false = .UndefinedBehavior ∧
    annealTransitionToMiri (Trusted.Rustc.V2026_06_01.MirSemantics.treeBorrowPermTransition .write .foreignAccess .frozen true) =
      Miri.TreeBorrows.performAccess .Write .ForeignAccess (annealPermToMiri .frozen) true ∧
    Miri.TreeBorrows.performAccess .Write .ForeignAccess .Frozen true = .Transition .Disabled ∧
    (∃ st err,
      Miri.TreeBorrows.Tree.LocationState.performAccess
        ⟨annealPermToMiri .frozen, true, .None⟩
        .Write .ForeignAccess true = .Error st err) ∧
    Miri.TreeBorrows.Tree.LocationState.performAccess
      (Miri.TreeBorrows.Tree.LocationState.newAccessed .Frozen .None)
      .Write .ForeignAccess true =
      .Error (Miri.TreeBorrows.Tree.LocationState.newAccessed .Disabled .None)
        (.ProtectedDisabled .Frozen) := by
  have h1 := performAccess_permission_simulation .read .localAccess .disabled false
  have h2 := performAccess_permission_simulation .write .localAccess .frozen false
  have h3 := performAccess_permission_simulation .write .localAccess .disabled false
  have h4 := performAccess_permission_simulation .write .foreignAccess .frozen true
  have h5 := nodeAccess_locationState_simulation .write .foreignAccess .frozen true .None
    (fun _ h => by cases h)
  exact ⟨h1, rfl, h2, rfl, h3, rfl, h4, rfl, h5, rfl⟩

/-- Universal overlap-safe `Allocation.copy` equals single-copy distinct `Allocation.copy`
definitionally on unmodified vendored `Miri.Memory.Allocation.copy`. -/
theorem miri_alloc_copy_overlap_eq_distinct {Prov Extra : Type} [DecidableEq Prov]
    (S D : Allocation Prov Extra) (srcRange : AllocRange) (dstStart ptrSize : Size) :
    Allocation.copy S srcRange dstStart ptrSize true false D =
      Allocation.copy S srcRange dstStart ptrSize false true D := by
  unfold Allocation.copy Allocation.copyRepeatedly
  rfl

/-! ### 0.4 Generic Byte-Slice Specs over Unmodified `Miri.Memory.Allocation` -/

def vgAllocRaw (a : Allocation AnnealProv Unit) : Array UInt8 :=
  Allocation.casesOn (motive := fun _ => Array UInt8) a (fun raw _ _ _ _ _ _ _ => raw)

private theorem vg_alloc_len_eq_raw_size (a : Allocation AnnealProv Unit) :
    a.len = (vgAllocRaw a).size := by
  cases a; rfl

private theorem vg_u64_toNat_ofNat {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt (by simpa [UInt64.size] using h)

private theorem vg_range_endExclusive (off len : Nat) (hLt64 : off + len < 2 ^ 64) :
    (allocRange (Size.ofBytes (UInt64.ofNat off)) (Size.ofBytes (UInt64.ofNat len))).endExclusive =
      .ok (Size.ofBytes (UInt64.ofNat off + UInt64.ofNat len)) := by
  have hOff : (UInt64.ofNat off).toNat = off := vg_u64_toNat_ofNat (by omega)
  have hLen : (UInt64.ofNat len).toNat = len := vg_u64_toNat_ofNat (by omega)
  have hAdd : (UInt64.ofNat off + UInt64.ofNat len).toNat = off + len := by
    rw [UInt64.toNat_add, hOff, hLen]; exact Nat.mod_eq_of_lt hLt64
  have hNoWrap : ¬ (UInt64.ofNat off + UInt64.ofNat len < UInt64.ofNat off) := by
    rw [UInt64.lt_iff_toNat_lt, hAdd, hOff]; omega
  unfold AllocRange.endExclusive AllocRange.end Size.add allocRange Size.ofBytes
  simp [hNoWrap, Except.mapError]

private theorem vg_getBytesUnchecked_inbounds (a : Allocation AnnealProv Unit)
    (hLen : a.len = a.byteSize.bytes.toNat) (off len : Nat)
    (hIn : off + len ≤ a.byteSize.bytes.toNat) :
    a.getBytesUnchecked (allocRange (Size.ofBytes (UInt64.ofNat off)) (Size.ofBytes (UInt64.ofNat len))) =
      .ok ((vgAllocRaw a).extract off (off + len)) := by
  have h64 : a.byteSize.bytes.toNat < 2 ^ 64 := by
    simpa [UInt64.size] using a.byteSize.bytes.toNat_lt_size
  have hOffNat : (UInt64.ofNat off).toNat = off := vg_u64_toNat_ofNat (by omega)
  have hLenNat : (UInt64.ofNat len).toNat = len := vg_u64_toNat_ofNat (by omega)
  have hAddNat : (UInt64.ofNat off + UInt64.ofNat len).toNat = off + len := by
    rw [UInt64.toNat_add, hOffNat, hLenNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hEnd := vg_range_endExclusive off len (by omega)
  have hLe1 : ¬ (UInt64.ofNat off > UInt64.ofNat off + UInt64.ofNat len) := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hAddNat, hOffNat]; omega
  have hLe2 : ¬ (UInt64.ofNat off + UInt64.ofNat len > a.byteSize.bytes) := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hAddNat]; omega
  rcases a with ⟨raw, sz, prov, mask, al, mut_, ex, nb⟩
  dsimp only [Allocation.len, Allocation.byteSize, vgAllocRaw] at hLen hLe2 ⊢
  unfold Allocation.getBytesUnchecked
  change (do
    if raw.size != sz.bytes.toNat then throw (AllocError.storageLengthMismatch sz raw.size)
    let finish ← (allocRange (Size.ofBytes (UInt64.ofNat off)) (Size.ofBytes (UInt64.ofNat len))).endExclusive
      |>.mapError AllocError.memory
    if UInt64.ofNat off > finish.bytes || finish.bytes > sz.bytes then
      throw (AllocError.outOfBounds (allocRange (Size.ofBytes (UInt64.ofNat off)) (Size.ofBytes (UInt64.ofNat len))) sz)
    return raw.extract (UInt64.ofNat off).toNat finish.bytes.toNat : Except AllocError (Array UInt8)) = _
  rw [hEnd]
  simp [hLen, hLe1, hLe2, hOffNat, hAddNat, Size.ofBytes, bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem vg_getBytesUnchecked_oob (a : Allocation AnnealProv Unit)
    (hLen : a.len = a.byteSize.bytes.toNat) (off len : Nat)
    (hLt64 : off + len < 2 ^ 64)
    (hOob : a.byteSize.bytes.toNat < off + len) :
    ∃ err, a.getBytesUnchecked (allocRange (Size.ofBytes (UInt64.ofNat off)) (Size.ofBytes (UInt64.ofNat len))) =
      .error err ∧ (∃ r s, err = .outOfBounds r s) := by
  have hOffNat : (UInt64.ofNat off).toNat = off := vg_u64_toNat_ofNat (by omega)
  have hLenNat : (UInt64.ofNat len).toNat = len := vg_u64_toNat_ofNat (by omega)
  have hAddNat : (UInt64.ofNat off + UInt64.ofNat len).toNat = off + len := by
    rw [UInt64.toNat_add, hOffNat, hLenNat]
    exact Nat.mod_eq_of_lt hLt64
  have hEnd := vg_range_endExclusive off len hLt64
  have hGt : UInt64.ofNat off + UInt64.ofNat len > a.byteSize.bytes := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hAddNat]; omega
  rcases a with ⟨raw, sz, prov, mask, al, mut_, ex, nb⟩
  dsimp only [Allocation.len, Allocation.byteSize] at hLen hGt ⊢
  refine ⟨.outOfBounds (allocRange (Size.ofBytes (UInt64.ofNat off)) (Size.ofBytes (UInt64.ofNat len))) sz, ?_, ⟨_, _, rfl⟩⟩
  unfold Allocation.getBytesUnchecked
  delta_miri_private Miri.Memory.Allocation [Miri.Memory.Allocation.checkedSlice]
  rw [hEnd]
  simp [hLen, hGt, Size.ofBytes, bind, Except.bind, Except.mapError, throw, MonadExceptOf.throw, throwThe]

private theorem vg_initMask_new_setRange_inbounds (sz : Size) (off len : Nat)
    (hIn : off + len ≤ sz.bytes.toNat) :
    (InitMask.new sz true).setRange
      (allocRange (Size.ofBytes (UInt64.ofNat off)) (Size.ofBytes (UInt64.ofNat len))) true =
      .ok (InitMask.new sz true) := by
  have h64 : sz.bytes.toNat < 2 ^ 64 := by simpa [UInt64.size] using sz.bytes.toNat_lt_size
  have hOffNat : (UInt64.ofNat off).toNat = off := vg_u64_toNat_ofNat (by omega)
  have hLenNat : (UInt64.ofNat len).toNat = len := vg_u64_toNat_ofNat (by omega)
  have hAddNat : (UInt64.ofNat off + UInt64.ofNat len).toNat = off + len := by
    rw [UInt64.toNat_add, hOffNat, hLenNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hEnd := vg_range_endExclusive off len (by omega)
  have hNotGt : ¬ (UInt64.ofNat off + UInt64.ofNat len > sz.bytes) := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hAddNat]; omega
  have hLe : UInt64.ofNat off + UInt64.ofNat len ≤ sz.bytes := by
    rw [UInt64.le_iff_toNat_le, hAddNat]; exact hIn
  unfold InitMask.setRange InitMask.new
  rw [hEnd]
  dsimp only [bind, Except.bind, allocRange, Size.ofBytes]
  by_cases hFull : UInt64.ofNat off = 0 ∧ sz.bytes ≤ UInt64.ofNat off + UInt64.ofNat len
  · have hEq : UInt64.ofNat off + UInt64.ofNat len = sz.bytes := UInt64.le_antisymm hLe hFull.2
    rw [ite_eq_left_iff.mpr (fun h => absurd hFull h)]
    simp only [pure, Except.pure]
    cases sz
    exact congrArg (fun x => (Except.ok (InitMask.mk (.Lazy true) ⟨x⟩) : Except InitMaskError InitMask)) hEq
  · simp [hFull, hNotGt, pure, Except.pure]

private theorem vg_initMask_new_isRangeInitialized (sz : Size) (initAll : Bool) (off len : Nat)
    (hLt64 : off + len < 2 ^ 64) :
    let r := allocRange (Size.ofBytes (UInt64.ofNat off)) (Size.ofBytes (UInt64.ofNat len))
    (off + len ≤ sz.bytes.toNat →
      (InitMask.new sz initAll).isRangeInitialized r =
        .ok (if initAll then .ok () else .error r)) ∧
    (sz.bytes.toNat < off + len →
      ∃ bad, (InitMask.new sz initAll).isRangeInitialized r = .ok (.error bad)) := by
  have hOffNat : (UInt64.ofNat off).toNat = off := vg_u64_toNat_ofNat (by omega)
  have hLenNat : (UInt64.ofNat len).toNat = len := vg_u64_toNat_ofNat (by omega)
  have hAddNat : (UInt64.ofNat off + UInt64.ofNat len).toNat = off + len := by
    rw [UInt64.toNat_add, hOffNat, hLenNat]
    exact Nat.mod_eq_of_lt hLt64
  have hEnd := vg_range_endExclusive off len hLt64
  refine ⟨fun hIn => ?_, fun hOob => ?_⟩
  · have hNotGt : ¬ (UInt64.ofNat off + UInt64.ofNat len > sz.bytes) := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hAddNat]; omega
    unfold InitMask.isRangeInitialized InitMask.new
    rw [hEnd]
    simp only [Size.ofBytes, hNotGt, ↓reduceIte, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
    cases initAll <;> rfl
  · have hGt : UInt64.ofNat off + UInt64.ofNat len > sz.bytes := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hAddNat]; omega
    have hNotLt : ¬ (UInt64.ofNat off + UInt64.ofNat len < sz.bytes) := by
      rw [UInt64.lt_iff_toNat_lt, hAddNat]; omega
    have hSub : Size.sub ⟨UInt64.ofNat off + UInt64.ofNat len⟩ sz =
        .ok ⟨(UInt64.ofNat off + UInt64.ofNat len) - sz.bytes⟩ := by
      unfold Size.sub Size.ofBytes; simp [hNotLt]
    refine ⟨allocRange sz (Size.ofBytes ((UInt64.ofNat off + UInt64.ofNat len) - sz.bytes)), ?_⟩
    unfold InitMask.isRangeInitialized InitMask.new
    rw [hEnd]
    simp only [Size.ofBytes, hGt, ↓reduceIte, AllocRange.fromEndpoints, hSub, Except.mapError,
      bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, allocRange]

private theorem vg_fromUInt_u8 (b0 : UInt8) :
    Scalar.fromUInt (Prov := AnnealProv) (BitVec.ofNat 128 b0.toNat) (Size.ofBytes 1) =
      .ok (Scalar.fromScalarInt (ScalarInt.ofUInt8 b0)) := by
  have hlt : b0.toNat < 256 := b0.toFin.isLt
  have hEq : BitVec.zeroExtend 128 (BitVec.extractLsb 7 0 (BitVec.ofNat 128 b0.toNat)) =
      BitVec.ofNat 128 b0.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 128)]
  have hTrunc : Size.truncate (Size.ofBytes 1) (BitVec.ofNat 128 b0.toNat) =
      .ok (BitVec.ofNat 128 b0.toNat) := by
    unfold Size.truncate
    delta_miri_private Miri.ABI.Size [Miri.ABI.Size.integerWidth]
    simp only [Size.bits, Size.ofBytes, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
    exact congrArg Except.ok hEq
  unfold Scalar.fromUInt ScalarInt.tryFromUInt
  delta_miri_private Miri.Memory.ScalarInt [Miri.Memory.ScalarInt.truncated, Miri.Memory.ScalarInt.checkedWidth]
  rw [hTrunc]
  simp [ScalarInt.ofUInt8, Size.bits, Size.ofBytes, bind, Bind.bind, Except.bind,
    pure, Pure.pure, Except.pure, Except.mapError]

private theorem vg_fromUInt_u32 (v : Nat) (hv : v < 2 ^ 32) :
    Scalar.fromUInt (Prov := AnnealProv) (BitVec.ofNat 128 v) (Size.ofBytes 4) =
      .ok (Scalar.fromScalarInt (ScalarInt.ofUInt32 (UInt32.ofNat v))) := by
  have hEq : BitVec.zeroExtend 128 (BitVec.extractLsb 31 0 (BitVec.ofNat 128 v)) =
      BitVec.ofNat 128 v := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : v < 2 ^ 128), Nat.mod_eq_of_lt hv]
  have hTrunc : Size.truncate (Size.ofBytes 4) (BitVec.ofNat 128 v) =
      .ok (BitVec.ofNat 128 v) := by
    unfold Size.truncate
    delta_miri_private Miri.ABI.Size [Miri.ABI.Size.integerWidth]
    simp only [Size.bits, Size.ofBytes, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
    exact congrArg Except.ok hEq
  unfold Scalar.fromUInt ScalarInt.tryFromUInt
  delta_miri_private Miri.Memory.ScalarInt [Miri.Memory.ScalarInt.truncated, Miri.Memory.ScalarInt.checkedWidth]
  rw [hTrunc]
  simp [ScalarInt.ofUInt32, Size.bits, Size.ofBytes, Nat.mod_eq_of_lt hv,
    bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, Except.mapError]

private theorem except_range4_forIn {ε α : Type} (init : α)
    (f : Nat → α → Except ε (ForInStep α)) (a1 a2 a3 a4 : α)
    (h0 : f 0 init = .ok (.yield a1))
    (h1 : f 1 a1 = .ok (.yield a2))
    (h2 : f 2 a2 = .ok (.yield a3))
    (h3 : f 3 a3 = .ok (.yield a4)) :
    forIn ([:4] : Std.Legacy.Range) init f = .ok a4 := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  change forIn [0, 1, 2, 3] init f = .ok a4
  simp only [List.forIn_cons, List.forIn_nil, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure,
    h0, h1, h2, h3]

private theorem vg_readScalar_u8_ok (a : Allocation AnnealProv Unit) (off : Nat)
    (hLen : a.len = a.byteSize.bytes.toNat)
    (hProv : a.provenanceMap = ProvenanceMap.new)
    (hMask : a.initializationMask = InitMask.new a.byteSize true)
    (hLt64 : off + 1 < 2 ^ 64)
    (hIn : off + 1 ≤ a.byteSize.bytes.toNat) :
    let r := allocRange (Size.ofBytes (UInt64.ofNat off)) (Size.ofBytes (UInt64.ofNat 1))
    let slice := ((vgAllocRaw a).extract off (off + 1)).toList
    a.readScalar annealTargetDataLayout r false =
      .ok (Scalar.fromScalarInt (vgUintScalarInt .u8 (lmLeValue slice))) := by
  dsimp only
  have hInit := vg_initMask_new_isRangeInitialized a.byteSize true off 1 hLt64
  have hOk := hInit.1 hIn
  simp only [↓reduceIte] at hOk
  have hSl := vg_getBytesUnchecked_inbounds a hLen off 1 hIn
  have hRawSz : (vgAllocRaw a).size = a.byteSize.bytes.toNat := by
    rw [← vg_alloc_len_eq_raw_size]; exact hLen
  have hExSz1 : ((vgAllocRaw a).extract off (off + 1)).size = 1 := by
    rw [Array.size_extract, hRawSz]; omega
  obtain ⟨b0, hb0⟩ : ∃ b0, (vgAllocRaw a).extract off (off + 1) = #[b0] := by
    have hL : (((vgAllocRaw a).extract off (off + 1)).toList).length = 1 := by
      rw [Array.length_toList]; exact hExSz1
    match hEq : ((vgAllocRaw a).extract off (off + 1)).toList with
    | [x] => exact ⟨x, Array.toList_inj.mp hEq⟩
    | [] | _ :: _ :: _ => rw [hEq] at hL; simp at hL
  have hSc := vg_fromUInt_u8 b0
  have hU8Eq : UInt8.ofNat (b0.toNat + 256 * 0) = b0 := by
    apply UInt8.toNat_inj.mp; simp
  unfold Allocation.getBytesUnchecked at hSl
  rcases a with ⟨raw, sz, prov, mask, al, mut_, ex, nb⟩
  dsimp only [Allocation.initializationMask, Allocation.byteSize,
    Allocation.provenanceMap, vgAllocRaw] at hMask hProv hOk hSl hb0 ⊢
  subst hMask hProv
  rw [hb0] at hSl ⊢
  unfold Allocation.readScalar
  delta_miri_private Miri.Memory.Allocation [Miri.Memory.readTargetUInt, Miri.Memory.pointerSize]
  simp only [hOk, hSl, Except.mapError, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
  have h0 : 0 + b0.toNat * 1 = b0.toNat := by omega
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add,
    show (1 : Nat) > 16 ↔ False by decide, Bool.false_eq_true, ↓reduceIte,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil,
    List.getElem?_toArray, List.getElem?_cons_zero, annealTargetDataLayout,
    Nat.mul_zero, Nat.pow_zero, h0, beq_self_eq_true,
    show PointerProvenance.offsetIsAddr (Prov := AnnealProv) = true from rfl,
    bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure,
    show Size.ofBytes (UInt64.ofNat 1) = Size.ofBytes 1 from rfl,
    show (allocRange (Size.ofBytes (UInt64.ofNat off)) (Size.ofBytes 1)).size = Size.ofBytes 1 from rfl,
    hSc, lmLeValue, vgUintScalarInt, hU8Eq]

private theorem vg_readScalar_u32_ok (a : Allocation AnnealProv Unit) (off : Nat)
    (hLen : a.len = a.byteSize.bytes.toNat)
    (hProv : a.provenanceMap = ProvenanceMap.new)
    (hMask : a.initializationMask = InitMask.new a.byteSize true)
    (hLt64 : off + 4 < 2 ^ 64)
    (hIn : off + 4 ≤ a.byteSize.bytes.toNat) :
    let r := allocRange (Size.ofBytes (UInt64.ofNat off)) (Size.ofBytes (UInt64.ofNat 4))
    let slice := ((vgAllocRaw a).extract off (off + 4)).toList
    a.readScalar annealTargetDataLayout r false =
      .ok (Scalar.fromScalarInt (vgUintScalarInt .u32 (lmLeValue slice))) := by
  dsimp only
  have hInit := vg_initMask_new_isRangeInitialized a.byteSize true off 4 hLt64
  have hOk := hInit.1 hIn
  simp only [↓reduceIte] at hOk
  have hSl := vg_getBytesUnchecked_inbounds a hLen off 4 hIn
  have hRawSz : (vgAllocRaw a).size = a.byteSize.bytes.toNat := by
    rw [← vg_alloc_len_eq_raw_size]; exact hLen
  have hExSz4 : ((vgAllocRaw a).extract off (off + 4)).size = 4 := by
    rw [Array.size_extract, hRawSz]; omega
  obtain ⟨b0, b1, b2, b3, hbq⟩ :
      ∃ b0 b1 b2 b3, (vgAllocRaw a).extract off (off + 4) = #[b0, b1, b2, b3] := by
    have hL : (((vgAllocRaw a).extract off (off + 4)).toList).length = 4 := by
      rw [Array.length_toList]; exact hExSz4
    match hEq : ((vgAllocRaw a).extract off (off + 4)).toList with
    | [x0, x1, x2, x3] => exact ⟨x0, x1, x2, x3, Array.toList_inj.mp hEq⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      rw [hEq] at hL; simp at hL
  have h0 : b0.toNat < 256 := b0.toFin.isLt
  have h1 : b1.toNat < 256 := b1.toFin.isLt
  have h2 : b2.toNat < 256 := b2.toFin.isLt
  have h3 : b3.toNat < 256 := b3.toFin.isLt
  let v : Nat := b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * 0)))
  have hvEq : 0 + b0.toNat * 1 + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 = v := by
    dsimp only [v]; omega
  have hvLt : v < 2 ^ 32 := by dsimp only [v]; omega
  have hSc := vg_fromUInt_u32 v hvLt
  unfold Allocation.getBytesUnchecked at hSl
  rcases a with ⟨raw, sz, prov, mask, al, mut_, ex, nb⟩
  dsimp only [Allocation.initializationMask, Allocation.byteSize,
    Allocation.provenanceMap, vgAllocRaw] at hMask hProv hOk hSl hbq ⊢
  subst hMask hProv
  rw [hbq] at hSl ⊢
  unfold Allocation.readScalar
  rw [hOk]
  dsimp only [Except.mapError, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
  rw [hSl]
  dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
  simp only [Bool.false_eq_true, ↓reduceIte,
    show PointerProvenance.offsetIsAddr (Prov := AnnealProv) = true from rfl]
  delta_miri_private Miri.Memory.Allocation [Miri.Memory.readTargetUInt]
  have hSz4 : (#[b0, b1, b2, b3] : Array UInt8).size = 4 := rfl
  rw [hSz4]
  simp only [show (4 : Nat) > 16 ↔ False by decide, ↓reduceIte]
  dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
  conv =>
    lhs
    arg 2
    arg 2
    tactic =>
      exact except_range4_forIn 0 _
        (0 + b0.toNat * 1)
        (0 + b0.toNat * 1 + b1.toNat * 256)
        (0 + b0.toNat * 1 + b1.toNat * 256 + b2.toNat * 65536)
        (0 + b0.toNat * 1 + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)
        (by simp [annealTargetDataLayout])
        (by simp [annealTargetDataLayout])
        (by simp [annealTargetDataLayout])
        (by simp [annealTargetDataLayout])
  rw [hvEq]
  rw [show (allocRange (Size.ofBytes (UInt64.ofNat off)) (Size.ofBytes (UInt64.ofNat 4))).size = Size.ofBytes 4 from rfl]
  exact congrArg (Except.mapError AllocError.scalar) hSc

private theorem vg_readScalar_u8_u32_spec (a : Allocation AnnealProv Unit)
    (initAll : Bool) (u : LMUintTy) (off : Nat)
    (hLen : a.len = a.byteSize.bytes.toNat)
    (hProv : a.provenanceMap = ProvenanceMap.new)
    (hMask : a.initializationMask = InitMask.new a.byteSize initAll)
    (hLt64 : off + u.width < 2 ^ 64) :
    let r := allocRange (Size.ofBytes (UInt64.ofNat off)) (Size.ofBytes (UInt64.ofNat u.width))
    (a.byteSize.bytes.toNat < off + u.width →
      ∃ e, a.readScalar annealTargetDataLayout r false = .error e ∧
        ((∃ bad, e = .invalidUninitBytes bad) ∨ (∃ r' s', e = .outOfBounds r' s'))) ∧
    (off + u.width ≤ a.byteSize.bytes.toNat → initAll = false →
      ∃ bad, a.readScalar annealTargetDataLayout r false = .error (.invalidUninitBytes bad)) ∧
    (off + u.width ≤ a.byteSize.bytes.toNat → initAll = true →
      let slice := ((vgAllocRaw a).extract off (off + u.width)).toList
      a.readScalar annealTargetDataLayout r false =
        .ok (Scalar.fromScalarInt (vgUintScalarInt u (lmLeValue slice)))) := by
  dsimp only
  let r : AllocRange := allocRange (Size.ofBytes (UInt64.ofNat off)) (Size.ofBytes (UInt64.ofNat u.width))
  have hInit := vg_initMask_new_isRangeInitialized a.byteSize initAll off u.width hLt64
  refine ⟨fun hOob => ?_, fun hIn hF => ?_, fun hIn hT => ?_⟩
  · obtain ⟨bad, hBad⟩ := hInit.2 hOob
    rcases a with ⟨raw, sz, prov, mask, al, mut_, ex, nb⟩
    dsimp only [Allocation.initializationMask, Allocation.byteSize] at hMask hBad ⊢
    subst hMask
    refine ⟨.invalidUninitBytes (some ⟨r, bad⟩), ?_, Or.inl ⟨some ⟨r, bad⟩, rfl⟩⟩
    unfold Allocation.readScalar
    rw [show (InitMask.new sz initAll).isRangeInitialized r = .ok (.error bad) from hBad]
    rfl
  · subst hF
    have hErr := hInit.1 hIn
    simp only [Bool.false_eq_true, ↓reduceIte] at hErr
    rcases a with ⟨raw, sz, prov, mask, al, mut_, ex, nb⟩
    dsimp only [Allocation.initializationMask, Allocation.byteSize] at hMask hErr ⊢
    subst hMask
    refine ⟨some ⟨r, r⟩, ?_⟩
    unfold Allocation.readScalar
    rw [show (InitMask.new sz false).isRangeInitialized r = .ok (.error r) from hErr]
    rfl
  · subst hT
    cases u with
    | u8 => exact vg_readScalar_u8_ok a off hLen hProv hMask hLt64 hIn
    | u32 => exact vg_readScalar_u32_ok a off hLen hProv hMask hLt64 hIn

private theorem vg_uintScalar_toBitsOrPtr (u : LMUintTy) (v : Nat) (hv : v < 2 ^ (8 * u.width)) :
    (Scalar.fromScalarInt (Prov := AnnealProv) (vgUintScalarInt u v)).toBitsOrPtrInternal
        (Size.ofBytes (UInt64.ofNat u.width)) =
      .ok (.bits (BitVec.ofNat 128 v)) := by
  cases u with
  | u8 =>
    have hlt : v < 256 := by simpa [LMUintTy.width] using hv
    unfold Scalar.toBitsOrPtrInternal Scalar.fromScalarInt vgUintScalarInt ScalarInt.toBits ScalarInt.ofUInt8
    simp [LMUintTy.width, Nat.mod_eq_of_lt hlt, bind, Except.bind, pure, Except.pure, Except.mapError]
  | u32 =>
    have hlt : v < 2 ^ 32 := by simpa [LMUintTy.width] using hv
    unfold Scalar.toBitsOrPtrInternal Scalar.fromScalarInt vgUintScalarInt ScalarInt.toBits ScalarInt.ofUInt32
    simp [LMUintTy.width, Nat.mod_eq_of_lt hlt, bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem vg_writeScalar_u8_u32_spec (a : Allocation AnnealProv Unit)
    (u : LMUintTy) (off v : Nat)
    (hLen : a.len = a.byteSize.bytes.toNat)
    (hProv : a.provenanceMap = ProvenanceMap.new)
    (hMask : a.initializationMask = InitMask.new a.byteSize true)
    (hv : v < 2 ^ (8 * u.width))
    (hLt64 : off + u.width < 2 ^ 64) :
    let r := allocRange (Size.ofBytes (UInt64.ofNat off)) (Size.ofBytes (UInt64.ofNat u.width))
    let sc : Scalar AnnealProv := Scalar.fromScalarInt (vgUintScalarInt u v)
    (a.mutability = .Not →
      Allocation.writeScalar annealTargetDataLayout r sc a = .error .readOnlyAllocation a) ∧
    (a.mutability = .Mut → a.byteSize.bytes.toNat < off + u.width →
      ∃ r' s', Allocation.writeScalar annealTargetDataLayout r sc a = .error (.outOfBounds r' s') a) ∧
    (a.mutability = .Mut → off + u.width ≤ a.byteSize.bytes.toNat →
      ∃ a' : Allocation AnnealProv Unit,
        Allocation.writeScalar annealTargetDataLayout r sc a = .ok () a' ∧
        a'.byteSize = a.byteSize ∧
        a'.len = a.len ∧
        a'.mutability = .Mut ∧
        a'.provenanceMap = ProvenanceMap.new ∧
        a'.initializationMask = InitMask.new a.byteSize true ∧
        (vgAllocRaw a').toList =
          (vgAllocRaw a).toList.take off ++ lmLeBytes v u.width ++ (vgAllocRaw a).toList.drop (off + u.width)) := by
  dsimp only
  have hToBits := vg_uintScalar_toBitsOrPtr u v hv
  refine ⟨fun hRO => miri_alloc_writeScalar_readOnly_err _ _ _ a hRO, fun hMut hOob => ?_, fun hMut hIn => ?_⟩
  · obtain ⟨err, hErr, r', s', hEq⟩ := vg_getBytesUnchecked_oob a hLen off u.width hLt64 hOob
    subst hEq
    unfold Allocation.getBytesUnchecked at hErr
    refine ⟨r', s', ?_⟩
    rcases a with ⟨raw, sz, prov, mask, al, mut_, ex, nb⟩
    dsimp only [Allocation.mutability] at hMut hErr ⊢
    subst hMut
    unfold Allocation.writeScalar
    simp only [Id.run, bind, Bind.bind, pure, Pure.pure, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      show (allocRange (Size.ofBytes (UInt64.ofNat off)) (Size.ofBytes (UInt64.ofNat u.width))).size =
        Size.ofBytes (UInt64.ofNat u.width) from rfl,
      hToBits, hErr]
  · have hOffNat : (UInt64.ofNat off).toNat = off := vg_u64_toNat_ofNat (by omega)
    have hEnd := vg_range_endExclusive off u.width hLt64
    have hSl := vg_getBytesUnchecked_inbounds a hLen off u.width hIn
    have hSetM := vg_initMask_new_setRange_inbounds a.byteSize off u.width hIn
    have hToNat128 : (BitVec.ofNat 128 v).toNat = v := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by cases u <;> simp [LMUintTy.width] at hv <;> omega)
    have hRawSz : (vgAllocRaw a).size = a.byteSize.bytes.toNat := by
      rw [← vg_alloc_len_eq_raw_size]; exact hLen
    unfold Allocation.getBytesUnchecked at hSl
    rcases a with ⟨raw, sz, prov, mask, al, mut_, ex, nb⟩
    dsimp only [Allocation.mutability, Allocation.byteSize, Allocation.len, Allocation.provenanceMap,
      Allocation.initializationMask, vgAllocRaw] at hMut hLen hProv hMask hSl hRawSz hSetM hIn ⊢
    subst hMut hProv hMask
    have hClear := ProvenanceMap.clear_new (P := AnnealProv)
      (allocRange (Size.ofBytes (UInt64.ofNat off)) (Size.ofBytes (UInt64.ofNat u.width)))
      raw (Size.ofBytes 8) _ (by decide) hEnd
    cases u with
    | u8 =>
      have hSzNew : (raw.extract 0 off ++ #[UInt8.ofNat (v % 256)] ++ raw.extract (off + 1) raw.size).size =
          sz.bytes.toNat := by
        simp only [Array.size_append, Array.size_extract, List.size_toArray, List.length_cons,
          List.length_nil, Nat.zero_add, hRawSz]
        simp only [LMUintTy.width] at hIn
        omega
      have hListNew : (raw.extract 0 off ++ #[UInt8.ofNat (v % 256)] ++ raw.extract (off + 1) raw.size).toList =
          raw.toList.take off ++ lmLeBytes v 1 ++ raw.toList.drop (off + 1) := by
        simp only [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop,
          List.drop_zero, Nat.sub_zero, lmLeBytes,
          show (raw.toList.drop (off + 1)).take (raw.size - (off + 1)) = raw.toList.drop (off + 1) by
            rw [List.take_of_length_le]; simp]
      unfold Allocation.writeScalar
      delta_miri_private Miri.Memory.Allocation [Miri.Memory.targetUIntBytes, Miri.Memory.pointerSize]
      simp only [Id.run, bind, Bind.bind, pure, Pure.pure, Except.bind, Except.pure,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        show (allocRange (Size.ofBytes (UInt64.ofNat off)) (Size.ofBytes (UInt64.ofNat LMUintTy.u8.width))).size =
          Size.ofBytes (UInt64.ofNat LMUintTy.u8.width) from rfl,
        hToBits, hSl, hSetM,
        show Size.fromBits annealTargetDataLayout.pointerWidth.bits = Size.ofBytes 8 from rfl,
        hClear]
      simp only [LMUintTy.width, allocRange, Size.ofBytes, hOffNat, hToNat128,
        bind, Bind.bind, pure, Pure.pure, Except.bind, Except.pure,
        bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        show (UInt64.ofNat 1).toNat = 1 from rfl,
        show (UInt64.ofNat 1 > 16) ↔ False by decide,
        Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
        Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
        List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil,
        annealTargetDataLayout, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
        Array.push_empty, hSzNew]
      refine ⟨_, rfl, rfl, by simpa [Allocation.len, hRawSz] using hSzNew, rfl, rfl, rfl, hListNew⟩
    | u32 =>
      have hData4 :
          #[UInt8.ofNat (v % 256), UInt8.ofNat (v / 256 % 256),
            UInt8.ofNat (v / 65536 % 256), UInt8.ofNat (v / 16777216 % 256)] =
          (lmLeBytes v 4).toArray := by
        apply Array.toList_inj.mp
        simp [lmLeBytes, Nat.div_div_eq_div_mul]
      have hSzNew : (raw.extract 0 off ++ (lmLeBytes v 4).toArray ++ raw.extract (off + 4) raw.size).size =
          sz.bytes.toNat := by
        simp only [Array.size_append, Array.size_extract, List.size_toArray, lmLeBytes_length, hRawSz]
        simp only [LMUintTy.width] at hIn
        omega
      have hListNew : (raw.extract 0 off ++ (lmLeBytes v 4).toArray ++ raw.extract (off + 4) raw.size).toList =
          raw.toList.take off ++ lmLeBytes v 4 ++ raw.toList.drop (off + 4) := by
        simp only [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop,
          List.drop_zero, Nat.sub_zero, 
          show (raw.toList.drop (off + 4)).take (raw.size - (off + 4)) = raw.toList.drop (off + 4) by
            rw [List.take_of_length_le]; simp]
      unfold Allocation.writeScalar
      delta_miri_private Miri.Memory.Allocation [Miri.Memory.targetUIntBytes, Miri.Memory.pointerSize]
      simp only [Id.run, bind, Bind.bind, pure, Pure.pure, Except.bind, Except.pure,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        show (allocRange (Size.ofBytes (UInt64.ofNat off)) (Size.ofBytes (UInt64.ofNat LMUintTy.u32.width))).size =
          Size.ofBytes (UInt64.ofNat LMUintTy.u32.width) from rfl,
        hToBits, hSl, hSetM,
        show Size.fromBits annealTargetDataLayout.pointerWidth.bits = Size.ofBytes 8 from rfl,
        hClear]
      have hPush4 : ∀ a b c d : UInt8,
          (((((#[] : Array UInt8).push a).push b).push c).push d) = #[a, b, c, d] := fun _ _ _ _ => rfl
      simp only [LMUintTy.width, allocRange, Size.ofBytes, hOffNat, hToNat128,
        bind, Bind.bind, pure, Pure.pure, Except.bind, Except.pure,
        bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        show (UInt64.ofNat 4).toNat = 4 from rfl,
        show (UInt64.ofNat 4 > 16) ↔ False by decide,
        Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
        Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
        List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil,
        annealTargetDataLayout,
        show 2 ^ (8 * 0) = 1 from rfl, show 2 ^ (8 * 1) = 256 from rfl,
        show 2 ^ (8 * 2) = 65536 from rfl, show 2 ^ (8 * 3) = 16777216 from rfl,
        Nat.div_one, hPush4, hData4, hSzNew]
      refine ⟨_, rfl, rfl, by simpa [Allocation.len, hRawSz] using hSzNew, rfl, rfl, rfl, hListNew⟩

private def vgSetList (start : Nat) (byte : UInt8) : List Nat → Array UInt8 → Array UInt8
  | [], bytes => bytes
  | offset :: rest, bytes =>
    if h : start + offset < bytes.size then
      vgSetList start byte rest (bytes.set (start + offset) byte h)
    else
      bytes

private theorem vgSetList_spec (start : Nat) (byte : UInt8) :
    ∀ (m k : Nat) (bytes : Array UInt8),
      start + (k + m) ≤ bytes.size →
      (vgSetList start byte (List.range' k m) bytes).size = bytes.size ∧
      (vgSetList start byte (List.range' k m) bytes).toList =
        bytes.toList.take (start + k) ++ List.replicate m byte ++ bytes.toList.drop (start + k + m) := by
  intro m
  induction m with
  | zero =>
    intro k bytes _
    refine ⟨rfl, ?_⟩
    simp [vgSetList, List.take_append_drop]
  | succ m ih =>
    intro k bytes hIn
    have hLt : start + k < bytes.size := by omega
    rw [List.range'_succ]
    simp only [vgSetList, hLt, ↓reduceDIte]
    obtain ⟨hSz, hList⟩ := ih (k + 1) (bytes.set (start + k) byte hLt) (by simp; omega)
    refine ⟨by rw [hSz, Array.size_set], ?_⟩
    rw [hList, Array.toList_set]
    have hTake : (bytes.toList.set (start + k) byte).take (start + (k + 1)) =
        bytes.toList.take (start + k) ++ [byte] := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        by_cases hlt : i < start + k
        · rw [List.getElem_take, List.getElem_set_ne (by omega : start + k ≠ i),
              List.getElem_append_left (by simp; omega), List.getElem_take]
        · have hiEq : i = start + k := by simp at hi1; omega
          subst hiEq
          rw [List.getElem_take, List.getElem_set_self,
              List.getElem_append_right (by simp; omega)]
          simp [show start + k - min (start + k) bytes.size = 0 by omega]
    have hDrop : (bytes.toList.set (start + k) byte).drop (start + (k + 1) + m) =
        bytes.toList.drop (start + k + (m + 1)) := by
      rw [show start + (k + 1) + m = start + k + (m + 1) by omega]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp [List.getElem_drop, List.getElem_set_ne (by omega : start + k ≠ start + k + (m + 1) + i)]
    rw [hTake, hDrop, List.replicate_succ]
    simp [List.append_assoc]

private def vgLoopFallback {P E : Type} (start : Nat) (byte : UInt8)
    (cleared : Allocation P E) :
    List Nat →
    Option (EStateM.Result AllocError (Allocation P E) Unit) × Array UInt8 →
    Option (EStateM.Result AllocError (Allocation P E) Unit) × Array UInt8
  | [], s => s
  | offset :: rest, s =>
    if h : start + offset < s.snd.size then
      vgLoopFallback start byte cleared rest (none, s.snd.set (start + offset) byte h)
    else
      (some (.error (.invalidSliceEndpoints start (start + offset + 1) s.snd.size) cleared), s.snd)

private theorem vgForIn_eq_fallback {P E : Type} (start : Nat) (byte : UInt8)
    (cleared : Allocation P E) (l : List Nat)
    (s : Option (EStateM.Result AllocError (Allocation P E) Unit) × Array UInt8) :
    forIn (m := Id) l s
      (fun offset __s =>
        if h : start + offset < __s.snd.size then
          ForInStep.yield (none, __s.snd.set (start + offset) byte h)
        else
          ForInStep.done
            (some (EStateM.Result.error
              (.invalidSliceEndpoints start (start + offset + 1) __s.snd.size) cleared), __s.snd)) =
      vgLoopFallback start byte cleared l s := by
  induction l generalizing s with
  | nil => rfl
  | cons offset rest ih =>
    rw [List.forIn_cons]
    by_cases h : start + offset < s.snd.size
    · simp only [vgLoopFallback, h, ↓reduceDIte, ih]; rfl
    · simp only [vgLoopFallback, h, ↓reduceDIte]; rfl

private theorem vgFallback_eq_setList {P E : Type} (start : Nat) (byte : UInt8)
    (cleared : Allocation P E) :
    ∀ (m k : Nat) (bytes : Array UInt8),
      start + (k + m) ≤ bytes.size →
      vgLoopFallback start byte cleared (List.range' k m) (none, bytes) =
        (none, vgSetList start byte (List.range' k m) bytes) := by
  intro m
  induction m with
  | zero => intro k bytes _; rfl
  | succ m ih =>
    intro k bytes hIn
    have hLt : start + k < bytes.size := by omega
    rw [List.range'_succ]
    simp only [vgLoopFallback, vgSetList, hLt, ↓reduceDIte]
    exact ih (k + 1) (bytes.set (start + k) byte hLt) (by simp; omega)

private theorem vg_writeRepeatedByte_spec (a : Allocation AnnealProv Unit)
    (off : Nat) (byte : UInt8) (cnt : Nat)
    (hLen : a.len = a.byteSize.bytes.toNat)
    (hProv : a.provenanceMap = ProvenanceMap.new)
    (hMask : a.initializationMask = InitMask.new a.byteSize true)
    (hLt64 : off + cnt < 2 ^ 64) :
    let startSz := Size.ofBytes (UInt64.ofNat off)
    let cntU64 := UInt64.ofNat cnt
    (a.byteSize.bytes.toNat < off + cnt →
      ∃ r' s', Allocation.writeRepeatedByte startSz byte cntU64 (Size.ofBytes 8) a =
        .error (.outOfBounds r' s') a) ∧
    (off + cnt ≤ a.byteSize.bytes.toNat → cnt = 0 →
      Allocation.writeRepeatedByte startSz byte cntU64 (Size.ofBytes 8) a = .ok () a) ∧
    (off + cnt ≤ a.byteSize.bytes.toNat → 0 < cnt → a.mutability = .Not →
      Allocation.writeRepeatedByte startSz byte cntU64 (Size.ofBytes 8) a =
        .error .readOnlyAllocation a) ∧
    (off + cnt ≤ a.byteSize.bytes.toNat → 0 < cnt → a.mutability = .Mut →
      ∃ a' : Allocation AnnealProv Unit,
        Allocation.writeRepeatedByte startSz byte cntU64 (Size.ofBytes 8) a = .ok () a' ∧
        a'.byteSize = a.byteSize ∧
        a'.len = a.len ∧
        a'.mutability = .Mut ∧
        a'.provenanceMap = ProvenanceMap.new ∧
        a'.initializationMask = InitMask.new a.byteSize true ∧
        (vgAllocRaw a').toList =
          (vgAllocRaw a).toList.take off ++ List.replicate cnt byte ++ (vgAllocRaw a).toList.drop (off + cnt)) := by
  dsimp only
  have hOffNat : (UInt64.ofNat off).toNat = off := vg_u64_toNat_ofNat (by omega)
  have hCntNat : (UInt64.ofNat cnt).toNat = cnt := vg_u64_toNat_ofNat (by omega)
  have hEnd := vg_range_endExclusive off cnt hLt64
  refine ⟨fun hOob => ?_, fun hIn h0 => ?_, fun hIn hPos hRO => ?_, fun hIn hPos hMut => ?_⟩
  · obtain ⟨err, hErr, r', s', hEq⟩ := vg_getBytesUnchecked_oob a hLen off cnt hLt64 hOob
    subst hEq
    refine ⟨r', s', ?_⟩
    unfold Allocation.getBytesUnchecked at hErr
    unfold Allocation.writeRepeatedByte
    simp only [Id.run, pure, Pure.pure, hErr]
  · subst h0
    have hSl := vg_getBytesUnchecked_inbounds a hLen off 0 hIn
    unfold Allocation.getBytesUnchecked at hSl
    unfold Allocation.writeRepeatedByte
    simp only [Id.run, bind, Bind.bind, pure, Pure.pure, hSl]
    rfl
  · have hSl := vg_getBytesUnchecked_inbounds a hLen off cnt hIn
    have hNe : UInt64.ofNat cnt ≠ 0 := by
      intro h; have := congrArg UInt64.toNat h; rw [hCntNat] at this; simp at this; omega
    exact (miri_alloc_writeRepeatedByte_readOnly_err (Size.ofBytes (UInt64.ofNat off)) byte
      (UInt64.ofNat cnt) (Size.ofBytes 8) a hRO ⟨_, hSl⟩).1 hNe
  · have hSl := vg_getBytesUnchecked_inbounds a hLen off cnt hIn
    have hSetM := vg_initMask_new_setRange_inbounds a.byteSize off cnt hIn
    have hCntNz : (UInt64.ofNat cnt == 0) = false := by
      cases hb : (UInt64.ofNat cnt == 0)
      · rfl
      · have := eq_of_beq hb; have := congrArg UInt64.toNat this; rw [hCntNat] at this; simp at this; omega
    have hRawSz : (vgAllocRaw a).size = a.byteSize.bytes.toNat := by
      rw [← vg_alloc_len_eq_raw_size]; exact hLen
    unfold Allocation.getBytesUnchecked at hSl
    rcases a with ⟨raw, sz, prov, mask, al, mut_, ex, nb⟩
    dsimp only [Allocation.mutability, Allocation.byteSize, Allocation.len, Allocation.provenanceMap,
      Allocation.initializationMask, vgAllocRaw] at hMut hLen hProv hMask hSl hRawSz hSetM hIn ⊢
    subst hMut hProv hMask
    have hClear := ProvenanceMap.clear_new (P := AnnealProv)
      (allocRange (Size.ofBytes (UInt64.ofNat off)) (Size.ofBytes (UInt64.ofNat cnt)))
      raw (Size.ofBytes 8) _ (by decide) hEnd
    obtain ⟨hSzNew, hListNew⟩ := vgSetList_spec off byte cnt 0 raw (by omega)
    have hFall : ∀ (cl : Allocation AnnealProv Unit),
        vgLoopFallback off byte cl (List.range' 0 cnt) (none, raw) =
        (none, vgSetList off byte (List.range' 0 cnt) raw) :=
      fun cl => vgFallback_eq_setList off byte cl cnt 0 raw (by rw [hRawSz]; omega)
    unfold Allocation.writeRepeatedByte
    delta_miri_private Miri.Memory.Allocation [Miri.Memory.Allocation.setInitialization]
    simp only [Id.run, bind, Bind.bind, pure, Pure.pure, Except.bind, Except.pure, Except.mapError,
      hSl, hCntNz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hSetM, hClear]
    simp only [Size.ofBytes, hOffNat, hCntNat,
      Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
      vgForIn_eq_fallback, hFall]
    refine ⟨?a', ?hEq, ?hSz, ?hLen, ?hMut', ?hProv', ?hMask', ?hRaw'⟩
    case hEq => rfl
    case hSz => rfl
    case hLen => simpa [Allocation.len, hRawSz] using hSzNew
    case hMut' => rfl
    case hProv' => rfl
    case hMask' => rfl
    case hRaw' => simpa [vgAllocRaw, Nat.add_zero] using hListNew

private theorem vg_prov_prepareCopy_new (off total : Nat) (data : Array UInt8)
    (hLt64 : off + total < 2 ^ 64) :
    ProvenanceMap.prepareCopy (ProvenanceMap.new (Prov := AnnealProv))
      (allocRange (Size.ofBytes (UInt64.ofNat off)) (Size.ofBytes (UInt64.ofNat total)))
      data (Size.ofBytes 8) = .ok ⟨#[], #[]⟩ := by
  have hOffNat : (UInt64.ofNat off).toNat = off := vg_u64_toNat_ofNat (by omega)
  have hTotNat : (UInt64.ofNat total).toNat = total := vg_u64_toNat_ofNat (by omega)
  have hAddNat : (UInt64.ofNat off + UInt64.ofNat total).toNat = off + total := by
    rw [UInt64.toNat_add, hOffNat, hTotNat]; exact Nat.mod_eq_of_lt hLt64
  have hEnd := vg_range_endExclusive off total hLt64
  have hrp : ∀ s : Size,
      ProvenanceMap.rangePtrs (ProvenanceMap.new (Prov := AnnealProv)) (allocRange s Size.ZERO) (Size.ofBytes 8) =
        .ok #[] := by
    intro s
    have h0 : (allocRange s Size.ZERO).endExclusive = .ok s := by
      unfold AllocRange.endExclusive AllocRange.end Size.add allocRange Size.ZERO Size.ofBytes
      simp [UInt64.add_zero, UInt64.lt_irrefl, Except.mapError]
    unfold ProvenanceMap.rangePtrs ProvenanceMap.new
    delta_miri_private Miri.Memory.ProvenanceMap [Miri.Memory.ProvenanceMap.adjustedStart,
      Miri.Memory.ProvenanceMap.rangeEnd, Miri.Memory.ProvenanceMap.rangeEntries]
    simp [h0, Size.ofBytes, Except.mapError, bind, Except.bind, pure, Except.pure]
  unfold ProvenanceMap.prepareCopy
  delta_miri_private Miri.Memory.ProvenanceMap [Miri.Memory.ProvenanceMap.rangeEnd,
    Miri.Memory.ProvenanceMap.rangeEntries, Miri.Memory.ProvenanceMap.subtractSize]
  simp only [show (Size.ofBytes 8).bytes == 0 ↔ False by decide, ↓reduceIte,
    hEnd, Except.mapError, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
  by_cases hge8 : (UInt64.ofNat total) ≥ 8
  · have hNotLt7 : ¬ (UInt64.ofNat off + UInt64.ofNat total < 7) := by
      have h8 : 8 ≤ total := by
        have := (UInt64.le_iff_toNat_le.mp hge8); rw [hTotNat] at this; exact this
      rw [UInt64.lt_iff_toNat_lt, hAddNat]; change ¬ (off + total < 7); omega
    have hSub : Size.sub ⟨UInt64.ofNat off + UInt64.ofNat total⟩ ⟨8 - 1⟩ =
        .ok (Size.ofBytes ((UInt64.ofNat off + UInt64.ofNat total) - 7)) := by
      unfold Size.sub Size.ofBytes; simp [show (8 : UInt64) - 1 = 7 from rfl, hNotLt7]
    simp only [allocRange, Size.ofBytes, hge8, ↓reduceIte, hSub, 
      pure, Pure.pure, Except.pure,
      ProvenanceMap.new, Array.filter_empty, List.forIn_toArray, List.forIn_nil]
    erw [hrp _, hrp _]
    rfl
  · simp only [allocRange, Size.ofBytes, hge8, ↓reduceIte]
    erw [hrp _, hrp _]
    rfl

private theorem vg_initMask_prepareCopy_true (sz : Size) (off total : Nat)
    (hPos : 0 < total) (hIn : off + total ≤ sz.bytes.toNat) :
    (InitMask.new sz true).prepareCopy
      (allocRange (Size.ofBytes (UInt64.ofNat off)) (Size.ofBytes (UInt64.ofNat total))) =
      .ok ⟨true, #[UInt64.ofNat total]⟩ := by
  have h64 : sz.bytes.toNat < 2 ^ 64 := by simpa [UInt64.size] using sz.bytes.toNat_lt_size
  have hOffNat : (UInt64.ofNat off).toNat = off := vg_u64_toNat_ofNat (by omega)
  have hTotNat : (UInt64.ofNat total).toNat = total := vg_u64_toNat_ofNat (by omega)
  have hAddNat : (UInt64.ofNat off + UInt64.ofNat total).toNat = off + total := by
    rw [UInt64.toNat_add, hOffNat, hTotNat]; exact Nat.mod_eq_of_lt (by omega)
  have hEnd := vg_range_endExclusive off total (by omega)
  have hNz : (UInt64.ofNat total == 0) = false := by
    cases hb : (UInt64.ofNat total == 0)
    · rfl
    · have := congrArg UInt64.toNat (eq_of_beq hb); rw [hTotNat] at this; simp at this; omega
  have hNotOob : ¬ (UInt64.ofNat off + UInt64.ofNat total > sz.bytes) := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hAddNat]; omega
  have hLtSf : UInt64.ofNat off < UInt64.ofNat off + UInt64.ofNat total := by
    rw [UInt64.lt_iff_toNat_lt, hOffNat, hAddNat]; omega
  have hNotGtSf : ¬ (UInt64.ofNat off > UInt64.ofNat off + UInt64.ofNat total) := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hOffNat, hAddNat]; omega
  have hNotLeFs : ¬ (UInt64.ofNat off + UInt64.ofNat total ≤ UInt64.ofNat off) := by
    rw [UInt64.le_iff_toNat_le, hOffNat, hAddNat]; omega
  have hSubU64 : (UInt64.ofNat off + UInt64.ofNat total) - UInt64.ofNat off = UInt64.ofNat total := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hLtSf), hAddNat, hOffNat, hTotNat]; omega
  have hNotGe : ¬ ((UInt64.ofNat off).toNat ≥ (UInt64.ofNat off + UInt64.ofNat total).toNat) := by
    rw [hOffNat, hAddNat]; omega
  have hCond0 : (decide (UInt64.ofNat off > UInt64.ofNat off + UInt64.ofNat total) ||
      decide (UInt64.ofNat off + UInt64.ofNat total > sz.bytes)) = false := by
    simp [hNotGtSf, hNotOob]
  have hCond1 : (decide (UInt64.ofNat off + UInt64.ofNat total > UInt64.ofNat off + UInt64.ofNat total) ||
      decide (UInt64.ofNat off + UInt64.ofNat total > sz.bytes)) = false := by
    simp [gt_iff_lt, UInt64.lt_irrefl, hNotOob]
  have hIter0 : (InitChunkIter.mk (InitMask.new sz true) true
      ⟨UInt64.ofNat off⟩ ⟨UInt64.ofNat off + UInt64.ofNat total⟩).next? =
      .ok (some (.Init ⟨UInt64.ofNat off⟩ ⟨UInt64.ofNat off + UInt64.ofNat total⟩,
        ⟨InitMask.new sz true, false,
          ⟨UInt64.ofNat off + UInt64.ofNat total⟩, ⟨UInt64.ofNat off + UInt64.ofNat total⟩⟩)) := by
    unfold InitChunkIter.next? InitMask.new
    delta_miri_private Miri.Memory.InitMask [Miri.Memory.sizeBytes]
    simp only [hCond0, hNotGe, hNotLeFs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, Bool.not_true]
  have hIter1 : (InitChunkIter.mk (InitMask.new sz true) false
      ⟨UInt64.ofNat off + UInt64.ofNat total⟩ ⟨UInt64.ofNat off + UInt64.ofNat total⟩).next? = .ok none := by
    unfold InitChunkIter.next? InitMask.new
    delta_miri_private Miri.Memory.InitMask [Miri.Memory.sizeBytes]
    simp only [hCond1, Bool.false_eq_true, ↓reduceIte,
      ge_iff_le, Nat.le_refl, pure, Pure.pure, Except.pure]
  obtain ⟨k, rfl⟩ : ∃ k, total = k + 1 := ⟨total - 1, by omega⟩
  have hFuel : (UInt64.ofNat off + UInt64.ofNat (k + 1)).toNat - (UInt64.ofNat off).toNat + 1 = k + 2 := by
    rw [hAddNat, hOffNat]; omega
  have hChunks : InitMask.collectChunks
      ⟨InitMask.new sz true, true, ⟨UInt64.ofNat off⟩, ⟨UInt64.ofNat off + UInt64.ofNat (k + 1)⟩⟩ =
      .ok #[.Init ⟨UInt64.ofNat off⟩ ⟨UInt64.ofNat off + UInt64.ofNat (k + 1)⟩] := by
    unfold InitMask.collectChunks
    delta_miri_private Miri.Memory.InitMask [Miri.Memory.sizeBytes, Miri.Memory.InitMask.collectChunksAux,
      Miri.Memory.InitMask.collectChunksAux._unary]
    rw [hFuel, WellFounded.Nat.fix_eq]
    dsimp only
    rw [hIter0]
    simp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
    rw [WellFounded.Nat.fix_eq]
    dsimp only
    rw [hIter1]
    rfl
  have hCr : (InitChunk.Init ⟨UInt64.ofNat off⟩ ⟨UInt64.ofNat off + UInt64.ofNat (k + 1)⟩).range =
      .ok ⟨⟨UInt64.ofNat off⟩, ⟨UInt64.ofNat (k + 1)⟩⟩ := by
    unfold InitChunk.range AllocRange.fromEndpoints Size.sub
    simp only [hNotGtSf, ↓reduceIte, hSubU64, Except.mapError, bind, Except.bind,
      pure, Except.pure, Size.ofBytes]
  unfold InitMask.prepareCopy InitMask.rangeAsInitChunks
  rw [hEnd]
  simp only [allocRange, Size.ofBytes, InitMask.new, hNz, Bool.false_eq_true, ↓reduceIte,
    hNotOob, hLtSf, InitMask.get, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
  erw [hChunks]
  simp only [List.forIn_toArray, List.forIn_cons, List.forIn_nil, hCr,
    InitChunk.isInit, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
  rfl

private theorem vg_initMask_applyCopy_true (sz : Size) (off total : Nat)
    (hPos : 0 < total) (hIn : off + total ≤ sz.bytes.toNat) :
    (InitMask.new sz true).applyCopy
      ⟨true, #[UInt64.ofNat total]⟩
      (allocRange (Size.ofBytes (UInt64.ofNat off)) (Size.ofBytes (UInt64.ofNat total))) 1 =
      .ok (InitMask.new sz true) := by
  have h64 : sz.bytes.toNat < 2 ^ 64 := by simpa [UInt64.size] using sz.bytes.toNat_lt_size
  have hTotNat : (UInt64.ofNat total).toNat = total := vg_u64_toNat_ofNat (by omega)
  have hNz : (UInt64.ofNat total == 0) = false := by
    cases hb : (UInt64.ofNat total == 0)
    · rfl
    · have := congrArg UInt64.toNat (eq_of_beq hb); rw [hTotNat] at this; simp at this; omega
  have hAny : (#[UInt64.ofNat total].isEmpty || #[UInt64.ofNat total].any (· == 0)) = false := by
    simp [hNz]
  have hMul : Size.mul (Size.ofBytes (UInt64.ofNat total)) 1 = .ok (Size.ofBytes (UInt64.ofNat total)) := by
    unfold Size.mul Size.ofBytes
    simp [UInt64.mul_one]
  unfold InitMask.applyCopy
  erw [hAny]
  simp only [Bool.false_eq_true, ↓reduceIte, List.size_toArray, List.length_cons,
    List.length_nil, Nat.zero_add, Nat.le_refl, allocRange, hMul,
    Except.mapError, bind, Except.bind]
  exact vg_initMask_new_setRange_inbounds sz off total hIn

private theorem vg_prov_applyCopy_empty (r : AllocRange) :
    ProvenanceMap.applyCopy (Prov := AnnealProv) ⟨#[], #[]⟩ r 1 ProvenanceMap.new =
      .ok () ProvenanceMap.new := rfl

private theorem vg_copy_spec (a : Allocation AnnealProv Unit)
    (srcOff dstOff cnt : Nat) (nonoverlapping : Bool)
    (hLen : a.len = a.byteSize.bytes.toNat)
    (hProv : a.provenanceMap = ProvenanceMap.new)
    (hMask : a.initializationMask = InitMask.new a.byteSize true)
    (hPos : 0 < cnt)
    (hSrcLt64 : srcOff + cnt < 2 ^ 64)
    (hDstLt64 : dstOff + cnt < 2 ^ 64) :
    let srcR := allocRange (Size.ofBytes (UInt64.ofNat srcOff)) (Size.ofBytes (UInt64.ofNat cnt))
    let dstS := Size.ofBytes (UInt64.ofNat dstOff)
    (a.byteSize.bytes.toNat < srcOff + cnt ∨ a.byteSize.bytes.toNat < dstOff + cnt →
      ∃ e a', Allocation.copy a srcR dstS (Size.ofBytes 8) true nonoverlapping a = .error e a' ∧
        (∃ r' s', e = .outOfBounds r' s')) ∧
    (srcOff + cnt ≤ a.byteSize.bytes.toNat → dstOff + cnt ≤ a.byteSize.bytes.toNat →
      a.mutability = .Not →
      ∃ a', Allocation.copy a srcR dstS (Size.ofBytes 8) true nonoverlapping a =
        .error .readOnlyAllocation a') ∧
    (srcOff + cnt ≤ a.byteSize.bytes.toNat → dstOff + cnt ≤ a.byteSize.bytes.toNat →
      a.mutability = .Mut → nonoverlapping = true →
      srcOff < dstOff + cnt ∧ dstOff < srcOff + cnt →
      ∃ a', Allocation.copy a srcR dstS (Size.ofBytes 8) true nonoverlapping a =
        .error .copyRangesOverlap a') ∧
    (srcOff + cnt ≤ a.byteSize.bytes.toNat → dstOff + cnt ≤ a.byteSize.bytes.toNat →
      a.mutability = .Mut →
      (nonoverlapping = false ∨ srcOff + cnt ≤ dstOff ∨ dstOff + cnt ≤ srcOff) →
      ∃ a' : Allocation AnnealProv Unit,
        Allocation.copy a srcR dstS (Size.ofBytes 8) true nonoverlapping a = .ok () a' ∧
        a'.byteSize = a.byteSize ∧
        a'.len = a.len ∧
        a'.mutability = .Mut ∧
        a'.provenanceMap = ProvenanceMap.new ∧
        a'.initializationMask = InitMask.new a.byteSize true ∧
        (vgAllocRaw a').toList =
          (vgAllocRaw a).toList.take dstOff ++
          ((vgAllocRaw a).toList.drop srcOff).take cnt ++
          (vgAllocRaw a).toList.drop (dstOff + cnt)) := by
  dsimp only
  have hSrcOffNat : (UInt64.ofNat srcOff).toNat = srcOff := vg_u64_toNat_ofNat (by omega)
  have hDstOffNat : (UInt64.ofNat dstOff).toNat = dstOff := vg_u64_toNat_ofNat (by omega)
  have hCntNat : (UInt64.ofNat cnt).toNat = cnt := vg_u64_toNat_ofNat (by omega)
  have hSrcAddNat : (UInt64.ofNat srcOff + UInt64.ofNat cnt).toNat = srcOff + cnt := by
    rw [UInt64.toNat_add, hSrcOffNat, hCntNat]; exact Nat.mod_eq_of_lt hSrcLt64
  have hDstAddNat : (UInt64.ofNat dstOff + UInt64.ofNat cnt).toNat = dstOff + cnt := by
    rw [UInt64.toNat_add, hDstOffNat, hCntNat]; exact Nat.mod_eq_of_lt hDstLt64
  have hEndSrc := vg_range_endExclusive srcOff cnt hSrcLt64
  have hEndDst := vg_range_endExclusive dstOff cnt hDstLt64
  have hMul : Size.mul (Size.ofBytes (UInt64.ofNat cnt)) 1 = .ok (Size.ofBytes (UInt64.ofNat cnt)) := by
    unfold Size.mul Size.ofBytes
    simp [UInt64.mul_one]
  have hCntNz : (UInt64.ofNat cnt == 0) = false := by
    cases hb : (UInt64.ofNat cnt == 0)
    · rfl
    · have := congrArg UInt64.toNat (eq_of_beq hb); rw [hCntNat] at this; simp at this; omega
  refine ⟨fun hOob => ?_, fun hInS hInD hRO => ?_, fun hInS hInD hMut hNo hOv => ?_,
    fun hInS hInD hMut hSafe => ?_⟩
  · by_cases hS : a.byteSize.bytes.toNat < srcOff + cnt
    · obtain ⟨err, hErr, r', s', hEq⟩ := vg_getBytesUnchecked_oob a hLen srcOff cnt hSrcLt64 hS
      subst hEq
      unfold Allocation.getBytesUnchecked at hErr
      refine ⟨_, a, ?_, ⟨r', s', rfl⟩⟩
      unfold Allocation.copy Allocation.copyRepeatedly
      simp only [Id.run, pure, Pure.pure, hErr]
    · have hD : a.byteSize.bytes.toNat < dstOff + cnt := by omega
      have hSlS := vg_getBytesUnchecked_inbounds a hLen srcOff cnt (by omega)
      obtain ⟨err, hErr, r', s', hEq⟩ := vg_getBytesUnchecked_oob a hLen dstOff cnt hDstLt64 hD
      subst hEq
      unfold Allocation.getBytesUnchecked at hSlS hErr
      refine ⟨_, a, ?_, ⟨r', s', rfl⟩⟩
      unfold Allocation.copy Allocation.copyRepeatedly
      simp only [Id.run, bind, Bind.bind, pure, Pure.pure, hSlS]
      erw [hMul]
      simp only [hErr]
  · have hSlS := vg_getBytesUnchecked_inbounds a hLen srcOff cnt hInS
    have hSlD := vg_getBytesUnchecked_inbounds a hLen dstOff cnt hInD
    have hProvP := vg_prov_prepareCopy_new srcOff cnt (vgAllocRaw a) hSrcLt64
    have hMaskP := vg_initMask_prepareCopy_true a.byteSize srcOff cnt hPos hInS
    unfold Allocation.getBytesUnchecked at hSlS hSlD
    rcases a with ⟨raw, sz, prov, mask, al, mut_, ex, nb⟩
    dsimp only [Allocation.mutability, Allocation.byteSize, Allocation.len, Allocation.provenanceMap,
      Allocation.initializationMask, vgAllocRaw] at hRO hLen hProv hMask hSlS hSlD hProvP hMaskP ⊢
    subst hRO hProv hMask
    unfold Allocation.copy Allocation.copyRepeatedly
    delta_miri_private Miri.Memory.Allocation [Miri.Memory.Allocation.prepareForOverwrite]
    simp only [Id.run, bind, Bind.bind, pure, Pure.pure, hSlS]
    rw [show Size.mul (allocRange (Size.ofBytes (UInt64.ofNat srcOff)) (Size.ofBytes (UInt64.ofNat cnt))).size 1 =
      .ok (Size.ofBytes (UInt64.ofNat cnt)) from hMul]
    simp only [hSlD, hProvP, hMaskP,
      show (allocRange (Size.ofBytes (UInt64.ofNat dstOff)) (Size.ofBytes (UInt64.ofNat cnt))).size.bytes =
        UInt64.ofNat cnt from rfl,
      hCntNz, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  · subst hNo
    have hSlS := vg_getBytesUnchecked_inbounds a hLen srcOff cnt hInS
    have hSlD := vg_getBytesUnchecked_inbounds a hLen dstOff cnt hInD
    have hProvP := vg_prov_prepareCopy_new srcOff cnt (vgAllocRaw a) hSrcLt64
    have hMaskP := vg_initMask_prepareCopy_true a.byteSize srcOff cnt hPos hInS
    have hMaskS := vg_initMask_new_setRange_inbounds a.byteSize dstOff cnt hInD
    have hOv1 : UInt64.ofNat srcOff < UInt64.ofNat dstOff + UInt64.ofNat cnt := by
      rw [UInt64.lt_iff_toNat_lt, hSrcOffNat, hDstAddNat]; exact hOv.1
    have hOv2 : UInt64.ofNat dstOff < UInt64.ofNat srcOff + UInt64.ofNat cnt := by
      rw [UInt64.lt_iff_toNat_lt, hDstOffNat, hSrcAddNat]; exact hOv.2
    unfold Allocation.getBytesUnchecked at hSlS hSlD
    rcases a with ⟨raw, sz, prov, mask, al, mut_, ex, nb⟩
    dsimp only [Allocation.mutability, Allocation.byteSize, Allocation.len, Allocation.provenanceMap,
      Allocation.initializationMask, vgAllocRaw] at hMut hLen hProv hMask hSlS hSlD hProvP hMaskP hMaskS ⊢
    subst hMut hProv hMask
    have hClear := ProvenanceMap.clear_new (P := AnnealProv)
      (allocRange (Size.ofBytes (UInt64.ofNat dstOff)) (Size.ofBytes (UInt64.ofNat cnt)))
      raw (Size.ofBytes 8) _ (by decide) hEndDst
    unfold Allocation.copy Allocation.copyRepeatedly
    delta_miri_private Miri.Memory.Allocation [Miri.Memory.Allocation.prepareForOverwrite,
      Miri.Memory.Allocation.setInitialization, Miri.Memory.Allocation.runProvenanceMutation]
    simp only [Id.run, bind, Bind.bind, pure, Pure.pure, Except.bind, Except.pure, Except.mapError, hSlS]
    rw [show Size.mul (allocRange (Size.ofBytes (UInt64.ofNat srcOff)) (Size.ofBytes (UInt64.ofNat cnt))).size 1 =
      .ok (Size.ofBytes (UInt64.ofNat cnt)) from hMul]
    simp only [
      hSlD, hProvP, hMaskP,
      show (allocRange (Size.ofBytes (UInt64.ofNat dstOff)) (Size.ofBytes (UInt64.ofNat cnt))).size.bytes =
        UInt64.ofNat cnt from rfl,
      hCntNz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hMaskS, hClear, InitCopy.noBytesInit, Bool.not_true, Bool.false_and, Bool.and_self,
      show (allocRange (Size.ofBytes (UInt64.ofNat srcOff)) (Size.ofBytes (UInt64.ofNat cnt))).size =
        Size.ofBytes (UInt64.ofNat cnt) from rfl,
      hEndSrc, hEndDst]
    simp only [allocRange, Size.ofBytes, hOv1, hOv2, decide_true, Bool.and_self, ↓reduceIte]
    exact ⟨_, rfl⟩
  · have hSlS := vg_getBytesUnchecked_inbounds a hLen srcOff cnt hInS
    have hSlD := vg_getBytesUnchecked_inbounds a hLen dstOff cnt hInD
    have hProvP := vg_prov_prepareCopy_new srcOff cnt (vgAllocRaw a) hSrcLt64
    have hMaskP := vg_initMask_prepareCopy_true a.byteSize srcOff cnt hPos hInS
    have hMaskS := vg_initMask_new_setRange_inbounds a.byteSize dstOff cnt hInD
    have hMaskA := vg_initMask_applyCopy_true a.byteSize dstOff cnt hPos hInD
    have hRawSz : (vgAllocRaw a).size = a.byteSize.bytes.toNat := by
      rw [← vg_alloc_len_eq_raw_size]; exact hLen
    unfold Allocation.getBytesUnchecked at hSlS hSlD
    rcases a with ⟨raw, sz, prov, mask, al, mut_, ex, nb⟩
    dsimp only [Allocation.mutability, Allocation.byteSize, Allocation.len, Allocation.provenanceMap,
      Allocation.initializationMask, vgAllocRaw] at hMut hLen hProv hMask hSlS hSlD hProvP hMaskP hMaskS hMaskA hRawSz hInS hInD ⊢
    simp only [allocRange, Size.ofBytes] at hMaskA
    subst hMut hProv hMask
    have hClear := ProvenanceMap.clear_new (P := AnnealProv)
      (allocRange (Size.ofBytes (UInt64.ofNat dstOff)) (Size.ofBytes (UInt64.ofNat cnt)))
      raw (Size.ofBytes 8) _ (by decide) hEndDst
    have hUpdatedSz : (raw.extract 0 dstOff ++ raw.extract srcOff (srcOff + cnt) ++
        raw.extract (dstOff + cnt) raw.size).size = sz.bytes.toNat := by
      simp [Array.size_append, Array.size_extract, hRawSz]; omega
    have hNewList : (raw.extract 0 dstOff ++ raw.extract srcOff (srcOff + cnt) ++
        raw.extract (dstOff + cnt) raw.size).toList =
        raw.toList.take dstOff ++ (raw.toList.drop srcOff).take cnt ++ raw.toList.drop (dstOff + cnt) := by
      simp only [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop,
        List.drop_zero, Nat.sub_zero, Nat.add_sub_cancel_left,
        show (raw.toList.drop (dstOff + cnt)).take (raw.size - (dstOff + cnt)) =
          raw.toList.drop (dstOff + cnt) by rw [List.take_of_length_le]; simp]
    unfold Allocation.copy Allocation.copyRepeatedly
    delta_miri_private Miri.Memory.Allocation [Miri.Memory.Allocation.prepareForOverwrite,
      Miri.Memory.Allocation.setInitialization, Miri.Memory.Allocation.runProvenanceMutation,
      Miri.Memory.Allocation.overwriteRawBytes]
    simp only [Id.run, bind, Bind.bind, pure, Pure.pure, Except.bind, Except.pure, Except.mapError, hSlS]
    rw [show Size.mul (allocRange (Size.ofBytes (UInt64.ofNat srcOff)) (Size.ofBytes (UInt64.ofNat cnt))).size 1 =
      .ok (Size.ofBytes (UInt64.ofNat cnt)) from hMul]
    simp only [
      hSlD, hProvP, hMaskP,
      show (allocRange (Size.ofBytes (UInt64.ofNat dstOff)) (Size.ofBytes (UInt64.ofNat cnt))).size.bytes =
        UInt64.ofNat cnt from rfl,
      hCntNz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hMaskS, hClear, InitCopy.noBytesInit, Bool.not_true, Bool.false_and]
    cases nonoverlapping with
    | false =>
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      simp only [decide_eq_false (show ¬ ((1 : UInt64) > 1) by decide), show ((1 : UInt64) == 0) = false from rfl,
        Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        show (1 : UInt64).toNat = 1 from rfl,
        Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
        Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
        List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil, Array.empty_append,
        show (allocRange (Size.ofBytes (UInt64.ofNat srcOff)) (Size.ofBytes (UInt64.ofNat cnt))).size =
          Size.ofBytes (UInt64.ofNat cnt) from rfl,
        hEndDst, bind, Bind.bind, pure, Pure.pure]
      simp only [allocRange, Size.ofBytes, hDstOffNat, hDstAddNat, hUpdatedSz, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, 
        hMaskA, vg_prov_applyCopy_empty]
      refine ⟨_, rfl, ?_⟩
      exact ⟨rfl, by rw [hUpdatedSz, hRawSz], rfl, rfl, rfl, hNewList⟩
    | true =>
      have hDisj : srcOff + cnt ≤ dstOff ∨ dstOff + cnt ≤ srcOff := by
        rcases hSafe with h | h | h
        · cases h
        · exact Or.inl h
        · exact Or.inr h
      simp only [Bool.and_self, ↓reduceIte,
        show (allocRange (Size.ofBytes (UInt64.ofNat srcOff)) (Size.ofBytes (UInt64.ofNat cnt))).size =
          Size.ofBytes (UInt64.ofNat cnt) from rfl,
        hEndSrc, hEndDst]
      rcases hDisj with h1 | h2
      · have hNot : ¬ (UInt64.ofNat dstOff < UInt64.ofNat srcOff + UInt64.ofNat cnt) := by
          rw [UInt64.lt_iff_toNat_lt, hDstOffNat, hSrcAddNat]; omega
        simp only [show (allocRange (Size.ofBytes (UInt64.ofNat srcOff)) (Size.ofBytes (UInt64.ofNat cnt))).start.bytes =
            UInt64.ofNat srcOff from rfl,
          show (Size.ofBytes (UInt64.ofNat dstOff)).bytes = UInt64.ofNat dstOff from rfl,
          show (Size.ofBytes (UInt64.ofNat srcOff + UInt64.ofNat cnt)).bytes = UInt64.ofNat srcOff + UInt64.ofNat cnt from rfl,
          show (Size.ofBytes (UInt64.ofNat dstOff + UInt64.ofNat cnt)).bytes = UInt64.ofNat dstOff + UInt64.ofNat cnt from rfl,
          decide_eq_false hNot, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        simp only [decide_eq_false (show ¬ ((1 : UInt64) > 1) by decide), show ((1 : UInt64) == 0) = false from rfl,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          show (1 : UInt64).toNat = 1 from rfl,
          Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
          Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
          List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil, Array.empty_append,
          bind, Bind.bind, pure, Pure.pure]
        simp only [allocRange, Size.ofBytes, hDstOffNat, hDstAddNat, hUpdatedSz, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, 
          hMaskA, vg_prov_applyCopy_empty]
        refine ⟨_, rfl, ?_⟩
        exact ⟨rfl, by rw [hUpdatedSz, hRawSz], rfl, rfl, rfl, hNewList⟩
      · have hNot : ¬ (UInt64.ofNat srcOff < UInt64.ofNat dstOff + UInt64.ofNat cnt) := by
          rw [UInt64.lt_iff_toNat_lt, hSrcOffNat, hDstAddNat]; omega
        simp only [show (allocRange (Size.ofBytes (UInt64.ofNat srcOff)) (Size.ofBytes (UInt64.ofNat cnt))).start.bytes =
            UInt64.ofNat srcOff from rfl,
          show (Size.ofBytes (UInt64.ofNat dstOff)).bytes = UInt64.ofNat dstOff from rfl,
          show (Size.ofBytes (UInt64.ofNat srcOff + UInt64.ofNat cnt)).bytes = UInt64.ofNat srcOff + UInt64.ofNat cnt from rfl,
          show (Size.ofBytes (UInt64.ofNat dstOff + UInt64.ofNat cnt)).bytes = UInt64.ofNat dstOff + UInt64.ofNat cnt from rfl,
          decide_eq_false hNot, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        simp only [decide_eq_false (show ¬ ((1 : UInt64) > 1) by decide), show ((1 : UInt64) == 0) = false from rfl,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          show (1 : UInt64).toNat = 1 from rfl,
          Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
          Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
          List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil, Array.empty_append,
          bind, Bind.bind, pure, Pure.pure]
        simp only [allocRange, Size.ofBytes, hDstOffNat, hDstAddNat, hUpdatedSz, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, 
          hMaskA, vg_prov_applyCopy_empty]
        refine ⟨_, rfl, ?_⟩
        exact ⟨rfl, by rw [hUpdatedSz, hRawSz], rfl, rfl, rfl, hNewList⟩


/-! ### 0.4b Two-Allocation `UnalignedCopyState` & `unalignedCopyHooks` for `core::ptr::{read,write}_unaligned` -/

/-- Two-allocation machine state pairing a live global allocation `alloc` (at `allocId`,
`baseAddr`, arbitrary alignment — including `align = 1` and odd `baseAddr`) with a distinct
stack scratch allocation `tmp` (`tmpId ≠ allocId`, `tmpBaseAddr`) modeling `MaybeUninit<T>` /
`&raw const src` in `core::ptr::{read,write}_unaligned`'s `u8` `copy_nonoverlapping` lowering. -/
structure UnalignedCopyState where
  alloc : Allocation AnnealProv Unit
  allocId : Miri.Memory.AllocId
  baseAddr : UInt64
  tmp : Allocation AnnealProv Unit
  tmpId : Miri.Memory.AllocId
  tmpBaseAddr : UInt64

/-- Resolve a pointer against a base address and expected `AllocId`. -/
def ucResolveOffset (expectId : Miri.Memory.AllocId) (baseAddr : UInt64)
    (ptr : Pointer (Option AnnealProv)) : Except StepError Size :=
  match ptr.provenance with
  | some (.concrete aid _) =>
    if aid != expectId then .error (.undefinedBehavior "allocation mismatch")
    else if ptr.offset.bytes < baseAddr then .error (.undefinedBehavior "pointer below allocation base")
    else .ok (Size.ofBytes (ptr.offset.bytes - baseAddr))
  | _ => .error (.undefinedBehavior "dangling or provenance-free pointer")

/-- Unmodified `Miri.Interpreter.MemoryIntrinsicHooks` over `UnalignedCopyState` whose `memCopy`
executes `Miri.Memory.Allocation.copy` with `sameAllocation := false` between `alloc` and `tmp`,
matching Rust's `core::ptr::{read,write}_unaligned` `copy_nonoverlapping::<u8>` lowering at
alignment `1` without any alignment restriction on `alloc` or `baseAddr`.
(Hook-scope limit: supports cross-allocation `alloc ↔ tmp` copies only; intra-allocation copies
return `.undefinedBehavior "unaligned copy pointer provenance mismatch"`.) -/
def ucCheckAlign (ptr : Pointer (Option AnnealProv)) (align : Miri.ABI.Align) :
    RvalueM UnalignedCopyState Unit := fun st =>
  match ptr.offset.isAligned align with
  | .ok true => .ok () st
  | .ok false => .error (.undefinedBehavior "misaligned pointer") st
  | .error e => .error (.invalidProgram (toString e)) st

def unalignedCopyHooks (target : TargetDataLayout := annealTargetDataLayout)
    (maxSizeOfVal : Size := lmIsizeMax64) :
    MemoryIntrinsicHooks AnnealProv UnalignedCopyState Unit where
  target := target
  maxSizeOfVal := maxSizeOfVal
  layoutOf := fun _ tyId =>
    match tyId with
    | 0 => pure vgUnitLayout
    | 1 => pure LMUintTy.u8.miriLayout
    | 2 => pure LMUintTy.u32.miriLayout
    | 11 => pure (LMUintTy.u8.ptrLayout target)
    | 12 => pure (LMUintTy.u32.ptrLayout target)
    | 20 => pure (vgUsizeLayout target)
    | _ => fun st => .error (.unsupported "uc.layoutOf") st
  pointeeType := fun _ tyId =>
    match tyId with
    | 11 => pure 1
    | 12 => pure 2
    | _ => fun st => .error (.unsupported "uc.pointeeType") st
  readImmediate := fun _ op => fun st =>
    match op.op with
    | .immediate imm => .ok ⟨imm, op.layout⟩ st
    | .indirect _ => .error (.unsupported "uc.readImmediate.indirect") st
  checkAlign := fun _ ptr align => ucCheckAlign ptr align
  memCopy := fun _ src dst size nonoverlapping => fun st =>
    if size.bytes == 0 then
      .ok () st
    else if st.allocId == st.tmpId then
      .error (.undefinedBehavior "unaligned scratch aliases target allocation") st
    else
      match src.provenance, dst.provenance with
      | some (.concrete sid _), some (.concrete did _) =>
        if sid == st.allocId && did == st.tmpId then
          match ucResolveOffset st.allocId st.baseAddr src,
                ucResolveOffset st.tmpId st.tmpBaseAddr dst with
          | .error e, _ => .error e st
          | _, .error e => .error e st
          | .ok srcOff, .ok dstOff =>
            match Allocation.copy st.alloc (allocRange srcOff size) dstOff
                (Size.fromBits target.pointerWidth.bits) false nonoverlapping st.tmp with
            | .ok () tmp' => .ok () { st with tmp := tmp' }
            | .error e _ => .error (vgAllocErrToStepError e) st
        else if sid == st.tmpId && did == st.allocId then
          match ucResolveOffset st.tmpId st.tmpBaseAddr src,
                ucResolveOffset st.allocId st.baseAddr dst with
          | .error e, _ => .error e st
          | _, .error e => .error e st
          | .ok srcOff, .ok dstOff =>
            match Allocation.copy st.tmp (allocRange srcOff size) dstOff
                (Size.fromBits target.pointerWidth.bits) false nonoverlapping st.alloc with
            | .ok () alloc' => .ok () { st with alloc := alloc' }
            | .error e _ => .error (vgAllocErrToStepError e) st
        else
          .error (.undefinedBehavior "unaligned copy pointer provenance mismatch") st
      | _, _ => .error (.undefinedBehavior "dangling or provenance-free pointer") st

private theorem uc_pointeeType_11 (target : TargetDataLayout) (maxSize : Size) :
    (unalignedCopyHooks target maxSize).pointeeType () 11 = pure 1 := rfl

private theorem uc_layoutOf_1 (target : TargetDataLayout) (maxSize : Size) :
    (unalignedCopyHooks target maxSize).layoutOf () 1 = pure LMUintTy.u8.miriLayout := rfl

private theorem vg_initMask_setRange_full (sz : Size) (oldState newState : Bool) :
    (InitMask.new sz oldState).setRange (allocRange Size.ZERO sz) newState =
      .ok (InitMask.new sz newState) := by
  have hEnd : (allocRange Size.ZERO sz).endExclusive = .ok sz := by
    cases sz with
    | mk b =>
      unfold AllocRange.endExclusive AllocRange.end allocRange Size.add Size.ZERO Size.ofBytes
      have hNotLt : ¬ (0 + b < 0) := by simp
      simp [UInt64.zero_add, Except.mapError]
  unfold InitMask.setRange InitMask.new
  rw [hEnd]
  simp [allocRange, Size.ZERO, bind, Except.bind, pure, Except.pure]

private theorem vg_initMask_prepareCopy_uniform (sz : Size) (initAll : Bool) (off total : Nat)
    (hPos : 0 < total) (hIn : off + total ≤ sz.bytes.toNat) :
    (InitMask.new sz initAll).prepareCopy
      (allocRange (Size.ofBytes (UInt64.ofNat off)) (Size.ofBytes (UInt64.ofNat total))) =
      .ok ⟨initAll, #[UInt64.ofNat total]⟩ := by
  cases initAll with
  | true => exact vg_initMask_prepareCopy_true sz off total hPos hIn
  | false =>
    have h64 : sz.bytes.toNat < 2 ^ 64 := by simpa [UInt64.size] using sz.bytes.toNat_lt_size
    have hOffNat : (UInt64.ofNat off).toNat = off := vg_u64_toNat_ofNat (by omega)
    have hTotNat : (UInt64.ofNat total).toNat = total := vg_u64_toNat_ofNat (by omega)
    have hAddNat : (UInt64.ofNat off + UInt64.ofNat total).toNat = off + total := by
      rw [UInt64.toNat_add, hOffNat, hTotNat]; exact Nat.mod_eq_of_lt (by omega)
    have hEnd := vg_range_endExclusive off total (by omega)
    have hNz : (UInt64.ofNat total == 0) = false := by
      cases hb : (UInt64.ofNat total == 0)
      · rfl
      · have := congrArg UInt64.toNat (eq_of_beq hb); rw [hTotNat] at this; simp at this; omega
    have hNotOob : ¬ (UInt64.ofNat off + UInt64.ofNat total > sz.bytes) := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hAddNat]; omega
    have hLtSf : UInt64.ofNat off < UInt64.ofNat off + UInt64.ofNat total := by
      rw [UInt64.lt_iff_toNat_lt, hOffNat, hAddNat]; omega
    have hNotGtSf : ¬ (UInt64.ofNat off > UInt64.ofNat off + UInt64.ofNat total) := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hOffNat, hAddNat]; omega
    have hNotLeFs : ¬ (UInt64.ofNat off + UInt64.ofNat total ≤ UInt64.ofNat off) := by
      rw [UInt64.le_iff_toNat_le, hOffNat, hAddNat]; omega
    have hSubU64 : (UInt64.ofNat off + UInt64.ofNat total) - UInt64.ofNat off = UInt64.ofNat total := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hLtSf), hAddNat, hOffNat, hTotNat]; omega
    have hNotGe : ¬ ((UInt64.ofNat off).toNat ≥ (UInt64.ofNat off + UInt64.ofNat total).toNat) := by
      rw [hOffNat, hAddNat]; omega
    have hCond0 : (decide (UInt64.ofNat off > UInt64.ofNat off + UInt64.ofNat total) ||
        decide (UInt64.ofNat off + UInt64.ofNat total > sz.bytes)) = false := by
      simp [hNotGtSf, hNotOob]
    have hCond1 : (decide (UInt64.ofNat off + UInt64.ofNat total > UInt64.ofNat off + UInt64.ofNat total) ||
        decide (UInt64.ofNat off + UInt64.ofNat total > sz.bytes)) = false := by
      simp [gt_iff_lt, UInt64.lt_irrefl, hNotOob]
    have hIter0 : (InitChunkIter.mk (InitMask.new sz false) false
        ⟨UInt64.ofNat off⟩ ⟨UInt64.ofNat off + UInt64.ofNat total⟩).next? =
        .ok (some (.Uninit ⟨UInt64.ofNat off⟩ ⟨UInt64.ofNat off + UInt64.ofNat total⟩,
          ⟨InitMask.new sz false, true,
            ⟨UInt64.ofNat off + UInt64.ofNat total⟩, ⟨UInt64.ofNat off + UInt64.ofNat total⟩⟩)) := by
      unfold InitChunkIter.next? InitMask.new
      delta_miri_private Miri.Memory.InitMask [Miri.Memory.sizeBytes]
      simp only [hCond0, hNotGe, hNotLeFs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, Bool.not_false]
    have hIter1 : (InitChunkIter.mk (InitMask.new sz false) true
        ⟨UInt64.ofNat off + UInt64.ofNat total⟩ ⟨UInt64.ofNat off + UInt64.ofNat total⟩).next? = .ok none := by
      unfold InitChunkIter.next? InitMask.new
      delta_miri_private Miri.Memory.InitMask [Miri.Memory.sizeBytes]
      simp only [hCond1, Bool.false_eq_true, ↓reduceIte,
        ge_iff_le, Nat.le_refl, pure, Pure.pure, Except.pure]
    obtain ⟨k, rfl⟩ : ∃ k, total = k + 1 := ⟨total - 1, by omega⟩
    have hFuel : (UInt64.ofNat off + UInt64.ofNat (k + 1)).toNat - (UInt64.ofNat off).toNat + 1 = k + 2 := by
      rw [hAddNat, hOffNat]; omega
    have hChunks : InitMask.collectChunks
        ⟨InitMask.new sz false, false, ⟨UInt64.ofNat off⟩, ⟨UInt64.ofNat off + UInt64.ofNat (k + 1)⟩⟩ =
        .ok #[.Uninit ⟨UInt64.ofNat off⟩ ⟨UInt64.ofNat off + UInt64.ofNat (k + 1)⟩] := by
      unfold InitMask.collectChunks
      delta_miri_private Miri.Memory.InitMask [Miri.Memory.sizeBytes, Miri.Memory.InitMask.collectChunksAux,
        Miri.Memory.InitMask.collectChunksAux._unary]
      rw [hFuel, WellFounded.Nat.fix_eq]
      dsimp only
      rw [hIter0]
      simp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
      rw [WellFounded.Nat.fix_eq]
      dsimp only
      rw [hIter1]
      rfl
    have hCr : (InitChunk.Uninit ⟨UInt64.ofNat off⟩ ⟨UInt64.ofNat off + UInt64.ofNat (k + 1)⟩).range =
        .ok ⟨⟨UInt64.ofNat off⟩, ⟨UInt64.ofNat (k + 1)⟩⟩ := by
      unfold InitChunk.range AllocRange.fromEndpoints Size.sub
      simp only [hNotGtSf, ↓reduceIte, hSubU64, Except.mapError, bind, Except.bind,
        pure, Except.pure, Size.ofBytes]
    unfold InitMask.prepareCopy InitMask.rangeAsInitChunks
    rw [hEnd]
    simp only [allocRange, Size.ofBytes, InitMask.new, hNz, Bool.false_eq_true, ↓reduceIte,
      hNotOob, hLtSf, InitMask.get, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
    erw [hChunks]
    simp only [List.forIn_toArray, List.forIn_cons, List.forIn_nil, hCr,
      InitChunk.isInit, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
    rfl

private theorem vg_copy_cross_spec (src dst : Allocation AnnealProv Unit)
    (srcInit dstInit : Bool) (srcOff dstOff cnt : Nat)
    (hSrcLen : src.len = src.byteSize.bytes.toNat)
    (hDstLen : dst.len = dst.byteSize.bytes.toNat)
    (hSrcProv : src.provenanceMap = ProvenanceMap.new)
    (hDstProv : dst.provenanceMap = ProvenanceMap.new)
    (hSrcMask : src.initializationMask = InitMask.new src.byteSize srcInit)
    (hDstMask : dst.initializationMask = InitMask.new dst.byteSize dstInit)
    (hPos : 0 < cnt)
    (hSrcLt64 : srcOff + cnt < 2 ^ 64)
    (hDstLt64 : dstOff + cnt < 2 ^ 64) :
    let srcR := allocRange (Size.ofBytes (UInt64.ofNat srcOff)) (Size.ofBytes (UInt64.ofNat cnt))
    let dstS := Size.ofBytes (UInt64.ofNat dstOff)
    (src.byteSize.bytes.toNat < srcOff + cnt ∨ dst.byteSize.bytes.toNat < dstOff + cnt →
      ∃ e d', Allocation.copy src srcR dstS (Size.ofBytes 8) false true dst = .error e d' ∧
        (∃ r' s', e = .outOfBounds r' s')) ∧
    (srcOff + cnt ≤ src.byteSize.bytes.toNat → dstOff + cnt ≤ dst.byteSize.bytes.toNat →
      dst.mutability = .Not →
      ∃ d', Allocation.copy src srcR dstS (Size.ofBytes 8) false true dst =
        .error .readOnlyAllocation d') ∧
    (srcOff + cnt ≤ src.byteSize.bytes.toNat → dstOff = 0 → cnt = dst.byteSize.bytes.toNat →
      dst.mutability = .Mut → srcInit = false →
      ∃ d' : Allocation AnnealProv Unit,
        Allocation.copy src srcR dstS (Size.ofBytes 8) false true dst = .ok () d' ∧
        d'.byteSize = dst.byteSize ∧
        d'.len = dst.len ∧
        d'.mutability = .Mut ∧
        d'.provenanceMap = ProvenanceMap.new ∧
        d'.initializationMask = InitMask.new dst.byteSize false) ∧
    (srcOff + cnt ≤ src.byteSize.bytes.toNat → dstOff + cnt ≤ dst.byteSize.bytes.toNat →
      dst.mutability = .Mut → srcInit = true →
      (dstInit = true ∨ (dstOff = 0 ∧ cnt = dst.byteSize.bytes.toNat)) →
      ∃ d' : Allocation AnnealProv Unit,
        Allocation.copy src srcR dstS (Size.ofBytes 8) false true dst = .ok () d' ∧
        d'.byteSize = dst.byteSize ∧
        d'.len = dst.len ∧
        d'.mutability = .Mut ∧
        d'.provenanceMap = ProvenanceMap.new ∧
        d'.initializationMask = InitMask.new dst.byteSize true ∧
        (vgAllocRaw d').toList =
          (vgAllocRaw dst).toList.take dstOff ++
          ((vgAllocRaw src).toList.drop srcOff).take cnt ++
          (vgAllocRaw dst).toList.drop (dstOff + cnt)) := by
  dsimp only
  have hDstOffNat : (UInt64.ofNat dstOff).toNat = dstOff := vg_u64_toNat_ofNat (by omega)
  have hCntNat : (UInt64.ofNat cnt).toNat = cnt := vg_u64_toNat_ofNat (by omega)
  have hDstAddNat : (UInt64.ofNat dstOff + UInt64.ofNat cnt).toNat = dstOff + cnt := by
    rw [UInt64.toNat_add, hDstOffNat, hCntNat]; exact Nat.mod_eq_of_lt hDstLt64
  have hEndDst := vg_range_endExclusive dstOff cnt hDstLt64
  have hMul : Size.mul (Size.ofBytes (UInt64.ofNat cnt)) 1 = .ok (Size.ofBytes (UInt64.ofNat cnt)) := by
    unfold Size.mul Size.ofBytes; simp [UInt64.mul_one]
  have hCntNz : (UInt64.ofNat cnt == 0) = false := by
    cases hb : (UInt64.ofNat cnt == 0)
    · rfl
    · have := congrArg UInt64.toNat (eq_of_beq hb); rw [hCntNat] at this; simp at this; omega
  refine ⟨fun hOob => ?_, fun hInS hInD hRO => ?_, fun hInS hD0 hCntSz hMut hSrcF => ?_,
    fun hInS hInD hMut hSrcT hDstOk => ?_⟩
  · by_cases hS : src.byteSize.bytes.toNat < srcOff + cnt
    · obtain ⟨err, hErr, r', s', hEq⟩ := vg_getBytesUnchecked_oob src hSrcLen srcOff cnt hSrcLt64 hS
      subst hEq; unfold Allocation.getBytesUnchecked at hErr
      refine ⟨_, dst, ?_, ⟨r', s', rfl⟩⟩
      unfold Allocation.copy Allocation.copyRepeatedly
      simp only [Id.run, pure, Pure.pure, hErr]
    · have hD : dst.byteSize.bytes.toNat < dstOff + cnt := by omega
      have hSlS := vg_getBytesUnchecked_inbounds src hSrcLen srcOff cnt (by omega)
      obtain ⟨err, hErr, r', s', hEq⟩ := vg_getBytesUnchecked_oob dst hDstLen dstOff cnt hDstLt64 hD
      subst hEq; unfold Allocation.getBytesUnchecked at hSlS hErr
      refine ⟨_, dst, ?_, ⟨r', s', rfl⟩⟩
      unfold Allocation.copy Allocation.copyRepeatedly
      simp only [Id.run, bind, Bind.bind, pure, Pure.pure, hSlS]
      erw [hMul]
      simp only [hErr]
  · have hSlS := vg_getBytesUnchecked_inbounds src hSrcLen srcOff cnt hInS
    have hSlD := vg_getBytesUnchecked_inbounds dst hDstLen dstOff cnt hInD
    have hProvP := vg_prov_prepareCopy_new srcOff cnt (vgAllocRaw src) hSrcLt64
    have hMaskP := vg_initMask_prepareCopy_uniform src.byteSize srcInit srcOff cnt hPos hInS
    unfold Allocation.getBytesUnchecked at hSlS hSlD
    rcases src with ⟨sRaw, sSz, sProv, sMask, sAl, sMut, sEx, sNb⟩
    rcases dst with ⟨dRaw, dSz, dProv, dMask, dAl, dMut, dEx, dNb⟩
    dsimp only [Allocation.mutability, Allocation.byteSize, Allocation.len, Allocation.provenanceMap,
      Allocation.initializationMask, vgAllocRaw] at hRO hSrcLen hDstLen hSrcProv hDstProv hSrcMask hDstMask hSlS hSlD hProvP hMaskP ⊢
    subst hRO hSrcProv hDstProv hSrcMask hDstMask
    unfold Allocation.copy Allocation.copyRepeatedly
    delta_miri_private Miri.Memory.Allocation [Miri.Memory.Allocation.prepareForOverwrite]
    simp only [Id.run, bind, Bind.bind, pure, Pure.pure, hSlS]
    rw [show Size.mul (allocRange (Size.ofBytes (UInt64.ofNat srcOff)) (Size.ofBytes (UInt64.ofNat cnt))).size 1 =
      .ok (Size.ofBytes (UInt64.ofNat cnt)) from hMul]
    simp only [hSlD, hProvP, hMaskP,
      show (allocRange (Size.ofBytes (UInt64.ofNat dstOff)) (Size.ofBytes (UInt64.ofNat cnt))).size.bytes =
        UInt64.ofNat cnt from rfl,
      hCntNz, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  · subst hD0 hSrcF
    have hInD : 0 + cnt ≤ dst.byteSize.bytes.toNat := by omega
    have hSlS := vg_getBytesUnchecked_inbounds src hSrcLen srcOff cnt hInS
    have hSlD := vg_getBytesUnchecked_inbounds dst hDstLen 0 cnt hInD
    have hProvP := vg_prov_prepareCopy_new srcOff cnt (vgAllocRaw src) hSrcLt64
    have hMaskP := vg_initMask_prepareCopy_uniform src.byteSize false srcOff cnt hPos hInS
    have hSzEq : Size.ofBytes (UInt64.ofNat cnt) = dst.byteSize := by
      cases hDSz : dst.byteSize with
      | mk b =>
        dsimp only [Size.ofBytes]
        congr 1; apply UInt64.toNat_inj.mp
        rw [hCntNat, hCntSz, hDSz]
    have hSetT : (InitMask.new dst.byteSize dstInit).setRange
        (allocRange (Size.ofBytes (UInt64.ofNat 0)) (Size.ofBytes (UInt64.ofNat cnt))) true =
        .ok (InitMask.new dst.byteSize true) := by
      rw [hSzEq]; exact vg_initMask_setRange_full dst.byteSize dstInit true
    have hSetF : (InitMask.new dst.byteSize true).setRange
        (allocRange (Size.ofBytes (UInt64.ofNat 0)) (Size.ofBytes (UInt64.ofNat cnt))) false =
        .ok (InitMask.new dst.byteSize false) := by
      rw [hSzEq]; exact vg_initMask_setRange_full dst.byteSize true false
    unfold Allocation.getBytesUnchecked at hSlS hSlD
    rcases src with ⟨sRaw, sSz, sProv, sMask, sAl, sMut, sEx, sNb⟩
    rcases dst with ⟨dRaw, dSz, dProv, dMask, dAl, dMut, dEx, dNb⟩
    dsimp only [Allocation.mutability, Allocation.byteSize, Allocation.len, Allocation.provenanceMap,
      Allocation.initializationMask, vgAllocRaw] at hMut hSrcLen hDstLen hSrcProv hDstProv hSrcMask hDstMask hSlS hSlD hProvP hMaskP hSetT hSetF hCntSz ⊢
    subst hMut hSrcProv hDstProv hSrcMask hDstMask
    have hClear := ProvenanceMap.clear_new (P := AnnealProv)
      (allocRange (Size.ofBytes (UInt64.ofNat 0)) (Size.ofBytes (UInt64.ofNat cnt)))
      dRaw (Size.ofBytes 8) _ (by decide) hEndDst
    have hNotGt1 : decide (UInt64.ofNat 0 > UInt64.ofNat cnt) = false := by
      rw [decide_eq_false_iff_not]; change ¬ (UInt64.ofNat cnt < UInt64.ofNat 0)
      rw [UInt64.lt_iff_toNat_lt, vg_u64_toNat_ofNat (by omega), vg_u64_toNat_ofNat (by omega)]; omega
    have hNotGt2 : decide (UInt64.ofNat cnt > dSz.bytes) = false := by
      rw [decide_eq_false_iff_not]; change ¬ (dSz.bytes < UInt64.ofNat cnt)
      rw [UInt64.lt_iff_toNat_lt, vg_u64_toNat_ofNat (by omega)]; omega
    unfold Allocation.copy Allocation.copyRepeatedly Allocation.writeUninit
    delta_miri_private Miri.Memory.Allocation [Miri.Memory.Allocation.prepareForOverwrite,
      Miri.Memory.Allocation.setInitialization, Miri.Memory.Allocation.runProvenanceMutation]
    simp only [Id.run, bind, Bind.bind, pure, Pure.pure, Except.bind, Except.pure, Except.mapError, hSlS]
    rw [show Size.mul (allocRange (Size.ofBytes (UInt64.ofNat srcOff)) (Size.ofBytes (UInt64.ofNat cnt))).size 1 =
      .ok (Size.ofBytes (UInt64.ofNat cnt)) from hMul]
    simp only [
      hSlD, hProvP, hMaskP,
      show (allocRange (Size.ofBytes (UInt64.ofNat 0)) (Size.ofBytes (UInt64.ofNat cnt))).size.bytes =
        UInt64.ofNat cnt from rfl,
      hCntNz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hSetT, hClear, InitCopy.noBytesInit, Bool.not_false, Bool.true_and,
      show (#[UInt64.ofNat cnt].size == 1) = true from rfl]
    delta_miri_private Miri.Memory.Allocation [Miri.Memory.Allocation.checkedSlice]
    simp only [bind, Bind.bind, pure, Pure.pure, Except.bind, Except.pure, Except.mapError,
      hDstLen, bne_self_eq_false, hEndDst,
      show UInt64.ofNat 0 + UInt64.ofNat cnt = UInt64.ofNat cnt from UInt64.zero_add _,
      show (allocRange (Size.ofBytes (UInt64.ofNat 0)) (Size.ofBytes (UInt64.ofNat cnt))).start.bytes =
        UInt64.ofNat 0 from rfl,
      show (Size.ofBytes (UInt64.ofNat cnt)).bytes = UInt64.ofNat cnt from rfl,
      hNotGt1, hNotGt2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hSetF, hClear]
    exact ⟨_, rfl, rfl, hDstLen, rfl, rfl, rfl⟩
  · subst hSrcT
    have hSlS := vg_getBytesUnchecked_inbounds src hSrcLen srcOff cnt hInS
    have hSlD := vg_getBytesUnchecked_inbounds dst hDstLen dstOff cnt hInD
    have hProvP := vg_prov_prepareCopy_new srcOff cnt (vgAllocRaw src) hSrcLt64
    have hMaskP := vg_initMask_prepareCopy_true src.byteSize srcOff cnt hPos hInS
    have hMaskS : (InitMask.new dst.byteSize dstInit).setRange
        (allocRange (Size.ofBytes (UInt64.ofNat dstOff)) (Size.ofBytes (UInt64.ofNat cnt))) true =
        .ok (InitMask.new dst.byteSize true) := by
      rcases hDstOk with rfl | ⟨rfl, hCntSz⟩
      · exact vg_initMask_new_setRange_inbounds dst.byteSize dstOff cnt hInD
      · have hSzEq : Size.ofBytes (UInt64.ofNat cnt) = dst.byteSize := by
          cases hDSz : dst.byteSize with
          | mk b =>
            dsimp only [Size.ofBytes]
            congr 1; apply UInt64.toNat_inj.mp
            rw [hCntNat, hCntSz, hDSz]
        rw [hSzEq]; exact vg_initMask_setRange_full dst.byteSize dstInit true
    have hMaskA := vg_initMask_applyCopy_true dst.byteSize dstOff cnt hPos hInD
    have hDRawSz : (vgAllocRaw dst).size = dst.byteSize.bytes.toNat := by
      rw [← vg_alloc_len_eq_raw_size]; exact hDstLen
    have hSRawSz : (vgAllocRaw src).size = src.byteSize.bytes.toNat := by
      rw [← vg_alloc_len_eq_raw_size]; exact hSrcLen
    unfold Allocation.getBytesUnchecked at hSlS hSlD
    rcases src with ⟨sRaw, sSz, sProv, sMask, sAl, sMut, sEx, sNb⟩
    rcases dst with ⟨dRaw, dSz, dProv, dMask, dAl, dMut, dEx, dNb⟩
    dsimp only [Allocation.mutability, Allocation.byteSize, Allocation.len, Allocation.provenanceMap,
      Allocation.initializationMask, vgAllocRaw] at hMut hSrcLen hDstLen hSrcProv hDstProv hSrcMask hDstMask hSlS hSlD hProvP hMaskP hMaskS hMaskA hDRawSz hSRawSz hInS hInD ⊢
    simp only [allocRange, Size.ofBytes] at hMaskA
    subst hMut hSrcProv hDstProv hSrcMask hDstMask
    have hClear := ProvenanceMap.clear_new (P := AnnealProv)
      (allocRange (Size.ofBytes (UInt64.ofNat dstOff)) (Size.ofBytes (UInt64.ofNat cnt)))
      dRaw (Size.ofBytes 8) _ (by decide) hEndDst
    have hUpdatedSz : (dRaw.extract 0 dstOff ++ sRaw.extract srcOff (srcOff + cnt) ++
        dRaw.extract (dstOff + cnt) dRaw.size).size = dSz.bytes.toNat := by
      simp [Array.size_append, Array.size_extract, hDRawSz, hSRawSz]; omega
    have hNewList : (dRaw.extract 0 dstOff ++ sRaw.extract srcOff (srcOff + cnt) ++
        dRaw.extract (dstOff + cnt) dRaw.size).toList =
        dRaw.toList.take dstOff ++ (sRaw.toList.drop srcOff).take cnt ++ dRaw.toList.drop (dstOff + cnt) := by
      simp only [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop,
        List.drop_zero, Nat.sub_zero, Nat.add_sub_cancel_left,
        show (dRaw.toList.drop (dstOff + cnt)).take (dRaw.size - (dstOff + cnt)) =
          dRaw.toList.drop (dstOff + cnt) by rw [List.take_of_length_le]; simp]
    unfold Allocation.copy Allocation.copyRepeatedly
    delta_miri_private Miri.Memory.Allocation [Miri.Memory.Allocation.prepareForOverwrite,
      Miri.Memory.Allocation.setInitialization, Miri.Memory.Allocation.runProvenanceMutation,
      Miri.Memory.Allocation.overwriteRawBytes]
    simp only [Id.run, bind, Bind.bind, pure, Pure.pure, Except.bind, Except.pure, Except.mapError, hSlS]
    rw [show Size.mul (allocRange (Size.ofBytes (UInt64.ofNat srcOff)) (Size.ofBytes (UInt64.ofNat cnt))).size 1 =
      .ok (Size.ofBytes (UInt64.ofNat cnt)) from hMul]
    simp only [bind, Bind.bind, pure, Pure.pure, 
      hSlD, hProvP, hMaskP,
      show (allocRange (Size.ofBytes (UInt64.ofNat dstOff)) (Size.ofBytes (UInt64.ofNat cnt))).size.bytes =
        UInt64.ofNat cnt from rfl,
      hCntNz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hMaskS, hClear, InitCopy.noBytesInit, Bool.not_true, Bool.false_and,
      decide_eq_false (show ¬ ((1 : UInt64) > 1) by decide), show ((1 : UInt64) == 0) = false from rfl,
      Bool.and_false, show (1 : UInt64).toNat = 1 from rfl,
      Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
      List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil, Array.empty_append,
      show (allocRange (Size.ofBytes (UInt64.ofNat srcOff)) (Size.ofBytes (UInt64.ofNat cnt))).size =
        Size.ofBytes (UInt64.ofNat cnt) from rfl,
      hEndDst]
    simp only [allocRange, Size.ofBytes, hDstOffNat, hDstAddNat, hUpdatedSz, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, 
      hMaskA, vg_prov_applyCopy_empty]
    refine ⟨_, rfl, ?_⟩
    exact ⟨rfl, by rw [hUpdatedSz, hDRawSz], rfl, rfl, rfl, hNewList⟩

/-! ### 0.5 Concrete Partial-Init `MaybeUninit<u32>` (`[0x42, U, U, U]`) & Part 0 E2E Witnesses -/

/-- Direct unmodified vendored `Miri.Memory.Allocation` witness for `MaybeUninit<u32>` holding
`[0x42, U, U, U]` (constructed via `Allocation.fromBytes #[0x42, 0, 0, 0] lmAlign4 .Mut` followed
by `Allocation.writeUninit (allocRange 1 3) 8`). -/
theorem miri_partial_init_maybeuninit_u32_alloc :
    ∃ a0 a1 : Allocation AnnealProv Unit,
      Allocation.fromBytes #[0x42, 0, 0, 0] lmAlign4 .Mut = .ok a0 ∧
      Allocation.writeUninit (allocRange (Size.ofBytes 1) (Size.ofBytes 3)) (Size.ofBytes 8) a0 = .ok () a1 ∧
      a1.byteSize = Size.ofBytes 4 ∧
      a1.len = 4 ∧
      a1.mutability = .Mut ∧
      a1.provenanceMap = ProvenanceMap.new ∧
      a1.initializationMask.get (Size.ofBytes 0) = .ok true ∧
      a1.initializationMask.get (Size.ofBytes 1) = .ok false ∧
      a1.initializationMask.get (Size.ofBytes 2) = .ok false ∧
      a1.initializationMask.get (Size.ofBytes 3) = .ok false ∧
      a1.getBytesUnchecked (allocRange (Size.ofBytes 0) (Size.ofBytes 1)) = .ok #[0x42] ∧
      a1.readScalar annealTargetDataLayout (allocRange (Size.ofBytes 0) (Size.ofBytes 1)) false =
        .ok (Scalar.fromScalarInt (ScalarInt.ofUInt8 0x42)) ∧
      (∃ bad, a1.readScalar annealTargetDataLayout (allocRange (Size.ofBytes 0) (Size.ofBytes 4)) false =
        .error (.invalidUninitBytes bad)) := by
  refine ⟨?a0, ?a1, ?h0, ?h1, ?h2, ?h3, ?h4, ?h5, ?h6, ?h7, ?h8, ?h9, ?h10, ?h11,
    ⟨some ⟨allocRange (Size.ofBytes 0) (Size.ofBytes 4), allocRange (Size.ofBytes 1) (Size.ofBytes 3)⟩, ?h12⟩⟩
  case h0 => rfl
  case h1 => rfl
  case h2 => rfl
  case h3 => rfl
  case h4 => rfl
  case h5 => rfl
  case h6 => rfl
  case h7 => rfl
  case h8 => rfl
  case h9 => rfl
  case h10 => rfl
  case h11 => decide +kernel
  case h12 => decide +kernel

/-- Concrete end-to-end unmodified `Miri.Memory.Allocation` & `Intrinsics` execution witnesses
(instantiating Part 0 non-vacuously). -/
theorem part0_miri_non_vacuity_and_e2e_alloc_witnesses :
    (∃ a0 a1 : Allocation AnnealProv Unit,
      Allocation.fromBytes (Array.replicate 4 0) lmAlign4 .Mut = .ok a0 ∧
      Allocation.writeScalar annealTargetDataLayout (allocRange Size.ZERO (Size.ofBytes 4))
        (Scalar.fromScalarInt (ScalarInt.ofUInt32 0x42)) a0 = .ok () a1 ∧
      Allocation.readScalar a1 annealTargetDataLayout (allocRange Size.ZERO (Size.ofBytes 4)) false =
        .ok (Scalar.fromScalarInt (ScalarInt.ofUInt32 0x42))) ∧
    (∃ a0 a1 : Allocation AnnealProv Unit,
      Allocation.fromBytes #[1, 2, 3, 4, 5, 6, 7, 8] lmAlign4 .Mut = .ok a0 ∧
      Allocation.writeScalar annealTargetDataLayout (allocRange (Size.ofBytes 1) (Size.ofBytes 4))
        (Scalar.fromScalarInt (ScalarInt.ofUInt32 0x11223344)) a0 = .ok () a1 ∧
      Allocation.readScalar a1 annealTargetDataLayout (allocRange (Size.ofBytes 1) (Size.ofBytes 4)) false =
        .ok (Scalar.fromScalarInt (ScalarInt.ofUInt32 0x11223344))) ∧
    (∃ aRO : Allocation AnnealProv Unit,
      Allocation.fromBytes #[1, 0, 0, 0] lmAlign4 .Not = .ok aRO ∧
      aRO.mutability = .Not ∧
      Allocation.writeScalar annealTargetDataLayout (allocRange Size.ZERO (Size.ofBytes 4))
        (Scalar.fromScalarInt (ScalarInt.ofUInt32 7)) aRO =
        .error .readOnlyAllocation aRO ∧
      Allocation.writeRepeatedByte Size.ZERO 0xAB 4 (Size.ofBytes 8) aRO =
        .error .readOnlyAllocation aRO) ∧
    (∃ (a0 a1 a2 : Allocation AnnealProv Unit) (msc' : Miri.Memory.ScalarInt),
      Allocation.fromBytes #[1, 2, 3, 4, 5, 6, 7, 8] lmAlign4 .Mut = .ok a0 ∧
      Allocation.copy a0 (allocRange (Size.ofBytes 0) (Size.ofBytes 4)) (Size.ofBytes 2) (Size.ofBytes 8) true false a0 =
        .ok () a1 ∧
      Allocation.readScalar a1 annealTargetDataLayout (allocRange Size.ZERO (Size.ofBytes 8)) false =
        .ok (Scalar.fromScalarInt msc') ∧
      msc'.size = Size.ofBytes 8 ∧
      msc'.data = BitVec.ofNat 128 0x0807040302010201 ∧
      Allocation.copy a0 (allocRange (Size.ofBytes 0) (Size.ofBytes 4)) (Size.ofBytes 2) (Size.ofBytes 8) true true a0 =
        .error .copyRangesOverlap a2) ∧
    (∃ (a0 a1 : Allocation AnnealProv Unit) (msc' : Miri.Memory.ScalarInt),
      Allocation.fromBytes (Array.replicate 4 0) lmAlign4 .Mut = .ok a0 ∧
      Allocation.writeRepeatedByte Size.ZERO 0xAB 4 (Size.ofBytes 8) a0 = .ok () a1 ∧
      Allocation.readScalar a1 annealTargetDataLayout (allocRange Size.ZERO (Size.ofBytes 4)) false =
        .ok (Scalar.fromScalarInt msc') ∧
      msc'.size = Size.ofBytes 4 ∧
      msc'.data = BitVec.ofNat 128 0xABABABAB) ∧
    (IntegerOps.computeSizeInBytes (Size.ofBytes 4) (UInt64.ofNat (2 ^ 62)) lmIsizeMax64 = none ∧
     IntegerOps.computeSizeInBytes (Size.ofBytes 4) (UInt64.ofNat (2 ^ 30)) lmIsizeMax32 = none) := by
  have hFrom4 : ∃ a0 : Allocation AnnealProv Unit,
      Allocation.fromBytes (Array.replicate 4 0) lmAlign4 .Mut = .ok a0 ∧
      a0.byteSize = Size.ofBytes 4 ∧ a0.len = 4 ∧ a0.mutability = .Mut ∧
      a0.provenanceMap = ProvenanceMap.new ∧ a0.initializationMask = InitMask.new (Size.ofBytes 4) true ∧
      (vgAllocRaw a0).toList = [0, 0, 0, 0] := by
    refine ⟨?a0, ?h0, ?h1, ?h2, ?h3, ?h4, ?h5, ?h6⟩
    case h0 => rfl
    case h1 => rfl
    case h2 => rfl
    case h3 => rfl
    case h4 => rfl
    case h5 => rfl
    case h6 => rfl
  have hFrom8 : ∃ a0 : Allocation AnnealProv Unit,
      Allocation.fromBytes #[1, 2, 3, 4, 5, 6, 7, 8] lmAlign4 .Mut = .ok a0 ∧
      a0.byteSize = Size.ofBytes 8 ∧ a0.len = 8 ∧ a0.mutability = .Mut ∧
      a0.provenanceMap = ProvenanceMap.new ∧ a0.initializationMask = InitMask.new (Size.ofBytes 8) true ∧
      (vgAllocRaw a0).toList = [1, 2, 3, 4, 5, 6, 7, 8] := by
    refine ⟨?a8, ?h0, ?h1, ?h2, ?h3, ?h4, ?h5, ?h6⟩
    case h0 => rfl
    case h1 => rfl
    case h2 => rfl
    case h3 => rfl
    case h4 => rfl
    case h5 => rfl
    case h6 => rfl
  have hFromRO : ∃ aRO : Allocation AnnealProv Unit,
      Allocation.fromBytes #[1, 0, 0, 0] lmAlign4 .Not = .ok aRO ∧
      aRO.byteSize = Size.ofBytes 4 ∧ aRO.len = 4 ∧ aRO.mutability = .Not ∧
      aRO.provenanceMap = ProvenanceMap.new ∧ aRO.initializationMask = InitMask.new (Size.ofBytes 4) true := by
    refine ⟨?aRO, ?h0, ?h1, ?h2, ?h3, ?h4, ?h5⟩
    case h0 => rfl
    case h1 => rfl
    case h2 => rfl
    case h3 => rfl
    case h4 => rfl
    case h5 => rfl
  refine ⟨?c1, ?c2, ?c3, ?c4, ?c5, ⟨rfl, rfl⟩⟩
  · obtain ⟨a0, hF, hSz, hLen, hMut, hProv, hMask, hRaw⟩ := hFrom4
    obtain ⟨a1, hWr, hSz1, hLen1, _, hProv1, hMask1, hRaw1⟩ :=
      (vg_writeScalar_u8_u32_spec a0 .u32 0 0x42 (by rw [hSz, hLen]; rfl) hProv
        (by rw [hSz]; exact hMask) (by decide) (by decide)).2.2 hMut (by rw [hSz]; decide)
    have hRd := (vg_readScalar_u8_u32_spec a1 true .u32 0 (by rw [hSz1, hLen1, hSz, hLen]; rfl) hProv1
      (by rw [hSz1]; exact hMask1) (by decide)).2.2 (by rw [hSz1, hSz]; decide) rfl
    rw [hRaw] at hRaw1
    have hEx : ((vgAllocRaw a1).extract 0 (0 + LMUintTy.u32.width)).toList = [0x42, 0, 0, 0] := by
      rw [Array.toList_extract, hRaw1]; decide
    rw [hEx] at hRd
    exact ⟨a0, a1, hF, hWr, hRd⟩
  · obtain ⟨a0, hF, hSz, hLen, hMut, hProv, hMask, hRaw⟩ := hFrom8
    obtain ⟨a1, hWr, hSz1, hLen1, _, hProv1, hMask1, hRaw1⟩ :=
      (vg_writeScalar_u8_u32_spec a0 .u32 1 0x11223344 (by rw [hSz, hLen]; rfl) hProv
        (by rw [hSz]; exact hMask) (by decide) (by decide)).2.2 hMut (by rw [hSz]; decide)
    have hRd := (vg_readScalar_u8_u32_spec a1 true .u32 1 (by rw [hSz1, hLen1, hSz, hLen]; rfl) hProv1
      (by rw [hSz1]; exact hMask1) (by decide)).2.2 (by rw [hSz1, hSz]; decide) rfl
    rw [hRaw] at hRaw1
    have hEx : ((vgAllocRaw a1).extract 1 (1 + LMUintTy.u32.width)).toList = [0x44, 0x33, 0x22, 0x11] := by
      rw [Array.toList_extract, hRaw1]; decide
    rw [hEx] at hRd
    exact ⟨a0, a1, hF, hWr, hRd⟩
  · obtain ⟨aRO, hF, hSz, hLen, hMut, hProv, hMask⟩ := hFromRO
    refine ⟨aRO, hF, hMut, miri_alloc_writeScalar_readOnly_err _ _ _ aRO hMut, ?_⟩
    exact (vg_writeRepeatedByte_spec aRO 0 0xAB 4 (by rw [hSz, hLen]; rfl) hProv
      (by rw [hSz]; exact hMask) (by decide)).2.2.1 (by rw [hSz]; decide) (by decide) hMut
  · obtain ⟨a0, hF, hSz, hLen, hMut, hProv, hMask, hRaw⟩ := hFrom8
    obtain ⟨a1, hCp, hSz1, hLen1, _, hProv1, hMask1, hRaw1⟩ :=
      (vg_copy_spec a0 0 2 4 false (by rw [hSz, hLen]; rfl) hProv (by rw [hSz]; exact hMask)
        (by decide) (by decide) (by decide)).2.2.2 (by rw [hSz]; decide) (by rw [hSz]; decide) hMut (Or.inl rfl)
    obtain ⟨a2, hOv⟩ :=
      (vg_copy_spec a0 0 2 4 true (by rw [hSz, hLen]; rfl) hProv (by rw [hSz]; exact hMask)
        (by decide) (by decide) (by decide)).2.2.1 (by rw [hSz]; decide) (by rw [hSz]; decide) hMut rfl (by decide)
    rw [hRaw] at hRaw1
    have hArr1 : vgAllocRaw a1 = #[1, 2, 1, 2, 3, 4, 7, 8] := Array.toList_inj.mp (by rw [hRaw1]; decide)
    have hRd8 : Allocation.readScalar a1 annealTargetDataLayout (allocRange Size.ZERO (Size.ofBytes 8)) false =
        .ok (Scalar.fromScalarInt (ScalarInt.ofUInt64 0x0807040302010201)) := by
      have hSz1' : a1.byteSize = Size.ofBytes 8 := hSz1.trans hSz
      have hMask1' : a1.initializationMask = InitMask.new (Size.ofBytes 8) true := by rw [hMask1, hSz]
      have hSl8 := vg_getBytesUnchecked_inbounds a1 (by rw [hSz1, hLen1, hSz, hLen]; rfl) 0 8 (by rw [hSz1']; decide)
      rw [hArr1] at hSl8
      unfold Allocation.getBytesUnchecked at hSl8
      rcases a1 with ⟨raw1, sz1, prov1, mask1, al1, mut1, ex1, nb1⟩
      dsimp only [Allocation.byteSize, Allocation.provenanceMap, Allocation.initializationMask] at hSz1' hProv1 hMask1' hSl8 ⊢
      subst hSz1' hProv1 hMask1'
      have hClosed : ∃ aC : Allocation AnnealProv Unit,
          Allocation.fromBytes #[1, 2, 1, 2, 3, 4, 7, 8] lmAlign4 .Mut = .ok aC ∧
          aC.byteSize = Size.ofBytes 8 ∧
          aC.provenanceMap = ProvenanceMap.new ∧
          aC.initializationMask = InitMask.new (Size.ofBytes 8) true ∧
          aC.getBytesUnchecked (allocRange Size.ZERO (Size.ofBytes 8)) = .ok #[1, 2, 1, 2, 3, 4, 7, 8] ∧
          Allocation.readScalar aC annealTargetDataLayout (allocRange Size.ZERO (Size.ofBytes 8)) false =
            .ok (Scalar.fromScalarInt (ScalarInt.ofUInt64 0x0807040302010201)) := by
        refine ⟨?aC, ?hf, ?hsz, ?hp, ?hm, ?hg, ?hr⟩
        case hf => rfl
        case hsz => rfl
        case hp => rfl
        case hm => rfl
        case hg => decide +kernel
        case hr => decide +kernel
      obtain ⟨aC, _, hSzC, hProvC, hMaskC, hGetC, hRdC⟩ := hClosed
      unfold Allocation.getBytesUnchecked at hGetC
      rcases aC with ⟨rawC, szC, provC, maskC, alC, mutC, exC, nbC⟩
      dsimp only [Allocation.byteSize, Allocation.provenanceMap, Allocation.initializationMask] at hSzC hProvC hMaskC hGetC hRdC
      subst hSzC hProvC hMaskC
      unfold Allocation.readScalar at hRdC ⊢
      rw [show (InitMask.new (Size.ofBytes 8) true).isRangeInitialized (allocRange Size.ZERO (Size.ofBytes 8)) = .ok (.ok ()) by decide] at hRdC ⊢
      erw [hGetC] at hRdC
      erw [hSl8]
      exact hRdC
    exact ⟨a0, a1, a2, ScalarInt.ofUInt64 0x0807040302010201, hF, hCp, hRd8, rfl, rfl, hOv⟩
  · obtain ⟨a0, hF, hSz, hLen, hMut, hProv, hMask, hRaw⟩ := hFrom4
    obtain ⟨a1, hWr, hSz1, hLen1, _, hProv1, hMask1, hRaw1⟩ :=
      (vg_writeRepeatedByte_spec a0 0 0xAB 4 (by rw [hSz, hLen]; rfl) hProv
        (by rw [hSz]; exact hMask) (by decide)).2.2.2 (by rw [hSz]; decide) (by decide) hMut
    have hRd := (vg_readScalar_u8_u32_spec a1 true .u32 0 (by rw [hSz1, hLen1, hSz, hLen]; rfl) hProv1
      (by rw [hSz1]; exact hMask1) (by decide)).2.2 (by rw [hSz1, hSz]; decide) rfl
    rw [hRaw] at hRaw1
    have hEx : ((vgAllocRaw a1).extract 0 (0 + LMUintTy.u32.width)).toList = [0xAB, 0xAB, 0xAB, 0xAB] := by
      rw [Array.toList_extract, hRaw1]; decide
    rw [hEx] at hRd
    exact ⟨a0, a1, ScalarInt.ofUInt32 0xABABABAB, hF, hWr, hRd, rfl, rfl⟩

end Shared


/-! ## Part 1. `V2026_06_01` Correspondence & Step Simulation (`Trusted V06` ↔ Unmodified `Miri`) -/

namespace V06

open Trusted.Sequence
open Trusted.Rustc.V2026_06_01.Layout
open Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics

private theorem nat_blt_iff (a b : Nat) : Nat.blt a b = true ↔ a < b := by
  unfold Nat.blt
  rw [Nat.ble_eq]
  omega

private theorem seq_length_eq {α : Type} (xs : List α) : Trusted.Sequence.length xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [Trusted.Sequence.length]

private theorem seq_get?_eq {α : Type} (xs : List α) (i : Nat) :
    Trusted.Sequence.get? xs i = xs[i]? := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

private theorem seq_set?_of_get?_some {α : Type} (xs : List α) (i : Nat) (old new_ : α)
    (h : Trusted.Sequence.get? xs i = .some old) :
    Trusted.Sequence.set? xs i new_ = .some (xs.set i new_) ∧
    Trusted.Sequence.get? (xs.set i new_) i = .some new_ := by
  have hi : i < xs.length := by
    rw [seq_get?_eq] at h
    cases hlt : decide (i < xs.length) with
    | true => exact of_decide_eq_true hlt
    | false =>
      have hge : xs.length ≤ i := Nat.le_of_not_lt (of_decide_eq_false hlt)
      rw [List.getElem?_eq_none hge] at h
      cases h
  induction xs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ j =>
      have hj : Trusted.Sequence.get? xs j = .some old := h
      obtain ⟨h1, h2⟩ := ih j hj (by simp at hi; omega)
      exact ⟨by simp only [List.length_cons] at hi; simp [Trusted.Sequence.set?]; omega, h2⟩

private theorem uint8_ofNat_mod (n : Nat) : UInt8.ofNat (n % 256) = UInt8.ofNat n := by
  apply UInt8.toNat_inj.mp
  simp []

def lay (sz al : Nat) (br : BackendRepr) (fs : FieldsShape) (vs : VariantsShape)
    (uninh : Bool := false) (fls : List Nat := []) (discrs : List Nat := []) : TypeLayout :=
  { size := ⟨sz⟩, align := ⟨al⟩, backendRepr := br, fields := fs, variants := vs,
    isUninhabited := uninh, fieldLayouts := fls, variantDiscriminants := discrs }

def wLayouts : LayoutTable :=
  { pointerBits := 64, isLittleEndian := true,
    entries :=
      [ lay 0 1 .memory (.arbitrary [] []) (.single 0),                                                      -- 0: ()
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 255⟩)) .primitive (.single 0),                     -- 1: u8
        lay 4 4 (.scalar (.initialized (.int 32 false) ⟨0, 4294967295⟩)) .primitive (.single 0),             -- 2: u32
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 1⟩)) .primitive (.single 0),                       -- 3: bool
        lay 0 1 .memory (.arbitrary [] []) .empty true,                                                      -- 4: !
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩)) (.arbitrary [⟨0⟩] [0])
          (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [] []])
          false [] [0, 2],                                                                                   -- 5: Sparse
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩)) (.arbitrary [⟨0⟩] [0])
          (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]])
          false [] [0, 1],                                                                                   -- 6: Option<bool>
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [2], -- 7: *u32
        lay 8 1 .memory (.array ⟨1⟩ 8) (.single 0) false [1],                                                -- 8: [u8; 8]
        lay 4 4 (.scalar (.union (.int 32 false))) (.union 1) (.single 0),                                   -- 9: MaybeUninit<u32>
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [6], -- 10: *Option<bool>
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [5], -- 11: *Sparse
        lay 8 8 (.scalar (.initialized (.int 64 false) ⟨0, 18446744073709551615⟩)) .primitive (.single 0),   -- 12: usize
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [7], -- 13: *(*const u32)
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [4], -- 14: *!
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [9], -- 15: *MaybeUninit<u32>
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [1]  -- 16: *u8
      ] }

def wLayouts32 : LayoutTable :=
  { pointerBits := 32, isLittleEndian := true,
    entries :=
      [ lay 0 1 .memory (.arbitrary [] []) (.single 0),
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 255⟩)) .primitive (.single 0),
        lay 4 4 (.scalar (.initialized (.int 32 false) ⟨0, 4294967295⟩)) .primitive (.single 0),
        lay 4 4 (.scalar (.initialized (.pointer 0) ⟨0, 4294967295⟩)) .primitive (.single 0) false [2],
        lay 4 4 (.scalar (.initialized (.int 32 false) ⟨0, 4294967295⟩)) .primitive (.single 0) ] }

def wUnitAbi : FnAbi :=
  { args := [], ret := { layout := lay 0 1 .memory (.arbitrary [] []) (.single 0), mode := .ignore },
    conv := .rust, canUnwind := false }

def callTerm (defPath : String) (tArgs : List RigidTy) (args : List Operand)
    (dest : Place) (target : Option BasicBlockIdx) : Terminator :=
  { kind := .call
      (.constant { ty := { kind := .fnDef defPath tArgs, layoutIdx := 0 }, val := .zeroSized })
      args dest target .unreachable,
    span := "" }

def wDecls : List LocalDecl :=
  [ { ty := { kind := .uint .u32, layoutIdx := 2 }, mutability := .mut, debugName := none },            -- 0: u32
    { ty := { kind := .tuple [], layoutIdx := 0 }, mutability := .mut, debugName := none },             -- 1: ()
    { ty := { kind := .never, layoutIdx := 4 }, mutability := .mut, debugName := none },                -- 2: !
    { ty := { kind := .adt "lm::Sparse" [], layoutIdx := 5 }, mutability := .mut, debugName := none },  -- 3: Sparse
    { ty := { kind := .adt "lm::MaybeUninitU32" [], layoutIdx := 9 }, mutability := .mut, debugName := none }, -- 4: MaybeUninit<u32>
    { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, mutability := .mut, debugName := none },    -- 5: *const u32
    { ty := { kind := .array (.uint .u8) 8, layoutIdx := 8 }, mutability := .mut, debugName := none },  -- 6: [u8; 8]
    { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, mutability := .mut, debugName := none },    -- 7: *mut u32 (G100)
    { ty := { kind := .rawPtr .not (.adt "lm::OptionBool" []), layoutIdx := 10 }, mutability := .mut, debugName := none }, -- 8: *OptionBool (G106)
    { ty := { kind := .rawPtr .not (.adt "lm::Sparse" []), layoutIdx := 11 }, mutability := .mut, debugName := none },     -- 9: *Sparse (G107)
    { ty := { kind := .rawPtr .mut (.rawPtr .not (.uint .u32)), layoutIdx := 13 }, mutability := .mut, debugName := none }, -- 10: **u32 (G105+1)
    { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, mutability := .mut, debugName := none },    -- 11: *mut u32 (G101 RO)
    { ty := { kind := .rawPtr .not (.adt "lm::MaybeUninitU32" []), layoutIdx := 15 }, mutability := .mut, debugName := none }, -- 12: *MaybeUninit<u32> (G109)
    { ty := { kind := .uint .u8, layoutIdx := 1 }, mutability := .mut, debugName := none } ]            -- 13: u8

def wBody : CapturedMir :=
  { defPath := "lm::test_fn", argCount := 0, localDecls := wDecls, basicBlocks := [],
    layouts := wLayouts,
    allocations :=
      [ { allocId := 100, bytes := [some 0, some 0, some 0, some 0], relocations := [], align := ⟨4⟩, mutability := .mut },
        { allocId := 101, bytes := [some 1, some 0, some 0, some 0], relocations := [], align := ⟨4⟩, mutability := .not },
        { allocId := 102, bytes := [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8],
          relocations := [], align := ⟨4⟩, mutability := .mut },
        { allocId := 105, bytes := List.replicate 16 (some 0), relocations := [], align := ⟨8⟩, mutability := .mut },
        { allocId := 106, bytes := [some 3], relocations := [], align := ⟨1⟩, mutability := .mut },
        { allocId := 107, bytes := [some 1], relocations := [], align := ⟨1⟩, mutability := .mut },
        { allocId := 108, bytes := [some 0], relocations := [], align := ⟨1⟩, mutability := .mut },
        { allocId := 109, bytes := [some 0x42, none, none, none], relocations := [], align := ⟨4⟩, mutability := .mut } ],
    typeParamCount := 0, phase := .runtimePostCleanup, role := .subject, fnAbi := wUnitAbi }

def wState : MachineState :=
  { frame :=
      { blockIdx := 0, stmtIdx := 0,
        locals :=
          [ .uninit, .uninit, .uninit, .uninit, .uninit, .uninit,
            .init (.aggregate 0 [.scalar ⟨1, 1⟩, .scalar ⟨2, 1⟩, .scalar ⟨3, 1⟩, .scalar ⟨4, 1⟩,
                                 .scalar ⟨5, 1⟩, .scalar ⟨6, 1⟩, .scalar ⟨7, 1⟩, .scalar ⟨8, 1⟩]),
            .init (.ptr ⟨100, 0⟩ 8),
            .init (.ptr ⟨106, 0⟩ 8),
            .init (.ptr ⟨107, 0⟩ 8),
            .init (.ptr ⟨105, 1⟩ 8),
            .init (.ptr ⟨101, 0⟩ 8),
            .init (.ptr ⟨109, 0⟩ 8),
            .uninit ] },
    memory :=
      { emptyMemory with
        globals := wBody.allocations,
        borrows :=
          [ { tag := 1, targetLocal := 6, targetProjection := [], perm := .disabled,
              rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false },
            { tag := 2, targetLocal := 6, targetProjection := [], perm := .frozen,
              rangeOffset := 0, rangeLen := 8, protector := .some 9,
              targetFrameDepth := 0, allocDead := false },
            { tag := 3, targetLocal := 6, targetProjection := [], perm := .unique,
              rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false } ],
        activeProtectors := [9] } }

def wBody32 : CapturedMir :=
  { defPath := "lm::test_fn32", argCount := 0,
    localDecls :=
      [ { ty := { kind := .tuple [], layoutIdx := 0 }, mutability := .mut, debugName := none },
        { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 3 }, mutability := .mut, debugName := none } ],
    basicBlocks := [], layouts := wLayouts32,
    allocations :=
      [ { allocId := 100, bytes := [some 0, some 0, some 0, some 0], relocations := [], align := ⟨4⟩, mutability := .mut } ],
    typeParamCount := 0, phase := .runtimePostCleanup, role := .subject, fnAbi := wUnitAbi }

def wState32 : MachineState :=
  { frame := { blockIdx := 0, stmtIdx := 0,
               locals := [.uninit, .init (.ptr ⟨100, 0⟩ 4)] },
    memory := { emptyMemory with globals := wBody32.allocations } }

/-! ### 1.1 Explicit `Trusted ↔ Miri` Global-Allocation Relation (`RelGlobalAlloc`) & Byte Helpers -/

def simRigidTy : LMUintTy → RigidTy
  | .u8 => .uint .u8
  | .u32 => .uint .u32

def simLayIdx : LMUintTy → Nat
  | .u8 => 1
  | .u32 => 2

def optByteToAbstract : Option UInt8 → AbstractByte
  | some b => .init b none
  | none => .uninit

/-- Exact byte- and initialization-mask relation between a Trusted `CapturedAllocation` `ga` and
an unmodified vendored `Miri.Memory.Allocation AnnealProv Unit` `a` placed at nonzero base address
`base` with allocation ID `aid`. Stated exclusively over public `Allocation` accessors. -/
def RelGlobalAlloc (ga : CapturedAllocation) (base : UInt64) (aid : Miri.Memory.AllocId)
    (a : Allocation AnnealProv Unit) : Prop :=
  ga.relocations = [] ∧
  Align.isPowerOfTwoBytes ga.align = true ∧
  (ga.mutability = .mut ↔ a.mutability = .Mut) ∧
  a.byteSize.bytes.toNat = ga.bytes.length ∧
  a.len = ga.bytes.length ∧
  ga.bytes.length < 2 ^ 64 ∧
  base.toNat ≠ 0 ∧
  base.toNat + ga.bytes.length < 2 ^ 64 ∧
  a.provenanceMap = ProvenanceMap.new ∧
  (∀ i (_hi : i < ga.bytes.length),
    a.initializationMask.get (Miri.ABI.Size.ofBytes (UInt64.ofNat i)) =
      .ok (ga.bytes[i]!.isSome)) ∧
  (∀ i (_hi : i < ga.bytes.length) (b : UInt8),
    ga.bytes[i]? = some (some b) →
    a.getBytesUnchecked
      (allocRange (Miri.ABI.Size.ofBytes (UInt64.ofNat i)) (Miri.ABI.Size.ofBytes 1)) =
      .ok #[b]) ∧
  aid.value.toNat = ga.allocId

private theorem RelGlobalAlloc.mut_iff {ga : CapturedAllocation} {base : UInt64}
    {aid : Miri.Memory.AllocId} {a : Allocation AnnealProv Unit}
    (h : RelGlobalAlloc ga base aid a) :
    (ga.mutability = .mut → a.mutability = .Mut) ∧
    (ga.mutability = .not → a.mutability = .Not) := by
  have hiff := h.2.2.1
  refine ⟨fun hm => hiff.mp hm, fun hnot => ?_⟩
  cases ha : a.mutability with
  | Not => rfl
  | Mut =>
    have := hiff.mpr ha
    rw [hnot] at this
    cases this

private theorem RelGlobalAlloc.raw_eq_of_all_init {ga : CapturedAllocation} {base : UInt64}
    {aid : Miri.Memory.AllocId} {a : Allocation AnnealProv Unit}
    (h : RelGlobalAlloc ga base aid a) {raw : List UInt8}
    (hBytes : ga.bytes = raw.map some) :
    (vgAllocRaw a).toList = raw := by
  have hSzA : (vgAllocRaw a).size = ga.bytes.length := by
    rw [← vg_alloc_len_eq_raw_size]; exact h.2.2.2.2.1
  have hLenEq : (vgAllocRaw a).toList.length = raw.length := by
    rw [Array.length_toList, hSzA, hBytes, List.length_map]
  apply List.ext_getElem hLenEq
  intro i hi1 hi2
  have hiGa : i < ga.bytes.length := by rw [hBytes, List.length_map]; exact hi2
  have hGetGa : ga.bytes[i]? = some (some raw[i]) := by
    rw [hBytes, List.getElem?_map, List.getElem?_eq_getElem hi2]; rfl
  have hUnchk := h.2.2.2.2.2.2.2.2.2.2.1 i hiGa raw[i] hGetGa
  have hIn : i + 1 ≤ a.byteSize.bytes.toNat := by rw [h.2.2.2.1]; omega
  have hEx : a.getBytesUnchecked
      (allocRange (Miri.ABI.Size.ofBytes (UInt64.ofNat i)) (Miri.ABI.Size.ofBytes 1)) =
      .ok ((vgAllocRaw a).extract i (i + 1)) :=
    vg_getBytesUnchecked_inbounds a (by rw [h.2.2.2.1, h.2.2.2.2.1]) i 1 hIn
  rw [hEx] at hUnchk
  injection hUnchk with hArr
  have hElem : ((vgAllocRaw a).extract i (i + 1))[0]? = some raw[i] := by rw [hArr]; rfl
  have hiRaw : i < (vgAllocRaw a).size := by rw [← Array.length_toList]; exact hi1
  have hEx0 : ((vgAllocRaw a).extract i (i + 1))[0]? = some (vgAllocRaw a)[i] := by
    rw [Array.getElem?_extract]
    simp [hiRaw]; omega
  rw [hEx0] at hElem
  exact Option.some.inj hElem

private theorem RelGlobalAlloc.of_raw_init {ga : CapturedAllocation} {base : UInt64}
    {aid : Miri.Memory.AllocId} {a : Allocation AnnealProv Unit} {raw : List UInt8}
    (hRel0 : ga.relocations = [])
    (hPow2 : Align.isPowerOfTwoBytes ga.align = true)
    (hMut : ga.mutability = .mut ↔ a.mutability = .Mut)
    (hBytes : ga.bytes = raw.map some)
    (hSz : a.byteSize.bytes.toNat = ga.bytes.length)
    (hLen : a.len = ga.bytes.length)
    (h64 : ga.bytes.length < 2 ^ 64)
    (hBaseNz : base.toNat ≠ 0)
    (hBaseFit : base.toNat + ga.bytes.length < 2 ^ 64)
    (hProv : a.provenanceMap = ProvenanceMap.new)
    (hMask : a.initializationMask = InitMask.new a.byteSize true)
    (hRaw : (vgAllocRaw a).toList = raw)
    (hAid : aid.value.toNat = ga.allocId) :
    RelGlobalAlloc ga base aid a := by
  refine ⟨hRel0, hPow2, hMut, hSz, hLen, h64, hBaseNz, hBaseFit, hProv, ?_, ?_, hAid⟩
  · intro i hi
    have hiRaw : i < raw.length := by rw [hBytes, List.length_map] at hi; exact hi
    have hIsSome : (ga.bytes[i]!).isSome = true := by
      have hG : ga.bytes[i]? = some (some raw[i]) := by
        rw [hBytes, List.getElem?_map, List.getElem?_eq_getElem hiRaw]; rfl
      simp [List.getElem!_eq_getElem?_getD, hG]
    rw [hMask, hIsSome]
    rfl
  · intro i hi b hG
    have hiRaw : i < raw.length := by rw [hBytes, List.length_map] at hi; exact hi
    have hEqB : raw[i] = b := by
      rw [hBytes, List.getElem?_map, List.getElem?_eq_getElem hiRaw] at hG
      injection hG with h1; injection h1
    have hIn : i + 1 ≤ a.byteSize.bytes.toNat := by rw [hSz]; omega
    have hEx : a.getBytesUnchecked
        (allocRange (Miri.ABI.Size.ofBytes (UInt64.ofNat i)) (Miri.ABI.Size.ofBytes 1)) =
        .ok ((vgAllocRaw a).extract i (i + 1)) :=
      vg_getBytesUnchecked_inbounds a (by rw [hSz, hLen]) i 1 hIn
    rw [hEx]
    congr 1
    apply Array.toList_inj.mp
    rw [Array.toList_extract, hRaw, List.extract_eq_take_drop, show i + 1 - i = 1 by omega]
    have hDr : raw.drop i = raw[i] :: raw.drop (i + 1) := List.drop_eq_getElem_cons hiRaw
    rw [hDr, hEqB]
    rfl

private theorem globalAllocSlice_no_relocs (ga : CapturedAllocation) (hRel0 : ga.relocations = []) :
    globalAllocSliceToAbstractBytes ga 0 ga.bytes.length 8 =
      .some (ga.bytes.map optByteToAbstract) := by
  have hAux : ∀ (rem off : Nat), off + rem ≤ ga.bytes.length →
      globalAllocBytesAux ga.bytes [] off rem 8 =
        .some (((ga.bytes.drop off).take rem).map optByteToAbstract) := by
    intro rem
    induction rem with
    | zero => intro _ _; rfl
    | succ rem' ih =>
      intro off hIn
      unfold globalAllocBytesAux
      have hLt : off < ga.bytes.length := by omega
      have hGet : Trusted.Sequence.get? ga.bytes off = .some ga.bytes[off] := by
        rw [seq_get?_eq, List.getElem?_eq_getElem hLt]
      rw [hGet, ih (off + 1) (by omega)]
      have hDrop : ga.bytes.drop off = ga.bytes[off] :: ga.bytes.drop (off + 1) :=
        List.drop_eq_getElem_cons hLt
      rw [hDrop, List.take_succ_cons, List.map_cons]
      cases ga.bytes[off] <;> rfl
  unfold globalAllocSliceToAbstractBytes
  rw [hRel0]
  change globalAllocBytesAux ga.bytes [] 0 ga.bytes.length 8 = _
  rw [hAux ga.bytes.length 0 (by omega)]
  simp

private theorem takeAbstractBytes_eq (n : Nat) (xs : List AbstractByte) :
    takeAbstractBytes n xs = xs.take n := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ k ih => cases xs with | nil => rfl | cons x xs => simp [takeAbstractBytes, ih]

private theorem dropAbstractBytes_eq (n : Nat) (xs : List AbstractByte) :
    dropAbstractBytes n xs = xs.drop n := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ k ih => cases xs with | nil => rfl | cons x xs => simp [dropAbstractBytes, ih]

private theorem sliceAbstractBytes_map_opt (bs : List (Option UInt8)) (off len : Nat)
    (hIn : off + len ≤ bs.length) :
    sliceAbstractBytes (bs.map optByteToAbstract) off len =
      .some (((bs.drop off).take len).map optByteToAbstract) := by
  unfold sliceAbstractBytes
  have hBle : Nat.ble (Nat.add off len) (Trusted.Sequence.length (bs.map optByteToAbstract)) = true := by
    rw [seq_length_eq, List.length_map, Nat.ble_eq]; exact hIn
  rw [hBle, dropAbstractBytes_eq, takeAbstractBytes_eq, List.map_take, List.map_drop]

private theorem writeAbstractBytesAt_eq (xs patch : List AbstractByte) (off : Nat)
    (hIn : off + patch.length ≤ xs.length) :
    writeAbstractBytesAt xs off patch =
      .some (xs.take off ++ patch ++ xs.drop (off + patch.length)) := by
  induction xs generalizing off patch with
  | nil =>
    have hp : patch = [] := by cases patch <;> simp at hIn; rfl
    subst hp; simp [writeAbstractBytesAt]
  | cons x xs ih =>
    cases patch with
    | nil => simp [writeAbstractBytesAt, List.take_append_drop]
    | cons p ps =>
      cases off with
      | zero =>
        unfold writeAbstractBytesAt
        have h1 := ih ps 0 (by simp at hIn; omega)
        rw [h1]; simp
      | succ o' =>
        unfold writeAbstractBytesAt
        have h1 := ih (p :: ps) o' (by simp only [List.length_cons] at hIn ⊢; omega)
        rw [h1]; simp [Nat.succ_add]

private theorem abstractBytesToGlobalOptBytes_map_opt (bs : List (Option UInt8)) :
    abstractBytesToGlobalOptBytes (bs.map optByteToAbstract) = bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [optByteToAbstract, abstractBytesToGlobalOptBytes, ih]

private theorem buildGlobalRelocsAux_map_opt (bs : List (Option UInt8)) (pos : Nat) :
    buildGlobalRelocsAux 8 pos 0 (bs.map optByteToAbstract) = [] := by
  induction bs generalizing pos with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [optByteToAbstract, buildGlobalRelocsAux, ih]

private theorem abstractBytesEq_refl_opt (bs : List (Option UInt8)) :
    abstractBytesEq (bs.map optByteToAbstract) (bs.map optByteToAbstract) = true := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => simp [optByteToAbstract, abstractBytesEq, ih]
    | some b => simp [optByteToAbstract, abstractBytesEq, abstractByteEq, ih]

private theorem replicateAbstractByte_eq (n : Nat) (b : UInt8) :
    replicateAbstractByte n (.init b none) = (List.replicate n (some b)).map optByteToAbstract := by
  induction n with
  | zero => rfl
  | succ k ih => simp [replicateAbstractByte, optByteToAbstract, List.replicate_succ, ih]

private theorem updateGlobalAllocById_some_of_lookup (gs : List CapturedAllocation)
    (ga ga' : CapturedAllocation) (hId : ga'.allocId = ga.allocId)
    (hLu : lookupGlobalAlloc gs ga.allocId = .some ga) :
    ∃ gs', updateGlobalAllocById ga.allocId ga' gs = .some gs' ∧
      lookupGlobalAlloc gs' ga.allocId = .some ga' := by
  induction gs with
  | nil => cases hLu
  | cons g gs ih =>
    unfold lookupGlobalAlloc at hLu
    cases hEq : g.allocId.beq ga.allocId with
    | true =>
      refine ⟨ga' :: gs, ?_, ?_⟩
      · unfold updateGlobalAllocById; simp [hEq]
      · unfold lookupGlobalAlloc; rw [hId, Nat.beq_refl]
    | false =>
      rw [hEq] at hLu
      obtain ⟨gs', hUp, hLu'⟩ := ih hLu
      refine ⟨g :: gs', ?_, ?_⟩
      · unfold updateGlobalAllocById; simp [hEq, hUp]
      · unfold lookupGlobalAlloc; rw [hEq]; exact hLu'

private theorem u8_decode_roundtrip (mem : Memory) (b0 : UInt8) :
    decodeRawPtrLoadValue mem wBody.localDecls wLayouts
      { kind := .uint .u8, layoutIdx := 1 } [.init b0 none] =
      .ok (.scalar ⟨lmLeValue [b0], 1⟩) := by
  have hlt : Nat.blt b0.toBitVec.toNat 256 = true := by
    have h := b0.toFin.isLt; unfold Nat.blt; rw [Nat.ble_eq]; omega
  have hof : UInt8.ofNat b0.toBitVec.toNat = b0 := UInt8.ofNat_toNat
  have hVal : lmLeValue [b0] = b0.toBitVec.toNat := by simp [lmLeValue]
  have hValid : validateTypedBytes mem wBody.localDecls wLayouts defaultCodecFuel
      { kind := .uint .u8, layoutIdx := 1 } [.init b0 none] = .valid := by
    unfold validateTypedBytes
    dsimp only [resolveConsistentLayout?, consistentExplicitLayout?, wLayouts,
      get?, List.getElem?_cons_succ, List.getElem?_cons_zero, validateTypedBytesForLayoutIdx,
      validateScalarLayoutBytes, wrappingRangeContains, hasUninitByte, bytesHaveRealProvenance, length]
    rfl
  have hPart : decodePartialUninitValue mem wBody.localDecls wLayouts false defaultCodecFuel
      (.some { kind := .uint .u8, layoutIdx := 1 }) [.init b0 none] =
      .some (.scalar ⟨b0.toBitVec.toNat, 1⟩) := by
    unfold decodePartialUninitValue
    dsimp only [allBytesUninit, decodeValueFromBytes,
      resolveConsistentLayout?, consistentExplicitLayout?, wLayouts, get?,
      List.getElem?_cons_succ, List.getElem?_cons_zero, decodeScalarBytes, length, Nat.zero_add]
    rfl
  have hBB : validateBlackBoxValue mem wBody.localDecls wLayouts defaultCodecFuel
      { kind := .uint .u8, layoutIdx := 1 } (.scalar ⟨b0.toBitVec.toNat, 1⟩) = .valid := by
    unfold validateBlackBoxValue; dsimp only [scalarModulus]; rw [hlt]; rfl
  have hEnc : encodeRawValueBytes mem wBody.localDecls wLayouts defaultCodecFuel
      (.some { kind := .uint .u8, layoutIdx := 1 }) (.scalar ⟨b0.toBitVec.toNat, 1⟩) =
      .some [.init b0 none] := by
    unfold encodeRawValueBytes
    dsimp only [resolveConsistentLayout?, consistentExplicitLayout?, wLayouts,
      get?, List.getElem?_cons_succ, List.getElem?_cons_zero, encodeLeafForScalarLayout,
      encodeScalarBytes, encodeLittleEndianBytes, encodePlainLittleEndianBytes]
    change Option.some [AbstractByte.init (UInt8.ofNat b0.toBitVec.toNat) none] = _
    rw [hof]
  have hRef : abstractBytesRefine [.init b0 none] [.init b0 none] = true := by
    simp [abstractBytesRefine, abstractByteRefines]
  have hNoUn : tyMayContainUnion wBody.localDecls wLayouts defaultCodecFuel
      { kind := .uint .u8, layoutIdx := 1 } = false := rfl
  rw [hVal]
  unfold decodeRawPtrLoadValue
  simp only [hValid, hPart, hBB, hEnc, hNoUn, hRef]

private theorem u32_decode_roundtrip (mem : Memory) (b0 b1 b2 b3 : UInt8) :
    decodeRawPtrLoadValue mem wBody.localDecls wLayouts
      { kind := .uint .u32, layoutIdx := 2 }
      [.init b0 none, .init b1 none, .init b2 none, .init b3 none] =
      .ok (.scalar ⟨lmLeValue [b0, b1, b2, b3], 4⟩) := by
  have h0 : b0.toBitVec.toNat < 256 := b0.toFin.isLt
  have h1 : b1.toBitVec.toNat < 256 := b1.toFin.isLt
  have h2 : b2.toBitVec.toNat < 256 := b2.toFin.isLt
  have h3 : b3.toBitVec.toNat < 256 := b3.toFin.isLt
  let v := b0.toBitVec.toNat + 256 * (b1.toBitVec.toNat + 256 * (b2.toBitVec.toNat + 256 * b3.toBitVec.toNat))
  have hvEq : lmLeValue [b0, b1, b2, b3] = v := by simp [lmLeValue, v]
  have hlt : Nat.blt v 4294967296 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
  have hm0 : UInt8.ofNat v = b0 := by
    rw [← uint8_ofNat_mod, show v % 256 = b0.toBitVec.toNat by omega]; exact UInt8.ofNat_toNat
  have hm1 : UInt8.ofNat (v / 256) = b1 := by
    rw [← uint8_ofNat_mod, show v / 256 % 256 = b1.toBitVec.toNat by omega]; exact UInt8.ofNat_toNat
  have hm2 : UInt8.ofNat (v / 256 / 256) = b2 := by
    rw [← uint8_ofNat_mod, show v / 256 / 256 % 256 = b2.toBitVec.toNat by omega]; exact UInt8.ofNat_toNat
  have hm3 : UInt8.ofNat (v / 256 / 256 / 256) = b3 := by
    rw [← uint8_ofNat_mod, show v / 256 / 256 / 256 % 256 = b3.toBitVec.toNat by omega]; exact UInt8.ofNat_toNat
  have hDecSc : decodeScalarBytes [.init b0 none, .init b1 none, .init b2 none, .init b3 none] false =
      .some (⟨v, 4⟩, .none) := by
    simp [decodeScalarBytes, length, v]
  have hValid : validateTypedBytes mem wBody.localDecls wLayouts defaultCodecFuel
      { kind := .uint .u32, layoutIdx := 2 }
      [.init b0 none, .init b1 none, .init b2 none, .init b3 none] = .valid := by
    unfold validateTypedBytes
    dsimp only [resolveConsistentLayout?, consistentExplicitLayout?, wLayouts,
      get?, List.getElem?_cons_succ, List.getElem?_cons_zero, validateTypedBytesForLayoutIdx,
      validateScalarLayoutBytes, wrappingRangeContains, hasUninitByte, bytesHaveRealProvenance, length]
    rfl
  have hPart : decodePartialUninitValue mem wBody.localDecls wLayouts false defaultCodecFuel
      (.some { kind := .uint .u32, layoutIdx := 2 })
      [.init b0 none, .init b1 none, .init b2 none, .init b3 none] = .some (.scalar ⟨v, 4⟩) := by
    unfold decodePartialUninitValue
    dsimp only [allBytesUninit, decodeValueFromBytes,
      resolveConsistentLayout?, consistentExplicitLayout?, wLayouts, get?,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [hDecSc]; rfl
  have hBB : validateBlackBoxValue mem wBody.localDecls wLayouts defaultCodecFuel
      { kind := .uint .u32, layoutIdx := 2 } (.scalar ⟨v, 4⟩) = .valid := by
    unfold validateBlackBoxValue; dsimp only [scalarModulus]; rw [hlt]; rfl
  have hEnc : encodeRawValueBytes mem wBody.localDecls wLayouts defaultCodecFuel
      (.some { kind := .uint .u32, layoutIdx := 2 }) (.scalar ⟨v, 4⟩) =
      .some [.init b0 none, .init b1 none, .init b2 none, .init b3 none] := by
    unfold encodeRawValueBytes
    dsimp only [resolveConsistentLayout?, consistentExplicitLayout?, wLayouts,
      get?, List.getElem?_cons_succ, List.getElem?_cons_zero, encodeLeafForScalarLayout,
      encodeScalarBytes, encodeLittleEndianBytes, encodePlainLittleEndianBytes]
    change Option.some [AbstractByte.init (UInt8.ofNat v) none, AbstractByte.init (UInt8.ofNat (v / 256)) none,
      AbstractByte.init (UInt8.ofNat (v / 256 / 256)) none, AbstractByte.init (UInt8.ofNat (v / 256 / 256 / 256)) none] = _
    rw [hm0, hm1, hm2, hm3]
  have hRef : abstractBytesRefine
      [.init b0 none, .init b1 none, .init b2 none, .init b3 none]
      [.init b0 none, .init b1 none, .init b2 none, .init b3 none] = true := by
    simp [abstractBytesRefine, abstractByteRefines]
  have hNoUn : tyMayContainUnion wBody.localDecls wLayouts defaultCodecFuel
      { kind := .uint .u32, layoutIdx := 2 } = false := rfl
  rw [hvEq]
  unfold decodeRawPtrLoadValue
  simp only [hValid, hPart, hBB, hEnc, hNoUn, hRef]

/-! ### 1.2 Universal Correspondence & Step-Simulation Laws (`Trusted V06` ↔ Unmodified `Miri`) -/

/-- Universal `WrappingRange` biconditional (`Trusted V06` ↔ unmodified `Miri.ABI.WrappingRange.contains`). -/
theorem wrappingRangeContains_iff_miri (start end_ v : Nat)
    (hs : start < 2 ^ 128) (he : end_ < 2 ^ 128) (hv : v < 2 ^ 128) :
    wrappingRangeContains ⟨start, end_⟩ v =
      Miri.ABI.WrappingRange.contains ⟨BitVec.ofNat 128 start, BitVec.ofNat 128 end_⟩
        (BitVec.ofNat 128 v) := by
  have h1 : (BitVec.ofNat 128 start).toNat = start := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hs
  have h2 : (BitVec.ofNat 128 end_).toNat = end_ := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt he
  have h3 : (BitVec.ofNat 128 v).toNat = v := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hv
  unfold wrappingRangeContains Miri.ABI.WrappingRange.contains
  simp only [h1, h2, h3]
  by_cases hle : start ≤ end_
  · have hble : Nat.ble start end_ = true := by simp [Nat.ble_eq, hle]
    rw [hble]; simp only [hle, ↓reduceIte]; rw [Bool.eq_iff_iff]; simp [Nat.ble_eq]
  · have hble : Nat.ble start end_ = false := by
      rw [Bool.eq_false_iff]; simp [Nat.ble_eq, hle]
    rw [hble]; simp only [hle, ↓reduceIte]; rw [Bool.eq_iff_iff]; simp [Nat.ble_eq]

/-- Universal 64-bit `isize::MAX` overflow biconditional tied directly to Trusted V06's
`Statements.isizeMaxBytes (layoutPointerBytes wLayouts)` against unmodified `IntegerOps.computeSizeInBytes`! -/
theorem isizeMax_overflow_iff_miri_64 (elemSize : Miri.ABI.Size) (count : UInt64) :
    let trustedIsizeMax64 := isizeMaxBytes (layoutPointerBytes wLayouts)
    trustedIsizeMax64 = 2 ^ 63 - 1 ∧
    (Nat.ble (Nat.mul count.toNat elemSize.bytes.toNat) trustedIsizeMax64 = false ↔
      IntegerOps.computeSizeInBytes elemSize count lmIsizeMax64 = none) := by
  have hIsize : isizeMaxBytes (layoutPointerBytes wLayouts) = 2 ^ 63 - 1 := rfl
  refine ⟨hIsize, ?_⟩
  rw [hIsize, (miri_computeSizeInBytes_iff elemSize count lmIsizeMax64).1]
  have hmax : lmIsizeMax64.bytes.toNat = 2 ^ 63 - 1 := rfl
  rw [hmax]
  constructor
  · intro hf
    have hgt : 2 ^ 63 - 1 < elemSize.bytes.toNat * count.toNat := by
      have hf' : Nat.ble (elemSize.bytes.toNat * count.toNat) (2 ^ 63 - 1) = false := by
        rw [Nat.mul_comm]; exact hf
      cases Nat.lt_or_ge (2 ^ 63 - 1) (elemSize.bytes.toNat * count.toNat) with
      | inl h => exact h
      | inr hle =>
        have hT := Nat.ble_eq.mpr hle
        rw [hT] at hf'; cases hf'
    exact Or.inr hgt
  · intro hor
    cases hb : Nat.ble (Nat.mul count.toNat elemSize.bytes.toNat) (2 ^ 63 - 1)
    · rfl
    · have hle : count.toNat * elemSize.bytes.toNat ≤ 2 ^ 63 - 1 := Nat.le_of_ble_eq_true hb
      rw [Nat.mul_comm] at hle; omega

/-- Universal 32-bit `isize::MAX` overflow biconditional tied directly to Trusted V06's
`Statements.isizeMaxBytes (layoutPointerBytes wLayouts32)` against unmodified `IntegerOps.computeSizeInBytes`! -/
theorem isizeMax_overflow_iff_miri_32 (elemSize : Miri.ABI.Size) (count : UInt64) :
    let trustedIsizeMax32 := isizeMaxBytes (layoutPointerBytes wLayouts32)
    trustedIsizeMax32 = 2 ^ 31 - 1 ∧
    (Nat.ble (Nat.mul count.toNat elemSize.bytes.toNat) trustedIsizeMax32 = false ↔
      IntegerOps.computeSizeInBytes elemSize count lmIsizeMax32 = none) := by
  have hIsize : isizeMaxBytes (layoutPointerBytes wLayouts32) = 2 ^ 31 - 1 := rfl
  refine ⟨hIsize, ?_⟩
  rw [hIsize, (miri_computeSizeInBytes_iff elemSize count lmIsizeMax32).1]
  have hmax : lmIsizeMax32.bytes.toNat = 2 ^ 31 - 1 := rfl
  rw [hmax]
  constructor
  · intro hf
    have hgt : 2 ^ 31 - 1 < elemSize.bytes.toNat * count.toNat := by
      have hf' : Nat.ble (elemSize.bytes.toNat * count.toNat) (2 ^ 31 - 1) = false := by
        rw [Nat.mul_comm]; exact hf
      cases Nat.lt_or_ge (2 ^ 31 - 1) (elemSize.bytes.toNat * count.toNat) with
      | inl h => exact h
      | inr hle =>
        have hT := Nat.ble_eq.mpr hle
        rw [hT] at hf'; cases hf'
    exact Or.inr hgt
  · intro hor
    cases hb : Nat.ble (Nat.mul count.toNat elemSize.bytes.toNat) (2 ^ 31 - 1)
    · rfl
    · have hle : count.toNat * elemSize.bytes.toNat ≤ 2 ^ 31 - 1 := Nat.le_of_ble_eq_true hb
      rw [Nat.mul_comm] at hle; omega

/-- **Universal Step Simulation 1 (`volatile_load`)**: for EVERY `u ∈ {u8, u32}`, EVERY live
global allocation `ga` related by `RelGlobalAlloc` to Miri's `st.alloc` under a uniform
initialization mask (`InitMask.new sz initAll`, all-init or all-uninit; mixed partial-init
allocations such as `MaybeUninit<u32>` `[0x42, U, U, U]` are witnessed separately via
`Intrinsics.eval ... "volatile_load"` in `w_maybeuninit_partial_init_union`), and EVERY byte
offset `off` (aligned or misaligned, in-bounds or out-of-bounds; null and provenance-free integer
pointers are outside the live-allocation hypotheses and classified in `DIV-LM-VOLATILE-MMIO`),
`Trusted.V06.evalRawPtrLoadCall true true` agrees in outcome class and post-state with unmodified
`Miri.Interpreter.Intrinsics.eval (volatileGlobalIntrinsicHooks ...) () "volatile_load"`:
1. Misaligned (`off % u.width ≠ 0`): BOTH fault UB (`MirStepNode.fail .ub` ↔ `.undefinedBehavior "misaligned pointer"`);
2. Aligned, OOB (`off + u.width > ga.bytes.length`): BOTH fault UB;
3. Aligned, in-bounds, uninit (`initAll = false`): BOTH fault UB;
4. Aligned, in-bounds, initialized (`initAll = true`): BOTH step cleanly, return `LMUintScalarRel`-equal
   little-endian scalars (`destLoc` in Trusted, `st'.retVal?` in Miri), jump to `targetBb`, and
   preserve `RelGlobalAlloc`! -/
theorem sim_volatile_load_intrinsics_eval
    (u : LMUintTy) (s : MachineState) (ga : CapturedAllocation) (off : Nat)
    (target : ResolvedCallTarget) (argOps : List Operand)
    (destLoc : Nat) (targetBb : BasicBlockIdx)
    (st : VolatileGlobalState) (initAll : Bool)
    (hAllocId : ga.allocId ≠ 0)
    (hAlign : u.width ≤ ga.align.bytes)
    (hBaseDiv : u.width ∣ st.baseAddr.toNat)
    (hOffFit : st.baseAddr.toNat + off + u.width < 2 ^ 64)
    (hNoBor : lookupBorrow s.memory.borrows ga.allocId = .none)
    (hGlob : lookupGlobalAlloc s.memory.globals ga.allocId = .some ga)
    (hRel : RelGlobalAlloc ga st.baseAddr st.allocId st.alloc)
    (hMask : st.alloc.initializationMask = InitMask.new st.alloc.byteSize initAll)
    (hInitBytes : (initAll = true → ∃ raw : List UInt8, ga.bytes = raw.map some) ∧
                  (initAll = false → ga.bytes = List.replicate ga.bytes.length none))
    (hPt : resolveIntrinsicPointeeTy? target wBody.localDecls wLayouts argOps = .some (simRigidTy u))
    (hFull : resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts argOps (simRigidTy u) =
      { kind := simRigidTy u, layoutIdx := simLayIdx u })
    (hDestTy : placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] } =
      .some { kind := simRigidTy u, layoutIdx := simLayIdx u })
    (hDestSlot : ∃ slot, get? s.frame.locals destLoc = .some slot ∧ slot ≠ .dead)
    (hNoProt : hasProtectedWriteConflict s.memory.borrows s.memory.activeProtectors
      destLoc .none .nil 0 0 (length s.memory.callStack) = false) :
    let h := volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64
    let ptrOp := vgPtrOp annealTargetDataLayout u st.allocId (st.baseAddr + UInt64.ofNat off)
    let tRes := evalRawPtrLoadCall true true s target wBody.localDecls wLayouts argOps
      [.ptr ⟨ga.allocId, off⟩ 8] s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb)
    let mRes := Intrinsics.eval h () "volatile_load" #[] #[ptrOp] (.ret u.miriLayout) (some targetBb) st
    (off % u.width ≠ 0 →
      tRes = MirStepNode.fail .ub ∧
      mRes = .error (.undefinedBehavior "misaligned pointer") st) ∧
    (off % u.width = 0 → ga.bytes.length < off + u.width →
      tRes = MirStepNode.fail .ub ∧
      (∃ msg, mRes = .error (.undefinedBehavior msg) st)) ∧
    (off % u.width = 0 → off + u.width ≤ ga.bytes.length → initAll = false →
      tRes = MirStepNode.fail .ub ∧
      (∃ msg, mRes = .error (.undefinedBehavior msg) st)) ∧
    (off % u.width = 0 → off + u.width ≤ ga.bytes.length → initAll = true →
      ∃ s' st' msc ds,
        (ga.bytes.drop off).take u.width = ds.map some ∧
        tRes = MirStepNode.step s' ∧
        get? s'.frame.locals destLoc = .some (.init (.scalar ⟨lmLeValue ds, u.width⟩)) ∧
        mRes = .ok true st' ∧
        st'.retVal? = some (Scalar.fromScalarInt msc) ∧
        st'.nextBlock? = some targetBb ∧
        LMUintScalarRel (lmLeValue ds) u.width msc ∧
        RelGlobalAlloc ga st'.baseAddr st'.allocId st'.alloc) := by
  dsimp only
  have ⟨hRel0, hPow2, _, hSzA, hLenA, _, hBaseNz, _, hProvA, _, _, _⟩ := hRel
  have hAidNz : Nat.beq ga.allocId 0 = false := by
    cases hb : Nat.beq ga.allocId 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hAllocId
  have hAlPos : Nat.blt 0 ga.align.bytes = true := by
    unfold Nat.blt; rw [Nat.ble_eq]; cases u <;> simp [LMUintTy.width] at hAlign <;> omega
  have hNull : isNullThinPtr s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .some false := by
    unfold isNullThinPtr; simp [layoutPointerBytes, wLayouts, hAidNz]
  have hSized : isUnsizedRigidTy 8 (simRigidTy u) = false := by cases u <;> rfl
  have hInh : isUninhabitedTy wBody.localDecls wLayouts 8
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = false := by cases u <;> rfl
  have hElemLay : resolveRawPtrElemLayout? wBody.localDecls wLayouts (simRigidTy u)
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = .some (u.width, u.width) := by
    cases u <;> rfl
  have hIsize : Nat.ble u.width (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1) = true := by
    cases u <;> rfl
  have hEq0 : Nat.beq u.width 0 = false := by cases u <;> rfl
  have hNz : Bool.not (Nat.beq u.width 0) = true := by cases u <;> rfl
  have hIntStep : rawPtrIntAddrAccessStep? true s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .none := by
    unfold rawPtrIntAddrAccessStep? rawAccessIntAddr?
    simp [layoutPointerBytes, wLayouts, hAidNz]
  have hResEp : resolveLiveMemEndpoint s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ =
      .ok { allocKey := .global ga.allocId, allocSize := length ga.bytes, effOff := off,
            tagWindow := .some (0, length ga.bytes), borrow? := .none, globalAlloc? := .some ga,
            targetDecls := wBody.localDecls, targetLayouts := wLayouts,
            rootTy? := .none, rootSlot? := .none, rootAlign? := .some ga.align.bytes } := by
    unfold resolveLiveMemEndpoint
    simp only [hNoBor, hGlob, hPow2, ProvenancePtr.tag]
  have hAddrNat : (st.baseAddr + UInt64.ofNat off).toNat = st.baseAddr.toNat + off := by
    rw [UInt64.toNat_add, vg_u64_toNat_ofNat (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hAddrNz : (st.baseAddr + UInt64.ofNat off == 0) = false := by
    cases hb : (st.baseAddr + UInt64.ofNat off == 0)
    · rfl
    · have := congrArg UInt64.toNat (eq_of_beq hb); rw [hAddrNat] at this; simp at this; omega
  have hModEq : (st.baseAddr + UInt64.ofNat off).toNat % u.width = off % u.width := by
    rw [hAddrNat]
    obtain ⟨k, hk⟩ := hBaseDiv
    rw [hk, Nat.mul_add_mod]
  have hSubAddr : (st.baseAddr + UInt64.ofNat off) - st.baseAddr = UInt64.ofNat off := by
    apply UInt64.toNat_inj.mp
    have hLe : st.baseAddr ≤ st.baseAddr + UInt64.ofNat off := by
      rw [UInt64.le_iff_toNat_le, hAddrNat]; omega
    rw [UInt64.toNat_sub_of_le _ _ hLe, hAddrNat, vg_u64_toNat_ofNat (by omega)]; omega
  have hNotLtBase : ¬ (st.baseAddr + UInt64.ofNat off < st.baseAddr) := by
    rw [UInt64.lt_iff_toNat_lt, hAddrNat]; omega
  have hResolveM : vgResolveOffset st ⟨Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off),
      some (.concrete st.allocId BorTag.one)⟩ = .ok (Miri.ABI.Size.ofBytes (UInt64.ofNat off)) := by
    unfold vgResolveOffset
    simp [Miri.ABI.Size.ofBytes, hNotLtBase, hSubAddr]
  have hCheckAlT : ∀ b : Bool, decide (off % u.width = 0) = b →
      checkRawPtrAccessAligned s s.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨ga.allocId, off⟩ 8) u.width true = if b then .ok () else .ub := by
    intro b hb
    unfold checkRawPtrAccessAligned
    cases u with
    | u8 =>
      have hbT : b = true := by rw [← hb]; simp [LMUintTy.width, Nat.mod_one]
      subst hbT
      simp [layoutPointerBytes, wLayouts, LMUintTy.width, hAidNz]
    | u32 =>
      have hMod : Nat.beq (Nat.mod off 4) 0 = b := by
        rw [← hb]; change Nat.beq (off % 4) 0 = decide (off % 4 = 0)
        by_cases h : off % 4 = 0
        · simp [h]
        · rw [decide_eq_false h]; cases hb0 : Nat.beq (off % 4) 0
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb0) h
      simp only [layoutPointerBytes, wLayouts, LMUintTy.width, hAidNz, hNoBor, hGlob, hPow2,
        ProvenancePtr.tag, checkKnownAllocAlign, hAlPos,
        show Nat.ble 4 ga.align.bytes = true from Nat.ble_eq.mpr hAlign, hMod,
        show Nat.beq 8 (Nat.div 64 8) = true from rfl,
        show Nat.ble 4 1 = false from rfl, Bool.false_and]
      cases b <;> rfl
  have hMiriEvalEq :
      Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) ()
        "volatile_load" #[] #[vgPtrOp annealTargetDataLayout u st.allocId (st.baseAddr + UInt64.ofNat off)]
        (.ret u.miriLayout) (some targetBb) st =
      match Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)) u.miriAlign with
      | .ok true =>
        match st.alloc.readScalar annealTargetDataLayout
            (allocRange (Miri.ABI.Size.ofBytes (UInt64.ofNat off)) (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width))) false with
        | .ok sc => .ok true { st with retVal? := some sc, nextBlock? := some targetBb }
        | .error e => .error (vgAllocErrToStepError e) st
      | .ok false => .error (.undefinedBehavior "misaligned pointer") st
      | .error e => .error (.invalidProgram (toString e)) st := by
    rw [miri_intrinsics_eval_volatile_load]
    cases u <;> (
      simp only [volatileGlobalIntrinsicHooks, vgPtrOp, LMUintTy.ptrLayout,
        LMUintTy.ptrTyId, LMUintTy.miriLayout, LMUintTy.miriAlign, LMUintTy.width,
        scalarLayoutData, translateSizeBytes,
        show translateAlignBytes 1 = { pow2 := 0 } by decide,
        show translateAlignBytes 4 = { pow2 := 2 } by decide,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, throw, throwThe,
        MonadExceptOf.throw, 
        Miri.Interpreter.Immediate.toScalar, vg_scalar_fromPointer_toPointer,
        show (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)).bytes = st.baseAddr + UInt64.ofNat off from rfl,
        hAddrNz, Bool.false_eq_true, ↓reduceIte,
        vgCheckAlign_eq]
      cases Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)) _ with
      | error e => dsimp only [EStateM.pure, EStateM.bind]
      | ok b =>
        cases b with
        | false => dsimp only [EStateM.pure, EStateM.bind]
        | true =>
          dsimp only [EStateM.pure, EStateM.bind]
          rw [hResolveM]
          dsimp only
          cases st.alloc.readScalar annealTargetDataLayout _ false <;> rfl)
  refine ⟨?cMis, ?cOob, ?cUninit, ?cOk⟩
  case cMis =>
    intro hMis
    have hTAl := hCheckAlT false (by simp [hMis])
    have hMAl : Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)) u.miriAlign = .ok false := by
      rw [vg_size_isAligned_uint, Miri.ABI.Size.ofBytes, hModEq]; simp [hMis]
    refine ⟨?_, by rw [hMiriEvalEq, hMAl]⟩
    unfold evalRawPtrLoadCall
    simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hNz, 
      hTAl, Bool.false_eq_true, ↓reduceIte]
  case cOob =>
    intro hAl hOob
    have hTAl := hCheckAlT true (by simp [hAl])
    have hMAl : Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)) u.miriAlign = .ok true := by
      rw [vg_size_isAligned_uint, Miri.ABI.Size.ofBytes, hModEq]; simp [hAl]
    have hBleF : Nat.ble (Nat.add off u.width) (length ga.bytes) = false := by
      rw [seq_length_eq]; cases hb : Nat.ble (Nat.add off u.width) ga.bytes.length
      · rfl
      · have := Nat.le_of_ble_eq_true hb; simp only [Nat.add_eq] at this; omega
    have hRdUb : readRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ u.width = .ub := by
      unfold readRawPtrEndpointBytes endpointAccessCheck
      simp only [hResEp, hBleF]
    obtain ⟨e, hRdM, hEKind⟩ := (vg_readScalar_u8_u32_spec st.alloc initAll u off
      (by rw [hSzA, hLenA]) hProvA hMask (by omega)).1 (by rw [hSzA]; exact hOob)
    refine ⟨?_, ?_⟩
    · unfold evalRawPtrLoadCall
      simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hEq0, Bool.not_false,
        hTAl, ↓reduceIte, hIntStep, hRdUb]
    · rw [hMiriEvalEq, hMAl, hRdM]
      rcases hEKind with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨_, rfl⟩
  case cUninit =>
    intro hAl hIn hF
    have hTAl := hCheckAlT true (by simp [hAl])
    have hMAl : Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)) u.miriAlign = .ok true := by
      rw [vg_size_isAligned_uint, Miri.ABI.Size.ofBytes, hModEq]; simp [hAl]
    have hBleT : Nat.ble (Nat.add off u.width) ga.bytes.length = true := Nat.ble_eq.mpr hIn
    have hWin : Nat.ble 0 off = true := rfl
    have hGaNone := hInitBytes.2 hF
    have hSliceEq : ((ga.bytes.drop off).take u.width).map optByteToAbstract =
        List.replicate u.width .uninit := by
      rw [hGaNone, List.drop_replicate, List.take_replicate,
        show min u.width (ga.bytes.length - off) = u.width by omega, List.map_replicate]
      rfl
    have hRdOk : readRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ u.width =
        .ok (s.memory.borrows, List.replicate u.width .uninit) := by
      unfold readRawPtrEndpointBytes endpointAccessCheck endpointBorrowsAfterRead readRootAbstractBytes
      simp only [hResEp, seq_length_eq, hBleT, hEq0, hWin, Bool.true_and,
        show layoutPointerBytes wLayouts = 8 from rfl,
        globalAllocSlice_no_relocs ga hRel0, sliceAbstractBytes_map_opt ga.bytes off u.width hIn,
        hSliceEq]
    have hDecUb : decodeRawPtrLoadValue s.memory wBody.localDecls wLayouts
        { kind := simRigidTy u, layoutIdx := simLayIdx u } (List.replicate u.width .uninit) = .ub := by
      cases u <;> (
        unfold decodeRawPtrLoadValue validateTypedBytes
        dsimp only [simRigidTy, simLayIdx, List.replicate, resolveConsistentLayout?,
          consistentExplicitLayout?, wLayouts, get?, List.getElem?_cons_succ, List.getElem?_cons_zero,
          validateTypedBytesForLayoutIdx, validateScalarLayoutBytes, hasUninitByte]
        rfl)
    obtain ⟨bad, hRdM⟩ := (vg_readScalar_u8_u32_spec st.alloc initAll u off
      (by rw [hSzA, hLenA]) hProvA hMask (by omega)).2.1 (by rw [hSzA]; exact hIn) hF
    refine ⟨?_, ?_⟩
    · unfold evalRawPtrLoadCall
      simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hEq0, Bool.not_false,
        hTAl, ↓reduceIte, hIntStep, hRdOk, hDecUb]
    · rw [hMiriEvalEq, hMAl, hRdM]; exact ⟨_, rfl⟩
  case cOk =>
    intro hAl hIn hT
    have hTAl := hCheckAlT true (by simp [hAl])
    have hMAl : Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)) u.miriAlign = .ok true := by
      rw [vg_size_isAligned_uint, Miri.ABI.Size.ofBytes, hModEq]; simp [hAl]
    obtain ⟨raw, hRawGa⟩ := hInitBytes.1 hT
    have hRawArr : (vgAllocRaw st.alloc).toList = raw := hRel.raw_eq_of_all_init hRawGa
    let ds : List UInt8 := (raw.drop off).take u.width
    have hDsLen : ds.length = u.width := by
      have hrl : raw.length = ga.bytes.length := by rw [hRawGa, List.length_map]
      simp [ds]; omega
    have hDsGa : (ga.bytes.drop off).take u.width = ds.map some := by
      rw [hRawGa, ← List.map_drop, ← List.map_take]
    have hExEq : ((vgAllocRaw st.alloc).extract off (off + u.width)).toList = ds := by
      rw [Array.toList_extract, hRawArr, List.extract_eq_take_drop, Nat.add_sub_cancel_left]
    have hRdM := (vg_readScalar_u8_u32_spec st.alloc initAll u off
      (by rw [hSzA, hLenA]) hProvA hMask (by omega)).2.2 (by rw [hSzA]; exact hIn) hT
    rw [hExEq] at hRdM
    have hBleT : Nat.ble (Nat.add off u.width) ga.bytes.length = true := Nat.ble_eq.mpr hIn
    have hWin : Nat.ble 0 off = true := rfl
    have hRdOk : readRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ u.width =
        .ok (s.memory.borrows, ds.map (fun b => AbstractByte.init b none)) := by
      unfold readRawPtrEndpointBytes endpointAccessCheck endpointBorrowsAfterRead readRootAbstractBytes
      simp only [hResEp, seq_length_eq, hBleT, hEq0, hWin, Bool.true_and,
        show layoutPointerBytes wLayouts = 8 from rfl,
        globalAllocSlice_no_relocs ga hRel0, sliceAbstractBytes_map_opt ga.bytes off u.width hIn,
        hDsGa, List.map_map]
      rfl
    have hDecOk : decodeRawPtrLoadValue s.memory wBody.localDecls wLayouts
        { kind := simRigidTy u, layoutIdx := simLayIdx u }
        (ds.map (fun b => AbstractByte.init b none)) =
        .ok (.scalar ⟨lmLeValue ds, u.width⟩) := by
      cases u with
      | u8 =>
        match hEq : ds with
        | [b0] => exact u8_decode_roundtrip s.memory b0
        | [] | _ :: _ :: _ => simp [LMUintTy.width] at hDsLen
      | u32 =>
        match hEq : ds with
        | [b0, b1, b2, b3] => exact u32_decode_roundtrip s.memory b0 b1 b2 b3
        | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
          simp [LMUintTy.width] at hDsLen
    obtain ⟨slot, hGetSlot, hSlotNe⟩ := hDestSlot
    obtain ⟨hSetLoc, hGetLoc'⟩ := seq_set?_of_get?_some s.frame.locals destLoc slot
      (.init (.scalar ⟨lmLeValue ds, u.width⟩)) hGetSlot
    have hValLt : lmLeValue ds < 2 ^ (8 * u.width) := by rw [← hDsLen]; exact lmLeValue_lt ds
    have hValTy : validateValueForTy? wLayouts
        (placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] })
        (.scalar ⟨lmLeValue ds, u.width⟩) = true := by
      rw [hDestTy]
      cases u with
      | u8 =>
        simp only [LMUintTy.width] at hValLt
        have hlt : Nat.blt (lmLeValue ds) 256 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
        simp [validateValueForTy?, simRigidTy, simLayIdx]
      | u32 =>
        simp only [LMUintTy.width] at hValLt
        have hlt : Nat.blt (lmLeValue ds) 4294967296 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
        simp [validateValueForTy?, simRigidTy, simLayIdx]
    let s' : MachineState := {
      frame := ⟨targetBb, 0, s.frame.locals.set destLoc (.init (.scalar ⟨lmLeValue ds, u.width⟩))⟩,
      memory := { s.memory with
        borrows := invalidateConflictingBorrows s.memory.borrows destLoc .none (length s.memory.callStack) } }
    have hWrRet : writeRawPtrIntrinsicReturn s wBody.localDecls wLayouts s.frame.locals
        { local_ := destLoc, projection := [] } (.some targetBb) (.scalar ⟨lmLeValue ds, u.width⟩) =
        MirStepNode.step s' := by
      have hDeclsCons : ∃ d ds_, wBody.localDecls = d :: ds_ := ⟨_, _, rfl⟩
      rcases hDeclsCons with ⟨d, dsDecls, hDeclsEq⟩
      unfold writeRawPtrIntrinsicReturn writeIntrinsicReturnWithProtectors writeReturnDestination
      rw [hValTy, hDeclsEq]
      cases hSlot : slot with
      | dead => exact absurd hSlot hSlotNe
      | uninit => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
      | init _ => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
    let msc : Miri.Memory.ScalarInt := vgUintScalarInt u (lmLeValue ds)
    let st' : VolatileGlobalState := { st with retVal? := some (Scalar.fromScalarInt msc), nextBlock? := some targetBb }
    refine ⟨s', st', msc, ds, hDsGa, ?_, hGetLoc', ?_, rfl, rfl,
      ⟨hValLt, vgUintScalarInt_size u _, vgUintScalarInt_data u _ hValLt⟩, hRel⟩
    · unfold evalRawPtrLoadCall
      simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hEq0, Bool.not_false,
        hTAl, ↓reduceIte, hIntStep, hRdOk, hDecOk, hWrRet]
    · rw [hMiriEvalEq, hMAl, hRdM]

/-- **Universal Step Simulation 2 (`volatile_store`)**: for EVERY `u ∈ {u8, u32}`, EVERY live
initialized global `ga` related by `RelGlobalAlloc` to Miri's `st.alloc`, EVERY byte offset `off`
(null and provenance-free integer pointers are outside the live-allocation hypotheses and
classified in `DIV-LM-VOLATILE-MMIO`), and EVERY canonical value `v < 2^(8*u.width)`,
`Trusted.V06.evalRawPtrStoreCall true true` agrees in outcome
class and post-state with unmodified `Miri.Interpreter.Intrinsics.eval (volatileGlobalIntrinsicHooks ...) () "volatile_store"`:
1. Misaligned: BOTH fault UB;
2. Aligned, immutable `static` (`ga.mutability = .not`): BOTH fault UB (`.fail .ub` ↔ `.readOnlyAllocation`);
3. Aligned, mutable, OOB: BOTH fault UB;
4. Aligned, mutable, in-bounds: BOTH mutate `[off .. off + u.width)` identically and preserve `RelGlobalAlloc`! -/
theorem sim_volatile_store_intrinsics_eval
    (u : LMUintTy) (s : MachineState) (ga : CapturedAllocation) (off v : Nat)
    (target : ResolvedCallTarget) (argOps : List Operand)
    (destLoc : Nat) (targetBb : BasicBlockIdx)
    (st : VolatileGlobalState) (raw : List UInt8)
    (hAllocId : ga.allocId ≠ 0)
    (hAlign : u.width ≤ ga.align.bytes)
    (hBaseDiv : u.width ∣ st.baseAddr.toNat)
    (hOffFit : st.baseAddr.toNat + off + u.width < 2 ^ 64)
    (hv : v < 2 ^ (8 * u.width))
    (hNoBor : lookupBorrow s.memory.borrows ga.allocId = .none)
    (hGlob : lookupGlobalAlloc s.memory.globals ga.allocId = .some ga)
    (hBytes : ga.bytes = raw.map some)
    (hRel : RelGlobalAlloc ga st.baseAddr st.allocId st.alloc)
    (hMask : st.alloc.initializationMask = InitMask.new st.alloc.byteSize true)
    (hPt : resolveIntrinsicPointeeTy? target wBody.localDecls wLayouts argOps = .some (simRigidTy u))
    (hFull : resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts argOps (simRigidTy u) =
      { kind := simRigidTy u, layoutIdx := simLayIdx u })
    (hDestTy : placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] } =
      .some { kind := .tuple [], layoutIdx := 0 })
    (hDestSlot : ∃ slot, get? s.frame.locals destLoc = .some slot ∧ slot ≠ .dead)
    (hNoProt : hasProtectedWriteConflict s.memory.borrows s.memory.activeProtectors
      destLoc .none .nil 0 0 (length s.memory.callStack) = false) :
    let h := volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64
    let ptrOp := vgPtrOp annealTargetDataLayout u st.allocId (st.baseAddr + UInt64.ofNat off)
    let valOp := vgUintOp u v
    let tRes := evalRawPtrStoreCall true true s target wBody.localDecls wLayouts argOps
      [.ptr ⟨ga.allocId, off⟩ 8, .scalar ⟨v, u.width⟩] s.frame.locals
      { local_ := destLoc, projection := [] } (.some targetBb)
    let mRes := Intrinsics.eval h () "volatile_store" #[] #[ptrOp, valOp] (.ret vgUnitLayout) (some targetBb) st
    (off % u.width ≠ 0 →
      tRes = MirStepNode.fail .ub ∧
      mRes = .error (.undefinedBehavior "misaligned pointer") st) ∧
    (off % u.width = 0 → ga.mutability = .not →
      tRes = MirStepNode.fail .ub ∧
      mRes = .error (.undefinedBehavior "write to read-only allocation") st) ∧
    (off % u.width = 0 → ga.mutability = .mut → ga.bytes.length < off + u.width →
      tRes = MirStepNode.fail .ub ∧
      mRes = .error (.undefinedBehavior "memory access out of bounds") st) ∧
    (off % u.width = 0 → ga.mutability = .mut → off + u.width ≤ ga.bytes.length →
      ∃ s' ga' st',
        tRes = MirStepNode.step s' ∧
        lookupGlobalAlloc s'.memory.globals ga.allocId = .some ga' ∧
        ga'.bytes = (raw.take off ++ lmLeBytes v u.width ++ raw.drop (off + u.width)).map some ∧
        mRes = .ok true st' ∧
        st'.nextBlock? = some targetBb ∧
        RelGlobalAlloc ga' st'.baseAddr st'.allocId st'.alloc) := by
  dsimp only
  have ⟨hRel0, hPow2, hMutIff, hSzA, hLenA, h64, hBaseNz, hBaseFit, hProvA, _, _, hAidEq⟩ := hRel
  have hAidNz : Nat.beq ga.allocId 0 = false := by
    cases hb : Nat.beq ga.allocId 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hAllocId
  have hAlPos : Nat.blt 0 ga.align.bytes = true := by
    unfold Nat.blt; rw [Nat.ble_eq]; cases u <;> simp [LMUintTy.width] at hAlign <;> omega
  have hRawArr : (vgAllocRaw st.alloc).toList = raw := hRel.raw_eq_of_all_init hBytes
  have hNull : isNullThinPtr s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .some false := by
    unfold isNullThinPtr; simp [layoutPointerBytes, wLayouts, hAidNz]
  have hSized : isUnsizedRigidTy 8 (simRigidTy u) = false := by cases u <;> rfl
  have hInh : isUninhabitedTy wBody.localDecls wLayouts 8
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = false := by cases u <;> rfl
  have hElemLay : resolveRawPtrElemLayout? wBody.localDecls wLayouts (simRigidTy u)
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = .some (u.width, u.width) := by
    cases u <;> rfl
  have hIsize : Nat.ble u.width (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1) = true := by
    cases u <;> rfl
  have hEq0 : Nat.beq u.width 0 = false := by cases u <;> rfl
  have hNz : Bool.not (Nat.beq u.width 0) = true := by cases u <;> rfl
  have hIntStep : rawPtrIntAddrAccessStep? true s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .none := by
    unfold rawPtrIntAddrAccessStep? rawAccessIntAddr?
    simp [layoutPointerBytes, wLayouts, hAidNz]
  have hEncTrusted : encodeRawPtrStoreValue s.memory wBody.localDecls wLayouts
      { kind := simRigidTy u, layoutIdx := simLayIdx u } u.width (.scalar ⟨v, u.width⟩) =
      .ok ((lmLeBytes v u.width).map (fun b => AbstractByte.init b none)) := by
    cases u with
    | u8 =>
      simp only [LMUintTy.width] at hv
      have hlt : Nat.blt v 256 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
      have hBB : validateBlackBoxValue s.memory wBody.localDecls wLayouts defaultCodecFuel
          { kind := .uint .u8, layoutIdx := 1 } (.scalar ⟨v, 1⟩) = .valid := by
        unfold validateBlackBoxValue; dsimp only [scalarModulus]; rw [hlt]; rfl
      have hEnc : encodeRawValueBytes s.memory wBody.localDecls wLayouts defaultCodecFuel
          (.some { kind := .uint .u8, layoutIdx := 1 }) (.scalar ⟨v, 1⟩) =
          .some [.init (UInt8.ofNat (v % 256)) none] := by
        unfold encodeRawValueBytes
        dsimp only [resolveConsistentLayout?, consistentExplicitLayout?, wLayouts,
          get?, List.getElem?_cons_succ, List.getElem?_cons_zero, encodeLeafForScalarLayout,
          encodeScalarBytes, encodeLittleEndianBytes, encodePlainLittleEndianBytes]
        change Option.some [AbstractByte.init (UInt8.ofNat v) none] = _
        rw [uint8_ofNat_mod]
      unfold encodeRawPtrStoreValue
      dsimp only [simRigidTy, simLayIdx, LMUintTy.width, lmLeBytes, List.map, rawPtrBareScalarStructLayout?]
      rw [hBB, hEnc]; rfl
    | u32 =>
      simp only [LMUintTy.width] at hv
      have hlt : Nat.blt v 4294967296 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
      have hBB : validateBlackBoxValue s.memory wBody.localDecls wLayouts defaultCodecFuel
          { kind := .uint .u32, layoutIdx := 2 } (.scalar ⟨v, 4⟩) = .valid := by
        unfold validateBlackBoxValue; dsimp only [scalarModulus]; rw [hlt]; rfl
      have hEnc : encodeRawValueBytes s.memory wBody.localDecls wLayouts defaultCodecFuel
          (.some { kind := .uint .u32, layoutIdx := 2 }) (.scalar ⟨v, 4⟩) =
          .some ((lmLeBytes v 4).map (fun b => AbstractByte.init b none)) := by
        unfold encodeRawValueBytes
        dsimp only [resolveConsistentLayout?, consistentExplicitLayout?, wLayouts,
          get?, List.getElem?_cons_succ, List.getElem?_cons_zero, encodeLeafForScalarLayout,
          encodeScalarBytes, encodeLittleEndianBytes, encodePlainLittleEndianBytes, lmLeBytes, List.map]
        change Option.some [AbstractByte.init (UInt8.ofNat v) none,
          AbstractByte.init (UInt8.ofNat (v / 256)) none,
          AbstractByte.init (UInt8.ofNat (v / 256 / 256)) none,
          AbstractByte.init (UInt8.ofNat (v / 256 / 256 / 256)) none] = _
        simp only [uint8_ofNat_mod]
      unfold encodeRawPtrStoreValue
      dsimp only [simRigidTy, simLayIdx, LMUintTy.width, rawPtrBareScalarStructLayout?]
      rw [hBB, hEnc]; rfl
  have hResEp : resolveLiveMemEndpoint s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ =
      .ok { allocKey := .global ga.allocId, allocSize := length ga.bytes, effOff := off,
            tagWindow := .some (0, length ga.bytes), borrow? := .none, globalAlloc? := .some ga,
            targetDecls := wBody.localDecls, targetLayouts := wLayouts,
            rootTy? := .none, rootSlot? := .none, rootAlign? := .some ga.align.bytes } := by
    unfold resolveLiveMemEndpoint
    simp only [hNoBor, hGlob, hPow2, ProvenancePtr.tag]
  have hAddrNat : (st.baseAddr + UInt64.ofNat off).toNat = st.baseAddr.toNat + off := by
    rw [UInt64.toNat_add, vg_u64_toNat_ofNat (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hAddrNz : (st.baseAddr + UInt64.ofNat off == 0) = false := by
    cases hb : (st.baseAddr + UInt64.ofNat off == 0)
    · rfl
    · have := congrArg UInt64.toNat (eq_of_beq hb); rw [hAddrNat] at this; simp at this; omega
  have hModEq : (st.baseAddr + UInt64.ofNat off).toNat % u.width = off % u.width := by
    rw [hAddrNat]; obtain ⟨k, hk⟩ := hBaseDiv; rw [hk, Nat.mul_add_mod]
  have hSubAddr : (st.baseAddr + UInt64.ofNat off) - st.baseAddr = UInt64.ofNat off := by
    apply UInt64.toNat_inj.mp
    have hLe : st.baseAddr ≤ st.baseAddr + UInt64.ofNat off := by
      rw [UInt64.le_iff_toNat_le, hAddrNat]; omega
    rw [UInt64.toNat_sub_of_le _ _ hLe, hAddrNat, vg_u64_toNat_ofNat (by omega)]; omega
  have hNotLtBase : ¬ (st.baseAddr + UInt64.ofNat off < st.baseAddr) := by
    rw [UInt64.lt_iff_toNat_lt, hAddrNat]; omega
  have hResolveM : vgResolveOffset st ⟨Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off),
      some (.concrete st.allocId BorTag.one)⟩ = .ok (Miri.ABI.Size.ofBytes (UInt64.ofNat off)) := by
    unfold vgResolveOffset; simp [Miri.ABI.Size.ofBytes, hNotLtBase, hSubAddr]
  have hCheckAlT : ∀ b : Bool, decide (off % u.width = 0) = b →
      checkRawPtrAccessAligned s s.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨ga.allocId, off⟩ 8) u.width true = if b then .ok () else .ub := by
    intro b hb
    unfold checkRawPtrAccessAligned
    cases u with
    | u8 =>
      have hbT : b = true := by rw [← hb]; simp [LMUintTy.width, Nat.mod_one]
      subst hbT
      simp [layoutPointerBytes, wLayouts, LMUintTy.width, hAidNz]
    | u32 =>
      have hMod : Nat.beq (Nat.mod off 4) 0 = b := by
        rw [← hb]; change Nat.beq (off % 4) 0 = decide (off % 4 = 0)
        by_cases h : off % 4 = 0
        · simp [h]
        · rw [decide_eq_false h]; cases hb0 : Nat.beq (off % 4) 0
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb0) h
      simp only [layoutPointerBytes, wLayouts, LMUintTy.width, hAidNz, hNoBor, hGlob, hPow2,
        ProvenancePtr.tag, checkKnownAllocAlign, hAlPos,
        show Nat.ble 4 ga.align.bytes = true from Nat.ble_eq.mpr hAlign, hMod,
        show Nat.beq 8 (Nat.div 64 8) = true from rfl,
        show Nat.ble 4 1 = false from rfl, Bool.false_and]
      cases b <;> rfl
  have hMiriEvalEq :
      Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) ()
        "volatile_store" #[]
        #[vgPtrOp annealTargetDataLayout u st.allocId (st.baseAddr + UInt64.ofNat off), vgUintOp u v]
        (.ret vgUnitLayout) (some targetBb) st =
      match Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)) u.miriAlign with
      | .ok true =>
        match Allocation.writeScalar annealTargetDataLayout
            (allocRange (Miri.ABI.Size.ofBytes (UInt64.ofNat off)) (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)))
            (Scalar.fromScalarInt (vgUintScalarInt u v)) st.alloc with
        | .ok () alloc' => .ok true { st with alloc := alloc', nextBlock? := some targetBb }
        | .error e _ => .error (vgAllocErrToStepError e) st
      | .ok false => .error (.undefinedBehavior "misaligned pointer") st
      | .error e => .error (.invalidProgram (toString e)) st := by
    rw [miri_intrinsics_eval_volatile_store]
    cases u <;> (
      simp only [volatileGlobalIntrinsicHooks, vgPtrOp, vgUintOp, LMUintTy.ptrLayout,
        LMUintTy.ptrTyId, LMUintTy.miriLayout, LMUintTy.miriAlign, LMUintTy.width,
        scalarLayoutData, translateSizeBytes,
        show translateAlignBytes 1 = { pow2 := 0 } by decide,
        show translateAlignBytes 4 = { pow2 := 2 } by decide,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, throw, throwThe,
        MonadExceptOf.throw, 
        Miri.Interpreter.Immediate.toScalar, vg_scalar_fromPointer_toPointer,
        show (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)).bytes = st.baseAddr + UInt64.ofNat off from rfl,
        hAddrNz, Bool.false_eq_true, ↓reduceIte,
        vgCheckAlign_eq]
      cases Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)) _ with
      | error e => dsimp only [EStateM.pure, EStateM.bind]
      | ok b =>
        cases b with
        | false => dsimp only [EStateM.pure, EStateM.bind]
        | true =>
          dsimp only [EStateM.pure, EStateM.bind]
          rw [hResolveM]
          dsimp only
          cases Allocation.writeScalar annealTargetDataLayout _ _ st.alloc <;> rfl)
  have hWrSpec := vg_writeScalar_u8_u32_spec st.alloc u off v (by rw [hSzA, hLenA]) hProvA hMask hv (by omega)
  refine ⟨?cMis, ?cRO, ?cOob, ?cOk⟩
  case cMis =>
    intro hMis
    have hTAl := hCheckAlT false (by simp [hMis])
    have hMAl : Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)) u.miriAlign = .ok false := by
      rw [vg_size_isAligned_uint, Miri.ABI.Size.ofBytes, hModEq]; simp [hMis]
    refine ⟨?_, by rw [hMiriEvalEq, hMAl]⟩
    unfold evalRawPtrStoreCall
    simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hNz, 
      hEncTrusted, hTAl, Bool.false_eq_true, ↓reduceIte]
  case cRO =>
    intro hAl hRO
    have hTAl := hCheckAlT true (by simp [hAl])
    have hMAl : Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)) u.miriAlign = .ok true := by
      rw [vg_size_isAligned_uint, Miri.ABI.Size.ofBytes, hModEq]; simp [hAl]
    have hARo : st.alloc.mutability = .Not := hRel.mut_iff.2 hRO
    have hWrUb : writeRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩
        ((lmLeBytes v u.width).map (fun b => AbstractByte.init b none)) = .ub := by
      unfold writeRawPtrEndpointBytes endpointAccessCheck rawPtrEndpointWritable
      simp only [hResEp, seq_length_eq, List.length_map, lmLeBytes_length]
      cases Nat.ble (Nat.add off u.width) ga.bytes.length with
      | false => rfl
      | true => simp [hRO, hEq0, show Nat.ble 0 off = true from rfl]
    refine ⟨?_, by rw [hMiriEvalEq, hMAl, hWrSpec.1 hARo]; rfl⟩
    unfold evalRawPtrStoreCall
    simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hEq0, Bool.not_false,
      hEncTrusted, hTAl, ↓reduceIte, hIntStep, hWrUb]
  case cOob =>
    intro hAl hMut hOob
    have hTAl := hCheckAlT true (by simp [hAl])
    have hMAl : Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)) u.miriAlign = .ok true := by
      rw [vg_size_isAligned_uint, Miri.ABI.Size.ofBytes, hModEq]; simp [hAl]
    have hAMut : st.alloc.mutability = .Mut := hRel.mut_iff.1 hMut
    have hBleF : Nat.ble (Nat.add off u.width) ga.bytes.length = false := by
      cases hb : Nat.ble (Nat.add off u.width) ga.bytes.length
      · rfl
      · have := Nat.le_of_ble_eq_true hb; simp only [Nat.add_eq] at this; omega
    have hWrUb : writeRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩
        ((lmLeBytes v u.width).map (fun b => AbstractByte.init b none)) = .ub := by
      unfold writeRawPtrEndpointBytes endpointAccessCheck
      simp only [hResEp, seq_length_eq, List.length_map, lmLeBytes_length, hBleF]
    obtain ⟨r', s', hWrM⟩ := hWrSpec.2.1 hAMut (by rw [hSzA]; exact hOob)
    refine ⟨?_, by rw [hMiriEvalEq, hMAl, hWrM]; rfl⟩
    unfold evalRawPtrStoreCall
    simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hEq0, Bool.not_false,
      hEncTrusted, hTAl, ↓reduceIte, hIntStep, hWrUb]
  case cOk =>
    intro hAl hMut hIn
    have hTAl := hCheckAlT true (by simp [hAl])
    have hMAl : Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)) u.miriAlign = .ok true := by
      rw [vg_size_isAligned_uint, Miri.ABI.Size.ofBytes, hModEq]; simp [hAl]
    have hAMut : st.alloc.mutability = .Mut := hRel.mut_iff.1 hMut
    obtain ⟨a', hWrM, hSz', hLen', hMut', hProv', hMask', hRaw'⟩ := hWrSpec.2.2 hAMut (by rw [hSzA]; exact hIn)
    rw [hRawArr] at hRaw'
    let newRaw : List UInt8 := raw.take off ++ lmLeBytes v u.width ++ raw.drop (off + u.width)
    let ga' : CapturedAllocation :=
      { allocId := ga.allocId, bytes := newRaw.map some, relocations := [], align := ga.align, mutability := ga.mutability }
    have hNewLen : ga'.bytes.length = ga.bytes.length := by
      have hrl : raw.length = ga.bytes.length := by rw [hBytes, List.length_map]
      simp [ga', newRaw, lmLeBytes_length]; omega
    have hBleT : Nat.ble (Nat.add off u.width) ga.bytes.length = true := Nat.ble_eq.mpr hIn
    have hWrAt : writeAbstractBytesAt (ga.bytes.map optByteToAbstract) off
        ((lmLeBytes v u.width).map (fun b => AbstractByte.init b none)) =
        .some (ga'.bytes.map optByteToAbstract) := by
      rw [writeAbstractBytesAt_eq _ _ off (by simp [lmLeBytes_length]; exact hIn)]
      congr 1
      simp [ga', newRaw, hBytes, lmLeBytes_length, List.map_append, List.map_take, List.map_drop, List.map_map, Function.comp_def, optByteToAbstract]
    obtain ⟨gs', hUpdGs, hLuGs⟩ := updateGlobalAllocById_some_of_lookup s.memory.globals ga ga' rfl hGlob
    have hCommit : writeRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩
        ((lmLeBytes v u.width).map (fun b => AbstractByte.init b none)) =
        .ok (s.frame.locals, { s.memory with globals := gs' }) := by
      have hWin : Nat.ble 0 off = true := rfl
      unfold writeRawPtrEndpointBytes endpointAccessCheck rawPtrEndpointWritable
        endpointBorrowsAfterWrite readRootAbstractBytes commitRootAbstractBytes
      simp only [hResEp, seq_length_eq, List.length_map, lmLeBytes_length, hBleT, hEq0, hWin,
        Bool.true_and, show layoutPointerBytes wLayouts = 8 from rfl,
        hMut, globalAllocSlice_no_relocs ga hRel0, hWrAt, List.length_map, hNewLen, Nat.beq_refl,
        abstractBytesToGlobalOptBytes_map_opt, buildGlobalRelocsAux_map_opt]
      have hReread : globalAllocSliceToAbstractBytes ga' 0 ga.bytes.length 8 =
          .some (ga'.bytes.map optByteToAbstract) := by
        rw [← hNewLen]; exact globalAllocSlice_no_relocs ga' rfl
      have hGa'Mut : (⟨ga.allocId, ga'.bytes, [], ga.align, .mut⟩ : CapturedAllocation) = ga' := by
        dsimp only [ga']; rw [hMut]
      rw [hGa'Mut, hReread]; dsimp only; rw [abstractBytesEq_refl_opt]; dsimp only; rw [hUpdGs]
    obtain ⟨slot, hGetSlot, hSlotNe⟩ := hDestSlot
    obtain ⟨hSetLoc, _⟩ := seq_set?_of_get?_some s.frame.locals destLoc slot (.init .unit) hGetSlot
    have hValTy : validateValueForTy? wLayouts
        (placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] }) .unit = true := by
      rw [hDestTy]
    let s' : MachineState := {
      frame := ⟨targetBb, 0, s.frame.locals.set destLoc (.init .unit)⟩,
      memory := { s.memory with
        globals := gs',
        borrows := invalidateConflictingBorrows s.memory.borrows destLoc .none (length s.memory.callStack) } }
    have hWrRet : writeRawPtrIntrinsicReturn { s with memory := { s.memory with globals := gs' } }
        wBody.localDecls wLayouts s.frame.locals
        { local_ := destLoc, projection := [] } (.some targetBb) .unit = MirStepNode.step s' := by
      have hDeclsCons : ∃ d ds_, wBody.localDecls = d :: ds_ := ⟨_, _, rfl⟩
      rcases hDeclsCons with ⟨d, dsDecls, hDeclsEq⟩
      unfold writeRawPtrIntrinsicReturn writeIntrinsicReturnWithProtectors writeReturnDestination
      rw [hValTy, hDeclsEq]
      cases hSlot : slot with
      | dead => exact absurd hSlot hSlotNe
      | uninit => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
      | init _ => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
    let st' : VolatileGlobalState := { st with alloc := a', nextBlock? := some targetBb }
    have hRel' : RelGlobalAlloc ga' st'.baseAddr st'.allocId st'.alloc :=
      RelGlobalAlloc.of_raw_init rfl hPow2 (by simp [st', ga', hMut, hMut']) rfl
        (by rw [hSz', hSzA, hNewLen]) (by rw [hLen', hLenA, hNewLen]) (by rw [hNewLen]; exact h64)
        hBaseNz (by rw [hNewLen]; exact hBaseFit) hProv' (by rw [hSz']; exact hMask') hRaw' hAidEq
    refine ⟨s', ga', st', ?_, hLuGs, rfl, by rw [hMiriEvalEq, hMAl, hWrM], rfl, hRel'⟩
    unfold evalRawPtrStoreCall
    simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hEq0, Bool.not_false,
      hEncTrusted, hTAl, ↓reduceIte, hIntStep, hCommit, hWrRet]

/-- **Universal Step Simulation 3 (`volatile_set_memory`)**: for EVERY `u ∈ {u8, u32}`, EVERY
initialized global `ga` related by `RelGlobalAlloc` to Miri's `st.alloc`, EVERY aligned offset `off`,
byte `byte : UInt8`, and count `count : UInt64`, `Trusted.V06.evalVolatileSetMemoryCall` agrees in
outcome class and post-state with unmodified
`Miri.Interpreter.Intrinsics.eval (volatileGlobalIntrinsicHooks ...) () "volatile_set_memory"`:
1. `isize::MAX` overflow (`count * u.width > 2^63 - 1`): BOTH fault UB;
2. `count = 0` (aligned): BOTH step as a no-op preserving `RelGlobalAlloc`;
3. `count > 0`, immutable `static`: BOTH fault UB (`.fail .ub` ↔ `.readOnlyAllocation`);
4. `count > 0`, mutable, OOB: BOTH fault UB;
5. `count > 0`, mutable, in-bounds: BOTH fill `[off .. off + count * u.width)` with `byte` and preserve `RelGlobalAlloc`! -/
theorem sim_volatile_set_memory_intrinsics_eval
    (u : LMUintTy) (s : MachineState) (ga : CapturedAllocation) (off : Nat)
    (byte : UInt8) (count : UInt64)
    (target : ResolvedCallTarget) (argOps : List Operand)
    (destLoc : Nat) (targetBb : BasicBlockIdx)
    (st : VolatileGlobalState) (raw : List UInt8)
    (hAllocId : ga.allocId ≠ 0)
    (hAlign : u.width ≤ ga.align.bytes)
    (hOffAl : off % u.width = 0)
    (hBaseFitOff : st.baseAddr.toNat + off < 2 ^ 64)
    (hNoBor : lookupBorrow s.memory.borrows ga.allocId = .none)
    (hGlob : lookupGlobalAlloc s.memory.globals ga.allocId = .some ga)
    (hBytes : ga.bytes = raw.map some)
    (hRel : RelGlobalAlloc ga st.baseAddr st.allocId st.alloc)
    (hMask : st.alloc.initializationMask = InitMask.new st.alloc.byteSize true)
    (hPt : resolveIntrinsicPointeeTy? target wBody.localDecls wLayouts argOps = .some (simRigidTy u))
    (hFull : resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts argOps (simRigidTy u) =
      { kind := simRigidTy u, layoutIdx := simLayIdx u })
    (hDestTy : placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] } =
      .some { kind := .tuple [], layoutIdx := 0 })
    (hDestSlot : ∃ slot, get? s.frame.locals destLoc = .some slot ∧ slot ≠ .dead)
    (hNoProt : hasProtectedWriteConflict s.memory.borrows s.memory.activeProtectors
      destLoc .none .nil 0 0 (length s.memory.callStack) = false) :
    let h := volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64
    let dstOp := vgPtrOp annealTargetDataLayout u st.allocId (st.baseAddr + UInt64.ofNat off)
    let tRes := evalVolatileSetMemoryCall s target wBody.localDecls wLayouts argOps
      [.ptr ⟨ga.allocId, off⟩ 8, .scalar ⟨byte.toNat, 1⟩, .scalar ⟨count.toNat, 8⟩]
      s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb)
    let mRes := Intrinsics.eval h () "volatile_set_memory" #[]
      #[dstOp, vgU8Op byte, vgUsizeOp annealTargetDataLayout count]
      (.ret vgUnitLayout) (some targetBb) st
    let total := count.toNat * u.width
    (2 ^ 63 - 1 < total →
      tRes = MirStepNode.fail .ub ∧
      mRes = .error (.undefinedBehavior "overflow computing total size of write_bytes") st) ∧
    (count = 0 →
      ∃ s' st',
        tRes = MirStepNode.step s' ∧
        lookupGlobalAlloc s'.memory.globals ga.allocId = .some ga ∧
        mRes = .ok true st' ∧
        st'.nextBlock? = some targetBb ∧
        RelGlobalAlloc ga st'.baseAddr st'.allocId st'.alloc) ∧
    (0 < count.toNat → total ≤ 2 ^ 63 - 1 → off + total ≤ ga.bytes.length → ga.mutability = .not →
      tRes = MirStepNode.fail .ub ∧
      mRes = .error (.undefinedBehavior "write to read-only allocation") st) ∧
    (0 < count.toNat → total ≤ 2 ^ 63 - 1 → off + total < 2 ^ 64 → ga.bytes.length < off + total →
      tRes = MirStepNode.fail .ub ∧
      mRes = .error (.undefinedBehavior "memory access out of bounds") st) ∧
    (0 < count.toNat → total ≤ 2 ^ 63 - 1 → off + total ≤ ga.bytes.length → ga.mutability = .mut →
      ∃ s' ga' st',
        tRes = MirStepNode.step s' ∧
        lookupGlobalAlloc s'.memory.globals ga.allocId = .some ga' ∧
        ga'.bytes = (raw.take off ++ List.replicate total byte ++ raw.drop (off + total)).map some ∧
        mRes = .ok true st' ∧
        st'.nextBlock? = some targetBb ∧
        RelGlobalAlloc ga' st'.baseAddr st'.allocId st'.alloc) := by
  dsimp only
  have ⟨hRel0, hPow2, hMutIff, hSzA, hLenA, h64, hBaseNz, hBaseFit, hProvA, _, _, hAidEq⟩ := hRel
  have hAidNz : Nat.beq ga.allocId 0 = false := by
    cases hb : Nat.beq ga.allocId 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hAllocId
  have hAlPos : Nat.blt 0 ga.align.bytes = true := by
    unfold Nat.blt; rw [Nat.ble_eq]; cases u <;> simp [LMUintTy.width] at hAlign <;> omega
  have hRawArr : (vgAllocRaw st.alloc).toList = raw := hRel.raw_eq_of_all_init hBytes
  have hNull : isNullThinPtr s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .some false := by
    unfold isNullThinPtr; simp [layoutPointerBytes, wLayouts, hAidNz]
  have hByteDec : decodeVolatileSetByte? (.scalar ⟨byte.toNat, 1⟩) = .ok byte.toNat := by
    have hb : byte.toNat < 256 := byte.toFin.isLt
    have hlt : Nat.blt byte.toNat 256 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
    unfold decodeVolatileSetByte?; simp [hlt]
  have hCntDec : decodeUsizeArg? s.memory (layoutPointerBytes wLayouts) (.scalar ⟨count.toNat, 8⟩) = .ok count.toNat := by
    have hc : count.toNat < 2 ^ 64 := by simpa [UInt64.size] using count.toNat_lt_size
    have hlt : Nat.blt count.toNat (scalarModulus 8) = true := by
      unfold Nat.blt; rw [Nat.ble_eq]; change count.toNat + 1 ≤ 2 ^ 64; omega
    unfold decodeUsizeArg?; simp [layoutPointerBytes, wLayouts, hlt]
  have hSized : isUnsizedRigidTy 8 (simRigidTy u) = false := by cases u <;> rfl
  have hElemLay : resolveRawPtrElemLayout? wBody.localDecls wLayouts (simRigidTy u)
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = .some (u.width, u.width) := by
    cases u <;> rfl
  have hElemNz : Nat.beq u.width 0 = false := by cases u <;> rfl
  have hResEp : resolveLiveMemEndpoint s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ =
      .ok { allocKey := .global ga.allocId, allocSize := length ga.bytes, effOff := off,
            tagWindow := .some (0, length ga.bytes), borrow? := .none, globalAlloc? := .some ga,
            targetDecls := wBody.localDecls, targetLayouts := wLayouts,
            rootTy? := .none, rootSlot? := .none, rootAlign? := .some ga.align.bytes } := by
    unfold resolveLiveMemEndpoint; simp only [hNoBor, hGlob, hPow2, ProvenancePtr.tag]
  have hCheckAlT : ∀ nz : Bool,
      checkRawPtrAccessAligned s s.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨ga.allocId, off⟩ 8) u.width nz = .ok () := by
    intro nz
    unfold checkRawPtrAccessAligned
    cases u with
    | u8 => simp [layoutPointerBytes, wLayouts, LMUintTy.width, hAidNz]
    | u32 =>
      have hMod : Nat.beq (Nat.mod off 4) 0 = true := by
        change Nat.beq (off % 4) 0 = true; simpa [LMUintTy.width] using hOffAl
      simp only [layoutPointerBytes, wLayouts, LMUintTy.width, hAidNz, hNoBor, hGlob, hPow2,
        ProvenancePtr.tag, checkKnownAllocAlign, hAlPos,
        show Nat.ble 4 ga.align.bytes = true from Nat.ble_eq.mpr hAlign, hMod,
        show Nat.beq 8 (Nat.div 64 8) = true from rfl,
        show Nat.ble 4 1 = false from rfl, Bool.false_and]
  have hAddrNat : (st.baseAddr + UInt64.ofNat off).toNat = st.baseAddr.toNat + off := by
    rw [UInt64.toNat_add, vg_u64_toNat_ofNat (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hAddrNz : (st.baseAddr + UInt64.ofNat off == 0) = false := by
    cases hb : (st.baseAddr + UInt64.ofNat off == 0)
    · rfl
    · have := congrArg UInt64.toNat (eq_of_beq hb); rw [hAddrNat] at this; simp at this; omega
  have hSubAddr : (st.baseAddr + UInt64.ofNat off) - st.baseAddr = UInt64.ofNat off := by
    apply UInt64.toNat_inj.mp
    have hLe : st.baseAddr ≤ st.baseAddr + UInt64.ofNat off := by
      rw [UInt64.le_iff_toNat_le, hAddrNat]; omega
    rw [UInt64.toNat_sub_of_le _ _ hLe, hAddrNat, vg_u64_toNat_ofNat (by omega)]; omega
  have hNotLtBase : ¬ (st.baseAddr + UInt64.ofNat off < st.baseAddr) := by
    rw [UInt64.lt_iff_toNat_lt, hAddrNat]; omega
  have hResolveM : vgResolveOffset st ⟨Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off),
      some (.concrete st.allocId BorTag.one)⟩ = .ok (Miri.ABI.Size.ofBytes (UInt64.ofNat off)) := by
    unfold vgResolveOffset; simp [Miri.ABI.Size.ofBytes, hNotLtBase, hSubAddr]
  have hByteRound : UInt8.ofNat (BitVec.ofNat 128 byte.toNat).toNat = byte := by
    have hb : byte.toNat < 256 := byte.toFin.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact UInt8.ofNat_toNat
  have hCntRound : UInt64.ofNat (BitVec.ofNat 128 count.toNat).toNat = count := by
    have hc : count.toNat < 2 ^ 64 := by simpa [UInt64.size] using count.toNat_lt_size
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact UInt64.ofNat_toNat
  have hCntLt128 : ¬ (BitVec.ofNat 128 count.toNat).toNat > 18446744073709551615 := by
    have hc : count.toNat < 2 ^ 64 := by simpa [UInt64.size] using count.toNat_lt_size
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hMiriEvalEq :
      Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) ()
        "volatile_set_memory" #[]
        #[vgPtrOp annealTargetDataLayout u st.allocId (st.baseAddr + UInt64.ofNat off),
          vgU8Op byte, vgUsizeOp annealTargetDataLayout count]
        (.ret vgUnitLayout) (some targetBb) st =
      match IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) count lmIsizeMax64 with
      | none => .error (.undefinedBehavior "overflow computing total size of write_bytes") st
      | some sz =>
        if sz.bytes == 0 then .ok true { st with nextBlock? := some targetBb }
        else
          match Allocation.writeRepeatedByte (Miri.ABI.Size.ofBytes (UInt64.ofNat off)) byte
              sz.bytes (Miri.ABI.Size.ofBytes 8) st.alloc with
          | .ok () alloc' => .ok true { st with alloc := alloc', nextBlock? := some targetBb }
          | .error e _ => .error (vgAllocErrToStepError e) st := by
    rw [miri_intrinsics_eval_volatile_set_memory]
    unfold Intrinsics.writeBytes
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.pointer,
      Miri.Interpreter.Intrinsics.scalar, Miri.Interpreter.Intrinsics.usize]
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.scalar]
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.liftResult,
      Miri.Interpreter.Intrinsics.ub]
    cases u <;> (
      simp only [volatileGlobalIntrinsicHooks, vgPtrOp, vgU8Op, vgUsizeOp, vgPtrSizedScalarInt,
        LMUintTy.ptrLayout, LMUintTy.ptrTyId, LMUintTy.miriLayout, LMUintTy.width, scalarLayoutData,
        translateSizeBytes, translateAlignBytes, vgUsizeLayout,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, throw, throwThe,
        MonadExceptOf.throw, Except.bind, Except.pure, Except.mapError,
        show Miri.ABI.Size.fromBits Miri.ABI.PointerWidth.w64.bits = Miri.ABI.Size.ofBytes 8 from rfl,
        show ((Miri.ABI.Size.ofBytes 8).bytes == 0) = false from rfl,
        show ((Miri.ABI.Size.ofBytes 1).bytes == 0) = false from rfl,
        show (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)).bytes = st.baseAddr + UInt64.ofNat off from rfl,
        bne_self_eq_false, 
        Miri.Interpreter.Immediate.toScalar, Miri.Memory.Scalar.toPointer,
        Miri.Memory.Scalar.toBitsOrPtrInternal, Miri.Memory.Pointer.withOptionalProvenance,
        Miri.Memory.Scalar.fromPointer, Miri.Memory.Scalar.fromScalarInt,
        Miri.Memory.Scalar.toUInt8, Miri.Memory.Scalar.toTargetUsize, Miri.Memory.Scalar.toUInt,
        Miri.Memory.Scalar.toBits, Miri.Memory.Scalar.toScalarInt, Miri.Memory.Scalar.tryToScalarInt,
        Miri.Memory.ScalarInt.toBits, Miri.Memory.ScalarInt.ofUInt8, Miri.Memory.ScalarInt.ofUInt64,
        Miri.Memory.ScalarInt.size,
        annealTargetDataLayout, hByteRound, hCntLt128, hCntRound, hAddrNz, Bool.false_eq_true, ↓reduceIte]
      cases IntegerOps.computeSizeInBytes _ count lmIsizeMax64 with
      | none => rfl
      | some sz =>
        simp only []
        cases sz.bytes == 0 with
        | true => rfl
        | false =>
          simp only [hResolveM]
          cases Allocation.writeRepeatedByte _ _ _ _ st.alloc <;> rfl)
  obtain ⟨slot, hGetSlot, hSlotNe⟩ := hDestSlot
  obtain ⟨hSetLoc, _⟩ := seq_set?_of_get?_some s.frame.locals destLoc slot (.init .unit) hGetSlot
  have hValTy : validateValueForTy? wLayouts
      (placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] }) .unit = true := by
    rw [hDestTy]
  have hIsizeEq : Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1 = 2 ^ 63 - 1 := rfl
  refine ⟨?cOv, ?cZero, ?cRO, ?cOob, ?cOk⟩
  case cOv =>
    intro hOv
    have hBleF : Nat.ble (Nat.mul count.toNat u.width) (2 ^ 63 - 1) = false := by
      cases hb : Nat.ble (Nat.mul count.toNat u.width) (2 ^ 63 - 1)
      · rfl
      · have := Nat.le_of_ble_eq_true hb; simp only [Nat.mul_eq] at this; omega
    have hCompNone : IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) count lmIsizeMax64 = none := by
      rw [← (isizeMax_overflow_iff_miri_64 (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) count).2]
      have hw : (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat = u.width := by cases u <;> rfl
      change Nat.ble (Nat.mul count.toNat (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat) (2 ^ 63 - 1) = false
      rw [hw]; exact hBleF
    refine ⟨?_, by rw [hMiriEvalEq, hCompNone]⟩
    unfold evalVolatileSetMemoryCall
    simp only [hNull, hByteDec, hCntDec, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq, hBleF]
  case cZero =>
    intro hC0
    subst hC0
    have hComp0 : IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) 0 lmIsizeMax64 =
        some (Miri.ABI.Size.ofBytes 0) := by cases u <;> rfl
    let s' : MachineState := {
      frame := ⟨targetBb, 0, s.frame.locals.set destLoc (.init .unit)⟩,
      memory := { s.memory with
        borrows := invalidateConflictingBorrows s.memory.borrows destLoc .none (length s.memory.callStack) } }
    have hWrRet : writeRawPtrIntrinsicReturn s wBody.localDecls wLayouts s.frame.locals
        { local_ := destLoc, projection := [] } (.some targetBb) .unit = MirStepNode.step s' := by
      have hDeclsCons : ∃ d ds_, wBody.localDecls = d :: ds_ := ⟨_, _, rfl⟩
      rcases hDeclsCons with ⟨d, dsDecls, hDeclsEq⟩
      unfold writeRawPtrIntrinsicReturn writeIntrinsicReturnWithProtectors writeReturnDestination
      rw [hValTy, hDeclsEq]
      cases hSlot : slot with
      | dead => exact absurd hSlot hSlotNe
      | uninit => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
      | init _ => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
    refine ⟨s', { st with nextBlock? := some targetBb }, ?_, hGlob, by rw [hMiriEvalEq, hComp0]; rfl, rfl, hRel⟩
    unfold evalVolatileSetMemoryCall
    have hCntDec0 : decodeUsizeArg? s.memory (layoutPointerBytes wLayouts) (.scalar ⟨0, 8⟩) = .ok 0 := hCntDec
    simp only [hNull, hByteDec, hCntDec0, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq,
      show (0 : UInt64).toNat = 0 from rfl, Nat.mul_eq, Nat.zero_mul,
      show Nat.ble 0 (2 ^ 63 - 1) = true from rfl, show Nat.beq 0 0 = true from rfl,
      Bool.not_true, hCheckAlT false, hWrRet]
  case cRO =>
    intro hPos hLeMax hIn hRO
    have hTotPos : 0 < count.toNat * u.width := by cases u <;> simp [LMUintTy.width] at * <;> omega
    have hBleT : Nat.ble (count.toNat * u.width) (2 ^ 63 - 1) = true := Nat.ble_eq.mpr hLeMax
    have hTotEq0 : Nat.beq (count.toNat * u.width) 0 = false := by
      cases hb : Nat.beq (count.toNat * u.width) 0
      · rfl
      · have := Nat.eq_of_beq_eq_true hb; omega
    have hNz : Bool.not (Nat.beq (count.toNat * u.width) 0) = true := by
      rw [hTotEq0]; rfl
    have hCompOk : IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) count lmIsizeMax64 =
        some (Miri.ABI.Size.ofBytes (UInt64.ofNat (count.toNat * u.width))) := by
      have hw : (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat = u.width := by cases u <;> rfl
      have hmax : lmIsizeMax64.bytes.toNat = 2 ^ 63 - 1 := rfl
      rw [show count.toNat * u.width = (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat * count.toNat by
        rw [hw, Nat.mul_comm]]
      rw [(miri_computeSizeInBytes_iff _ _ _).2, hw, hmax, Nat.mul_comm]
      omega
    have hSzNz : (UInt64.ofNat (count.toNat * u.width) == 0) = false := by
      cases hb : (UInt64.ofNat (count.toNat * u.width) == 0)
      · rfl
      · have := congrArg UInt64.toNat (eq_of_beq hb)
        rw [vg_u64_toNat_ofNat (by omega)] at this; simp at this; omega
    have hWrM := (vg_writeRepeatedByte_spec st.alloc off byte (count.toNat * u.width)
      (by rw [hSzA, hLenA]) hProvA hMask (by omega)).2.2.1 (by rw [hSzA]; exact hIn) hTotPos (hRel.mut_iff.2 hRO)
    have hWrUb : writeRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩
        (replicateAbstractByte (count.toNat * u.width) (.init (UInt8.ofNat byte.toNat) none)) = .ub := by
      rw [UInt8.ofNat_toNat, replicateAbstractByte_eq]
      unfold writeRawPtrEndpointBytes endpointAccessCheck rawPtrEndpointWritable
      have hWin : Nat.ble 0 off = true := rfl
      simp only [hResEp, seq_length_eq, List.length_map, List.length_replicate,
        show Nat.ble (Nat.add off (count.toNat * u.width)) ga.bytes.length = true from Nat.ble_eq.mpr hIn,
        hTotEq0, hWin, Bool.true_and, hRO]
    have hIntNone : rawAccessIntAddr? s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .none := by
      unfold rawAccessIntAddr?; simp [layoutPointerBytes, wLayouts, hAidNz]
    refine ⟨?_, by
      rw [hMiriEvalEq, hCompOk]
      simp only [show (Miri.ABI.Size.ofBytes (UInt64.ofNat (count.toNat * u.width))).bytes =
        UInt64.ofNat (count.toNat * u.width) from rfl, hSzNz, Bool.false_eq_true, ↓reduceIte, hWrM]; rfl⟩
    unfold evalVolatileSetMemoryCall
    simp only [hNull, hByteDec, hCntDec, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq,
      hBleT, hNz, hCheckAlT true, hIntNone, Nat.mul_eq, hWrUb]
  case cOob =>
    intro hPos hLeMax hLt64 hOob
    have hTotPos : 0 < count.toNat * u.width := by cases u <;> simp [LMUintTy.width] at * <;> omega
    have hBleT : Nat.ble (count.toNat * u.width) (2 ^ 63 - 1) = true := Nat.ble_eq.mpr hLeMax
    have hTotEq0 : Nat.beq (count.toNat * u.width) 0 = false := by
      cases hb : Nat.beq (count.toNat * u.width) 0
      · rfl
      · have := Nat.eq_of_beq_eq_true hb; omega
    have hNz : Bool.not (Nat.beq (count.toNat * u.width) 0) = true := by
      rw [hTotEq0]; rfl
    have hCompOk : IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) count lmIsizeMax64 =
        some (Miri.ABI.Size.ofBytes (UInt64.ofNat (count.toNat * u.width))) := by
      have hw : (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat = u.width := by cases u <;> rfl
      have hmax : lmIsizeMax64.bytes.toNat = 2 ^ 63 - 1 := rfl
      rw [show count.toNat * u.width = (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat * count.toNat by
        rw [hw, Nat.mul_comm]]
      rw [(miri_computeSizeInBytes_iff _ _ _).2, hw, hmax, Nat.mul_comm]
      omega
    have hSzNz : (UInt64.ofNat (count.toNat * u.width) == 0) = false := by
      cases hb : (UInt64.ofNat (count.toNat * u.width) == 0)
      · rfl
      · have := congrArg UInt64.toNat (eq_of_beq hb)
        rw [vg_u64_toNat_ofNat (by omega)] at this; simp at this; omega
    obtain ⟨r', s', hWrM⟩ := (vg_writeRepeatedByte_spec st.alloc off byte (count.toNat * u.width)
      (by rw [hSzA, hLenA]) hProvA hMask hLt64).1 (by rw [hSzA]; exact hOob)
    have hBleF : Nat.ble (Nat.add off (count.toNat * u.width)) ga.bytes.length = false := by
      cases hb : Nat.ble (Nat.add off (count.toNat * u.width)) ga.bytes.length
      · rfl
      · have := Nat.le_of_ble_eq_true hb; simp only [Nat.add_eq] at this; omega
    have hWrUb : writeRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩
        (replicateAbstractByte (count.toNat * u.width) (.init (UInt8.ofNat byte.toNat) none)) = .ub := by
      rw [UInt8.ofNat_toNat, replicateAbstractByte_eq]
      unfold writeRawPtrEndpointBytes endpointAccessCheck
      simp only [hResEp, seq_length_eq, List.length_map, List.length_replicate, hBleF]
    have hIntNone : rawAccessIntAddr? s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .none := by
      unfold rawAccessIntAddr?; simp [layoutPointerBytes, wLayouts, hAidNz]
    refine ⟨?_, by
      rw [hMiriEvalEq, hCompOk]
      simp only [show (Miri.ABI.Size.ofBytes (UInt64.ofNat (count.toNat * u.width))).bytes =
        UInt64.ofNat (count.toNat * u.width) from rfl, hSzNz, Bool.false_eq_true, ↓reduceIte, hWrM]; rfl⟩
    unfold evalVolatileSetMemoryCall
    simp only [hNull, hByteDec, hCntDec, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq,
      hBleT, hNz, hCheckAlT true, hIntNone, Nat.mul_eq, hWrUb]
  case cOk =>
    intro hPos hLeMax hIn hMut
    have hTotPos : 0 < count.toNat * u.width := by cases u <;> simp [LMUintTy.width] at * <;> omega
    have hBleT : Nat.ble (count.toNat * u.width) (2 ^ 63 - 1) = true := Nat.ble_eq.mpr hLeMax
    have hTotEq0 : Nat.beq (count.toNat * u.width) 0 = false := by
      cases hb : Nat.beq (count.toNat * u.width) 0
      · rfl
      · have := Nat.eq_of_beq_eq_true hb; omega
    have hNz : Bool.not (Nat.beq (count.toNat * u.width) 0) = true := by
      rw [hTotEq0]; rfl
    have hCompOk : IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) count lmIsizeMax64 =
        some (Miri.ABI.Size.ofBytes (UInt64.ofNat (count.toNat * u.width))) := by
      have hw : (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat = u.width := by cases u <;> rfl
      have hmax : lmIsizeMax64.bytes.toNat = 2 ^ 63 - 1 := rfl
      rw [show count.toNat * u.width = (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat * count.toNat by
        rw [hw, Nat.mul_comm]]
      rw [(miri_computeSizeInBytes_iff _ _ _).2, hw, hmax, Nat.mul_comm]
      omega
    have hSzNz : (UInt64.ofNat (count.toNat * u.width) == 0) = false := by
      cases hb : (UInt64.ofNat (count.toNat * u.width) == 0)
      · rfl
      · have := congrArg UInt64.toNat (eq_of_beq hb)
        rw [vg_u64_toNat_ofNat (by omega)] at this; simp at this; omega
    obtain ⟨a', hWrM, hSz', hLen', hMut', hProv', hMask', hRaw'⟩ :=
      (vg_writeRepeatedByte_spec st.alloc off byte (count.toNat * u.width)
        (by rw [hSzA, hLenA]) hProvA hMask (by omega)).2.2.2 (by rw [hSzA]; exact hIn) hTotPos (hRel.mut_iff.1 hMut)
    rw [hRawArr] at hRaw'
    let total := count.toNat * u.width
    let newRaw : List UInt8 := raw.take off ++ List.replicate total byte ++ raw.drop (off + total)
    let ga' : CapturedAllocation :=
      { allocId := ga.allocId, bytes := newRaw.map some, relocations := [], align := ga.align, mutability := ga.mutability }
    have hNewLen : ga'.bytes.length = ga.bytes.length := by
      have hrl : raw.length = ga.bytes.length := by rw [hBytes, List.length_map]
      simp [ga', newRaw]; omega
    have hWrAt : writeAbstractBytesAt (ga.bytes.map optByteToAbstract) off
        ((List.replicate (count.toNat * u.width) (some byte)).map optByteToAbstract) =
        .some (ga'.bytes.map optByteToAbstract) := by
      rw [writeAbstractBytesAt_eq _ _ off (by simp; exact hIn)]
      congr 1
      simp [ga', newRaw, total, hBytes, List.map_append, List.map_take, List.map_drop, List.map_replicate, optByteToAbstract]
    obtain ⟨gs', hUpdGs, hLuGs⟩ := updateGlobalAllocById_some_of_lookup s.memory.globals ga ga' rfl hGlob
    have hCommit : writeRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩
        (replicateAbstractByte (count.toNat * u.width) (.init (UInt8.ofNat byte.toNat) none)) =
        .ok (s.frame.locals, { s.memory with globals := gs' }) := by
      have hWin : Nat.ble 0 off = true := rfl
      rw [UInt8.ofNat_toNat, replicateAbstractByte_eq]
      unfold writeRawPtrEndpointBytes endpointAccessCheck rawPtrEndpointWritable
        endpointBorrowsAfterWrite readRootAbstractBytes commitRootAbstractBytes
      simp only [hResEp, seq_length_eq, List.length_map, List.length_replicate,
        show Nat.ble (Nat.add off (count.toNat * u.width)) ga.bytes.length = true from Nat.ble_eq.mpr hIn,
        hTotEq0, hWin, Bool.true_and,
        show layoutPointerBytes wLayouts = 8 from rfl,
        hMut, globalAllocSlice_no_relocs ga hRel0, hWrAt, List.length_map, hNewLen, Nat.beq_refl,
        abstractBytesToGlobalOptBytes_map_opt, buildGlobalRelocsAux_map_opt]
      have hReread : globalAllocSliceToAbstractBytes ga' 0 ga.bytes.length 8 =
          .some (ga'.bytes.map optByteToAbstract) := by
        rw [← hNewLen]; exact globalAllocSlice_no_relocs ga' rfl
      have hGa'Mut : (⟨ga.allocId, ga'.bytes, [], ga.align, .mut⟩ : CapturedAllocation) = ga' := by
        dsimp only [ga']; rw [hMut]
      rw [hGa'Mut, hReread]; dsimp only; rw [abstractBytesEq_refl_opt]; dsimp only; rw [hUpdGs]
    let s' : MachineState := {
      frame := ⟨targetBb, 0, s.frame.locals.set destLoc (.init .unit)⟩,
      memory := { s.memory with
        globals := gs',
        borrows := invalidateConflictingBorrows s.memory.borrows destLoc .none (length s.memory.callStack) } }
    have hWrRet : writeRawPtrIntrinsicReturn { s with memory := { s.memory with globals := gs' } }
        wBody.localDecls wLayouts s.frame.locals
        { local_ := destLoc, projection := [] } (.some targetBb) .unit = MirStepNode.step s' := by
      have hDeclsCons : ∃ d ds_, wBody.localDecls = d :: ds_ := ⟨_, _, rfl⟩
      rcases hDeclsCons with ⟨d, dsDecls, hDeclsEq⟩
      unfold writeRawPtrIntrinsicReturn writeIntrinsicReturnWithProtectors writeReturnDestination
      rw [hValTy, hDeclsEq]
      cases hSlot : slot with
      | dead => exact absurd hSlot hSlotNe
      | uninit => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
      | init _ => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
    let st' : VolatileGlobalState := { st with alloc := a', nextBlock? := some targetBb }
    have hRel' : RelGlobalAlloc ga' st'.baseAddr st'.allocId st'.alloc :=
      RelGlobalAlloc.of_raw_init rfl hPow2 (by simp [st', ga', hMut, hMut']) rfl
        (by rw [hSz', hSzA, hNewLen]) (by rw [hLen', hLenA, hNewLen]) (by rw [hNewLen]; exact h64)
        hBaseNz (by rw [hNewLen]; exact hBaseFit) hProv' (by rw [hSz']; exact hMask') hRaw' hAidEq
    have hIntNone : rawAccessIntAddr? s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .none := by
      unfold rawAccessIntAddr?; simp [layoutPointerBytes, wLayouts, hAidNz]
    refine ⟨s', ga', st', ?_, hLuGs, rfl,
      by
        rw [hMiriEvalEq, hCompOk]
        simp only [show (Miri.ABI.Size.ofBytes (UInt64.ofNat (count.toNat * u.width))).bytes =
          UInt64.ofNat (count.toNat * u.width) from rfl, hSzNz, Bool.false_eq_true, ↓reduceIte, hWrM]; rfl,
      rfl, hRel'⟩
    unfold evalVolatileSetMemoryCall
    simp only [hNull, hByteDec, hCntDec, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq,
      hBleT, hNz, hCheckAlT true, hIntNone, Nat.mul_eq, hCommit, hWrRet]

/-- **Universal Step Simulation 4 (`volatile_copy_memory` / `volatile_copy_nonoverlapping_memory` ↔
unmodified `Miri.Interpreter.Intrinsics.copyWith`)**: bridges BOTH argument-order conventions
(`Trusted` `(dst, src, count)` vs Miri `copyWith` `(src, dst, count)`) across the 7 non-overlapping /
disjoint / in-bounds outcome classes for `u ∈ {u8, u32}` and `nonoverlapping ∈ {false, true}`
under `RelGlobalAlloc` (note: simultaneous `nonoverlapping = true ∧ overlap ∧ (RO ∨ OOB)` error-priority
ordering, as well as null and provenance-free integer pointers, are outside these 7 arms; zero-count
null `copyWith` is proven in `miri_copyWith_zero_count_misaligned_and_null_ub` and MMIO in
`DIV-LM-VOLATILE-MMIO`):
1. `isize::MAX` overflow: BOTH fault UB;
2. Misaligned `srcOff` or `dstOff` (**INCLUDING WHEN `count = 0`**): BOTH fault UB;
3. Aligned, `count = 0`: BOTH succeed as no-op preserving `RelGlobalAlloc`;
4. Aligned, `count > 0`, immutable `static`: BOTH fault UB (`.fail .ub` ↔ `.readOnlyAllocation`);
5. Aligned, `count > 0`, OOB on `src` or `dst`: BOTH fault UB;
6. Aligned, `count > 0`, `nonoverlapping = true`, overlapping ranges: BOTH fault UB (`.fail .ub` ↔ `.copyRangesOverlap`);
7. Aligned, `count > 0`, mutable, in-bounds, (`nonoverlapping = false` ∨ disjoint): BOTH perform
   overlap-safe `memmove` splicing `(raw.drop srcOff).take total` into `dstOff` and preserve `RelGlobalAlloc`! -/
theorem sim_volatile_copy_copyWith
    (u : LMUintTy) (nonoverlapping : Bool)
    (s : MachineState) (ga : CapturedAllocation) (srcOff dstOff : Nat) (count : UInt64)
    (target : ResolvedCallTarget) (argOps : List Operand)
    (destLoc : Nat) (targetBb : BasicBlockIdx)
    (st : VolatileGlobalState) (raw : List UInt8)
    (hAllocId : ga.allocId ≠ 0)
    (hAlign : u.width ≤ ga.align.bytes)
    (hBaseDiv : u.width ∣ st.baseAddr.toNat)
    (hSrcFitOff : st.baseAddr.toNat + srcOff < 2 ^ 64)
    (hDstFitOff : st.baseAddr.toNat + dstOff < 2 ^ 64)
    (hNoBor : lookupBorrow s.memory.borrows ga.allocId = .none)
    (hGlob : lookupGlobalAlloc s.memory.globals ga.allocId = .some ga)
    (hBytes : ga.bytes = raw.map some)
    (hRel : RelGlobalAlloc ga st.baseAddr st.allocId st.alloc)
    (hMask : st.alloc.initializationMask = InitMask.new st.alloc.byteSize true)
    (hPt : resolveIntrinsicPointeeTy? target wBody.localDecls wLayouts argOps = .some (simRigidTy u))
    (hFull : resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts argOps (simRigidTy u) =
      { kind := simRigidTy u, layoutIdx := simLayIdx u })
    (hDestTy : placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] } =
      .some { kind := .tuple [], layoutIdx := 0 })
    (hDestSlot : ∃ slot, get? s.frame.locals destLoc = .some slot ∧ slot ≠ .dead)
    (hNoProt : hasProtectedWriteConflict s.memory.borrows s.memory.activeProtectors
      destLoc .none .nil 0 0 (length s.memory.callStack) = false) :
    let h := volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64
    let srcOp := vgPtrOp annealTargetDataLayout u st.allocId (st.baseAddr + UInt64.ofNat srcOff)
    let dstOp := vgPtrOp annealTargetDataLayout u st.allocId (st.baseAddr + UInt64.ofNat dstOff)
    let cntOp := vgUsizeOp annealTargetDataLayout count
    let tRes := evalVolatileCopyCall nonoverlapping s target wBody.localDecls wLayouts argOps
      [.ptr ⟨ga.allocId, dstOff⟩ 8, .ptr ⟨ga.allocId, srcOff⟩ 8, .scalar ⟨count.toNat, 8⟩]
      s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb)
    let mRes := Intrinsics.copyWith h.memory () srcOp dstOp cntOp nonoverlapping st
    let total := count.toNat * u.width
    (2 ^ 63 - 1 < total →
      tRes = MirStepNode.fail .ub ∧
      mRes = .error (.undefinedBehavior "overflow computing total size of copy") st) ∧
    (total ≤ 2 ^ 63 - 1 → (srcOff % u.width ≠ 0 ∨ dstOff % u.width ≠ 0) →
      tRes = MirStepNode.fail .ub ∧
      mRes = .error (.undefinedBehavior "misaligned pointer") st) ∧
    (srcOff % u.width = 0 → dstOff % u.width = 0 → count = 0 →
      ∃ s',
        tRes = MirStepNode.step s' ∧
        lookupGlobalAlloc s'.memory.globals ga.allocId = .some ga ∧
        mRes = .ok () st ∧
        RelGlobalAlloc ga st.baseAddr st.allocId st.alloc) ∧
    (srcOff % u.width = 0 → dstOff % u.width = 0 → 0 < count.toNat → total ≤ 2 ^ 63 - 1 →
      srcOff + total ≤ ga.bytes.length → dstOff + total ≤ ga.bytes.length →
      ga.mutability = .not →
      (nonoverlapping = false ∨ srcOff + total ≤ dstOff ∨ dstOff + total ≤ srcOff) →
      tRes = MirStepNode.fail .ub ∧
      mRes = .error (.undefinedBehavior "write to read-only allocation") st) ∧
    (srcOff % u.width = 0 → dstOff % u.width = 0 → 0 < count.toNat → total ≤ 2 ^ 63 - 1 →
      srcOff + total < 2 ^ 64 → dstOff + total < 2 ^ 64 →
      (ga.bytes.length < srcOff + total ∨ ga.bytes.length < dstOff + total) →
      (nonoverlapping = false ∨ srcOff + total ≤ dstOff ∨ dstOff + total ≤ srcOff) →
      tRes = MirStepNode.fail .ub ∧
      mRes = .error (.undefinedBehavior "memory access out of bounds") st) ∧
    (srcOff % u.width = 0 → dstOff % u.width = 0 → 0 < count.toNat → total ≤ 2 ^ 63 - 1 →
      srcOff + total ≤ ga.bytes.length → dstOff + total ≤ ga.bytes.length →
      ga.mutability = .mut → nonoverlapping = true →
      srcOff < dstOff + total ∧ dstOff < srcOff + total →
      tRes = MirStepNode.fail .ub ∧
      mRes = .error (.undefinedBehavior "copy_nonoverlapping ranges overlap") st) ∧
    (srcOff % u.width = 0 → dstOff % u.width = 0 → 0 < count.toNat → total ≤ 2 ^ 63 - 1 →
      srcOff + total ≤ ga.bytes.length → dstOff + total ≤ ga.bytes.length →
      ga.mutability = .mut →
      (nonoverlapping = false ∨ srcOff + total ≤ dstOff ∨ dstOff + total ≤ srcOff) →
      ∃ s' ga' st',
        tRes = MirStepNode.step s' ∧
        lookupGlobalAlloc s'.memory.globals ga.allocId = .some ga' ∧
        ga'.bytes = (raw.take dstOff ++ (raw.drop srcOff).take total ++ raw.drop (dstOff + total)).map some ∧
        mRes = .ok () st' ∧
        RelGlobalAlloc ga' st'.baseAddr st'.allocId st'.alloc) := by
  dsimp only
  have ⟨hRel0, hPow2, hMutIff, hSzA, hLenA, h64, hBaseNz, hBaseFit, hProvA, _, _, hAidEq⟩ := hRel
  have hAidNz : Nat.beq ga.allocId 0 = false := by
    cases hb : Nat.beq ga.allocId 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hAllocId
  have hAlPos : Nat.blt 0 ga.align.bytes = true := by
    unfold Nat.blt; rw [Nat.ble_eq]; cases u <;> simp [LMUintTy.width] at hAlign <;> omega
  have hRawArr : (vgAllocRaw st.alloc).toList = raw := hRel.raw_eq_of_all_init hBytes
  have hNullSrc : isNullThinPtr s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, srcOff⟩ 8) = .some false := by
    unfold isNullThinPtr; simp [layoutPointerBytes, wLayouts, hAidNz]
  have hNullDst : isNullThinPtr s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, dstOff⟩ 8) = .some false := by
    unfold isNullThinPtr; simp [layoutPointerBytes, wLayouts, hAidNz]
  have hCntDec : decodeUsizeArg? s.memory (layoutPointerBytes wLayouts) (.scalar ⟨count.toNat, 8⟩) = .ok count.toNat := by
    have hc : count.toNat < 2 ^ 64 := by simpa [UInt64.size] using count.toNat_lt_size
    have hlt : Nat.blt count.toNat (scalarModulus 8) = true := by
      unfold Nat.blt; rw [Nat.ble_eq]; change count.toNat + 1 ≤ 2 ^ 64; omega
    unfold decodeUsizeArg?; simp [layoutPointerBytes, wLayouts, hlt]
  have hSized : isUnsizedRigidTy 8 (simRigidTy u) = false := by cases u <;> rfl
  have hElemLay : resolveRawPtrElemLayout? wBody.localDecls wLayouts (simRigidTy u)
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = .some (u.width, u.width) := by
    cases u <;> rfl
  have hElemNz : Nat.beq u.width 0 = false := by cases u <;> rfl
  have hResEp : ∀ o : Nat,
      resolveLiveMemEndpoint s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, o⟩ =
      .ok { allocKey := .global ga.allocId, allocSize := length ga.bytes, effOff := o,
            tagWindow := .some (0, length ga.bytes), borrow? := .none, globalAlloc? := .some ga,
            targetDecls := wBody.localDecls, targetLayouts := wLayouts,
            rootTy? := .none, rootSlot? := .none, rootAlign? := .some ga.align.bytes } := by
    intro o; unfold resolveLiveMemEndpoint; simp only [hNoBor, hGlob, hPow2, ProvenancePtr.tag]
  have hCheckOneT : ∀ (o : Nat) (nz : Bool),
      checkRawPtrAccessAligned s s.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨ga.allocId, o⟩ 8) u.width nz =
        if decide (o % u.width = 0) then .ok () else .ub := by
    intro o nz
    unfold checkRawPtrAccessAligned
    cases u with
    | u8 => simp [layoutPointerBytes, wLayouts, LMUintTy.width, hAidNz, Nat.mod_one]
    | u32 =>
      have hMod : Nat.beq (Nat.mod o 4) 0 = decide (o % 4 = 0) := by
        change Nat.beq (o % 4) 0 = decide (o % 4 = 0)
        by_cases h : o % 4 = 0
        · simp [h]
        · rw [decide_eq_false h]; cases hb0 : Nat.beq (o % 4) 0
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb0) h
      simp only [layoutPointerBytes, wLayouts, LMUintTy.width, hAidNz, hNoBor, hGlob, hPow2,
        ProvenancePtr.tag, checkKnownAllocAlign, hAlPos,
        show Nat.ble 4 ga.align.bytes = true from Nat.ble_eq.mpr hAlign,
        show Nat.beq 8 (Nat.div 64 8) = true from rfl,
        show Nat.ble 4 1 = false from rfl, Bool.false_and]
      rw [hMod]
      by_cases h : o % 4 = 0 <;> simp [h]
  have hAddrSrcNat : (st.baseAddr + UInt64.ofNat srcOff).toNat = st.baseAddr.toNat + srcOff := by
    rw [UInt64.toNat_add, vg_u64_toNat_ofNat (by omega)]; exact Nat.mod_eq_of_lt hSrcFitOff
  have hAddrDstNat : (st.baseAddr + UInt64.ofNat dstOff).toNat = st.baseAddr.toNat + dstOff := by
    rw [UInt64.toNat_add, vg_u64_toNat_ofNat (by omega)]; exact Nat.mod_eq_of_lt hDstFitOff
  have hModSrc : (st.baseAddr + UInt64.ofNat srcOff).toNat % u.width = srcOff % u.width := by
    rw [hAddrSrcNat]; obtain ⟨k, hk⟩ := hBaseDiv; rw [hk, Nat.mul_add_mod]
  have hModDst : (st.baseAddr + UInt64.ofNat dstOff).toNat % u.width = dstOff % u.width := by
    rw [hAddrDstNat]; obtain ⟨k, hk⟩ := hBaseDiv; rw [hk, Nat.mul_add_mod]
  have hResolveSrc : vgResolveOffset st ⟨Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat srcOff),
      some (.concrete st.allocId BorTag.one)⟩ = .ok (Miri.ABI.Size.ofBytes (UInt64.ofNat srcOff)) := by
    have hSub : (st.baseAddr + UInt64.ofNat srcOff) - st.baseAddr = UInt64.ofNat srcOff := by
      apply UInt64.toNat_inj.mp
      have hLe : st.baseAddr ≤ st.baseAddr + UInt64.ofNat srcOff := by
        rw [UInt64.le_iff_toNat_le, hAddrSrcNat]; omega
      rw [UInt64.toNat_sub_of_le _ _ hLe, hAddrSrcNat, vg_u64_toNat_ofNat (by omega)]; omega
    have hNlt : ¬ (st.baseAddr + UInt64.ofNat srcOff < st.baseAddr) := by
      rw [UInt64.lt_iff_toNat_lt, hAddrSrcNat]; omega
    unfold vgResolveOffset; simp [Miri.ABI.Size.ofBytes, hNlt, hSub]
  have hResolveDst : vgResolveOffset st ⟨Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat dstOff),
      some (.concrete st.allocId BorTag.one)⟩ = .ok (Miri.ABI.Size.ofBytes (UInt64.ofNat dstOff)) := by
    have hSub : (st.baseAddr + UInt64.ofNat dstOff) - st.baseAddr = UInt64.ofNat dstOff := by
      apply UInt64.toNat_inj.mp
      have hLe : st.baseAddr ≤ st.baseAddr + UInt64.ofNat dstOff := by
        rw [UInt64.le_iff_toNat_le, hAddrDstNat]; omega
      rw [UInt64.toNat_sub_of_le _ _ hLe, hAddrDstNat, vg_u64_toNat_ofNat (by omega)]; omega
    have hNlt : ¬ (st.baseAddr + UInt64.ofNat dstOff < st.baseAddr) := by
      rw [UInt64.lt_iff_toNat_lt, hAddrDstNat]; omega
    unfold vgResolveOffset; simp [Miri.ABI.Size.ofBytes, hNlt, hSub]
  have hCntRound : UInt64.ofNat (BitVec.ofNat 128 count.toNat).toNat = count := by
    have hc : count.toNat < 2 ^ 64 := by simpa [UInt64.size] using count.toNat_lt_size
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact UInt64.ofNat_toNat
  have hCntLt128 : ¬ (BitVec.ofNat 128 count.toNat).toNat > 18446744073709551615 := by
    have hc : count.toNat < 2 ^ 64 := by simpa [UInt64.size] using count.toNat_lt_size
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hMiriCopyEq :
      Intrinsics.copyWith (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64).memory ()
        (vgPtrOp annealTargetDataLayout u st.allocId (st.baseAddr + UInt64.ofNat srcOff))
        (vgPtrOp annealTargetDataLayout u st.allocId (st.baseAddr + UInt64.ofNat dstOff))
        (vgUsizeOp annealTargetDataLayout count) nonoverlapping st =
      match IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) count lmIsizeMax64 with
      | none => .error (.undefinedBehavior "overflow computing total size of copy") st
      | some sz =>
        if decide (srcOff % u.width = 0) = false then
          .error (.undefinedBehavior "misaligned pointer") st
        else if decide (dstOff % u.width = 0) = false then
          .error (.undefinedBehavior "misaligned pointer") st
        else if sz.bytes == 0 then
          .ok () st
        else
          match Allocation.copy st.alloc
              (allocRange (Miri.ABI.Size.ofBytes (UInt64.ofNat srcOff)) sz)
              (Miri.ABI.Size.ofBytes (UInt64.ofNat dstOff))
              (Miri.ABI.Size.ofBytes 8) true nonoverlapping st.alloc with
          | .ok () alloc' => .ok () { st with alloc := alloc' }
          | .error e _ => .error (vgAllocErrToStepError e) st := by
    have hAlS : Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat srcOff)) u.miriAlign =
        .ok (decide (srcOff % u.width = 0)) := by
      rw [vg_size_isAligned_uint, Miri.ABI.Size.ofBytes, hModSrc]
    have hAlD : Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat dstOff)) u.miriAlign =
        .ok (decide (dstOff % u.width = 0)) := by
      rw [vg_size_isAligned_uint, Miri.ABI.Size.ofBytes, hModDst]
    obtain ⟨bS, hBS⟩ : ∃ b, decide (srcOff % u.width = 0) = b := ⟨_, rfl⟩
    obtain ⟨bD, hBD⟩ : ∃ b, decide (dstOff % u.width = 0) = b := ⟨_, rfl⟩
    rw [hBS] at hAlS ⊢
    rw [hBD] at hAlD ⊢
    unfold Intrinsics.copyWith
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.liftResult,
      Miri.Interpreter.Intrinsics.ub]
    cases u <;> (
      dsimp only [LMUintTy.miriAlign, LMUintTy.width] at hAlS hAlD
      simp only [IntrinsicHooks.memory, volatileGlobalIntrinsicHooks, vgPtrOp, vgUsizeOp,
        vgPtrSizedScalarInt, 
        LMUintTy.ptrLayout, LMUintTy.ptrTyId, LMUintTy.miriLayout, LMUintTy.width,
        scalarLayoutData, translateSizeBytes,
        show translateAlignBytes 1 = { pow2 := 0 } by decide,
        show translateAlignBytes 4 = { pow2 := 2 } by decide,
        vgUsizeLayout,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, throw, throwThe,
        MonadExceptOf.throw, Except.bind, Except.pure, Except.mapError,
        show Miri.ABI.Size.fromBits Miri.ABI.PointerWidth.w64.bits = Miri.ABI.Size.ofBytes 8 from rfl,
        show ((Miri.ABI.Size.ofBytes 8).bytes == 0) = false from rfl,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        Miri.Interpreter.Immediate.toScalar, Miri.Memory.Scalar.toTargetUsize, Miri.Memory.Scalar.toUInt,
        Miri.Memory.Scalar.toBits, Miri.Memory.Scalar.toScalarInt, Miri.Memory.Scalar.tryToScalarInt,
        Miri.Memory.ScalarInt.toBits, Miri.Memory.ScalarInt.ofUInt64, Miri.Memory.ScalarInt.size,
        Miri.Memory.Scalar.fromScalarInt,
        show annealTargetDataLayout.pointerWidth = Miri.ABI.PointerWidth.w64 from rfl,
        hCntLt128, hCntRound]
      cases IntegerOps.computeSizeInBytes _ count lmIsizeMax64 with
      | none => dsimp only [EStateM.bind, EStateM.pure, EStateM.throw]
      | some sz =>
        simp only [EStateM.bind, EStateM.pure, 
          vg_scalar_fromPointer_toPointer, vgCheckAlign_eq, hAlS]
        cases bS with
        | false => simp only [↓reduceIte]
        | true =>
          simp only [hAlD, Bool.true_eq_false, ↓reduceIte]
          cases bD with
          | false => simp only [↓reduceIte]
          | true =>
            simp only [Bool.true_eq_false, ↓reduceIte]
            obtain ⟨bZ, hBZ⟩ : ∃ b, (sz.bytes == 0) = b := ⟨_, rfl⟩
            rw [hBZ]
            cases bZ with
            | true => simp only [↓reduceIte]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hResolveSrc, hResolveDst])
  obtain ⟨slot, hGetSlot, hSlotNe⟩ := hDestSlot
  obtain ⟨hSetLoc, _⟩ := seq_set?_of_get?_some s.frame.locals destLoc slot (.init .unit) hGetSlot
  have hValTy : validateValueForTy? wLayouts
      (placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] }) .unit = true := by
    rw [hDestTy]
  have hIsizeEq : Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1 = 2 ^ 63 - 1 := rfl
  have hCompOfLe : count.toNat * u.width ≤ 2 ^ 63 - 1 →
      IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) count lmIsizeMax64 =
        some (Miri.ABI.Size.ofBytes (UInt64.ofNat (count.toNat * u.width))) := by
    intro hLe
    have hw : (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat = u.width := by cases u <;> rfl
    have hmax : lmIsizeMax64.bytes.toNat = 2 ^ 63 - 1 := rfl
    rw [show count.toNat * u.width = (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat * count.toNat by
      rw [hw, Nat.mul_comm]]
    rw [(miri_computeSizeInBytes_iff _ _ _).2, hw, hmax, Nat.mul_comm]
    omega
  have hDisjOk : ∀ (tot : Nat),
      (nonoverlapping = false ∨ srcOff + tot ≤ dstOff ∨ dstOff + tot ≤ srcOff) →
      volatileCopyDisjointCheck nonoverlapping s s.frame.locals wBody.localDecls wLayouts
        ⟨ga.allocId, dstOff⟩ ⟨ga.allocId, srcOff⟩ tot = .ok () := by
    intro tot hSafe
    unfold volatileCopyDisjointCheck
    cases nonoverlapping with
    | false => rfl
    | true =>
      have hDisj : srcOff + tot ≤ dstOff ∨ dstOff + tot ≤ srcOff := by
        rcases hSafe with h | h | h
        · cases h
        · exact Or.inl h
        · exact Or.inr h
      simp only [hResEp dstOff, hResEp srcOff, AllocKey.beq, Nat.beq_refl]
      unfold rangesDisjoint
      have hOr : (Nat.ble (Nat.add srcOff tot) dstOff || Nat.ble (Nat.add dstOff tot) srcOff) = true := by
        rcases hDisj with h1 | h2
        · simp [Nat.ble_eq.mpr h1]
        · simp [Nat.ble_eq.mpr h2]
      rw [hOr]; rfl
  refine ⟨?cOv, ?cMis, ?cZero, ?cRO, ?cOob, ?cOverlap, ?cOk⟩
  case cOv =>
    intro hOv
    have hBleF : Nat.ble (Nat.mul count.toNat u.width) (2 ^ 63 - 1) = false := by
      cases hb : Nat.ble (Nat.mul count.toNat u.width) (2 ^ 63 - 1)
      · rfl
      · have := Nat.le_of_ble_eq_true hb; simp only [Nat.mul_eq] at this; omega
    have hCompNone : IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) count lmIsizeMax64 = none := by
      rw [← (isizeMax_overflow_iff_miri_64 (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) count).2]
      have hw : (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat = u.width := by cases u <;> rfl
      change Nat.ble (Nat.mul count.toNat (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat) (2 ^ 63 - 1) = false
      rw [hw]; exact hBleF
    refine ⟨?_, by rw [hMiriCopyEq, hCompNone]⟩
    unfold evalVolatileCopyCall
    simp only [hNullDst, hNullSrc, hCntDec, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq, hBleF]
  case cMis =>
    intro hLeMax hMis
    have hBleT : Nat.ble (Nat.mul count.toNat u.width) (2 ^ 63 - 1) = true := Nat.ble_eq.mpr hLeMax
    have hPairUb : ∀ nz : Bool,
        checkRawPtrAccessPairAligned s s.frame.locals wBody.localDecls wLayouts
          (.ptr ⟨ga.allocId, dstOff⟩ 8) (.ptr ⟨ga.allocId, srcOff⟩ 8) u.width nz = .ub := by
      intro nz
      unfold checkRawPtrAccessPairAligned
      rw [hCheckOneT dstOff nz, hCheckOneT srcOff nz]
      rcases hMis with hS | hD
      · have hs : decide (srcOff % u.width = 0) = false := by simp [hS]
        rw [hs]; cases decide (dstOff % u.width = 0) <;> rfl
      · have hd : decide (dstOff % u.width = 0) = false := by simp [hD]
        rw [hd]; rfl
    refine ⟨?_, ?_⟩
    · unfold evalVolatileCopyCall
      simp only [hNullDst, hNullSrc, hCntDec, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq,
        hBleT, Bool.or_self, Bool.and_false, hPairUb]
    · rw [hMiriCopyEq, hCompOfLe hLeMax]
      rcases hMis with hS | hD
      · simp [hS]
      · by_cases hS : srcOff % u.width = 0 <;> simp [hS, hD]
  case cZero =>
    intro hAlS hAlD hC0
    subst hC0
    have hComp0 : IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) 0 lmIsizeMax64 =
        some (Miri.ABI.Size.ofBytes 0) := by cases u <;> rfl
    let s' : MachineState := {
      frame := ⟨targetBb, 0, s.frame.locals.set destLoc (.init .unit)⟩,
      memory := { s.memory with
        borrows := invalidateConflictingBorrows s.memory.borrows destLoc .none (length s.memory.callStack) } }
    have hWrRet : writeRawPtrIntrinsicReturn s wBody.localDecls wLayouts s.frame.locals
        { local_ := destLoc, projection := [] } (.some targetBb) .unit = MirStepNode.step s' := by
      have hDeclsCons : ∃ d ds_, wBody.localDecls = d :: ds_ := ⟨_, _, rfl⟩
      rcases hDeclsCons with ⟨d, dsDecls, hDeclsEq⟩
      unfold writeRawPtrIntrinsicReturn writeIntrinsicReturnWithProtectors writeReturnDestination
      rw [hValTy, hDeclsEq]
      cases hSlot : slot with
      | dead => exact absurd hSlot hSlotNe
      | uninit => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
      | init _ => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
    have hPairOk : checkRawPtrAccessPairAligned s s.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨ga.allocId, dstOff⟩ 8) (.ptr ⟨ga.allocId, srcOff⟩ 8) u.width false = .ok () := by
      unfold checkRawPtrAccessPairAligned
      rw [hCheckOneT dstOff false, hCheckOneT srcOff false]; simp [hAlS, hAlD]
    refine ⟨s', ?_, hGlob, by rw [hMiriCopyEq, hComp0]; simp [hAlS, hAlD, Miri.ABI.Size.ofBytes], hRel⟩
    unfold evalVolatileCopyCall
    have hCntDec0 : decodeUsizeArg? s.memory (layoutPointerBytes wLayouts) (.scalar ⟨0, 8⟩) = .ok 0 := hCntDec
    simp only [hNullDst, hNullSrc, hCntDec0, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq,
      show (0 : UInt64).toNat = 0 from rfl, Nat.mul_eq, Nat.zero_mul,
      show Nat.ble 0 (2 ^ 63 - 1) = true from rfl, show Nat.beq 0 0 = true from rfl,
      Bool.not_true, Bool.or_self, Bool.and_false, hPairOk, hWrRet]
  case cRO =>
    intro hAlS hAlD hPos hLeMax hInS hInD hRO hSafe
    have hTotPos : 0 < count.toNat * u.width := by cases u <;> simp [LMUintTy.width] at * <;> omega
    have hBleT : Nat.ble (count.toNat * u.width) (2 ^ 63 - 1) = true := Nat.ble_eq.mpr hLeMax
    have hTotEq0 : Nat.beq (count.toNat * u.width) 0 = false := by
      cases hb : Nat.beq (count.toNat * u.width) 0
      · rfl
      · have := Nat.eq_of_beq_eq_true hb; omega
    have hNz : Bool.not (Nat.beq (count.toNat * u.width) 0) = true := by
      rw [hTotEq0]; rfl
    have hSzNz : (UInt64.ofNat (count.toNat * u.width) == 0) = false := by
      cases hb : (UInt64.ofNat (count.toNat * u.width) == 0)
      · rfl
      · have := congrArg UInt64.toNat (eq_of_beq hb)
        rw [vg_u64_toNat_ofNat (by omega)] at this; simp at this; omega
    have hPairOk : checkRawPtrAccessPairAligned s s.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨ga.allocId, dstOff⟩ 8) (.ptr ⟨ga.allocId, srcOff⟩ 8) u.width true = .ok () := by
      unfold checkRawPtrAccessPairAligned
      rw [hCheckOneT dstOff true, hCheckOneT srcOff true]; simp [hAlS, hAlD]
    have hCopyUb : evalCopyMemory s s.frame.locals wBody.localDecls wLayouts
        ⟨ga.allocId, srcOff⟩ ⟨ga.allocId, dstOff⟩ (count.toNat * u.width) = .ub := by
      unfold evalCopyMemory
      simp only [hResEp srcOff, hResEp dstOff, seq_length_eq,
        show Nat.ble (Nat.add srcOff (count.toNat * u.width)) ga.bytes.length = true from Nat.ble_eq.mpr hInS,
        show Nat.ble (Nat.add dstOff (count.toNat * u.width)) ga.bytes.length = true from Nat.ble_eq.mpr hInD,
        hRO]
    obtain ⟨a', hCopyM⟩ := (vg_copy_spec st.alloc srcOff dstOff (count.toNat * u.width) nonoverlapping
      (by rw [hSzA, hLenA]) hProvA hMask hTotPos (by omega) (by omega)).2.1
      (by rw [hSzA]; exact hInS) (by rw [hSzA]; exact hInD) (hRel.mut_iff.2 hRO)
    have hIntNone : ∀ o, rawAccessIntAddr? s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, o⟩ 8) = .none := by
      intro o; unfold rawAccessIntAddr?; simp [layoutPointerBytes, wLayouts, hAidNz]
    refine ⟨?_, ?_⟩
    · unfold evalVolatileCopyCall
      simp only [hNullDst, hNullSrc, hCntDec, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq,
        hBleT, hNz, Bool.or_self, Bool.and_false, hPairOk, hIntNone, Nat.mul_eq, hDisjOk _ hSafe, hCopyUb]
    · rw [hMiriCopyEq, hCompOfLe hLeMax]
      simp only [hAlS, hAlD, decide_true, Bool.true_eq_false, ↓reduceIte,
        show (Miri.ABI.Size.ofBytes (UInt64.ofNat (count.toNat * u.width))).bytes =
          UInt64.ofNat (count.toNat * u.width) from rfl,
        hSzNz, Bool.false_eq_true, hCopyM]
      rfl
  case cOob =>
    intro hAlS hAlD hPos hLeMax hSLt64 hDLt64 hOob hSafe
    have hTotPos : 0 < count.toNat * u.width := by cases u <;> simp [LMUintTy.width] at * <;> omega
    have hBleT : Nat.ble (count.toNat * u.width) (2 ^ 63 - 1) = true := Nat.ble_eq.mpr hLeMax
    have hTotEq0 : Nat.beq (count.toNat * u.width) 0 = false := by
      cases hb : Nat.beq (count.toNat * u.width) 0
      · rfl
      · have := Nat.eq_of_beq_eq_true hb; omega
    have hNz : Bool.not (Nat.beq (count.toNat * u.width) 0) = true := by
      rw [hTotEq0]; rfl
    have hSzNz : (UInt64.ofNat (count.toNat * u.width) == 0) = false := by
      cases hb : (UInt64.ofNat (count.toNat * u.width) == 0)
      · rfl
      · have := congrArg UInt64.toNat (eq_of_beq hb)
        rw [vg_u64_toNat_ofNat (by omega)] at this; simp at this; omega
    have hPairOk : checkRawPtrAccessPairAligned s s.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨ga.allocId, dstOff⟩ 8) (.ptr ⟨ga.allocId, srcOff⟩ 8) u.width true = .ok () := by
      unfold checkRawPtrAccessPairAligned
      rw [hCheckOneT dstOff true, hCheckOneT srcOff true]; simp [hAlS, hAlD]
    have hCopyUb : evalCopyMemory s s.frame.locals wBody.localDecls wLayouts
        ⟨ga.allocId, srcOff⟩ ⟨ga.allocId, dstOff⟩ (count.toNat * u.width) = .ub := by
      unfold evalCopyMemory
      simp only [hResEp srcOff, hResEp dstOff, seq_length_eq]
      rcases hOob with hS | hD
      · have hF : Nat.ble (Nat.add srcOff (count.toNat * u.width)) ga.bytes.length = false := by
          cases hb : Nat.ble (Nat.add srcOff (count.toNat * u.width)) ga.bytes.length
          · rfl
          · have := Nat.le_of_ble_eq_true hb; simp only [Nat.add_eq] at this; omega
        rw [hF]
      · have hF : Nat.ble (Nat.add dstOff (count.toNat * u.width)) ga.bytes.length = false := by
          cases hb : Nat.ble (Nat.add dstOff (count.toNat * u.width)) ga.bytes.length
          · rfl
          · have := Nat.le_of_ble_eq_true hb; simp only [Nat.add_eq] at this; omega
        cases Nat.ble (Nat.add srcOff (count.toNat * u.width)) ga.bytes.length
        · rfl
        · rw [hF]
    obtain ⟨e, a', hCopyM, r', s', hEq⟩ := (vg_copy_spec st.alloc srcOff dstOff (count.toNat * u.width) nonoverlapping
      (by rw [hSzA, hLenA]) hProvA hMask hTotPos hSLt64 hDLt64).1 (by rw [hSzA]; exact hOob)
    subst hEq
    have hIntNone : ∀ o, rawAccessIntAddr? s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, o⟩ 8) = .none := by
      intro o; unfold rawAccessIntAddr?; simp [layoutPointerBytes, wLayouts, hAidNz]
    refine ⟨?_, ?_⟩
    · unfold evalVolatileCopyCall
      simp only [hNullDst, hNullSrc, hCntDec, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq,
        hBleT, hNz, Bool.or_self, Bool.and_false, hPairOk, hIntNone, Nat.mul_eq, hDisjOk _ hSafe, hCopyUb]
    · rw [hMiriCopyEq, hCompOfLe hLeMax]
      simp only [hAlS, hAlD, decide_true, Bool.true_eq_false, ↓reduceIte,
        show (Miri.ABI.Size.ofBytes (UInt64.ofNat (count.toNat * u.width))).bytes =
          UInt64.ofNat (count.toNat * u.width) from rfl,
        hSzNz, Bool.false_eq_true, hCopyM]
      rfl
  case cOverlap =>
    intro hAlS hAlD hPos hLeMax hInS hInD hMut hNo hOv
    subst hNo
    have hTotPos : 0 < count.toNat * u.width := by cases u <;> simp [LMUintTy.width] at * <;> omega
    have hBleT : Nat.ble (count.toNat * u.width) (2 ^ 63 - 1) = true := Nat.ble_eq.mpr hLeMax
    have hTotEq0 : Nat.beq (count.toNat * u.width) 0 = false := by
      cases hb : Nat.beq (count.toNat * u.width) 0
      · rfl
      · have := Nat.eq_of_beq_eq_true hb; omega
    have hNz : Bool.not (Nat.beq (count.toNat * u.width) 0) = true := by
      rw [hTotEq0]; rfl
    have hSzNz : (UInt64.ofNat (count.toNat * u.width) == 0) = false := by
      cases hb : (UInt64.ofNat (count.toNat * u.width) == 0)
      · rfl
      · have := congrArg UInt64.toNat (eq_of_beq hb)
        rw [vg_u64_toNat_ofNat (by omega)] at this; simp at this; omega
    have hPairOk : checkRawPtrAccessPairAligned s s.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨ga.allocId, dstOff⟩ 8) (.ptr ⟨ga.allocId, srcOff⟩ 8) u.width true = .ok () := by
      unfold checkRawPtrAccessPairAligned
      rw [hCheckOneT dstOff true, hCheckOneT srcOff true]; simp [hAlS, hAlD]
    have hDisjUb : volatileCopyDisjointCheck true s s.frame.locals wBody.localDecls wLayouts
        ⟨ga.allocId, dstOff⟩ ⟨ga.allocId, srcOff⟩ (count.toNat * u.width) = .ub := by
      unfold volatileCopyDisjointCheck
      simp only [hResEp dstOff, hResEp srcOff, AllocKey.beq, Nat.beq_refl]
      unfold rangesDisjoint
      have h1 : Nat.ble (Nat.add dstOff (count.toNat * u.width)) srcOff = false := by
        cases hb : Nat.ble (Nat.add dstOff (count.toNat * u.width)) srcOff
        · rfl
        · have := Nat.le_of_ble_eq_true hb; simp only [Nat.add_eq] at this; omega
      have h2 : Nat.ble (Nat.add srcOff (count.toNat * u.width)) dstOff = false := by
        cases hb : Nat.ble (Nat.add srcOff (count.toNat * u.width)) dstOff
        · rfl
        · have := Nat.le_of_ble_eq_true hb; simp only [Nat.add_eq] at this; omega
      rw [h1, h2]; rfl
    obtain ⟨a', hCopyM⟩ := (vg_copy_spec st.alloc srcOff dstOff (count.toNat * u.width) true
      (by rw [hSzA, hLenA]) hProvA hMask hTotPos (by omega) (by omega)).2.2.1
      (by rw [hSzA]; exact hInS) (by rw [hSzA]; exact hInD) (hRel.mut_iff.1 hMut) rfl hOv
    have hIntNone : ∀ o, rawAccessIntAddr? s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, o⟩ 8) = .none := by
      intro o; unfold rawAccessIntAddr?; simp [layoutPointerBytes, wLayouts, hAidNz]
    refine ⟨?_, ?_⟩
    · unfold evalVolatileCopyCall
      simp only [hNullDst, hNullSrc, hCntDec, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq,
        hBleT, hNz, Bool.or_self, Bool.and_false, hPairOk, hIntNone, Nat.mul_eq, hDisjUb]
    · rw [hMiriCopyEq, hCompOfLe hLeMax]
      simp only [hAlS, hAlD, decide_true, Bool.true_eq_false, ↓reduceIte,
        show (Miri.ABI.Size.ofBytes (UInt64.ofNat (count.toNat * u.width))).bytes =
          UInt64.ofNat (count.toNat * u.width) from rfl,
        hSzNz, Bool.false_eq_true, hCopyM]
      rfl
  case cOk =>
    intro hAlS hAlD hPos hLeMax hInS hInD hMut hSafe
    have hTotPos : 0 < count.toNat * u.width := by cases u <;> simp [LMUintTy.width] at * <;> omega
    have hBleT : Nat.ble (count.toNat * u.width) (2 ^ 63 - 1) = true := Nat.ble_eq.mpr hLeMax
    have hTotEq0 : Nat.beq (count.toNat * u.width) 0 = false := by
      cases hb : Nat.beq (count.toNat * u.width) 0
      · rfl
      · have := Nat.eq_of_beq_eq_true hb; omega
    have hNz : Bool.not (Nat.beq (count.toNat * u.width) 0) = true := by
      rw [hTotEq0]; rfl
    have hSzNz : (UInt64.ofNat (count.toNat * u.width) == 0) = false := by
      cases hb : (UInt64.ofNat (count.toNat * u.width) == 0)
      · rfl
      · have := congrArg UInt64.toNat (eq_of_beq hb)
        rw [vg_u64_toNat_ofNat (by omega)] at this; simp at this; omega
    have hPairOk : checkRawPtrAccessPairAligned s s.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨ga.allocId, dstOff⟩ 8) (.ptr ⟨ga.allocId, srcOff⟩ 8) u.width true = .ok () := by
      unfold checkRawPtrAccessPairAligned
      rw [hCheckOneT dstOff true, hCheckOneT srcOff true]; simp [hAlS, hAlD]
    obtain ⟨a', hCopyM, hSz', hLen', hMut', hProv', hMask', hRaw'⟩ :=
      (vg_copy_spec st.alloc srcOff dstOff (count.toNat * u.width) nonoverlapping
        (by rw [hSzA, hLenA]) hProvA hMask hTotPos (by omega) (by omega)).2.2.2
        (by rw [hSzA]; exact hInS) (by rw [hSzA]; exact hInD) (hRel.mut_iff.1 hMut) hSafe
    rw [hRawArr] at hRaw'
    let total := count.toNat * u.width
    let newRaw : List UInt8 := raw.take dstOff ++ (raw.drop srcOff).take total ++ raw.drop (dstOff + total)
    let ga' : CapturedAllocation :=
      { allocId := ga.allocId, bytes := newRaw.map some, relocations := [], align := ga.align, mutability := ga.mutability }
    have hrl : raw.length = ga.bytes.length := by rw [hBytes, List.length_map]
    have hNewLen : ga'.bytes.length = ga.bytes.length := by
      simp [ga', newRaw]; omega
    have hWrAt : writeAbstractBytesAt (ga.bytes.map optByteToAbstract) dstOff
        (((ga.bytes.drop srcOff).take (count.toNat * u.width)).map optByteToAbstract) =
        .some (ga'.bytes.map optByteToAbstract) := by
      rw [writeAbstractBytesAt_eq _ _ dstOff (by simp; omega)]
      congr 1
      simp only [ga', newRaw, total, hBytes, List.map_append, List.map_take, List.map_drop,
        List.length_map, List.length_take, List.length_drop,
        show min (count.toNat * u.width) (raw.length - srcOff) = count.toNat * u.width by omega]
    obtain ⟨gs', hUpdGs, hLuGs⟩ := updateGlobalAllocById_some_of_lookup s.memory.globals ga ga' rfl hGlob
    have hCopyOk : evalCopyMemory s s.frame.locals wBody.localDecls wLayouts
        ⟨ga.allocId, srcOff⟩ ⟨ga.allocId, dstOff⟩ (count.toNat * u.width) =
        .ok (s.frame.locals, { s.memory with globals := gs' }) := by
      have hWinS : Nat.ble 0 srcOff = true := rfl
      have hWinD : Nat.ble 0 dstOff = true := rfl
      unfold evalCopyMemory endpointAccessCheck readRootAbstractBytes commitRootAbstractBytes
      simp only [hResEp srcOff, hResEp dstOff, seq_length_eq,
        show Nat.ble (Nat.add srcOff (count.toNat * u.width)) ga.bytes.length = true from Nat.ble_eq.mpr hInS,
        show Nat.ble (Nat.add dstOff (count.toNat * u.width)) ga.bytes.length = true from Nat.ble_eq.mpr hInD,
        hTotEq0, hMut, hWinS, hWinD, Bool.true_and,
        show layoutPointerBytes wLayouts = 8 from rfl,
        globalAllocSlice_no_relocs ga hRel0,
        sliceAbstractBytes_map_opt ga.bytes srcOff (count.toNat * u.width) hInS,
        hWrAt, List.length_map, hNewLen, Nat.beq_refl,
        abstractBytesToGlobalOptBytes_map_opt, buildGlobalRelocsAux_map_opt]
      have hReread : globalAllocSliceToAbstractBytes ga' 0 ga.bytes.length 8 =
          .some (ga'.bytes.map optByteToAbstract) := by
        rw [← hNewLen]; exact globalAllocSlice_no_relocs ga' rfl
      have hGa'Mut : (⟨ga.allocId, ga'.bytes, [], ga.align, .mut⟩ : CapturedAllocation) = ga' := by
        dsimp only [ga']; rw [hMut]
      rw [hGa'Mut, hReread]; dsimp only; rw [abstractBytesEq_refl_opt]; dsimp only; rw [hUpdGs]
    let s' : MachineState := {
      frame := ⟨targetBb, 0, s.frame.locals.set destLoc (.init .unit)⟩,
      memory := { s.memory with
        globals := gs',
        borrows := invalidateConflictingBorrows s.memory.borrows destLoc .none (length s.memory.callStack) } }
    have hWrRet : writeRawPtrIntrinsicReturn { s with memory := { s.memory with globals := gs' } }
        wBody.localDecls wLayouts s.frame.locals
        { local_ := destLoc, projection := [] } (.some targetBb) .unit = MirStepNode.step s' := by
      have hDeclsCons : ∃ d ds_, wBody.localDecls = d :: ds_ := ⟨_, _, rfl⟩
      rcases hDeclsCons with ⟨d, dsDecls, hDeclsEq⟩
      unfold writeRawPtrIntrinsicReturn writeIntrinsicReturnWithProtectors writeReturnDestination
      rw [hValTy, hDeclsEq]
      cases hSlot : slot with
      | dead => exact absurd hSlot hSlotNe
      | uninit => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
      | init _ => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
    let st' : VolatileGlobalState := { st with alloc := a' }
    have hRel' : RelGlobalAlloc ga' st'.baseAddr st'.allocId st'.alloc :=
      RelGlobalAlloc.of_raw_init rfl hPow2 (by simp [st', ga', hMut, hMut']) rfl
        (by rw [hSz', hSzA, hNewLen]) (by rw [hLen', hLenA, hNewLen]) (by rw [hNewLen]; exact h64)
        hBaseNz (by rw [hNewLen]; exact hBaseFit) hProv' (by rw [hSz']; exact hMask') hRaw' hAidEq
    have hIntNone : ∀ o, rawAccessIntAddr? s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, o⟩ 8) = .none := by
      intro o; unfold rawAccessIntAddr?; simp [layoutPointerBytes, wLayouts, hAidNz]
    refine ⟨s', ga', st', ?_, hLuGs, rfl, ?_, hRel'⟩
    · unfold evalVolatileCopyCall
      simp only [hNullDst, hNullSrc, hCntDec, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq,
        hBleT, hNz, Bool.or_self, Bool.and_false, hPairOk, hIntNone, Nat.mul_eq, hDisjOk _ hSafe, hCopyOk, hWrRet]
    · rw [hMiriCopyEq, hCompOfLe hLeMax]
      simp only [hAlS, hAlD, decide_true, Bool.true_eq_false, ↓reduceIte,
        show (Miri.ABI.Size.ofBytes (UInt64.ofNat (count.toNat * u.width))).bytes =
          UInt64.ofNat (count.toNat * u.width) from rfl,
        hSzNz, Bool.false_eq_true, hCopyM]
      rfl

/-- Universal uninhabited `!` correspondence (`Trusted V06` ↔ unmodified `Miri.Memory.Validity.checkPrimitive`),
with Miri's `ScalarValidityLayout` size tied directly to `!`'s 0-byte layout! -/
theorem uninhabited_never_correspondence {Prov MachineError HookState : Type}
    [PointerProvenance Prov]
    (isVolatile requiresAlign : Bool) (s : MachineState) (target : ResolvedCallTarget)
    (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (ptrVal storedVal : Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx)
    (lay : ScalarValidityLayout) (hLaySz : lay.size = Miri.ABI.Size.ZERO)
    (sc : Scalar Prov)
    (mayBeNull : Scalar Prov → HookState → EStateM.Result MachineError HookState Bool) (st : HookState)
    (hPt : resolveIntrinsicPointeeTy? target decls layouts argOps = .some .never)
    (hUninh : isUninhabitedTy decls layouts 8
      (resolveIntrinsicPointeeFullTy decls layouts argOps .never) = true) :
    evalRawPtrLoadCall isVolatile requiresAlign s target decls layouts argOps [ptrVal]
      locals' dest targetOpt = MirStepNode.fail .ub ∧
    evalRawPtrStoreCall isVolatile requiresAlign s target decls layouts argOps [ptrVal, storedVal]
      locals' dest targetOpt = MirStepNode.fail .ub ∧
    Validity.checkPrimitive .never lay sc mayBeNull st = .error (.failure .neverValue) st := by
  let _ := hLaySz
  refine ⟨?_, ?_, miri_validity_checkPrimitive_never_err lay sc mayBeNull st⟩
  · unfold evalRawPtrLoadCall
    cases h : isNullThinPtr s.memory (layoutPointerBytes layouts) ptrVal <;>
      simp only [h, hPt, hUninh] <;> rfl
  · unfold evalRawPtrStoreCall
    cases h : isNullThinPtr s.memory (layoutPointerBytes layouts) ptrVal <;>
      simp only [h, hPt, hUninh] <;> rfl

/-- Universal P0-1 `Option<bool>` invalid-niche UB agreement (`Trusted V06` ↔ unmodified
`Miri.Memory.Validity.checkScalar` AND `Miri.Interpreter.Discriminant.readDiscriminant`):
for EVERY byte `b : UInt8` with `3 ≤ b.toNat`, BOTH `Trusted.validateMultiVariantTagBytes = .ub`,
Miri `Validity.checkScalar [0, 2] = .error (.failure (.invalidScalarBits ...))`, AND Miri
`Discriminant.readDiscriminant` rejects with `"InvalidTag(outside valid range)"`! -/
theorem option_bool_invalid_niche_correspondence {Prov MachineError HookState : Type}
    [PointerProvenance Prov]
    (b : UInt8) (hge : 3 ≤ b.toNat)
    (mayBeNull : Scalar Prov → HookState → EStateM.Result MachineError HookState Bool) (st : HookState) :
    let lOptBool := lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩))
      (.arbitrary [⟨0⟩] [0])
      (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]])
      false [] [0, 1]
    let mLay : ScalarValidityLayout := ⟨Miri.ABI.Size.ofBytes 1, ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 2⟩⟩
    let sc : Scalar Prov := Scalar.fromScalarInt (ScalarInt.ofUInt8 b)
    validateMultiVariantTagBytes wState.memory wLayouts lOptBool
      (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]]
      [.init b none] = .ub ∧
    Validity.checkScalar mLay sc mayBeNull st =
      .error (.failure (.invalidScalarBits (BitVec.ofNat 128 b.toNat) mLay)) st ∧
    Discriminant.readDiscriminant (sparseDiscriminantHooks [0, 1]) ()
      ⟨.immediate (.scalar (Scalar.fromScalarInt (ScalarInt.ofUInt8 b))), vgOptionBoolNicheLayout⟩ () =
      .error (.undefinedBehavior "InvalidTag(outside valid range)") () := by
  refine ⟨?_, (miri_validity_checkScalar_u8_range_iff 0 2 (by decide) (by decide) b mayBeNull st).2 (by omega),
    miri_readDiscriminant_option_bool_niche b hge⟩
  have hgt : Nat.ble b.toBitVec.toNat 2 = false := by
    rw [Bool.eq_false_iff]; intro h; have hle : b.toNat ≤ 2 := Nat.le_of_ble_eq_true h; omega
  have hDecSc : decodeScalarBytes [.init b none] false = .some (⟨b.toBitVec.toNat, 1⟩, none) := by
    simp [decodeScalarBytes, length, Nat.zero_add]
  have hle0 : Nat.ble 0 b.toBitVec.toNat = true := rfl
  have hVal : validateScalarLayoutBytes wState.memory wLayouts
      (.initialized (.int 8 false) ⟨0, 2⟩) [.init b none] = .ub := by
    unfold validateScalarLayoutBytes wrappingRangeContains
    simp only [wLayouts, length, hasUninitByte, bytesHaveRealProvenance, hDecSc, hle0, hgt]
    rfl
  have hSlice : multiVariantTagSlice? wLayouts
      (lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩))
        (.arbitrary [⟨0⟩] [0])
        (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]])
        false [] [0, 1])
      (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.init b none] =
      .some (0, 1, [.init b none]) := rfl
  unfold validateMultiVariantTagBytes
  simp only [hSlice, hVal]

/-- Universal P0-2 immutable `static` write-UB correspondence (`Trusted V06` ↔ unmodified
`Miri.Memory.Allocation.{writeScalar, writeRepeatedByte}`) over a **related** global allocation
`hRel : RelGlobalAlloc ga base aid alloc` and **non-empty** write `hNe : bs ≠ []` (fixing the
zero-byte `bs = []` corner case where callers short-circuit before endpoint writes!). -/
theorem immutable_static_write_correspondence
    (ga : CapturedAllocation) (base : UInt64) (aid : Miri.Memory.AllocId)
    (alloc : Allocation AnnealProv Unit)
    (hRel : RelGlobalAlloc ga base aid alloc) (hRO : ga.mutability = .not)
    (bs : List AbstractByte) (hNe : bs ≠ []) (hLen : bs.length ≤ ga.bytes.length)
    (byte : UInt8) (sc : Scalar AnnealProv) :
    let range := allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes (UInt64.ofNat bs.length))
    writeRawPtrEndpointBytes
      { frame := { blockIdx := 0, stmtIdx := 0, locals := [] },
        memory := { emptyMemory with globals := [ga] } }
      [] [] wLayouts ⟨ga.allocId, 0⟩ bs = .ub ∧
    Allocation.writeScalar annealTargetDataLayout range sc alloc = .error .readOnlyAllocation alloc ∧
    Allocation.writeRepeatedByte Miri.ABI.Size.ZERO byte (UInt64.ofNat bs.length)
      (Miri.ABI.Size.ofBytes 8) alloc = .error .readOnlyAllocation alloc := by
  have hARo : alloc.mutability = .Not := hRel.mut_iff.2 hRO
  have hLookup : lookupGlobalAlloc [ga] ga.allocId = .some ga := by simp [lookupGlobalAlloc]
  have hFits : Nat.ble (Nat.add 0 (length bs)) (length ga.bytes) = true := by
    rw [seq_length_eq, seq_length_eq, Nat.ble_eq, Nat.add_eq]; omega
  have hPos : 0 < bs.length := by cases bs with | nil => exact absurd rfl hNe | cons _ _ => simp
  have h64 := hRel.2.2.2.2.2.1
  have hSzA := hRel.2.2.2.1
  have hLenA := hRel.2.2.2.2.1
  have hCntNe : UInt64.ofNat bs.length ≠ 0 := by
    intro h; have := congrArg UInt64.toNat h
    rw [vg_u64_toNat_ofNat (by omega)] at this; change bs.length = 0 at this; omega
  have hSl := vg_getBytesUnchecked_inbounds alloc (by rw [hSzA, hLenA]) 0 bs.length (by rw [hSzA]; omega)
  refine ⟨?_, miri_alloc_writeScalar_readOnly_err _ _ _ alloc hARo,
    (miri_alloc_writeRepeatedByte_readOnly_err Miri.ABI.Size.ZERO byte (UInt64.ofNat bs.length)
      (Miri.ABI.Size.ofBytes 8) alloc hARo ⟨_, hSl⟩).1 hCntNe⟩
  unfold writeRawPtrEndpointBytes resolveLiveMemEndpoint endpointAccessCheck rawPtrEndpointWritable
  dsimp only [emptyMemory, lookupBorrow]
  rw [hLookup]; dsimp only; rw [hFits, hRO]
  have hNz : (length bs).beq 0 = false := by
    rw [seq_length_eq]; cases bs with | nil => exact absurd rfl hNe | cons _ _ => rfl
  rw [hNz]; rfl

/-- Universal unaligned `PtrByteFrag` coherence correspondence at arbitrary offset `base`. -/
theorem ptr_byte_unaligned_coherence_correspondence (base addr allocId tag : Nat)
    (hbd : base + 8 < 2 ^ 64)
    (ha : allocId + 1 < 2 ^ 64) (ht : tag + 1 < 2 ^ 64) :
    let bs := encodePtrBytes addr 8 allocId tag
    abstractBytesCoherentPtrProv? bs = some ⟨allocId, tag, 0, normPtrByteOffset 8 addr, 8⟩ ∧
    trRead (PtrByteCoherenceLM.V06.trEntriesAt pvRt base bs) (UInt64.ofNat base) 8 =
      .ok (some (pvRt allocId tag)) ∧
    trRead (PtrByteCoherenceLM.V06.trEntriesAt pvCt base bs) (UInt64.ofNat base) 8 =
      .ok (some (pvCt allocId tag)) := by
  intro bs
  have hcoh : abstractBytesCoherentPtrProv? bs =
      some ⟨allocId, tag, 0, normPtrByteOffset 8 addr, 8⟩ := by
    simp (config := { decide := true }) [bs,
      abstractBytesCoherentPtrProv?, abstractBytesCoherentPtrProvAux]
    rfl
  have hwf : ∀ (i : Nat) (v : UInt8) (f : PtrByteFrag),
      bs[i]? = some (.init v (some f)) → PtrByteCoherenceLM.V06.WF 8 f := by
    intro i v f hi
    obtain ⟨v', f', hv, _, hwf⟩ := PtrByteCoherenceLM.V06.encodePtrBytes_wf addr 8 allocId tag i _ hi
    injection hv with _ hf; injection hf with hf; subst hf; exact hwf
  have hRt : trRead (PtrByteCoherenceLM.V06.trEntriesAt pvRt base bs) (UInt64.ofNat base) 8 =
      .ok (some (pvRt allocId tag)) := by
    have h := PtrByteCoherenceLM.V06.readPtr8_allBytes_at_runtime_corr pvRt rfl base hbd bs rfl hwf
      (fun i v f hi => by
        obtain ⟨_, _, hv, hf, _⟩ := PtrByteCoherenceLM.V06.encodePtrBytes_wf addr 8 allocId tag i _ hi
        injection hv with _ he; injection he with he; subst he; subst hf
        exact PtrByteCoherenceLM.pvRt_ne_wildcard allocId tag ha ht)
      (fun i j vi vj fi fj hi hj _ => by
        obtain ⟨_, _, hvi, hfi, _⟩ := PtrByteCoherenceLM.V06.encodePtrBytes_wf addr 8 allocId tag i _ hi
        obtain ⟨_, _, hvj, hfj, _⟩ := PtrByteCoherenceLM.V06.encodePtrBytes_wf addr 8 allocId tag j _ hj
        injection hvi with _ hei; injection hei with hei; subst hei; subst hfi
        injection hvj with _ hej; injection hej with hej; subst hej; subst hfj
        exact ⟨rfl, rfl⟩)
    rw [h, hcoh]; rfl
  have hCt : trRead (PtrByteCoherenceLM.V06.trEntriesAt pvCt base bs) (UInt64.ofNat base) 8 =
      .ok (some (pvCt allocId tag)) := by
    have h := PtrByteCoherenceLM.V06.readPtr8_allBytes_at_ctfe_corr pvCt rfl base hbd bs rfl hwf
      (fun i v f hi => by intro hw; cases hw)
      (fun i j vi vj fi fj hi hj _ => by
        obtain ⟨_, _, hvi, hfi, _⟩ := PtrByteCoherenceLM.V06.encodePtrBytes_wf addr 8 allocId tag i _ hi
        obtain ⟨_, _, hvj, hfj, _⟩ := PtrByteCoherenceLM.V06.encodePtrBytes_wf addr 8 allocId tag j _ hj
        injection hvi with _ hei; injection hei with hei; subst hei; subst hfi
        injection hvj with _ hej; injection hej with hej; subst hej; subst hfj
        exact ⟨rfl, rfl⟩)
    rw [h, hcoh]
  exact ⟨hcoh, hRt, hCt⟩


/-- Universal dispatch theorem for `evalUnlinkedPtrAccessCall?`:
- `core::ptr::read_unaligned`  -> `evalRawPtrLoadCall false false`
- `core::ptr::write_unaligned` -> `evalRawPtrStoreCall false false`
- `core::ptr::read_volatile`   -> `evalRawPtrLoadCall true true`
- `core::ptr::write_volatile`  -> `evalRawPtrStoreCall true true` -/
theorem evalUnlinkedPtrAccessCall?_dispatch
    (s : MachineState) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value)
    (locals' : List LocalSlot) (destination : Place) (targetOpt : Option BasicBlockIdx) :
    (target.defPath = "core::ptr::read_unaligned" →
      evalUnlinkedPtrAccessCall? s target bodyLocalDecls bodyLayouts argOps argVals locals' destination targetOpt =
        .some (evalRawPtrLoadCall false false s target bodyLocalDecls bodyLayouts argOps argVals locals' destination targetOpt)) ∧
    (target.defPath = "core::ptr::write_unaligned" →
      evalUnlinkedPtrAccessCall? s target bodyLocalDecls bodyLayouts argOps argVals locals' destination targetOpt =
        .some (evalRawPtrStoreCall false false s target bodyLocalDecls bodyLayouts argOps argVals locals' destination targetOpt)) ∧
    (target.defPath = "core::ptr::read_volatile" →
      evalUnlinkedPtrAccessCall? s target bodyLocalDecls bodyLayouts argOps argVals locals' destination targetOpt =
        .some (evalRawPtrLoadCall true true s target bodyLocalDecls bodyLayouts argOps argVals locals' destination targetOpt)) ∧
    (target.defPath = "core::ptr::write_volatile" →
      evalUnlinkedPtrAccessCall? s target bodyLocalDecls bodyLayouts argOps argVals locals' destination targetOpt =
        .some (evalRawPtrStoreCall true true s target bodyLocalDecls bodyLayouts argOps argVals locals' destination targetOpt)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    (unfold evalUnlinkedPtrAccessCall? classifyUnlinkedPtrAccess?; rw [h]; rfl)

/-- Universal 32-bit `isize::MAX` overflow correspondence (`Trusted V06` over `wLayouts32` ↔
unmodified Miri `Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout32 lmIsizeMax32) () "volatile_set_memory"`):
for EVERY `u ∈ {u8, u32}`, EVERY `byte : UInt8`, EVERY 32-bit `count : UInt64` with
`count.toNat < 2 ^ 32` and `isizeMaxBytes (layoutPointerBytes wLayouts32) < count.toNat * u.width`,
BOTH Trusted `evalVolatileSetMemoryCall` and unmodified Miri `Intrinsics.eval` fault UB!
(Pointer-independent: both sides reject `isize::MAX` overflow before resolving or dereferencing
the destination pointer, so no `RelGlobalAlloc` / `hGlob` allocation link is required.) -/
theorem sim_volatile_set_memory_isize_overflow_32
    (u : LMUintTy) (s : MachineState) (allocId off : Nat) (byte : UInt8) (count : UInt64)
    (target : ResolvedCallTarget) (argOps : List Operand)
    (destLoc : Nat) (targetBb : BasicBlockIdx) (st : VolatileGlobalState)
    (hAllocId : allocId ≠ 0)
    (hCnt32 : count.toNat < 2 ^ 32)
    (hOv : isizeMaxBytes (layoutPointerBytes wLayouts32) < count.toNat * u.width)
    (hPt : resolveIntrinsicPointeeTy? target wBody32.localDecls wLayouts32 argOps = .some (simRigidTy u))
    (hFull : resolveIntrinsicPointeeFullTy wBody32.localDecls wLayouts32 argOps (simRigidTy u) =
      { kind := simRigidTy u, layoutIdx := simLayIdx u }) :
    let h32 := volatileGlobalIntrinsicHooks annealTargetDataLayout32 lmIsizeMax32
    let dstOp := vgPtrOp annealTargetDataLayout32 u st.allocId (st.baseAddr + UInt64.ofNat off)
    evalVolatileSetMemoryCall s target wBody32.localDecls wLayouts32 argOps
      [.ptr ⟨allocId, off⟩ 4, .scalar ⟨byte.toNat, 1⟩, .scalar ⟨count.toNat, 4⟩]
      s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb) = MirStepNode.fail .ub ∧
    Intrinsics.eval h32 () "volatile_set_memory" #[]
      #[dstOp, vgU8Op byte, vgUsizeOp annealTargetDataLayout32 count]
      (.ret vgUnitLayout) (some targetBb) st =
      .error (.undefinedBehavior "overflow computing total size of write_bytes") st := by
  dsimp only
  have hAidNz : Nat.beq allocId 0 = false := by
    cases hb : Nat.beq allocId 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hAllocId
  have hNull : isNullThinPtr s.memory (layoutPointerBytes wLayouts32) (.ptr ⟨allocId, off⟩ 4) = .some false := by
    unfold isNullThinPtr; simp [layoutPointerBytes, wLayouts32, hAidNz]
  have hByteDec : decodeVolatileSetByte? (.scalar ⟨byte.toNat, 1⟩) = .ok byte.toNat := by
    have hb : byte.toNat < 256 := byte.toFin.isLt
    have hlt : Nat.blt byte.toNat 256 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
    unfold decodeVolatileSetByte?; simp [hlt]
  have hCntDec : decodeUsizeArg? s.memory (layoutPointerBytes wLayouts32) (.scalar ⟨count.toNat, 4⟩) = .ok count.toNat := by
    have hlt : Nat.blt count.toNat (scalarModulus 4) = true := by
      unfold Nat.blt; rw [Nat.ble_eq]; change count.toNat + 1 ≤ 2 ^ 32; omega
    unfold decodeUsizeArg?; simp [layoutPointerBytes, wLayouts32, hlt]
  have hSized : isUnsizedRigidTy 8 (simRigidTy u) = false := by cases u <;> rfl
  have hElemLay : resolveRawPtrElemLayout? wBody32.localDecls wLayouts32 (simRigidTy u)
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = .some (u.width, u.width) := by
    cases u <;> rfl
  have hElemNz : Nat.beq u.width 0 = false := by cases u <;> rfl
  have hIsizeEq : Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts32)) 2) 1 = 2 ^ 31 - 1 := rfl
  have hOv' : 2 ^ 31 - 1 < count.toNat * u.width := hOv
  have hBleF : Nat.ble (Nat.mul count.toNat u.width) (2 ^ 31 - 1) = false := by
    cases hb : Nat.ble (Nat.mul count.toNat u.width) (2 ^ 31 - 1)
    · rfl
    · have := Nat.le_of_ble_eq_true hb; simp only [Nat.mul_eq] at this; omega
  have hCompNone : IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) count lmIsizeMax32 = none := by
    rw [← (isizeMax_overflow_iff_miri_32 (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) count).2]
    have hw : (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat = u.width := by cases u <;> rfl
    change Nat.ble (Nat.mul count.toNat (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat) (2 ^ 31 - 1) = false
    rw [hw]; exact hBleF
  have hByteRound : UInt8.ofNat (BitVec.ofNat 128 byte.toNat).toNat = byte := by
    have hb : byte.toNat < 256 := byte.toFin.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact UInt8.ofNat_toNat
  have h32 : (UInt32.ofNat count.toNat).toNat = count.toNat := by
    change count.toNat % 2 ^ 32 = count.toNat; exact Nat.mod_eq_of_lt hCnt32
  have hCnt32Round : UInt64.ofNat (BitVec.ofNat 128 (UInt32.ofNat count.toNat).toNat).toNat = count := by
    apply UInt64.toNat_inj.mp
    rw [h32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), vg_u64_toNat_ofNat (by omega)]
  have hCnt32NotGt : ¬ (BitVec.ofNat 128 (UInt32.ofNat count.toNat).toNat).toNat > 18446744073709551615 := by
    rw [h32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hPtr32Mod : (BitVec.ofNat 128 (UInt32.ofNat (st.baseAddr + UInt64.ofNat off).toNat).toNat).toNat ≤ 18446744073709551615 := by
    have hlt : (UInt32.ofNat (st.baseAddr + UInt64.ofNat off).toNat).toNat < 2 ^ 32 := (UInt32.ofNat _).toFin.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨?_, ?_⟩
  · unfold evalVolatileSetMemoryCall
    simp only [hNull, hByteDec, hCntDec, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq, hBleF]
  · rw [miri_intrinsics_eval_volatile_set_memory]
    unfold Intrinsics.writeBytes
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.pointer,
      Miri.Interpreter.Intrinsics.scalar, Miri.Interpreter.Intrinsics.usize]
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.scalar]
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.liftResult,
      Miri.Interpreter.Intrinsics.ub]
    cases u <;> (
      dsimp only [LMUintTy.width] at hCompNone
      simp only [volatileGlobalIntrinsicHooks, vgPtrOp, vgU8Op, vgUsizeOp, vgPtrSizedScalarInt,
        LMUintTy.ptrLayout, LMUintTy.ptrTyId, LMUintTy.miriLayout, scalarLayoutData,
        translateSizeBytes, translateAlignBytes, vgUsizeLayout,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, throw, throwThe,
        MonadExceptOf.throw, EStateM.throw, Except.bind, Except.pure, Except.mapError,
        show Miri.ABI.Size.fromBits Miri.ABI.PointerWidth.w32.bits = Miri.ABI.Size.ofBytes 4 from rfl,
        show ((Miri.ABI.Size.ofBytes 4).bytes == 0) = false from rfl,
        show ((Miri.ABI.Size.ofBytes 1).bytes == 0) = false from rfl,
        bne_self_eq_false, 
        Miri.Interpreter.Immediate.toScalar, Miri.Memory.Scalar.toPointer,
        Miri.Memory.Scalar.toBitsOrPtrInternal, Miri.Memory.Pointer.withOptionalProvenance,
        Miri.Memory.Scalar.fromPointer, Miri.Memory.Scalar.fromScalarInt,
        Miri.Memory.Scalar.toUInt8, Miri.Memory.Scalar.toTargetUsize, Miri.Memory.Scalar.toUInt,
        Miri.Memory.Scalar.toBits, Miri.Memory.Scalar.toScalarInt, Miri.Memory.Scalar.tryToScalarInt,
        Miri.Memory.ScalarInt.toBits, Miri.Memory.ScalarInt.ofUInt8, Miri.Memory.ScalarInt.ofUInt32,
        Miri.Memory.ScalarInt.size,
        annealTargetDataLayout32, annealTargetDataLayout, hByteRound, hCnt32NotGt, hCnt32Round,
        Bool.false_eq_true, ↓reduceIte, hCompNone])

/-- **Universal Step Simulation 5 (Unaligned Load: `read_unaligned` / `unaligned_volatile_load`)**:
for EVERY `u ∈ {u8, u32}`, EVERY `isVolatile : Bool`, EVERY live global allocation `ga` of
**ARBITRARY alignment** (including `align = 1`!) placed at **ARBITRARY nonzero base address**
(including odd `0x1001`!), EVERY byte offset `off` (including odd offsets!), and a fresh distinct
stack scratch allocation `st.tmp` (`MaybeUninit<T>`, size `u.width`, `st.allocId ≠ st.tmpId`),
`Trusted.V06.evalRawPtrLoadCall isVolatile false` agrees with `Intrinsics.copyWith (unalignedCopyHooks ...)`
(Miri's exact `core::ptr::read_unaligned` `CopyNonOverlapping` lowering for `isVolatile = false`; for
`isVolatile = true`, vendored `Intrinsics.eval` returns `.ok false` on `unaligned_volatile_load` per
`DIV-LM-VENDOR-UNMATCHED-NAMES`, so `copyWith` serves as a Lean-chosen reference model copying
`u.width` `u8` bytes at alignment `1`
with `nonoverlapping = true` into `st.tmp`, followed by `st'.tmp.readScalar` = `tmp.assume_init()`):
1. OOB (`ga.bytes.length < off + u.width`): Trusted `.fail .ub` ∧ Miri `copyWith = .error (.undefinedBehavior "memory access out of bounds") st`;
2. In-bounds, uninit (`initAll = false`): Trusted `.fail .ub` ∧ Miri `copyWith = .ok () st'` ∧ `st'.tmp.readScalar` faults `.invalidUninitBytes` (`tmp.assume_init()` UB!);
3. In-bounds, init (`initAll = true`): Trusted steps and writes `Scalar ⟨lmLeValue ds, u.width⟩` to `destLoc`,
   Miri `copyWith = .ok () st'` AND `st'.tmp.readScalar = .ok (Scalar.fromScalarInt msc)` with
   `LMUintScalarRel (lmLeValue ds) u.width msc`, preserving `RelGlobalAlloc`!
(Null and provenance-free integer pointers are outside the live-allocation hypotheses and documented in `DIV-LM-VOLATILE-MMIO`.) -/
theorem sim_unaligned_load_copyWith
    (u : LMUintTy) (isVolatile : Bool)
    (s : MachineState) (ga : CapturedAllocation) (off : Nat)
    (target : ResolvedCallTarget) (argOps : List Operand)
    (destLoc : Nat) (targetBb : BasicBlockIdx)
    (st : UnalignedCopyState) (initAll tmpInit : Bool)
    (hAllocId : ga.allocId ≠ 0)
    (hDistinct : st.allocId ≠ st.tmpId)
    (hOffFit : st.baseAddr.toNat + off + u.width < 2 ^ 64)
    (hNoBor : lookupBorrow s.memory.borrows ga.allocId = .none)
    (hGlob : lookupGlobalAlloc s.memory.globals ga.allocId = .some ga)
    (hRel : RelGlobalAlloc ga st.baseAddr st.allocId st.alloc)
    (hMask : st.alloc.initializationMask = InitMask.new st.alloc.byteSize initAll)
    (hInitBytes : (initAll = true → ∃ raw : List UInt8, ga.bytes = raw.map some) ∧
                  (initAll = false → ga.bytes = List.replicate ga.bytes.length none))
    (hTmpSz : st.tmp.byteSize.bytes.toNat = u.width)
    (hTmpLen : st.tmp.len = u.width)
    (hTmpMut : st.tmp.mutability = .Mut)
    (hTmpProv : st.tmp.provenanceMap = ProvenanceMap.new)
    (hTmpMask : st.tmp.initializationMask = InitMask.new st.tmp.byteSize tmpInit)
    (hPt : resolveIntrinsicPointeeTy? target wBody.localDecls wLayouts argOps = .some (simRigidTy u))
    (hFull : resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts argOps (simRigidTy u) =
      { kind := simRigidTy u, layoutIdx := simLayIdx u })
    (hDestTy : placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] } =
      .some { kind := simRigidTy u, layoutIdx := simLayIdx u })
    (hDestSlot : ∃ slot, get? s.frame.locals destLoc = .some slot ∧ slot ≠ .dead)
    (hNoProt : hasProtectedWriteConflict s.memory.borrows s.memory.activeProtectors
      destLoc .none .nil 0 0 (length s.memory.callStack) = false) :
    let h := unalignedCopyHooks annealTargetDataLayout lmIsizeMax64
    let srcOp := vgPtrOp annealTargetDataLayout .u8 st.allocId (st.baseAddr + UInt64.ofNat off)
    let dstOp := vgPtrOp annealTargetDataLayout .u8 st.tmpId st.tmpBaseAddr
    let cntOp := vgUsizeOp annealTargetDataLayout (UInt64.ofNat u.width)
    let tRes := evalRawPtrLoadCall isVolatile false s target wBody.localDecls wLayouts argOps
      [.ptr ⟨ga.allocId, off⟩ 8] s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb)
    let mCopy := Intrinsics.copyWith h () srcOp dstOp cntOp true st
    (ga.bytes.length < off + u.width →
      tRes = MirStepNode.fail .ub ∧
      mCopy = .error (.undefinedBehavior "memory access out of bounds") st) ∧
    (off + u.width ≤ ga.bytes.length → initAll = false →
      tRes = MirStepNode.fail .ub ∧
      ∃ st', mCopy = .ok () st' ∧
        (∃ bad, st'.tmp.readScalar annealTargetDataLayout
          (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width))) false =
          .error (.invalidUninitBytes bad))) ∧
    (off + u.width ≤ ga.bytes.length → initAll = true →
      ∃ s' st' msc ds,
        (ga.bytes.drop off).take u.width = ds.map some ∧
        tRes = MirStepNode.step s' ∧
        get? s'.frame.locals destLoc = .some (.init (.scalar ⟨lmLeValue ds, u.width⟩)) ∧
        mCopy = .ok () st' ∧
        st'.tmp.readScalar annealTargetDataLayout
          (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width))) false =
          .ok (Scalar.fromScalarInt msc) ∧
        LMUintScalarRel (lmLeValue ds) u.width msc ∧
        RelGlobalAlloc ga st'.baseAddr st'.allocId st'.alloc) := by
  dsimp only
  have ⟨hRel0, hPow2, _, hSzA, hLenA, _, hBaseNz, _, hProvA, _, _, _⟩ := hRel
  have hAidNz : Nat.beq ga.allocId 0 = false := by
    cases hb : Nat.beq ga.allocId 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hAllocId
  have hNull : isNullThinPtr s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .some false := by
    unfold isNullThinPtr; simp [layoutPointerBytes, wLayouts, hAidNz]
  have hSized : isUnsizedRigidTy 8 (simRigidTy u) = false := by cases u <;> rfl
  have hInh : isUninhabitedTy wBody.localDecls wLayouts 8
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = false := by cases u <;> rfl
  have hElemLay : resolveRawPtrElemLayout? wBody.localDecls wLayouts (simRigidTy u)
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = .some (u.width, u.width) := by
    cases u <;> rfl
  have hIsize : Nat.ble u.width (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1) = true := by
    cases u <;> rfl
  have hEq0 : Nat.beq u.width 0 = false := by cases u <;> rfl
  have hNz : Bool.not (Nat.beq u.width 0) = true := by cases u <;> rfl
  have hIntStep : rawPtrIntAddrAccessStep? isVolatile s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .none := by
    unfold rawPtrIntAddrAccessStep? rawAccessIntAddr?
    simp [layoutPointerBytes, wLayouts, hAidNz]
  have hCheckAl1 : checkRawPtrAccessAligned s s.frame.locals wBody.localDecls wLayouts
      (.ptr ⟨ga.allocId, off⟩ 8) 1 true = .ok () := by
    unfold checkRawPtrAccessAligned; simp [layoutPointerBytes, wLayouts, hAidNz]
  have hResEp : resolveLiveMemEndpoint s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ =
      .ok { allocKey := .global ga.allocId, allocSize := length ga.bytes, effOff := off,
            tagWindow := .some (0, length ga.bytes), borrow? := .none, globalAlloc? := .some ga,
            targetDecls := wBody.localDecls, targetLayouts := wLayouts,
            rootTy? := .none, rootSlot? := .none, rootAlign? := .some ga.align.bytes } := by
    unfold resolveLiveMemEndpoint; simp only [hNoBor, hGlob, hPow2, ProvenancePtr.tag]
  have hAddrNat : (st.baseAddr + UInt64.ofNat off).toNat = st.baseAddr.toNat + off := by
    rw [UInt64.toNat_add, vg_u64_toNat_ofNat (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  have hSubAddr : (st.baseAddr + UInt64.ofNat off) - st.baseAddr = UInt64.ofNat off := by
    apply UInt64.toNat_inj.mp
    have hLe : st.baseAddr ≤ st.baseAddr + UInt64.ofNat off := by rw [UInt64.le_iff_toNat_le, hAddrNat]; omega
    rw [UInt64.toNat_sub_of_le _ _ hLe, hAddrNat, vg_u64_toNat_ofNat (by omega)]; omega
  have hNotLtBase : ¬ (st.baseAddr + UInt64.ofNat off < st.baseAddr) := by
    rw [UInt64.lt_iff_toNat_lt, hAddrNat]; omega
  have hDistBeq : (st.allocId == st.tmpId) = false := by
    cases hb : (st.allocId == st.tmpId)
    · rfl
    · exact absurd (eq_of_beq hb) hDistinct
  have hResolveSrc : ucResolveOffset st.allocId st.baseAddr
      ⟨Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off), some (.concrete st.allocId BorTag.one)⟩ =
      .ok (Miri.ABI.Size.ofBytes (UInt64.ofNat off)) := by
    unfold ucResolveOffset; simp [Miri.ABI.Size.ofBytes, hNotLtBase, hSubAddr]
  have hResolveDst : ucResolveOffset st.tmpId st.tmpBaseAddr
      ⟨Miri.ABI.Size.ofBytes st.tmpBaseAddr, some (.concrete st.tmpId BorTag.one)⟩ =
      .ok (Miri.ABI.Size.ofBytes (UInt64.ofNat 0)) := by
    unfold ucResolveOffset; simp [Miri.ABI.Size.ofBytes]
  have hMiriCopyEq :
      Intrinsics.copyWith (unalignedCopyHooks annealTargetDataLayout lmIsizeMax64) ()
        (vgPtrOp annealTargetDataLayout .u8 st.allocId (st.baseAddr + UInt64.ofNat off))
        (vgPtrOp annealTargetDataLayout .u8 st.tmpId st.tmpBaseAddr)
        (vgUsizeOp annealTargetDataLayout (UInt64.ofNat u.width)) true st =
      match Allocation.copy st.alloc
          (allocRange (Miri.ABI.Size.ofBytes (UInt64.ofNat off)) (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)))
          (Miri.ABI.Size.ofBytes (UInt64.ofNat 0)) (Miri.ABI.Size.ofBytes 8) false true st.tmp with
      | .ok () tmp' => .ok () { st with tmp := tmp' }
      | .error e _ => .error (vgAllocErrToStepError e) st := by
    unfold Intrinsics.copyWith
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.liftResult,
      Miri.Interpreter.Intrinsics.ub]
    have hAlSrc := vg_size_isAligned_u8 (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off))
    have hAlDst := vg_size_isAligned_u8 (Miri.ABI.Size.ofBytes st.tmpBaseAddr)
    cases u <;> (
      simp only [vgPtrOp, LMUintTy.ptrLayout, LMUintTy.ptrTyId,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure,
        uc_pointeeType_11, uc_layoutOf_1]
      simp only [unalignedCopyHooks, ucCheckAlign, vgUsizeOp, vgPtrSizedScalarInt,
        LMUintTy.miriLayout, LMUintTy.width, scalarLayoutData,
        translateSizeBytes, show translateAlignBytes 1 = { pow2 := 0 } by decide,
        vg_scalar_fromPointer_toPointer, vgUsizeLayout,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, 
        Except.bind, Except.pure, Except.mapError,
        show Miri.ABI.Size.fromBits Miri.ABI.PointerWidth.w64.bits = Miri.ABI.Size.ofBytes 8 from rfl,
        show ((Miri.ABI.Size.ofBytes 8).bytes == 0) = false from rfl,
        bne_self_eq_false, beq_self_eq_true, Bool.and_self,
        Miri.Interpreter.Immediate.toScalar, Miri.Memory.Scalar.fromScalarInt,
        Miri.Memory.Scalar.toTargetUsize, Miri.Memory.Scalar.toUInt,
        Miri.Memory.Scalar.toBits, Miri.Memory.Scalar.toScalarInt, Miri.Memory.Scalar.tryToScalarInt,
        Miri.Memory.ScalarInt.toBits, Miri.Memory.ScalarInt.ofUInt64, Miri.Memory.ScalarInt.size,
        show annealTargetDataLayout.pointerWidth = Miri.ABI.PointerWidth.w64 from rfl,
        hAlSrc, hAlDst, hDistBeq, Bool.false_eq_true, ↓reduceIte,
        show IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat 1)) (UInt64.ofNat 1) lmIsizeMax64 =
          some (Miri.ABI.Size.ofBytes (UInt64.ofNat 1)) by decide,
        show IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat 1)) (UInt64.ofNat 4) lmIsizeMax64 =
          some (Miri.ABI.Size.ofBytes (UInt64.ofNat 4)) by decide,
        show ((Miri.ABI.Size.ofBytes (UInt64.ofNat 1)).bytes == 0) = false from rfl,
        show ((Miri.ABI.Size.ofBytes (UInt64.ofNat 4)).bytes == 0) = false from rfl,
        show (BitVec.ofNat 128 (UInt64.ofNat 1).toNat).toNat = 1 by decide,
        show (BitVec.ofNat 128 (UInt64.ofNat 4).toNat).toNat = 4 by decide,
        show ¬ (1 > 18446744073709551615) by decide,
        show ¬ (4 > 18446744073709551615) by decide,
        hResolveSrc, hResolveDst])
  have hWidthPos : 0 < u.width := by cases u <;> decide
  have hSpec := vg_copy_cross_spec st.alloc st.tmp initAll tmpInit off 0 u.width
    (by rw [hSzA, hLenA]) (by rw [hTmpSz, hTmpLen]) hProvA hTmpProv hMask hTmpMask
    hWidthPos (by omega) (by cases u <;> decide)
  refine ⟨?cOob, ?cUninit, ?cInit⟩
  case cOob =>
    intro hOob
    have hBleF : Nat.ble (Nat.add off u.width) ga.bytes.length = false := by
      cases hb : Nat.ble (Nat.add off u.width) ga.bytes.length
      · rfl
      · have := Nat.le_of_ble_eq_true hb; simp only [Nat.add_eq] at this; omega
    have hRdUb : readRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ u.width = .ub := by
      unfold readRawPtrEndpointBytes endpointAccessCheck
      simp only [hResEp, seq_length_eq, hBleF]
    obtain ⟨e, d', hCopyErr, r', s', hEqE⟩ := hSpec.1 (Or.inl (by rw [hSzA]; exact hOob))
    subst hEqE
    refine ⟨?_, ?_⟩
    · unfold evalRawPtrLoadCall
      simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hEq0, Bool.not_false,
        hCheckAl1, hIntStep, hRdUb]
    · rw [hMiriCopyEq, hCopyErr]; rfl
  case cUninit =>
    intro hIn hF
    have hGaNone : ga.bytes = List.replicate ga.bytes.length none := hInitBytes.2 hF
    have hSliceNone : ((ga.bytes.drop off).take u.width).map optByteToAbstract =
        List.replicate u.width .uninit := by
      rw [hGaNone, List.drop_replicate, List.take_replicate, List.map_replicate]
      have hMin : min u.width (ga.bytes.length - off) = u.width := by omega
      rw [hMin]; rfl
    have hBleT : Nat.ble (Nat.add off u.width) ga.bytes.length = true := Nat.ble_eq.mpr hIn
    have hWin : Nat.ble 0 off = true := rfl
    have hRdOk : readRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ u.width =
        .ok (s.memory.borrows, List.replicate u.width .uninit) := by
      unfold readRawPtrEndpointBytes endpointAccessCheck endpointBorrowsAfterRead readRootAbstractBytes
      simp only [hResEp, seq_length_eq, hBleT, hEq0, hWin, Bool.true_and,
        show layoutPointerBytes wLayouts = 8 from rfl,
        globalAllocSlice_no_relocs ga hRel0, sliceAbstractBytes_map_opt ga.bytes off u.width hIn, hSliceNone]
    have hDecUb : decodeRawPtrLoadValue s.memory wBody.localDecls wLayouts
        { kind := simRigidTy u, layoutIdx := simLayIdx u } (List.replicate u.width .uninit) = .ub := by
      cases u <;> rfl
    obtain ⟨tmp', hCopyOk, hSz', hLen', _, hProv', hMask'⟩ :=
      hSpec.2.2.1 (by rw [hSzA]; exact hIn) rfl hTmpSz.symm hTmpMut hF
    obtain ⟨bad, hRdErr⟩ := (vg_readScalar_u8_u32_spec tmp' false u 0
      (by rw [hSz', hLen', hTmpSz, hTmpLen]) hProv' (by rw [hSz']; exact hMask') (by cases u <;> decide)).2.1
      (by rw [hSz', hTmpSz]; omega) rfl
    refine ⟨?_, { st with tmp := tmp' }, by rw [hMiriCopyEq, hCopyOk], bad, hRdErr⟩
    unfold evalRawPtrLoadCall
    simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hEq0, Bool.not_false,
      hCheckAl1, hIntStep, hRdOk, hDecUb]
  case cInit =>
    intro hIn hT
    obtain ⟨raw, hRawGa⟩ := hInitBytes.1 hT
    have hRawArr : (vgAllocRaw st.alloc).toList = raw := hRel.raw_eq_of_all_init hRawGa
    let ds : List UInt8 := (raw.drop off).take u.width
    have hDsLen : ds.length = u.width := by
      have hrl : raw.length = ga.bytes.length := by rw [hRawGa, List.length_map]
      simp [ds]; omega
    have hDsGa : (ga.bytes.drop off).take u.width = ds.map some := by
      rw [hRawGa, ← List.map_drop, ← List.map_take]
    obtain ⟨tmp', hCopyOk, hSz', hLen', _, hProv', hMask', hRaw'⟩ :=
      hSpec.2.2.2 (by rw [hSzA]; exact hIn) (by rw [hTmpSz]; omega) hTmpMut hT (Or.inr ⟨rfl, hTmpSz.symm⟩)
    rw [hRawArr] at hRaw'
    have hTmpRawEq : (vgAllocRaw tmp').toList = ds := by
      have hDrop : (vgAllocRaw st.tmp).toList.drop u.width = [] := by
        rw [List.drop_eq_nil_iff, Array.length_toList, ← vg_alloc_len_eq_raw_size, hTmpLen]
        exact Nat.le_refl _
      simpa [ds, hDrop] using hRaw'
    have hRdM := (vg_readScalar_u8_u32_spec tmp' true u 0
      (by rw [hSz', hLen', hTmpSz, hTmpLen]) hProv' (by rw [hSz']; exact hMask') (by cases u <;> decide)).2.2
      (by rw [hSz', hTmpSz]; omega) rfl
    have hExEq : ((vgAllocRaw tmp').extract 0 (0 + u.width)).toList = ds := by
      rw [Array.toList_extract, hTmpRawEq, List.extract_eq_take_drop, List.drop_zero,
        Nat.zero_add, Nat.sub_zero, List.take_of_length_le (by rw [hDsLen]; exact Nat.le_refl _)]
    rw [hExEq] at hRdM
    have hBleT : Nat.ble (Nat.add off u.width) ga.bytes.length = true := Nat.ble_eq.mpr hIn
    have hWin : Nat.ble 0 off = true := rfl
    have hRdOk : readRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ u.width =
        .ok (s.memory.borrows, ds.map (fun b => AbstractByte.init b none)) := by
      unfold readRawPtrEndpointBytes endpointAccessCheck endpointBorrowsAfterRead readRootAbstractBytes
      simp only [hResEp, seq_length_eq, hBleT, hEq0, hWin, Bool.true_and,
        show layoutPointerBytes wLayouts = 8 from rfl,
        globalAllocSlice_no_relocs ga hRel0, sliceAbstractBytes_map_opt ga.bytes off u.width hIn,
        hDsGa, List.map_map]
      rfl
    have hDecOk : decodeRawPtrLoadValue s.memory wBody.localDecls wLayouts
        { kind := simRigidTy u, layoutIdx := simLayIdx u }
        (ds.map (fun b => AbstractByte.init b none)) =
        .ok (.scalar ⟨lmLeValue ds, u.width⟩) := by
      cases u with
      | u8 =>
        match hEq : ds with
        | [b0] => exact u8_decode_roundtrip s.memory b0
        | [] | _ :: _ :: _ => simp [LMUintTy.width] at hDsLen
      | u32 =>
        match hEq : ds with
        | [b0, b1, b2, b3] => exact u32_decode_roundtrip s.memory b0 b1 b2 b3
        | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [LMUintTy.width] at hDsLen
    obtain ⟨slot, hGetSlot, hSlotNe⟩ := hDestSlot
    obtain ⟨hSetLoc, hGetLoc'⟩ := seq_set?_of_get?_some s.frame.locals destLoc slot
      (.init (.scalar ⟨lmLeValue ds, u.width⟩)) hGetSlot
    have hValLt : lmLeValue ds < 2 ^ (8 * u.width) := by rw [← hDsLen]; exact lmLeValue_lt ds
    have hValTy : validateValueForTy? wLayouts
        (placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] })
        (.scalar ⟨lmLeValue ds, u.width⟩) = true := by
      rw [hDestTy]
      cases u with
      | u8 =>
        simp only [LMUintTy.width] at hValLt
        have hlt : Nat.blt (lmLeValue ds) 256 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
        simp [validateValueForTy?, simRigidTy, simLayIdx]
      | u32 =>
        simp only [LMUintTy.width] at hValLt
        have hlt : Nat.blt (lmLeValue ds) 4294967296 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
        simp [validateValueForTy?, simRigidTy, simLayIdx]
    let s' : MachineState := {
      frame := ⟨targetBb, 0, s.frame.locals.set destLoc (.init (.scalar ⟨lmLeValue ds, u.width⟩))⟩,
      memory := { s.memory with
        borrows := invalidateConflictingBorrows s.memory.borrows destLoc .none (length s.memory.callStack) } }
    have hWrRet : writeRawPtrIntrinsicReturn s wBody.localDecls wLayouts s.frame.locals
        { local_ := destLoc, projection := [] } (.some targetBb) (.scalar ⟨lmLeValue ds, u.width⟩) =
        MirStepNode.step s' := by
      have hDeclsCons : ∃ d ds_, wBody.localDecls = d :: ds_ := ⟨_, _, rfl⟩
      rcases hDeclsCons with ⟨d, dsDecls, hDeclsEq⟩
      unfold writeRawPtrIntrinsicReturn writeIntrinsicReturnWithProtectors writeReturnDestination
      rw [hValTy, hDeclsEq]
      cases hSlot : slot with
      | dead => exact absurd hSlot hSlotNe
      | uninit => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
      | init _ => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
    let msc : Miri.Memory.ScalarInt := vgUintScalarInt u (lmLeValue ds)
    refine ⟨s', { st with tmp := tmp' }, msc, ds, hDsGa, ?_, hGetLoc', by rw [hMiriCopyEq, hCopyOk],
      hRdM, ⟨hValLt, vgUintScalarInt_size u _, vgUintScalarInt_data u _ hValLt⟩, hRel⟩
    unfold evalRawPtrLoadCall
    simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hEq0, Bool.not_false,
      hCheckAl1, hIntStep, hRdOk, hDecOk, hWrRet]

/-- **Universal Step Simulation 6 (Unaligned Store: `write_unaligned` / `unaligned_volatile_store`)**:
for EVERY `u ∈ {u8, u32}`, EVERY `isVolatile : Bool`, EVERY live initialized global `ga` of
**ARBITRARY alignment** (including `align = 1`!) placed at **ARBITRARY nonzero base address**
(including odd `0x1001`!), EVERY byte offset `off` (including odd offsets!), EVERY canonical value
`v < 2^(8*u.width)`, and a distinct stack source allocation `st.tmp` holding `lmLeBytes v u.width`
(`&raw const src`, `st.allocId ≠ st.tmpId`), `Trusted.V06.evalRawPtrStoreCall isVolatile false`
agrees with `Intrinsics.copyWith (unalignedCopyHooks ...)` (Miri's exact `core::ptr::write_unaligned`
`CopyNonOverlapping` lowering for `isVolatile = false`; for `isVolatile = true`, vendored
`Intrinsics.eval` returns `.ok false` on `unaligned_volatile_store` per `DIV-LM-VENDOR-UNMATCHED-NAMES`,
so `copyWith` serves as a Lean-chosen reference model copying `u.width` `u8` bytes at alignment `1`
with `nonoverlapping = true` from `st.tmp` into `st.alloc + off`):
1. OOB (`ga.bytes.length < off + u.width`): Trusted `.fail .ub` ∧ Miri `copyWith = .error (.undefinedBehavior "memory access out of bounds") st`;
2. In-bounds, immutable `static` (`ga.mutability = .not`): Trusted `.fail .ub` ∧ Miri `copyWith = .error (.undefinedBehavior "write to read-only allocation") st`;
3. In-bounds, mutable `static mut`: BOTH mutate `[off .. off + u.width)` identically to `lmLeBytes v u.width`
   and preserve `RelGlobalAlloc`!
(Null and provenance-free integer pointers are outside the live-allocation hypotheses and documented in `DIV-LM-VOLATILE-MMIO`.) -/
theorem sim_unaligned_store_copyWith
    (u : LMUintTy) (isVolatile : Bool)
    (s : MachineState) (ga : CapturedAllocation) (off v : Nat)
    (target : ResolvedCallTarget) (argOps : List Operand)
    (destLoc : Nat) (targetBb : BasicBlockIdx)
    (st : UnalignedCopyState) (raw : List UInt8)
    (hAllocId : ga.allocId ≠ 0)
    (hDistinct : st.allocId ≠ st.tmpId)
    (hOffFit : st.baseAddr.toNat + off + u.width < 2 ^ 64)
    (hv : v < 2 ^ (8 * u.width))
    (hNoBor : lookupBorrow s.memory.borrows ga.allocId = .none)
    (hGlob : lookupGlobalAlloc s.memory.globals ga.allocId = .some ga)
    (hBytes : ga.bytes = raw.map some)
    (hRel : RelGlobalAlloc ga st.baseAddr st.allocId st.alloc)
    (hMask : st.alloc.initializationMask = InitMask.new st.alloc.byteSize true)
    (hTmpSz : st.tmp.byteSize.bytes.toNat = u.width)
    (hTmpLen : st.tmp.len = u.width)
    (hTmpProv : st.tmp.provenanceMap = ProvenanceMap.new)
    (hTmpMask : st.tmp.initializationMask = InitMask.new st.tmp.byteSize true)
    (hTmpRaw : (vgAllocRaw st.tmp).toList = lmLeBytes v u.width)
    (hPt : resolveIntrinsicPointeeTy? target wBody.localDecls wLayouts argOps = .some (simRigidTy u))
    (hFull : resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts argOps (simRigidTy u) =
      { kind := simRigidTy u, layoutIdx := simLayIdx u })
    (hDestTy : placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] } =
      .some { kind := .tuple [], layoutIdx := 0 })
    (hDestSlot : ∃ slot, get? s.frame.locals destLoc = .some slot ∧ slot ≠ .dead)
    (hNoProt : hasProtectedWriteConflict s.memory.borrows s.memory.activeProtectors
      destLoc .none .nil 0 0 (length s.memory.callStack) = false) :
    let h := unalignedCopyHooks annealTargetDataLayout lmIsizeMax64
    let srcOp := vgPtrOp annealTargetDataLayout .u8 st.tmpId st.tmpBaseAddr
    let dstOp := vgPtrOp annealTargetDataLayout .u8 st.allocId (st.baseAddr + UInt64.ofNat off)
    let cntOp := vgUsizeOp annealTargetDataLayout (UInt64.ofNat u.width)
    let tRes := evalRawPtrStoreCall isVolatile false s target wBody.localDecls wLayouts argOps
      [.ptr ⟨ga.allocId, off⟩ 8, .scalar ⟨v, u.width⟩] s.frame.locals
      { local_ := destLoc, projection := [] } (.some targetBb)
    let mCopy := Intrinsics.copyWith h () srcOp dstOp cntOp true st
    (ga.bytes.length < off + u.width →
      tRes = MirStepNode.fail .ub ∧
      mCopy = .error (.undefinedBehavior "memory access out of bounds") st) ∧
    (off + u.width ≤ ga.bytes.length → ga.mutability = .not →
      tRes = MirStepNode.fail .ub ∧
      mCopy = .error (.undefinedBehavior "write to read-only allocation") st) ∧
    (off + u.width ≤ ga.bytes.length → ga.mutability = .mut →
      ∃ s' ga' st',
        tRes = MirStepNode.step s' ∧
        lookupGlobalAlloc s'.memory.globals ga.allocId = .some ga' ∧
        ga'.bytes = (raw.take off ++ lmLeBytes v u.width ++ raw.drop (off + u.width)).map some ∧
        mCopy = .ok () st' ∧
        RelGlobalAlloc ga' st'.baseAddr st'.allocId st'.alloc) := by
  dsimp only
  have ⟨hRel0, hPow2, hMutIff, hSzA, hLenA, h64, hBaseNz, hBaseFit, hProvA, _, _, hAidEq⟩ := hRel
  have hAidNz : Nat.beq ga.allocId 0 = false := by
    cases hb : Nat.beq ga.allocId 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hAllocId
  have hRawArr : (vgAllocRaw st.alloc).toList = raw := hRel.raw_eq_of_all_init hBytes
  have hNull : isNullThinPtr s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .some false := by
    unfold isNullThinPtr; simp [layoutPointerBytes, wLayouts, hAidNz]
  have hSized : isUnsizedRigidTy 8 (simRigidTy u) = false := by cases u <;> rfl
  have hInh : isUninhabitedTy wBody.localDecls wLayouts 8
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = false := by cases u <;> rfl
  have hElemLay : resolveRawPtrElemLayout? wBody.localDecls wLayouts (simRigidTy u)
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = .some (u.width, u.width) := by
    cases u <;> rfl
  have hIsize : Nat.ble u.width (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1) = true := by
    cases u <;> rfl
  have hEq0 : Nat.beq u.width 0 = false := by cases u <;> rfl
  have hNz : Bool.not (Nat.beq u.width 0) = true := by cases u <;> rfl
  have hIntStep : rawPtrIntAddrAccessStep? isVolatile s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .none := by
    unfold rawPtrIntAddrAccessStep? rawAccessIntAddr?
    simp [layoutPointerBytes, wLayouts, hAidNz]
  have hCheckAl1 : checkRawPtrAccessAligned s s.frame.locals wBody.localDecls wLayouts
      (.ptr ⟨ga.allocId, off⟩ 8) 1 true = .ok () := by
    unfold checkRawPtrAccessAligned; simp [layoutPointerBytes, wLayouts, hAidNz]
  have hEncTrusted : encodeRawPtrStoreValue s.memory wBody.localDecls wLayouts
      { kind := simRigidTy u, layoutIdx := simLayIdx u } u.width (.scalar ⟨v, u.width⟩) =
      .ok ((lmLeBytes v u.width).map (fun b => AbstractByte.init b none)) := by
    cases u with
    | u8 =>
      simp only [LMUintTy.width] at hv
      have hlt : Nat.blt v 256 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
      have hBB : validateBlackBoxValue s.memory wBody.localDecls wLayouts defaultCodecFuel
          { kind := .uint .u8, layoutIdx := 1 } (.scalar ⟨v, 1⟩) = .valid := by
        unfold validateBlackBoxValue; dsimp only [scalarModulus]; rw [hlt]; rfl
      have hEnc : encodeRawValueBytes s.memory wBody.localDecls wLayouts defaultCodecFuel
          (.some { kind := .uint .u8, layoutIdx := 1 }) (.scalar ⟨v, 1⟩) =
          .some [.init (UInt8.ofNat (v % 256)) none] := by
        unfold encodeRawValueBytes
        dsimp only [resolveConsistentLayout?, consistentExplicitLayout?, wLayouts,
          get?, List.getElem?_cons_succ, List.getElem?_cons_zero, encodeLeafForScalarLayout,
          encodeScalarBytes, encodeLittleEndianBytes, encodePlainLittleEndianBytes]
        change Option.some [AbstractByte.init (UInt8.ofNat v) none] = _
        rw [uint8_ofNat_mod]
      unfold encodeRawPtrStoreValue
      dsimp only [simRigidTy, simLayIdx, LMUintTy.width, lmLeBytes, List.map, rawPtrBareScalarStructLayout?]
      rw [hBB, hEnc]; rfl
    | u32 =>
      simp only [LMUintTy.width] at hv
      have hlt : Nat.blt v 4294967296 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
      have hBB : validateBlackBoxValue s.memory wBody.localDecls wLayouts defaultCodecFuel
          { kind := .uint .u32, layoutIdx := 2 } (.scalar ⟨v, 4⟩) = .valid := by
        unfold validateBlackBoxValue; dsimp only [scalarModulus]; rw [hlt]; rfl
      have hEnc : encodeRawValueBytes s.memory wBody.localDecls wLayouts defaultCodecFuel
          (.some { kind := .uint .u32, layoutIdx := 2 }) (.scalar ⟨v, 4⟩) =
          .some ((lmLeBytes v 4).map (fun b => AbstractByte.init b none)) := by
        unfold encodeRawValueBytes
        dsimp only [resolveConsistentLayout?, consistentExplicitLayout?, wLayouts,
          get?, List.getElem?_cons_succ, List.getElem?_cons_zero, encodeLeafForScalarLayout,
          encodeScalarBytes, encodeLittleEndianBytes, encodePlainLittleEndianBytes, lmLeBytes, List.map]
        change Option.some [AbstractByte.init (UInt8.ofNat v) none,
          AbstractByte.init (UInt8.ofNat (v / 256)) none,
          AbstractByte.init (UInt8.ofNat (v / 256 / 256)) none,
          AbstractByte.init (UInt8.ofNat (v / 256 / 256 / 256)) none] = _
        simp only [uint8_ofNat_mod]
      unfold encodeRawPtrStoreValue
      dsimp only [simRigidTy, simLayIdx, LMUintTy.width, rawPtrBareScalarStructLayout?]
      rw [hBB, hEnc]; rfl
  have hResEp : resolveLiveMemEndpoint s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ =
      .ok { allocKey := .global ga.allocId, allocSize := length ga.bytes, effOff := off,
            tagWindow := .some (0, length ga.bytes), borrow? := .none, globalAlloc? := .some ga,
            targetDecls := wBody.localDecls, targetLayouts := wLayouts,
            rootTy? := .none, rootSlot? := .none, rootAlign? := .some ga.align.bytes } := by
    unfold resolveLiveMemEndpoint; simp only [hNoBor, hGlob, hPow2, ProvenancePtr.tag]
  have hAddrNat : (st.baseAddr + UInt64.ofNat off).toNat = st.baseAddr.toNat + off := by
    rw [UInt64.toNat_add, vg_u64_toNat_ofNat (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  have hSubAddr : (st.baseAddr + UInt64.ofNat off) - st.baseAddr = UInt64.ofNat off := by
    apply UInt64.toNat_inj.mp
    have hLe : st.baseAddr ≤ st.baseAddr + UInt64.ofNat off := by rw [UInt64.le_iff_toNat_le, hAddrNat]; omega
    rw [UInt64.toNat_sub_of_le _ _ hLe, hAddrNat, vg_u64_toNat_ofNat (by omega)]; omega
  have hNotLtBase : ¬ (st.baseAddr + UInt64.ofNat off < st.baseAddr) := by
    rw [UInt64.lt_iff_toNat_lt, hAddrNat]; omega
  have hDistBeq : (st.allocId == st.tmpId) = false := by
    cases hb : (st.allocId == st.tmpId)
    · rfl
    · exact absurd (eq_of_beq hb) hDistinct
  have hDistBeqRev : (st.tmpId == st.allocId) = false := by
    cases hb : (st.tmpId == st.allocId)
    · rfl
    · exact absurd (eq_of_beq hb).symm hDistinct
  have hResolveSrc : ucResolveOffset st.tmpId st.tmpBaseAddr
      ⟨Miri.ABI.Size.ofBytes st.tmpBaseAddr, some (.concrete st.tmpId BorTag.one)⟩ =
      .ok (Miri.ABI.Size.ofBytes (UInt64.ofNat 0)) := by
    unfold ucResolveOffset; simp [Miri.ABI.Size.ofBytes]
  have hResolveDst : ucResolveOffset st.allocId st.baseAddr
      ⟨Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off), some (.concrete st.allocId BorTag.one)⟩ =
      .ok (Miri.ABI.Size.ofBytes (UInt64.ofNat off)) := by
    unfold ucResolveOffset; simp [Miri.ABI.Size.ofBytes, hNotLtBase, hSubAddr]
  have hMiriCopyEq :
      Intrinsics.copyWith (unalignedCopyHooks annealTargetDataLayout lmIsizeMax64) ()
        (vgPtrOp annealTargetDataLayout .u8 st.tmpId st.tmpBaseAddr)
        (vgPtrOp annealTargetDataLayout .u8 st.allocId (st.baseAddr + UInt64.ofNat off))
        (vgUsizeOp annealTargetDataLayout (UInt64.ofNat u.width)) true st =
      match Allocation.copy st.tmp
          (allocRange (Miri.ABI.Size.ofBytes (UInt64.ofNat 0)) (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)))
          (Miri.ABI.Size.ofBytes (UInt64.ofNat off)) (Miri.ABI.Size.ofBytes 8) false true st.alloc with
      | .ok () alloc' => .ok () { st with alloc := alloc' }
      | .error e _ => .error (vgAllocErrToStepError e) st := by
    unfold Intrinsics.copyWith
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.liftResult,
      Miri.Interpreter.Intrinsics.ub]
    have hAlSrc := vg_size_isAligned_u8 (Miri.ABI.Size.ofBytes st.tmpBaseAddr)
    have hAlDst := vg_size_isAligned_u8 (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off))
    cases u <;> (
      simp only [vgPtrOp, LMUintTy.ptrLayout, LMUintTy.ptrTyId,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure,
        uc_pointeeType_11, uc_layoutOf_1]
      simp only [unalignedCopyHooks, ucCheckAlign, vgUsizeOp, vgPtrSizedScalarInt,
        LMUintTy.miriLayout, LMUintTy.width, scalarLayoutData,
        translateSizeBytes, show translateAlignBytes 1 = { pow2 := 0 } by decide,
        vg_scalar_fromPointer_toPointer, vgUsizeLayout,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, 
        Except.bind, Except.pure, Except.mapError,
        show Miri.ABI.Size.fromBits Miri.ABI.PointerWidth.w64.bits = Miri.ABI.Size.ofBytes 8 from rfl,
        show ((Miri.ABI.Size.ofBytes 8).bytes == 0) = false from rfl,
        bne_self_eq_false, beq_self_eq_true, Bool.and_self, 
        Miri.Interpreter.Immediate.toScalar, Miri.Memory.Scalar.fromScalarInt,
        Miri.Memory.Scalar.toTargetUsize, Miri.Memory.Scalar.toUInt,
        Miri.Memory.Scalar.toBits, Miri.Memory.Scalar.toScalarInt, Miri.Memory.Scalar.tryToScalarInt,
        Miri.Memory.ScalarInt.toBits, Miri.Memory.ScalarInt.ofUInt64, Miri.Memory.ScalarInt.size,
        show annealTargetDataLayout.pointerWidth = Miri.ABI.PointerWidth.w64 from rfl,
        hAlSrc, hAlDst, hDistBeq, hDistBeqRev, Bool.false_eq_true, ↓reduceIte,
        show IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat 1)) (UInt64.ofNat 1) lmIsizeMax64 =
          some (Miri.ABI.Size.ofBytes (UInt64.ofNat 1)) by decide,
        show IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat 1)) (UInt64.ofNat 4) lmIsizeMax64 =
          some (Miri.ABI.Size.ofBytes (UInt64.ofNat 4)) by decide,
        show ((Miri.ABI.Size.ofBytes (UInt64.ofNat 1)).bytes == 0) = false from rfl,
        show ((Miri.ABI.Size.ofBytes (UInt64.ofNat 4)).bytes == 0) = false from rfl,
        show (BitVec.ofNat 128 (UInt64.ofNat 1).toNat).toNat = 1 by decide,
        show (BitVec.ofNat 128 (UInt64.ofNat 4).toNat).toNat = 4 by decide,
        show ¬ (1 > 18446744073709551615) by decide,
        show ¬ (4 > 18446744073709551615) by decide,
        hResolveSrc, hResolveDst])
  have hWidthPos : 0 < u.width := by cases u <;> decide
  have hEncLen : ((lmLeBytes v u.width).map (fun b => AbstractByte.init b none)).length = u.width := by
    cases u <;> rfl
  have hSpec := vg_copy_cross_spec st.tmp st.alloc true true 0 off u.width
    (by rw [hTmpSz, hTmpLen]) (by rw [hSzA, hLenA]) hTmpProv hProvA hTmpMask hMask
    hWidthPos (by cases u <;> decide) (by omega)
  refine ⟨?cOob, ?cRO, ?cOk⟩
  case cOob =>
    intro hOob
    have hBleF : Nat.ble (Nat.add off u.width) ga.bytes.length = false := by
      cases hb : Nat.ble (Nat.add off u.width) ga.bytes.length
      · rfl
      · have := Nat.le_of_ble_eq_true hb; simp only [Nat.add_eq] at this; omega
    have hWrUb : writeRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩
        ((lmLeBytes v u.width).map (fun b => AbstractByte.init b none)) = .ub := by
      unfold writeRawPtrEndpointBytes endpointAccessCheck
      simp only [hResEp, seq_length_eq, hEncLen, hBleF]
    obtain ⟨e, d', hCopyErr, r', s', hEqE⟩ := hSpec.1 (Or.inr (by rw [hSzA]; exact hOob))
    subst hEqE
    refine ⟨?_, ?_⟩
    · unfold evalRawPtrStoreCall
      simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hEq0, Bool.not_false,
        hEncTrusted, hCheckAl1, hIntStep, hWrUb]
    · rw [hMiriCopyEq, hCopyErr]; rfl
  case cRO =>
    intro hIn hRO
    have hBleT : Nat.ble (Nat.add off u.width) ga.bytes.length = true := Nat.ble_eq.mpr hIn
    have hWin : Nat.ble 0 off = true := rfl
    have hWrUb : writeRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩
        ((lmLeBytes v u.width).map (fun b => AbstractByte.init b none)) = .ub := by
      unfold writeRawPtrEndpointBytes endpointAccessCheck rawPtrEndpointWritable
      simp only [hResEp, seq_length_eq, hEncLen, hBleT, hEq0, hWin, Bool.true_and, hRO]
    obtain ⟨d', hCopyErr⟩ := hSpec.2.1 (by rw [hTmpSz]; omega) (by rw [hSzA]; exact hIn) (hRel.mut_iff.2 hRO)
    refine ⟨?_, ?_⟩
    · unfold evalRawPtrStoreCall
      simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hEq0, Bool.not_false,
        hEncTrusted, hCheckAl1, hIntStep, hWrUb]
    · rw [hMiriCopyEq, hCopyErr]; rfl
  case cOk =>
    intro hIn hMut
    obtain ⟨a', hCopyOk, hSz', hLen', hMut', hProv', hMask', hRaw'⟩ :=
      hSpec.2.2.2 (by rw [hTmpSz]; omega) (by rw [hSzA]; exact hIn) (hRel.mut_iff.1 hMut) rfl (Or.inl rfl)
    rw [hRawArr, hTmpRaw] at hRaw'
    have hTakeEq : ((lmLeBytes v u.width).drop 0).take u.width = lmLeBytes v u.width := by
      rw [List.drop_zero, List.take_of_length_le]; cases u <;> simp [LMUintTy.width, lmLeBytes]
    rw [hTakeEq] at hRaw'
    let newRaw : List UInt8 := raw.take off ++ lmLeBytes v u.width ++ raw.drop (off + u.width)
    let ga' : CapturedAllocation :=
      { allocId := ga.allocId, bytes := newRaw.map some, relocations := [], align := ga.align, mutability := ga.mutability }
    have hNewLen : ga'.bytes.length = ga.bytes.length := by
      have hrl : raw.length = ga.bytes.length := by rw [hBytes, List.length_map]
      have hll : (lmLeBytes v u.width).length = u.width := by cases u <;> rfl
      simp [ga', newRaw, hll]; omega
    have hWrAt : writeAbstractBytesAt (ga.bytes.map optByteToAbstract) off
        ((lmLeBytes v u.width).map (fun b => AbstractByte.init b none)) =
        .some (ga'.bytes.map optByteToAbstract) := by
      have hll : (lmLeBytes v u.width).length = u.width := by cases u <;> rfl
      rw [writeAbstractBytesAt_eq _ _ off (by simp [hEncLen]; exact hIn)]
      congr 1
      simp only [ga', newRaw, hBytes, List.map_append, List.map_take, List.map_drop, List.map_map, List.length_map, hll]
      rfl
    obtain ⟨gs', hUpdGs, hLuGs⟩ := updateGlobalAllocById_some_of_lookup s.memory.globals ga ga' rfl hGlob
    have hBleT : Nat.ble (Nat.add off u.width) ga.bytes.length = true := Nat.ble_eq.mpr hIn
    have hWin : Nat.ble 0 off = true := rfl
    have hCommit : writeRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩
        ((lmLeBytes v u.width).map (fun b => AbstractByte.init b none)) =
        .ok (s.frame.locals, { s.memory with globals := gs' }) := by
      unfold writeRawPtrEndpointBytes endpointAccessCheck rawPtrEndpointWritable
        endpointBorrowsAfterWrite readRootAbstractBytes commitRootAbstractBytes
      simp only [hResEp, seq_length_eq, hEncLen, hBleT, hEq0, hWin, Bool.true_and,
        show layoutPointerBytes wLayouts = 8 from rfl,
        hMut, globalAllocSlice_no_relocs ga hRel0, hWrAt, List.length_map, hNewLen, Nat.beq_refl,
        abstractBytesToGlobalOptBytes_map_opt, buildGlobalRelocsAux_map_opt]
      have hReread : globalAllocSliceToAbstractBytes ga' 0 ga.bytes.length 8 =
          .some (ga'.bytes.map optByteToAbstract) := by
        rw [← hNewLen]; exact globalAllocSlice_no_relocs ga' rfl
      have hGa'Mut : (⟨ga.allocId, ga'.bytes, [], ga.align, .mut⟩ : CapturedAllocation) = ga' := by
        dsimp only [ga']; rw [hMut]
      rw [hGa'Mut, hReread]; dsimp only; rw [abstractBytesEq_refl_opt]; dsimp only; rw [hUpdGs]
    obtain ⟨slot, hGetSlot, hSlotNe⟩ := hDestSlot
    obtain ⟨hSetLoc, _⟩ := seq_set?_of_get?_some s.frame.locals destLoc slot (.init .unit) hGetSlot
    have hValTy : validateValueForTy? wLayouts
        (placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] }) .unit = true := by
      rw [hDestTy]
    let s' : MachineState := {
      frame := ⟨targetBb, 0, s.frame.locals.set destLoc (.init .unit)⟩,
      memory := { s.memory with
        globals := gs',
        borrows := invalidateConflictingBorrows s.memory.borrows destLoc .none (length s.memory.callStack) } }
    have hWrRet : writeRawPtrIntrinsicReturn { s with memory := { s.memory with globals := gs' } }
        wBody.localDecls wLayouts s.frame.locals
        { local_ := destLoc, projection := [] } (.some targetBb) .unit = MirStepNode.step s' := by
      have hDeclsCons : ∃ d ds_, wBody.localDecls = d :: ds_ := ⟨_, _, rfl⟩
      rcases hDeclsCons with ⟨d, dsDecls, hDeclsEq⟩
      unfold writeRawPtrIntrinsicReturn writeIntrinsicReturnWithProtectors writeReturnDestination
      rw [hValTy, hDeclsEq]
      cases hSlot : slot with
      | dead => exact absurd hSlot hSlotNe
      | uninit => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
      | init _ => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
    let st' : UnalignedCopyState := { st with alloc := a' }
    have hRel' : RelGlobalAlloc ga' st'.baseAddr st'.allocId st'.alloc :=
      RelGlobalAlloc.of_raw_init rfl hPow2 (by simp [st', ga', hMut, hMut']) rfl
        (by rw [hSz', hSzA, hNewLen]) (by rw [hLen', hLenA, hNewLen]) (by rw [hNewLen]; exact h64)
        hBaseNz (by rw [hNewLen]; exact hBaseFit) hProv' (by rw [hSz']; exact hMask') hRaw' hAidEq
    refine ⟨s', ga', st', ?_, hLuGs, rfl, by rw [hMiriCopyEq, hCopyOk], hRel'⟩
    unfold evalRawPtrStoreCall
    simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hEq0, Bool.not_false,
      hEncTrusted, hCheckAl1, hIntStep, hCommit, hWrRet]

/-- Explicit per-node relation linking a Trusted `V06` `BorrowEntry` + `activeProtectors` to
an unmodified vendored `Miri.TreeBorrows.Tree.LocationState` + `isProtected : Bool`. -/
def RelBorrowNode (b : BorrowEntry) (activeProtectors : List Nat)
    (loc : Miri.TreeBorrows.Tree.LocationState) (isProt : Bool) : Prop :=
  loc.permission = annealPermToMiri b.perm ∧
  loc.accessed = true ∧
  isProt = isBorrowProtected activeProtectors b

private theorem hasProtectedTreeWriteConflict_of_mem_frozen
    (allBorrows bs : List BorrowEntry) (activeProtectors : List Nat)
    (targetLocal : Local) (writerTag : Option Nat)
    (writeProj : List ProjectionElem) (writeRangeOff writeRangeLen targetFrameDepth : Nat)
    (bProt : BorrowEntry)
    (hMem : bProt ∈ bs)
    (hDepth : bProt.targetFrameDepth = targetFrameDepth)
    (hLoc : bProt.targetLocal = targetLocal)
    (hOv : borrowEntryOverlapsWrite bProt writeProj writeRangeOff writeRangeLen = true)
    (hProt : isBorrowProtected activeProtectors bProt = true)
    (hPerm : bProt.perm = .frozen) :
    hasProtectedTreeWriteConflict allBorrows bs activeProtectors targetLocal writerTag
      writeProj writeRangeOff writeRangeLen targetFrameDepth = true := by
  induction bs with
  | nil => cases hMem
  | cons hd tl ih =>
    unfold hasProtectedTreeWriteConflict
    rcases List.mem_cons.mp hMem with rfl | hTl
    · have hConf : borrowEntryWriteConflicts bProt (resolveTreeBorrowWriterTag allBorrows bProt writerTag) = true := by
        unfold borrowEntryWriteConflicts treeBorrowWriterRelatedness
        cases resolveTreeBorrowWriterTag allBorrows bProt writerTag with
        | none => simp [hPerm, treeBorrowNodeAccess, treeBorrowPermTransition, treeBorrowTransitionIsUB]
        | some w =>
          cases hBeq : Nat.beq bProt.tag w <;>
            simp [hBeq, hPerm, treeBorrowNodeAccess, treeBorrowPermTransition, treeBorrowTransitionIsUB]
      simp only [hDepth, hLoc, Nat.beq_refl, hOv, hProt, hConf, Bool.and_self]
    · have hTl' := ih hTl
      dsimp only
      split
      · rfl
      · exact hTl'

/-- Universal `RelBorrowNode`-linked 5-arm Tree Borrows access correspondence (`Trusted V06`
`readRawPtrEndpointBytes` / `writeRawPtrEndpointBytes` ↔ unmodified vendored
`Miri.TreeBorrows.Tree.LocationState.performAccess` via `TreeBorrowsRel.nodeAccess_locationState_simulation`):
1. Disabled local read (UB): `readRawPtrEndpointBytes = .ub` ∧ Miri `performAccess .Read .LocalAccess = .Error`;
2. Frozen local write (UB): `writeRawPtrEndpointBytes = .ub` ∧ Miri `performAccess .Write .LocalAccess = .Error`;
3. Protected-frozen foreign sibling write (UB): given writer `b` (`RelBorrowNode b ... locB isProtB`, `.unique`)
   and distinct sibling `bProt` (`bProt.tag ≠ tag`, `treeBorrowWriterRelatedness ... = .foreignAccess`, `.frozen`,
   `RelBorrowNode bProt ... locProt true`), Trusted `writeRawPtrEndpointBytes = .ub`, Miri's writer node
   `locB` succeeds locally, AND Miri's protected sibling `locProt` faults at
   `annealRelatednessToMiri (treeBorrowWriterRelatedness ...)` (`= .ForeignAccess`);
4. Frozen local read (SUCCESS): Trusted `readRawPtrEndpointBytes = .ok (borrows', slice)` with
   post-state `lookupBorrow borrows' tag = .some b'` ∧ Miri `performAccess loc .Read .LocalAccess isProt = .Success loc' tr`
   preserving `RelBorrowNode b' s.memory.activeProtectors loc' isProt`;
5. Unique local write in a single-borrow unprotected table (SUCCESS): Trusted `writeRawPtrEndpointBytes = .ok (locals', mem')`
   with post-state `lookupBorrow mem'.borrows tag = .some b'` ∧ Miri `performAccess loc .Write .LocalAccess isProt = .Success loc' tr`
   preserving `RelBorrowNode b' mem'.activeProtectors loc' isProt`! -/
private theorem resolveLiveMemEndpoint_borrow_lookup
    (s : MachineState) (locals : List LocalSlot) (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (tag off : Nat) (ep : ResolvedMemEndpoint) (b : BorrowEntry)
    (hRes : resolveLiveMemEndpoint s locals bodyLocalDecls bodyLayouts ⟨tag, off⟩ = .ok ep)
    (hBor : ep.borrow? = .some (tag, b)) :
    lookupBorrow s.memory.borrows tag = .some b ∧ b.tag = tag := by
  have hLuTag : ∀ bs, lookupBorrow bs tag = .some b → b.tag = tag := by
    intro bs
    induction bs with
    | nil => intro h; cases h
    | cons e rest ih =>
      unfold lookupBorrow
      cases hEq : Nat.beq e.tag tag with
      | true =>
        intro h; injection h with hE; subst hE
        exact Nat.eq_of_beq_eq_true hEq
      | false => exact ih
  unfold resolveLiveMemEndpoint at hRes
  simp only [ProvenancePtr.tag] at hRes
  cases hLu : lookupBorrow s.memory.borrows tag with
  | none =>
    rw [hLu] at hRes; dsimp only at hRes
    cases hG : lookupGlobalAlloc s.memory.globals tag with
    | none => rw [hG] at hRes; cases hRes
    | some gAlloc =>
      rw [hG] at hRes; dsimp only at hRes
      injection hRes with hEp; subst hEp; cases hBor
  | some entry =>
    rw [hLu] at hRes; dsimp only at hRes
    cases hDead : entry.allocDead with
    | true => rw [hDead] at hRes; cases hRes
    | false =>
      rw [hDead] at hRes; dsimp only at hRes
      cases hSlot : readFrameLocalSlot locals s.memory.callStack s.memory.callerLocals entry.targetFrameDepth entry.targetLocal with
      | none => rw [hSlot] at hRes; cases hRes
      | some slot =>
        rw [hSlot] at hRes
        cases slot with
        | dead => cases hRes
        | _ =>
          dsimp only at hRes
          cases hOff : borrowPlaceByteOffset? locals s.memory.callerLocals bodyLocalDecls bodyLayouts entry s.memory.callStack with
          | none => rw [hOff] at hRes; cases hRes
          | some placeOff =>
            rw [hOff] at hRes; dsimp only at hRes
            split at hRes
            · cases hRes
            · injection hRes with hEp; subst hEp
              change some (tag, entry) = some (tag, b) at hBor
              injection hBor with hPair
              have hEB : entry = b := congrArg Prod.snd hPair
              subst hEB
              exact ⟨rfl, hLuTag _ hLu⟩

private theorem lookupBorrow_freezeTreeBorrowsOnReadAtProj_frozen
    (allBorrows borrows : List BorrowEntry) (targetLocal : Local) (readerTag : Option Nat)
    (readProj : List ProjectionElem) (readRangeOff readRangeLen : Nat) (activeProtectors : List Nat)
    (targetFrameDepth tag : Nat) (b : BorrowEntry)
    (hLu : lookupBorrow borrows tag = .some b) (hPerm : b.perm = .frozen) :
    lookupBorrow (freezeTreeBorrowsOnReadAtProj allBorrows borrows targetLocal readerTag
      readProj readRangeOff readRangeLen activeProtectors targetFrameDepth) tag = .some b := by
  have hTagEq : ∀ e : BorrowEntry,
      (updateBorrowPermOnReadAtProj allBorrows e targetLocal readerTag readProj readRangeOff readRangeLen
        activeProtectors targetFrameDepth).tag = e.tag := by
    intro e
    unfold updateBorrowPermOnReadAtProj
    split
    · rfl
    · split
      · rfl
      · dsimp only; split
        · rfl
        · exact (applyTreeBorrowTransition_fields e _).1
  have hFrozenEq : updateBorrowPermOnReadAtProj allBorrows b targetLocal readerTag readProj
      readRangeOff readRangeLen activeProtectors targetFrameDepth = b := by
    unfold updateBorrowPermOnReadAtProj
    split
    · rfl
    · split
      · rfl
      · dsimp only; split
        · rfl
        · cases b; dsimp only at hPerm; subst hPerm
          cases isBorrowProtected activeProtectors _ <;> rfl
  induction borrows with
  | nil => cases hLu
  | cons e rest ih =>
    unfold freezeTreeBorrowsOnReadAtProj lookupBorrow
    unfold lookupBorrow at hLu
    rw [hTagEq e]
    cases hEq : Nat.beq e.tag tag with
    | true =>
      simp only [hEq] at hLu
      injection hLu with hEB; subst hEB
      rw [hFrozenEq]
    | false =>
      simp only [hEq] at hLu
      exact ih hLu

private theorem commitRootAbstractBytes_preserves_borrows_and_protectors
    (mem : Memory) (locals : List LocalSlot) (ep : ResolvedMemEndpoint) (bs : List AbstractByte)
    (locals' : List LocalSlot) (mem' : Memory)
    (hC : commitRootAbstractBytes mem locals ep bs = .ok (locals', mem')) :
    mem'.borrows = mem.borrows ∧ mem'.activeProtectors = mem.activeProtectors := by
  unfold commitRootAbstractBytes at hC
  split at hC
  · cases hC
  · split at hC
    · split at hC
      · cases hC
      · dsimp only at hC
        split at hC
        · cases hC
        · split at hC
          · cases hC
          · split at hC
            · injection hC with hPair
              have hM : mem' = { mem with globals := _ } := (congrArg Prod.snd hPair).symm
              rw [hM]; exact ⟨rfl, rfl⟩
            · cases hC
    · split at hC
      · cases hC
      · split at hC
        · split at hC
          · injection hC with hPair
            have hM : mem' = { mem with callStack := _, callerLocals := _ } := (congrArg Prod.snd hPair).symm
            rw [hM]; exact ⟨rfl, rfl⟩
          · cases hC
        · split at hC
          · cases hC
          · split at hC
            · cases hC
            · split at hC
              · cases hC
              · split at hC
                · injection hC with hPair
                  have hM : mem' = { mem with callStack := _, callerLocals := _ } := (congrArg Prod.snd hPair).symm
                  rw [hM]; exact ⟨rfl, rfl⟩
                · cases hC

theorem rawPtr_tb_access_ub_correspondence
    (s : MachineState) (locals : List LocalSlot)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (tag off : Nat) (ep : ResolvedMemEndpoint) (b : BorrowEntry)
    (hRes : resolveLiveMemEndpoint s locals bodyLocalDecls bodyLayouts ⟨tag, off⟩ = .ok ep)
    (hBor : ep.borrow? = .some (tag, b)) :
    (∀ (len : Nat) (loc : Miri.TreeBorrows.Tree.LocationState) (isProt : Bool),
      endpointAccessCheck ep len = .ok () →
      RelBorrowNode b s.memory.activeProtectors loc isProt →
      b.perm = .disabled →
      readRawPtrEndpointBytes s locals bodyLocalDecls bodyLayouts ⟨tag, off⟩ len = .ub ∧
      ∃ st' err, Miri.TreeBorrows.Tree.LocationState.performAccess loc .Read .LocalAccess isProt = .Error st' err) ∧
    (∀ (newBytes : List AbstractByte) (loc : Miri.TreeBorrows.Tree.LocationState) (isProt : Bool),
      endpointAccessCheck ep (length newBytes) = .ok () →
      rawPtrEndpointWritable ep = true →
      RelBorrowNode b s.memory.activeProtectors loc isProt →
      b.perm = .frozen →
      writeRawPtrEndpointBytes s locals bodyLocalDecls bodyLayouts ⟨tag, off⟩ newBytes = .ub ∧
      ∃ st' err, Miri.TreeBorrows.Tree.LocationState.performAccess loc .Write .LocalAccess isProt = .Error st' err) ∧
    (∀ (newBytes : List AbstractByte) (b1 b2 : BorrowEntry) (rest : List BorrowEntry)
       (locB : Miri.TreeBorrows.Tree.LocationState) (isProtB : Bool)
       (bProt : BorrowEntry) (locProt : Miri.TreeBorrows.Tree.LocationState),
      endpointAccessCheck ep (length newBytes) = .ok () →
      rawPtrEndpointWritable ep = true →
      s.memory.borrows = b1 :: b2 :: rest →
      s.memory.activeProtectors ≠ [] →
      b.perm = .unique →
      RelBorrowNode b s.memory.activeProtectors locB isProtB →
      bProt ∈ s.memory.borrows →
      treeBorrowWriterRelatedness bProt
        (resolveTreeBorrowWriterTag s.memory.borrows bProt (.some tag)) = .foreignAccess →
      bProt.perm = .frozen →
      RelBorrowNode bProt s.memory.activeProtectors locProt true →
      bProt.targetFrameDepth = b.targetFrameDepth →
      bProt.targetLocal = b.targetLocal →
      borrowEntryOverlapsWrite bProt
        (normalizeAccessBorrowProj ep.targetDecls ep.targetLayouts b.targetLocal b.targetProjection)
        ep.effOff (length newBytes) = true →
      writeRawPtrEndpointBytes s locals bodyLocalDecls bodyLayouts ⟨tag, off⟩ newBytes = .ub ∧
      (∃ trB, Miri.TreeBorrows.Tree.LocationState.performAccess locB .Write .LocalAccess isProtB =
        .Success locB trB) ∧
      ∃ st' err, Miri.TreeBorrows.Tree.LocationState.performAccess locProt .Write
        (annealRelatednessToMiri (treeBorrowWriterRelatedness bProt
          (resolveTreeBorrowWriterTag s.memory.borrows bProt (.some tag)))) true = .Error st' err) ∧
    (∀ (len : Nat) (loc : Miri.TreeBorrows.Tree.LocationState) (isProt : Bool)
       (rootBytes slice : List AbstractByte),
      endpointAccessCheck ep len = .ok () →
      RelBorrowNode b s.memory.activeProtectors loc isProt →
      b.perm = .frozen →
      hasTreeReadUB s.memory.borrows s.memory.borrows s.memory.activeProtectors
        b.targetLocal (.some tag)
        (normalizeAccessBorrowProj ep.targetDecls ep.targetLayouts b.targetLocal b.targetProjection)
        ep.effOff len b.targetFrameDepth = false →
      readRootAbstractBytes s.memory ep = .some rootBytes →
      sliceAbstractBytes rootBytes ep.effOff len = .some slice →
      ∃ borrows' b' loc' tr,
        readRawPtrEndpointBytes s locals bodyLocalDecls bodyLayouts ⟨tag, off⟩ len = .ok (borrows', slice) ∧
        lookupBorrow borrows' tag = .some b' ∧
        Miri.TreeBorrows.Tree.LocationState.performAccess loc .Read .LocalAccess isProt = .Success loc' tr ∧
        RelBorrowNode b' s.memory.activeProtectors loc' isProt) ∧
    (∀ (newBytes : List AbstractByte) (loc : Miri.TreeBorrows.Tree.LocationState) (isProt : Bool)
       (rootBytes writtenBytes : List AbstractByte) (locals' : List LocalSlot) (mem' : Memory),
      endpointAccessCheck ep (length newBytes) = .ok () →
      rawPtrEndpointWritable ep = true →
      RelBorrowNode b s.memory.activeProtectors loc isProt →
      b.perm = .unique →
      s.memory.borrows = [b] →
      s.memory.activeProtectors = [] →
      let borrows₁ := invalidateConflictingBorrowsAtProj [b] b.targetLocal (.some tag)
        (normalizeAccessBorrowProj ep.targetDecls ep.targetLayouts b.targetLocal b.targetProjection)
        ep.effOff (length newBytes) b.targetFrameDepth
      readRootAbstractBytes { s.memory with borrows := borrows₁ } ep = .some rootBytes →
      writeAbstractBytesAt rootBytes ep.effOff newBytes = .some writtenBytes →
      commitRootAbstractBytes { s.memory with borrows := borrows₁ } locals ep writtenBytes =
        .ok (locals', mem') →
      writeRawPtrEndpointBytes s locals bodyLocalDecls bodyLayouts ⟨tag, off⟩ newBytes =
        .ok (locals', mem') ∧
      ∃ b' loc' tr,
        lookupBorrow mem'.borrows tag = .some b' ∧
        Miri.TreeBorrows.Tree.LocationState.performAccess loc .Write .LocalAccess isProt = .Success loc' tr ∧
        RelBorrowNode b' mem'.activeProtectors loc' isProt) := by
  obtain ⟨hLuPre, hTagEq⟩ := resolveLiveMemEndpoint_borrow_lookup s locals bodyLocalDecls bodyLayouts tag off ep b hRes hBor
  refine ⟨?cDis, ?cFrz, ?cProt, ?cFrzRdOk, ?cUniqWrOk⟩
  · intro len loc isProt hChk hRelB hPerm
    rcases loc with ⟨p, acc, sifa⟩
    obtain ⟨hP, hAcc, _⟩ := hRelB
    dsimp only at hP hAcc; subst hAcc; rw [hPerm] at hP; subst hP
    refine ⟨?_, nodeAccess_locationState_simulation .read .localAccess .disabled isProt sifa (fun h => by cases h)⟩
    unfold readRawPtrEndpointBytes endpointBorrowsAfterRead borrowsAfterReadAccess
    simp only [hRes, hChk, hBor, hPerm]
  · intro newBytes loc isProt hChk hWr hRelB hPerm
    rcases loc with ⟨p, acc, sifa⟩
    obtain ⟨hP, hAcc, _⟩ := hRelB
    dsimp only at hP hAcc; subst hAcc; rw [hPerm] at hP; subst hP
    refine ⟨?_, nodeAccess_locationState_simulation .write .localAccess .frozen isProt sifa (fun h => by cases h)⟩
    unfold writeRawPtrEndpointBytes endpointBorrowsAfterWrite borrowsAfterWriteAccess
    simp only [hRes, hChk, hWr, hBor, hPerm]
  · intro newBytes b1 b2 rest locB isProtB bProt locProt hChk hWr hBsEq hApNe hPermB hRelB hMem hRelKind hPerm hRelP hDepth hLoc hOv
    rcases locB with ⟨pB, accB, sifaB⟩
    obtain ⟨hPB, hAccB, _⟩ := hRelB
    dsimp only at hPB hAccB; subst hAccB; rw [hPermB] at hPB; subst hPB
    rcases locProt with ⟨p, acc, sifa⟩
    obtain ⟨hP, hAcc, hProtEq⟩ := hRelP
    dsimp only at hP hAcc; subst hAcc; rw [hPerm] at hP; subst hP
    have hProtTrue : isBorrowProtected s.memory.activeProtectors bProt = true := hProtEq.symm
    have hMiriB := nodeAccess_locationState_simulation .write .localAccess .unique isProtB sifaB (fun h => by cases h)
    have hMiriP := nodeAccess_locationState_simulation .write .foreignAccess .frozen true sifa (fun _ h => by cases h)
    refine ⟨?_, hMiriB, by rw [hRelKind]; exact hMiriP⟩
    have hConf : hasProtectedTreeWriteConflict s.memory.borrows s.memory.borrows
        s.memory.activeProtectors b.targetLocal (.some tag)
        (normalizeAccessBorrowProj ep.targetDecls ep.targetLayouts b.targetLocal b.targetProjection)
        ep.effOff (length newBytes) b.targetFrameDepth = true :=
      hasProtectedTreeWriteConflict_of_mem_frozen s.memory.borrows s.memory.borrows
        s.memory.activeProtectors b.targetLocal (.some tag)
        (normalizeAccessBorrowProj ep.targetDecls ep.targetLayouts b.targetLocal b.targetProjection)
        ep.effOff (length newBytes) b.targetFrameDepth bProt hMem hDepth hLoc hOv hProtTrue hPerm
    have hBorNone : endpointBorrowsAfterWrite s.memory ep (length newBytes) = .none := by
      unfold endpointBorrowsAfterWrite borrowsAfterWriteAccess
      rw [hBor]
      dsimp only
      split
      · rfl
      · split
        · rfl
        · cases hAp : s.memory.activeProtectors with
          | nil => exact absurd hAp hApNe
          | cons apHead apTail =>
            rw [hBsEq] at hConf ⊢
            rw [hAp] at hConf
            simp only [hConf]
    unfold writeRawPtrEndpointBytes
    simp only [hRes, hChk, hWr, hBorNone]
  · intro len loc isProt rootBytes slice hChk hRelB hPerm hNoUb hRoot hSlice
    rcases loc with ⟨p, acc, sifa⟩
    obtain ⟨hP, hAcc, hProtEq⟩ := hRelB
    dsimp only at hP hAcc; subst hAcc; rw [hPerm] at hP; subst hP
    obtain ⟨tr, hMiri⟩ := nodeAccess_locationState_simulation .read .localAccess .frozen isProt sifa (fun h => by cases h)
    have hLuPost := lookupBorrow_freezeTreeBorrowsOnReadAtProj_frozen s.memory.borrows s.memory.borrows
      b.targetLocal (.some tag)
      (normalizeAccessBorrowProj ep.targetDecls ep.targetLayouts b.targetLocal b.targetProjection)
      ep.effOff len s.memory.activeProtectors b.targetFrameDepth tag b hLuPre hPerm
    refine ⟨_, b, ⟨.Frozen, true, sifa⟩, tr, ?_, hLuPost, hMiri, ⟨by rw [hPerm]; rfl, rfl, hProtEq⟩⟩
    unfold readRawPtrEndpointBytes endpointBorrowsAfterRead borrowsAfterReadAccess
    simp only [hRes, hChk, hBor, hPerm, hNoUb, hRoot, hSlice]
  · intro newBytes loc isProt rootBytes writtenBytes locals' mem' hChk hWr hRelB hPerm hBs1 hAp0 borrows₁ hRoot hWrAt hCommit
    rcases loc with ⟨p, acc, sifa⟩
    obtain ⟨hP, hAcc, hProtEq⟩ := hRelB
    dsimp only at hP hAcc; subst hAcc; rw [hPerm] at hP; subst hP
    obtain ⟨tr, hMiri⟩ := nodeAccess_locationState_simulation .write .localAccess .unique isProt sifa (fun h => by cases h)
    have hBorOk : endpointBorrowsAfterWrite s.memory ep (length newBytes) = .some borrows₁ := by
      unfold endpointBorrowsAfterWrite borrowsAfterWriteAccess
      simp only [hBor, hPerm, hBs1, hAp0]
      rfl
    have hUpdB : updateBorrowPermAtProj b b.targetLocal (.some tag)
        (normalizeAccessBorrowProj ep.targetDecls ep.targetLayouts b.targetLocal b.targetProjection)
        ep.effOff (length newBytes) b.targetFrameDepth = b := by
      unfold updateBorrowPermAtProj
      split
      · rfl
      · have hRelLoc : treeBorrowWriterRelatedness b (.some tag) = .localAccess := by
          unfold treeBorrowWriterRelatedness
          simp only [hTagEq, Nat.beq_refl]
        rw [hRelLoc]
        cases b; dsimp only at hPerm; subst hPerm; rfl
    have hBor1Eq : borrows₁ = [b] := by
      dsimp only [borrows₁]
      unfold invalidateConflictingBorrowsAtProj
      rw [hUpdB]; rfl
    obtain ⟨hMemB, hMemP⟩ := commitRootAbstractBytes_preserves_borrows_and_protectors
      { s.memory with borrows := borrows₁ } locals ep writtenBytes locals' mem' hCommit
    have hLuPost : lookupBorrow mem'.borrows tag = .some b := by
      rw [hMemB, hBor1Eq]
      unfold lookupBorrow
      simp only [hTagEq, Nat.beq_refl]
    refine ⟨?_, b, ⟨.Unique, true, sifa⟩, tr, hLuPost, hMiri, ⟨by rw [hPerm]; rfl, rfl, by rw [hMemP]; exact hProtEq⟩⟩
    unfold writeRawPtrEndpointBytes
    simp only [hRes, hChk, hWr, hBorOk, hRoot, hWrAt, hCommit]

/-! ### 1.3 End-to-End `RelGlobalAlloc`-Linked 2-Way Witnesses (`Trusted V06 evalTerminator` ↔ Unmodified `Miri`) -/

private def wAid100 : Miri.Memory.AllocId := ⟨100, by decide⟩
private def wAid101 : Miri.Memory.AllocId := ⟨101, by decide⟩
private def wAid102 : Miri.Memory.AllocId := ⟨102, by decide⟩
private def wAid109 : Miri.Memory.AllocId := ⟨109, by decide⟩

private def wGa100 : CapturedAllocation :=
  { allocId := 100, bytes := [some 0, some 0, some 0, some 0], relocations := [], align := ⟨4⟩, mutability := .mut }
private def wGa101 : CapturedAllocation :=
  { allocId := 101, bytes := [some 1, some 0, some 0, some 0], relocations := [], align := ⟨4⟩, mutability := .not }
private def wGa102 : CapturedAllocation :=
  { allocId := 102, bytes := [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8],
    relocations := [], align := ⟨4⟩, mutability := .mut }
private def wGa109 : CapturedAllocation :=
  { allocId := 109, bytes := [some 0x42, none, none, none], relocations := [], align := ⟨4⟩, mutability := .mut }

private theorem rel_wGa100 :
    ∃ a0 : Allocation AnnealProv Unit,
      Allocation.fromBytes #[0, 0, 0, 0] lmAlign4 .Mut = .ok a0 ∧
      a0.initializationMask = InitMask.new a0.byteSize true ∧
      RelGlobalAlloc wGa100 0x1000 wAid100 a0 := by
  refine ⟨?a0, ?h0, ?hm, ?hrel⟩
  case h0 => rfl
  case hm => rfl
  case hrel =>
    exact RelGlobalAlloc.of_raw_init (raw := [0, 0, 0, 0]) rfl rfl (by simp [wGa100]) rfl
      rfl rfl (by decide) (by decide) (by decide) rfl rfl rfl rfl

private theorem rel_wGa101 :
    ∃ aRO : Allocation AnnealProv Unit,
      Allocation.fromBytes #[1, 0, 0, 0] lmAlign4 .Not = .ok aRO ∧
      aRO.initializationMask = InitMask.new aRO.byteSize true ∧
      RelGlobalAlloc wGa101 0x1000 wAid101 aRO := by
  refine ⟨?a0, ?h0, ?hm, ?hrel⟩
  case h0 => rfl
  case hm => rfl
  case hrel =>
    exact RelGlobalAlloc.of_raw_init (raw := [1, 0, 0, 0]) rfl rfl (by simp [wGa101]) rfl
      rfl rfl (by decide) (by decide) (by decide) rfl rfl rfl rfl

private theorem rel_wGa102 :
    ∃ a0 : Allocation AnnealProv Unit,
      Allocation.fromBytes #[1, 2, 3, 4, 5, 6, 7, 8] lmAlign4 .Mut = .ok a0 ∧
      a0.initializationMask = InitMask.new a0.byteSize true ∧
      RelGlobalAlloc wGa102 0x1000 wAid102 a0 := by
  refine ⟨?a0, ?h0, ?hm, ?hrel⟩
  case h0 => rfl
  case hm => rfl
  case hrel =>
    exact RelGlobalAlloc.of_raw_init (raw := [1, 2, 3, 4, 5, 6, 7, 8]) rfl rfl (by simp [wGa102]) rfl
      rfl rfl (by decide) (by decide) (by decide) rfl rfl rfl rfl

/-- End-to-end unaligned `u32` store & load at odd offset `1` in `wBody` global `102` (`[1..8]`)
and on an align-1 global `gA1` at odd base `0x1001`, odd offset `1`:
instantiates `sim_unaligned_store_copyWith`, `sim_unaligned_load_copyWith`, and
`evalUnlinkedPtrAccessCall?_dispatch`, linking Trusted `evalTerminator` (`core::ptr::{write,read}_unaligned`,
plus Lean-modeled `unaligned_volatile_{store,load}` per `DIV-LM-VENDOR-UNMATCHED-NAMES`) with
unmodified vendored Miri `Intrinsics.copyWith (unalignedCopyHooks ...)` + `tmp.readScalar`, and
proving `RelGlobalAlloc` on pre-state and post-state! -/
theorem w_unaligned_load_store_u32 :
    let hUc := unalignedCopyHooks annealTargetDataLayout lmIsizeMax64
    let tmpId : Miri.Memory.AllocId := ⟨200, by decide⟩
    let aid120 : Miri.Memory.AllocId := ⟨120, by decide⟩
    let gA1 : CapturedAllocation :=
      { allocId := 120, bytes := [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8],
        relocations := [], align := ⟨1⟩, mutability := .mut }
    let sA1 : MachineState := { wState with memory := { wState.memory with globals := wState.memory.globals ++ [gA1] } }
    ∃ (a0 tmpSt tmpLd aA1 : Allocation AnnealProv Unit)
      (s1 s2 s1v s2v sA1' : MachineState) (ga1 : CapturedAllocation)
      (st1 st2 stA1 : UnalignedCopyState) (msc mscA1 : Miri.Memory.ScalarInt),
      Allocation.fromBytes #[1, 2, 3, 4, 5, 6, 7, 8] lmAlign4 .Mut = .ok a0 ∧
      Allocation.fromBytes #[0x44, 0x33, 0x22, 0x11] lmAlign1 .Mut = .ok tmpSt ∧
      Allocation.fromBytes #[0, 0, 0, 0] lmAlign1 .Mut = .ok tmpLd ∧
      Allocation.fromBytes #[1, 2, 3, 4, 5, 6, 7, 8] lmAlign1 .Mut = .ok aA1 ∧
      lookupGlobalAlloc wState.memory.globals 102 = .some wGa102 ∧
      RelGlobalAlloc wGa102 0x1000 wAid102 a0 ∧
      RelGlobalAlloc gA1 0x1001 aid120 aA1 ∧
      evalTerminator wState
        (callTerm "core::ptr::write_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      lookupGlobalAlloc s1.memory.globals 102 = .some ga1 ∧
      Intrinsics.copyWith hUc ()
        (vgPtrOp annealTargetDataLayout .u8 tmpId 0x2000)
        (vgPtrOp annealTargetDataLayout .u8 wAid102 (0x1000 + UInt64.ofNat 1))
        (vgUsizeOp annealTargetDataLayout 4) true ⟨a0, wAid102, 0x1000, tmpSt, tmpId, 0x2000⟩ = .ok () st1 ∧
      RelGlobalAlloc ga1 st1.baseAddr st1.allocId st1.alloc ∧
      evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x11223344, 4⟩)) ∧
      Intrinsics.copyWith hUc ()
        (vgPtrOp annealTargetDataLayout .u8 wAid102 (0x1000 + UInt64.ofNat 1))
        (vgPtrOp annealTargetDataLayout .u8 tmpId 0x2000)
        (vgUsizeOp annealTargetDataLayout 4) true ⟨st1.alloc, wAid102, 0x1000, tmpLd, tmpId, 0x2000⟩ = .ok () st2 ∧
      st2.tmp.readScalar annealTargetDataLayout (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 4)) false =
        .ok (Scalar.fromScalarInt msc) ∧
      LMUintScalarRel 0x11223344 4 msc ∧
      evalTerminator wState
        (callTerm "core::intrinsics::unaligned_volatile_store" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1v ∧
      evalTerminator s1v
        (callTerm "core::intrinsics::unaligned_volatile_load" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2v ∧
      get? s2v.frame.locals 0 = .some (.init (.scalar ⟨0x11223344, 4⟩)) ∧
      -- Align-1 global at odd base 0x1001, odd offset 1 via sim_unaligned_load_copyWith!
      evalTerminator sA1
        (callTerm "core::ptr::read_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨120, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step sA1' ∧
      get? sA1'.frame.locals 0 = .some (.init (.scalar ⟨0x05040302, 4⟩)) ∧
      Intrinsics.copyWith hUc ()
        (vgPtrOp annealTargetDataLayout .u8 aid120 (0x1001 + UInt64.ofNat 1))
        (vgPtrOp annealTargetDataLayout .u8 tmpId 0x2000)
        (vgUsizeOp annealTargetDataLayout 4) true ⟨aA1, aid120, 0x1001, tmpLd, tmpId, 0x2000⟩ = .ok () stA1 ∧
      stA1.tmp.readScalar annealTargetDataLayout (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 4)) false =
        .ok (Scalar.fromScalarInt mscA1) ∧
      LMUintScalarRel 0x05040302 4 mscA1 := by
  dsimp only
  let tmpId : Miri.Memory.AllocId := ⟨200, by decide⟩
  let aid120 : Miri.Memory.AllocId := ⟨120, by decide⟩
  let gA1 : CapturedAllocation :=
    { allocId := 120, bytes := [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8],
      relocations := [], align := ⟨1⟩, mutability := .mut }
  let sA1 : MachineState := { wState with memory := { wState.memory with globals := wState.memory.globals ++ [gA1] } }
  obtain ⟨a0, hFrom, hMask0, hRel0⟩ := rel_wGa102
  have hTmpStC : ∃ tmpSt : Allocation AnnealProv Unit,
      Allocation.fromBytes #[0x44, 0x33, 0x22, 0x11] lmAlign1 .Mut = .ok tmpSt ∧
      tmpSt.byteSize.bytes.toNat = 4 ∧ tmpSt.len = 4 ∧ tmpSt.provenanceMap = ProvenanceMap.new ∧
      tmpSt.initializationMask = InitMask.new tmpSt.byteSize true ∧
      (vgAllocRaw tmpSt).toList = lmLeBytes 0x11223344 4 :=
    ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨tmpSt, hTmpSt, hTmpStSz, hTmpStLen, hTmpStProv, hTmpStMask, hTmpStRaw⟩ := hTmpStC
  have hTmpLdC : ∃ tmpLd : Allocation AnnealProv Unit,
      Allocation.fromBytes #[0, 0, 0, 0] lmAlign1 .Mut = .ok tmpLd ∧
      tmpLd.byteSize.bytes.toNat = 4 ∧ tmpLd.len = 4 ∧ tmpLd.mutability = .Mut ∧
      tmpLd.provenanceMap = ProvenanceMap.new ∧
      tmpLd.initializationMask = InitMask.new tmpLd.byteSize true :=
    ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨tmpLd, hTmpLd, hTmpLdSz, hTmpLdLen, hTmpLdMut, hTmpLdProv, hTmpLdMask⟩ := hTmpLdC
  have hA1C : ∃ aA1 : Allocation AnnealProv Unit,
      Allocation.fromBytes #[1, 2, 3, 4, 5, 6, 7, 8] lmAlign1 .Mut = .ok aA1 ∧
      aA1.initializationMask = InitMask.new aA1.byteSize true ∧
      RelGlobalAlloc gA1 0x1001 aid120 aA1 :=
    ⟨_, rfl, rfl,
      RelGlobalAlloc.of_raw_init (raw := [1, 2, 3, 4, 5, 6, 7, 8]) rfl rfl (by simp [gA1]) rfl
        rfl rfl (by decide) (by decide) (by decide) rfl rfl rfl rfl⟩
  obtain ⟨aA1, hA1From, hA1Mask, hRelA1⟩ := hA1C
  let st0 : UnalignedCopyState := ⟨a0, wAid102, 0x1000, tmpSt, tmpId, 0x2000⟩
  have hSimSt := (sim_unaligned_store_copyWith .u32 false wState wGa102 1 0x11223344
    { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u32] }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
    1 1 st0 [1, 2, 3, 4, 5, 6, 7, 8]
    (by decide) (by dsimp only [st0]; decide) (by dsimp only [st0]; decide) (by decide)
    rfl rfl rfl hRel0 hMask0 hTmpStSz hTmpStLen hTmpStProv hTmpStMask hTmpStRaw
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.2 (by decide) rfl
  obtain ⟨s1, ga1, st1, hStT, hLu1, hGa1B, hStM, hRel1⟩ := hSimSt
  have hDispSt := (evalUnlinkedPtrAccessCall?_dispatch wState
    { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u32] }
    wBody.localDecls wLayouts
    [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
    [.ptr ⟨102, 1⟩ 8, .scalar ⟨0x11223344, 4⟩] wState.frame.locals { local_ := 1, projection := [] } (.some 1)).2.1 rfl
  have hTerm1 : evalTerminator wState
      (callTerm "core::ptr::write_unaligned" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.step s1 := by
    have hEq : evalTerminator wState
        (callTerm "core::ptr::write_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) =
      match evalUnlinkedPtrAccessCall? wState
        { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u32] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
        [.ptr ⟨102, 1⟩ 8, .scalar ⟨0x11223344, 4⟩] wState.frame.locals { local_ := 1, projection := [] } (.some 1) with
      | .some node => node
      | .none => MirStepNode.unsupported := rfl
    rw [hEq, hDispSt]; exact hStT
  have hSt1Info : st1.baseAddr = 0x1000 ∧ st1.allocId = wAid102 ∧
      st1.alloc.initializationMask = InitMask.new st1.alloc.byteSize true := by
    obtain ⟨a', hCopyOk, hSz', _, _, _, hM', _⟩ :=
      (vg_copy_cross_spec tmpSt a0 true true 0 1 4 (by rw [hTmpStSz, hTmpStLen])
        (by rw [hRel0.2.2.2.1, hRel0.2.2.2.2.1]) hTmpStProv hRel0.2.2.2.2.2.2.2.2.1 hTmpStMask hMask0
        (by decide) (by decide) (by decide)).2.2.2 (by rw [hTmpStSz]; decide) (by rw [hRel0.2.2.2.1]; decide)
        (hRel0.mut_iff.1 rfl) rfl (Or.inl rfl)
    have hEval : Intrinsics.copyWith (unalignedCopyHooks annealTargetDataLayout lmIsizeMax64) ()
        (vgPtrOp annealTargetDataLayout .u8 tmpId 0x2000)
        (vgPtrOp annealTargetDataLayout .u8 wAid102 (0x1000 + UInt64.ofNat 1))
        (vgUsizeOp annealTargetDataLayout 4) true st0 = .ok () { st0 with alloc := a' } := by
      unfold Intrinsics.copyWith
      delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.liftResult,
        Miri.Interpreter.Intrinsics.ub]
      simp only [vgPtrOp, LMUintTy.ptrLayout, LMUintTy.ptrTyId,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure,
        uc_pointeeType_11, uc_layoutOf_1]
      simp only [unalignedCopyHooks, ucCheckAlign, vgUsizeOp, vgPtrSizedScalarInt, ucResolveOffset,
        LMUintTy.miriLayout, scalarLayoutData,
        translateSizeBytes, show translateAlignBytes 1 = { pow2 := 0 } by decide,
        vg_scalar_fromPointer_toPointer, vgUsizeLayout,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, 
        Except.bind, Except.pure, Except.mapError,
        Miri.Interpreter.Immediate.toScalar, Miri.Memory.Scalar.fromScalarInt,
        Miri.Memory.Scalar.toTargetUsize, Miri.Memory.Scalar.toUInt,
        Miri.Memory.Scalar.toBits, Miri.Memory.Scalar.toScalarInt, Miri.Memory.Scalar.tryToScalarInt,
        Miri.Memory.ScalarInt.toBits, Miri.Memory.ScalarInt.ofUInt64, Miri.Memory.ScalarInt.size,
        show annealTargetDataLayout.pointerWidth = Miri.ABI.PointerWidth.w64 from rfl, st0,
        show Miri.ABI.Size.fromBits Miri.ABI.PointerWidth.w64.bits = Miri.ABI.Size.ofBytes 8 from rfl,
        show ((Miri.ABI.Size.ofBytes 8).bytes == 0) = false from rfl,
        show ((Miri.ABI.Size.ofBytes (UInt64.ofNat 4)).bytes == 0) = false from rfl,
        show Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes 0x2000) ⟨0⟩ = .ok true by decide,
        show Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (0x1000 + UInt64.ofNat 1)) ⟨0⟩ = .ok true by decide,
        show IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat 1)) (UInt64.ofNat 4) lmIsizeMax64 =
          some (Miri.ABI.Size.ofBytes (UInt64.ofNat 4)) by decide,
        show (BitVec.ofNat 128 (UInt64.toNat 4)).toNat = 4 by decide,
        show ¬ (4 > 18446744073709551615) by decide,
        show (Miri.ABI.Size.ofBytes 0x2000).bytes = 0x2000 from rfl,
        show (Miri.ABI.Size.ofBytes (0x1000 + UInt64.ofNat 1)).bytes = 0x1000 + UInt64.ofNat 1 from rfl,
        show ((0x1000 + UInt64.ofNat 1 : UInt64) < 0x1000) ↔ False by decide,
        show (0x1000 + UInt64.ofNat 1 : UInt64) - 0x1000 = UInt64.ofNat 1 by decide,
        show ((0x2000 : UInt64) < 0x2000) ↔ False by decide,
        show (0x2000 : UInt64) - 0x2000 = UInt64.ofNat 0 by decide,
        show (wAid102 == tmpId) = false by decide,
        show (tmpId == wAid102) = false by decide,
        bne_self_eq_false, beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte, hCopyOk]
    have hInj := hStM.symm.trans hEval
    injection hInj with _ hSt1Eq
    rw [hSt1Eq]; dsimp only [st0]; exact ⟨rfl, rfl, by rw [hSz']; exact hM'⟩
  have hS1C : ∃ s1' ga1',
      evalTerminator wState
        (callTerm "core::ptr::write_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1' ∧
      lookupGlobalAlloc s1'.memory.globals 102 = .some ga1' ∧
      lookupBorrow s1'.memory.borrows 102 = .none ∧
      get? s1'.frame.locals 0 = .some .uninit ∧
      hasProtectedWriteConflict s1'.memory.borrows s1'.memory.activeProtectors 0 .none .nil 0 0
        (length s1'.memory.callStack) = false ∧
      ga1'.allocId = 102 ∧
      evalTerminator s1'
        (callTerm "core::ptr::read_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) =
      evalRawPtrLoadCall false false s1'
        { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u32] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
        [.ptr ⟨102, 1⟩ 8] s1'.frame.locals { local_ := 0, projection := [] } (.some 2) ∧
      evalTerminator wState
        (callTerm "core::intrinsics::unaligned_volatile_store" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1' ∧
      evalTerminator s1'
        (callTerm "core::intrinsics::unaligned_volatile_load" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) =
      evalRawPtrLoadCall true false s1'
        { defPath := "core::intrinsics::unaligned_volatile_load", typeArgs := [.uint .u32] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
        [.ptr ⟨102, 1⟩ 8] s1'.frame.locals { local_ := 0, projection := [] } (.some 2) :=
    ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s1', ga1', hE', hLu', hB1, hL01, hP1, hId1, hT2Eq, hV1Eq, hV2Eq⟩ := hS1C
  have hEqS1 := hTerm1.symm.trans hE'
  injection hEqS1 with hEq1; injection hEq1 with hEq2; subst hEq2
  have hLu1' : lookupGlobalAlloc s1.memory.globals 102 = .some ga1 := hLu1
  rw [hLu1'] at hLu'; injection hLu' with hG; subst hG
  let stLd0 : UnalignedCopyState := ⟨st1.alloc, wAid102, 0x1000, tmpLd, tmpId, 0x2000⟩
  have hRelLd0 : RelGlobalAlloc ga1 stLd0.baseAddr stLd0.allocId stLd0.alloc := by
    simpa [stLd0, hSt1Info.1, hSt1Info.2.1] using hRel1
  have hSimLd := (sim_unaligned_load_copyWith .u32 false s1 ga1 1
    { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u32] }
    [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
    0 2 stLd0 true true
    (by rw [hId1]; decide) (by dsimp only [stLd0]; decide) (by dsimp only [stLd0]; decide)
    (by rw [hId1]; exact hB1) (by rw [hId1]; exact hLu1) hRelLd0 hSt1Info.2.2
    ⟨fun _ => ⟨_, hGa1B⟩, fun h => by cases h⟩ hTmpLdSz hTmpLdLen hTmpLdMut hTmpLdProv hTmpLdMask
    rfl rfl rfl ⟨.uninit, hL01, fun h => by cases h⟩ hP1).2.2 (by rw [hGa1B]; decide) rfl
  obtain ⟨s2, st2, msc, ds, hDs, hLdT, hLoc2, hLdM, hRd2, hSc2, _⟩ := hSimLd
  have hDsEq : ds = [0x44, 0x33, 0x22, 0x11] := by
    rw [hGa1B] at hDs
    have hL : ds.map some = [some (0x44 : UInt8), some 0x33, some 0x22, some 0x11] := by
      rw [← hDs]; decide
    rcases ds with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hL
    rcases hL with ⟨rfl, rfl, rfl, rfl⟩; rfl
  have hValEq : lmLeValue ds = 0x11223344 := by rw [hDsEq]; rfl
  rw [hValEq] at hLoc2 hSc2
  have hTerm2 : evalTerminator s1
      (callTerm "core::ptr::read_unaligned" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
        { local_ := 0, projection := [] } (.some 2))
      (.some wBody) = MirStepNode.step s2 := by
    rw [hT2Eq]; simpa [hId1] using hLdT
  -- unaligned_volatile_{store,load} via sim_unaligned_{store,load}_copyWith (isVolatile = true)
  have hSimLdV := (sim_unaligned_load_copyWith .u32 true s1 ga1 1
    { defPath := "core::intrinsics::unaligned_volatile_load", typeArgs := [.uint .u32] }
    [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
    0 2 stLd0 true true
    (by rw [hId1]; decide) (by dsimp only [stLd0]; decide) (by dsimp only [stLd0]; decide)
    (by rw [hId1]; exact hB1) (by rw [hId1]; exact hLu1) hRelLd0 hSt1Info.2.2
    ⟨fun _ => ⟨_, hGa1B⟩, fun h => by cases h⟩ hTmpLdSz hTmpLdLen hTmpLdMut hTmpLdProv hTmpLdMask
    rfl rfl rfl ⟨.uninit, hL01, fun h => by cases h⟩ hP1).2.2 (by rw [hGa1B]; decide) rfl
  obtain ⟨s2v, _, _, dsV, hDsV, hLdTV, hLoc2V, _, _, _, _⟩ := hSimLdV
  have hDsVEq : dsV = [0x44, 0x33, 0x22, 0x11] := by
    rw [hGa1B] at hDsV
    have hL : dsV.map some = [some (0x44 : UInt8), some 0x33, some 0x22, some 0x11] := by
      rw [← hDsV]; decide
    rcases dsV with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hL
    rcases hL with ⟨rfl, rfl, rfl, rfl⟩; rfl
  have hValVEq : lmLeValue dsV = 0x11223344 := by rw [hDsVEq]; rfl
  rw [hValVEq] at hLoc2V
  have hTermV2 : evalTerminator s1
      (callTerm "core::intrinsics::unaligned_volatile_load" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
        { local_ := 0, projection := [] } (.some 2))
      (.some wBody) = MirStepNode.step s2v := by
    rw [hV2Eq]; simpa [hId1] using hLdTV
  -- Align-1 global gA1 at odd base 0x1001, odd offset 1
  let stA1_0 : UnalignedCopyState := ⟨aA1, aid120, 0x1001, tmpLd, tmpId, 0x2000⟩
  have hSimA1 := (sim_unaligned_load_copyWith .u32 false sA1 gA1 1
    { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u32] }
    [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨120, 1⟩ 8) }]
    0 2 stA1_0 true true
    (by decide) (by dsimp only [stA1_0]; decide) (by dsimp only [stA1_0]; decide)
    rfl rfl hRelA1 hA1Mask ⟨fun _ => ⟨[1, 2, 3, 4, 5, 6, 7, 8], rfl⟩, fun h => by cases h⟩
    hTmpLdSz hTmpLdLen hTmpLdMut hTmpLdProv hTmpLdMask
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.2 (by decide) rfl
  obtain ⟨sA1', stA1, mscA1, dsA1, hDsA1, hA1T, hLocA1, hA1M, hRdA1, hScA1, _⟩ := hSimA1
  have hDsA1Eq : dsA1 = [2, 3, 4, 5] := by
    have hL : dsA1.map some = [some (2 : UInt8), some 3, some 4, some 5] := by
      rw [← hDsA1]; decide
    rcases dsA1 with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hL
    rcases hL with ⟨rfl, rfl, rfl, rfl⟩; rfl
  have hValA1 : lmLeValue dsA1 = 0x05040302 := by rw [hDsA1Eq]; rfl
  rw [hValA1] at hLocA1 hScA1
  have hTermA1 : evalTerminator sA1
      (callTerm "core::ptr::read_unaligned" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨120, 1⟩ 8) }]
        { local_ := 0, projection := [] } (.some 2))
      (.some wBody) = MirStepNode.step sA1' := hA1T
  exact ⟨a0, tmpSt, tmpLd, aA1, s1, s2, s1, s2v, sA1', ga1, st1, st2, stA1, msc, mscA1,
    hFrom, hTmpSt, hTmpLd, hA1From, rfl, hRel0, hRelA1, hTerm1, hLu1,
    by simpa [st0, tmpId, LMUintTy.width] using hStM, hRel1, hTerm2, hLoc2,
    by simpa [stLd0, tmpId, LMUintTy.width] using hLdM, hRd2, hSc2, hV1Eq, hTermV2, hLoc2V,
    hTermA1, hLocA1, by simpa [stA1_0, tmpId, aid120, LMUintTy.width] using hA1M, hRdA1, hScA1⟩

/-- Non-vacuity instantiations of EVERY remaining arm and regime of `sim_unaligned_load_copyWith` and
`sim_unaligned_store_copyWith` (OOB load & store on `wGa102` offset 6, uninit load on all-uninit
global `gUninit`, read-only store on `wGa101`, `.u8` load & store, volatile store with `isVolatile = true`,
and align-1 store on `gA1` at odd base `0x1001`, odd offset `1`). -/
theorem w_unaligned_sim_arms_non_vacuity :
    let hUc := unalignedCopyHooks annealTargetDataLayout lmIsizeMax64
    let tmpId : Miri.Memory.AllocId := ⟨200, by decide⟩
    let aid120 : Miri.Memory.AllocId := ⟨120, by decide⟩
    let aid121 : Miri.Memory.AllocId := ⟨121, by decide⟩
    let gA1 : CapturedAllocation :=
      { allocId := 120, bytes := [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8],
        relocations := [], align := ⟨1⟩, mutability := .mut }
    let gUninit : CapturedAllocation :=
      { allocId := 121, bytes := [none, none, none, none],
        relocations := [], align := ⟨4⟩, mutability := .mut }
    let sA1 : MachineState := { wState with memory := { wState.memory with globals := wState.memory.globals ++ [gA1] } }
    let sUninit : MachineState := { wState with memory := { wState.memory with globals := wState.memory.globals ++ [gUninit] } }
    -- 1. OOB u32 load & store on wGa102 at offset 6 (8 < 6 + 4) -> BOTH Trusted UB and Miri copyWith OOB UB
    (∃ a102 tmpLd tmpSt,
      Allocation.fromBytes #[1, 2, 3, 4, 5, 6, 7, 8] lmAlign4 .Mut = .ok a102 ∧
      Allocation.fromBytes #[0, 0, 0, 0] lmAlign1 .Mut = .ok tmpLd ∧
      Allocation.fromBytes #[0x44, 0x33, 0x22, 0x11] lmAlign1 .Mut = .ok tmpSt ∧
      RelGlobalAlloc wGa102 0x1000 wAid102 a102 ∧
      evalRawPtrLoadCall false false wState { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u32] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 6⟩ 8) }]
        [.ptr ⟨102, 6⟩ 8] wState.frame.locals { local_ := 0, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
      Intrinsics.copyWith hUc ()
        (vgPtrOp annealTargetDataLayout .u8 wAid102 (0x1000 + UInt64.ofNat 6))
        (vgPtrOp annealTargetDataLayout .u8 tmpId 0x2000)
        (vgUsizeOp annealTargetDataLayout 4) true ⟨a102, wAid102, 0x1000, tmpLd, tmpId, 0x2000⟩ =
        .error (.undefinedBehavior "memory access out of bounds") ⟨a102, wAid102, 0x1000, tmpLd, tmpId, 0x2000⟩ ∧
      evalRawPtrStoreCall false false wState { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u32] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 6⟩ 8) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
        [.ptr ⟨102, 6⟩ 8, .scalar ⟨0x11223344, 4⟩] wState.frame.locals { local_ := 1, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
      Intrinsics.copyWith hUc ()
        (vgPtrOp annealTargetDataLayout .u8 tmpId 0x2000)
        (vgPtrOp annealTargetDataLayout .u8 wAid102 (0x1000 + UInt64.ofNat 6))
        (vgUsizeOp annealTargetDataLayout 4) true ⟨a102, wAid102, 0x1000, tmpSt, tmpId, 0x2000⟩ =
        .error (.undefinedBehavior "memory access out of bounds") ⟨a102, wAid102, 0x1000, tmpSt, tmpId, 0x2000⟩) ∧
    -- 2. Uninit u32 load on all-uninit gUninit -> Trusted UB ∧ Miri copyWith ok + tmp'.readScalar .invalidUninitBytes
    (∃ aU0 aU tmpLd stU bad,
      Allocation.fromBytes #[0, 0, 0, 0] lmAlign4 .Mut = .ok aU0 ∧
      Allocation.writeUninit (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 4))
        (Miri.ABI.Size.ofBytes 8) aU0 = .ok () aU ∧
      Allocation.fromBytes #[0, 0, 0, 0] lmAlign1 .Mut = .ok tmpLd ∧
      RelGlobalAlloc gUninit 0x1000 aid121 aU ∧
      evalRawPtrLoadCall false false sUninit { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u32] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨121, 0⟩ 8) }]
        [.ptr ⟨121, 0⟩ 8] sUninit.frame.locals { local_ := 0, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
      Intrinsics.copyWith hUc ()
        (vgPtrOp annealTargetDataLayout .u8 aid121 (0x1000 + UInt64.ofNat 0))
        (vgPtrOp annealTargetDataLayout .u8 tmpId 0x2000)
        (vgUsizeOp annealTargetDataLayout 4) true ⟨aU, aid121, 0x1000, tmpLd, tmpId, 0x2000⟩ = .ok () stU ∧
      stU.tmp.readScalar annealTargetDataLayout
        (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 4)) false = .error (.invalidUninitBytes bad)) ∧
    -- 3. Read-only u32 store on immutable static wGa101 -> BOTH Trusted UB and Miri readOnlyAllocation UB
    (∃ aRO tmpSt,
      Allocation.fromBytes #[1, 0, 0, 0] lmAlign4 .Not = .ok aRO ∧
      Allocation.fromBytes #[0x44, 0x33, 0x22, 0x11] lmAlign1 .Mut = .ok tmpSt ∧
      RelGlobalAlloc wGa101 0x1000 wAid101 aRO ∧
      evalRawPtrStoreCall false false wState { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u32] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨101, 0⟩ 8) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
        [.ptr ⟨101, 0⟩ 8, .scalar ⟨0x11223344, 4⟩] wState.frame.locals { local_ := 1, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
      Intrinsics.copyWith hUc ()
        (vgPtrOp annealTargetDataLayout .u8 tmpId 0x2000)
        (vgPtrOp annealTargetDataLayout .u8 wAid101 (0x1000 + UInt64.ofNat 0))
        (vgUsizeOp annealTargetDataLayout 4) true ⟨aRO, wAid101, 0x1000, tmpSt, tmpId, 0x2000⟩ =
        .error (.undefinedBehavior "write to read-only allocation") ⟨aRO, wAid101, 0x1000, tmpSt, tmpId, 0x2000⟩) ∧
    -- 4. .u8 load & store on wGa102 at offset 1 (instantiating LMUintTy.u8 on BOTH unaligned sims with concrete copyWith & post-bytes)
    (∃ (a102 tmpLd1 tmpSt1 : Allocation AnnealProv Unit) (sLd8 sSt8 : MachineState) (ga8 : CapturedAllocation)
       (stLd8 stSt8 : UnalignedCopyState) (msc8 : Miri.Memory.ScalarInt),
      Allocation.fromBytes #[1, 2, 3, 4, 5, 6, 7, 8] lmAlign4 .Mut = .ok a102 ∧
      Allocation.fromBytes #[0] lmAlign1 .Mut = .ok tmpLd1 ∧
      Allocation.fromBytes #[0x77] lmAlign1 .Mut = .ok tmpSt1 ∧
      RelGlobalAlloc wGa102 0x1000 wAid102 a102 ∧
      evalRawPtrLoadCall false false wState { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u8] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
        [.ptr ⟨102, 1⟩ 8] wState.frame.locals { local_ := 13, projection := [] } (.some 1) = MirStepNode.step sLd8 ∧
      get? sLd8.frame.locals 13 = .some (.init (.scalar ⟨2, 1⟩)) ∧
      Intrinsics.copyWith hUc ()
        (vgPtrOp annealTargetDataLayout .u8 wAid102 (0x1000 + UInt64.ofNat 1))
        (vgPtrOp annealTargetDataLayout .u8 tmpId 0x2000)
        (vgUsizeOp annealTargetDataLayout 1) true ⟨a102, wAid102, 0x1000, tmpLd1, tmpId, 0x2000⟩ = .ok () stLd8 ∧
      stLd8.tmp.readScalar annealTargetDataLayout (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 1)) false =
        .ok (Scalar.fromScalarInt msc8) ∧ LMUintScalarRel 2 1 msc8 ∧
      evalRawPtrStoreCall false false wState { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u8] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0x77, 1⟩) }]
        [.ptr ⟨102, 1⟩ 8, .scalar ⟨0x77, 1⟩] wState.frame.locals { local_ := 1, projection := [] } (.some 1) = MirStepNode.step sSt8 ∧
      lookupGlobalAlloc sSt8.memory.globals 102 = .some ga8 ∧
      ga8.bytes = ([1, 0x77, 3, 4, 5, 6, 7, 8] : List UInt8).map some ∧
      Intrinsics.copyWith hUc ()
        (vgPtrOp annealTargetDataLayout .u8 tmpId 0x2000)
        (vgPtrOp annealTargetDataLayout .u8 wAid102 (0x1000 + UInt64.ofNat 1))
        (vgUsizeOp annealTargetDataLayout 1) true ⟨a102, wAid102, 0x1000, tmpSt1, tmpId, 0x2000⟩ = .ok () stSt8 ∧
      RelGlobalAlloc ga8 stSt8.baseAddr stSt8.allocId stSt8.alloc) ∧
    -- 5. Volatile store (isVolatile = true) on wGa102 at offset 1 via sim_unaligned_store_copyWith
    (∃ (a102 tmpSt4 : Allocation AnnealProv Unit) (sVol : MachineState) (gaVol : CapturedAllocation) (stVol : UnalignedCopyState),
      Allocation.fromBytes #[1, 2, 3, 4, 5, 6, 7, 8] lmAlign4 .Mut = .ok a102 ∧
      Allocation.fromBytes #[0x44, 0x33, 0x22, 0x11] lmAlign1 .Mut = .ok tmpSt4 ∧
      RelGlobalAlloc wGa102 0x1000 wAid102 a102 ∧
      evalRawPtrStoreCall true false wState { defPath := "core::intrinsics::unaligned_volatile_store", typeArgs := [.uint .u32] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
        [.ptr ⟨102, 1⟩ 8, .scalar ⟨0x11223344, 4⟩] wState.frame.locals { local_ := 1, projection := [] } (.some 1) = MirStepNode.step sVol ∧
      lookupGlobalAlloc sVol.memory.globals 102 = .some gaVol ∧
      gaVol.bytes = ([1, 0x44, 0x33, 0x22, 0x11, 6, 7, 8] : List UInt8).map some ∧
      Intrinsics.copyWith hUc ()
        (vgPtrOp annealTargetDataLayout .u8 tmpId 0x2000)
        (vgPtrOp annealTargetDataLayout .u8 wAid102 (0x1000 + UInt64.ofNat 1))
        (vgUsizeOp annealTargetDataLayout 4) true ⟨a102, wAid102, 0x1000, tmpSt4, tmpId, 0x2000⟩ = .ok () stVol ∧
      RelGlobalAlloc gaVol stVol.baseAddr stVol.allocId stVol.alloc) ∧
    -- 6. Align-1 store on gA1 at odd base 0x1001, odd offset 1 via sim_unaligned_store_copyWith
    (∃ (aA1 tmpSt4 : Allocation AnnealProv Unit) (sA1' : MachineState) (gaA1' : CapturedAllocation) (stA1' : UnalignedCopyState),
      Allocation.fromBytes #[1, 2, 3, 4, 5, 6, 7, 8] lmAlign1 .Mut = .ok aA1 ∧
      Allocation.fromBytes #[0x44, 0x33, 0x22, 0x11] lmAlign1 .Mut = .ok tmpSt4 ∧
      RelGlobalAlloc gA1 0x1001 aid120 aA1 ∧
      evalRawPtrStoreCall false false sA1 { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u32] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨120, 1⟩ 8) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
        [.ptr ⟨120, 1⟩ 8, .scalar ⟨0x11223344, 4⟩] sA1.frame.locals { local_ := 1, projection := [] } (.some 1) = MirStepNode.step sA1' ∧
      lookupGlobalAlloc sA1'.memory.globals 120 = .some gaA1' ∧
      gaA1'.bytes = ([1, 0x44, 0x33, 0x22, 0x11, 6, 7, 8] : List UInt8).map some ∧
      Intrinsics.copyWith hUc ()
        (vgPtrOp annealTargetDataLayout .u8 tmpId 0x2000)
        (vgPtrOp annealTargetDataLayout .u8 aid120 (0x1001 + UInt64.ofNat 1))
        (vgUsizeOp annealTargetDataLayout 4) true ⟨aA1, aid120, 0x1001, tmpSt4, tmpId, 0x2000⟩ = .ok () stA1' ∧
      RelGlobalAlloc gaA1' stA1'.baseAddr stA1'.allocId stA1'.alloc) := by
  dsimp only
  let tmpId : Miri.Memory.AllocId := ⟨200, by decide⟩
  let aid120 : Miri.Memory.AllocId := ⟨120, by decide⟩
  let aid121 : Miri.Memory.AllocId := ⟨121, by decide⟩
  let gA1 : CapturedAllocation :=
    { allocId := 120, bytes := [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8],
      relocations := [], align := ⟨1⟩, mutability := .mut }
  let gUninit : CapturedAllocation :=
    { allocId := 121, bytes := [none, none, none, none],
      relocations := [], align := ⟨4⟩, mutability := .mut }
  let sA1 : MachineState := { wState with memory := { wState.memory with globals := wState.memory.globals ++ [gA1] } }
  let sUninit : MachineState := { wState with memory := { wState.memory with globals := wState.memory.globals ++ [gUninit] } }
  obtain ⟨a102, hFrom102, hMask102, hRel102⟩ := rel_wGa102
  obtain ⟨aRO, hFromRO, hMaskRO, hRelRO⟩ := rel_wGa101
  have hTmpSt4C : ∃ tmpSt : Allocation AnnealProv Unit,
      Allocation.fromBytes #[0x44, 0x33, 0x22, 0x11] lmAlign1 .Mut = .ok tmpSt ∧
      tmpSt.byteSize.bytes.toNat = 4 ∧ tmpSt.len = 4 ∧ tmpSt.provenanceMap = ProvenanceMap.new ∧
      tmpSt.initializationMask = InitMask.new tmpSt.byteSize true ∧
      (vgAllocRaw tmpSt).toList = lmLeBytes 0x11223344 4 := ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨tmpSt4, hFromTmpSt4, hTmpSt4Sz, hTmpSt4Len, hTmpSt4Prov, hTmpSt4Mask, hTmpSt4Raw⟩ := hTmpSt4C
  have hTmpLd4C : ∃ tmpLd : Allocation AnnealProv Unit,
      Allocation.fromBytes #[0, 0, 0, 0] lmAlign1 .Mut = .ok tmpLd ∧
      tmpLd.byteSize.bytes.toNat = 4 ∧ tmpLd.len = 4 ∧ tmpLd.mutability = .Mut ∧
      tmpLd.provenanceMap = ProvenanceMap.new ∧
      tmpLd.initializationMask = InitMask.new tmpLd.byteSize true := ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨tmpLd4, hFromTmpLd4, hTmpLd4Sz, hTmpLd4Len, hTmpLd4Mut, hTmpLd4Prov, hTmpLd4Mask⟩ := hTmpLd4C
  have hTmpLd1C : ∃ tmpLd : Allocation AnnealProv Unit,
      Allocation.fromBytes #[0] lmAlign1 .Mut = .ok tmpLd ∧
      tmpLd.byteSize.bytes.toNat = 1 ∧ tmpLd.len = 1 ∧ tmpLd.mutability = .Mut ∧
      tmpLd.provenanceMap = ProvenanceMap.new ∧
      tmpLd.initializationMask = InitMask.new tmpLd.byteSize true := ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨tmpLd1, hFromTmpLd1, hTmpLd1Sz, hTmpLd1Len, hTmpLd1Mut, hTmpLd1Prov, hTmpLd1Mask⟩ := hTmpLd1C
  have hTmpSt1C : ∃ tmpSt : Allocation AnnealProv Unit,
      Allocation.fromBytes #[0x77] lmAlign1 .Mut = .ok tmpSt ∧
      tmpSt.byteSize.bytes.toNat = 1 ∧ tmpSt.len = 1 ∧ tmpSt.provenanceMap = ProvenanceMap.new ∧
      tmpSt.initializationMask = InitMask.new tmpSt.byteSize true ∧
      (vgAllocRaw tmpSt).toList = lmLeBytes 0x77 1 := ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨tmpSt1, hFromTmpSt1, hTmpSt1Sz, hTmpSt1Len, hTmpSt1Prov, hTmpSt1Mask, hTmpSt1Raw⟩ := hTmpSt1C
  have hA1C : ∃ aA1 : Allocation AnnealProv Unit,
      Allocation.fromBytes #[1, 2, 3, 4, 5, 6, 7, 8] lmAlign1 .Mut = .ok aA1 ∧
      aA1.initializationMask = InitMask.new aA1.byteSize true ∧
      RelGlobalAlloc gA1 0x1001 aid120 aA1 :=
    ⟨_, rfl, rfl,
      RelGlobalAlloc.of_raw_init (raw := [1, 2, 3, 4, 5, 6, 7, 8]) rfl rfl (by simp [gA1]) rfl
        rfl rfl (by decide) (by decide) (by decide) rfl rfl rfl rfl⟩
  obtain ⟨aA1, hFromA1, hA1Mask, hRelA1⟩ := hA1C
  have hAUC : ∃ a0 aU : Allocation AnnealProv Unit,
      Allocation.fromBytes #[0, 0, 0, 0] lmAlign4 .Mut = .ok a0 ∧
      Allocation.writeUninit (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 4))
        (Miri.ABI.Size.ofBytes 8) a0 = .ok () aU ∧
      aU.byteSize.bytes.toNat = 4 ∧ aU.len = 4 ∧ aU.mutability = .Mut ∧
      aU.provenanceMap = ProvenanceMap.new ∧
      aU.initializationMask = InitMask.new aU.byteSize false ∧
      aU.initializationMask.get (Miri.ABI.Size.ofBytes 0) = .ok false ∧
      aU.initializationMask.get (Miri.ABI.Size.ofBytes 1) = .ok false ∧
      aU.initializationMask.get (Miri.ABI.Size.ofBytes 2) = .ok false ∧
      aU.initializationMask.get (Miri.ABI.Size.ofBytes 3) = .ok false :=
    ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨aU0, aU, hFromAU0, hWrAU, hAUSz, hAULen, hAUMut, hAUProv, hAUMask, hmU0, hmU1, hmU2, hmU3⟩ := hAUC
  have hRelAU : RelGlobalAlloc gUninit 0x1000 aid121 aU := by
    refine ⟨rfl, by decide, by simp [gUninit, hAUMut], hAUSz, hAULen, by decide, by decide, by decide, hAUProv, ?_, ?_, rfl⟩
    · intro i hi
      match i, hi with
      | 0, _ => exact hmU0
      | 1, _ => exact hmU1
      | 2, _ => exact hmU2
      | 3, _ => exact hmU3
    · intro i hi b hG
      match i, hi with
      | 0, _ => simp [gUninit] at hG
      | 1, _ => simp [gUninit] at hG
      | 2, _ => simp [gUninit] at hG
      | 3, _ => simp [gUninit] at hG
  -- 1. OOB load & store on wGa102 at off = 6
  let stOobLd : UnalignedCopyState := ⟨a102, wAid102, 0x1000, tmpLd4, tmpId, 0x2000⟩
  have hOobLd := (sim_unaligned_load_copyWith .u32 false wState wGa102 6
    { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u32] }
    [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 6⟩ 8) }]
    0 1 stOobLd true true
    (by decide) (by dsimp only [stOobLd]; decide) (by dsimp only [stOobLd]; decide)
    rfl rfl hRel102 hMask102 ⟨fun _ => ⟨[1, 2, 3, 4, 5, 6, 7, 8], rfl⟩, fun h => by cases h⟩
    hTmpLd4Sz hTmpLd4Len hTmpLd4Mut hTmpLd4Prov hTmpLd4Mask
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).1 (by decide)
  let stOobSt : UnalignedCopyState := ⟨a102, wAid102, 0x1000, tmpSt4, tmpId, 0x2000⟩
  have hOobSt := (sim_unaligned_store_copyWith .u32 false wState wGa102 6 0x11223344
    { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u32] }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 6⟩ 8) },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
    1 1 stOobSt [1, 2, 3, 4, 5, 6, 7, 8]
    (by decide) (by dsimp only [stOobSt]; decide) (by dsimp only [stOobSt]; decide) (by decide)
    rfl rfl rfl hRel102 hMask102 hTmpSt4Sz hTmpSt4Len hTmpSt4Prov hTmpSt4Mask hTmpSt4Raw
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).1 (by decide)
  -- 2. Uninit load on gUninit
  let stUnLd : UnalignedCopyState := ⟨aU, aid121, 0x1000, tmpLd4, tmpId, 0x2000⟩
  have hUnLd := (sim_unaligned_load_copyWith .u32 false sUninit gUninit 0
    { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u32] }
    [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨121, 0⟩ 8) }]
    0 1 stUnLd false true
    (by decide) (by dsimp only [stUnLd]; decide) (by dsimp only [stUnLd]; decide)
    rfl rfl hRelAU hAUMask ⟨(fun h => by cases h), fun _ => rfl⟩
    hTmpLd4Sz hTmpLd4Len hTmpLd4Mut hTmpLd4Prov hTmpLd4Mask
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.1 (by decide) rfl
  obtain ⟨hUnT, stU, hUnM, bad, hUnBad⟩ := hUnLd
  -- 3. Read-only store on wGa101
  let stRoSt : UnalignedCopyState := ⟨aRO, wAid101, 0x1000, tmpSt4, tmpId, 0x2000⟩
  have hRoSt := (sim_unaligned_store_copyWith .u32 false wState wGa101 0 0x11223344
    { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u32] }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨101, 0⟩ 8) },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
    1 1 stRoSt [1, 0, 0, 0]
    (by decide) (by dsimp only [stRoSt]; decide) (by dsimp only [stRoSt]; decide) (by decide)
    rfl rfl rfl hRelRO hMaskRO hTmpSt4Sz hTmpSt4Len hTmpSt4Prov hTmpSt4Mask hTmpSt4Raw
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.1 (by decide) rfl
  -- 4. .u8 load & store on wGa102 at offset 1
  let stLd8_0 : UnalignedCopyState := ⟨a102, wAid102, 0x1000, tmpLd1, tmpId, 0x2000⟩
  have hLd8 := (sim_unaligned_load_copyWith .u8 false wState wGa102 1
    { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u8] }
    [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
    13 1 stLd8_0 true true
    (by decide) (by dsimp only [stLd8_0]; decide) (by dsimp only [stLd8_0]; decide)
    rfl rfl hRel102 hMask102 ⟨fun _ => ⟨[1, 2, 3, 4, 5, 6, 7, 8], rfl⟩, fun h => by cases h⟩
    hTmpLd1Sz hTmpLd1Len hTmpLd1Mut hTmpLd1Prov hTmpLd1Mask
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.2 (by decide) rfl
  obtain ⟨sLd8, stLd8, msc8, ds8, hDs8, hLd8T, hLoc8, hLd8M, hRd8, hSc8, _⟩ := hLd8
  have hDs8Eq : ds8 = [2] := by
    have hL : ds8.map some = [some (2 : UInt8)] := by rw [← hDs8]; decide
    rcases ds8 with _ | ⟨x0, _ | _⟩ <;> simp at hL
    subst hL; rfl
  have hVal8 : lmLeValue ds8 = 2 := by rw [hDs8Eq]; rfl
  rw [hVal8] at hLoc8 hSc8
  let stSt8_0 : UnalignedCopyState := ⟨a102, wAid102, 0x1000, tmpSt1, tmpId, 0x2000⟩
  have hSt8 := (sim_unaligned_store_copyWith .u8 false wState wGa102 1 0x77
    { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u8] }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
     .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0x77, 1⟩) }]
    1 1 stSt8_0 [1, 2, 3, 4, 5, 6, 7, 8]
    (by decide) (by dsimp only [stSt8_0]; decide) (by dsimp only [stSt8_0]; decide) (by decide)
    rfl rfl rfl hRel102 hMask102 hTmpSt1Sz hTmpSt1Len hTmpSt1Prov hTmpSt1Mask hTmpSt1Raw
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.2 (by decide) rfl
  obtain ⟨sSt8, ga8, stSt8, hSt8T, hLu8, hGa8B, hSt8M, hRel8⟩ := hSt8
  -- 5. Volatile store (isVolatile = true) on wGa102 at offset 1
  let stVol0 : UnalignedCopyState := ⟨a102, wAid102, 0x1000, tmpSt4, tmpId, 0x2000⟩
  have hStVol := (sim_unaligned_store_copyWith .u32 true wState wGa102 1 0x11223344
    { defPath := "core::intrinsics::unaligned_volatile_store", typeArgs := [.uint .u32] }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
    1 1 stVol0 [1, 2, 3, 4, 5, 6, 7, 8]
    (by decide) (by dsimp only [stVol0]; decide) (by dsimp only [stVol0]; decide) (by decide)
    rfl rfl rfl hRel102 hMask102 hTmpSt4Sz hTmpSt4Len hTmpSt4Prov hTmpSt4Mask hTmpSt4Raw
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.2 (by decide) rfl
  obtain ⟨sVol, gaVol, stVol, hVolT, hLuVol, hGaVolB, hVolM, hRelVol⟩ := hStVol
  -- 6. Align-1 store on gA1 at odd base 0x1001, odd offset 1
  let stA1_0 : UnalignedCopyState := ⟨aA1, aid120, 0x1001, tmpSt4, tmpId, 0x2000⟩
  have hStA1 := (sim_unaligned_store_copyWith .u32 false sA1 gA1 1 0x11223344
    { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u32] }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨120, 1⟩ 8) },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
    1 1 stA1_0 [1, 2, 3, 4, 5, 6, 7, 8]
    (by decide) (by dsimp only [stA1_0]; decide) (by dsimp only [stA1_0]; decide) (by decide)
    rfl rfl rfl hRelA1 hA1Mask hTmpSt4Sz hTmpSt4Len hTmpSt4Prov hTmpSt4Mask hTmpSt4Raw
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.2 (by decide) rfl
  obtain ⟨sA1', gaA1', stA1', hA1T, hLuA1, hGaA1B, hA1M, hRelA1'⟩ := hStA1
  exact ⟨⟨a102, tmpLd4, tmpSt4, hFrom102, hFromTmpLd4, hFromTmpSt4, hRel102,
          hOobLd.1, by simpa [stOobLd, tmpId, LMUintTy.width] using hOobLd.2,
          hOobSt.1, by simpa [stOobSt, tmpId, LMUintTy.width] using hOobSt.2⟩,
         ⟨aU0, aU, tmpLd4, stU, bad, hFromAU0, hWrAU, hFromTmpLd4, hRelAU,
          hUnT, by simpa [stUnLd, tmpId, aid121, LMUintTy.width] using hUnM, hUnBad⟩,
         ⟨aRO, tmpSt4, hFromRO, hFromTmpSt4, hRelRO,
          hRoSt.1, by simpa [stRoSt, tmpId, LMUintTy.width] using hRoSt.2⟩,
         ⟨a102, tmpLd1, tmpSt1, sLd8, sSt8, ga8, stLd8, stSt8, msc8,
          hFrom102, hFromTmpLd1, hFromTmpSt1, hRel102,
          hLd8T, hLoc8, by simpa [stLd8_0, tmpId, LMUintTy.width] using hLd8M, hRd8, hSc8,
          hSt8T, hLu8, by rw [hGa8B]; rfl, by simpa [stSt8_0, tmpId, LMUintTy.width] using hSt8M, hRel8⟩,
         ⟨a102, tmpSt4, sVol, gaVol, stVol, hFrom102, hFromTmpSt4, hRel102,
          hVolT, hLuVol, by rw [hGaVolB]; rfl, by simpa [stVol0, tmpId, LMUintTy.width] using hVolM, hRelVol⟩,
         ⟨aA1, tmpSt4, sA1', gaA1', stA1', hFromA1, hFromTmpSt4, hRelA1,
          hA1T, hLuA1, by rw [hGaA1B]; rfl, by simpa [stA1_0, tmpId, aid120, LMUintTy.width] using hA1M, hRelA1'⟩⟩


/-- End-to-end live `static mut` `volatile_store` + `volatile_load` through `wBody` global `100`
(`RelGlobalAlloc`-linked to unmodified `Intrinsics.eval (volatileGlobalIntrinsicHooks ...)`,
instantiating `sim_volatile_store_intrinsics_eval` and `sim_volatile_load_intrinsics_eval`)! -/
theorem w_static_mut_volatile_store_then_load :
    let h := volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64
    let ptrOp := vgPtrOp annealTargetDataLayout .u32 wAid100 0x1000
    ∃ (a0 : Allocation AnnealProv Unit) (s1 s2 : MachineState) (ga1 : CapturedAllocation)
      (st1 st2 : VolatileGlobalState) (msc : Miri.Memory.ScalarInt),
      Allocation.fromBytes #[0, 0, 0, 0] lmAlign4 .Mut = .ok a0 ∧
      RelGlobalAlloc wGa100 0x1000 wAid100 a0 ∧
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_store" [.uint .u32]
          [.copy { local_ := 7, projection := [] },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      lookupGlobalAlloc s1.memory.globals 100 = .some ga1 ∧
      evalTerminator s1
        (callTerm "core::intrinsics::volatile_load" [.uint .u32]
          [.copy { local_ := 7, projection := [] }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x42, 4⟩)) ∧
      Intrinsics.eval h () "volatile_store" #[] #[ptrOp, vgUintOp .u32 0x42]
        (.ret vgUnitLayout) (some 1) ⟨a0, wAid100, 0x1000, none, none⟩ = .ok true st1 ∧
      RelGlobalAlloc ga1 st1.baseAddr st1.allocId st1.alloc ∧
      Intrinsics.eval h () "volatile_load" #[] #[ptrOp]
        (.ret LMUintTy.u32.miriLayout) (some 2) st1 = .ok true st2 ∧
      st2.retVal? = some (Scalar.fromScalarInt msc) ∧
      LMUintScalarRel 0x42 4 msc ∧
      RelGlobalAlloc ga1 st2.baseAddr st2.allocId st2.alloc := by
  dsimp only
  obtain ⟨a0, hFrom, hMask0, hRel0⟩ := rel_wGa100
  let st0 : VolatileGlobalState := ⟨a0, wAid100, 0x1000, none, none⟩
  have hSimStore := (sim_volatile_store_intrinsics_eval .u32 wState wGa100 0 0x42
    { defPath := "core::intrinsics::volatile_store", typeArgs := [.uint .u32] }
    [.copy { local_ := 7, projection := [] },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
    1 1 st0 [0, 0, 0, 0] (by decide) (by decide) (by dsimp only [st0]; decide) (by dsimp only [st0]; decide) (by decide)
    rfl rfl rfl hRel0 hMask0 rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.2.2 rfl rfl (by decide)
  obtain ⟨s1, ga1, st1, hStoreT, hLu1, hGa1Bytes, hStoreM, _, hRel1⟩ := hSimStore
  have hTerm1 : evalTerminator wState
      (callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 7, projection := [] },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.step s1 := hStoreT
  obtain ⟨a1, hW, hSz1, _, _, _, hM1, _⟩ :=
    (vg_writeScalar_u8_u32_spec a0 .u32 0 0x42 (by rw [hRel0.2.2.2.1, hRel0.2.2.2.2.1])
      hRel0.2.2.2.2.2.2.2.2.1 hMask0 (by decide) (by decide)).2.2 (hRel0.mut_iff.1 rfl) (by rw [hRel0.2.2.2.1]; decide)
  have hSt1Eq : st1 = { st0 with alloc := a1, nextBlock? := some 1 } := by
    have hEval : Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) ()
        "volatile_store" #[] #[vgPtrOp annealTargetDataLayout .u32 wAid100 0x1000, vgUintOp .u32 0x42]
        (.ret vgUnitLayout) (some 1) st0 = .ok true { st0 with alloc := a1, nextBlock? := some 1 } := by
      dsimp only [LMUintTy.width] at hW
      rw [miri_intrinsics_eval_volatile_store]
      simp only [volatileGlobalIntrinsicHooks, vgPtrOp, vgUintOp, vgCheckAlign_eq, vgResolveOffset,
        vg_scalar_fromPointer_toPointer, Miri.Interpreter.Immediate.toScalar,
        LMUintTy.ptrLayout, LMUintTy.ptrTyId, LMUintTy.miriLayout, 
        scalarLayoutData, translateSizeBytes, show translateAlignBytes 4 = { pow2 := 2 } by decide,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, throw, throwThe,
        MonadExceptOf.throw, 
        show (Miri.ABI.Size.ofBytes 0x1000).bytes = 0x1000 from rfl,
        show Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes 0x1000) { pow2 := 2 } = .ok true by decide,
        show ((0x1000 : UInt64) == 0) = false from rfl,
        show ((0x1000 : UInt64) < 0x1000) ↔ False by decide,
        show (0x1000 : UInt64) - 0x1000 = UInt64.ofNat 0 from rfl,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, st0, hW]
    have hInj := hStoreM.symm.trans hEval
    injection hInj with _ hEq
  have hMask1 : st1.alloc.initializationMask = InitMask.new st1.alloc.byteSize true := by
    rw [hSt1Eq, hSz1]; exact hM1
  have hC : ∃ s1' ga1',
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_store" [.uint .u32]
          [.copy { local_ := 7, projection := [] },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1' ∧
      lookupGlobalAlloc s1'.memory.globals 100 = .some ga1' ∧
      lookupBorrow s1'.memory.borrows 100 = .none ∧
      get? s1'.frame.locals 0 = .some .uninit ∧
      hasProtectedWriteConflict s1'.memory.borrows s1'.memory.activeProtectors 0 .none .nil 0 0
        (length s1'.memory.callStack) = false ∧
      ga1'.allocId = 100 ∧ ga1'.align.bytes = 4 ∧
      evalTerminator s1'
        (callTerm "core::intrinsics::volatile_load" [.uint .u32]
          [.copy { local_ := 7, projection := [] }] { local_ := 0, projection := [] } (.some 2))
        (.some wBody) =
      evalRawPtrLoadCall true true s1'
        { defPath := "core::intrinsics::volatile_load", typeArgs := [.uint .u32] }
        wBody.localDecls wLayouts [.copy { local_ := 7, projection := [] }]
        [.ptr ⟨100, 0⟩ 8] s1'.frame.locals { local_ := 0, projection := [] } (.some 2) := by
    refine ⟨?s1', ?ga1', ?hE, ?hLu, ?hB, ?hL0, ?hP, ?hId, ?hAl, ?hT2⟩
    case hE => rfl
    case hLu => rfl
    case hB => rfl
    case hL0 => rfl
    case hP => rfl
    case hId => rfl
    case hAl => rfl
    case hT2 => rfl
  obtain ⟨s1', ga1', hE', hLu', hB1, hL01, hP1, hId1, hAl1, hT2Eq⟩ := hC
  have hEqS1 := hTerm1.symm.trans hE'
  injection hEqS1 with hEq1; injection hEq1 with hEq2; subst hEq2
  have hLu1' : lookupGlobalAlloc s1.memory.globals 100 = .some ga1 := hLu1
  rw [hLu1'] at hLu'; injection hLu' with hG; subst hG
  have hSt1Base : st1.baseAddr = 0x1000 ∧ st1.allocId = wAid100 := by
    rw [hSt1Eq]; exact ⟨rfl, rfl⟩
  have hSimLoad := (sim_volatile_load_intrinsics_eval .u32 s1 ga1 0
    { defPath := "core::intrinsics::volatile_load", typeArgs := [.uint .u32] }
    [.copy { local_ := 7, projection := [] }] 0 2 st1 true
    (by rw [hId1]; decide) (by simp [LMUintTy.width, hAl1]) (by rw [hSt1Base.1]; decide)
    (by rw [hSt1Base.1]; decide) (by rw [hId1]; exact hB1) (by rw [hId1]; exact hLu1)
    hRel1 hMask1 ⟨fun _ => ⟨_, hGa1Bytes⟩, fun h => by cases h⟩
    rfl rfl rfl ⟨.uninit, hL01, fun h => by cases h⟩ hP1).2.2.2 rfl
    (by rw [hGa1Bytes]; decide) rfl
  obtain ⟨s2, st2, msc, ds, hDs, hLoadT, hLoc2, hLoadM, hRet2, _, hScRel, hRel2⟩ := hSimLoad
  have hDsEq : ds = [0x42, 0, 0, 0] := by
    rw [hGa1Bytes] at hDs
    have hL : ds.map some = [some (0x42 : UInt8), some 0, some 0, some 0] := by
      rw [← hDs]; decide
    rcases ds with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hL
    rcases hL with ⟨rfl, rfl, rfl, rfl⟩; rfl
  have hVal42 : lmLeValue ds = 0x42 := by rw [hDsEq]; rfl
  rw [hVal42] at hLoc2 hScRel
  have hTerm2 : evalTerminator s1
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [.copy { local_ := 7, projection := [] }] { local_ := 0, projection := [] } (.some 2))
      (.some wBody) = MirStepNode.step s2 := by
    rw [hT2Eq]; simpa [hId1] using hLoadT
  exact ⟨a0, s1, s2, ga1, st1, st2, msc, hFrom, hRel0, hTerm1, hLu1, hTerm2, hLoc2,
    by simpa [st0] using hStoreM, hRel1, by simpa [hSt1Base.1, hSt1Base.2] using hLoadM,
    hRet2, hScRel, hRel2⟩

/-- End-to-end immutable `static` (`wBody` global `101`, `.not`) write UB via BOTH Trusted
`evalTerminator` AND unmodified Miri `Intrinsics.eval` (`"volatile_store"` & `"volatile_set_memory"`),
linked by `RelGlobalAlloc`! -/
theorem w_immutable_static_write_ub :
    let h := volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64
    ∃ aRO : Allocation AnnealProv Unit,
      Allocation.fromBytes #[1, 0, 0, 0] lmAlign4 .Not = .ok aRO ∧
      RelGlobalAlloc wGa101 0x1000 wAid101 aRO ∧
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_store" [.uint .u32]
          [.copy { local_ := 11, projection := [] },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨7, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.fail .ub ∧
      Intrinsics.eval h () "volatile_store" #[]
        #[vgPtrOp annealTargetDataLayout .u32 wAid101 0x1000, vgUintOp .u32 7]
        (.ret vgUnitLayout) (some 1) ⟨aRO, wAid101, 0x1000, none, none⟩ =
        .error (.undefinedBehavior "write to read-only allocation") ⟨aRO, wAid101, 0x1000, none, none⟩ ∧
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨101, 0⟩ 8) },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0xAB, 1⟩) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.fail .ub ∧
      Intrinsics.eval h () "volatile_set_memory" #[]
        #[vgPtrOp annealTargetDataLayout .u8 wAid101 0x1000, vgU8Op 0xAB, vgUsizeOp annealTargetDataLayout 4]
        (.ret vgUnitLayout) (some 1) ⟨aRO, wAid101, 0x1000, none, none⟩ =
        .error (.undefinedBehavior "write to read-only allocation") ⟨aRO, wAid101, 0x1000, none, none⟩ := by
  dsimp only
  obtain ⟨aRO, hFrom, hMask0, hRel0⟩ := rel_wGa101
  let st0 : VolatileGlobalState := ⟨aRO, wAid101, 0x1000, none, none⟩
  have hSt := (sim_volatile_store_intrinsics_eval .u32 wState wGa101 0 7
    { defPath := "core::intrinsics::volatile_store", typeArgs := [.uint .u32] }
    [.copy { local_ := 11, projection := [] },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨7, 4⟩) }]
    1 1 st0 [1, 0, 0, 0] (by decide) (by decide) (by dsimp only [st0]; decide) (by dsimp only [st0]; decide) (by decide)
    rfl rfl rfl hRel0 hMask0 rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.1 rfl rfl
  have hSet := (sim_volatile_set_memory_intrinsics_eval .u8 wState wGa101 0 0xAB 4
    { defPath := "core::intrinsics::volatile_set_memory", typeArgs := [.uint .u8] }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨101, 0⟩ 8) },
     .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0xAB, 1⟩) },
     .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
    1 1 st0 [1, 0, 0, 0] (by decide) (by decide) rfl (by dsimp only [st0]; decide) rfl rfl rfl hRel0 hMask0
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.2.1 (by decide) (by decide) (by decide) rfl
  exact ⟨aRO, hFrom, hRel0, hSt.1, by simpa [st0] using hSt.2, hSet.1, by simpa [st0] using hSet.2⟩

/-- End-to-end overlapping `volatile_copy_memory` (memmove) & `volatile_copy_nonoverlapping_memory`
(overlap UB) on `wBody` global `102` (`[1..8]`), instantiating `sim_volatile_copy_copyWith` over
unmodified `Miri.Interpreter.Intrinsics.copyWith` and preserving `RelGlobalAlloc`! -/
theorem w_volatile_copy_overlap_and_nonoverlapping_ub :
    let h := volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64
    let srcOp := vgPtrOp annealTargetDataLayout .u8 wAid102 0x1000
    let dstOp := vgPtrOp annealTargetDataLayout .u8 wAid102 0x1002
    let cntOp := vgUsizeOp annealTargetDataLayout 4
    ∃ (a0 : Allocation AnnealProv Unit) (s1 : MachineState) (ga1 : CapturedAllocation)
      (st1 : VolatileGlobalState),
      Allocation.fromBytes #[1, 2, 3, 4, 5, 6, 7, 8] lmAlign4 .Mut = .ok a0 ∧
      RelGlobalAlloc wGa102 0x1000 wAid102 a0 ∧
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
           .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      lookupGlobalAlloc s1.memory.globals 102 = .some ga1 ∧
      ga1.bytes = [some 1, some 2, some 1, some 2, some 3, some 4, some 7, some 8] ∧
      Intrinsics.copyWith h.memory () srcOp dstOp cntOp false ⟨a0, wAid102, 0x1000, none, none⟩ = .ok () st1 ∧
      RelGlobalAlloc ga1 st1.baseAddr st1.allocId st1.alloc ∧
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
           .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.fail .ub ∧
      Intrinsics.copyWith h.memory () srcOp dstOp cntOp true ⟨a0, wAid102, 0x1000, none, none⟩ =
        .error (.undefinedBehavior "copy_nonoverlapping ranges overlap") ⟨a0, wAid102, 0x1000, none, none⟩ := by
  dsimp only
  obtain ⟨a0, hFrom, hMask0, hRel0⟩ := rel_wGa102
  let st0 : VolatileGlobalState := ⟨a0, wAid102, 0x1000, none, none⟩
  have hSimFalse := (sim_volatile_copy_copyWith .u8 false wState wGa102 0 2 4
    { defPath := "core::intrinsics::volatile_copy_memory", typeArgs := [.uint .u8] }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
     .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
     .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
    1 1 st0 [1, 2, 3, 4, 5, 6, 7, 8] (by decide) (by decide) (by dsimp only [st0]; decide) (by dsimp only [st0]; decide) (by dsimp only [st0]; decide)
    rfl rfl rfl hRel0 hMask0 rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.2.2.2.2.2
    rfl rfl (by decide) (by decide) (by decide) (by decide) rfl (Or.inl rfl)
  obtain ⟨s1, ga1, st1, hCopyT, hLu1, hGa1B, hCopyM, hRel1⟩ := hSimFalse
  have hSimTrue := (sim_volatile_copy_copyWith .u8 true wState wGa102 0 2 4
    { defPath := "core::intrinsics::volatile_copy_nonoverlapping_memory", typeArgs := [.uint .u8] }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
     .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
     .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
    1 1 st0 [1, 2, 3, 4, 5, 6, 7, 8] (by decide) (by decide) (by dsimp only [st0]; decide) (by dsimp only [st0]; decide) (by dsimp only [st0]; decide)
    rfl rfl rfl hRel0 hMask0 rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.2.2.2.2.1
    rfl rfl (by decide) (by decide) (by decide) (by decide) rfl rfl ⟨by decide, by decide⟩
  exact ⟨a0, s1, ga1, st1, hFrom, hRel0, hCopyT, hLu1, by rw [hGa1B]; decide,
    by simpa [st0] using hCopyM, hRel1, hSimTrue.1, by simpa [st0] using hSimTrue.2⟩

/-- End-to-end `volatile_set_memory` fill (`RelGlobalAlloc`-linked), 64-bit & 32-bit `isize::MAX`
overflow UB, AND zero-count misaligned & null UB across BOTH Trusted `evalTerminator` AND
unmodified Miri `Intrinsics.{eval, copyWith}`! -/
theorem w_volatile_set_and_isize_overflow_ub :
    let h := volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64
    ∃ (a0 : Allocation AnnealProv Unit) (s1 : MachineState) (ga1 : CapturedAllocation)
      (st1 : VolatileGlobalState),
      Allocation.fromBytes #[0, 0, 0, 0] lmAlign4 .Mut = .ok a0 ∧
      RelGlobalAlloc wGa100 0x1000 wAid100 a0 ∧
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨100, 0⟩ 8) },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0xAB, 1⟩) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      lookupGlobalAlloc s1.memory.globals 100 = .some ga1 ∧
      ga1.bytes = [some 0xAB, some 0xAB, some 0xAB, some 0xAB] ∧
      Intrinsics.eval h () "volatile_set_memory" #[]
        #[vgPtrOp annealTargetDataLayout .u8 wAid100 0x1000, vgU8Op 0xAB, vgUsizeOp annealTargetDataLayout 4]
        (.ret vgUnitLayout) (some 1) ⟨a0, wAid100, 0x1000, none, none⟩ = .ok true st1 ∧
      RelGlobalAlloc ga1 st1.baseAddr st1.allocId st1.alloc ∧
      -- 64-bit & 32-bit isize::MAX overflow UB
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
          [.copy { local_ := 7, projection := [] },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨2 ^ 62, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.fail .ub ∧
      Intrinsics.eval h () "volatile_set_memory" #[]
        #[vgPtrOp annealTargetDataLayout .u32 wAid100 0x1000, vgU8Op 0,
          vgUsizeOp annealTargetDataLayout (UInt64.ofNat (2 ^ 62))]
        (.ret vgUnitLayout) (some 1) ⟨a0, wAid100, 0x1000, none, none⟩ =
        .error (.undefinedBehavior "overflow computing total size of write_bytes") ⟨a0, wAid100, 0x1000, none, none⟩ ∧
      evalTerminator wState32
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
          [.copy { local_ := 1, projection := [] },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 4 }, val := .scalar (.int ⟨2 ^ 30, 4⟩) }]
          { local_ := 0, projection := [] } (.some 1))
        (.some wBody32) = MirStepNode.fail .ub ∧
      IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes 4) (UInt64.ofNat (2 ^ 30)) lmIsizeMax32 = none ∧
      -- Zero-count misaligned UB (Trusted volatile_copy* & volatile_set_memory, AND Miri Intrinsics.copyWith)
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.fail .ub ∧
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.fail .ub ∧
      Intrinsics.copyWith h.memory ()
        (vgPtrOp annealTargetDataLayout .u32 wAid100 0x1001)
        (vgPtrOp annealTargetDataLayout .u32 wAid100 0x1000)
        (vgUsizeOp annealTargetDataLayout 0) false ⟨a0, wAid100, 0x1000, none, none⟩ =
        .error (.undefinedBehavior "misaligned pointer") ⟨a0, wAid100, 0x1000, none, none⟩ ∧
      -- Non-zero null UB on volatile_set_memory (Trusted + Miri agree; zero-count null is DIV-LM-VOLATILE-SET-ZERO-NULL)
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨1, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.fail .ub ∧
      Intrinsics.eval h () "volatile_set_memory" #[]
        #[vgRawAddrOp annealTargetDataLayout .u32 0, vgU8Op 0, vgUsizeOp annealTargetDataLayout 1]
        (.ret vgUnitLayout) (some 1) ⟨a0, wAid100, 0x1000, none, none⟩ =
        .error (.undefinedBehavior "null pointer in write_bytes") ⟨a0, wAid100, 0x1000, none, none⟩ ∧
      Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout32 lmIsizeMax32) () "volatile_set_memory" #[]
        #[vgPtrOp annealTargetDataLayout32 .u32 wAid100 0x1000, vgU8Op 0,
          vgUsizeOp annealTargetDataLayout32 (UInt64.ofNat (2 ^ 30))]
        (.ret vgUnitLayout) (some 1) ⟨a0, wAid100, 0x1000, none, none⟩ =
        .error (.undefinedBehavior "overflow computing total size of write_bytes") ⟨a0, wAid100, 0x1000, none, none⟩ := by
  dsimp only
  obtain ⟨a0, hFrom, hMask0, hRel0⟩ := rel_wGa100
  let st0 : VolatileGlobalState := ⟨a0, wAid100, 0x1000, none, none⟩
  have hSimFill := (sim_volatile_set_memory_intrinsics_eval .u8 wState wGa100 0 0xAB 4
    { defPath := "core::intrinsics::volatile_set_memory", typeArgs := [.uint .u8] }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨100, 0⟩ 8) },
     .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0xAB, 1⟩) },
     .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
    1 1 st0 [0, 0, 0, 0] (by decide) (by decide) rfl (by dsimp only [st0]; decide) rfl rfl rfl hRel0 hMask0
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.2.2.2 (by decide) (by decide) (by decide) rfl
  obtain ⟨s1, ga1, st1, hFillT, hLu1, hGa1B, hFillM, _, hRel1⟩ := hSimFill
  have hSimOv64 := (sim_volatile_set_memory_intrinsics_eval .u32 wState wGa100 0 0 (UInt64.ofNat (2 ^ 62))
    { defPath := "core::intrinsics::volatile_set_memory", typeArgs := [.uint .u32] }
    [.copy { local_ := 7, projection := [] },
     .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
     .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨2 ^ 62, 8⟩) }]
    1 1 st0 [0, 0, 0, 0] (by decide) (by decide) rfl (by dsimp only [st0]; decide) rfl rfl rfl hRel0 hMask0
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).1 (by decide)
  have hSimOv32 := sim_volatile_set_memory_isize_overflow_32 .u32 wState32 100 0 0 (UInt64.ofNat (2 ^ 30))
    { defPath := "core::intrinsics::volatile_set_memory", typeArgs := [.uint .u32] }
    [.copy { local_ := 1, projection := [] },
     .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
     .constant { ty := { kind := .uint .usize, layoutIdx := 4 }, val := .scalar (.int ⟨2 ^ 30, 4⟩) }]
    0 1 st0 (by decide) (by decide) (by decide) rfl rfl
  have hZeroM := miri_copyWith_zero_count_misaligned_and_null_ub st0 false 0x1001 0x1000
  exact ⟨a0, s1, ga1, st1, hFrom, hRel0, hFillT, hLu1, by rw [hGa1B]; decide,
    by simpa [st0] using hFillM, hRel1, hSimOv64.1, by simpa [st0] using hSimOv64.2,
    hSimOv32.1, rfl, rfl, rfl, hZeroM.1 (by decide), rfl, hZeroM.2.2.2.2,
    by simpa [st0] using hSimOv32.2⟩

/-- End-to-end Tree Borrows UB witness explicitly linking the 3 borrow entries in `wState.memory.borrows`
(tag 1 `.disabled`, tag 2 `.frozen` protected, tag 3 `.unique`) to unmodified `Miri.TreeBorrows`
through `RelBorrowNode` and `rawPtr_tb_access_ub_correspondence` (which instantiates
`TreeBorrowsRel.nodeAccess_locationState_simulation`), deriving BOTH `readRawPtrEndpointBytes` /
`writeRawPtrEndpointBytes` UB AND `evalTerminator` UB alongside Miri `LocationState.performAccess = .Error`! -/
theorem w_tb_disabled_frozen_protector_ub :
    (∃ b1 b2 b3,
      lookupBorrow wState.memory.borrows 1 = .some b1 ∧ b1.perm = .disabled ∧
      lookupBorrow wState.memory.borrows 2 = .some b2 ∧ b2.perm = .frozen ∧ b2.protector = .some 9 ∧
      lookupBorrow wState.memory.borrows 3 = .some b3 ∧ b3.perm = .unique ∧
      RelBorrowNode b1 wState.memory.activeProtectors ⟨.Disabled, true, .None⟩ false ∧
      RelBorrowNode b2 wState.memory.activeProtectors ⟨.Frozen, true, .None⟩ true ∧
      RelBorrowNode b3 wState.memory.activeProtectors ⟨.Unique, true, .None⟩ false ∧
      readRawPtrEndpointBytes wState wState.frame.locals wBody.localDecls wLayouts ⟨1, 0⟩ 1 = .ub ∧
      (∃ st err, Miri.TreeBorrows.Tree.LocationState.performAccess ⟨.Disabled, true, .None⟩ .Read .LocalAccess false = .Error st err) ∧
      writeRawPtrEndpointBytes wState wState.frame.locals wBody.localDecls wLayouts ⟨2, 0⟩ [.init 9 none] = .ub ∧
      (∃ st err, Miri.TreeBorrows.Tree.LocationState.performAccess ⟨.Frozen, true, .None⟩ .Write .LocalAccess true = .Error st err) ∧
      writeRawPtrEndpointBytes wState wState.frame.locals wBody.localDecls wLayouts ⟨3, 0⟩ [.init 9 none] = .ub ∧
      (∃ trB, Miri.TreeBorrows.Tree.LocationState.performAccess ⟨.Unique, true, .None⟩ .Write .LocalAccess false =
        .Success ⟨.Unique, true, .None⟩ trB) ∧
      (∃ st err, Miri.TreeBorrows.Tree.LocationState.performAccess ⟨.Frozen, true, .None⟩ .Write .ForeignAccess true = .Error st err) ∧
      -- Arm 4 (Frozen local read -> SUCCESS on BOTH Trusted and Miri preserving post-state RelBorrowNode)
      (∃ bs' b2' loc' tr,
        readRawPtrEndpointBytes wState wState.frame.locals wBody.localDecls wLayouts ⟨2, 0⟩ 1 =
          .ok (bs', [.init 1 none]) ∧
        lookupBorrow bs' 2 = .some b2' ∧
        Miri.TreeBorrows.Tree.LocationState.performAccess ⟨.Frozen, true, .None⟩ .Read .LocalAccess true =
          .Success loc' tr ∧
        RelBorrowNode b2' wState.memory.activeProtectors loc' true)) ∧
    evalTerminator wState
      (callTerm "core::ptr::read_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨1, 0⟩ 8) }]
        { local_ := 13, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      (callTerm "core::ptr::write_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨2, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      (callTerm "core::ptr::write_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ sRd bs4 b2' loc' tr,
      readRawPtrEndpointBytes wState wState.frame.locals wBody.localDecls wLayouts ⟨2, 0⟩ 1 =
        .ok (bs4, [.init 1 none]) ∧
      lookupBorrow bs4 2 = .some b2' ∧
      evalTerminator wState
        (callTerm "core::ptr::read_unaligned" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨2, 0⟩ 8) }]
          { local_ := 13, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step sRd ∧
      sRd.memory.borrows = bs4 ∧
      get? sRd.frame.locals 13 = .some (.init (.scalar ⟨1, 1⟩)) ∧
      Miri.TreeBorrows.Tree.LocationState.performAccess ⟨.Frozen, true, .None⟩ .Read .LocalAccess true =
        .Success loc' tr ∧
      RelBorrowNode b2' sRd.memory.activeProtectors loc' true) ∧
    -- Arm 5 (Unique local write on synthetic single-borrow unprotected state `sUniq` -> SUCCESS on BOTH Trusted and Miri,
    -- lifting `h5` to `evalTerminator` with `sWr.memory = mem5`, byte 0 = 9 in local 6, and post-state `RelBorrowNode`)
    (let b3 : BorrowEntry :=
       { tag := 3, targetLocal := 6, targetProjection := [], perm := .unique,
         rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false }
     let sUniq : MachineState := { wState with memory := { wState.memory with borrows := [b3], activeProtectors := [] } }
     ∃ sWr locs5 mem5 b3' loc' tr,
       writeRawPtrEndpointBytes sUniq sUniq.frame.locals wBody.localDecls wLayouts ⟨3, 0⟩ [.init 9 none] =
         .ok (locs5, mem5) ∧
       lookupBorrow mem5.borrows 3 = .some b3' ∧
       evalTerminator sUniq
         (callTerm "core::ptr::write_unaligned" [.uint .u8]
           [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
            .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
           { local_ := 1, projection := [] } (.some 1))
         (.some wBody) = MirStepNode.step sWr ∧
       sWr.memory = mem5 ∧
       get? sWr.frame.locals 6 = .some (.init (.aggregate 0
         [.scalar ⟨9, 1⟩, .scalar ⟨2, 1⟩, .scalar ⟨3, 1⟩, .scalar ⟨4, 1⟩,
          .scalar ⟨5, 1⟩, .scalar ⟨6, 1⟩, .scalar ⟨7, 1⟩, .scalar ⟨8, 1⟩])) ∧
       Miri.TreeBorrows.Tree.LocationState.performAccess ⟨.Unique, true, .None⟩ .Write .LocalAccess false =
         .Success loc' tr ∧
       RelBorrowNode b3' mem5.activeProtectors loc' false) := by
  let b1 : BorrowEntry :=
    { tag := 1, targetLocal := 6, targetProjection := [], perm := .disabled,
      rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false }
  let b2 : BorrowEntry :=
    { tag := 2, targetLocal := 6, targetProjection := [], perm := .frozen,
      rangeOffset := 0, rangeLen := 8, protector := .some 9,
      targetFrameDepth := 0, allocDead := false }
  let b3 : BorrowEntry :=
    { tag := 3, targetLocal := 6, targetProjection := [], perm := .unique,
      rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false }
  have hEp1 : ∃ ep, resolveLiveMemEndpoint wState wState.frame.locals wBody.localDecls wLayouts ⟨1, 0⟩ = .ok ep ∧
      ep.borrow? = .some (1, b1) ∧ endpointAccessCheck ep 1 = .ok () := ⟨_, rfl, rfl, rfl⟩
  obtain ⟨ep1, hRes1, hBor1, hChk1⟩ := hEp1
  have hEp2 : ∃ ep, resolveLiveMemEndpoint wState wState.frame.locals wBody.localDecls wLayouts ⟨2, 0⟩ = .ok ep ∧
      ep.borrow? = .some (2, b2) ∧ endpointAccessCheck ep 1 = .ok () ∧ rawPtrEndpointWritable ep = true ∧
      hasTreeReadUB wState.memory.borrows wState.memory.borrows wState.memory.activeProtectors
        b2.targetLocal (.some 2)
        (normalizeAccessBorrowProj ep.targetDecls ep.targetLayouts b2.targetLocal b2.targetProjection)
        ep.effOff 1 b2.targetFrameDepth = false ∧
      readRootAbstractBytes wState.memory ep =
        .some [.init 1 none, .init 2 none, .init 3 none, .init 4 none, .init 5 none, .init 6 none, .init 7 none, .init 8 none] ∧
      sliceAbstractBytes
        [.init 1 none, .init 2 none, .init 3 none, .init 4 none, .init 5 none, .init 6 none, .init 7 none, .init 8 none]
        ep.effOff 1 = .some [.init 1 none] := ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨ep2, hRes2, hBor2, hChk2, hWr2, hNoUb2, hRoot2, hSlice2⟩ := hEp2
  have hEp3 : ∃ ep, resolveLiveMemEndpoint wState wState.frame.locals wBody.localDecls wLayouts ⟨3, 0⟩ = .ok ep ∧
      ep.borrow? = .some (3, b3) ∧ endpointAccessCheck ep 1 = .ok () ∧ rawPtrEndpointWritable ep = true ∧
      borrowEntryOverlapsWrite b2
        (normalizeAccessBorrowProj ep.targetDecls ep.targetLayouts b3.targetLocal b3.targetProjection)
        ep.effOff 1 = true := ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨ep3, hRes3, hBor3, hChk3, hWr3, hOv3⟩ := hEp3
  have hRel1 : RelBorrowNode b1 wState.memory.activeProtectors ⟨.Disabled, true, .None⟩ false := ⟨rfl, rfl, rfl⟩
  have hRel2 : RelBorrowNode b2 wState.memory.activeProtectors ⟨.Frozen, true, .None⟩ true := ⟨rfl, rfl, rfl⟩
  have hRel3 : RelBorrowNode b3 wState.memory.activeProtectors ⟨.Unique, true, .None⟩ false := ⟨rfl, rfl, rfl⟩
  have h1 := (rawPtr_tb_access_ub_correspondence wState wState.frame.locals wBody.localDecls wLayouts 1 0 ep1 b1 hRes1 hBor1).1
    1 ⟨.Disabled, true, .None⟩ false hChk1 hRel1 rfl
  have h2 := (rawPtr_tb_access_ub_correspondence wState wState.frame.locals wBody.localDecls wLayouts 2 0 ep2 b2 hRes2 hBor2).2.1
    [.init 9 none] ⟨.Frozen, true, .None⟩ true hChk2 hWr2 hRel2 rfl
  have h3 := (rawPtr_tb_access_ub_correspondence wState wState.frame.locals wBody.localDecls wLayouts 3 0 ep3 b3 hRes3 hBor3).2.2.1
    [.init 9 none] b1 b2 [b3] ⟨.Unique, true, .None⟩ false b2 ⟨.Frozen, true, .None⟩
    hChk3 hWr3 rfl (by decide) rfl hRel3 (by simp [wState, b2]) rfl rfl hRel2 rfl rfl hOv3
  have h4 := (rawPtr_tb_access_ub_correspondence wState wState.frame.locals wBody.localDecls wLayouts 2 0 ep2 b2 hRes2 hBor2).2.2.2.1
    1 ⟨.Frozen, true, .None⟩ true
    [.init 1 none, .init 2 none, .init 3 none, .init 4 none, .init 5 none, .init 6 none, .init 7 none, .init 8 none]
    [.init 1 none] hChk2 hRel2 rfl hNoUb2 hRoot2 hSlice2
  obtain ⟨bs4, b2', loc4', tr4, hRd4, hLu4, hMiri4, hRel4'⟩ := h4
  let sUniq : MachineState := { wState with memory := { wState.memory with borrows := [b3], activeProtectors := [] } }
  have hEp5 : ∃ ep locs' mem', resolveLiveMemEndpoint sUniq sUniq.frame.locals wBody.localDecls wLayouts ⟨3, 0⟩ = .ok ep ∧
      ep.borrow? = .some (3, b3) ∧ endpointAccessCheck ep 1 = .ok () ∧ rawPtrEndpointWritable ep = true ∧
      readRootAbstractBytes
        { sUniq.memory with borrows := (invalidateConflictingBorrowsAtProj [b3] b3.targetLocal (.some 3)
            (normalizeAccessBorrowProj ep.targetDecls ep.targetLayouts b3.targetLocal b3.targetProjection)
            ep.effOff 1 b3.targetFrameDepth) } ep =
        .some [.init 1 none, .init 2 none, .init 3 none, .init 4 none, .init 5 none, .init 6 none, .init 7 none, .init 8 none] ∧
      writeAbstractBytesAt
        [.init 1 none, .init 2 none, .init 3 none, .init 4 none, .init 5 none, .init 6 none, .init 7 none, .init 8 none]
        ep.effOff [.init 9 none] =
        .some [.init 9 none, .init 2 none, .init 3 none, .init 4 none, .init 5 none, .init 6 none, .init 7 none, .init 8 none] ∧
      commitRootAbstractBytes
        { sUniq.memory with borrows := (invalidateConflictingBorrowsAtProj [b3] b3.targetLocal (.some 3)
            (normalizeAccessBorrowProj ep.targetDecls ep.targetLayouts b3.targetLocal b3.targetProjection)
            ep.effOff 1 b3.targetFrameDepth) }
        sUniq.frame.locals ep
        [.init 9 none, .init 2 none, .init 3 none, .init 4 none, .init 5 none, .init 6 none, .init 7 none, .init 8 none] =
        .ok (locs', mem') :=
    ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨ep5, locs5, mem5, hRes5, hBor5, hChk5, hWr5, hRoot5, hWrAt5, hCommit5⟩ := hEp5
  have hRel5 : RelBorrowNode b3 sUniq.memory.activeProtectors ⟨.Unique, true, .None⟩ false := ⟨rfl, rfl, rfl⟩
  have h5 := (rawPtr_tb_access_ub_correspondence sUniq sUniq.frame.locals wBody.localDecls wLayouts 3 0 ep5 b3 hRes5 hBor5).2.2.2.2
    [.init 9 none] ⟨.Unique, true, .None⟩ false
    [.init 1 none, .init 2 none, .init 3 none, .init 4 none, .init 5 none, .init 6 none, .init 7 none, .init 8 none]
    [.init 9 none, .init 2 none, .init 3 none, .init 4 none, .init 5 none, .init 6 none, .init 7 none, .init 8 none]
    locs5 mem5 hChk5 hWr5 hRel5 rfl rfl rfl hRoot5 hWrAt5 hCommit5
  obtain ⟨hWr5T, b3', loc5', tr5, hLu5, hMiri5, hRel5'⟩ := h5
  have hLift1 : evalTerminator wState
      (callTerm "core::ptr::read_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨1, 0⟩ 8) }]
        { local_ := 13, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub := by
    have hD : evalTerminator wState
        (callTerm "core::ptr::read_unaligned" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨1, 0⟩ 8) }]
          { local_ := 13, projection := [] } (.some 1))
        (.some wBody) =
      evalRawPtrLoadCall false false wState
        { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u8] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨1, 0⟩ 8) }]
        [.ptr ⟨1, 0⟩ 8] wState.frame.locals { local_ := 13, projection := [] } (.some 1) := rfl
    rw [hD]; unfold evalRawPtrLoadCall
    simp only [show isNullThinPtr wState.memory (layoutPointerBytes wLayouts) (.ptr ⟨1, 0⟩ 8) = .some false from rfl,
      show resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨1, 0⟩ 8) }]
        (.uint .u8) = { kind := .uint .u8, layoutIdx := 1 } from rfl,
      show isUninhabitedTy wBody.localDecls wLayouts 8
        { kind := .uint .u8, layoutIdx := 1 } = false from rfl,
      show resolveRawPtrElemLayout? wBody.localDecls wLayouts (.uint .u8)
        { kind := .uint .u8, layoutIdx := 1 } = .some (1, 1) from rfl,
      show Nat.ble 1 (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1) = true from rfl,
      show Nat.beq 1 0 = false from rfl, Bool.not_false,
      show checkRawPtrAccessAligned wState wState.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨1, 0⟩ 8) 1 true = .ok () from rfl,
      show rawPtrIntAddrAccessStep? false wState.memory (layoutPointerBytes wLayouts) (.ptr ⟨1, 0⟩ 8) = .none from rfl,
      h1.1]
  have hLift2 : evalTerminator wState
      (callTerm "core::ptr::write_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨2, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub := by
    have hD : evalTerminator wState
        (callTerm "core::ptr::write_unaligned" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨2, 0⟩ 8) },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) =
      evalRawPtrStoreCall false false wState
        { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u8] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨2, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        [.ptr ⟨2, 0⟩ 8, .scalar ⟨9, 1⟩] wState.frame.locals { local_ := 1, projection := [] } (.some 1) := rfl
    rw [hD]; unfold evalRawPtrStoreCall
    simp only [show isNullThinPtr wState.memory (layoutPointerBytes wLayouts) (.ptr ⟨2, 0⟩ 8) = .some false from rfl,
      show resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨2, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        (.uint .u8) = { kind := .uint .u8, layoutIdx := 1 } from rfl,
      show isUninhabitedTy wBody.localDecls wLayouts 8
        { kind := .uint .u8, layoutIdx := 1 } = false from rfl,
      show resolveRawPtrElemLayout? wBody.localDecls wLayouts (.uint .u8)
        { kind := .uint .u8, layoutIdx := 1 } = .some (1, 1) from rfl,
      show Nat.ble 1 (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1) = true from rfl,
      show Nat.beq 1 0 = false from rfl, Bool.not_false,
      show encodeRawPtrStoreValue wState.memory wBody.localDecls wLayouts
        { kind := .uint .u8, layoutIdx := 1 } 1 (.scalar ⟨9, 1⟩) = .ok [.init 9 none] from rfl,
      show checkRawPtrAccessAligned wState wState.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨2, 0⟩ 8) 1 true = .ok () from rfl,
      show rawPtrIntAddrAccessStep? false wState.memory (layoutPointerBytes wLayouts) (.ptr ⟨2, 0⟩ 8) = .none from rfl,
      h2.1]
  have hLift3 : evalTerminator wState
      (callTerm "core::ptr::write_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub := by
    have hD : evalTerminator wState
        (callTerm "core::ptr::write_unaligned" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) =
      evalRawPtrStoreCall false false wState
        { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u8] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        [.ptr ⟨3, 0⟩ 8, .scalar ⟨9, 1⟩] wState.frame.locals { local_ := 1, projection := [] } (.some 1) := rfl
    rw [hD]; unfold evalRawPtrStoreCall
    simp only [show isNullThinPtr wState.memory (layoutPointerBytes wLayouts) (.ptr ⟨3, 0⟩ 8) = .some false from rfl,
      show resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        (.uint .u8) = { kind := .uint .u8, layoutIdx := 1 } from rfl,
      show isUninhabitedTy wBody.localDecls wLayouts 8
        { kind := .uint .u8, layoutIdx := 1 } = false from rfl,
      show resolveRawPtrElemLayout? wBody.localDecls wLayouts (.uint .u8)
        { kind := .uint .u8, layoutIdx := 1 } = .some (1, 1) from rfl,
      show Nat.ble 1 (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1) = true from rfl,
      show Nat.beq 1 0 = false from rfl, Bool.not_false,
      show encodeRawPtrStoreValue wState.memory wBody.localDecls wLayouts
        { kind := .uint .u8, layoutIdx := 1 } 1 (.scalar ⟨9, 1⟩) = .ok [.init 9 none] from rfl,
      show checkRawPtrAccessAligned wState wState.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨3, 0⟩ 8) 1 true = .ok () from rfl,
      show rawPtrIntAddrAccessStep? false wState.memory (layoutPointerBytes wLayouts) (.ptr ⟨3, 0⟩ 8) = .none from rfl,
      h3.1]
  have hLift4 : ∃ sRd,
      evalTerminator wState
        (callTerm "core::ptr::read_unaligned" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨2, 0⟩ 8) }]
          { local_ := 13, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step sRd ∧
      sRd.memory.borrows = bs4 ∧
      sRd.memory.activeProtectors = wState.memory.activeProtectors ∧
      get? sRd.frame.locals 13 = .some (.init (.scalar ⟨1, 1⟩)) := by
    have hD : evalTerminator wState
        (callTerm "core::ptr::read_unaligned" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨2, 0⟩ 8) }]
          { local_ := 13, projection := [] } (.some 1))
        (.some wBody) =
      evalRawPtrLoadCall false false wState
        { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u8] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨2, 0⟩ 8) }]
        [.ptr ⟨2, 0⟩ 8] wState.frame.locals { local_ := 13, projection := [] } (.some 1) := rfl
    have hRd4C : ∃ bs4c sRd,
        readRawPtrEndpointBytes wState wState.frame.locals wBody.localDecls wLayouts ⟨2, 0⟩ 1 =
          .ok (bs4c, [.init 1 none]) ∧
        let memAfterRead := { wState.memory with borrows := bs4c }
        decodeRawPtrLoadValue wState.memory wBody.localDecls wLayouts { kind := .uint .u8, layoutIdx := 1 }
          [.init 1 none] = .ok (.scalar ⟨1, 1⟩) ∧
        writeRawPtrIntrinsicReturn { wState with memory := memAfterRead } wBody.localDecls wLayouts
          wState.frame.locals { local_ := 13, projection := [] } (.some 1) (.scalar ⟨1, 1⟩) =
          MirStepNode.step sRd ∧
        sRd.memory.borrows = bs4c ∧
        sRd.memory.activeProtectors = wState.memory.activeProtectors ∧
        get? sRd.frame.locals 13 = .some (.init (.scalar ⟨1, 1⟩)) :=
      ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨bs4c, sRd, hRd4cEq, hDec4c, hRet4c, hBor4c, hProt4c, hLoc13c⟩ := hRd4C
    have hPair := hRd4.symm.trans hRd4cEq
    injection hPair with hPairEq
    have hBsEq : bs4 = bs4c := congrArg Prod.fst hPairEq
    refine ⟨sRd, ?_, by rw [hBsEq]; exact hBor4c, hProt4c, hLoc13c⟩
    rw [hD]; unfold evalRawPtrLoadCall
    simp only [show isNullThinPtr wState.memory (layoutPointerBytes wLayouts) (.ptr ⟨2, 0⟩ 8) = .some false from rfl,
      show resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨2, 0⟩ 8) }]
        (.uint .u8) = { kind := .uint .u8, layoutIdx := 1 } from rfl,
      show isUninhabitedTy wBody.localDecls wLayouts 8
        { kind := .uint .u8, layoutIdx := 1 } = false from rfl,
      show resolveRawPtrElemLayout? wBody.localDecls wLayouts (.uint .u8)
        { kind := .uint .u8, layoutIdx := 1 } = .some (1, 1) from rfl,
      show Nat.ble 1 (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1) = true from rfl,
      show Nat.beq 1 0 = false from rfl, Bool.not_false,
      show checkRawPtrAccessAligned wState wState.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨2, 0⟩ 8) 1 true = .ok () from rfl,
      show rawPtrIntAddrAccessStep? false wState.memory (layoutPointerBytes wLayouts) (.ptr ⟨2, 0⟩ 8) = .none from rfl,
      hRd4, hBsEq, hDec4c, hRet4c]
  obtain ⟨sRd, hTerm4, hRdBor4, hRdProt4, hRdLoc4⟩ := hLift4
  have hLift5 : ∃ sWr,
      evalTerminator sUniq
        (callTerm "core::ptr::write_unaligned" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step sWr ∧
      sWr.memory = mem5 ∧
      get? sWr.frame.locals 6 = .some (.init (.aggregate 0
        [.scalar ⟨9, 1⟩, .scalar ⟨2, 1⟩, .scalar ⟨3, 1⟩, .scalar ⟨4, 1⟩,
         .scalar ⟨5, 1⟩, .scalar ⟨6, 1⟩, .scalar ⟨7, 1⟩, .scalar ⟨8, 1⟩])) := by
    have hD : evalTerminator sUniq
        (callTerm "core::ptr::write_unaligned" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) =
      evalRawPtrStoreCall false false sUniq
        { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u8] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        [.ptr ⟨3, 0⟩ 8, .scalar ⟨9, 1⟩] sUniq.frame.locals { local_ := 1, projection := [] } (.some 1) := rfl
    have hWr5C : ∃ locs5c mem5c sWr,
        writeRawPtrEndpointBytes sUniq sUniq.frame.locals wBody.localDecls wLayouts ⟨3, 0⟩ [.init 9 none] =
          .ok (locs5c, mem5c) ∧
        writeRawPtrIntrinsicReturn { sUniq with memory := mem5c } wBody.localDecls wLayouts locs5c
          { local_ := 1, projection := [] } (.some 1) .unit = MirStepNode.step sWr ∧
        sWr.memory = mem5c ∧
        get? sWr.frame.locals 6 = .some (.init (.aggregate 0
          [.scalar ⟨9, 1⟩, .scalar ⟨2, 1⟩, .scalar ⟨3, 1⟩, .scalar ⟨4, 1⟩,
           .scalar ⟨5, 1⟩, .scalar ⟨6, 1⟩, .scalar ⟨7, 1⟩, .scalar ⟨8, 1⟩])) :=
      ⟨_, _, _, rfl, rfl, rfl, rfl⟩
    obtain ⟨locs5c, mem5c, sWr, hWr5cEq, hRet5c, hMem5c, hLoc6c⟩ := hWr5C
    have hPair := hWr5T.symm.trans hWr5cEq
    injection hPair with hPairEq
    have hLocsEq : locs5 = locs5c := congrArg Prod.fst hPairEq
    have hMemEq : mem5 = mem5c := congrArg Prod.snd hPairEq
    refine ⟨sWr, ?_, by rw [hMemEq]; exact hMem5c, hLoc6c⟩
    rw [hD]; unfold evalRawPtrStoreCall
    simp only [show isNullThinPtr sUniq.memory (layoutPointerBytes wLayouts) (.ptr ⟨3, 0⟩ 8) = .some false from rfl,
      show resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        (.uint .u8) = { kind := .uint .u8, layoutIdx := 1 } from rfl,
      show isUninhabitedTy wBody.localDecls wLayouts 8
        { kind := .uint .u8, layoutIdx := 1 } = false from rfl,
      show resolveRawPtrElemLayout? wBody.localDecls wLayouts (.uint .u8)
        { kind := .uint .u8, layoutIdx := 1 } = .some (1, 1) from rfl,
      show Nat.ble 1 (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1) = true from rfl,
      show Nat.beq 1 0 = false from rfl, Bool.not_false,
      show encodeRawPtrStoreValue sUniq.memory wBody.localDecls wLayouts
        { kind := .uint .u8, layoutIdx := 1 } 1 (.scalar ⟨9, 1⟩) = .ok [.init 9 none] from rfl,
      show checkRawPtrAccessAligned sUniq sUniq.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨3, 0⟩ 8) 1 true = .ok () from rfl,
      show rawPtrIntAddrAccessStep? false sUniq.memory (layoutPointerBytes wLayouts) (.ptr ⟨3, 0⟩ 8) = .none from rfl,
      hWr5T, hLocsEq, hMemEq, hRet5c]
  obtain ⟨sWr, hTerm5, hWrMem5, hWrLoc5⟩ := hLift5
  exact ⟨⟨b1, b2, b3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hRel1, hRel2, hRel3,
    h1.1, h1.2, h2.1, h2.2, h3.1, h3.2.1, h3.2.2, ⟨bs4, b2', loc4', tr4, hRd4, hLu4, hMiri4, hRel4'⟩⟩,
    hLift1, hLift2, hLift3,
    ⟨sRd, bs4, b2', loc4', tr4, hRd4, hLu4, hTerm4, hRdBor4, hRdLoc4, hMiri4, by rw [hRdProt4]; exact hRel4'⟩,
    ⟨sWr, locs5, mem5, b3', loc5', tr5, hWr5T, hLu5, hTerm5, hWrMem5, hWrLoc5, hMiri5, hRel5'⟩⟩

/-- End-to-end `MaybeUninit<u32>` (`[0x42, U, U, U]`) partial-init witness (`wBody` global `109`,
local `4` / layout `9`), linked via `RelGlobalAlloc` to unmodified `Miri.Memory.Allocation`
(`fromBytes #[0x42, 0, 0, 0]` + `writeUninit (allocRange 1 3) 8`):
- Trusted `read_unaligned::<MaybeUninit<u32>>` succeeds (no false UB on partial-init union!);
- Trusted `volatile_load::<u32>` on the SAME global `109` faults `.fail .ub`;
- Related Miri `Allocation` accepts `readScalar` at `[0, 1)` (`0x42u8`) and rejects `readScalar` at
  `[0, 4)` with `.invalidUninitBytes`! -/
theorem w_maybeuninit_partial_init_union :
    ∃ (a0 a1 : Allocation AnnealProv Unit) (s1 : MachineState),
      Allocation.fromBytes #[0x42, 0, 0, 0] lmAlign4 .Mut = .ok a0 ∧
      Allocation.writeUninit (allocRange (Miri.ABI.Size.ofBytes 1) (Miri.ABI.Size.ofBytes 3))
        (Miri.ABI.Size.ofBytes 8) a0 = .ok () a1 ∧
      lookupGlobalAlloc wState.memory.globals 109 = .some wGa109 ∧
      RelGlobalAlloc wGa109 0x1000 wAid109 a1 ∧
      evalTerminator wState
        (callTerm "core::ptr::read_unaligned" [.adt "lm::MaybeUninitU32" []]
          [.copy { local_ := 12, projection := [] }]
          { local_ := 4, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_load" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨109, 0⟩ 8) }]
          { local_ := 0, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.fail .ub ∧
      a1.readScalar annealTargetDataLayout (allocRange (Miri.ABI.Size.ofBytes 0) (Miri.ABI.Size.ofBytes 1)) false =
        .ok (Scalar.fromScalarInt (ScalarInt.ofUInt8 0x42)) ∧
      (∃ bad, a1.readScalar annealTargetDataLayout (allocRange (Miri.ABI.Size.ofBytes 0) (Miri.ABI.Size.ofBytes 4)) false =
        .error (.invalidUninitBytes bad)) ∧
      Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) () "volatile_load" #[]
        #[vgPtrOp annealTargetDataLayout .u8 wAid109 0x1000] (.ret LMUintTy.u8.miriLayout) (some 1)
        ⟨a1, wAid109, 0x1000, none, none⟩ =
        .ok true ⟨a1, wAid109, 0x1000, some (Scalar.fromScalarInt (ScalarInt.ofUInt8 0x42)), some 1⟩ ∧
      Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) () "volatile_load" #[]
        #[vgPtrOp annealTargetDataLayout .u32 wAid109 0x1000] (.ret LMUintTy.u32.miriLayout) (some 1)
        ⟨a1, wAid109, 0x1000, none, none⟩ =
        .error (.undefinedBehavior "reading uninitialized bytes") ⟨a1, wAid109, 0x1000, none, none⟩ := by
  obtain ⟨a0, a1, hFrom, hUninit, hSz, hLen, hMut, hProv, hm0, hm1, hm2, hm3, hb0, hr1, hr4⟩ :=
    miri_partial_init_maybeuninit_u32_alloc
  have hRel109 : RelGlobalAlloc wGa109 0x1000 wAid109 a1 := by
    refine ⟨rfl, rfl, by simp [wGa109, hMut], by rw [hSz]; rfl, by rw [hLen]; rfl,
      by decide, by decide, by decide, hProv, ?_, ?_, rfl⟩
    · intro i hi
      match i, hi with
      | 0, _ => exact hm0
      | 1, _ => exact hm1
      | 2, _ => exact hm2
      | 3, _ => exact hm3
    · intro i hi b hG
      match i, hi with
      | 0, _ =>
        have hEq : b = 0x42 := by simp [wGa109] at hG; exact hG.symm
        subst hEq; exact hb0
      | 1, _ => simp [wGa109] at hG
      | 2, _ => simp [wGa109] at hG
      | 3, _ => simp [wGa109] at hG
  have hStep : ∃ s1,
      evalTerminator wState
        (callTerm "core::ptr::read_unaligned" [.adt "lm::MaybeUninitU32" []]
          [.copy { local_ := 12, projection := [] }]
          { local_ := 4, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 := by
    refine ⟨?s1, ?h1⟩
    case h1 => rfl
  obtain ⟨s1, hs1⟩ := hStep
  have hEvalU8 : Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) ()
      "volatile_load" #[] #[vgPtrOp annealTargetDataLayout .u8 wAid109 0x1000] (.ret LMUintTy.u8.miriLayout) (some 1)
      ⟨a1, wAid109, 0x1000, none, none⟩ =
      .ok true ⟨a1, wAid109, 0x1000, some (Scalar.fromScalarInt (ScalarInt.ofUInt8 0x42)), some 1⟩ := by
    rw [miri_intrinsics_eval_volatile_load]
    simp only [volatileGlobalIntrinsicHooks, vgPtrOp, vgCheckAlign_eq, vgResolveOffset,
      vg_scalar_fromPointer_toPointer, Miri.Interpreter.Immediate.toScalar,
      LMUintTy.ptrLayout, LMUintTy.ptrTyId, LMUintTy.miriLayout, scalarLayoutData,
      translateSizeBytes, show translateAlignBytes 1 = ⟨0⟩ by decide,
      bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, throw, throwThe,
      MonadExceptOf.throw, 
      show (Miri.ABI.Size.ofBytes 0x1000).bytes = 0x1000 from rfl,
      show Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes 0x1000) ⟨0⟩ = .ok true by decide,
      show ((0x1000 : UInt64) == 0) = false from rfl,
      show ((0x1000 : UInt64) < 0x1000) ↔ False by decide,
      show (0x1000 : UInt64) - 0x1000 = UInt64.ofNat 0 from rfl,
      show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hr1]
  have hEvalU32 : Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) ()
      "volatile_load" #[] #[vgPtrOp annealTargetDataLayout .u32 wAid109 0x1000] (.ret LMUintTy.u32.miriLayout) (some 1)
      ⟨a1, wAid109, 0x1000, none, none⟩ =
      .error (.undefinedBehavior "reading uninitialized bytes") ⟨a1, wAid109, 0x1000, none, none⟩ := by
    obtain ⟨bad, hBad⟩ := hr4
    rw [miri_intrinsics_eval_volatile_load]
    simp only [volatileGlobalIntrinsicHooks, vgPtrOp, vgCheckAlign_eq, vgResolveOffset,
      vg_scalar_fromPointer_toPointer, Miri.Interpreter.Immediate.toScalar,
      LMUintTy.ptrLayout, LMUintTy.ptrTyId, LMUintTy.miriLayout, scalarLayoutData,
      translateSizeBytes, show translateAlignBytes 4 = ⟨2⟩ by decide,
      bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, throw, throwThe,
      MonadExceptOf.throw, 
      show (Miri.ABI.Size.ofBytes 0x1000).bytes = 0x1000 from rfl,
      show Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes 0x1000) ⟨2⟩ = .ok true by decide,
      show ((0x1000 : UInt64) == 0) = false from rfl,
      show ((0x1000 : UInt64) < 0x1000) ↔ False by decide,
      show (0x1000 : UInt64) - 0x1000 = UInt64.ofNat 0 from rfl,
      show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 4 = 4 from rfl,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hBad, vgAllocErrToStepError]
  exact ⟨a0, a1, s1, hFrom, hUninit, rfl, hRel109, hs1, rfl, hr1, hr4, hEvalU8, hEvalU32⟩

theorem w_ptr_byte_unaligned_static_mut :
    (∃ s1 s2,
      evalTerminator wState
        (callTerm "core::ptr::write_unaligned" [.rawPtr .not (.uint .u32)]
          [.copy { local_ := 10, projection := [] },
           .constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 },
                       val := .scalar (.ptr ⟨100, 4⟩ 8) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [.rawPtr .not (.uint .u32)]
          [.copy { local_ := 10, projection := [] }]
          { local_ := 5, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 5 = .some (.init (.ptr ⟨100, 4⟩ 8))) ∧
    trRead (PtrByteCoherenceLM.V06.trEntriesAt pvRt 1 (encodePtrBytes 4 8 100 0)) 1 8 =
      .ok (some (pvRt 100 0)) ∧
    trRead (PtrByteCoherenceLM.V06.trEntriesAt pvCt 1 (encodePtrBytes 4 8 100 0)) 1 8 =
      .ok (some (pvCt 100 0)) := by
  refine ⟨?c1,
    (ptr_byte_unaligned_coherence_correspondence 1 4 100 0 (by decide) (by decide) (by decide)).2.1,
    (ptr_byte_unaligned_coherence_correspondence 1 4 100 0 (by decide) (by decide) (by decide)).2.2⟩
  case c1 =>
    refine ⟨?s1, ?s2, ?h1, ?h2, ?h3⟩
    case h1 => rfl
    case h2 => rfl
    case h3 => rfl

/-- Concrete non-vacuity instantiations of EVERY universal theorem in `V06`
(`wrappingRangeContains_iff_miri`, `isizeMax_overflow_iff_miri_{64,32}`,
`uninhabited_never_correspondence`, `option_bool_invalid_niche_correspondence`,
`immutable_static_write_correspondence`, `ptr_byte_unaligned_coherence_correspondence`,
and `miri_readDiscriminant_sparse_enum`; `sim_volatile_*` are instantiated in
`w_static_mut_volatile_store_then_load`, `w_volatile_copy_overlap_and_nonoverlapping_ub`,
and `w_volatile_set_and_isize_overflow_ub`), plus P0-1 `Option<bool>` (`3u8`) and `Sparse` (`1u8`)
invalid-tag `evalTerminator` UB witnesses. -/
theorem w_uninhabited_and_invalid_niche_and_non_vacuity :
    evalTerminator wState
      (callTerm "core::ptr::read_unaligned" [.adt "lm::OptionBool" []]
        [.copy { local_ := 8, projection := [] }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      (callTerm "core::ptr::read_unaligned" [.adt "lm::Sparse" []]
        [.copy { local_ := 9, projection := [] }]
        { local_ := 3, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    Discriminant.readDiscriminant (sparseDiscriminantHooks [0, 2]) ()
      ⟨.immediate (.scalar (Scalar.fromScalarInt (ScalarInt.ofUInt8 1))), vgSparseEnumLayout⟩ () =
      .error (.undefinedBehavior "InvalidTag(no declared discriminant)") () ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.never]
        [.constant { ty := { kind := .rawPtr .not .never, layoutIdx := 14 }, val := .scalar (.ptr ⟨100, 0⟩ 8) }]
        { local_ := 2, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    -- Concrete instantiation of `uninhabited_never_correspondence`
    (evalRawPtrLoadCall true true wState { defPath := "core::intrinsics::volatile_load", typeArgs := [.never] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not .never, layoutIdx := 14 }, val := .scalar (.ptr ⟨100, 0⟩ 8) }]
        [.ptr ⟨100, 0⟩ 8] wState.frame.locals { local_ := 2, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
     evalRawPtrStoreCall true true wState { defPath := "core::intrinsics::volatile_store", typeArgs := [.never] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut .never, layoutIdx := 14 }, val := .scalar (.ptr ⟨100, 0⟩ 8) }]
        [.ptr ⟨100, 0⟩ 8, .unit] wState.frame.locals { local_ := 1, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
     Validity.checkPrimitive (Prov := Provenance) (MachineError := Unit) (HookState := Unit)
        .never ⟨Miri.ABI.Size.ZERO, ⟨0, 0⟩⟩ (Scalar.fromScalarInt (ScalarInt.ofUInt8 0))
        (fun _ s => .ok false s) () = .error (.failure .neverValue) ()) ∧
    -- Concrete instantiation of `immutable_static_write_correspondence`
    (∃ aRO : Allocation AnnealProv Unit,
      writeRawPtrEndpointBytes
        { frame := { blockIdx := 0, stmtIdx := 0, locals := [] },
          memory := { emptyMemory with globals := [wGa101] } }
        [] [] wLayouts ⟨101, 0⟩ [.init 7 none] = .ub ∧
      Allocation.writeScalar annealTargetDataLayout
        (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 1))
        (Scalar.fromScalarInt (ScalarInt.ofUInt8 7)) aRO = .error .readOnlyAllocation aRO) ∧
    -- Concrete instantiations of `wrappingRangeContains_iff_miri` & `option_bool_invalid_niche_correspondence`
    (wrappingRangeContains ⟨0, 2⟩ 3 = false ∧
     Miri.ABI.WrappingRange.contains ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 2⟩ (BitVec.ofNat 128 3) = false) ∧
    (Validity.checkScalar (Prov := Provenance) (MachineError := Unit) (HookState := Unit)
        ⟨Miri.ABI.Size.ofBytes 1, ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 2⟩⟩
        (Scalar.fromScalarInt (ScalarInt.ofUInt8 3))
        (fun _ s => .ok false s) () =
      .error (.failure (.invalidScalarBits (BitVec.ofNat 128 3)
        ⟨Miri.ABI.Size.ofBytes 1, ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 2⟩⟩)) ()) ∧
    Discriminant.readDiscriminant (sparseDiscriminantHooks [0, 1]) ()
      ⟨.immediate (.scalar (Scalar.fromScalarInt (ScalarInt.ofUInt8 3))), vgOptionBoolNicheLayout⟩ () =
      .error (.undefinedBehavior "InvalidTag(outside valid range)") () := by
  obtain ⟨aRO, _, _, hRelRO⟩ := rel_wGa101
  have hUninh := uninhabited_never_correspondence (Prov := Provenance) (MachineError := Unit) (HookState := Unit)
    true true wState { defPath := "core::intrinsics::volatile_load", typeArgs := [.never] } wBody.localDecls wLayouts
    [.constant { ty := { kind := .rawPtr .not .never, layoutIdx := 14 }, val := .scalar (.ptr ⟨100, 0⟩ 8) }]
    (.ptr ⟨100, 0⟩ 8) .unit wState.frame.locals { local_ := 2, projection := [] } (.some 1)
    ⟨Miri.ABI.Size.ZERO, ⟨0, 0⟩⟩ rfl (Scalar.fromScalarInt (ScalarInt.ofUInt8 0))
    (fun _ s => .ok false s) () rfl rfl
  have hUninhStore := (uninhabited_never_correspondence (Prov := Provenance) (MachineError := Unit) (HookState := Unit)
    true true wState { defPath := "core::intrinsics::volatile_store", typeArgs := [.never] } wBody.localDecls wLayouts
    [.constant { ty := { kind := .rawPtr .mut .never, layoutIdx := 14 }, val := .scalar (.ptr ⟨100, 0⟩ 8) }]
    (.ptr ⟨100, 0⟩ 8) .unit wState.frame.locals { local_ := 1, projection := [] } (.some 1)
    ⟨Miri.ABI.Size.ZERO, ⟨0, 0⟩⟩ rfl (Scalar.fromScalarInt (ScalarInt.ofUInt8 0))
    (fun _ s => .ok false s) () rfl rfl).2.1
  have hRO := immutable_static_write_correspondence wGa101 0x1000 wAid101 aRO hRelRO rfl
    [.init 7 none] (by decide) (by decide) 7 (Scalar.fromScalarInt (ScalarInt.ofUInt8 7))
  have hOpt := option_bool_invalid_niche_correspondence (Prov := Provenance) (MachineError := Unit)
    (HookState := Unit) 3 (by decide) (fun _ s => .ok false s) ()
  exact ⟨rfl, rfl, miri_readDiscriminant_sparse_enum.2.2.1, rfl,
    ⟨hUninh.1, hUninhStore, hUninh.2.2⟩,
    ⟨aRO, hRO.1, hRO.2.1⟩,
    ⟨rfl, rfl⟩, hOpt.2.1, hOpt.2.2⟩

/-- Documented scoped divergences (`DIV-LM-VOLATILE-MMIO`, `DIV-LM-GLOBAL-DEREF-RETURN`,
`DIV-LM-PAYLOAD-MULTI-VARIANT`, `DIV-LM-VOLATILE-SET-ZERO-NULL`, and `DIV-LM-VOLATILE-SET-ALIGN`
for BOTH `count = 0` AND `count = 1`). -/
theorem w_divergences :
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0x1000, 8⟩) }]
        { local_ := 0, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.unsupported ∧
    evalTerminator wState
      (callTerm "core::ptr::read_unaligned" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0x1000, 8⟩) }]
        { local_ := 0, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [.copy { local_ := 7, projection := [] }]
        { local_ := 7, projection := [.deref] } (.some 1))
      (.some wBody) = MirStepNode.unsupported ∧
    evalTerminator wState
      (callTerm "core::ptr::read_unaligned" [.adt "lm::OptionBool" []]
        [.constant { ty := { kind := .rawPtr .not (.adt "lm::OptionBool" []), layoutIdx := 10 },
                     val := .scalar (.ptr ⟨108, 0⟩ 8) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.unsupported ∧
    -- DIV-LM-VOLATILE-SET-ZERO-NULL: Trusted .fail .ub vs Miri size-0 no-op .ok true on null
    (evalTerminator wState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
     ∃ a0 : Allocation AnnealProv Unit,
       RelGlobalAlloc wGa100 0x1000 wAid100 a0 ∧
       Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) () "volatile_set_memory" #[]
         #[vgRawAddrOp annealTargetDataLayout .u32 0, vgU8Op 0, vgUsizeOp annealTargetDataLayout 0]
         (.ret vgUnitLayout) (some 1) ⟨a0, wAid100, 0x1000, none, none⟩ =
         .ok true ⟨a0, wAid100, 0x1000, none, some 1⟩) ∧
    -- DIV-LM-VOLATILE-SET-ALIGN (count = 0 AND count = 1): Trusted .fail .ub vs Miri .ok true (writeBytes does not checkAlign)
    (evalTerminator wState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0x55, 1⟩) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨1, 8⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
     ∃ (a0 : Allocation AnnealProv Unit) (st1 st0_ : VolatileGlobalState),
       RelGlobalAlloc wGa102 0x1000 wAid102 a0 ∧
       Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) () "volatile_set_memory" #[]
         #[vgPtrOp annealTargetDataLayout .u32 wAid102 0x1001, vgU8Op 0x55, vgUsizeOp annealTargetDataLayout 0]
         (.ret vgUnitLayout) (some 1) ⟨a0, wAid102, 0x1000, none, none⟩ = .ok true st0_ ∧
       Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) () "volatile_set_memory" #[]
         #[vgPtrOp annealTargetDataLayout .u32 wAid102 0x1001, vgU8Op 0x55, vgUsizeOp annealTargetDataLayout 1]
         (.ret vgUnitLayout) (some 1) ⟨a0, wAid102, 0x1000, none, none⟩ = .ok true st1) := by
  obtain ⟨a100, _, _, hRel100⟩ := rel_wGa100
  obtain ⟨a102, _, hMask102, hRel102⟩ := rel_wGa102
  have hNull0 := (miri_copyWith_zero_count_misaligned_and_null_ub ⟨a100, wAid100, 0x1000, none, none⟩ false 0x1000 0x1000).2.2.2.1
  have hMis0 : Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) () "volatile_set_memory" #[]
      #[vgPtrOp annealTargetDataLayout .u32 wAid102 0x1001, vgU8Op 0x55, vgUsizeOp annealTargetDataLayout 0]
      (.ret vgUnitLayout) (some 1) ⟨a102, wAid102, 0x1000, none, none⟩ =
      .ok true ⟨a102, wAid102, 0x1000, none, some 1⟩ := by
    rw [miri_intrinsics_eval_volatile_set_memory]
    unfold Intrinsics.writeBytes
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.pointer,
      Miri.Interpreter.Intrinsics.scalar, Miri.Interpreter.Intrinsics.usize]
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.scalar]
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.liftResult,
      Miri.Interpreter.Intrinsics.ub]
    simp only [volatileGlobalIntrinsicHooks, vgPtrOp, vgU8Op, vgUsizeOp, vgPtrSizedScalarInt,
      LMUintTy.ptrLayout, LMUintTy.ptrTyId, LMUintTy.miriLayout, scalarLayoutData,
      translateSizeBytes, translateAlignBytes, vgUsizeLayout,
      bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, Except.bind, Except.pure, Except.mapError,
      Miri.Interpreter.Immediate.toScalar, Miri.Memory.Scalar.toTargetUsize,
      Miri.Memory.Scalar.toUInt8, Miri.Memory.Scalar.toUInt, Miri.Memory.Scalar.toBits,
      Miri.Memory.Scalar.toScalarInt, Miri.Memory.Scalar.tryToScalarInt,
      Miri.Memory.ScalarInt.toBits, Miri.Memory.ScalarInt.ofUInt8, Miri.Memory.ScalarInt.ofUInt64,
      Miri.Memory.Scalar.toPointer, Miri.Memory.Scalar.toBitsOrPtrInternal,
      Miri.Memory.Pointer.withOptionalProvenance, Miri.Memory.Scalar.fromPointer, Miri.Memory.Scalar.fromScalarInt,
      Miri.Memory.ScalarInt.size,
      show Miri.ABI.Size.fromBits Miri.ABI.PointerWidth.w64.bits = Miri.ABI.Size.ofBytes 8 from rfl,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Miri.Interpreter.IntegerOps.computeSizeInBytes, annealTargetDataLayout, lmIsizeMax64]
    rfl
  obtain ⟨a102', hWr102, _⟩ := (vg_writeRepeatedByte_spec a102 1 0x55 4
    (by rw [hRel102.2.2.2.1, hRel102.2.2.2.2.1]) hRel102.2.2.2.2.2.2.2.2.1 hMask102 (by decide)).2.2.2
    (by rw [hRel102.2.2.2.1]; decide) (by decide) (hRel102.mut_iff.1 rfl)
  have hMis1 : Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) () "volatile_set_memory" #[]
      #[vgPtrOp annealTargetDataLayout .u32 wAid102 0x1001, vgU8Op 0x55, vgUsizeOp annealTargetDataLayout 1]
      (.ret vgUnitLayout) (some 1) ⟨a102, wAid102, 0x1000, none, none⟩ =
      .ok true ⟨a102', wAid102, 0x1000, none, some 1⟩ := by
    rw [miri_intrinsics_eval_volatile_set_memory]
    unfold Intrinsics.writeBytes
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.pointer,
      Miri.Interpreter.Intrinsics.scalar, Miri.Interpreter.Intrinsics.usize]
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.scalar]
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.liftResult,
      Miri.Interpreter.Intrinsics.ub]
    simp only [volatileGlobalIntrinsicHooks, vgPtrOp, vgU8Op, vgUsizeOp, vgPtrSizedScalarInt, vgResolveOffset,
      LMUintTy.ptrLayout, LMUintTy.ptrTyId, LMUintTy.miriLayout, scalarLayoutData,
      translateSizeBytes, show translateAlignBytes 4 = { pow2 := 2 } by decide, vgUsizeLayout,
      vg_scalar_fromPointer_toPointer, Miri.Memory.Scalar.fromScalarInt,
      bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, throw, throwThe,
      MonadExceptOf.throw, Except.bind, Except.pure, Except.mapError,
      Miri.Interpreter.Immediate.toScalar, Miri.Memory.Scalar.toTargetUsize,
      Miri.Memory.Scalar.toUInt8, Miri.Memory.Scalar.toUInt, Miri.Memory.Scalar.toBits,
      Miri.Memory.Scalar.toScalarInt, Miri.Memory.Scalar.tryToScalarInt,
      Miri.Memory.ScalarInt.toBits, Miri.Memory.ScalarInt.ofUInt8, Miri.Memory.ScalarInt.ofUInt64,
      Miri.Memory.ScalarInt.size,
      show Miri.ABI.Size.fromBits Miri.ABI.PointerWidth.w64.bits = Miri.ABI.Size.ofBytes 8 from rfl,
      show ((Miri.ABI.Size.ofBytes 8).bytes == 0) = false from rfl,
      show ((Miri.ABI.Size.ofBytes 1).bytes == 0) = false from rfl,
      show (BitVec.ofNat 128 (UInt8.toNat 0x55)).toNat = 0x55 by decide,
      show (BitVec.ofNat 128 (UInt64.toNat 1)).toNat = 1 by decide,
      show ¬ ((1 : Nat) > 18446744073709551615) by decide,
      show IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat 4)) (UInt64.ofNat 1) lmIsizeMax64 =
        some (Miri.ABI.Size.ofBytes (UInt64.ofNat 4)) by decide,
      show (Miri.ABI.Size.ofBytes 0x1001).bytes = 0x1001 from rfl,
      show (Miri.ABI.Size.ofBytes (UInt64.ofNat 4)).bytes = UInt64.ofNat 4 from rfl,
      show ((UInt64.ofNat 4 : UInt64) == 0) = false from rfl,
      show ((0x1001 : UInt64) == 0) = false from rfl,
      show ((0x1001 : UInt64) < 0x1000) ↔ False by decide,
      show (0x1001 : UInt64) - 0x1000 = UInt64.ofNat 1 from rfl,
      show UInt8.ofNat 0x55 = 0x55 from rfl,
      show annealTargetDataLayout.pointerWidth = Miri.ABI.PointerWidth.w64 from rfl,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hWr102]
  exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, a100, hRel100, hNull0⟩, ⟨rfl, a102, _, _, hRel102, hMis0, hMis1⟩⟩

end V06

/-! ## Part 2. `V2026_08_01` Correspondence & Step Simulation (`Trusted V08` ↔ Unmodified `Miri`) -/

namespace V08

open Trusted.Sequence
open Trusted.Rustc.V2026_08_01.Layout
open Trusted.Rustc.V2026_08_01.MirAst
open Trusted.Rustc.V2026_08_01.MirSemantics

private theorem nat_blt_iff (a b : Nat) : Nat.blt a b = true ↔ a < b := by
  unfold Nat.blt
  rw [Nat.ble_eq]
  omega

private theorem seq_length_eq {α : Type} (xs : List α) : Trusted.Sequence.length xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [Trusted.Sequence.length]

private theorem seq_get?_eq {α : Type} (xs : List α) (i : Nat) :
    Trusted.Sequence.get? xs i = xs[i]? := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

private theorem seq_set?_of_get?_some {α : Type} (xs : List α) (i : Nat) (old new_ : α)
    (h : Trusted.Sequence.get? xs i = .some old) :
    Trusted.Sequence.set? xs i new_ = .some (xs.set i new_) ∧
    Trusted.Sequence.get? (xs.set i new_) i = .some new_ := by
  have hi : i < xs.length := by
    rw [seq_get?_eq] at h
    cases hlt : decide (i < xs.length) with
    | true => exact of_decide_eq_true hlt
    | false =>
      have hge : xs.length ≤ i := Nat.le_of_not_lt (of_decide_eq_false hlt)
      rw [List.getElem?_eq_none hge] at h
      cases h
  induction xs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ j =>
      have hj : Trusted.Sequence.get? xs j = .some old := h
      obtain ⟨h1, h2⟩ := ih j hj (by simp at hi; omega)
      exact ⟨by simp only [List.length_cons] at hi; simp [Trusted.Sequence.set?]; omega, h2⟩

private theorem uint8_ofNat_mod (n : Nat) : UInt8.ofNat (n % 256) = UInt8.ofNat n := by
  apply UInt8.toNat_inj.mp
  simp []

def lay (sz al : Nat) (br : BackendRepr) (fs : FieldsShape) (vs : VariantsShape)
    (uninh : Bool := false) (fls : List Nat := []) : TypeLayout :=
  { size := ⟨sz⟩, align := ⟨al⟩, backendRepr := br, fields := fs, variants := vs,
    isUninhabited := uninh, fieldLayouts := fls }

def wLayouts : LayoutTable :=
  { pointerBits := 64, isLittleEndian := true,
    entries :=
      [ lay 0 1 .memory (.arbitrary [] []) (.single 0),                                                      -- 0: ()
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 255⟩)) .primitive (.single 0),                     -- 1: u8
        lay 4 4 (.scalar (.initialized (.int 32 false) ⟨0, 4294967295⟩)) .primitive (.single 0),             -- 2: u32
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 1⟩)) .primitive (.single 0),                       -- 3: bool
        lay 0 1 .memory (.arbitrary [] []) .empty true,                                                      -- 4: !
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩)) (.arbitrary [⟨0⟩] [0])
          (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [] []])
          false [],                                                                                          -- 5: Sparse
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩)) (.arbitrary [⟨0⟩] [0])
          (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]])
          false [],                                                                                          -- 6: Option<bool>
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [2], -- 7: *u32
        lay 8 1 .memory (.array ⟨1⟩ 8) (.single 0) false [1],                                                -- 8: [u8; 8]
        lay 4 4 (.scalar (.union (.int 32 false))) (.union 1) (.single 0),                                   -- 9: MaybeUninit<u32>
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [6], -- 10: *Option<bool>
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [5], -- 11: *Sparse
        lay 8 8 (.scalar (.initialized (.int 64 false) ⟨0, 18446744073709551615⟩)) .primitive (.single 0),   -- 12: usize
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [7], -- 13: *(*const u32)
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [4], -- 14: *!
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [9], -- 15: *MaybeUninit<u32>
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [1]  -- 16: *u8
      ] }

def wLayouts32 : LayoutTable :=
  { pointerBits := 32, isLittleEndian := true,
    entries :=
      [ lay 0 1 .memory (.arbitrary [] []) (.single 0),
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 255⟩)) .primitive (.single 0),
        lay 4 4 (.scalar (.initialized (.int 32 false) ⟨0, 4294967295⟩)) .primitive (.single 0),
        lay 4 4 (.scalar (.initialized (.pointer 0) ⟨0, 4294967295⟩)) .primitive (.single 0) false [2],
        lay 4 4 (.scalar (.initialized (.int 32 false) ⟨0, 4294967295⟩)) .primitive (.single 0) ] }

def wUnitAbi : FnAbi :=
  { args := [], ret := { layout := lay 0 1 .memory (.arbitrary [] []) (.single 0), mode := .ignore },
    conv := .rust, canUnwind := false }

def callTerm (defPath : String) (tArgs : List RigidTy) (args : List Operand)
    (dest : Place) (target : Option BasicBlockIdx) : Terminator :=
  { kind := .call
      (.constant { ty := { kind := .fnDef defPath tArgs, layoutIdx := 0 }, val := .zeroSized })
      args dest target .unreachable,
    span := "" }

def wDecls : List LocalDecl :=
  [ { ty := { kind := .uint .u32, layoutIdx := 2 }, mutability := .mut, debugName := none },
    { ty := { kind := .tuple [], layoutIdx := 0 }, mutability := .mut, debugName := none },
    { ty := { kind := .never, layoutIdx := 4 }, mutability := .mut, debugName := none },
    { ty := { kind := .adt "lm::Sparse" [], layoutIdx := 5 }, mutability := .mut, debugName := none },
    { ty := { kind := .adt "lm::MaybeUninitU32" [], layoutIdx := 9 }, mutability := .mut, debugName := none },
    { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, mutability := .mut, debugName := none },
    { ty := { kind := .array (.uint .u8) 8, layoutIdx := 8 }, mutability := .mut, debugName := none },
    { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, mutability := .mut, debugName := none },
    { ty := { kind := .rawPtr .not (.adt "lm::OptionBool" []), layoutIdx := 10 }, mutability := .mut, debugName := none },
    { ty := { kind := .rawPtr .not (.adt "lm::Sparse" []), layoutIdx := 11 }, mutability := .mut, debugName := none },
    { ty := { kind := .rawPtr .mut (.rawPtr .not (.uint .u32)), layoutIdx := 13 }, mutability := .mut, debugName := none },
    { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, mutability := .mut, debugName := none },
    { ty := { kind := .rawPtr .not (.adt "lm::MaybeUninitU32" []), layoutIdx := 15 }, mutability := .mut, debugName := none },
    { ty := { kind := .uint .u8, layoutIdx := 1 }, mutability := .mut, debugName := none } ]

def wBody : CapturedMir :=
  { defPath := "lm::test_fn", argCount := 0, localDecls := wDecls, basicBlocks := [],
    layouts := wLayouts,
    allocations :=
      [ { allocId := 100, bytes := [some 0, some 0, some 0, some 0], relocations := [], align := ⟨4⟩, mutability := .mut },
        { allocId := 101, bytes := [some 1, some 0, some 0, some 0], relocations := [], align := ⟨4⟩, mutability := .not },
        { allocId := 102, bytes := [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8],
          relocations := [], align := ⟨4⟩, mutability := .mut },
        { allocId := 105, bytes := List.replicate 16 (some 0), relocations := [], align := ⟨8⟩, mutability := .mut },
        { allocId := 106, bytes := [some 3], relocations := [], align := ⟨1⟩, mutability := .mut },
        { allocId := 107, bytes := [some 1], relocations := [], align := ⟨1⟩, mutability := .mut },
        { allocId := 108, bytes := [some 0], relocations := [], align := ⟨1⟩, mutability := .mut },
        { allocId := 109, bytes := [some 0x42, none, none, none], relocations := [], align := ⟨4⟩, mutability := .mut } ],
    typeParamCount := 0, phase := .runtimePostCleanup, role := .subject, fnAbi := wUnitAbi }

def wState : MachineState :=
  { frame :=
      { blockIdx := 0, stmtIdx := 0,
        locals :=
          [ .uninit, .uninit, .uninit, .uninit, .uninit, .uninit,
            .init (.aggregate 0 [.scalar ⟨1, 1⟩, .scalar ⟨2, 1⟩, .scalar ⟨3, 1⟩, .scalar ⟨4, 1⟩,
                                 .scalar ⟨5, 1⟩, .scalar ⟨6, 1⟩, .scalar ⟨7, 1⟩, .scalar ⟨8, 1⟩]),
            .init (.ptr ⟨100, 0⟩ 8),
            .init (.ptr ⟨106, 0⟩ 8),
            .init (.ptr ⟨107, 0⟩ 8),
            .init (.ptr ⟨105, 1⟩ 8),
            .init (.ptr ⟨101, 0⟩ 8),
            .init (.ptr ⟨109, 0⟩ 8),
            .uninit ] },
    memory :=
      { emptyMemory with
        globals := wBody.allocations,
        borrows :=
          [ { tag := 1, targetLocal := 6, targetProjection := [], perm := .disabled,
              rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false },
            { tag := 2, targetLocal := 6, targetProjection := [], perm := .frozen,
              rangeOffset := 0, rangeLen := 8, protector := .some 9,
              targetFrameDepth := 0, allocDead := false },
            { tag := 3, targetLocal := 6, targetProjection := [], perm := .unique,
              rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false } ],
        activeProtectors := [9] } }

def wBody32 : CapturedMir :=
  { defPath := "lm::test_fn32", argCount := 0,
    localDecls :=
      [ { ty := { kind := .tuple [], layoutIdx := 0 }, mutability := .mut, debugName := none },
        { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 3 }, mutability := .mut, debugName := none } ],
    basicBlocks := [], layouts := wLayouts32,
    allocations :=
      [ { allocId := 100, bytes := [some 0, some 0, some 0, some 0], relocations := [], align := ⟨4⟩, mutability := .mut } ],
    typeParamCount := 0, phase := .runtimePostCleanup, role := .subject, fnAbi := wUnitAbi }

def wState32 : MachineState :=
  { frame := { blockIdx := 0, stmtIdx := 0,
               locals := [.uninit, .init (.ptr ⟨100, 0⟩ 4)] },
    memory := { emptyMemory with globals := wBody32.allocations } }

/-! ### 2.1 Explicit `Trusted V08 ↔ Miri` Global-Allocation Relation (`RelGlobalAlloc`) & Byte Helpers -/

def simRigidTy : LMUintTy → RigidTy
  | .u8 => .uint .u8
  | .u32 => .uint .u32

def simLayIdx : LMUintTy → Nat
  | .u8 => 1
  | .u32 => 2

def optByteToAbstract : Option UInt8 → AbstractByte
  | some b => .init b none
  | none => .uninit

def RelGlobalAlloc (ga : CapturedAllocation) (base : UInt64) (aid : Miri.Memory.AllocId)
    (a : Allocation AnnealProv Unit) : Prop :=
  ga.relocations = [] ∧
  Align.isPowerOfTwoBytes ga.align = true ∧
  (ga.mutability = .mut ↔ a.mutability = .Mut) ∧
  a.byteSize.bytes.toNat = ga.bytes.length ∧
  a.len = ga.bytes.length ∧
  ga.bytes.length < 2 ^ 64 ∧
  base.toNat ≠ 0 ∧
  base.toNat + ga.bytes.length < 2 ^ 64 ∧
  a.provenanceMap = ProvenanceMap.new ∧
  (∀ i (_hi : i < ga.bytes.length),
    a.initializationMask.get (Miri.ABI.Size.ofBytes (UInt64.ofNat i)) =
      .ok (ga.bytes[i]!.isSome)) ∧
  (∀ i (_hi : i < ga.bytes.length) (b : UInt8),
    ga.bytes[i]? = some (some b) →
    a.getBytesUnchecked
      (allocRange (Miri.ABI.Size.ofBytes (UInt64.ofNat i)) (Miri.ABI.Size.ofBytes 1)) =
      .ok #[b]) ∧
  aid.value.toNat = ga.allocId

private theorem RelGlobalAlloc.mut_iff {ga : CapturedAllocation} {base : UInt64}
    {aid : Miri.Memory.AllocId} {a : Allocation AnnealProv Unit}
    (h : RelGlobalAlloc ga base aid a) :
    (ga.mutability = .mut → a.mutability = .Mut) ∧
    (ga.mutability = .not → a.mutability = .Not) := by
  have hiff := h.2.2.1
  refine ⟨fun hm => hiff.mp hm, fun hnot => ?_⟩
  cases ha : a.mutability with
  | Not => rfl
  | Mut => have := hiff.mpr ha; rw [hnot] at this; cases this

private theorem RelGlobalAlloc.raw_eq_of_all_init {ga : CapturedAllocation} {base : UInt64}
    {aid : Miri.Memory.AllocId} {a : Allocation AnnealProv Unit}
    (h : RelGlobalAlloc ga base aid a) {raw : List UInt8}
    (hBytes : ga.bytes = raw.map some) :
    (vgAllocRaw a).toList = raw := by
  have hSzA : (vgAllocRaw a).size = ga.bytes.length := by
    rw [← vg_alloc_len_eq_raw_size]; exact h.2.2.2.2.1
  have hLenEq : (vgAllocRaw a).toList.length = raw.length := by
    rw [Array.length_toList, hSzA, hBytes, List.length_map]
  apply List.ext_getElem hLenEq
  intro i hi1 hi2
  have hiGa : i < ga.bytes.length := by rw [hBytes, List.length_map]; exact hi2
  have hGetGa : ga.bytes[i]? = some (some raw[i]) := by
    rw [hBytes, List.getElem?_map, List.getElem?_eq_getElem hi2]; rfl
  have hUnchk := h.2.2.2.2.2.2.2.2.2.2.1 i hiGa raw[i] hGetGa
  have hIn : i + 1 ≤ a.byteSize.bytes.toNat := by rw [h.2.2.2.1]; omega
  have hEx : a.getBytesUnchecked
      (allocRange (Miri.ABI.Size.ofBytes (UInt64.ofNat i)) (Miri.ABI.Size.ofBytes 1)) =
      .ok ((vgAllocRaw a).extract i (i + 1)) :=
    vg_getBytesUnchecked_inbounds a (by rw [h.2.2.2.1, h.2.2.2.2.1]) i 1 hIn
  rw [hEx] at hUnchk
  injection hUnchk with hArr
  have hElem : ((vgAllocRaw a).extract i (i + 1))[0]? = some raw[i] := by rw [hArr]; rfl
  have hiRaw : i < (vgAllocRaw a).size := by rw [← Array.length_toList]; exact hi1
  have hEx0 : ((vgAllocRaw a).extract i (i + 1))[0]? = some (vgAllocRaw a)[i] := by
    rw [Array.getElem?_extract]; simp [hiRaw]; omega
  rw [hEx0] at hElem
  exact Option.some.inj hElem

private theorem RelGlobalAlloc.of_raw_init {ga : CapturedAllocation} {base : UInt64}
    {aid : Miri.Memory.AllocId} {a : Allocation AnnealProv Unit} {raw : List UInt8}
    (hRel0 : ga.relocations = [])
    (hPow2 : Align.isPowerOfTwoBytes ga.align = true)
    (hMut : ga.mutability = .mut ↔ a.mutability = .Mut)
    (hBytes : ga.bytes = raw.map some)
    (hSz : a.byteSize.bytes.toNat = ga.bytes.length)
    (hLen : a.len = ga.bytes.length)
    (h64 : ga.bytes.length < 2 ^ 64)
    (hBaseNz : base.toNat ≠ 0)
    (hBaseFit : base.toNat + ga.bytes.length < 2 ^ 64)
    (hProv : a.provenanceMap = ProvenanceMap.new)
    (hMask : a.initializationMask = InitMask.new a.byteSize true)
    (hRaw : (vgAllocRaw a).toList = raw)
    (hAid : aid.value.toNat = ga.allocId) :
    RelGlobalAlloc ga base aid a := by
  refine ⟨hRel0, hPow2, hMut, hSz, hLen, h64, hBaseNz, hBaseFit, hProv, ?_, ?_, hAid⟩
  · intro i hi
    have hiRaw : i < raw.length := by rw [hBytes, List.length_map] at hi; exact hi
    have hIsSome : (ga.bytes[i]!).isSome = true := by
      have hG : ga.bytes[i]? = some (some raw[i]) := by
        rw [hBytes, List.getElem?_map, List.getElem?_eq_getElem hiRaw]; rfl
      simp [List.getElem!_eq_getElem?_getD, hG]
    rw [hMask, hIsSome]; rfl
  · intro i hi b hG
    have hiRaw : i < raw.length := by rw [hBytes, List.length_map] at hi; exact hi
    have hEqB : raw[i] = b := by
      rw [hBytes, List.getElem?_map, List.getElem?_eq_getElem hiRaw] at hG
      injection hG with h1; injection h1
    have hIn : i + 1 ≤ a.byteSize.bytes.toNat := by rw [hSz]; omega
    have hEx : a.getBytesUnchecked
        (allocRange (Miri.ABI.Size.ofBytes (UInt64.ofNat i)) (Miri.ABI.Size.ofBytes 1)) =
        .ok ((vgAllocRaw a).extract i (i + 1)) :=
      vg_getBytesUnchecked_inbounds a (by rw [hSz, hLen]) i 1 hIn
    rw [hEx]
    congr 1; apply Array.toList_inj.mp
    rw [Array.toList_extract, hRaw, List.extract_eq_take_drop, show i + 1 - i = 1 by omega]
    have hDr : raw.drop i = raw[i] :: raw.drop (i + 1) := List.drop_eq_getElem_cons hiRaw
    rw [hDr, hEqB]; rfl

private theorem globalAllocSlice_no_relocs (ga : CapturedAllocation) (hRel0 : ga.relocations = []) :
    globalAllocSliceToAbstractBytes ga 0 ga.bytes.length 8 =
      .some (ga.bytes.map optByteToAbstract) := by
  have hAux : ∀ (rem off : Nat), off + rem ≤ ga.bytes.length →
      globalAllocBytesAux ga.bytes [] off rem 8 =
        .some (((ga.bytes.drop off).take rem).map optByteToAbstract) := by
    intro rem
    induction rem with
    | zero => intro _ _; rfl
    | succ rem' ih =>
      intro off hIn
      unfold globalAllocBytesAux
      have hLt : off < ga.bytes.length := by omega
      have hGet : Trusted.Sequence.get? ga.bytes off = .some ga.bytes[off] := by
        rw [seq_get?_eq, List.getElem?_eq_getElem hLt]
      rw [hGet, ih (off + 1) (by omega)]
      have hDrop : ga.bytes.drop off = ga.bytes[off] :: ga.bytes.drop (off + 1) :=
        List.drop_eq_getElem_cons hLt
      rw [hDrop, List.take_succ_cons, List.map_cons]
      cases ga.bytes[off] <;> rfl
  unfold globalAllocSliceToAbstractBytes
  rw [hRel0]
  change globalAllocBytesAux ga.bytes [] 0 ga.bytes.length 8 = _
  rw [hAux ga.bytes.length 0 (by omega)]
  simp

private theorem takeAbstractBytes_eq (n : Nat) (xs : List AbstractByte) :
    takeAbstractBytes n xs = xs.take n := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ k ih => cases xs with | nil => rfl | cons x xs => simp [takeAbstractBytes, ih]

private theorem dropAbstractBytes_eq (n : Nat) (xs : List AbstractByte) :
    dropAbstractBytes n xs = xs.drop n := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ k ih => cases xs with | nil => rfl | cons x xs => simp [dropAbstractBytes, ih]

private theorem sliceAbstractBytes_map_opt (bs : List (Option UInt8)) (off len : Nat)
    (hIn : off + len ≤ bs.length) :
    sliceAbstractBytes (bs.map optByteToAbstract) off len =
      .some (((bs.drop off).take len).map optByteToAbstract) := by
  unfold sliceAbstractBytes
  have hBle : Nat.ble (Nat.add off len) (Trusted.Sequence.length (bs.map optByteToAbstract)) = true := by
    rw [seq_length_eq, List.length_map, Nat.ble_eq]; exact hIn
  rw [hBle, dropAbstractBytes_eq, takeAbstractBytes_eq, List.map_take, List.map_drop]

private theorem writeAbstractBytesAt_eq (xs patch : List AbstractByte) (off : Nat)
    (hIn : off + patch.length ≤ xs.length) :
    writeAbstractBytesAt xs off patch =
      .some (xs.take off ++ patch ++ xs.drop (off + patch.length)) := by
  induction xs generalizing off patch with
  | nil =>
    have hp : patch = [] := by cases patch <;> simp at hIn; rfl
    subst hp; simp [writeAbstractBytesAt]
  | cons x xs ih =>
    cases patch with
    | nil => simp [writeAbstractBytesAt, List.take_append_drop]
    | cons p ps =>
      cases off with
      | zero =>
        unfold writeAbstractBytesAt
        have h1 := ih ps 0 (by simp at hIn; omega)
        rw [h1]; simp
      | succ o' =>
        unfold writeAbstractBytesAt
        have h1 := ih (p :: ps) o' (by simp only [List.length_cons] at hIn ⊢; omega)
        rw [h1]; simp [Nat.succ_add]

private theorem abstractBytesToGlobalOptBytes_map_opt (bs : List (Option UInt8)) :
    abstractBytesToGlobalOptBytes (bs.map optByteToAbstract) = bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [optByteToAbstract, abstractBytesToGlobalOptBytes, ih]

private theorem buildGlobalRelocsAux_map_opt (bs : List (Option UInt8)) (pos : Nat) :
    buildGlobalRelocsAux 8 pos 0 (bs.map optByteToAbstract) = [] := by
  induction bs generalizing pos with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [optByteToAbstract, buildGlobalRelocsAux, ih]

private theorem abstractBytesEq_refl_opt (bs : List (Option UInt8)) :
    abstractBytesEq (bs.map optByteToAbstract) (bs.map optByteToAbstract) = true := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => simp [optByteToAbstract, abstractBytesEq, ih]
    | some b => simp [optByteToAbstract, abstractBytesEq, abstractByteEq, ih]

private theorem replicateAbstractByte_eq (n : Nat) (b : UInt8) :
    replicateAbstractByte n (.init b none) = (List.replicate n (some b)).map optByteToAbstract := by
  induction n with
  | zero => rfl
  | succ k ih => simp [replicateAbstractByte, optByteToAbstract, List.replicate_succ, ih]

private theorem updateGlobalAllocById_some_of_lookup (gs : List CapturedAllocation)
    (ga ga' : CapturedAllocation) (hId : ga'.allocId = ga.allocId)
    (hLu : lookupGlobalAlloc gs ga.allocId = .some ga) :
    ∃ gs', updateGlobalAllocById ga.allocId ga' gs = .some gs' ∧
      lookupGlobalAlloc gs' ga.allocId = .some ga' := by
  induction gs with
  | nil => cases hLu
  | cons g gs ih =>
    unfold lookupGlobalAlloc at hLu
    cases hEq : g.allocId.beq ga.allocId with
    | true =>
      refine ⟨ga' :: gs, ?_, ?_⟩
      · unfold updateGlobalAllocById; simp [hEq]
      · unfold lookupGlobalAlloc; rw [hId, Nat.beq_refl]
    | false =>
      rw [hEq] at hLu
      obtain ⟨gs', hUp, hLu'⟩ := ih hLu
      refine ⟨g :: gs', ?_, ?_⟩
      · unfold updateGlobalAllocById; simp [hEq, hUp]
      · unfold lookupGlobalAlloc; rw [hEq]; exact hLu'

private theorem u8_decode_roundtrip (mem : Memory) (b0 : UInt8) :
    decodeRawPtrLoadValue mem wBody.localDecls wLayouts
      { kind := .uint .u8, layoutIdx := 1 } [.init b0 none] =
      .ok (.scalar ⟨lmLeValue [b0], 1⟩) := by
  have hlt : Nat.blt b0.toBitVec.toNat 256 = true := by
    have h := b0.toFin.isLt; unfold Nat.blt; rw [Nat.ble_eq]; omega
  have hof : UInt8.ofNat b0.toBitVec.toNat = b0 := UInt8.ofNat_toNat
  have hVal : lmLeValue [b0] = b0.toBitVec.toNat := by simp [lmLeValue]
  have hValid : validateTypedBytes mem wBody.localDecls wLayouts defaultCodecFuel
      { kind := .uint .u8, layoutIdx := 1 } [.init b0 none] = .valid := by
    unfold validateTypedBytes
    dsimp only [resolveConsistentLayout?, consistentExplicitLayout?, wLayouts,
      get?, List.getElem?_cons_succ, List.getElem?_cons_zero, validateTypedBytesForLayoutIdx,
      validateScalarLayoutBytes, wrappingRangeContains, hasUninitByte, bytesHaveRealProvenance, length]
    rfl
  have hPart : decodePartialUninitValue mem wBody.localDecls wLayouts false defaultCodecFuel
      (.some { kind := .uint .u8, layoutIdx := 1 }) [.init b0 none] =
      .some (.scalar ⟨b0.toBitVec.toNat, 1⟩) := by
    unfold decodePartialUninitValue
    dsimp only [allBytesUninit, decodeValueFromBytes,
      resolveConsistentLayout?, consistentExplicitLayout?, wLayouts, get?,
      List.getElem?_cons_succ, List.getElem?_cons_zero, decodeScalarBytes, length, Nat.zero_add]
    rfl
  have hBB : validateBlackBoxValue mem wBody.localDecls wLayouts defaultCodecFuel
      { kind := .uint .u8, layoutIdx := 1 } (.scalar ⟨b0.toBitVec.toNat, 1⟩) = .valid := by
    unfold validateBlackBoxValue; dsimp only [scalarModulus]; rw [hlt]; rfl
  have hEnc : encodeRawValueBytes mem wBody.localDecls wLayouts defaultCodecFuel
      (.some { kind := .uint .u8, layoutIdx := 1 }) (.scalar ⟨b0.toBitVec.toNat, 1⟩) =
      .some [.init b0 none] := by
    unfold encodeRawValueBytes
    dsimp only [resolveConsistentLayout?, consistentExplicitLayout?, wLayouts,
      get?, List.getElem?_cons_succ, List.getElem?_cons_zero, encodeLeafForScalarLayout,
      encodeScalarBytes, encodeLittleEndianBytes, encodePlainLittleEndianBytes]
    change Option.some [AbstractByte.init (UInt8.ofNat b0.toBitVec.toNat) none] = _
    rw [hof]
  have hRef : abstractBytesRefine [.init b0 none] [.init b0 none] = true := by
    simp [abstractBytesRefine, abstractByteRefines]
  have hNoUn : tyMayContainUnion wBody.localDecls wLayouts defaultCodecFuel
      { kind := .uint .u8, layoutIdx := 1 } = false := rfl
  rw [hVal]
  unfold decodeRawPtrLoadValue
  simp only [hValid, hPart, hBB, hEnc, hNoUn, hRef]

private theorem u32_decode_roundtrip (mem : Memory) (b0 b1 b2 b3 : UInt8) :
    decodeRawPtrLoadValue mem wBody.localDecls wLayouts
      { kind := .uint .u32, layoutIdx := 2 }
      [.init b0 none, .init b1 none, .init b2 none, .init b3 none] =
      .ok (.scalar ⟨lmLeValue [b0, b1, b2, b3], 4⟩) := by
  have h0 : b0.toBitVec.toNat < 256 := b0.toFin.isLt
  have h1 : b1.toBitVec.toNat < 256 := b1.toFin.isLt
  have h2 : b2.toBitVec.toNat < 256 := b2.toFin.isLt
  have h3 : b3.toBitVec.toNat < 256 := b3.toFin.isLt
  let v := b0.toBitVec.toNat + 256 * (b1.toBitVec.toNat + 256 * (b2.toBitVec.toNat + 256 * b3.toBitVec.toNat))
  have hvEq : lmLeValue [b0, b1, b2, b3] = v := by simp [lmLeValue, v]
  have hlt : Nat.blt v 4294967296 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
  have hm0 : UInt8.ofNat v = b0 := by
    rw [← uint8_ofNat_mod, show v % 256 = b0.toBitVec.toNat by omega]; exact UInt8.ofNat_toNat
  have hm1 : UInt8.ofNat (v / 256) = b1 := by
    rw [← uint8_ofNat_mod, show v / 256 % 256 = b1.toBitVec.toNat by omega]; exact UInt8.ofNat_toNat
  have hm2 : UInt8.ofNat (v / 256 / 256) = b2 := by
    rw [← uint8_ofNat_mod, show v / 256 / 256 % 256 = b2.toBitVec.toNat by omega]; exact UInt8.ofNat_toNat
  have hm3 : UInt8.ofNat (v / 256 / 256 / 256) = b3 := by
    rw [← uint8_ofNat_mod, show v / 256 / 256 / 256 % 256 = b3.toBitVec.toNat by omega]; exact UInt8.ofNat_toNat
  have hDecSc : decodeScalarBytes [.init b0 none, .init b1 none, .init b2 none, .init b3 none] false =
      .some (⟨v, 4⟩, .none) := by
    simp [decodeScalarBytes, length, v]
  have hValid : validateTypedBytes mem wBody.localDecls wLayouts defaultCodecFuel
      { kind := .uint .u32, layoutIdx := 2 }
      [.init b0 none, .init b1 none, .init b2 none, .init b3 none] = .valid := by
    unfold validateTypedBytes
    dsimp only [resolveConsistentLayout?, consistentExplicitLayout?, wLayouts,
      get?, List.getElem?_cons_succ, List.getElem?_cons_zero, validateTypedBytesForLayoutIdx,
      validateScalarLayoutBytes, wrappingRangeContains, hasUninitByte, bytesHaveRealProvenance, length]
    rfl
  have hPart : decodePartialUninitValue mem wBody.localDecls wLayouts false defaultCodecFuel
      (.some { kind := .uint .u32, layoutIdx := 2 })
      [.init b0 none, .init b1 none, .init b2 none, .init b3 none] = .some (.scalar ⟨v, 4⟩) := by
    unfold decodePartialUninitValue
    dsimp only [allBytesUninit, decodeValueFromBytes,
      resolveConsistentLayout?, consistentExplicitLayout?, wLayouts, get?,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [hDecSc]; rfl
  have hBB : validateBlackBoxValue mem wBody.localDecls wLayouts defaultCodecFuel
      { kind := .uint .u32, layoutIdx := 2 } (.scalar ⟨v, 4⟩) = .valid := by
    unfold validateBlackBoxValue; dsimp only [scalarModulus]; rw [hlt]; rfl
  have hEnc : encodeRawValueBytes mem wBody.localDecls wLayouts defaultCodecFuel
      (.some { kind := .uint .u32, layoutIdx := 2 }) (.scalar ⟨v, 4⟩) =
      .some [.init b0 none, .init b1 none, .init b2 none, .init b3 none] := by
    unfold encodeRawValueBytes
    dsimp only [resolveConsistentLayout?, consistentExplicitLayout?, wLayouts,
      get?, List.getElem?_cons_succ, List.getElem?_cons_zero, encodeLeafForScalarLayout,
      encodeScalarBytes, encodeLittleEndianBytes, encodePlainLittleEndianBytes]
    change Option.some [AbstractByte.init (UInt8.ofNat v) none, AbstractByte.init (UInt8.ofNat (v / 256)) none,
      AbstractByte.init (UInt8.ofNat (v / 256 / 256)) none, AbstractByte.init (UInt8.ofNat (v / 256 / 256 / 256)) none] = _
    rw [hm0, hm1, hm2, hm3]
  have hRef : abstractBytesRefine
      [.init b0 none, .init b1 none, .init b2 none, .init b3 none]
      [.init b0 none, .init b1 none, .init b2 none, .init b3 none] = true := by
    simp [abstractBytesRefine, abstractByteRefines]
  have hNoUn : tyMayContainUnion wBody.localDecls wLayouts defaultCodecFuel
      { kind := .uint .u32, layoutIdx := 2 } = false := rfl
  rw [hvEq]
  unfold decodeRawPtrLoadValue
  simp only [hValid, hPart, hBB, hEnc, hNoUn, hRef]

/-! ### 2.2 Universal Correspondence & Step-Simulation Laws (`Trusted V08` ↔ Unmodified `Miri`) -/

theorem wrappingRangeContains_iff_miri (start end_ v : Nat)
    (hs : start < 2 ^ 128) (he : end_ < 2 ^ 128) (hv : v < 2 ^ 128) :
    wrappingRangeContains ⟨start, end_⟩ v =
      Miri.ABI.WrappingRange.contains ⟨BitVec.ofNat 128 start, BitVec.ofNat 128 end_⟩
        (BitVec.ofNat 128 v) := by
  have h1 : (BitVec.ofNat 128 start).toNat = start := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hs
  have h2 : (BitVec.ofNat 128 end_).toNat = end_ := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt he
  have h3 : (BitVec.ofNat 128 v).toNat = v := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hv
  unfold wrappingRangeContains Miri.ABI.WrappingRange.contains
  simp only [h1, h2, h3]
  by_cases hle : start ≤ end_
  · have hble : Nat.ble start end_ = true := by simp [Nat.ble_eq, hle]
    rw [hble]; simp only [hle, ↓reduceIte]; rw [Bool.eq_iff_iff]; simp [Nat.ble_eq]
  · have hble : Nat.ble start end_ = false := by
      rw [Bool.eq_false_iff]; simp [Nat.ble_eq, hle]
    rw [hble]; simp only [hle, ↓reduceIte]; rw [Bool.eq_iff_iff]; simp [Nat.ble_eq]

theorem isizeMax_overflow_iff_miri_64 (elemSize : Miri.ABI.Size) (count : UInt64) :
    let trustedIsizeMax64 := isizeMaxBytes (layoutPointerBytes wLayouts)
    trustedIsizeMax64 = 2 ^ 63 - 1 ∧
    (Nat.ble (Nat.mul count.toNat elemSize.bytes.toNat) trustedIsizeMax64 = false ↔
      IntegerOps.computeSizeInBytes elemSize count lmIsizeMax64 = none) := by
  have hIsize : isizeMaxBytes (layoutPointerBytes wLayouts) = 2 ^ 63 - 1 := rfl
  refine ⟨hIsize, ?_⟩
  rw [hIsize, (miri_computeSizeInBytes_iff elemSize count lmIsizeMax64).1]
  have hmax : lmIsizeMax64.bytes.toNat = 2 ^ 63 - 1 := rfl
  rw [hmax]
  constructor
  · intro hf
    have hgt : 2 ^ 63 - 1 < elemSize.bytes.toNat * count.toNat := by
      have hf' : Nat.ble (elemSize.bytes.toNat * count.toNat) (2 ^ 63 - 1) = false := by
        rw [Nat.mul_comm]; exact hf
      cases Nat.lt_or_ge (2 ^ 63 - 1) (elemSize.bytes.toNat * count.toNat) with
      | inl h => exact h
      | inr hle =>
        have hT := Nat.ble_eq.mpr hle
        rw [hT] at hf'; cases hf'
    exact Or.inr hgt
  · intro hor
    cases hb : Nat.ble (Nat.mul count.toNat elemSize.bytes.toNat) (2 ^ 63 - 1)
    · rfl
    · have hle : count.toNat * elemSize.bytes.toNat ≤ 2 ^ 63 - 1 := Nat.le_of_ble_eq_true hb
      rw [Nat.mul_comm] at hle; omega

theorem isizeMax_overflow_iff_miri_32 (elemSize : Miri.ABI.Size) (count : UInt64) :
    let trustedIsizeMax32 := isizeMaxBytes (layoutPointerBytes wLayouts32)
    trustedIsizeMax32 = 2 ^ 31 - 1 ∧
    (Nat.ble (Nat.mul count.toNat elemSize.bytes.toNat) trustedIsizeMax32 = false ↔
      IntegerOps.computeSizeInBytes elemSize count lmIsizeMax32 = none) := by
  have hIsize : isizeMaxBytes (layoutPointerBytes wLayouts32) = 2 ^ 31 - 1 := rfl
  refine ⟨hIsize, ?_⟩
  rw [hIsize, (miri_computeSizeInBytes_iff elemSize count lmIsizeMax32).1]
  have hmax : lmIsizeMax32.bytes.toNat = 2 ^ 31 - 1 := rfl
  rw [hmax]
  constructor
  · intro hf
    have hgt : 2 ^ 31 - 1 < elemSize.bytes.toNat * count.toNat := by
      have hf' : Nat.ble (elemSize.bytes.toNat * count.toNat) (2 ^ 31 - 1) = false := by
        rw [Nat.mul_comm]; exact hf
      cases Nat.lt_or_ge (2 ^ 31 - 1) (elemSize.bytes.toNat * count.toNat) with
      | inl h => exact h
      | inr hle =>
        have hT := Nat.ble_eq.mpr hle
        rw [hT] at hf'; cases hf'
    exact Or.inr hgt
  · intro hor
    cases hb : Nat.ble (Nat.mul count.toNat elemSize.bytes.toNat) (2 ^ 31 - 1)
    · rfl
    · have hle : count.toNat * elemSize.bytes.toNat ≤ 2 ^ 31 - 1 := Nat.le_of_ble_eq_true hb
      rw [Nat.mul_comm] at hle; omega

theorem sim_volatile_load_intrinsics_eval
    (u : LMUintTy) (s : MachineState) (ga : CapturedAllocation) (off : Nat)
    (target : ResolvedCallTarget) (argOps : List Operand)
    (destLoc : Nat) (targetBb : BasicBlockIdx)
    (st : VolatileGlobalState) (initAll : Bool)
    (hAllocId : ga.allocId ≠ 0)
    (hAlign : u.width ≤ ga.align.bytes)
    (hBaseDiv : u.width ∣ st.baseAddr.toNat)
    (hOffFit : st.baseAddr.toNat + off + u.width < 2 ^ 64)
    (hNoBor : lookupBorrow s.memory.borrows ga.allocId = .none)
    (hGlob : lookupGlobalAlloc s.memory.globals ga.allocId = .some ga)
    (hRel : RelGlobalAlloc ga st.baseAddr st.allocId st.alloc)
    (hMask : st.alloc.initializationMask = InitMask.new st.alloc.byteSize initAll)
    (hInitBytes : (initAll = true → ∃ raw : List UInt8, ga.bytes = raw.map some) ∧
                  (initAll = false → ga.bytes = List.replicate ga.bytes.length none))
    (hPt : resolveIntrinsicPointeeTy? target wBody.localDecls wLayouts argOps = .some (simRigidTy u))
    (hFull : resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts argOps (simRigidTy u) =
      { kind := simRigidTy u, layoutIdx := simLayIdx u })
    (hDestTy : placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] } =
      .some { kind := simRigidTy u, layoutIdx := simLayIdx u })
    (hDestSlot : ∃ slot, get? s.frame.locals destLoc = .some slot ∧ slot ≠ .dead)
    (hNoProt : hasProtectedWriteConflict s.memory.borrows s.memory.activeProtectors
      destLoc .none .nil 0 0 (length s.memory.callStack) = false) :
    let h := volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64
    let ptrOp := vgPtrOp annealTargetDataLayout u st.allocId (st.baseAddr + UInt64.ofNat off)
    let tRes := evalRawPtrLoadCall true true s target wBody.localDecls wLayouts argOps
      [.ptr ⟨ga.allocId, off⟩ 8] s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb)
    let mRes := Intrinsics.eval h () "volatile_load" #[] #[ptrOp] (.ret u.miriLayout) (some targetBb) st
    (off % u.width ≠ 0 →
      tRes = MirStepNode.fail .ub ∧
      mRes = .error (.undefinedBehavior "misaligned pointer") st) ∧
    (off % u.width = 0 → ga.bytes.length < off + u.width →
      tRes = MirStepNode.fail .ub ∧
      (∃ msg, mRes = .error (.undefinedBehavior msg) st)) ∧
    (off % u.width = 0 → off + u.width ≤ ga.bytes.length → initAll = false →
      tRes = MirStepNode.fail .ub ∧
      (∃ msg, mRes = .error (.undefinedBehavior msg) st)) ∧
    (off % u.width = 0 → off + u.width ≤ ga.bytes.length → initAll = true →
      ∃ s' st' msc ds,
        (ga.bytes.drop off).take u.width = ds.map some ∧
        tRes = MirStepNode.step s' ∧
        get? s'.frame.locals destLoc = .some (.init (.scalar ⟨lmLeValue ds, u.width⟩)) ∧
        mRes = .ok true st' ∧
        st'.retVal? = some (Scalar.fromScalarInt msc) ∧
        st'.nextBlock? = some targetBb ∧
        LMUintScalarRel (lmLeValue ds) u.width msc ∧
        RelGlobalAlloc ga st'.baseAddr st'.allocId st'.alloc) := by
  dsimp only
  have ⟨hRel0, hPow2, _, hSzA, hLenA, _, hBaseNz, _, hProvA, _, _, _⟩ := hRel
  have hAidNz : Nat.beq ga.allocId 0 = false := by
    cases hb : Nat.beq ga.allocId 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hAllocId
  have hAlPos : Nat.blt 0 ga.align.bytes = true := by
    unfold Nat.blt; rw [Nat.ble_eq]; cases u <;> simp [LMUintTy.width] at hAlign <;> omega
  have hNull : isNullThinPtr s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .some false := by
    unfold isNullThinPtr; simp [layoutPointerBytes, wLayouts, hAidNz]
  have hSized : isUnsizedRigidTy 8 (simRigidTy u) = false := by cases u <;> rfl
  have hInh : isUninhabitedTy wBody.localDecls wLayouts 8
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = false := by cases u <;> rfl
  have hElemLay : resolveRawPtrElemLayout? wBody.localDecls wLayouts (simRigidTy u)
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = .some (u.width, u.width) := by
    cases u <;> rfl
  have hIsize : Nat.ble u.width (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1) = true := by
    cases u <;> rfl
  have hEq0 : Nat.beq u.width 0 = false := by cases u <;> rfl
  have hNz : Bool.not (Nat.beq u.width 0) = true := by cases u <;> rfl
  have hIntStep : rawPtrIntAddrAccessStep? true s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .none := by
    unfold rawPtrIntAddrAccessStep? rawAccessIntAddr?
    simp [layoutPointerBytes, wLayouts, hAidNz]
  have hResEp : resolveLiveMemEndpoint s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ =
      .ok { allocKey := .global ga.allocId, allocSize := length ga.bytes, effOff := off,
            tagWindow := .some (0, length ga.bytes), borrow? := .none, globalAlloc? := .some ga,
            targetDecls := wBody.localDecls, targetLayouts := wLayouts,
            rootTy? := .none, rootSlot? := .none, rootAlign? := .some ga.align.bytes } := by
    unfold resolveLiveMemEndpoint; simp only [hNoBor, hGlob, hPow2, ProvenancePtr.tag]
  have hAddrNat : (st.baseAddr + UInt64.ofNat off).toNat = st.baseAddr.toNat + off := by
    rw [UInt64.toNat_add, vg_u64_toNat_ofNat (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  have hAddrNz : (st.baseAddr + UInt64.ofNat off == 0) = false := by
    cases hb : (st.baseAddr + UInt64.ofNat off == 0)
    · rfl
    · have := congrArg UInt64.toNat (eq_of_beq hb); rw [hAddrNat] at this; simp at this; omega
  have hModEq : (st.baseAddr + UInt64.ofNat off).toNat % u.width = off % u.width := by
    rw [hAddrNat]; obtain ⟨k, hk⟩ := hBaseDiv; rw [hk, Nat.mul_add_mod]
  have hSubAddr : (st.baseAddr + UInt64.ofNat off) - st.baseAddr = UInt64.ofNat off := by
    apply UInt64.toNat_inj.mp
    have hLe : st.baseAddr ≤ st.baseAddr + UInt64.ofNat off := by rw [UInt64.le_iff_toNat_le, hAddrNat]; omega
    rw [UInt64.toNat_sub_of_le _ _ hLe, hAddrNat, vg_u64_toNat_ofNat (by omega)]; omega
  have hNotLtBase : ¬ (st.baseAddr + UInt64.ofNat off < st.baseAddr) := by
    rw [UInt64.lt_iff_toNat_lt, hAddrNat]; omega
  have hResolveM : vgResolveOffset st ⟨Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off),
      some (.concrete st.allocId BorTag.one)⟩ = .ok (Miri.ABI.Size.ofBytes (UInt64.ofNat off)) := by
    unfold vgResolveOffset; simp [Miri.ABI.Size.ofBytes, hNotLtBase, hSubAddr]
  have hCheckAlT : ∀ b : Bool, decide (off % u.width = 0) = b →
      checkRawPtrAccessAligned s s.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨ga.allocId, off⟩ 8) u.width true = if b then .ok () else .ub := by
    intro b hb
    unfold checkRawPtrAccessAligned
    cases u with
    | u8 =>
      have hbT : b = true := by rw [← hb]; simp [LMUintTy.width, Nat.mod_one]
      subst hbT
      simp [layoutPointerBytes, wLayouts, LMUintTy.width, hAidNz]
    | u32 =>
      have hMod : Nat.beq (Nat.mod off 4) 0 = b := by
        rw [← hb]; change Nat.beq (off % 4) 0 = decide (off % 4 = 0)
        by_cases h : off % 4 = 0
        · simp [h]
        · rw [decide_eq_false h]; cases hb0 : Nat.beq (off % 4) 0
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb0) h
      simp only [layoutPointerBytes, wLayouts, LMUintTy.width, hAidNz, hNoBor, hGlob, hPow2,
        ProvenancePtr.tag, checkKnownAllocAlign, hAlPos,
        show Nat.ble 4 ga.align.bytes = true from Nat.ble_eq.mpr hAlign, hMod,
        show Nat.beq 8 (Nat.div 64 8) = true from rfl,
        show Nat.ble 4 1 = false from rfl, Bool.false_and]
      cases b <;> rfl
  have hMiriEvalEq :
      Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) ()
        "volatile_load" #[] #[vgPtrOp annealTargetDataLayout u st.allocId (st.baseAddr + UInt64.ofNat off)]
        (.ret u.miriLayout) (some targetBb) st =
      match Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)) u.miriAlign with
      | .ok true =>
        match st.alloc.readScalar annealTargetDataLayout
            (allocRange (Miri.ABI.Size.ofBytes (UInt64.ofNat off)) (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width))) false with
        | .ok sc => .ok true { st with retVal? := some sc, nextBlock? := some targetBb }
        | .error e => .error (vgAllocErrToStepError e) st
      | .ok false => .error (.undefinedBehavior "misaligned pointer") st
      | .error e => .error (.invalidProgram (toString e)) st := by
    rw [miri_intrinsics_eval_volatile_load]
    cases u <;> (
      simp only [volatileGlobalIntrinsicHooks, vgPtrOp, LMUintTy.ptrLayout,
        LMUintTy.ptrTyId, LMUintTy.miriLayout, LMUintTy.miriAlign, LMUintTy.width,
        scalarLayoutData, translateSizeBytes,
        show translateAlignBytes 1 = { pow2 := 0 } by decide,
        show translateAlignBytes 4 = { pow2 := 2 } by decide,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, throw, throwThe,
        MonadExceptOf.throw, 
        Miri.Interpreter.Immediate.toScalar, vg_scalar_fromPointer_toPointer,
        show (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)).bytes = st.baseAddr + UInt64.ofNat off from rfl,
        hAddrNz, Bool.false_eq_true, ↓reduceIte,
        vgCheckAlign_eq]
      cases Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)) _ with
      | error e => dsimp only [EStateM.pure, EStateM.bind]
      | ok b =>
        cases b with
        | false => dsimp only [EStateM.pure, EStateM.bind]
        | true =>
          dsimp only [EStateM.pure, EStateM.bind]
          rw [hResolveM]
          dsimp only
          cases st.alloc.readScalar annealTargetDataLayout _ false <;> rfl)
  refine ⟨?cMis, ?cOob, ?cUninit, ?cOk⟩
  case cMis =>
    intro hMis
    have hTAl := hCheckAlT false (by simp [hMis])
    have hMAl : Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)) u.miriAlign = .ok false := by
      rw [vg_size_isAligned_uint, Miri.ABI.Size.ofBytes, hModEq]; simp [hMis]
    refine ⟨?_, by rw [hMiriEvalEq, hMAl]⟩
    unfold evalRawPtrLoadCall
    simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hNz, 
      hTAl, Bool.false_eq_true, ↓reduceIte]
  case cOob =>
    intro hAl hOob
    have hTAl := hCheckAlT true (by simp [hAl])
    have hMAl : Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)) u.miriAlign = .ok true := by
      rw [vg_size_isAligned_uint, Miri.ABI.Size.ofBytes, hModEq]; simp [hAl]
    have hBleF : Nat.ble (Nat.add off u.width) (length ga.bytes) = false := by
      rw [seq_length_eq]; cases hb : Nat.ble (Nat.add off u.width) ga.bytes.length
      · rfl
      · have := Nat.le_of_ble_eq_true hb; simp only [Nat.add_eq] at this; omega
    have hRdUb : readRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ u.width = .ub := by
      unfold readRawPtrEndpointBytes endpointAccessCheck; simp only [hResEp, hBleF]
    obtain ⟨e, hRdM, hEKind⟩ := (vg_readScalar_u8_u32_spec st.alloc initAll u off
      (by rw [hSzA, hLenA]) hProvA hMask (by omega)).1 (by rw [hSzA]; exact hOob)
    refine ⟨?_, ?_⟩
    · unfold evalRawPtrLoadCall
      simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hEq0, Bool.not_false,
        hTAl, ↓reduceIte, hIntStep, hRdUb]
    · rw [hMiriEvalEq, hMAl, hRdM]; rcases hEKind with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨_, rfl⟩
  case cUninit =>
    intro hAl hIn hF
    have hTAl := hCheckAlT true (by simp [hAl])
    have hMAl : Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)) u.miriAlign = .ok true := by
      rw [vg_size_isAligned_uint, Miri.ABI.Size.ofBytes, hModEq]; simp [hAl]
    have hBleT : Nat.ble (Nat.add off u.width) ga.bytes.length = true := Nat.ble_eq.mpr hIn
    have hWin : Nat.ble 0 off = true := rfl
    have hGaNone := hInitBytes.2 hF
    have hSliceEq : ((ga.bytes.drop off).take u.width).map optByteToAbstract = List.replicate u.width .uninit := by
      rw [hGaNone, List.drop_replicate, List.take_replicate,
        show min u.width (ga.bytes.length - off) = u.width by omega, List.map_replicate]; rfl
    have hRdOk : readRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ u.width =
        .ok (s.memory.borrows, List.replicate u.width .uninit) := by
      unfold readRawPtrEndpointBytes endpointAccessCheck endpointBorrowsAfterRead readRootAbstractBytes
      simp only [hResEp, seq_length_eq, hBleT, hEq0, hWin, Bool.true_and,
        show layoutPointerBytes wLayouts = 8 from rfl,
        globalAllocSlice_no_relocs ga hRel0, sliceAbstractBytes_map_opt ga.bytes off u.width hIn,
        hSliceEq]
    have hDecUb : decodeRawPtrLoadValue s.memory wBody.localDecls wLayouts
        { kind := simRigidTy u, layoutIdx := simLayIdx u } (List.replicate u.width .uninit) = .ub := by
      cases u <;> (
        unfold decodeRawPtrLoadValue validateTypedBytes
        dsimp only [simRigidTy, simLayIdx, List.replicate, resolveConsistentLayout?,
          consistentExplicitLayout?, wLayouts, get?, List.getElem?_cons_succ, List.getElem?_cons_zero,
          validateTypedBytesForLayoutIdx, validateScalarLayoutBytes, hasUninitByte]; rfl)
    obtain ⟨bad, hRdM⟩ := (vg_readScalar_u8_u32_spec st.alloc initAll u off
      (by rw [hSzA, hLenA]) hProvA hMask (by omega)).2.1 (by rw [hSzA]; exact hIn) hF
    refine ⟨?_, ?_⟩
    · unfold evalRawPtrLoadCall
      simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hEq0, Bool.not_false,
        hTAl, ↓reduceIte, hIntStep, hRdOk, hDecUb]
    · rw [hMiriEvalEq, hMAl, hRdM]; exact ⟨_, rfl⟩
  case cOk =>
    intro hAl hIn hT
    have hTAl := hCheckAlT true (by simp [hAl])
    have hMAl : Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)) u.miriAlign = .ok true := by
      rw [vg_size_isAligned_uint, Miri.ABI.Size.ofBytes, hModEq]; simp [hAl]
    obtain ⟨raw, hRawGa⟩ := hInitBytes.1 hT
    have hRawArr : (vgAllocRaw st.alloc).toList = raw := hRel.raw_eq_of_all_init hRawGa
    let ds : List UInt8 := (raw.drop off).take u.width
    have hDsLen : ds.length = u.width := by
      have hrl : raw.length = ga.bytes.length := by rw [hRawGa, List.length_map]
      simp [ds]; omega
    have hDsGa : (ga.bytes.drop off).take u.width = ds.map some := by
      rw [hRawGa, ← List.map_drop, ← List.map_take]
    have hExEq : ((vgAllocRaw st.alloc).extract off (off + u.width)).toList = ds := by
      rw [Array.toList_extract, hRawArr, List.extract_eq_take_drop, Nat.add_sub_cancel_left]
    have hRdM := (vg_readScalar_u8_u32_spec st.alloc initAll u off
      (by rw [hSzA, hLenA]) hProvA hMask (by omega)).2.2 (by rw [hSzA]; exact hIn) hT
    rw [hExEq] at hRdM
    have hBleT : Nat.ble (Nat.add off u.width) ga.bytes.length = true := Nat.ble_eq.mpr hIn
    have hWin : Nat.ble 0 off = true := rfl
    have hRdOk : readRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ u.width =
        .ok (s.memory.borrows, ds.map (fun b => AbstractByte.init b none)) := by
      unfold readRawPtrEndpointBytes endpointAccessCheck endpointBorrowsAfterRead readRootAbstractBytes
      simp only [hResEp, seq_length_eq, hBleT, hEq0, hWin, Bool.true_and,
        show layoutPointerBytes wLayouts = 8 from rfl,
        globalAllocSlice_no_relocs ga hRel0, sliceAbstractBytes_map_opt ga.bytes off u.width hIn,
        hDsGa, List.map_map]
      rfl
    have hDecOk : decodeRawPtrLoadValue s.memory wBody.localDecls wLayouts
        { kind := simRigidTy u, layoutIdx := simLayIdx u }
        (ds.map (fun b => AbstractByte.init b none)) =
        .ok (.scalar ⟨lmLeValue ds, u.width⟩) := by
      cases u with
      | u8 =>
        match hEq : ds with
        | [b0] => exact u8_decode_roundtrip s.memory b0
        | [] | _ :: _ :: _ => simp [LMUintTy.width] at hDsLen
      | u32 =>
        match hEq : ds with
        | [b0, b1, b2, b3] => exact u32_decode_roundtrip s.memory b0 b1 b2 b3
        | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
          simp [LMUintTy.width] at hDsLen
    obtain ⟨slot, hGetSlot, hSlotNe⟩ := hDestSlot
    obtain ⟨hSetLoc, hGetLoc'⟩ := seq_set?_of_get?_some s.frame.locals destLoc slot
      (.init (.scalar ⟨lmLeValue ds, u.width⟩)) hGetSlot
    have hValLt : lmLeValue ds < 2 ^ (8 * u.width) := by rw [← hDsLen]; exact lmLeValue_lt ds
    have hValTy : validateValueForTy? wLayouts
        (placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] })
        (.scalar ⟨lmLeValue ds, u.width⟩) = true := by
      rw [hDestTy]
      cases u with
      | u8 =>
        simp only [LMUintTy.width] at hValLt
        have hlt : Nat.blt (lmLeValue ds) 256 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
        simp [validateValueForTy?, simRigidTy, simLayIdx]
      | u32 =>
        simp only [LMUintTy.width] at hValLt
        have hlt : Nat.blt (lmLeValue ds) 4294967296 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
        simp [validateValueForTy?, simRigidTy, simLayIdx]
    let s' : MachineState := {
      frame := ⟨targetBb, 0, s.frame.locals.set destLoc (.init (.scalar ⟨lmLeValue ds, u.width⟩))⟩,
      memory := { s.memory with
        borrows := invalidateConflictingBorrows s.memory.borrows destLoc .none (length s.memory.callStack) } }
    have hWrRet : writeRawPtrIntrinsicReturn s wBody.localDecls wLayouts s.frame.locals
        { local_ := destLoc, projection := [] } (.some targetBb) (.scalar ⟨lmLeValue ds, u.width⟩) =
        MirStepNode.step s' := by
      have hDeclsCons : ∃ d ds_, wBody.localDecls = d :: ds_ := ⟨_, _, rfl⟩
      rcases hDeclsCons with ⟨d, dsDecls, hDeclsEq⟩
      unfold writeRawPtrIntrinsicReturn writeIntrinsicReturnWithProtectors writeReturnDestination
      rw [hValTy, hDeclsEq]
      cases hSlot : slot with
      | dead => exact absurd hSlot hSlotNe
      | uninit => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
      | init _ => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
    let msc : Miri.Memory.ScalarInt := vgUintScalarInt u (lmLeValue ds)
    let st' : VolatileGlobalState := { st with retVal? := some (Scalar.fromScalarInt msc), nextBlock? := some targetBb }
    refine ⟨s', st', msc, ds, hDsGa, ?_, hGetLoc', ?_, rfl, rfl,
      ⟨hValLt, vgUintScalarInt_size u _, vgUintScalarInt_data u _ hValLt⟩, hRel⟩
    · unfold evalRawPtrLoadCall
      simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hEq0, Bool.not_false,
        hTAl, ↓reduceIte, hIntStep, hRdOk, hDecOk, hWrRet]
    · rw [hMiriEvalEq, hMAl, hRdM]

theorem sim_volatile_store_intrinsics_eval
    (u : LMUintTy) (s : MachineState) (ga : CapturedAllocation) (off v : Nat)
    (target : ResolvedCallTarget) (argOps : List Operand)
    (destLoc : Nat) (targetBb : BasicBlockIdx)
    (st : VolatileGlobalState) (raw : List UInt8)
    (hAllocId : ga.allocId ≠ 0)
    (hAlign : u.width ≤ ga.align.bytes)
    (hBaseDiv : u.width ∣ st.baseAddr.toNat)
    (hOffFit : st.baseAddr.toNat + off + u.width < 2 ^ 64)
    (hv : v < 2 ^ (8 * u.width))
    (hNoBor : lookupBorrow s.memory.borrows ga.allocId = .none)
    (hGlob : lookupGlobalAlloc s.memory.globals ga.allocId = .some ga)
    (hBytes : ga.bytes = raw.map some)
    (hRel : RelGlobalAlloc ga st.baseAddr st.allocId st.alloc)
    (hMask : st.alloc.initializationMask = InitMask.new st.alloc.byteSize true)
    (hPt : resolveIntrinsicPointeeTy? target wBody.localDecls wLayouts argOps = .some (simRigidTy u))
    (hFull : resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts argOps (simRigidTy u) =
      { kind := simRigidTy u, layoutIdx := simLayIdx u })
    (hDestTy : placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] } =
      .some { kind := .tuple [], layoutIdx := 0 })
    (hDestSlot : ∃ slot, get? s.frame.locals destLoc = .some slot ∧ slot ≠ .dead)
    (hNoProt : hasProtectedWriteConflict s.memory.borrows s.memory.activeProtectors
      destLoc .none .nil 0 0 (length s.memory.callStack) = false) :
    let h := volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64
    let ptrOp := vgPtrOp annealTargetDataLayout u st.allocId (st.baseAddr + UInt64.ofNat off)
    let valOp := vgUintOp u v
    let tRes := evalRawPtrStoreCall true true s target wBody.localDecls wLayouts argOps
      [.ptr ⟨ga.allocId, off⟩ 8, .scalar ⟨v, u.width⟩] s.frame.locals
      { local_ := destLoc, projection := [] } (.some targetBb)
    let mRes := Intrinsics.eval h () "volatile_store" #[] #[ptrOp, valOp] (.ret vgUnitLayout) (some targetBb) st
    (off % u.width ≠ 0 →
      tRes = MirStepNode.fail .ub ∧
      mRes = .error (.undefinedBehavior "misaligned pointer") st) ∧
    (off % u.width = 0 → ga.mutability = .not →
      tRes = MirStepNode.fail .ub ∧
      mRes = .error (.undefinedBehavior "write to read-only allocation") st) ∧
    (off % u.width = 0 → ga.mutability = .mut → ga.bytes.length < off + u.width →
      tRes = MirStepNode.fail .ub ∧
      mRes = .error (.undefinedBehavior "memory access out of bounds") st) ∧
    (off % u.width = 0 → ga.mutability = .mut → off + u.width ≤ ga.bytes.length →
      ∃ s' ga' st',
        tRes = MirStepNode.step s' ∧
        lookupGlobalAlloc s'.memory.globals ga.allocId = .some ga' ∧
        ga'.bytes = (raw.take off ++ lmLeBytes v u.width ++ raw.drop (off + u.width)).map some ∧
        mRes = .ok true st' ∧
        st'.nextBlock? = some targetBb ∧
        RelGlobalAlloc ga' st'.baseAddr st'.allocId st'.alloc) := by
  dsimp only
  have ⟨hRel0, hPow2, hMutIff, hSzA, hLenA, h64, hBaseNz, hBaseFit, hProvA, _, _, hAidEq⟩ := hRel
  have hAidNz : Nat.beq ga.allocId 0 = false := by
    cases hb : Nat.beq ga.allocId 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hAllocId
  have hAlPos : Nat.blt 0 ga.align.bytes = true := by
    unfold Nat.blt; rw [Nat.ble_eq]; cases u <;> simp [LMUintTy.width] at hAlign <;> omega
  have hRawArr : (vgAllocRaw st.alloc).toList = raw := hRel.raw_eq_of_all_init hBytes
  have hNull : isNullThinPtr s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .some false := by
    unfold isNullThinPtr; simp [layoutPointerBytes, wLayouts, hAidNz]
  have hSized : isUnsizedRigidTy 8 (simRigidTy u) = false := by cases u <;> rfl
  have hInh : isUninhabitedTy wBody.localDecls wLayouts 8
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = false := by cases u <;> rfl
  have hElemLay : resolveRawPtrElemLayout? wBody.localDecls wLayouts (simRigidTy u)
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = .some (u.width, u.width) := by
    cases u <;> rfl
  have hIsize : Nat.ble u.width (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1) = true := by
    cases u <;> rfl
  have hEq0 : Nat.beq u.width 0 = false := by cases u <;> rfl
  have hNz : Bool.not (Nat.beq u.width 0) = true := by cases u <;> rfl
  have hIntStep : rawPtrIntAddrAccessStep? true s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .none := by
    unfold rawPtrIntAddrAccessStep? rawAccessIntAddr?
    simp [layoutPointerBytes, wLayouts, hAidNz]
  have hEncTrusted : encodeRawPtrStoreValue s.memory wBody.localDecls wLayouts
      { kind := simRigidTy u, layoutIdx := simLayIdx u } u.width (.scalar ⟨v, u.width⟩) =
      .ok ((lmLeBytes v u.width).map (fun b => AbstractByte.init b none)) := by
    cases u with
    | u8 =>
      simp only [LMUintTy.width] at hv
      have hlt : Nat.blt v 256 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
      have hBB : validateBlackBoxValue s.memory wBody.localDecls wLayouts defaultCodecFuel
          { kind := .uint .u8, layoutIdx := 1 } (.scalar ⟨v, 1⟩) = .valid := by
        unfold validateBlackBoxValue; dsimp only [scalarModulus]; rw [hlt]; rfl
      have hEnc : encodeRawValueBytes s.memory wBody.localDecls wLayouts defaultCodecFuel
          (.some { kind := .uint .u8, layoutIdx := 1 }) (.scalar ⟨v, 1⟩) =
          .some [.init (UInt8.ofNat (v % 256)) none] := by
        unfold encodeRawValueBytes
        dsimp only [resolveConsistentLayout?, consistentExplicitLayout?, wLayouts,
          get?, List.getElem?_cons_succ, List.getElem?_cons_zero, encodeLeafForScalarLayout,
          encodeScalarBytes, encodeLittleEndianBytes, encodePlainLittleEndianBytes]
        change Option.some [AbstractByte.init (UInt8.ofNat v) none] = _
        rw [uint8_ofNat_mod]
      unfold encodeRawPtrStoreValue
      dsimp only [simRigidTy, simLayIdx, LMUintTy.width, lmLeBytes, List.map, rawPtrBareScalarStructLayout?]
      rw [hBB, hEnc]; rfl
    | u32 =>
      simp only [LMUintTy.width] at hv
      have hlt : Nat.blt v 4294967296 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
      have hBB : validateBlackBoxValue s.memory wBody.localDecls wLayouts defaultCodecFuel
          { kind := .uint .u32, layoutIdx := 2 } (.scalar ⟨v, 4⟩) = .valid := by
        unfold validateBlackBoxValue; dsimp only [scalarModulus]; rw [hlt]; rfl
      have hEnc : encodeRawValueBytes s.memory wBody.localDecls wLayouts defaultCodecFuel
          (.some { kind := .uint .u32, layoutIdx := 2 }) (.scalar ⟨v, 4⟩) =
          .some ((lmLeBytes v 4).map (fun b => AbstractByte.init b none)) := by
        unfold encodeRawValueBytes
        dsimp only [resolveConsistentLayout?, consistentExplicitLayout?, wLayouts,
          get?, List.getElem?_cons_succ, List.getElem?_cons_zero, encodeLeafForScalarLayout,
          encodeScalarBytes, encodeLittleEndianBytes, encodePlainLittleEndianBytes, lmLeBytes, List.map]
        change Option.some [AbstractByte.init (UInt8.ofNat v) none,
          AbstractByte.init (UInt8.ofNat (v / 256)) none,
          AbstractByte.init (UInt8.ofNat (v / 256 / 256)) none,
          AbstractByte.init (UInt8.ofNat (v / 256 / 256 / 256)) none] = _
        simp only [uint8_ofNat_mod]
      unfold encodeRawPtrStoreValue
      dsimp only [simRigidTy, simLayIdx, LMUintTy.width, rawPtrBareScalarStructLayout?]
      rw [hBB, hEnc]; rfl
  have hResEp : resolveLiveMemEndpoint s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ =
      .ok { allocKey := .global ga.allocId, allocSize := length ga.bytes, effOff := off,
            tagWindow := .some (0, length ga.bytes), borrow? := .none, globalAlloc? := .some ga,
            targetDecls := wBody.localDecls, targetLayouts := wLayouts,
            rootTy? := .none, rootSlot? := .none, rootAlign? := .some ga.align.bytes } := by
    unfold resolveLiveMemEndpoint; simp only [hNoBor, hGlob, hPow2, ProvenancePtr.tag]
  have hAddrNat : (st.baseAddr + UInt64.ofNat off).toNat = st.baseAddr.toNat + off := by
    rw [UInt64.toNat_add, vg_u64_toNat_ofNat (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  have hAddrNz : (st.baseAddr + UInt64.ofNat off == 0) = false := by
    cases hb : (st.baseAddr + UInt64.ofNat off == 0)
    · rfl
    · have := congrArg UInt64.toNat (eq_of_beq hb); rw [hAddrNat] at this; simp at this; omega
  have hModEq : (st.baseAddr + UInt64.ofNat off).toNat % u.width = off % u.width := by
    rw [hAddrNat]; obtain ⟨k, hk⟩ := hBaseDiv; rw [hk, Nat.mul_add_mod]
  have hSubAddr : (st.baseAddr + UInt64.ofNat off) - st.baseAddr = UInt64.ofNat off := by
    apply UInt64.toNat_inj.mp
    have hLe : st.baseAddr ≤ st.baseAddr + UInt64.ofNat off := by rw [UInt64.le_iff_toNat_le, hAddrNat]; omega
    rw [UInt64.toNat_sub_of_le _ _ hLe, hAddrNat, vg_u64_toNat_ofNat (by omega)]; omega
  have hNotLtBase : ¬ (st.baseAddr + UInt64.ofNat off < st.baseAddr) := by
    rw [UInt64.lt_iff_toNat_lt, hAddrNat]; omega
  have hResolveM : vgResolveOffset st ⟨Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off),
      some (.concrete st.allocId BorTag.one)⟩ = .ok (Miri.ABI.Size.ofBytes (UInt64.ofNat off)) := by
    unfold vgResolveOffset; simp [Miri.ABI.Size.ofBytes, hNotLtBase, hSubAddr]
  have hCheckAlT : ∀ b : Bool, decide (off % u.width = 0) = b →
      checkRawPtrAccessAligned s s.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨ga.allocId, off⟩ 8) u.width true = if b then .ok () else .ub := by
    intro b hb
    unfold checkRawPtrAccessAligned
    cases u with
    | u8 =>
      have hbT : b = true := by rw [← hb]; simp [LMUintTy.width, Nat.mod_one]
      subst hbT
      simp [layoutPointerBytes, wLayouts, LMUintTy.width, hAidNz]
    | u32 =>
      have hMod : Nat.beq (Nat.mod off 4) 0 = b := by
        rw [← hb]; change Nat.beq (off % 4) 0 = decide (off % 4 = 0)
        by_cases h : off % 4 = 0
        · simp [h]
        · rw [decide_eq_false h]; cases hb0 : Nat.beq (off % 4) 0
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb0) h
      simp only [layoutPointerBytes, wLayouts, LMUintTy.width, hAidNz, hNoBor, hGlob, hPow2,
        ProvenancePtr.tag, checkKnownAllocAlign, hAlPos,
        show Nat.ble 4 ga.align.bytes = true from Nat.ble_eq.mpr hAlign, hMod,
        show Nat.beq 8 (Nat.div 64 8) = true from rfl,
        show Nat.ble 4 1 = false from rfl, Bool.false_and]
      cases b <;> rfl
  have hMiriEvalEq :
      Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) ()
        "volatile_store" #[]
        #[vgPtrOp annealTargetDataLayout u st.allocId (st.baseAddr + UInt64.ofNat off), vgUintOp u v]
        (.ret vgUnitLayout) (some targetBb) st =
      match Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)) u.miriAlign with
      | .ok true =>
        match Allocation.writeScalar annealTargetDataLayout
            (allocRange (Miri.ABI.Size.ofBytes (UInt64.ofNat off)) (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)))
            (Scalar.fromScalarInt (vgUintScalarInt u v)) st.alloc with
        | .ok () alloc' => .ok true { st with alloc := alloc', nextBlock? := some targetBb }
        | .error e _ => .error (vgAllocErrToStepError e) st
      | .ok false => .error (.undefinedBehavior "misaligned pointer") st
      | .error e => .error (.invalidProgram (toString e)) st := by
    rw [miri_intrinsics_eval_volatile_store]
    cases u <;> (
      simp only [volatileGlobalIntrinsicHooks, vgPtrOp, vgUintOp, LMUintTy.ptrLayout,
        LMUintTy.ptrTyId, LMUintTy.miriLayout, LMUintTy.miriAlign, LMUintTy.width,
        scalarLayoutData, translateSizeBytes,
        show translateAlignBytes 1 = { pow2 := 0 } by decide,
        show translateAlignBytes 4 = { pow2 := 2 } by decide,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, throw, throwThe,
        MonadExceptOf.throw, 
        Miri.Interpreter.Immediate.toScalar, vg_scalar_fromPointer_toPointer,
        show (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)).bytes = st.baseAddr + UInt64.ofNat off from rfl,
        hAddrNz, Bool.false_eq_true, ↓reduceIte,
        vgCheckAlign_eq]
      cases Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)) _ with
      | error e => dsimp only [EStateM.pure, EStateM.bind]
      | ok b =>
        cases b with
        | false => dsimp only [EStateM.pure, EStateM.bind]
        | true =>
          dsimp only [EStateM.pure, EStateM.bind]
          rw [hResolveM]
          dsimp only
          cases Allocation.writeScalar annealTargetDataLayout _ _ st.alloc <;> rfl)
  have hWrSpec := vg_writeScalar_u8_u32_spec st.alloc u off v (by rw [hSzA, hLenA]) hProvA hMask hv (by omega)
  refine ⟨?cMis, ?cRO, ?cOob, ?cOk⟩
  case cMis =>
    intro hMis
    have hTAl := hCheckAlT false (by simp [hMis])
    have hMAl : Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)) u.miriAlign = .ok false := by
      rw [vg_size_isAligned_uint, Miri.ABI.Size.ofBytes, hModEq]; simp [hMis]
    refine ⟨?_, by rw [hMiriEvalEq, hMAl]⟩
    unfold evalRawPtrStoreCall
    simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hNz, 
      hEncTrusted, hTAl, Bool.false_eq_true, ↓reduceIte]
  case cRO =>
    intro hAl hRO
    have hTAl := hCheckAlT true (by simp [hAl])
    have hMAl : Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)) u.miriAlign = .ok true := by
      rw [vg_size_isAligned_uint, Miri.ABI.Size.ofBytes, hModEq]; simp [hAl]
    have hARo : st.alloc.mutability = .Not := hRel.mut_iff.2 hRO
    have hWrUb : writeRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩
        ((lmLeBytes v u.width).map (fun b => AbstractByte.init b none)) = .ub := by
      unfold writeRawPtrEndpointBytes endpointAccessCheck rawPtrEndpointWritable
      simp only [hResEp, seq_length_eq, List.length_map, lmLeBytes_length]
      cases Nat.ble (Nat.add off u.width) ga.bytes.length with
      | false => rfl
      | true => simp [hRO, hEq0, show Nat.ble 0 off = true from rfl]
    refine ⟨?_, by rw [hMiriEvalEq, hMAl, hWrSpec.1 hARo]; rfl⟩
    unfold evalRawPtrStoreCall
    simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hEq0, Bool.not_false,
      hEncTrusted, hTAl, ↓reduceIte, hIntStep, hWrUb]
  case cOob =>
    intro hAl hMut hOob
    have hTAl := hCheckAlT true (by simp [hAl])
    have hMAl : Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)) u.miriAlign = .ok true := by
      rw [vg_size_isAligned_uint, Miri.ABI.Size.ofBytes, hModEq]; simp [hAl]
    have hAMut : st.alloc.mutability = .Mut := hRel.mut_iff.1 hMut
    have hBleF : Nat.ble (Nat.add off u.width) ga.bytes.length = false := by
      cases hb : Nat.ble (Nat.add off u.width) ga.bytes.length
      · rfl
      · have := Nat.le_of_ble_eq_true hb; simp only [Nat.add_eq] at this; omega
    have hWrUb : writeRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩
        ((lmLeBytes v u.width).map (fun b => AbstractByte.init b none)) = .ub := by
      unfold writeRawPtrEndpointBytes endpointAccessCheck
      simp only [hResEp, seq_length_eq, List.length_map, lmLeBytes_length, hBleF]
    obtain ⟨r', s', hWrM⟩ := hWrSpec.2.1 hAMut (by rw [hSzA]; exact hOob)
    refine ⟨?_, by rw [hMiriEvalEq, hMAl, hWrM]; rfl⟩
    unfold evalRawPtrStoreCall
    simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hEq0, Bool.not_false,
      hEncTrusted, hTAl, ↓reduceIte, hIntStep, hWrUb]
  case cOk =>
    intro hAl hMut hIn
    have hTAl := hCheckAlT true (by simp [hAl])
    have hMAl : Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)) u.miriAlign = .ok true := by
      rw [vg_size_isAligned_uint, Miri.ABI.Size.ofBytes, hModEq]; simp [hAl]
    have hAMut : st.alloc.mutability = .Mut := hRel.mut_iff.1 hMut
    obtain ⟨a', hWrM, hSz', hLen', hMut', hProv', hMask', hRaw'⟩ := hWrSpec.2.2 hAMut (by rw [hSzA]; exact hIn)
    rw [hRawArr] at hRaw'
    let newRaw : List UInt8 := raw.take off ++ lmLeBytes v u.width ++ raw.drop (off + u.width)
    let ga' : CapturedAllocation :=
      { allocId := ga.allocId, bytes := newRaw.map some, relocations := [], align := ga.align, mutability := ga.mutability }
    have hNewLen : ga'.bytes.length = ga.bytes.length := by
      have hrl : raw.length = ga.bytes.length := by rw [hBytes, List.length_map]
      simp [ga', newRaw, lmLeBytes_length]; omega
    have hBleT : Nat.ble (Nat.add off u.width) ga.bytes.length = true := Nat.ble_eq.mpr hIn
    have hWrAt : writeAbstractBytesAt (ga.bytes.map optByteToAbstract) off
        ((lmLeBytes v u.width).map (fun b => AbstractByte.init b none)) =
        .some (ga'.bytes.map optByteToAbstract) := by
      rw [writeAbstractBytesAt_eq _ _ off (by simp [lmLeBytes_length]; exact hIn)]
      congr 1
      simp [ga', newRaw, hBytes, lmLeBytes_length, List.map_append, List.map_take, List.map_drop, List.map_map, Function.comp_def, optByteToAbstract]
    obtain ⟨gs', hUpdGs, hLuGs⟩ := updateGlobalAllocById_some_of_lookup s.memory.globals ga ga' rfl hGlob
    have hCommit : writeRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩
        ((lmLeBytes v u.width).map (fun b => AbstractByte.init b none)) =
        .ok (s.frame.locals, { s.memory with globals := gs' }) := by
      have hWin : Nat.ble 0 off = true := rfl
      unfold writeRawPtrEndpointBytes endpointAccessCheck rawPtrEndpointWritable
        endpointBorrowsAfterWrite readRootAbstractBytes commitRootAbstractBytes
      simp only [hResEp, seq_length_eq, List.length_map, lmLeBytes_length, hBleT, hEq0, hWin,
        Bool.true_and, show layoutPointerBytes wLayouts = 8 from rfl,
        hMut, globalAllocSlice_no_relocs ga hRel0, hWrAt, List.length_map, hNewLen, Nat.beq_refl,
        abstractBytesToGlobalOptBytes_map_opt, buildGlobalRelocsAux_map_opt]
      have hReread : globalAllocSliceToAbstractBytes ga' 0 ga.bytes.length 8 =
          .some (ga'.bytes.map optByteToAbstract) := by
        rw [← hNewLen]; exact globalAllocSlice_no_relocs ga' rfl
      have hGa'Mut : (⟨ga.allocId, ga'.bytes, [], ga.align, .mut⟩ : CapturedAllocation) = ga' := by
        dsimp only [ga']; rw [hMut]
      rw [hGa'Mut, hReread]; dsimp only; rw [abstractBytesEq_refl_opt]; dsimp only; rw [hUpdGs]
    obtain ⟨slot, hGetSlot, hSlotNe⟩ := hDestSlot
    obtain ⟨hSetLoc, _⟩ := seq_set?_of_get?_some s.frame.locals destLoc slot (.init .unit) hGetSlot
    have hValTy : validateValueForTy? wLayouts
        (placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] }) .unit = true := by
      rw [hDestTy]
    let s' : MachineState := {
      frame := ⟨targetBb, 0, s.frame.locals.set destLoc (.init .unit)⟩,
      memory := { s.memory with
        globals := gs',
        borrows := invalidateConflictingBorrows s.memory.borrows destLoc .none (length s.memory.callStack) } }
    have hWrRet : writeRawPtrIntrinsicReturn { s with memory := { s.memory with globals := gs' } }
        wBody.localDecls wLayouts s.frame.locals
        { local_ := destLoc, projection := [] } (.some targetBb) .unit = MirStepNode.step s' := by
      have hDeclsCons : ∃ d ds_, wBody.localDecls = d :: ds_ := ⟨_, _, rfl⟩
      rcases hDeclsCons with ⟨d, dsDecls, hDeclsEq⟩
      unfold writeRawPtrIntrinsicReturn writeIntrinsicReturnWithProtectors writeReturnDestination
      rw [hValTy, hDeclsEq]
      cases hSlot : slot with
      | dead => exact absurd hSlot hSlotNe
      | uninit => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
      | init _ => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
    let st' : VolatileGlobalState := { st with alloc := a', nextBlock? := some targetBb }
    have hRel' : RelGlobalAlloc ga' st'.baseAddr st'.allocId st'.alloc :=
      RelGlobalAlloc.of_raw_init rfl hPow2 (by simp [st', ga', hMut, hMut']) rfl
        (by rw [hSz', hSzA, hNewLen]) (by rw [hLen', hLenA, hNewLen]) (by rw [hNewLen]; exact h64)
        hBaseNz (by rw [hNewLen]; exact hBaseFit) hProv' (by rw [hSz']; exact hMask') hRaw' hAidEq
    refine ⟨s', ga', st', ?_, hLuGs, rfl, by rw [hMiriEvalEq, hMAl, hWrM], rfl, hRel'⟩
    unfold evalRawPtrStoreCall
    simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hEq0, Bool.not_false,
      hEncTrusted, hTAl, ↓reduceIte, hIntStep, hCommit, hWrRet]

theorem sim_volatile_set_memory_intrinsics_eval
    (u : LMUintTy) (s : MachineState) (ga : CapturedAllocation) (off : Nat)
    (byte : UInt8) (count : UInt64)
    (target : ResolvedCallTarget) (argOps : List Operand)
    (destLoc : Nat) (targetBb : BasicBlockIdx)
    (st : VolatileGlobalState) (raw : List UInt8)
    (hAllocId : ga.allocId ≠ 0)
    (hAlign : u.width ≤ ga.align.bytes)
    (hOffAl : off % u.width = 0)
    (hBaseFitOff : st.baseAddr.toNat + off < 2 ^ 64)
    (hNoBor : lookupBorrow s.memory.borrows ga.allocId = .none)
    (hGlob : lookupGlobalAlloc s.memory.globals ga.allocId = .some ga)
    (hBytes : ga.bytes = raw.map some)
    (hRel : RelGlobalAlloc ga st.baseAddr st.allocId st.alloc)
    (hMask : st.alloc.initializationMask = InitMask.new st.alloc.byteSize true)
    (hPt : resolveIntrinsicPointeeTy? target wBody.localDecls wLayouts argOps = .some (simRigidTy u))
    (hFull : resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts argOps (simRigidTy u) =
      { kind := simRigidTy u, layoutIdx := simLayIdx u })
    (hDestTy : placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] } =
      .some { kind := .tuple [], layoutIdx := 0 })
    (hDestSlot : ∃ slot, get? s.frame.locals destLoc = .some slot ∧ slot ≠ .dead)
    (hNoProt : hasProtectedWriteConflict s.memory.borrows s.memory.activeProtectors
      destLoc .none .nil 0 0 (length s.memory.callStack) = false) :
    let h := volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64
    let dstOp := vgPtrOp annealTargetDataLayout u st.allocId (st.baseAddr + UInt64.ofNat off)
    let tRes := evalVolatileSetMemoryCall s target wBody.localDecls wLayouts argOps
      [.ptr ⟨ga.allocId, off⟩ 8, .scalar ⟨byte.toNat, 1⟩, .scalar ⟨count.toNat, 8⟩]
      s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb)
    let mRes := Intrinsics.eval h () "volatile_set_memory" #[]
      #[dstOp, vgU8Op byte, vgUsizeOp annealTargetDataLayout count]
      (.ret vgUnitLayout) (some targetBb) st
    let total := count.toNat * u.width
    (2 ^ 63 - 1 < total →
      tRes = MirStepNode.fail .ub ∧
      mRes = .error (.undefinedBehavior "overflow computing total size of write_bytes") st) ∧
    (count = 0 →
      ∃ s' st',
        tRes = MirStepNode.step s' ∧
        lookupGlobalAlloc s'.memory.globals ga.allocId = .some ga ∧
        mRes = .ok true st' ∧
        st'.nextBlock? = some targetBb ∧
        RelGlobalAlloc ga st'.baseAddr st'.allocId st'.alloc) ∧
    (0 < count.toNat → total ≤ 2 ^ 63 - 1 → off + total ≤ ga.bytes.length → ga.mutability = .not →
      tRes = MirStepNode.fail .ub ∧
      mRes = .error (.undefinedBehavior "write to read-only allocation") st) ∧
    (0 < count.toNat → total ≤ 2 ^ 63 - 1 → off + total < 2 ^ 64 → ga.bytes.length < off + total →
      tRes = MirStepNode.fail .ub ∧
      mRes = .error (.undefinedBehavior "memory access out of bounds") st) ∧
    (0 < count.toNat → total ≤ 2 ^ 63 - 1 → off + total ≤ ga.bytes.length → ga.mutability = .mut →
      ∃ s' ga' st',
        tRes = MirStepNode.step s' ∧
        lookupGlobalAlloc s'.memory.globals ga.allocId = .some ga' ∧
        ga'.bytes = (raw.take off ++ List.replicate total byte ++ raw.drop (off + total)).map some ∧
        mRes = .ok true st' ∧
        st'.nextBlock? = some targetBb ∧
        RelGlobalAlloc ga' st'.baseAddr st'.allocId st'.alloc) := by
  dsimp only
  have ⟨hRel0, hPow2, hMutIff, hSzA, hLenA, h64, hBaseNz, hBaseFit, hProvA, _, _, hAidEq⟩ := hRel
  have hAidNz : Nat.beq ga.allocId 0 = false := by
    cases hb : Nat.beq ga.allocId 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hAllocId
  have hAlPos : Nat.blt 0 ga.align.bytes = true := by
    unfold Nat.blt; rw [Nat.ble_eq]; cases u <;> simp [LMUintTy.width] at hAlign <;> omega
  have hRawArr : (vgAllocRaw st.alloc).toList = raw := hRel.raw_eq_of_all_init hBytes
  have hNull : isNullThinPtr s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .some false := by
    unfold isNullThinPtr; simp [layoutPointerBytes, wLayouts, hAidNz]
  have hByteDec : decodeVolatileSetByte? (.scalar ⟨byte.toNat, 1⟩) = .ok byte.toNat := by
    have hb : byte.toNat < 256 := byte.toFin.isLt
    have hlt : Nat.blt byte.toNat 256 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
    unfold decodeVolatileSetByte?; simp [hlt]
  have hCntDec : decodeUsizeArg? s.memory (layoutPointerBytes wLayouts) (.scalar ⟨count.toNat, 8⟩) = .ok count.toNat := by
    have hc : count.toNat < 2 ^ 64 := by simpa [UInt64.size] using count.toNat_lt_size
    have hlt : Nat.blt count.toNat (scalarModulus 8) = true := by
      unfold Nat.blt; rw [Nat.ble_eq]; change count.toNat + 1 ≤ 2 ^ 64; omega
    unfold decodeUsizeArg?; simp [layoutPointerBytes, wLayouts, hlt]
  have hSized : isUnsizedRigidTy 8 (simRigidTy u) = false := by cases u <;> rfl
  have hElemLay : resolveRawPtrElemLayout? wBody.localDecls wLayouts (simRigidTy u)
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = .some (u.width, u.width) := by
    cases u <;> rfl
  have hElemNz : Nat.beq u.width 0 = false := by cases u <;> rfl
  have hResEp : resolveLiveMemEndpoint s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ =
      .ok { allocKey := .global ga.allocId, allocSize := length ga.bytes, effOff := off,
            tagWindow := .some (0, length ga.bytes), borrow? := .none, globalAlloc? := .some ga,
            targetDecls := wBody.localDecls, targetLayouts := wLayouts,
            rootTy? := .none, rootSlot? := .none, rootAlign? := .some ga.align.bytes } := by
    unfold resolveLiveMemEndpoint; simp only [hNoBor, hGlob, hPow2, ProvenancePtr.tag]
  have hCheckAlT : ∀ nz : Bool,
      checkRawPtrAccessAligned s s.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨ga.allocId, off⟩ 8) u.width nz = .ok () := by
    intro nz
    unfold checkRawPtrAccessAligned
    cases u with
    | u8 => simp [layoutPointerBytes, wLayouts, LMUintTy.width, hAidNz]
    | u32 =>
      have hMod : Nat.beq (Nat.mod off 4) 0 = true := by
        change Nat.beq (off % 4) 0 = true; simpa [LMUintTy.width] using hOffAl
      simp only [layoutPointerBytes, wLayouts, LMUintTy.width, hAidNz, hNoBor, hGlob, hPow2,
        ProvenancePtr.tag, checkKnownAllocAlign, hAlPos,
        show Nat.ble 4 ga.align.bytes = true from Nat.ble_eq.mpr hAlign, hMod,
        show Nat.beq 8 (Nat.div 64 8) = true from rfl,
        show Nat.ble 4 1 = false from rfl, Bool.false_and]
  have hAddrNat : (st.baseAddr + UInt64.ofNat off).toNat = st.baseAddr.toNat + off := by
    rw [UInt64.toNat_add, vg_u64_toNat_ofNat (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  have hAddrNz : (st.baseAddr + UInt64.ofNat off == 0) = false := by
    cases hb : (st.baseAddr + UInt64.ofNat off == 0)
    · rfl
    · have := congrArg UInt64.toNat (eq_of_beq hb); rw [hAddrNat] at this; simp at this; omega
  have hSubAddr : (st.baseAddr + UInt64.ofNat off) - st.baseAddr = UInt64.ofNat off := by
    apply UInt64.toNat_inj.mp
    have hLe : st.baseAddr ≤ st.baseAddr + UInt64.ofNat off := by rw [UInt64.le_iff_toNat_le, hAddrNat]; omega
    rw [UInt64.toNat_sub_of_le _ _ hLe, hAddrNat, vg_u64_toNat_ofNat (by omega)]; omega
  have hNotLtBase : ¬ (st.baseAddr + UInt64.ofNat off < st.baseAddr) := by
    rw [UInt64.lt_iff_toNat_lt, hAddrNat]; omega
  have hResolveM : vgResolveOffset st ⟨Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off),
      some (.concrete st.allocId BorTag.one)⟩ = .ok (Miri.ABI.Size.ofBytes (UInt64.ofNat off)) := by
    unfold vgResolveOffset; simp [Miri.ABI.Size.ofBytes, hNotLtBase, hSubAddr]
  have hByteRound : UInt8.ofNat (BitVec.ofNat 128 byte.toNat).toNat = byte := by
    have hb : byte.toNat < 256 := byte.toFin.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact UInt8.ofNat_toNat
  have hCntRound : UInt64.ofNat (BitVec.ofNat 128 count.toNat).toNat = count := by
    have hc : count.toNat < 2 ^ 64 := by simpa [UInt64.size] using count.toNat_lt_size
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact UInt64.ofNat_toNat
  have hCntLt128 : ¬ (BitVec.ofNat 128 count.toNat).toNat > 18446744073709551615 := by
    have hc : count.toNat < 2 ^ 64 := by simpa [UInt64.size] using count.toNat_lt_size
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hMiriEvalEq :
      Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) ()
        "volatile_set_memory" #[]
        #[vgPtrOp annealTargetDataLayout u st.allocId (st.baseAddr + UInt64.ofNat off),
          vgU8Op byte, vgUsizeOp annealTargetDataLayout count]
        (.ret vgUnitLayout) (some targetBb) st =
      match IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) count lmIsizeMax64 with
      | none => .error (.undefinedBehavior "overflow computing total size of write_bytes") st
      | some sz =>
        if sz.bytes == 0 then .ok true { st with nextBlock? := some targetBb }
        else
          match Allocation.writeRepeatedByte (Miri.ABI.Size.ofBytes (UInt64.ofNat off)) byte
              sz.bytes (Miri.ABI.Size.ofBytes 8) st.alloc with
          | .ok () alloc' => .ok true { st with alloc := alloc', nextBlock? := some targetBb }
          | .error e _ => .error (vgAllocErrToStepError e) st := by
    rw [miri_intrinsics_eval_volatile_set_memory]
    unfold Intrinsics.writeBytes
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.pointer,
      Miri.Interpreter.Intrinsics.scalar, Miri.Interpreter.Intrinsics.usize]
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.scalar]
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.liftResult,
      Miri.Interpreter.Intrinsics.ub]
    cases u <;> (
      simp only [volatileGlobalIntrinsicHooks, vgPtrOp, vgU8Op, vgUsizeOp, vgPtrSizedScalarInt,
        LMUintTy.ptrLayout, LMUintTy.ptrTyId, LMUintTy.miriLayout, LMUintTy.width, scalarLayoutData,
        translateSizeBytes, translateAlignBytes, vgUsizeLayout,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, throw, throwThe,
        MonadExceptOf.throw, Except.bind, Except.pure, Except.mapError,
        show Miri.ABI.Size.fromBits Miri.ABI.PointerWidth.w64.bits = Miri.ABI.Size.ofBytes 8 from rfl,
        show ((Miri.ABI.Size.ofBytes 8).bytes == 0) = false from rfl,
        show ((Miri.ABI.Size.ofBytes 1).bytes == 0) = false from rfl,
        show (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off)).bytes = st.baseAddr + UInt64.ofNat off from rfl,
        bne_self_eq_false, 
        Miri.Interpreter.Immediate.toScalar, Miri.Memory.Scalar.toPointer,
        Miri.Memory.Scalar.toBitsOrPtrInternal, Miri.Memory.Pointer.withOptionalProvenance,
        Miri.Memory.Scalar.fromPointer, Miri.Memory.Scalar.fromScalarInt,
        Miri.Memory.Scalar.toUInt8, Miri.Memory.Scalar.toTargetUsize, Miri.Memory.Scalar.toUInt,
        Miri.Memory.Scalar.toBits, Miri.Memory.Scalar.toScalarInt, Miri.Memory.Scalar.tryToScalarInt,
        Miri.Memory.ScalarInt.toBits, Miri.Memory.ScalarInt.ofUInt8, Miri.Memory.ScalarInt.ofUInt64,
        Miri.Memory.ScalarInt.size,
        annealTargetDataLayout, hByteRound, hCntLt128, hCntRound, hAddrNz, Bool.false_eq_true, ↓reduceIte]
      cases IntegerOps.computeSizeInBytes _ count lmIsizeMax64 with
      | none => rfl
      | some sz =>
        simp only []
        cases sz.bytes == 0 with
        | true => rfl
        | false =>
          simp only [hResolveM]
          cases Allocation.writeRepeatedByte _ _ _ _ st.alloc <;> rfl)
  obtain ⟨slot, hGetSlot, hSlotNe⟩ := hDestSlot
  obtain ⟨hSetLoc, _⟩ := seq_set?_of_get?_some s.frame.locals destLoc slot (.init .unit) hGetSlot
  have hValTy : validateValueForTy? wLayouts
      (placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] }) .unit = true := by
    rw [hDestTy]
  have hIsizeEq : Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1 = 2 ^ 63 - 1 := rfl
  refine ⟨?cOv, ?cZero, ?cRO, ?cOob, ?cOk⟩
  case cOv =>
    intro hOv
    have hBleF : Nat.ble (Nat.mul count.toNat u.width) (2 ^ 63 - 1) = false := by
      cases hb : Nat.ble (Nat.mul count.toNat u.width) (2 ^ 63 - 1)
      · rfl
      · have := Nat.le_of_ble_eq_true hb; simp only [Nat.mul_eq] at this; omega
    have hCompNone : IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) count lmIsizeMax64 = none := by
      rw [← (isizeMax_overflow_iff_miri_64 (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) count).2]
      have hw : (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat = u.width := by cases u <;> rfl
      change Nat.ble (Nat.mul count.toNat (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat) (2 ^ 63 - 1) = false
      rw [hw]; exact hBleF
    refine ⟨?_, by rw [hMiriEvalEq, hCompNone]⟩
    unfold evalVolatileSetMemoryCall
    simp only [hNull, hByteDec, hCntDec, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq, hBleF]
  case cZero =>
    intro hC0
    subst hC0
    have hComp0 : IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) 0 lmIsizeMax64 =
        some (Miri.ABI.Size.ofBytes 0) := by cases u <;> rfl
    let s' : MachineState := {
      frame := ⟨targetBb, 0, s.frame.locals.set destLoc (.init .unit)⟩,
      memory := { s.memory with
        borrows := invalidateConflictingBorrows s.memory.borrows destLoc .none (length s.memory.callStack) } }
    have hWrRet : writeRawPtrIntrinsicReturn s wBody.localDecls wLayouts s.frame.locals
        { local_ := destLoc, projection := [] } (.some targetBb) .unit = MirStepNode.step s' := by
      have hDeclsCons : ∃ d ds_, wBody.localDecls = d :: ds_ := ⟨_, _, rfl⟩
      rcases hDeclsCons with ⟨d, dsDecls, hDeclsEq⟩
      unfold writeRawPtrIntrinsicReturn writeIntrinsicReturnWithProtectors writeReturnDestination
      rw [hValTy, hDeclsEq]
      cases hSlot : slot with
      | dead => exact absurd hSlot hSlotNe
      | uninit => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
      | init _ => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
    refine ⟨s', { st with nextBlock? := some targetBb }, ?_, hGlob, by rw [hMiriEvalEq, hComp0]; rfl, rfl, hRel⟩
    unfold evalVolatileSetMemoryCall
    have hCntDec0 : decodeUsizeArg? s.memory (layoutPointerBytes wLayouts) (.scalar ⟨0, 8⟩) = .ok 0 := hCntDec
    simp only [hNull, hByteDec, hCntDec0, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq,
      show (0 : UInt64).toNat = 0 from rfl, Nat.mul_eq, Nat.zero_mul,
      show Nat.ble 0 (2 ^ 63 - 1) = true from rfl, show Nat.beq 0 0 = true from rfl,
      Bool.not_true, hCheckAlT false, hWrRet]
  case cRO =>
    intro hPos hLeMax hIn hRO
    have hTotPos : 0 < count.toNat * u.width := by cases u <;> simp [LMUintTy.width] at * <;> omega
    have hBleT : Nat.ble (count.toNat * u.width) (2 ^ 63 - 1) = true := Nat.ble_eq.mpr hLeMax
    have hTotEq0 : Nat.beq (count.toNat * u.width) 0 = false := by
      cases hb : Nat.beq (count.toNat * u.width) 0
      · rfl
      · have := Nat.eq_of_beq_eq_true hb; omega
    have hNz : Bool.not (Nat.beq (count.toNat * u.width) 0) = true := by
      rw [hTotEq0]; rfl
    have hCompOk : IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) count lmIsizeMax64 =
        some (Miri.ABI.Size.ofBytes (UInt64.ofNat (count.toNat * u.width))) := by
      have hw : (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat = u.width := by cases u <;> rfl
      have hmax : lmIsizeMax64.bytes.toNat = 2 ^ 63 - 1 := rfl
      rw [show count.toNat * u.width = (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat * count.toNat by
        rw [hw, Nat.mul_comm]]
      rw [(miri_computeSizeInBytes_iff _ _ _).2, hw, hmax, Nat.mul_comm]
      omega
    have hSzNz : (UInt64.ofNat (count.toNat * u.width) == 0) = false := by
      cases hb : (UInt64.ofNat (count.toNat * u.width) == 0)
      · rfl
      · have := congrArg UInt64.toNat (eq_of_beq hb)
        rw [vg_u64_toNat_ofNat (by omega)] at this; simp at this; omega
    have hWrM := (vg_writeRepeatedByte_spec st.alloc off byte (count.toNat * u.width)
      (by rw [hSzA, hLenA]) hProvA hMask (by omega)).2.2.1 (by rw [hSzA]; exact hIn) hTotPos (hRel.mut_iff.2 hRO)
    have hWrUb : writeRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩
        (replicateAbstractByte (count.toNat * u.width) (.init (UInt8.ofNat byte.toNat) none)) = .ub := by
      rw [UInt8.ofNat_toNat, replicateAbstractByte_eq]
      unfold writeRawPtrEndpointBytes endpointAccessCheck rawPtrEndpointWritable
      have hWin : Nat.ble 0 off = true := rfl
      simp only [hResEp, seq_length_eq, List.length_map, List.length_replicate,
        show Nat.ble (Nat.add off (count.toNat * u.width)) ga.bytes.length = true from Nat.ble_eq.mpr hIn,
        hTotEq0, hWin, Bool.true_and, hRO]
    have hIntNone : rawAccessIntAddr? s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .none := by
      unfold rawAccessIntAddr?; simp [layoutPointerBytes, wLayouts, hAidNz]
    refine ⟨?_, by
      rw [hMiriEvalEq, hCompOk]
      simp only [show (Miri.ABI.Size.ofBytes (UInt64.ofNat (count.toNat * u.width))).bytes =
        UInt64.ofNat (count.toNat * u.width) from rfl, hSzNz, Bool.false_eq_true, ↓reduceIte, hWrM]; rfl⟩
    unfold evalVolatileSetMemoryCall
    simp only [hNull, hByteDec, hCntDec, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq,
      hBleT, hNz, hCheckAlT true, hIntNone, Nat.mul_eq, hWrUb]
  case cOob =>
    intro hPos hLeMax hLt64 hOob
    have hTotPos : 0 < count.toNat * u.width := by cases u <;> simp [LMUintTy.width] at * <;> omega
    have hBleT : Nat.ble (count.toNat * u.width) (2 ^ 63 - 1) = true := Nat.ble_eq.mpr hLeMax
    have hTotEq0 : Nat.beq (count.toNat * u.width) 0 = false := by
      cases hb : Nat.beq (count.toNat * u.width) 0
      · rfl
      · have := Nat.eq_of_beq_eq_true hb; omega
    have hNz : Bool.not (Nat.beq (count.toNat * u.width) 0) = true := by
      rw [hTotEq0]; rfl
    have hCompOk : IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) count lmIsizeMax64 =
        some (Miri.ABI.Size.ofBytes (UInt64.ofNat (count.toNat * u.width))) := by
      have hw : (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat = u.width := by cases u <;> rfl
      have hmax : lmIsizeMax64.bytes.toNat = 2 ^ 63 - 1 := rfl
      rw [show count.toNat * u.width = (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat * count.toNat by
        rw [hw, Nat.mul_comm]]
      rw [(miri_computeSizeInBytes_iff _ _ _).2, hw, hmax, Nat.mul_comm]
      omega
    have hSzNz : (UInt64.ofNat (count.toNat * u.width) == 0) = false := by
      cases hb : (UInt64.ofNat (count.toNat * u.width) == 0)
      · rfl
      · have := congrArg UInt64.toNat (eq_of_beq hb)
        rw [vg_u64_toNat_ofNat (by omega)] at this; simp at this; omega
    obtain ⟨r', s', hWrM⟩ := (vg_writeRepeatedByte_spec st.alloc off byte (count.toNat * u.width)
      (by rw [hSzA, hLenA]) hProvA hMask hLt64).1 (by rw [hSzA]; exact hOob)
    have hBleF : Nat.ble (Nat.add off (count.toNat * u.width)) ga.bytes.length = false := by
      cases hb : Nat.ble (Nat.add off (count.toNat * u.width)) ga.bytes.length
      · rfl
      · have := Nat.le_of_ble_eq_true hb; simp only [Nat.add_eq] at this; omega
    have hWrUb : writeRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩
        (replicateAbstractByte (count.toNat * u.width) (.init (UInt8.ofNat byte.toNat) none)) = .ub := by
      rw [UInt8.ofNat_toNat, replicateAbstractByte_eq]
      unfold writeRawPtrEndpointBytes endpointAccessCheck
      simp only [hResEp, seq_length_eq, List.length_map, List.length_replicate, hBleF]
    have hIntNone : rawAccessIntAddr? s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .none := by
      unfold rawAccessIntAddr?; simp [layoutPointerBytes, wLayouts, hAidNz]
    refine ⟨?_, by
      rw [hMiriEvalEq, hCompOk]
      simp only [show (Miri.ABI.Size.ofBytes (UInt64.ofNat (count.toNat * u.width))).bytes =
        UInt64.ofNat (count.toNat * u.width) from rfl, hSzNz, Bool.false_eq_true, ↓reduceIte, hWrM]; rfl⟩
    unfold evalVolatileSetMemoryCall
    simp only [hNull, hByteDec, hCntDec, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq,
      hBleT, hNz, hCheckAlT true, hIntNone, Nat.mul_eq, hWrUb]
  case cOk =>
    intro hPos hLeMax hIn hMut
    have hTotPos : 0 < count.toNat * u.width := by cases u <;> simp [LMUintTy.width] at * <;> omega
    have hBleT : Nat.ble (count.toNat * u.width) (2 ^ 63 - 1) = true := Nat.ble_eq.mpr hLeMax
    have hTotEq0 : Nat.beq (count.toNat * u.width) 0 = false := by
      cases hb : Nat.beq (count.toNat * u.width) 0
      · rfl
      · have := Nat.eq_of_beq_eq_true hb; omega
    have hNz : Bool.not (Nat.beq (count.toNat * u.width) 0) = true := by
      rw [hTotEq0]; rfl
    have hCompOk : IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) count lmIsizeMax64 =
        some (Miri.ABI.Size.ofBytes (UInt64.ofNat (count.toNat * u.width))) := by
      have hw : (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat = u.width := by cases u <;> rfl
      have hmax : lmIsizeMax64.bytes.toNat = 2 ^ 63 - 1 := rfl
      rw [show count.toNat * u.width = (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat * count.toNat by
        rw [hw, Nat.mul_comm]]
      rw [(miri_computeSizeInBytes_iff _ _ _).2, hw, hmax, Nat.mul_comm]
      omega
    have hSzNz : (UInt64.ofNat (count.toNat * u.width) == 0) = false := by
      cases hb : (UInt64.ofNat (count.toNat * u.width) == 0)
      · rfl
      · have := congrArg UInt64.toNat (eq_of_beq hb)
        rw [vg_u64_toNat_ofNat (by omega)] at this; simp at this; omega
    obtain ⟨a', hWrM, hSz', hLen', hMut', hProv', hMask', hRaw'⟩ :=
      (vg_writeRepeatedByte_spec st.alloc off byte (count.toNat * u.width)
        (by rw [hSzA, hLenA]) hProvA hMask (by omega)).2.2.2 (by rw [hSzA]; exact hIn) hTotPos (hRel.mut_iff.1 hMut)
    rw [hRawArr] at hRaw'
    let total := count.toNat * u.width
    let newRaw : List UInt8 := raw.take off ++ List.replicate total byte ++ raw.drop (off + total)
    let ga' : CapturedAllocation :=
      { allocId := ga.allocId, bytes := newRaw.map some, relocations := [], align := ga.align, mutability := ga.mutability }
    have hNewLen : ga'.bytes.length = ga.bytes.length := by
      have hrl : raw.length = ga.bytes.length := by rw [hBytes, List.length_map]
      simp [ga', newRaw]; omega
    have hWrAt : writeAbstractBytesAt (ga.bytes.map optByteToAbstract) off
        ((List.replicate (count.toNat * u.width) (some byte)).map optByteToAbstract) =
        .some (ga'.bytes.map optByteToAbstract) := by
      rw [writeAbstractBytesAt_eq _ _ off (by simp; exact hIn)]
      congr 1
      simp [ga', newRaw, total, hBytes, List.map_append, List.map_take, List.map_drop, List.map_replicate, optByteToAbstract]
    obtain ⟨gs', hUpdGs, hLuGs⟩ := updateGlobalAllocById_some_of_lookup s.memory.globals ga ga' rfl hGlob
    have hCommit : writeRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩
        (replicateAbstractByte (count.toNat * u.width) (.init (UInt8.ofNat byte.toNat) none)) =
        .ok (s.frame.locals, { s.memory with globals := gs' }) := by
      have hWin : Nat.ble 0 off = true := rfl
      rw [UInt8.ofNat_toNat, replicateAbstractByte_eq]
      unfold writeRawPtrEndpointBytes endpointAccessCheck rawPtrEndpointWritable
        endpointBorrowsAfterWrite readRootAbstractBytes commitRootAbstractBytes
      simp only [hResEp, seq_length_eq, List.length_map, List.length_replicate,
        show Nat.ble (Nat.add off (count.toNat * u.width)) ga.bytes.length = true from Nat.ble_eq.mpr hIn,
        hTotEq0, hWin, Bool.true_and,
        show layoutPointerBytes wLayouts = 8 from rfl,
        hMut, globalAllocSlice_no_relocs ga hRel0, hWrAt, List.length_map, hNewLen, Nat.beq_refl,
        abstractBytesToGlobalOptBytes_map_opt, buildGlobalRelocsAux_map_opt]
      have hReread : globalAllocSliceToAbstractBytes ga' 0 ga.bytes.length 8 =
          .some (ga'.bytes.map optByteToAbstract) := by
        rw [← hNewLen]; exact globalAllocSlice_no_relocs ga' rfl
      have hGa'Mut : (⟨ga.allocId, ga'.bytes, [], ga.align, .mut⟩ : CapturedAllocation) = ga' := by
        dsimp only [ga']; rw [hMut]
      rw [hGa'Mut, hReread]; dsimp only; rw [abstractBytesEq_refl_opt]; dsimp only; rw [hUpdGs]
    let s' : MachineState := {
      frame := ⟨targetBb, 0, s.frame.locals.set destLoc (.init .unit)⟩,
      memory := { s.memory with
        globals := gs',
        borrows := invalidateConflictingBorrows s.memory.borrows destLoc .none (length s.memory.callStack) } }
    have hWrRet : writeRawPtrIntrinsicReturn { s with memory := { s.memory with globals := gs' } }
        wBody.localDecls wLayouts s.frame.locals
        { local_ := destLoc, projection := [] } (.some targetBb) .unit = MirStepNode.step s' := by
      have hDeclsCons : ∃ d ds_, wBody.localDecls = d :: ds_ := ⟨_, _, rfl⟩
      rcases hDeclsCons with ⟨d, dsDecls, hDeclsEq⟩
      unfold writeRawPtrIntrinsicReturn writeIntrinsicReturnWithProtectors writeReturnDestination
      rw [hValTy, hDeclsEq]
      cases hSlot : slot with
      | dead => exact absurd hSlot hSlotNe
      | uninit => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
      | init _ => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
    let st' : VolatileGlobalState := { st with alloc := a', nextBlock? := some targetBb }
    have hRel' : RelGlobalAlloc ga' st'.baseAddr st'.allocId st'.alloc :=
      RelGlobalAlloc.of_raw_init rfl hPow2 (by simp [st', ga', hMut, hMut']) rfl
        (by rw [hSz', hSzA, hNewLen]) (by rw [hLen', hLenA, hNewLen]) (by rw [hNewLen]; exact h64)
        hBaseNz (by rw [hNewLen]; exact hBaseFit) hProv' (by rw [hSz']; exact hMask') hRaw' hAidEq
    have hIntNone : rawAccessIntAddr? s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .none := by
      unfold rawAccessIntAddr?; simp [layoutPointerBytes, wLayouts, hAidNz]
    refine ⟨s', ga', st', ?_, hLuGs, rfl,
      by
        rw [hMiriEvalEq, hCompOk]
        simp only [show (Miri.ABI.Size.ofBytes (UInt64.ofNat (count.toNat * u.width))).bytes =
          UInt64.ofNat (count.toNat * u.width) from rfl, hSzNz, Bool.false_eq_true, ↓reduceIte, hWrM]; rfl,
      rfl, hRel'⟩
    unfold evalVolatileSetMemoryCall
    simp only [hNull, hByteDec, hCntDec, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq,
      hBleT, hNz, hCheckAlT true, hIntNone, Nat.mul_eq, hCommit, hWrRet]

theorem sim_volatile_copy_copyWith
    (u : LMUintTy) (nonoverlapping : Bool)
    (s : MachineState) (ga : CapturedAllocation) (srcOff dstOff : Nat) (count : UInt64)
    (target : ResolvedCallTarget) (argOps : List Operand)
    (destLoc : Nat) (targetBb : BasicBlockIdx)
    (st : VolatileGlobalState) (raw : List UInt8)
    (hAllocId : ga.allocId ≠ 0)
    (hAlign : u.width ≤ ga.align.bytes)
    (hBaseDiv : u.width ∣ st.baseAddr.toNat)
    (hSrcFitOff : st.baseAddr.toNat + srcOff < 2 ^ 64)
    (hDstFitOff : st.baseAddr.toNat + dstOff < 2 ^ 64)
    (hNoBor : lookupBorrow s.memory.borrows ga.allocId = .none)
    (hGlob : lookupGlobalAlloc s.memory.globals ga.allocId = .some ga)
    (hBytes : ga.bytes = raw.map some)
    (hRel : RelGlobalAlloc ga st.baseAddr st.allocId st.alloc)
    (hMask : st.alloc.initializationMask = InitMask.new st.alloc.byteSize true)
    (hPt : resolveIntrinsicPointeeTy? target wBody.localDecls wLayouts argOps = .some (simRigidTy u))
    (hFull : resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts argOps (simRigidTy u) =
      { kind := simRigidTy u, layoutIdx := simLayIdx u })
    (hDestTy : placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] } =
      .some { kind := .tuple [], layoutIdx := 0 })
    (hDestSlot : ∃ slot, get? s.frame.locals destLoc = .some slot ∧ slot ≠ .dead)
    (hNoProt : hasProtectedWriteConflict s.memory.borrows s.memory.activeProtectors
      destLoc .none .nil 0 0 (length s.memory.callStack) = false) :
    let h := volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64
    let srcOp := vgPtrOp annealTargetDataLayout u st.allocId (st.baseAddr + UInt64.ofNat srcOff)
    let dstOp := vgPtrOp annealTargetDataLayout u st.allocId (st.baseAddr + UInt64.ofNat dstOff)
    let cntOp := vgUsizeOp annealTargetDataLayout count
    let tRes := evalVolatileCopyCall nonoverlapping s target wBody.localDecls wLayouts argOps
      [.ptr ⟨ga.allocId, dstOff⟩ 8, .ptr ⟨ga.allocId, srcOff⟩ 8, .scalar ⟨count.toNat, 8⟩]
      s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb)
    let mRes := Intrinsics.copyWith h.memory () srcOp dstOp cntOp nonoverlapping st
    let total := count.toNat * u.width
    (2 ^ 63 - 1 < total →
      tRes = MirStepNode.fail .ub ∧
      mRes = .error (.undefinedBehavior "overflow computing total size of copy") st) ∧
    (total ≤ 2 ^ 63 - 1 → (srcOff % u.width ≠ 0 ∨ dstOff % u.width ≠ 0) →
      tRes = MirStepNode.fail .ub ∧
      mRes = .error (.undefinedBehavior "misaligned pointer") st) ∧
    (srcOff % u.width = 0 → dstOff % u.width = 0 → count = 0 →
      ∃ s',
        tRes = MirStepNode.step s' ∧
        lookupGlobalAlloc s'.memory.globals ga.allocId = .some ga ∧
        mRes = .ok () st ∧
        RelGlobalAlloc ga st.baseAddr st.allocId st.alloc) ∧
    (srcOff % u.width = 0 → dstOff % u.width = 0 → 0 < count.toNat → total ≤ 2 ^ 63 - 1 →
      srcOff + total ≤ ga.bytes.length → dstOff + total ≤ ga.bytes.length →
      ga.mutability = .not →
      (nonoverlapping = false ∨ srcOff + total ≤ dstOff ∨ dstOff + total ≤ srcOff) →
      tRes = MirStepNode.fail .ub ∧
      mRes = .error (.undefinedBehavior "write to read-only allocation") st) ∧
    (srcOff % u.width = 0 → dstOff % u.width = 0 → 0 < count.toNat → total ≤ 2 ^ 63 - 1 →
      srcOff + total < 2 ^ 64 → dstOff + total < 2 ^ 64 →
      (ga.bytes.length < srcOff + total ∨ ga.bytes.length < dstOff + total) →
      (nonoverlapping = false ∨ srcOff + total ≤ dstOff ∨ dstOff + total ≤ srcOff) →
      tRes = MirStepNode.fail .ub ∧
      mRes = .error (.undefinedBehavior "memory access out of bounds") st) ∧
    (srcOff % u.width = 0 → dstOff % u.width = 0 → 0 < count.toNat → total ≤ 2 ^ 63 - 1 →
      srcOff + total ≤ ga.bytes.length → dstOff + total ≤ ga.bytes.length →
      ga.mutability = .mut → nonoverlapping = true →
      srcOff < dstOff + total ∧ dstOff < srcOff + total →
      tRes = MirStepNode.fail .ub ∧
      mRes = .error (.undefinedBehavior "copy_nonoverlapping ranges overlap") st) ∧
    (srcOff % u.width = 0 → dstOff % u.width = 0 → 0 < count.toNat → total ≤ 2 ^ 63 - 1 →
      srcOff + total ≤ ga.bytes.length → dstOff + total ≤ ga.bytes.length →
      ga.mutability = .mut →
      (nonoverlapping = false ∨ srcOff + total ≤ dstOff ∨ dstOff + total ≤ srcOff) →
      ∃ s' ga' st',
        tRes = MirStepNode.step s' ∧
        lookupGlobalAlloc s'.memory.globals ga.allocId = .some ga' ∧
        ga'.bytes = (raw.take dstOff ++ (raw.drop srcOff).take total ++ raw.drop (dstOff + total)).map some ∧
        mRes = .ok () st' ∧
        RelGlobalAlloc ga' st'.baseAddr st'.allocId st'.alloc) := by
  dsimp only
  have ⟨hRel0, hPow2, hMutIff, hSzA, hLenA, h64, hBaseNz, hBaseFit, hProvA, _, _, hAidEq⟩ := hRel
  have hAidNz : Nat.beq ga.allocId 0 = false := by
    cases hb : Nat.beq ga.allocId 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hAllocId
  have hAlPos : Nat.blt 0 ga.align.bytes = true := by
    unfold Nat.blt; rw [Nat.ble_eq]; cases u <;> simp [LMUintTy.width] at hAlign <;> omega
  have hRawArr : (vgAllocRaw st.alloc).toList = raw := hRel.raw_eq_of_all_init hBytes
  have hNullSrc : isNullThinPtr s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, srcOff⟩ 8) = .some false := by
    unfold isNullThinPtr; simp [layoutPointerBytes, wLayouts, hAidNz]
  have hNullDst : isNullThinPtr s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, dstOff⟩ 8) = .some false := by
    unfold isNullThinPtr; simp [layoutPointerBytes, wLayouts, hAidNz]
  have hCntDec : decodeUsizeArg? s.memory (layoutPointerBytes wLayouts) (.scalar ⟨count.toNat, 8⟩) = .ok count.toNat := by
    have hc : count.toNat < 2 ^ 64 := by simpa [UInt64.size] using count.toNat_lt_size
    have hlt : Nat.blt count.toNat (scalarModulus 8) = true := by
      unfold Nat.blt; rw [Nat.ble_eq]; change count.toNat + 1 ≤ 2 ^ 64; omega
    unfold decodeUsizeArg?; simp [layoutPointerBytes, wLayouts, hlt]
  have hSized : isUnsizedRigidTy 8 (simRigidTy u) = false := by cases u <;> rfl
  have hElemLay : resolveRawPtrElemLayout? wBody.localDecls wLayouts (simRigidTy u)
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = .some (u.width, u.width) := by
    cases u <;> rfl
  have hElemNz : Nat.beq u.width 0 = false := by cases u <;> rfl
  have hResEp : ∀ o : Nat,
      resolveLiveMemEndpoint s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, o⟩ =
      .ok { allocKey := .global ga.allocId, allocSize := length ga.bytes, effOff := o,
            tagWindow := .some (0, length ga.bytes), borrow? := .none, globalAlloc? := .some ga,
            targetDecls := wBody.localDecls, targetLayouts := wLayouts,
            rootTy? := .none, rootSlot? := .none, rootAlign? := .some ga.align.bytes } := by
    intro o; unfold resolveLiveMemEndpoint; simp only [hNoBor, hGlob, hPow2, ProvenancePtr.tag]
  have hCheckOneT : ∀ (o : Nat) (nz : Bool),
      checkRawPtrAccessAligned s s.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨ga.allocId, o⟩ 8) u.width nz =
        if decide (o % u.width = 0) then .ok () else .ub := by
    intro o nz
    unfold checkRawPtrAccessAligned
    cases u with
    | u8 => simp [layoutPointerBytes, wLayouts, LMUintTy.width, hAidNz, Nat.mod_one]
    | u32 =>
      have hMod : Nat.beq (Nat.mod o 4) 0 = decide (o % 4 = 0) := by
        change Nat.beq (o % 4) 0 = decide (o % 4 = 0)
        by_cases h : o % 4 = 0
        · simp [h]
        · rw [decide_eq_false h]; cases hb0 : Nat.beq (o % 4) 0
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb0) h
      simp only [layoutPointerBytes, wLayouts, LMUintTy.width, hAidNz, hNoBor, hGlob, hPow2,
        ProvenancePtr.tag, checkKnownAllocAlign, hAlPos,
        show Nat.ble 4 ga.align.bytes = true from Nat.ble_eq.mpr hAlign,
        show Nat.beq 8 (Nat.div 64 8) = true from rfl,
        show Nat.ble 4 1 = false from rfl, Bool.false_and]
      rw [hMod]
      by_cases h : o % 4 = 0 <;> simp [h]
  have hAddrSrcNat : (st.baseAddr + UInt64.ofNat srcOff).toNat = st.baseAddr.toNat + srcOff := by
    rw [UInt64.toNat_add, vg_u64_toNat_ofNat (by omega)]; exact Nat.mod_eq_of_lt hSrcFitOff
  have hAddrDstNat : (st.baseAddr + UInt64.ofNat dstOff).toNat = st.baseAddr.toNat + dstOff := by
    rw [UInt64.toNat_add, vg_u64_toNat_ofNat (by omega)]; exact Nat.mod_eq_of_lt hDstFitOff
  have hModSrc : (st.baseAddr + UInt64.ofNat srcOff).toNat % u.width = srcOff % u.width := by
    rw [hAddrSrcNat]; obtain ⟨k, hk⟩ := hBaseDiv; rw [hk, Nat.mul_add_mod]
  have hModDst : (st.baseAddr + UInt64.ofNat dstOff).toNat % u.width = dstOff % u.width := by
    rw [hAddrDstNat]; obtain ⟨k, hk⟩ := hBaseDiv; rw [hk, Nat.mul_add_mod]
  have hResolveSrc : vgResolveOffset st ⟨Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat srcOff),
      some (.concrete st.allocId BorTag.one)⟩ = .ok (Miri.ABI.Size.ofBytes (UInt64.ofNat srcOff)) := by
    have hSub : (st.baseAddr + UInt64.ofNat srcOff) - st.baseAddr = UInt64.ofNat srcOff := by
      apply UInt64.toNat_inj.mp
      have hLe : st.baseAddr ≤ st.baseAddr + UInt64.ofNat srcOff := by rw [UInt64.le_iff_toNat_le, hAddrSrcNat]; omega
      rw [UInt64.toNat_sub_of_le _ _ hLe, hAddrSrcNat, vg_u64_toNat_ofNat (by omega)]; omega
    have hNlt : ¬ (st.baseAddr + UInt64.ofNat srcOff < st.baseAddr) := by rw [UInt64.lt_iff_toNat_lt, hAddrSrcNat]; omega
    unfold vgResolveOffset; simp [Miri.ABI.Size.ofBytes, hNlt, hSub]
  have hResolveDst : vgResolveOffset st ⟨Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat dstOff),
      some (.concrete st.allocId BorTag.one)⟩ = .ok (Miri.ABI.Size.ofBytes (UInt64.ofNat dstOff)) := by
    have hSub : (st.baseAddr + UInt64.ofNat dstOff) - st.baseAddr = UInt64.ofNat dstOff := by
      apply UInt64.toNat_inj.mp
      have hLe : st.baseAddr ≤ st.baseAddr + UInt64.ofNat dstOff := by rw [UInt64.le_iff_toNat_le, hAddrDstNat]; omega
      rw [UInt64.toNat_sub_of_le _ _ hLe, hAddrDstNat, vg_u64_toNat_ofNat (by omega)]; omega
    have hNlt : ¬ (st.baseAddr + UInt64.ofNat dstOff < st.baseAddr) := by rw [UInt64.lt_iff_toNat_lt, hAddrDstNat]; omega
    unfold vgResolveOffset; simp [Miri.ABI.Size.ofBytes, hNlt, hSub]
  have hCntRound : UInt64.ofNat (BitVec.ofNat 128 count.toNat).toNat = count := by
    have hc : count.toNat < 2 ^ 64 := by simpa [UInt64.size] using count.toNat_lt_size
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact UInt64.ofNat_toNat
  have hCntLt128 : ¬ (BitVec.ofNat 128 count.toNat).toNat > 18446744073709551615 := by
    have hc : count.toNat < 2 ^ 64 := by simpa [UInt64.size] using count.toNat_lt_size
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hMiriCopyEq :
      Intrinsics.copyWith (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64).memory ()
        (vgPtrOp annealTargetDataLayout u st.allocId (st.baseAddr + UInt64.ofNat srcOff))
        (vgPtrOp annealTargetDataLayout u st.allocId (st.baseAddr + UInt64.ofNat dstOff))
        (vgUsizeOp annealTargetDataLayout count) nonoverlapping st =
      match IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) count lmIsizeMax64 with
      | none => .error (.undefinedBehavior "overflow computing total size of copy") st
      | some sz =>
        if decide (srcOff % u.width = 0) = false then
          .error (.undefinedBehavior "misaligned pointer") st
        else if decide (dstOff % u.width = 0) = false then
          .error (.undefinedBehavior "misaligned pointer") st
        else if sz.bytes == 0 then
          .ok () st
        else
          match Allocation.copy st.alloc
              (allocRange (Miri.ABI.Size.ofBytes (UInt64.ofNat srcOff)) sz)
              (Miri.ABI.Size.ofBytes (UInt64.ofNat dstOff))
              (Miri.ABI.Size.ofBytes 8) true nonoverlapping st.alloc with
          | .ok () alloc' => .ok () { st with alloc := alloc' }
          | .error e _ => .error (vgAllocErrToStepError e) st := by
    have hAlS : Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat srcOff)) u.miriAlign =
        .ok (decide (srcOff % u.width = 0)) := by rw [vg_size_isAligned_uint, Miri.ABI.Size.ofBytes, hModSrc]
    have hAlD : Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat dstOff)) u.miriAlign =
        .ok (decide (dstOff % u.width = 0)) := by rw [vg_size_isAligned_uint, Miri.ABI.Size.ofBytes, hModDst]
    obtain ⟨bS, hBS⟩ : ∃ b, decide (srcOff % u.width = 0) = b := ⟨_, rfl⟩
    obtain ⟨bD, hBD⟩ : ∃ b, decide (dstOff % u.width = 0) = b := ⟨_, rfl⟩
    rw [hBS] at hAlS ⊢
    rw [hBD] at hAlD ⊢
    unfold Intrinsics.copyWith
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.liftResult,
      Miri.Interpreter.Intrinsics.ub]
    cases u <;> (
      dsimp only [LMUintTy.miriAlign, LMUintTy.width] at hAlS hAlD
      simp only [IntrinsicHooks.memory, volatileGlobalIntrinsicHooks, vgPtrOp, vgUsizeOp,
        vgPtrSizedScalarInt, 
        LMUintTy.ptrLayout, LMUintTy.ptrTyId, LMUintTy.miriLayout, LMUintTy.width,
        scalarLayoutData, translateSizeBytes,
        show translateAlignBytes 1 = { pow2 := 0 } by decide,
        show translateAlignBytes 4 = { pow2 := 2 } by decide,
        vgUsizeLayout,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, throw, throwThe,
        MonadExceptOf.throw, Except.bind, Except.pure, Except.mapError,
        show Miri.ABI.Size.fromBits Miri.ABI.PointerWidth.w64.bits = Miri.ABI.Size.ofBytes 8 from rfl,
        show ((Miri.ABI.Size.ofBytes 8).bytes == 0) = false from rfl,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        Miri.Interpreter.Immediate.toScalar, Miri.Memory.Scalar.toTargetUsize, Miri.Memory.Scalar.toUInt,
        Miri.Memory.Scalar.toBits, Miri.Memory.Scalar.toScalarInt, Miri.Memory.Scalar.tryToScalarInt,
        Miri.Memory.ScalarInt.toBits, Miri.Memory.ScalarInt.ofUInt64, Miri.Memory.ScalarInt.size,
        Miri.Memory.Scalar.fromScalarInt,
        show annealTargetDataLayout.pointerWidth = Miri.ABI.PointerWidth.w64 from rfl,
        hCntLt128, hCntRound]
      cases IntegerOps.computeSizeInBytes _ count lmIsizeMax64 with
      | none => dsimp only [EStateM.bind, EStateM.pure, EStateM.throw]
      | some sz =>
        simp only [EStateM.bind, EStateM.pure, 
          vg_scalar_fromPointer_toPointer, vgCheckAlign_eq, hAlS]
        cases bS with
        | false => simp only [↓reduceIte]
        | true =>
          simp only [hAlD, Bool.true_eq_false, ↓reduceIte]
          cases bD with
          | false => simp only [↓reduceIte]
          | true =>
            simp only [Bool.true_eq_false, ↓reduceIte]
            obtain ⟨bZ, hBZ⟩ : ∃ b, (sz.bytes == 0) = b := ⟨_, rfl⟩
            rw [hBZ]
            cases bZ with
            | true => simp only [↓reduceIte]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hResolveSrc, hResolveDst])
  obtain ⟨slot, hGetSlot, hSlotNe⟩ := hDestSlot
  obtain ⟨hSetLoc, _⟩ := seq_set?_of_get?_some s.frame.locals destLoc slot (.init .unit) hGetSlot
  have hValTy : validateValueForTy? wLayouts
      (placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] }) .unit = true := by
    rw [hDestTy]
  have hIsizeEq : Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1 = 2 ^ 63 - 1 := rfl
  have hCompOfLe : count.toNat * u.width ≤ 2 ^ 63 - 1 →
      IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) count lmIsizeMax64 =
        some (Miri.ABI.Size.ofBytes (UInt64.ofNat (count.toNat * u.width))) := by
    intro hLe
    have hw : (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat = u.width := by cases u <;> rfl
    have hmax : lmIsizeMax64.bytes.toNat = 2 ^ 63 - 1 := rfl
    rw [show count.toNat * u.width = (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat * count.toNat by
      rw [hw, Nat.mul_comm]]
    rw [(miri_computeSizeInBytes_iff _ _ _).2, hw, hmax, Nat.mul_comm]
    omega
  have hDisjOk : ∀ (tot : Nat),
      (nonoverlapping = false ∨ srcOff + tot ≤ dstOff ∨ dstOff + tot ≤ srcOff) →
      volatileCopyDisjointCheck nonoverlapping s s.frame.locals wBody.localDecls wLayouts
        ⟨ga.allocId, dstOff⟩ ⟨ga.allocId, srcOff⟩ tot = .ok () := by
    intro tot hSafe
    unfold volatileCopyDisjointCheck
    cases nonoverlapping with
    | false => rfl
    | true =>
      have hDisj : srcOff + tot ≤ dstOff ∨ dstOff + tot ≤ srcOff := by
        rcases hSafe with h | h | h
        · cases h
        · exact Or.inl h
        · exact Or.inr h
      simp only [hResEp dstOff, hResEp srcOff, AllocKey.beq, Nat.beq_refl]
      unfold rangesDisjoint
      have hOr : (Nat.ble (Nat.add srcOff tot) dstOff || Nat.ble (Nat.add dstOff tot) srcOff) = true := by
        rcases hDisj with h1 | h2
        · simp [Nat.ble_eq.mpr h1]
        · simp [Nat.ble_eq.mpr h2]
      rw [hOr]; rfl
  refine ⟨?cOv, ?cMis, ?cZero, ?cRO, ?cOob, ?cOverlap, ?cOk⟩
  case cOv =>
    intro hOv
    have hBleF : Nat.ble (Nat.mul count.toNat u.width) (2 ^ 63 - 1) = false := by
      cases hb : Nat.ble (Nat.mul count.toNat u.width) (2 ^ 63 - 1)
      · rfl
      · have := Nat.le_of_ble_eq_true hb; simp only [Nat.mul_eq] at this; omega
    have hCompNone : IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) count lmIsizeMax64 = none := by
      rw [← (isizeMax_overflow_iff_miri_64 (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) count).2]
      have hw : (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat = u.width := by cases u <;> rfl
      change Nat.ble (Nat.mul count.toNat (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat) (2 ^ 63 - 1) = false
      rw [hw]; exact hBleF
    refine ⟨?_, by rw [hMiriCopyEq, hCompNone]⟩
    unfold evalVolatileCopyCall
    simp only [hNullDst, hNullSrc, hCntDec, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq, hBleF]
  case cMis =>
    intro hLeMax hMis
    have hBleT : Nat.ble (Nat.mul count.toNat u.width) (2 ^ 63 - 1) = true := Nat.ble_eq.mpr hLeMax
    have hPairUb : ∀ nz : Bool,
        checkRawPtrAccessPairAligned s s.frame.locals wBody.localDecls wLayouts
          (.ptr ⟨ga.allocId, dstOff⟩ 8) (.ptr ⟨ga.allocId, srcOff⟩ 8) u.width nz = .ub := by
      intro nz
      unfold checkRawPtrAccessPairAligned
      rw [hCheckOneT dstOff nz, hCheckOneT srcOff nz]
      rcases hMis with hS | hD
      · have hs : decide (srcOff % u.width = 0) = false := by simp [hS]
        rw [hs]; cases decide (dstOff % u.width = 0) <;> rfl
      · have hd : decide (dstOff % u.width = 0) = false := by simp [hD]
        rw [hd]; rfl
    refine ⟨?_, ?_⟩
    · unfold evalVolatileCopyCall
      simp only [hNullDst, hNullSrc, hCntDec, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq,
        hBleT, Bool.or_self, Bool.and_false, hPairUb]
    · rw [hMiriCopyEq, hCompOfLe hLeMax]
      rcases hMis with hS | hD
      · simp [hS]
      · by_cases hS : srcOff % u.width = 0 <;> simp [hS, hD]
  case cZero =>
    intro hAlS hAlD hC0
    subst hC0
    have hComp0 : IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) 0 lmIsizeMax64 =
        some (Miri.ABI.Size.ofBytes 0) := by cases u <;> rfl
    let s' : MachineState := {
      frame := ⟨targetBb, 0, s.frame.locals.set destLoc (.init .unit)⟩,
      memory := { s.memory with
        borrows := invalidateConflictingBorrows s.memory.borrows destLoc .none (length s.memory.callStack) } }
    have hWrRet : writeRawPtrIntrinsicReturn s wBody.localDecls wLayouts s.frame.locals
        { local_ := destLoc, projection := [] } (.some targetBb) .unit = MirStepNode.step s' := by
      have hDeclsCons : ∃ d ds_, wBody.localDecls = d :: ds_ := ⟨_, _, rfl⟩
      rcases hDeclsCons with ⟨d, dsDecls, hDeclsEq⟩
      unfold writeRawPtrIntrinsicReturn writeIntrinsicReturnWithProtectors writeReturnDestination
      rw [hValTy, hDeclsEq]
      cases hSlot : slot with
      | dead => exact absurd hSlot hSlotNe
      | uninit => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
      | init _ => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
    have hPairOk : checkRawPtrAccessPairAligned s s.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨ga.allocId, dstOff⟩ 8) (.ptr ⟨ga.allocId, srcOff⟩ 8) u.width false = .ok () := by
      unfold checkRawPtrAccessPairAligned
      rw [hCheckOneT dstOff false, hCheckOneT srcOff false]; simp [hAlS, hAlD]
    refine ⟨s', ?_, hGlob, by rw [hMiriCopyEq, hComp0]; simp [hAlS, hAlD, Miri.ABI.Size.ofBytes], hRel⟩
    unfold evalVolatileCopyCall
    have hCntDec0 : decodeUsizeArg? s.memory (layoutPointerBytes wLayouts) (.scalar ⟨0, 8⟩) = .ok 0 := hCntDec
    simp only [hNullDst, hNullSrc, hCntDec0, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq,
      show (0 : UInt64).toNat = 0 from rfl, Nat.mul_eq, Nat.zero_mul,
      show Nat.ble 0 (2 ^ 63 - 1) = true from rfl, show Nat.beq 0 0 = true from rfl,
      Bool.not_true, Bool.or_self, Bool.and_false, hPairOk, hWrRet]
  case cRO =>
    intro hAlS hAlD hPos hLeMax hInS hInD hRO hSafe
    have hTotPos : 0 < count.toNat * u.width := by cases u <;> simp [LMUintTy.width] at * <;> omega
    have hBleT : Nat.ble (count.toNat * u.width) (2 ^ 63 - 1) = true := Nat.ble_eq.mpr hLeMax
    have hTotEq0 : Nat.beq (count.toNat * u.width) 0 = false := by
      cases hb : Nat.beq (count.toNat * u.width) 0
      · rfl
      · have := Nat.eq_of_beq_eq_true hb; omega
    have hNz : Bool.not (Nat.beq (count.toNat * u.width) 0) = true := by
      rw [hTotEq0]; rfl
    have hSzNz : (UInt64.ofNat (count.toNat * u.width) == 0) = false := by
      cases hb : (UInt64.ofNat (count.toNat * u.width) == 0)
      · rfl
      · have := congrArg UInt64.toNat (eq_of_beq hb)
        rw [vg_u64_toNat_ofNat (by omega)] at this; simp at this; omega
    have hPairOk : checkRawPtrAccessPairAligned s s.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨ga.allocId, dstOff⟩ 8) (.ptr ⟨ga.allocId, srcOff⟩ 8) u.width true = .ok () := by
      unfold checkRawPtrAccessPairAligned
      rw [hCheckOneT dstOff true, hCheckOneT srcOff true]; simp [hAlS, hAlD]
    have hCopyUb : evalCopyMemory s s.frame.locals wBody.localDecls wLayouts
        ⟨ga.allocId, srcOff⟩ ⟨ga.allocId, dstOff⟩ (count.toNat * u.width) = .ub := by
      unfold evalCopyMemory
      simp only [hResEp srcOff, hResEp dstOff, seq_length_eq,
        show Nat.ble (Nat.add srcOff (count.toNat * u.width)) ga.bytes.length = true from Nat.ble_eq.mpr hInS,
        show Nat.ble (Nat.add dstOff (count.toNat * u.width)) ga.bytes.length = true from Nat.ble_eq.mpr hInD,
        hRO]
    obtain ⟨a', hCopyM⟩ := (vg_copy_spec st.alloc srcOff dstOff (count.toNat * u.width) nonoverlapping
      (by rw [hSzA, hLenA]) hProvA hMask hTotPos (by omega) (by omega)).2.1
      (by rw [hSzA]; exact hInS) (by rw [hSzA]; exact hInD) (hRel.mut_iff.2 hRO)
    have hIntNone : ∀ o, rawAccessIntAddr? s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, o⟩ 8) = .none := by
      intro o; unfold rawAccessIntAddr?; simp [layoutPointerBytes, wLayouts, hAidNz]
    refine ⟨?_, ?_⟩
    · unfold evalVolatileCopyCall
      simp only [hNullDst, hNullSrc, hCntDec, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq,
        hBleT, hNz, Bool.or_self, Bool.and_false, hPairOk, hIntNone, Nat.mul_eq, hDisjOk _ hSafe, hCopyUb]
    · rw [hMiriCopyEq, hCompOfLe hLeMax]
      simp only [hAlS, hAlD, decide_true, Bool.true_eq_false, ↓reduceIte,
        show (Miri.ABI.Size.ofBytes (UInt64.ofNat (count.toNat * u.width))).bytes =
          UInt64.ofNat (count.toNat * u.width) from rfl,
        hSzNz, Bool.false_eq_true, hCopyM]
      rfl
  case cOob =>
    intro hAlS hAlD hPos hLeMax hSLt64 hDLt64 hOob hSafe
    have hTotPos : 0 < count.toNat * u.width := by cases u <;> simp [LMUintTy.width] at * <;> omega
    have hBleT : Nat.ble (count.toNat * u.width) (2 ^ 63 - 1) = true := Nat.ble_eq.mpr hLeMax
    have hTotEq0 : Nat.beq (count.toNat * u.width) 0 = false := by
      cases hb : Nat.beq (count.toNat * u.width) 0
      · rfl
      · have := Nat.eq_of_beq_eq_true hb; omega
    have hNz : Bool.not (Nat.beq (count.toNat * u.width) 0) = true := by
      rw [hTotEq0]; rfl
    have hSzNz : (UInt64.ofNat (count.toNat * u.width) == 0) = false := by
      cases hb : (UInt64.ofNat (count.toNat * u.width) == 0)
      · rfl
      · have := congrArg UInt64.toNat (eq_of_beq hb)
        rw [vg_u64_toNat_ofNat (by omega)] at this; simp at this; omega
    have hPairOk : checkRawPtrAccessPairAligned s s.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨ga.allocId, dstOff⟩ 8) (.ptr ⟨ga.allocId, srcOff⟩ 8) u.width true = .ok () := by
      unfold checkRawPtrAccessPairAligned
      rw [hCheckOneT dstOff true, hCheckOneT srcOff true]; simp [hAlS, hAlD]
    have hCopyUb : evalCopyMemory s s.frame.locals wBody.localDecls wLayouts
        ⟨ga.allocId, srcOff⟩ ⟨ga.allocId, dstOff⟩ (count.toNat * u.width) = .ub := by
      unfold evalCopyMemory
      simp only [hResEp srcOff, hResEp dstOff, seq_length_eq]
      rcases hOob with hS | hD
      · have hF : Nat.ble (Nat.add srcOff (count.toNat * u.width)) ga.bytes.length = false := by
          cases hb : Nat.ble (Nat.add srcOff (count.toNat * u.width)) ga.bytes.length
          · rfl
          · have := Nat.le_of_ble_eq_true hb; simp only [Nat.add_eq] at this; omega
        rw [hF]
      · have hF : Nat.ble (Nat.add dstOff (count.toNat * u.width)) ga.bytes.length = false := by
          cases hb : Nat.ble (Nat.add dstOff (count.toNat * u.width)) ga.bytes.length
          · rfl
          · have := Nat.le_of_ble_eq_true hb; simp only [Nat.add_eq] at this; omega
        cases Nat.ble (Nat.add srcOff (count.toNat * u.width)) ga.bytes.length
        · rfl
        · rw [hF]
    obtain ⟨e, a', hCopyM, r', s', hEq⟩ := (vg_copy_spec st.alloc srcOff dstOff (count.toNat * u.width) nonoverlapping
      (by rw [hSzA, hLenA]) hProvA hMask hTotPos hSLt64 hDLt64).1 (by rw [hSzA]; exact hOob)
    subst hEq
    have hIntNone : ∀ o, rawAccessIntAddr? s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, o⟩ 8) = .none := by
      intro o; unfold rawAccessIntAddr?; simp [layoutPointerBytes, wLayouts, hAidNz]
    refine ⟨?_, ?_⟩
    · unfold evalVolatileCopyCall
      simp only [hNullDst, hNullSrc, hCntDec, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq,
        hBleT, hNz, Bool.or_self, Bool.and_false, hPairOk, hIntNone, Nat.mul_eq, hDisjOk _ hSafe, hCopyUb]
    · rw [hMiriCopyEq, hCompOfLe hLeMax]
      simp only [hAlS, hAlD, decide_true, Bool.true_eq_false, ↓reduceIte,
        show (Miri.ABI.Size.ofBytes (UInt64.ofNat (count.toNat * u.width))).bytes =
          UInt64.ofNat (count.toNat * u.width) from rfl,
        hSzNz, Bool.false_eq_true, hCopyM]
      rfl
  case cOverlap =>
    intro hAlS hAlD hPos hLeMax hInS hInD hMut hNo hOv
    subst hNo
    have hTotPos : 0 < count.toNat * u.width := by cases u <;> simp [LMUintTy.width] at * <;> omega
    have hBleT : Nat.ble (count.toNat * u.width) (2 ^ 63 - 1) = true := Nat.ble_eq.mpr hLeMax
    have hTotEq0 : Nat.beq (count.toNat * u.width) 0 = false := by
      cases hb : Nat.beq (count.toNat * u.width) 0
      · rfl
      · have := Nat.eq_of_beq_eq_true hb; omega
    have hNz : Bool.not (Nat.beq (count.toNat * u.width) 0) = true := by
      rw [hTotEq0]; rfl
    have hSzNz : (UInt64.ofNat (count.toNat * u.width) == 0) = false := by
      cases hb : (UInt64.ofNat (count.toNat * u.width) == 0)
      · rfl
      · have := congrArg UInt64.toNat (eq_of_beq hb)
        rw [vg_u64_toNat_ofNat (by omega)] at this; simp at this; omega
    have hPairOk : checkRawPtrAccessPairAligned s s.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨ga.allocId, dstOff⟩ 8) (.ptr ⟨ga.allocId, srcOff⟩ 8) u.width true = .ok () := by
      unfold checkRawPtrAccessPairAligned
      rw [hCheckOneT dstOff true, hCheckOneT srcOff true]; simp [hAlS, hAlD]
    have hDisjUb : volatileCopyDisjointCheck true s s.frame.locals wBody.localDecls wLayouts
        ⟨ga.allocId, dstOff⟩ ⟨ga.allocId, srcOff⟩ (count.toNat * u.width) = .ub := by
      unfold volatileCopyDisjointCheck
      simp only [hResEp dstOff, hResEp srcOff, AllocKey.beq, Nat.beq_refl]
      unfold rangesDisjoint
      have h1 : Nat.ble (Nat.add dstOff (count.toNat * u.width)) srcOff = false := by
        cases hb : Nat.ble (Nat.add dstOff (count.toNat * u.width)) srcOff
        · rfl
        · have := Nat.le_of_ble_eq_true hb; simp only [Nat.add_eq] at this; omega
      have h2 : Nat.ble (Nat.add srcOff (count.toNat * u.width)) dstOff = false := by
        cases hb : Nat.ble (Nat.add srcOff (count.toNat * u.width)) dstOff
        · rfl
        · have := Nat.le_of_ble_eq_true hb; simp only [Nat.add_eq] at this; omega
      rw [h1, h2]; rfl
    obtain ⟨a', hCopyM⟩ := (vg_copy_spec st.alloc srcOff dstOff (count.toNat * u.width) true
      (by rw [hSzA, hLenA]) hProvA hMask hTotPos (by omega) (by omega)).2.2.1
      (by rw [hSzA]; exact hInS) (by rw [hSzA]; exact hInD) (hRel.mut_iff.1 hMut) rfl hOv
    have hIntNone : ∀ o, rawAccessIntAddr? s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, o⟩ 8) = .none := by
      intro o; unfold rawAccessIntAddr?; simp [layoutPointerBytes, wLayouts, hAidNz]
    refine ⟨?_, ?_⟩
    · unfold evalVolatileCopyCall
      simp only [hNullDst, hNullSrc, hCntDec, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq,
        hBleT, hNz, Bool.or_self, Bool.and_false, hPairOk, hIntNone, Nat.mul_eq, hDisjUb]
    · rw [hMiriCopyEq, hCompOfLe hLeMax]
      simp only [hAlS, hAlD, decide_true, Bool.true_eq_false, ↓reduceIte,
        show (Miri.ABI.Size.ofBytes (UInt64.ofNat (count.toNat * u.width))).bytes =
          UInt64.ofNat (count.toNat * u.width) from rfl,
        hSzNz, Bool.false_eq_true, hCopyM]
      rfl
  case cOk =>
    intro hAlS hAlD hPos hLeMax hInS hInD hMut hSafe
    have hTotPos : 0 < count.toNat * u.width := by cases u <;> simp [LMUintTy.width] at * <;> omega
    have hBleT : Nat.ble (count.toNat * u.width) (2 ^ 63 - 1) = true := Nat.ble_eq.mpr hLeMax
    have hTotEq0 : Nat.beq (count.toNat * u.width) 0 = false := by
      cases hb : Nat.beq (count.toNat * u.width) 0
      · rfl
      · have := Nat.eq_of_beq_eq_true hb; omega
    have hNz : Bool.not (Nat.beq (count.toNat * u.width) 0) = true := by
      rw [hTotEq0]; rfl
    have hSzNz : (UInt64.ofNat (count.toNat * u.width) == 0) = false := by
      cases hb : (UInt64.ofNat (count.toNat * u.width) == 0)
      · rfl
      · have := congrArg UInt64.toNat (eq_of_beq hb)
        rw [vg_u64_toNat_ofNat (by omega)] at this; simp at this; omega
    have hPairOk : checkRawPtrAccessPairAligned s s.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨ga.allocId, dstOff⟩ 8) (.ptr ⟨ga.allocId, srcOff⟩ 8) u.width true = .ok () := by
      unfold checkRawPtrAccessPairAligned
      rw [hCheckOneT dstOff true, hCheckOneT srcOff true]; simp [hAlS, hAlD]
    obtain ⟨a', hCopyM, hSz', hLen', hMut', hProv', hMask', hRaw'⟩ :=
      (vg_copy_spec st.alloc srcOff dstOff (count.toNat * u.width) nonoverlapping
        (by rw [hSzA, hLenA]) hProvA hMask hTotPos (by omega) (by omega)).2.2.2
        (by rw [hSzA]; exact hInS) (by rw [hSzA]; exact hInD) (hRel.mut_iff.1 hMut) hSafe
    rw [hRawArr] at hRaw'
    let total := count.toNat * u.width
    let newRaw : List UInt8 := raw.take dstOff ++ (raw.drop srcOff).take total ++ raw.drop (dstOff + total)
    let ga' : CapturedAllocation :=
      { allocId := ga.allocId, bytes := newRaw.map some, relocations := [], align := ga.align, mutability := ga.mutability }
    have hrl : raw.length = ga.bytes.length := by rw [hBytes, List.length_map]
    have hNewLen : ga'.bytes.length = ga.bytes.length := by
      simp [ga', newRaw]; omega
    have hWrAt : writeAbstractBytesAt (ga.bytes.map optByteToAbstract) dstOff
        (((ga.bytes.drop srcOff).take (count.toNat * u.width)).map optByteToAbstract) =
        .some (ga'.bytes.map optByteToAbstract) := by
      rw [writeAbstractBytesAt_eq _ _ dstOff (by simp; omega)]
      congr 1
      simp only [ga', newRaw, total, hBytes, List.map_append, List.map_take, List.map_drop,
        List.length_map, List.length_take, List.length_drop,
        show min (count.toNat * u.width) (raw.length - srcOff) = count.toNat * u.width by omega]
    obtain ⟨gs', hUpdGs, hLuGs⟩ := updateGlobalAllocById_some_of_lookup s.memory.globals ga ga' rfl hGlob
    have hCopyOk : evalCopyMemory s s.frame.locals wBody.localDecls wLayouts
        ⟨ga.allocId, srcOff⟩ ⟨ga.allocId, dstOff⟩ (count.toNat * u.width) =
        .ok (s.frame.locals, { s.memory with globals := gs' }) := by
      have hWinS : Nat.ble 0 srcOff = true := rfl
      have hWinD : Nat.ble 0 dstOff = true := rfl
      unfold evalCopyMemory endpointAccessCheck readRootAbstractBytes commitRootAbstractBytes
      simp only [hResEp srcOff, hResEp dstOff, seq_length_eq,
        show Nat.ble (Nat.add srcOff (count.toNat * u.width)) ga.bytes.length = true from Nat.ble_eq.mpr hInS,
        show Nat.ble (Nat.add dstOff (count.toNat * u.width)) ga.bytes.length = true from Nat.ble_eq.mpr hInD,
        hTotEq0, hMut, hWinS, hWinD, Bool.true_and,
        show layoutPointerBytes wLayouts = 8 from rfl,
        globalAllocSlice_no_relocs ga hRel0,
        sliceAbstractBytes_map_opt ga.bytes srcOff (count.toNat * u.width) hInS,
        hWrAt, List.length_map, hNewLen, Nat.beq_refl,
        abstractBytesToGlobalOptBytes_map_opt, buildGlobalRelocsAux_map_opt]
      have hReread : globalAllocSliceToAbstractBytes ga' 0 ga.bytes.length 8 =
          .some (ga'.bytes.map optByteToAbstract) := by
        rw [← hNewLen]; exact globalAllocSlice_no_relocs ga' rfl
      have hGa'Mut : (⟨ga.allocId, ga'.bytes, [], ga.align, .mut⟩ : CapturedAllocation) = ga' := by
        dsimp only [ga']; rw [hMut]
      rw [hGa'Mut, hReread]; dsimp only; rw [abstractBytesEq_refl_opt]; dsimp only; rw [hUpdGs]
    let s' : MachineState := {
      frame := ⟨targetBb, 0, s.frame.locals.set destLoc (.init .unit)⟩,
      memory := { s.memory with
        globals := gs',
        borrows := invalidateConflictingBorrows s.memory.borrows destLoc .none (length s.memory.callStack) } }
    have hWrRet : writeRawPtrIntrinsicReturn { s with memory := { s.memory with globals := gs' } }
        wBody.localDecls wLayouts s.frame.locals
        { local_ := destLoc, projection := [] } (.some targetBb) .unit = MirStepNode.step s' := by
      have hDeclsCons : ∃ d ds_, wBody.localDecls = d :: ds_ := ⟨_, _, rfl⟩
      rcases hDeclsCons with ⟨d, dsDecls, hDeclsEq⟩
      unfold writeRawPtrIntrinsicReturn writeIntrinsicReturnWithProtectors writeReturnDestination
      rw [hValTy, hDeclsEq]
      cases hSlot : slot with
      | dead => exact absurd hSlot hSlotNe
      | uninit => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
      | init _ => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
    let st' : VolatileGlobalState := { st with alloc := a' }
    have hRel' : RelGlobalAlloc ga' st'.baseAddr st'.allocId st'.alloc :=
      RelGlobalAlloc.of_raw_init rfl hPow2 (by simp [st', ga', hMut, hMut']) rfl
        (by rw [hSz', hSzA, hNewLen]) (by rw [hLen', hLenA, hNewLen]) (by rw [hNewLen]; exact h64)
        hBaseNz (by rw [hNewLen]; exact hBaseFit) hProv' (by rw [hSz']; exact hMask') hRaw' hAidEq
    have hIntNone : ∀ o, rawAccessIntAddr? s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, o⟩ 8) = .none := by
      intro o; unfold rawAccessIntAddr?; simp [layoutPointerBytes, wLayouts, hAidNz]
    refine ⟨s', ga', st', ?_, hLuGs, rfl, ?_, hRel'⟩
    · unfold evalVolatileCopyCall
      simp only [hNullDst, hNullSrc, hCntDec, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq,
        hBleT, hNz, Bool.or_self, Bool.and_false, hPairOk, hIntNone, Nat.mul_eq, hDisjOk _ hSafe, hCopyOk, hWrRet]
    · rw [hMiriCopyEq, hCompOfLe hLeMax]
      simp only [hAlS, hAlD, decide_true, Bool.true_eq_false, ↓reduceIte,
        show (Miri.ABI.Size.ofBytes (UInt64.ofNat (count.toNat * u.width))).bytes =
          UInt64.ofNat (count.toNat * u.width) from rfl,
        hSzNz, Bool.false_eq_true, hCopyM]
      rfl

theorem uninhabited_never_correspondence {Prov MachineError HookState : Type}
    [PointerProvenance Prov]
    (isVolatile requiresAlign : Bool) (s : MachineState) (target : ResolvedCallTarget)
    (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (ptrVal storedVal : Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx)
    (lay : ScalarValidityLayout) (hLaySz : lay.size = Miri.ABI.Size.ZERO)
    (sc : Scalar Prov)
    (mayBeNull : Scalar Prov → HookState → EStateM.Result MachineError HookState Bool) (st : HookState)
    (hPt : resolveIntrinsicPointeeTy? target decls layouts argOps = .some .never)
    (hUninh : isUninhabitedTy decls layouts 8
      (resolveIntrinsicPointeeFullTy decls layouts argOps .never) = true) :
    evalRawPtrLoadCall isVolatile requiresAlign s target decls layouts argOps [ptrVal]
      locals' dest targetOpt = MirStepNode.fail .ub ∧
    evalRawPtrStoreCall isVolatile requiresAlign s target decls layouts argOps [ptrVal, storedVal]
      locals' dest targetOpt = MirStepNode.fail .ub ∧
    Validity.checkPrimitive .never lay sc mayBeNull st = .error (.failure .neverValue) st := by
  let _ := hLaySz
  refine ⟨?_, ?_, miri_validity_checkPrimitive_never_err lay sc mayBeNull st⟩
  · unfold evalRawPtrLoadCall
    cases h : isNullThinPtr s.memory (layoutPointerBytes layouts) ptrVal <;>
      simp only [h, hPt, hUninh] <;> rfl
  · unfold evalRawPtrStoreCall
    cases h : isNullThinPtr s.memory (layoutPointerBytes layouts) ptrVal <;>
      simp only [h, hPt, hUninh] <;> rfl

theorem option_bool_invalid_niche_correspondence {Prov MachineError HookState : Type}
    [PointerProvenance Prov]
    (b : UInt8) (hge : 3 ≤ b.toNat)
    (mayBeNull : Scalar Prov → HookState → EStateM.Result MachineError HookState Bool) (st : HookState) :
    let lOptBool := lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩))
      (.arbitrary [⟨0⟩] [0])
      (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]])
      false []
    let mLay : ScalarValidityLayout := ⟨Miri.ABI.Size.ofBytes 1, ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 2⟩⟩
    let sc : Scalar Prov := Scalar.fromScalarInt (ScalarInt.ofUInt8 b)
    validateMultiVariantTagBytes wState.memory wLayouts lOptBool
      (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]]
      [.init b none] = .ub ∧
    Validity.checkScalar mLay sc mayBeNull st =
      .error (.failure (.invalidScalarBits (BitVec.ofNat 128 b.toNat) mLay)) st ∧
    Discriminant.readDiscriminant (sparseDiscriminantHooks [0, 1]) ()
      ⟨.immediate (.scalar (Scalar.fromScalarInt (ScalarInt.ofUInt8 b))), vgOptionBoolNicheLayout⟩ () =
      .error (.undefinedBehavior "InvalidTag(outside valid range)") () := by
  refine ⟨?_, (miri_validity_checkScalar_u8_range_iff 0 2 (by decide) (by decide) b mayBeNull st).2 (by omega),
    miri_readDiscriminant_option_bool_niche b hge⟩
  have hgt : Nat.ble b.toBitVec.toNat 2 = false := by
    rw [Bool.eq_false_iff]; intro h; have hle : b.toNat ≤ 2 := Nat.le_of_ble_eq_true h; omega
  have hDecSc : decodeScalarBytes [.init b none] false = .some (⟨b.toBitVec.toNat, 1⟩, none) := by
    simp [decodeScalarBytes, length, Nat.zero_add]
  have hle0 : Nat.ble 0 b.toBitVec.toNat = true := rfl
  have hVal : validateScalarLayoutBytes wState.memory wLayouts
      (.initialized (.int 8 false) ⟨0, 2⟩) [.init b none] = .ub := by
    unfold validateScalarLayoutBytes wrappingRangeContains
    simp only [wLayouts, length, hasUninitByte, bytesHaveRealProvenance, hDecSc, hle0, hgt]
    rfl
  have hSlice : multiVariantTagSlice? wLayouts
      (lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩))
        (.arbitrary [⟨0⟩] [0])
        (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]])
        false [])
      (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.init b none] =
      .some (0, 1, [.init b none]) := rfl
  unfold validateMultiVariantTagBytes
  simp only [hSlice, hVal]

theorem immutable_static_write_correspondence
    (ga : CapturedAllocation) (base : UInt64) (aid : Miri.Memory.AllocId)
    (alloc : Allocation AnnealProv Unit)
    (hRel : RelGlobalAlloc ga base aid alloc) (hRO : ga.mutability = .not)
    (bs : List AbstractByte) (hNe : bs ≠ []) (hLen : bs.length ≤ ga.bytes.length)
    (byte : UInt8) (sc : Scalar AnnealProv) :
    let range := allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes (UInt64.ofNat bs.length))
    writeRawPtrEndpointBytes
      { frame := { blockIdx := 0, stmtIdx := 0, locals := [] },
        memory := { emptyMemory with globals := [ga] } }
      [] [] wLayouts ⟨ga.allocId, 0⟩ bs = .ub ∧
    Allocation.writeScalar annealTargetDataLayout range sc alloc = .error .readOnlyAllocation alloc ∧
    Allocation.writeRepeatedByte Miri.ABI.Size.ZERO byte (UInt64.ofNat bs.length)
      (Miri.ABI.Size.ofBytes 8) alloc = .error .readOnlyAllocation alloc := by
  have hARo : alloc.mutability = .Not := hRel.mut_iff.2 hRO
  have hLookup : lookupGlobalAlloc [ga] ga.allocId = .some ga := by simp [lookupGlobalAlloc]
  have hFits : Nat.ble (Nat.add 0 (length bs)) (length ga.bytes) = true := by
    rw [seq_length_eq, seq_length_eq, Nat.ble_eq, Nat.add_eq]; omega
  have hPos : 0 < bs.length := by cases bs with | nil => exact absurd rfl hNe | cons _ _ => simp
  have h64 := hRel.2.2.2.2.2.1
  have hSzA := hRel.2.2.2.1
  have hLenA := hRel.2.2.2.2.1
  have hCntNe : UInt64.ofNat bs.length ≠ 0 := by
    intro h; have := congrArg UInt64.toNat h
    rw [vg_u64_toNat_ofNat (by omega)] at this; change bs.length = 0 at this; omega
  have hSl := vg_getBytesUnchecked_inbounds alloc (by rw [hSzA, hLenA]) 0 bs.length (by rw [hSzA]; omega)
  refine ⟨?_, miri_alloc_writeScalar_readOnly_err _ _ _ alloc hARo,
    (miri_alloc_writeRepeatedByte_readOnly_err Miri.ABI.Size.ZERO byte (UInt64.ofNat bs.length)
      (Miri.ABI.Size.ofBytes 8) alloc hARo ⟨_, hSl⟩).1 hCntNe⟩
  unfold writeRawPtrEndpointBytes resolveLiveMemEndpoint endpointAccessCheck rawPtrEndpointWritable
  dsimp only [emptyMemory, lookupBorrow]
  rw [hLookup]; dsimp only; rw [hFits, hRO]
  have hNz : (length bs).beq 0 = false := by
    rw [seq_length_eq]; cases bs with | nil => exact absurd rfl hNe | cons _ _ => rfl
  rw [hNz]; rfl

theorem ptr_byte_unaligned_coherence_correspondence (base addr allocId tag : Nat)
    (hbd : base + 8 < 2 ^ 64)
    (ha : allocId + 1 < 2 ^ 64) (ht : tag + 1 < 2 ^ 64) :
    let bs := encodePtrBytes addr 8 allocId tag
    abstractBytesCoherentPtrProv? bs = some ⟨allocId, tag, 0, normPtrByteOffset 8 addr, 8⟩ ∧
    trRead (PtrByteCoherenceLM.V08.trEntriesAt pvRt base bs) (UInt64.ofNat base) 8 =
      .ok (some (pvRt allocId tag)) ∧
    trRead (PtrByteCoherenceLM.V08.trEntriesAt pvCt base bs) (UInt64.ofNat base) 8 =
      .ok (some (pvCt allocId tag)) := by
  intro bs
  have hcoh : abstractBytesCoherentPtrProv? bs =
      some ⟨allocId, tag, 0, normPtrByteOffset 8 addr, 8⟩ := by
    simp (config := { decide := true }) [bs,
      abstractBytesCoherentPtrProv?, abstractBytesCoherentPtrProvAux]
    rfl
  have hwf : ∀ (i : Nat) (v : UInt8) (f : PtrByteFrag),
      bs[i]? = some (.init v (some f)) → PtrByteCoherenceLM.V08.WF 8 f := by
    intro i v f hi
    obtain ⟨v', f', hv, _, hwf⟩ := PtrByteCoherenceLM.V08.encodePtrBytes_wf addr 8 allocId tag i _ hi
    injection hv with _ hf; injection hf with hf; subst hf; exact hwf
  have hRt : trRead (PtrByteCoherenceLM.V08.trEntriesAt pvRt base bs) (UInt64.ofNat base) 8 =
      .ok (some (pvRt allocId tag)) := by
    have h := PtrByteCoherenceLM.V08.readPtr8_allBytes_at_runtime_corr pvRt rfl base hbd bs rfl hwf
      (fun i v f hi => by
        obtain ⟨_, _, hv, hf, _⟩ := PtrByteCoherenceLM.V08.encodePtrBytes_wf addr 8 allocId tag i _ hi
        injection hv with _ he; injection he with he; subst he; subst hf
        exact PtrByteCoherenceLM.pvRt_ne_wildcard allocId tag ha ht)
      (fun i j vi vj fi fj hi hj _ => by
        obtain ⟨_, _, hvi, hfi, _⟩ := PtrByteCoherenceLM.V08.encodePtrBytes_wf addr 8 allocId tag i _ hi
        obtain ⟨_, _, hvj, hfj, _⟩ := PtrByteCoherenceLM.V08.encodePtrBytes_wf addr 8 allocId tag j _ hj
        injection hvi with _ hei; injection hei with hei; subst hei; subst hfi
        injection hvj with _ hej; injection hej with hej; subst hej; subst hfj
        exact ⟨rfl, rfl⟩)
    rw [h, hcoh]; rfl
  have hCt : trRead (PtrByteCoherenceLM.V08.trEntriesAt pvCt base bs) (UInt64.ofNat base) 8 =
      .ok (some (pvCt allocId tag)) := by
    have h := PtrByteCoherenceLM.V08.readPtr8_allBytes_at_ctfe_corr pvCt rfl base hbd bs rfl hwf
      (fun i v f hi => by intro hw; cases hw)
      (fun i j vi vj fi fj hi hj _ => by
        obtain ⟨_, _, hvi, hfi, _⟩ := PtrByteCoherenceLM.V08.encodePtrBytes_wf addr 8 allocId tag i _ hi
        obtain ⟨_, _, hvj, hfj, _⟩ := PtrByteCoherenceLM.V08.encodePtrBytes_wf addr 8 allocId tag j _ hj
        injection hvi with _ hei; injection hei with hei; subst hei; subst hfi
        injection hvj with _ hej; injection hej with hej; subst hej; subst hfj
        exact ⟨rfl, rfl⟩)
    rw [h, hcoh]
  exact ⟨hcoh, hRt, hCt⟩


def v08RelToV06 : TreeBorrowRelatedness → Trusted.Rustc.V2026_06_01.MirSemantics.TreeBorrowRelatedness
  | .localAccess => .localAccess
  | .foreignAccess => .foreignAccess

def v08PermToV06 : TreeBorrowPerm → Trusted.Rustc.V2026_06_01.MirSemantics.TreeBorrowPerm
  | .cell => .cell
  | .reservedFrz c => .reservedFrz c
  | .reservedIM => .reservedIM
  | .unique => .unique
  | .frozen => .frozen
  | .disabled => .disabled

/-- Universal dispatch theorem for `evalUnlinkedPtrAccessCall?`:
- `core::ptr::read_unaligned`  -> `evalRawPtrLoadCall false false`
- `core::ptr::write_unaligned` -> `evalRawPtrStoreCall false false`
- `core::ptr::read_volatile`   -> `evalRawPtrLoadCall true true`
- `core::ptr::write_volatile`  -> `evalRawPtrStoreCall true true` -/
theorem evalUnlinkedPtrAccessCall?_dispatch
    (s : MachineState) (target : ResolvedCallTarget)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (argOps : List Operand) (argVals : List Value)
    (locals' : List LocalSlot) (destination : Place) (targetOpt : Option BasicBlockIdx) :
    (target.defPath = "core::ptr::read_unaligned" →
      evalUnlinkedPtrAccessCall? s target bodyLocalDecls bodyLayouts argOps argVals locals' destination targetOpt =
        .some (evalRawPtrLoadCall false false s target bodyLocalDecls bodyLayouts argOps argVals locals' destination targetOpt)) ∧
    (target.defPath = "core::ptr::write_unaligned" →
      evalUnlinkedPtrAccessCall? s target bodyLocalDecls bodyLayouts argOps argVals locals' destination targetOpt =
        .some (evalRawPtrStoreCall false false s target bodyLocalDecls bodyLayouts argOps argVals locals' destination targetOpt)) ∧
    (target.defPath = "core::ptr::read_volatile" →
      evalUnlinkedPtrAccessCall? s target bodyLocalDecls bodyLayouts argOps argVals locals' destination targetOpt =
        .some (evalRawPtrLoadCall true true s target bodyLocalDecls bodyLayouts argOps argVals locals' destination targetOpt)) ∧
    (target.defPath = "core::ptr::write_volatile" →
      evalUnlinkedPtrAccessCall? s target bodyLocalDecls bodyLayouts argOps argVals locals' destination targetOpt =
        .some (evalRawPtrStoreCall true true s target bodyLocalDecls bodyLayouts argOps argVals locals' destination targetOpt)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    (unfold evalUnlinkedPtrAccessCall? classifyUnlinkedPtrAccess?; rw [h]; rfl)

/-- Universal 32-bit `isize::MAX` overflow correspondence (`Trusted V08` over `wLayouts32` ↔
unmodified Miri `Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout32 lmIsizeMax32) () "volatile_set_memory"`):
for EVERY `u ∈ {u8, u32}`, EVERY `byte : UInt8`, EVERY 32-bit `count : UInt64` with
`count.toNat < 2 ^ 32` and `isizeMaxBytes (layoutPointerBytes wLayouts32) < count.toNat * u.width`,
BOTH Trusted `evalVolatileSetMemoryCall` and unmodified Miri `Intrinsics.eval` fault UB!
(Pointer-independent: both sides reject `isize::MAX` overflow before resolving or dereferencing
the destination pointer, so no `RelGlobalAlloc` / `hGlob` allocation link is required.) -/
theorem sim_volatile_set_memory_isize_overflow_32
    (u : LMUintTy) (s : MachineState) (allocId off : Nat) (byte : UInt8) (count : UInt64)
    (target : ResolvedCallTarget) (argOps : List Operand)
    (destLoc : Nat) (targetBb : BasicBlockIdx) (st : VolatileGlobalState)
    (hAllocId : allocId ≠ 0)
    (hCnt32 : count.toNat < 2 ^ 32)
    (hOv : isizeMaxBytes (layoutPointerBytes wLayouts32) < count.toNat * u.width)
    (hPt : resolveIntrinsicPointeeTy? target wBody32.localDecls wLayouts32 argOps = .some (simRigidTy u))
    (hFull : resolveIntrinsicPointeeFullTy wBody32.localDecls wLayouts32 argOps (simRigidTy u) =
      { kind := simRigidTy u, layoutIdx := simLayIdx u }) :
    let h32 := volatileGlobalIntrinsicHooks annealTargetDataLayout32 lmIsizeMax32
    let dstOp := vgPtrOp annealTargetDataLayout32 u st.allocId (st.baseAddr + UInt64.ofNat off)
    evalVolatileSetMemoryCall s target wBody32.localDecls wLayouts32 argOps
      [.ptr ⟨allocId, off⟩ 4, .scalar ⟨byte.toNat, 1⟩, .scalar ⟨count.toNat, 4⟩]
      s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb) = MirStepNode.fail .ub ∧
    Intrinsics.eval h32 () "volatile_set_memory" #[]
      #[dstOp, vgU8Op byte, vgUsizeOp annealTargetDataLayout32 count]
      (.ret vgUnitLayout) (some targetBb) st =
      .error (.undefinedBehavior "overflow computing total size of write_bytes") st := by
  dsimp only
  have hAidNz : Nat.beq allocId 0 = false := by
    cases hb : Nat.beq allocId 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hAllocId
  have hNull : isNullThinPtr s.memory (layoutPointerBytes wLayouts32) (.ptr ⟨allocId, off⟩ 4) = .some false := by
    unfold isNullThinPtr; simp [layoutPointerBytes, wLayouts32, hAidNz]
  have hByteDec : decodeVolatileSetByte? (.scalar ⟨byte.toNat, 1⟩) = .ok byte.toNat := by
    have hb : byte.toNat < 256 := byte.toFin.isLt
    have hlt : Nat.blt byte.toNat 256 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
    unfold decodeVolatileSetByte?; simp [hlt]
  have hCntDec : decodeUsizeArg? s.memory (layoutPointerBytes wLayouts32) (.scalar ⟨count.toNat, 4⟩) = .ok count.toNat := by
    have hlt : Nat.blt count.toNat (scalarModulus 4) = true := by
      unfold Nat.blt; rw [Nat.ble_eq]; change count.toNat + 1 ≤ 2 ^ 32; omega
    unfold decodeUsizeArg?; simp [layoutPointerBytes, wLayouts32, hlt]
  have hSized : isUnsizedRigidTy 8 (simRigidTy u) = false := by cases u <;> rfl
  have hElemLay : resolveRawPtrElemLayout? wBody32.localDecls wLayouts32 (simRigidTy u)
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = .some (u.width, u.width) := by
    cases u <;> rfl
  have hElemNz : Nat.beq u.width 0 = false := by cases u <;> rfl
  have hIsizeEq : Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts32)) 2) 1 = 2 ^ 31 - 1 := rfl
  have hOv' : 2 ^ 31 - 1 < count.toNat * u.width := hOv
  have hBleF : Nat.ble (Nat.mul count.toNat u.width) (2 ^ 31 - 1) = false := by
    cases hb : Nat.ble (Nat.mul count.toNat u.width) (2 ^ 31 - 1)
    · rfl
    · have := Nat.le_of_ble_eq_true hb; simp only [Nat.mul_eq] at this; omega
  have hCompNone : IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) count lmIsizeMax32 = none := by
    rw [← (isizeMax_overflow_iff_miri_32 (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)) count).2]
    have hw : (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat = u.width := by cases u <;> rfl
    change Nat.ble (Nat.mul count.toNat (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)).bytes.toNat) (2 ^ 31 - 1) = false
    rw [hw]; exact hBleF
  have hByteRound : UInt8.ofNat (BitVec.ofNat 128 byte.toNat).toNat = byte := by
    have hb : byte.toNat < 256 := byte.toFin.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact UInt8.ofNat_toNat
  have h32 : (UInt32.ofNat count.toNat).toNat = count.toNat := by
    change count.toNat % 2 ^ 32 = count.toNat; exact Nat.mod_eq_of_lt hCnt32
  have hCnt32Round : UInt64.ofNat (BitVec.ofNat 128 (UInt32.ofNat count.toNat).toNat).toNat = count := by
    apply UInt64.toNat_inj.mp
    rw [h32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), vg_u64_toNat_ofNat (by omega)]
  have hCnt32NotGt : ¬ (BitVec.ofNat 128 (UInt32.ofNat count.toNat).toNat).toNat > 18446744073709551615 := by
    rw [h32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hPtr32Mod : (BitVec.ofNat 128 (UInt32.ofNat (st.baseAddr + UInt64.ofNat off).toNat).toNat).toNat ≤ 18446744073709551615 := by
    have hlt : (UInt32.ofNat (st.baseAddr + UInt64.ofNat off).toNat).toNat < 2 ^ 32 := (UInt32.ofNat _).toFin.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨?_, ?_⟩
  · unfold evalVolatileSetMemoryCall
    simp only [hNull, hByteDec, hCntDec, hPt, hSized, hFull, hElemLay, hElemNz, hIsizeEq, hBleF]
  · rw [miri_intrinsics_eval_volatile_set_memory]
    unfold Intrinsics.writeBytes
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.pointer,
      Miri.Interpreter.Intrinsics.scalar, Miri.Interpreter.Intrinsics.usize]
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.scalar]
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.liftResult,
      Miri.Interpreter.Intrinsics.ub]
    cases u <;> (
      dsimp only [LMUintTy.width] at hCompNone
      simp only [volatileGlobalIntrinsicHooks, vgPtrOp, vgU8Op, vgUsizeOp, vgPtrSizedScalarInt,
        LMUintTy.ptrLayout, LMUintTy.ptrTyId, LMUintTy.miriLayout, scalarLayoutData,
        translateSizeBytes, translateAlignBytes, vgUsizeLayout,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, throw, throwThe,
        MonadExceptOf.throw, EStateM.throw, Except.bind, Except.pure, Except.mapError,
        show Miri.ABI.Size.fromBits Miri.ABI.PointerWidth.w32.bits = Miri.ABI.Size.ofBytes 4 from rfl,
        show ((Miri.ABI.Size.ofBytes 4).bytes == 0) = false from rfl,
        show ((Miri.ABI.Size.ofBytes 1).bytes == 0) = false from rfl,
        bne_self_eq_false, 
        Miri.Interpreter.Immediate.toScalar, Miri.Memory.Scalar.toPointer,
        Miri.Memory.Scalar.toBitsOrPtrInternal, Miri.Memory.Pointer.withOptionalProvenance,
        Miri.Memory.Scalar.fromPointer, Miri.Memory.Scalar.fromScalarInt,
        Miri.Memory.Scalar.toUInt8, Miri.Memory.Scalar.toTargetUsize, Miri.Memory.Scalar.toUInt,
        Miri.Memory.Scalar.toBits, Miri.Memory.Scalar.toScalarInt, Miri.Memory.Scalar.tryToScalarInt,
        Miri.Memory.ScalarInt.toBits, Miri.Memory.ScalarInt.ofUInt8, Miri.Memory.ScalarInt.ofUInt32,
        Miri.Memory.ScalarInt.size,
        annealTargetDataLayout32, annealTargetDataLayout, hByteRound, hCnt32NotGt, hCnt32Round,
        Bool.false_eq_true, ↓reduceIte, hCompNone])

/-- **Universal Step Simulation 5 (Unaligned Load: `read_unaligned` / `unaligned_volatile_load`)**:
for EVERY `u ∈ {u8, u32}`, EVERY `isVolatile : Bool`, EVERY live global allocation `ga` of
**ARBITRARY alignment** (including `align = 1`!) placed at **ARBITRARY nonzero base address**
(including odd `0x1001`!), EVERY byte offset `off` (including odd offsets!), and a fresh distinct
stack scratch allocation `st.tmp` (`MaybeUninit<T>`, size `u.width`, `st.allocId ≠ st.tmpId`),
`Trusted.V08.evalRawPtrLoadCall isVolatile false` agrees with `Intrinsics.copyWith (unalignedCopyHooks ...)`
(Miri's exact `core::ptr::read_unaligned` `CopyNonOverlapping` lowering for `isVolatile = false`; for
`isVolatile = true`, vendored `Intrinsics.eval` returns `.ok false` on `unaligned_volatile_load` per
`DIV-LM-VENDOR-UNMATCHED-NAMES`, so `copyWith` serves as a Lean-chosen reference model copying
`u.width` `u8` bytes at alignment `1`
with `nonoverlapping = true` into `st.tmp`, followed by `st'.tmp.readScalar` = `tmp.assume_init()`):
1. OOB (`ga.bytes.length < off + u.width`): Trusted `.fail .ub` ∧ Miri `copyWith = .error (.undefinedBehavior "memory access out of bounds") st`;
2. In-bounds, uninit (`initAll = false`): Trusted `.fail .ub` ∧ Miri `copyWith = .ok () st'` ∧ `st'.tmp.readScalar` faults `.invalidUninitBytes` (`tmp.assume_init()` UB!);
3. In-bounds, init (`initAll = true`): Trusted steps and writes `Scalar ⟨lmLeValue ds, u.width⟩` to `destLoc`,
   Miri `copyWith = .ok () st'` AND `st'.tmp.readScalar = .ok (Scalar.fromScalarInt msc)` with
   `LMUintScalarRel (lmLeValue ds) u.width msc`, preserving `RelGlobalAlloc`!
(Null and provenance-free integer pointers are outside the live-allocation hypotheses and documented in `DIV-LM-VOLATILE-MMIO`.) -/
theorem sim_unaligned_load_copyWith
    (u : LMUintTy) (isVolatile : Bool)
    (s : MachineState) (ga : CapturedAllocation) (off : Nat)
    (target : ResolvedCallTarget) (argOps : List Operand)
    (destLoc : Nat) (targetBb : BasicBlockIdx)
    (st : UnalignedCopyState) (initAll tmpInit : Bool)
    (hAllocId : ga.allocId ≠ 0)
    (hDistinct : st.allocId ≠ st.tmpId)
    (hOffFit : st.baseAddr.toNat + off + u.width < 2 ^ 64)
    (hNoBor : lookupBorrow s.memory.borrows ga.allocId = .none)
    (hGlob : lookupGlobalAlloc s.memory.globals ga.allocId = .some ga)
    (hRel : RelGlobalAlloc ga st.baseAddr st.allocId st.alloc)
    (hMask : st.alloc.initializationMask = InitMask.new st.alloc.byteSize initAll)
    (hInitBytes : (initAll = true → ∃ raw : List UInt8, ga.bytes = raw.map some) ∧
                  (initAll = false → ga.bytes = List.replicate ga.bytes.length none))
    (hTmpSz : st.tmp.byteSize.bytes.toNat = u.width)
    (hTmpLen : st.tmp.len = u.width)
    (hTmpMut : st.tmp.mutability = .Mut)
    (hTmpProv : st.tmp.provenanceMap = ProvenanceMap.new)
    (hTmpMask : st.tmp.initializationMask = InitMask.new st.tmp.byteSize tmpInit)
    (hPt : resolveIntrinsicPointeeTy? target wBody.localDecls wLayouts argOps = .some (simRigidTy u))
    (hFull : resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts argOps (simRigidTy u) =
      { kind := simRigidTy u, layoutIdx := simLayIdx u })
    (hDestTy : placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] } =
      .some { kind := simRigidTy u, layoutIdx := simLayIdx u })
    (hDestSlot : ∃ slot, get? s.frame.locals destLoc = .some slot ∧ slot ≠ .dead)
    (hNoProt : hasProtectedWriteConflict s.memory.borrows s.memory.activeProtectors
      destLoc .none .nil 0 0 (length s.memory.callStack) = false) :
    let h := unalignedCopyHooks annealTargetDataLayout lmIsizeMax64
    let srcOp := vgPtrOp annealTargetDataLayout .u8 st.allocId (st.baseAddr + UInt64.ofNat off)
    let dstOp := vgPtrOp annealTargetDataLayout .u8 st.tmpId st.tmpBaseAddr
    let cntOp := vgUsizeOp annealTargetDataLayout (UInt64.ofNat u.width)
    let tRes := evalRawPtrLoadCall isVolatile false s target wBody.localDecls wLayouts argOps
      [.ptr ⟨ga.allocId, off⟩ 8] s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb)
    let mCopy := Intrinsics.copyWith h () srcOp dstOp cntOp true st
    (ga.bytes.length < off + u.width →
      tRes = MirStepNode.fail .ub ∧
      mCopy = .error (.undefinedBehavior "memory access out of bounds") st) ∧
    (off + u.width ≤ ga.bytes.length → initAll = false →
      tRes = MirStepNode.fail .ub ∧
      ∃ st', mCopy = .ok () st' ∧
        (∃ bad, st'.tmp.readScalar annealTargetDataLayout
          (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width))) false =
          .error (.invalidUninitBytes bad))) ∧
    (off + u.width ≤ ga.bytes.length → initAll = true →
      ∃ s' st' msc ds,
        (ga.bytes.drop off).take u.width = ds.map some ∧
        tRes = MirStepNode.step s' ∧
        get? s'.frame.locals destLoc = .some (.init (.scalar ⟨lmLeValue ds, u.width⟩)) ∧
        mCopy = .ok () st' ∧
        st'.tmp.readScalar annealTargetDataLayout
          (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width))) false =
          .ok (Scalar.fromScalarInt msc) ∧
        LMUintScalarRel (lmLeValue ds) u.width msc ∧
        RelGlobalAlloc ga st'.baseAddr st'.allocId st'.alloc) := by
  dsimp only
  have ⟨hRel0, hPow2, _, hSzA, hLenA, _, hBaseNz, _, hProvA, _, _, _⟩ := hRel
  have hAidNz : Nat.beq ga.allocId 0 = false := by
    cases hb : Nat.beq ga.allocId 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hAllocId
  have hNull : isNullThinPtr s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .some false := by
    unfold isNullThinPtr; simp [layoutPointerBytes, wLayouts, hAidNz]
  have hSized : isUnsizedRigidTy 8 (simRigidTy u) = false := by cases u <;> rfl
  have hInh : isUninhabitedTy wBody.localDecls wLayouts 8
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = false := by cases u <;> rfl
  have hElemLay : resolveRawPtrElemLayout? wBody.localDecls wLayouts (simRigidTy u)
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = .some (u.width, u.width) := by
    cases u <;> rfl
  have hIsize : Nat.ble u.width (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1) = true := by
    cases u <;> rfl
  have hEq0 : Nat.beq u.width 0 = false := by cases u <;> rfl
  have hNz : Bool.not (Nat.beq u.width 0) = true := by cases u <;> rfl
  have hIntStep : rawPtrIntAddrAccessStep? isVolatile s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .none := by
    unfold rawPtrIntAddrAccessStep? rawAccessIntAddr?
    simp [layoutPointerBytes, wLayouts, hAidNz]
  have hCheckAl1 : checkRawPtrAccessAligned s s.frame.locals wBody.localDecls wLayouts
      (.ptr ⟨ga.allocId, off⟩ 8) 1 true = .ok () := by
    unfold checkRawPtrAccessAligned; simp [layoutPointerBytes, wLayouts, hAidNz]
  have hResEp : resolveLiveMemEndpoint s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ =
      .ok { allocKey := .global ga.allocId, allocSize := length ga.bytes, effOff := off,
            tagWindow := .some (0, length ga.bytes), borrow? := .none, globalAlloc? := .some ga,
            targetDecls := wBody.localDecls, targetLayouts := wLayouts,
            rootTy? := .none, rootSlot? := .none, rootAlign? := .some ga.align.bytes } := by
    unfold resolveLiveMemEndpoint; simp only [hNoBor, hGlob, hPow2, ProvenancePtr.tag]
  have hAddrNat : (st.baseAddr + UInt64.ofNat off).toNat = st.baseAddr.toNat + off := by
    rw [UInt64.toNat_add, vg_u64_toNat_ofNat (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  have hSubAddr : (st.baseAddr + UInt64.ofNat off) - st.baseAddr = UInt64.ofNat off := by
    apply UInt64.toNat_inj.mp
    have hLe : st.baseAddr ≤ st.baseAddr + UInt64.ofNat off := by rw [UInt64.le_iff_toNat_le, hAddrNat]; omega
    rw [UInt64.toNat_sub_of_le _ _ hLe, hAddrNat, vg_u64_toNat_ofNat (by omega)]; omega
  have hNotLtBase : ¬ (st.baseAddr + UInt64.ofNat off < st.baseAddr) := by
    rw [UInt64.lt_iff_toNat_lt, hAddrNat]; omega
  have hDistBeq : (st.allocId == st.tmpId) = false := by
    cases hb : (st.allocId == st.tmpId)
    · rfl
    · exact absurd (eq_of_beq hb) hDistinct
  have hResolveSrc : ucResolveOffset st.allocId st.baseAddr
      ⟨Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off), some (.concrete st.allocId BorTag.one)⟩ =
      .ok (Miri.ABI.Size.ofBytes (UInt64.ofNat off)) := by
    unfold ucResolveOffset; simp [Miri.ABI.Size.ofBytes, hNotLtBase, hSubAddr]
  have hResolveDst : ucResolveOffset st.tmpId st.tmpBaseAddr
      ⟨Miri.ABI.Size.ofBytes st.tmpBaseAddr, some (.concrete st.tmpId BorTag.one)⟩ =
      .ok (Miri.ABI.Size.ofBytes (UInt64.ofNat 0)) := by
    unfold ucResolveOffset; simp [Miri.ABI.Size.ofBytes]
  have hMiriCopyEq :
      Intrinsics.copyWith (unalignedCopyHooks annealTargetDataLayout lmIsizeMax64) ()
        (vgPtrOp annealTargetDataLayout .u8 st.allocId (st.baseAddr + UInt64.ofNat off))
        (vgPtrOp annealTargetDataLayout .u8 st.tmpId st.tmpBaseAddr)
        (vgUsizeOp annealTargetDataLayout (UInt64.ofNat u.width)) true st =
      match Allocation.copy st.alloc
          (allocRange (Miri.ABI.Size.ofBytes (UInt64.ofNat off)) (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)))
          (Miri.ABI.Size.ofBytes (UInt64.ofNat 0)) (Miri.ABI.Size.ofBytes 8) false true st.tmp with
      | .ok () tmp' => .ok () { st with tmp := tmp' }
      | .error e _ => .error (vgAllocErrToStepError e) st := by
    unfold Intrinsics.copyWith
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.liftResult,
      Miri.Interpreter.Intrinsics.ub]
    have hAlSrc := vg_size_isAligned_u8 (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off))
    have hAlDst := vg_size_isAligned_u8 (Miri.ABI.Size.ofBytes st.tmpBaseAddr)
    cases u <;> (
      simp only [vgPtrOp, LMUintTy.ptrLayout, LMUintTy.ptrTyId,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure,
        uc_pointeeType_11, uc_layoutOf_1]
      simp only [unalignedCopyHooks, ucCheckAlign, vgUsizeOp, vgPtrSizedScalarInt,
        LMUintTy.miriLayout, LMUintTy.width, scalarLayoutData,
        translateSizeBytes, show translateAlignBytes 1 = { pow2 := 0 } by decide,
        vg_scalar_fromPointer_toPointer, vgUsizeLayout,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, 
        Except.bind, Except.pure, Except.mapError,
        show Miri.ABI.Size.fromBits Miri.ABI.PointerWidth.w64.bits = Miri.ABI.Size.ofBytes 8 from rfl,
        show ((Miri.ABI.Size.ofBytes 8).bytes == 0) = false from rfl,
        bne_self_eq_false, beq_self_eq_true, Bool.and_self,
        Miri.Interpreter.Immediate.toScalar, Miri.Memory.Scalar.fromScalarInt,
        Miri.Memory.Scalar.toTargetUsize, Miri.Memory.Scalar.toUInt,
        Miri.Memory.Scalar.toBits, Miri.Memory.Scalar.toScalarInt, Miri.Memory.Scalar.tryToScalarInt,
        Miri.Memory.ScalarInt.toBits, Miri.Memory.ScalarInt.ofUInt64, Miri.Memory.ScalarInt.size,
        show annealTargetDataLayout.pointerWidth = Miri.ABI.PointerWidth.w64 from rfl,
        hAlSrc, hAlDst, hDistBeq, Bool.false_eq_true, ↓reduceIte,
        show IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat 1)) (UInt64.ofNat 1) lmIsizeMax64 =
          some (Miri.ABI.Size.ofBytes (UInt64.ofNat 1)) by decide,
        show IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat 1)) (UInt64.ofNat 4) lmIsizeMax64 =
          some (Miri.ABI.Size.ofBytes (UInt64.ofNat 4)) by decide,
        show ((Miri.ABI.Size.ofBytes (UInt64.ofNat 1)).bytes == 0) = false from rfl,
        show ((Miri.ABI.Size.ofBytes (UInt64.ofNat 4)).bytes == 0) = false from rfl,
        show (BitVec.ofNat 128 (UInt64.ofNat 1).toNat).toNat = 1 by decide,
        show (BitVec.ofNat 128 (UInt64.ofNat 4).toNat).toNat = 4 by decide,
        show ¬ (1 > 18446744073709551615) by decide,
        show ¬ (4 > 18446744073709551615) by decide,
        hResolveSrc, hResolveDst])
  have hWidthPos : 0 < u.width := by cases u <;> decide
  have hSpec := vg_copy_cross_spec st.alloc st.tmp initAll tmpInit off 0 u.width
    (by rw [hSzA, hLenA]) (by rw [hTmpSz, hTmpLen]) hProvA hTmpProv hMask hTmpMask
    hWidthPos (by omega) (by cases u <;> decide)
  refine ⟨?cOob, ?cUninit, ?cInit⟩
  case cOob =>
    intro hOob
    have hBleF : Nat.ble (Nat.add off u.width) ga.bytes.length = false := by
      cases hb : Nat.ble (Nat.add off u.width) ga.bytes.length
      · rfl
      · have := Nat.le_of_ble_eq_true hb; simp only [Nat.add_eq] at this; omega
    have hRdUb : readRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ u.width = .ub := by
      unfold readRawPtrEndpointBytes endpointAccessCheck
      simp only [hResEp, seq_length_eq, hBleF]
    obtain ⟨e, d', hCopyErr, r', s', hEqE⟩ := hSpec.1 (Or.inl (by rw [hSzA]; exact hOob))
    subst hEqE
    refine ⟨?_, ?_⟩
    · unfold evalRawPtrLoadCall
      simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hEq0, Bool.not_false,
        hCheckAl1, hIntStep, hRdUb]
    · rw [hMiriCopyEq, hCopyErr]; rfl
  case cUninit =>
    intro hIn hF
    have hGaNone : ga.bytes = List.replicate ga.bytes.length none := hInitBytes.2 hF
    have hSliceNone : ((ga.bytes.drop off).take u.width).map optByteToAbstract =
        List.replicate u.width .uninit := by
      rw [hGaNone, List.drop_replicate, List.take_replicate, List.map_replicate]
      have hMin : min u.width (ga.bytes.length - off) = u.width := by omega
      rw [hMin]; rfl
    have hBleT : Nat.ble (Nat.add off u.width) ga.bytes.length = true := Nat.ble_eq.mpr hIn
    have hWin : Nat.ble 0 off = true := rfl
    have hRdOk : readRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ u.width =
        .ok (s.memory.borrows, List.replicate u.width .uninit) := by
      unfold readRawPtrEndpointBytes endpointAccessCheck endpointBorrowsAfterRead readRootAbstractBytes
      simp only [hResEp, seq_length_eq, hBleT, hEq0, hWin, Bool.true_and,
        show layoutPointerBytes wLayouts = 8 from rfl,
        globalAllocSlice_no_relocs ga hRel0, sliceAbstractBytes_map_opt ga.bytes off u.width hIn, hSliceNone]
    have hDecUb : decodeRawPtrLoadValue s.memory wBody.localDecls wLayouts
        { kind := simRigidTy u, layoutIdx := simLayIdx u } (List.replicate u.width .uninit) = .ub := by
      cases u <;> rfl
    obtain ⟨tmp', hCopyOk, hSz', hLen', _, hProv', hMask'⟩ :=
      hSpec.2.2.1 (by rw [hSzA]; exact hIn) rfl hTmpSz.symm hTmpMut hF
    obtain ⟨bad, hRdErr⟩ := (vg_readScalar_u8_u32_spec tmp' false u 0
      (by rw [hSz', hLen', hTmpSz, hTmpLen]) hProv' (by rw [hSz']; exact hMask') (by cases u <;> decide)).2.1
      (by rw [hSz', hTmpSz]; omega) rfl
    refine ⟨?_, { st with tmp := tmp' }, by rw [hMiriCopyEq, hCopyOk], bad, hRdErr⟩
    unfold evalRawPtrLoadCall
    simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hEq0, Bool.not_false,
      hCheckAl1, hIntStep, hRdOk, hDecUb]
  case cInit =>
    intro hIn hT
    obtain ⟨raw, hRawGa⟩ := hInitBytes.1 hT
    have hRawArr : (vgAllocRaw st.alloc).toList = raw := hRel.raw_eq_of_all_init hRawGa
    let ds : List UInt8 := (raw.drop off).take u.width
    have hDsLen : ds.length = u.width := by
      have hrl : raw.length = ga.bytes.length := by rw [hRawGa, List.length_map]
      simp [ds]; omega
    have hDsGa : (ga.bytes.drop off).take u.width = ds.map some := by
      rw [hRawGa, ← List.map_drop, ← List.map_take]
    obtain ⟨tmp', hCopyOk, hSz', hLen', _, hProv', hMask', hRaw'⟩ :=
      hSpec.2.2.2 (by rw [hSzA]; exact hIn) (by rw [hTmpSz]; omega) hTmpMut hT (Or.inr ⟨rfl, hTmpSz.symm⟩)
    rw [hRawArr] at hRaw'
    have hTmpRawEq : (vgAllocRaw tmp').toList = ds := by
      have hDrop : (vgAllocRaw st.tmp).toList.drop u.width = [] := by
        rw [List.drop_eq_nil_iff, Array.length_toList, ← vg_alloc_len_eq_raw_size, hTmpLen]
        exact Nat.le_refl _
      simpa [ds, hDrop] using hRaw'
    have hRdM := (vg_readScalar_u8_u32_spec tmp' true u 0
      (by rw [hSz', hLen', hTmpSz, hTmpLen]) hProv' (by rw [hSz']; exact hMask') (by cases u <;> decide)).2.2
      (by rw [hSz', hTmpSz]; omega) rfl
    have hExEq : ((vgAllocRaw tmp').extract 0 (0 + u.width)).toList = ds := by
      rw [Array.toList_extract, hTmpRawEq, List.extract_eq_take_drop, List.drop_zero,
        Nat.zero_add, Nat.sub_zero, List.take_of_length_le (by rw [hDsLen]; exact Nat.le_refl _)]
    rw [hExEq] at hRdM
    have hBleT : Nat.ble (Nat.add off u.width) ga.bytes.length = true := Nat.ble_eq.mpr hIn
    have hWin : Nat.ble 0 off = true := rfl
    have hRdOk : readRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ u.width =
        .ok (s.memory.borrows, ds.map (fun b => AbstractByte.init b none)) := by
      unfold readRawPtrEndpointBytes endpointAccessCheck endpointBorrowsAfterRead readRootAbstractBytes
      simp only [hResEp, seq_length_eq, hBleT, hEq0, hWin, Bool.true_and,
        show layoutPointerBytes wLayouts = 8 from rfl,
        globalAllocSlice_no_relocs ga hRel0, sliceAbstractBytes_map_opt ga.bytes off u.width hIn,
        hDsGa, List.map_map]
      rfl
    have hDecOk : decodeRawPtrLoadValue s.memory wBody.localDecls wLayouts
        { kind := simRigidTy u, layoutIdx := simLayIdx u }
        (ds.map (fun b => AbstractByte.init b none)) =
        .ok (.scalar ⟨lmLeValue ds, u.width⟩) := by
      cases u with
      | u8 =>
        match hEq : ds with
        | [b0] => exact u8_decode_roundtrip s.memory b0
        | [] | _ :: _ :: _ => simp [LMUintTy.width] at hDsLen
      | u32 =>
        match hEq : ds with
        | [b0, b1, b2, b3] => exact u32_decode_roundtrip s.memory b0 b1 b2 b3
        | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [LMUintTy.width] at hDsLen
    obtain ⟨slot, hGetSlot, hSlotNe⟩ := hDestSlot
    obtain ⟨hSetLoc, hGetLoc'⟩ := seq_set?_of_get?_some s.frame.locals destLoc slot
      (.init (.scalar ⟨lmLeValue ds, u.width⟩)) hGetSlot
    have hValLt : lmLeValue ds < 2 ^ (8 * u.width) := by rw [← hDsLen]; exact lmLeValue_lt ds
    have hValTy : validateValueForTy? wLayouts
        (placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] })
        (.scalar ⟨lmLeValue ds, u.width⟩) = true := by
      rw [hDestTy]
      cases u with
      | u8 =>
        simp only [LMUintTy.width] at hValLt
        have hlt : Nat.blt (lmLeValue ds) 256 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
        simp [validateValueForTy?, simRigidTy, simLayIdx]
      | u32 =>
        simp only [LMUintTy.width] at hValLt
        have hlt : Nat.blt (lmLeValue ds) 4294967296 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
        simp [validateValueForTy?, simRigidTy, simLayIdx]
    let s' : MachineState := {
      frame := ⟨targetBb, 0, s.frame.locals.set destLoc (.init (.scalar ⟨lmLeValue ds, u.width⟩))⟩,
      memory := { s.memory with
        borrows := invalidateConflictingBorrows s.memory.borrows destLoc .none (length s.memory.callStack) } }
    have hWrRet : writeRawPtrIntrinsicReturn s wBody.localDecls wLayouts s.frame.locals
        { local_ := destLoc, projection := [] } (.some targetBb) (.scalar ⟨lmLeValue ds, u.width⟩) =
        MirStepNode.step s' := by
      have hDeclsCons : ∃ d ds_, wBody.localDecls = d :: ds_ := ⟨_, _, rfl⟩
      rcases hDeclsCons with ⟨d, dsDecls, hDeclsEq⟩
      unfold writeRawPtrIntrinsicReturn writeIntrinsicReturnWithProtectors writeReturnDestination
      rw [hValTy, hDeclsEq]
      cases hSlot : slot with
      | dead => exact absurd hSlot hSlotNe
      | uninit => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
      | init _ => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
    let msc : Miri.Memory.ScalarInt := vgUintScalarInt u (lmLeValue ds)
    refine ⟨s', { st with tmp := tmp' }, msc, ds, hDsGa, ?_, hGetLoc', by rw [hMiriCopyEq, hCopyOk],
      hRdM, ⟨hValLt, vgUintScalarInt_size u _, vgUintScalarInt_data u _ hValLt⟩, hRel⟩
    unfold evalRawPtrLoadCall
    simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hEq0, Bool.not_false,
      hCheckAl1, hIntStep, hRdOk, hDecOk, hWrRet]

/-- **Universal Step Simulation 6 (Unaligned Store: `write_unaligned` / `unaligned_volatile_store`)**:
for EVERY `u ∈ {u8, u32}`, EVERY `isVolatile : Bool`, EVERY live initialized global `ga` of
**ARBITRARY alignment** (including `align = 1`!) placed at **ARBITRARY nonzero base address**
(including odd `0x1001`!), EVERY byte offset `off` (including odd offsets!), EVERY canonical value
`v < 2^(8*u.width)`, and a distinct stack source allocation `st.tmp` holding `lmLeBytes v u.width`
(`&raw const src`, `st.allocId ≠ st.tmpId`), `Trusted.V08.evalRawPtrStoreCall isVolatile false`
agrees with `Intrinsics.copyWith (unalignedCopyHooks ...)` (Miri's exact `core::ptr::write_unaligned`
`CopyNonOverlapping` lowering for `isVolatile = false`; for `isVolatile = true`, vendored
`Intrinsics.eval` returns `.ok false` on `unaligned_volatile_store` per `DIV-LM-VENDOR-UNMATCHED-NAMES`,
so `copyWith` serves as a Lean-chosen reference model copying `u.width` `u8` bytes at alignment `1`
with `nonoverlapping = true` from `st.tmp` into `st.alloc + off`):
1. OOB (`ga.bytes.length < off + u.width`): Trusted `.fail .ub` ∧ Miri `copyWith = .error (.undefinedBehavior "memory access out of bounds") st`;
2. In-bounds, immutable `static` (`ga.mutability = .not`): Trusted `.fail .ub` ∧ Miri `copyWith = .error (.undefinedBehavior "write to read-only allocation") st`;
3. In-bounds, mutable `static mut`: BOTH mutate `[off .. off + u.width)` identically to `lmLeBytes v u.width`
   and preserve `RelGlobalAlloc`!
(Null and provenance-free integer pointers are outside the live-allocation hypotheses and documented in `DIV-LM-VOLATILE-MMIO`.) -/
theorem sim_unaligned_store_copyWith
    (u : LMUintTy) (isVolatile : Bool)
    (s : MachineState) (ga : CapturedAllocation) (off v : Nat)
    (target : ResolvedCallTarget) (argOps : List Operand)
    (destLoc : Nat) (targetBb : BasicBlockIdx)
    (st : UnalignedCopyState) (raw : List UInt8)
    (hAllocId : ga.allocId ≠ 0)
    (hDistinct : st.allocId ≠ st.tmpId)
    (hOffFit : st.baseAddr.toNat + off + u.width < 2 ^ 64)
    (hv : v < 2 ^ (8 * u.width))
    (hNoBor : lookupBorrow s.memory.borrows ga.allocId = .none)
    (hGlob : lookupGlobalAlloc s.memory.globals ga.allocId = .some ga)
    (hBytes : ga.bytes = raw.map some)
    (hRel : RelGlobalAlloc ga st.baseAddr st.allocId st.alloc)
    (hMask : st.alloc.initializationMask = InitMask.new st.alloc.byteSize true)
    (hTmpSz : st.tmp.byteSize.bytes.toNat = u.width)
    (hTmpLen : st.tmp.len = u.width)
    (hTmpProv : st.tmp.provenanceMap = ProvenanceMap.new)
    (hTmpMask : st.tmp.initializationMask = InitMask.new st.tmp.byteSize true)
    (hTmpRaw : (vgAllocRaw st.tmp).toList = lmLeBytes v u.width)
    (hPt : resolveIntrinsicPointeeTy? target wBody.localDecls wLayouts argOps = .some (simRigidTy u))
    (hFull : resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts argOps (simRigidTy u) =
      { kind := simRigidTy u, layoutIdx := simLayIdx u })
    (hDestTy : placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] } =
      .some { kind := .tuple [], layoutIdx := 0 })
    (hDestSlot : ∃ slot, get? s.frame.locals destLoc = .some slot ∧ slot ≠ .dead)
    (hNoProt : hasProtectedWriteConflict s.memory.borrows s.memory.activeProtectors
      destLoc .none .nil 0 0 (length s.memory.callStack) = false) :
    let h := unalignedCopyHooks annealTargetDataLayout lmIsizeMax64
    let srcOp := vgPtrOp annealTargetDataLayout .u8 st.tmpId st.tmpBaseAddr
    let dstOp := vgPtrOp annealTargetDataLayout .u8 st.allocId (st.baseAddr + UInt64.ofNat off)
    let cntOp := vgUsizeOp annealTargetDataLayout (UInt64.ofNat u.width)
    let tRes := evalRawPtrStoreCall isVolatile false s target wBody.localDecls wLayouts argOps
      [.ptr ⟨ga.allocId, off⟩ 8, .scalar ⟨v, u.width⟩] s.frame.locals
      { local_ := destLoc, projection := [] } (.some targetBb)
    let mCopy := Intrinsics.copyWith h () srcOp dstOp cntOp true st
    (ga.bytes.length < off + u.width →
      tRes = MirStepNode.fail .ub ∧
      mCopy = .error (.undefinedBehavior "memory access out of bounds") st) ∧
    (off + u.width ≤ ga.bytes.length → ga.mutability = .not →
      tRes = MirStepNode.fail .ub ∧
      mCopy = .error (.undefinedBehavior "write to read-only allocation") st) ∧
    (off + u.width ≤ ga.bytes.length → ga.mutability = .mut →
      ∃ s' ga' st',
        tRes = MirStepNode.step s' ∧
        lookupGlobalAlloc s'.memory.globals ga.allocId = .some ga' ∧
        ga'.bytes = (raw.take off ++ lmLeBytes v u.width ++ raw.drop (off + u.width)).map some ∧
        mCopy = .ok () st' ∧
        RelGlobalAlloc ga' st'.baseAddr st'.allocId st'.alloc) := by
  dsimp only
  have ⟨hRel0, hPow2, hMutIff, hSzA, hLenA, h64, hBaseNz, hBaseFit, hProvA, _, _, hAidEq⟩ := hRel
  have hAidNz : Nat.beq ga.allocId 0 = false := by
    cases hb : Nat.beq ga.allocId 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hAllocId
  have hRawArr : (vgAllocRaw st.alloc).toList = raw := hRel.raw_eq_of_all_init hBytes
  have hNull : isNullThinPtr s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .some false := by
    unfold isNullThinPtr; simp [layoutPointerBytes, wLayouts, hAidNz]
  have hSized : isUnsizedRigidTy 8 (simRigidTy u) = false := by cases u <;> rfl
  have hInh : isUninhabitedTy wBody.localDecls wLayouts 8
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = false := by cases u <;> rfl
  have hElemLay : resolveRawPtrElemLayout? wBody.localDecls wLayouts (simRigidTy u)
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = .some (u.width, u.width) := by
    cases u <;> rfl
  have hIsize : Nat.ble u.width (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1) = true := by
    cases u <;> rfl
  have hEq0 : Nat.beq u.width 0 = false := by cases u <;> rfl
  have hNz : Bool.not (Nat.beq u.width 0) = true := by cases u <;> rfl
  have hIntStep : rawPtrIntAddrAccessStep? isVolatile s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .none := by
    unfold rawPtrIntAddrAccessStep? rawAccessIntAddr?
    simp [layoutPointerBytes, wLayouts, hAidNz]
  have hCheckAl1 : checkRawPtrAccessAligned s s.frame.locals wBody.localDecls wLayouts
      (.ptr ⟨ga.allocId, off⟩ 8) 1 true = .ok () := by
    unfold checkRawPtrAccessAligned; simp [layoutPointerBytes, wLayouts, hAidNz]
  have hEncTrusted : encodeRawPtrStoreValue s.memory wBody.localDecls wLayouts
      { kind := simRigidTy u, layoutIdx := simLayIdx u } u.width (.scalar ⟨v, u.width⟩) =
      .ok ((lmLeBytes v u.width).map (fun b => AbstractByte.init b none)) := by
    cases u with
    | u8 =>
      simp only [LMUintTy.width] at hv
      have hlt : Nat.blt v 256 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
      have hBB : validateBlackBoxValue s.memory wBody.localDecls wLayouts defaultCodecFuel
          { kind := .uint .u8, layoutIdx := 1 } (.scalar ⟨v, 1⟩) = .valid := by
        unfold validateBlackBoxValue; dsimp only [scalarModulus]; rw [hlt]; rfl
      have hEnc : encodeRawValueBytes s.memory wBody.localDecls wLayouts defaultCodecFuel
          (.some { kind := .uint .u8, layoutIdx := 1 }) (.scalar ⟨v, 1⟩) =
          .some [.init (UInt8.ofNat (v % 256)) none] := by
        unfold encodeRawValueBytes
        dsimp only [resolveConsistentLayout?, consistentExplicitLayout?, wLayouts,
          get?, List.getElem?_cons_succ, List.getElem?_cons_zero, encodeLeafForScalarLayout,
          encodeScalarBytes, encodeLittleEndianBytes, encodePlainLittleEndianBytes]
        change Option.some [AbstractByte.init (UInt8.ofNat v) none] = _
        rw [uint8_ofNat_mod]
      unfold encodeRawPtrStoreValue
      dsimp only [simRigidTy, simLayIdx, LMUintTy.width, lmLeBytes, List.map, rawPtrBareScalarStructLayout?]
      rw [hBB, hEnc]; rfl
    | u32 =>
      simp only [LMUintTy.width] at hv
      have hlt : Nat.blt v 4294967296 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
      have hBB : validateBlackBoxValue s.memory wBody.localDecls wLayouts defaultCodecFuel
          { kind := .uint .u32, layoutIdx := 2 } (.scalar ⟨v, 4⟩) = .valid := by
        unfold validateBlackBoxValue; dsimp only [scalarModulus]; rw [hlt]; rfl
      have hEnc : encodeRawValueBytes s.memory wBody.localDecls wLayouts defaultCodecFuel
          (.some { kind := .uint .u32, layoutIdx := 2 }) (.scalar ⟨v, 4⟩) =
          .some ((lmLeBytes v 4).map (fun b => AbstractByte.init b none)) := by
        unfold encodeRawValueBytes
        dsimp only [resolveConsistentLayout?, consistentExplicitLayout?, wLayouts,
          get?, List.getElem?_cons_succ, List.getElem?_cons_zero, encodeLeafForScalarLayout,
          encodeScalarBytes, encodeLittleEndianBytes, encodePlainLittleEndianBytes, lmLeBytes, List.map]
        change Option.some [AbstractByte.init (UInt8.ofNat v) none,
          AbstractByte.init (UInt8.ofNat (v / 256)) none,
          AbstractByte.init (UInt8.ofNat (v / 256 / 256)) none,
          AbstractByte.init (UInt8.ofNat (v / 256 / 256 / 256)) none] = _
        simp only [uint8_ofNat_mod]
      unfold encodeRawPtrStoreValue
      dsimp only [simRigidTy, simLayIdx, LMUintTy.width, rawPtrBareScalarStructLayout?]
      rw [hBB, hEnc]; rfl
  have hResEp : resolveLiveMemEndpoint s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ =
      .ok { allocKey := .global ga.allocId, allocSize := length ga.bytes, effOff := off,
            tagWindow := .some (0, length ga.bytes), borrow? := .none, globalAlloc? := .some ga,
            targetDecls := wBody.localDecls, targetLayouts := wLayouts,
            rootTy? := .none, rootSlot? := .none, rootAlign? := .some ga.align.bytes } := by
    unfold resolveLiveMemEndpoint; simp only [hNoBor, hGlob, hPow2, ProvenancePtr.tag]
  have hAddrNat : (st.baseAddr + UInt64.ofNat off).toNat = st.baseAddr.toNat + off := by
    rw [UInt64.toNat_add, vg_u64_toNat_ofNat (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  have hSubAddr : (st.baseAddr + UInt64.ofNat off) - st.baseAddr = UInt64.ofNat off := by
    apply UInt64.toNat_inj.mp
    have hLe : st.baseAddr ≤ st.baseAddr + UInt64.ofNat off := by rw [UInt64.le_iff_toNat_le, hAddrNat]; omega
    rw [UInt64.toNat_sub_of_le _ _ hLe, hAddrNat, vg_u64_toNat_ofNat (by omega)]; omega
  have hNotLtBase : ¬ (st.baseAddr + UInt64.ofNat off < st.baseAddr) := by
    rw [UInt64.lt_iff_toNat_lt, hAddrNat]; omega
  have hDistBeq : (st.allocId == st.tmpId) = false := by
    cases hb : (st.allocId == st.tmpId)
    · rfl
    · exact absurd (eq_of_beq hb) hDistinct
  have hDistBeqRev : (st.tmpId == st.allocId) = false := by
    cases hb : (st.tmpId == st.allocId)
    · rfl
    · exact absurd (eq_of_beq hb).symm hDistinct
  have hResolveSrc : ucResolveOffset st.tmpId st.tmpBaseAddr
      ⟨Miri.ABI.Size.ofBytes st.tmpBaseAddr, some (.concrete st.tmpId BorTag.one)⟩ =
      .ok (Miri.ABI.Size.ofBytes (UInt64.ofNat 0)) := by
    unfold ucResolveOffset; simp [Miri.ABI.Size.ofBytes]
  have hResolveDst : ucResolveOffset st.allocId st.baseAddr
      ⟨Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off), some (.concrete st.allocId BorTag.one)⟩ =
      .ok (Miri.ABI.Size.ofBytes (UInt64.ofNat off)) := by
    unfold ucResolveOffset; simp [Miri.ABI.Size.ofBytes, hNotLtBase, hSubAddr]
  have hMiriCopyEq :
      Intrinsics.copyWith (unalignedCopyHooks annealTargetDataLayout lmIsizeMax64) ()
        (vgPtrOp annealTargetDataLayout .u8 st.tmpId st.tmpBaseAddr)
        (vgPtrOp annealTargetDataLayout .u8 st.allocId (st.baseAddr + UInt64.ofNat off))
        (vgUsizeOp annealTargetDataLayout (UInt64.ofNat u.width)) true st =
      match Allocation.copy st.tmp
          (allocRange (Miri.ABI.Size.ofBytes (UInt64.ofNat 0)) (Miri.ABI.Size.ofBytes (UInt64.ofNat u.width)))
          (Miri.ABI.Size.ofBytes (UInt64.ofNat off)) (Miri.ABI.Size.ofBytes 8) false true st.alloc with
      | .ok () alloc' => .ok () { st with alloc := alloc' }
      | .error e _ => .error (vgAllocErrToStepError e) st := by
    unfold Intrinsics.copyWith
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.liftResult,
      Miri.Interpreter.Intrinsics.ub]
    have hAlSrc := vg_size_isAligned_u8 (Miri.ABI.Size.ofBytes st.tmpBaseAddr)
    have hAlDst := vg_size_isAligned_u8 (Miri.ABI.Size.ofBytes (st.baseAddr + UInt64.ofNat off))
    cases u <;> (
      simp only [vgPtrOp, LMUintTy.ptrLayout, LMUintTy.ptrTyId,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure,
        uc_pointeeType_11, uc_layoutOf_1]
      simp only [unalignedCopyHooks, ucCheckAlign, vgUsizeOp, vgPtrSizedScalarInt,
        LMUintTy.miriLayout, LMUintTy.width, scalarLayoutData,
        translateSizeBytes, show translateAlignBytes 1 = { pow2 := 0 } by decide,
        vg_scalar_fromPointer_toPointer, vgUsizeLayout,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, 
        Except.bind, Except.pure, Except.mapError,
        show Miri.ABI.Size.fromBits Miri.ABI.PointerWidth.w64.bits = Miri.ABI.Size.ofBytes 8 from rfl,
        show ((Miri.ABI.Size.ofBytes 8).bytes == 0) = false from rfl,
        bne_self_eq_false, beq_self_eq_true, Bool.and_self, 
        Miri.Interpreter.Immediate.toScalar, Miri.Memory.Scalar.fromScalarInt,
        Miri.Memory.Scalar.toTargetUsize, Miri.Memory.Scalar.toUInt,
        Miri.Memory.Scalar.toBits, Miri.Memory.Scalar.toScalarInt, Miri.Memory.Scalar.tryToScalarInt,
        Miri.Memory.ScalarInt.toBits, Miri.Memory.ScalarInt.ofUInt64, Miri.Memory.ScalarInt.size,
        show annealTargetDataLayout.pointerWidth = Miri.ABI.PointerWidth.w64 from rfl,
        hAlSrc, hAlDst, hDistBeq, hDistBeqRev, Bool.false_eq_true, ↓reduceIte,
        show IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat 1)) (UInt64.ofNat 1) lmIsizeMax64 =
          some (Miri.ABI.Size.ofBytes (UInt64.ofNat 1)) by decide,
        show IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat 1)) (UInt64.ofNat 4) lmIsizeMax64 =
          some (Miri.ABI.Size.ofBytes (UInt64.ofNat 4)) by decide,
        show ((Miri.ABI.Size.ofBytes (UInt64.ofNat 1)).bytes == 0) = false from rfl,
        show ((Miri.ABI.Size.ofBytes (UInt64.ofNat 4)).bytes == 0) = false from rfl,
        show (BitVec.ofNat 128 (UInt64.ofNat 1).toNat).toNat = 1 by decide,
        show (BitVec.ofNat 128 (UInt64.ofNat 4).toNat).toNat = 4 by decide,
        show ¬ (1 > 18446744073709551615) by decide,
        show ¬ (4 > 18446744073709551615) by decide,
        hResolveSrc, hResolveDst])
  have hWidthPos : 0 < u.width := by cases u <;> decide
  have hEncLen : ((lmLeBytes v u.width).map (fun b => AbstractByte.init b none)).length = u.width := by
    cases u <;> rfl
  have hSpec := vg_copy_cross_spec st.tmp st.alloc true true 0 off u.width
    (by rw [hTmpSz, hTmpLen]) (by rw [hSzA, hLenA]) hTmpProv hProvA hTmpMask hMask
    hWidthPos (by cases u <;> decide) (by omega)
  refine ⟨?cOob, ?cRO, ?cOk⟩
  case cOob =>
    intro hOob
    have hBleF : Nat.ble (Nat.add off u.width) ga.bytes.length = false := by
      cases hb : Nat.ble (Nat.add off u.width) ga.bytes.length
      · rfl
      · have := Nat.le_of_ble_eq_true hb; simp only [Nat.add_eq] at this; omega
    have hWrUb : writeRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩
        ((lmLeBytes v u.width).map (fun b => AbstractByte.init b none)) = .ub := by
      unfold writeRawPtrEndpointBytes endpointAccessCheck
      simp only [hResEp, seq_length_eq, hEncLen, hBleF]
    obtain ⟨e, d', hCopyErr, r', s', hEqE⟩ := hSpec.1 (Or.inr (by rw [hSzA]; exact hOob))
    subst hEqE
    refine ⟨?_, ?_⟩
    · unfold evalRawPtrStoreCall
      simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hEq0, Bool.not_false,
        hEncTrusted, hCheckAl1, hIntStep, hWrUb]
    · rw [hMiriCopyEq, hCopyErr]; rfl
  case cRO =>
    intro hIn hRO
    have hBleT : Nat.ble (Nat.add off u.width) ga.bytes.length = true := Nat.ble_eq.mpr hIn
    have hWin : Nat.ble 0 off = true := rfl
    have hWrUb : writeRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩
        ((lmLeBytes v u.width).map (fun b => AbstractByte.init b none)) = .ub := by
      unfold writeRawPtrEndpointBytes endpointAccessCheck rawPtrEndpointWritable
      simp only [hResEp, seq_length_eq, hEncLen, hBleT, hEq0, hWin, Bool.true_and, hRO]
    obtain ⟨d', hCopyErr⟩ := hSpec.2.1 (by rw [hTmpSz]; omega) (by rw [hSzA]; exact hIn) (hRel.mut_iff.2 hRO)
    refine ⟨?_, ?_⟩
    · unfold evalRawPtrStoreCall
      simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hEq0, Bool.not_false,
        hEncTrusted, hCheckAl1, hIntStep, hWrUb]
    · rw [hMiriCopyEq, hCopyErr]; rfl
  case cOk =>
    intro hIn hMut
    obtain ⟨a', hCopyOk, hSz', hLen', hMut', hProv', hMask', hRaw'⟩ :=
      hSpec.2.2.2 (by rw [hTmpSz]; omega) (by rw [hSzA]; exact hIn) (hRel.mut_iff.1 hMut) rfl (Or.inl rfl)
    rw [hRawArr, hTmpRaw] at hRaw'
    have hTakeEq : ((lmLeBytes v u.width).drop 0).take u.width = lmLeBytes v u.width := by
      rw [List.drop_zero, List.take_of_length_le]; cases u <;> simp [LMUintTy.width, lmLeBytes]
    rw [hTakeEq] at hRaw'
    let newRaw : List UInt8 := raw.take off ++ lmLeBytes v u.width ++ raw.drop (off + u.width)
    let ga' : CapturedAllocation :=
      { allocId := ga.allocId, bytes := newRaw.map some, relocations := [], align := ga.align, mutability := ga.mutability }
    have hNewLen : ga'.bytes.length = ga.bytes.length := by
      have hrl : raw.length = ga.bytes.length := by rw [hBytes, List.length_map]
      have hll : (lmLeBytes v u.width).length = u.width := by cases u <;> rfl
      simp [ga', newRaw, hll]; omega
    have hWrAt : writeAbstractBytesAt (ga.bytes.map optByteToAbstract) off
        ((lmLeBytes v u.width).map (fun b => AbstractByte.init b none)) =
        .some (ga'.bytes.map optByteToAbstract) := by
      have hll : (lmLeBytes v u.width).length = u.width := by cases u <;> rfl
      rw [writeAbstractBytesAt_eq _ _ off (by simp [hEncLen]; exact hIn)]
      congr 1
      simp only [ga', newRaw, hBytes, List.map_append, List.map_take, List.map_drop, List.map_map, List.length_map, hll]
      rfl
    obtain ⟨gs', hUpdGs, hLuGs⟩ := updateGlobalAllocById_some_of_lookup s.memory.globals ga ga' rfl hGlob
    have hBleT : Nat.ble (Nat.add off u.width) ga.bytes.length = true := Nat.ble_eq.mpr hIn
    have hWin : Nat.ble 0 off = true := rfl
    have hCommit : writeRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩
        ((lmLeBytes v u.width).map (fun b => AbstractByte.init b none)) =
        .ok (s.frame.locals, { s.memory with globals := gs' }) := by
      unfold writeRawPtrEndpointBytes endpointAccessCheck rawPtrEndpointWritable
        endpointBorrowsAfterWrite readRootAbstractBytes commitRootAbstractBytes
      simp only [hResEp, seq_length_eq, hEncLen, hBleT, hEq0, hWin, Bool.true_and,
        show layoutPointerBytes wLayouts = 8 from rfl,
        hMut, globalAllocSlice_no_relocs ga hRel0, hWrAt, List.length_map, hNewLen, Nat.beq_refl,
        abstractBytesToGlobalOptBytes_map_opt, buildGlobalRelocsAux_map_opt]
      have hReread : globalAllocSliceToAbstractBytes ga' 0 ga.bytes.length 8 =
          .some (ga'.bytes.map optByteToAbstract) := by
        rw [← hNewLen]; exact globalAllocSlice_no_relocs ga' rfl
      have hGa'Mut : (⟨ga.allocId, ga'.bytes, [], ga.align, .mut⟩ : CapturedAllocation) = ga' := by
        dsimp only [ga']; rw [hMut]
      rw [hGa'Mut, hReread]; dsimp only; rw [abstractBytesEq_refl_opt]; dsimp only; rw [hUpdGs]
    obtain ⟨slot, hGetSlot, hSlotNe⟩ := hDestSlot
    obtain ⟨hSetLoc, _⟩ := seq_set?_of_get?_some s.frame.locals destLoc slot (.init .unit) hGetSlot
    have hValTy : validateValueForTy? wLayouts
        (placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] }) .unit = true := by
      rw [hDestTy]
    let s' : MachineState := {
      frame := ⟨targetBb, 0, s.frame.locals.set destLoc (.init .unit)⟩,
      memory := { s.memory with
        globals := gs',
        borrows := invalidateConflictingBorrows s.memory.borrows destLoc .none (length s.memory.callStack) } }
    have hWrRet : writeRawPtrIntrinsicReturn { s with memory := { s.memory with globals := gs' } }
        wBody.localDecls wLayouts s.frame.locals
        { local_ := destLoc, projection := [] } (.some targetBb) .unit = MirStepNode.step s' := by
      have hDeclsCons : ∃ d ds_, wBody.localDecls = d :: ds_ := ⟨_, _, rfl⟩
      rcases hDeclsCons with ⟨d, dsDecls, hDeclsEq⟩
      unfold writeRawPtrIntrinsicReturn writeIntrinsicReturnWithProtectors writeReturnDestination
      rw [hValTy, hDeclsEq]
      cases hSlot : slot with
      | dead => exact absurd hSlot hSlotNe
      | uninit => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
      | init _ => rw [hSlot] at hGetSlot; simp only [hGetSlot, hNoProt, hSetLoc]; rfl
    let st' : UnalignedCopyState := { st with alloc := a' }
    have hRel' : RelGlobalAlloc ga' st'.baseAddr st'.allocId st'.alloc :=
      RelGlobalAlloc.of_raw_init rfl hPow2 (by simp [st', ga', hMut, hMut']) rfl
        (by rw [hSz', hSzA, hNewLen]) (by rw [hLen', hLenA, hNewLen]) (by rw [hNewLen]; exact h64)
        hBaseNz (by rw [hNewLen]; exact hBaseFit) hProv' (by rw [hSz']; exact hMask') hRaw' hAidEq
    refine ⟨s', ga', st', ?_, hLuGs, rfl, by rw [hMiriCopyEq, hCopyOk], hRel'⟩
    unfold evalRawPtrStoreCall
    simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hEq0, Bool.not_false,
      hEncTrusted, hCheckAl1, hIntStep, hCommit, hWrRet]

/-- Explicit per-node relation linking a Trusted `V08` `BorrowEntry` + `activeProtectors` to
an unmodified vendored `Miri.TreeBorrows.Tree.LocationState` + `isProtected : Bool`. -/
def RelBorrowNode (b : BorrowEntry) (activeProtectors : List Nat)
    (loc : Miri.TreeBorrows.Tree.LocationState) (isProt : Bool) : Prop :=
  loc.permission = annealPermToMiri (v08PermToV06 b.perm) ∧
  loc.accessed = true ∧
  isProt = isBorrowProtected activeProtectors b

private theorem hasProtectedTreeWriteConflict_of_mem_frozen
    (allBorrows bs : List BorrowEntry) (activeProtectors : List Nat)
    (targetLocal : Local) (writerTag : Option Nat)
    (writeProj : List ProjectionElem) (writeRangeOff writeRangeLen targetFrameDepth : Nat)
    (bProt : BorrowEntry)
    (hMem : bProt ∈ bs)
    (hDepth : bProt.targetFrameDepth = targetFrameDepth)
    (hLoc : bProt.targetLocal = targetLocal)
    (hOv : borrowEntryOverlapsWrite bProt writeProj writeRangeOff writeRangeLen = true)
    (hProt : isBorrowProtected activeProtectors bProt = true)
    (hPerm : bProt.perm = .frozen) :
    hasProtectedTreeWriteConflict allBorrows bs activeProtectors targetLocal writerTag
      writeProj writeRangeOff writeRangeLen targetFrameDepth = true := by
  induction bs with
  | nil => cases hMem
  | cons hd tl ih =>
    unfold hasProtectedTreeWriteConflict
    rcases List.mem_cons.mp hMem with rfl | hTl
    · have hConf : borrowEntryWriteConflicts bProt (resolveTreeBorrowWriterTag allBorrows bProt writerTag) = true := by
        unfold borrowEntryWriteConflicts treeBorrowWriterRelatedness
        cases resolveTreeBorrowWriterTag allBorrows bProt writerTag with
        | none => simp [hPerm, treeBorrowNodeAccess, treeBorrowPermTransition, treeBorrowTransitionIsUB]
        | some w =>
          cases hBeq : Nat.beq bProt.tag w <;>
            simp [hBeq, hPerm, treeBorrowNodeAccess, treeBorrowPermTransition, treeBorrowTransitionIsUB]
      simp only [hDepth, hLoc, Nat.beq_refl, hOv, hProt, hConf, Bool.and_self]
    · have hTl' := ih hTl
      dsimp only
      split
      · rfl
      · exact hTl'

/-- Universal `RelBorrowNode`-linked 5-arm Tree Borrows access correspondence (`Trusted V08`
`readRawPtrEndpointBytes` / `writeRawPtrEndpointBytes` ↔ unmodified vendored
`Miri.TreeBorrows.Tree.LocationState.performAccess` via `TreeBorrowsRel.nodeAccess_locationState_simulation`):
1. Disabled local read (UB): `readRawPtrEndpointBytes = .ub` ∧ Miri `performAccess .Read .LocalAccess = .Error`;
2. Frozen local write (UB): `writeRawPtrEndpointBytes = .ub` ∧ Miri `performAccess .Write .LocalAccess = .Error`;
3. Protected-frozen foreign sibling write (UB): given writer `b` (`RelBorrowNode b ... locB isProtB`, `.unique`)
   and distinct sibling `bProt` (`bProt.tag ≠ tag`, `treeBorrowWriterRelatedness ... = .foreignAccess`, `.frozen`,
   `RelBorrowNode bProt ... locProt true`), Trusted `writeRawPtrEndpointBytes = .ub`, Miri's writer node
   `locB` succeeds locally, AND Miri's protected sibling `locProt` faults at
   `annealRelatednessToMiri (treeBorrowWriterRelatedness ...)` (`= .ForeignAccess`);
4. Frozen local read (SUCCESS): Trusted `readRawPtrEndpointBytes = .ok (borrows', slice)` with
   post-state `lookupBorrow borrows' tag = .some b'` ∧ Miri `performAccess loc .Read .LocalAccess isProt = .Success loc' tr`
   preserving `RelBorrowNode b' s.memory.activeProtectors loc' isProt`;
5. Unique local write in a single-borrow unprotected table (SUCCESS): Trusted `writeRawPtrEndpointBytes = .ok (locals', mem')`
   with post-state `lookupBorrow mem'.borrows tag = .some b'` ∧ Miri `performAccess loc .Write .LocalAccess isProt = .Success loc' tr`
   preserving `RelBorrowNode b' mem'.activeProtectors loc' isProt`! -/
private theorem resolveLiveMemEndpoint_borrow_lookup
    (s : MachineState) (locals : List LocalSlot) (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (tag off : Nat) (ep : ResolvedMemEndpoint) (b : BorrowEntry)
    (hRes : resolveLiveMemEndpoint s locals bodyLocalDecls bodyLayouts ⟨tag, off⟩ = .ok ep)
    (hBor : ep.borrow? = .some (tag, b)) :
    lookupBorrow s.memory.borrows tag = .some b ∧ b.tag = tag := by
  have hLuTag : ∀ bs, lookupBorrow bs tag = .some b → b.tag = tag := by
    intro bs
    induction bs with
    | nil => intro h; cases h
    | cons e rest ih =>
      unfold lookupBorrow
      cases hEq : Nat.beq e.tag tag with
      | true =>
        intro h; injection h with hE; subst hE
        exact Nat.eq_of_beq_eq_true hEq
      | false => exact ih
  unfold resolveLiveMemEndpoint at hRes
  simp only [ProvenancePtr.tag] at hRes
  cases hLu : lookupBorrow s.memory.borrows tag with
  | none =>
    rw [hLu] at hRes; dsimp only at hRes
    cases hG : lookupGlobalAlloc s.memory.globals tag with
    | none => rw [hG] at hRes; cases hRes
    | some gAlloc =>
      rw [hG] at hRes; dsimp only at hRes
      injection hRes with hEp; subst hEp; cases hBor
  | some entry =>
    rw [hLu] at hRes; dsimp only at hRes
    cases hDead : entry.allocDead with
    | true => rw [hDead] at hRes; cases hRes
    | false =>
      rw [hDead] at hRes; dsimp only at hRes
      cases hSlot : readFrameLocalSlot locals s.memory.callStack s.memory.callerLocals entry.targetFrameDepth entry.targetLocal with
      | none => rw [hSlot] at hRes; cases hRes
      | some slot =>
        rw [hSlot] at hRes
        cases slot with
        | dead => cases hRes
        | _ =>
          dsimp only at hRes
          cases hOff : borrowPlaceByteOffset? locals s.memory.callerLocals bodyLocalDecls bodyLayouts entry s.memory.callStack with
          | none => rw [hOff] at hRes; cases hRes
          | some placeOff =>
            rw [hOff] at hRes; dsimp only at hRes
            split at hRes
            · cases hRes
            · injection hRes with hEp; subst hEp
              change some (tag, entry) = some (tag, b) at hBor
              injection hBor with hPair
              have hEB : entry = b := congrArg Prod.snd hPair
              subst hEB
              exact ⟨rfl, hLuTag _ hLu⟩

private theorem lookupBorrow_freezeTreeBorrowsOnReadAtProj_frozen
    (allBorrows borrows : List BorrowEntry) (targetLocal : Local) (readerTag : Option Nat)
    (readProj : List ProjectionElem) (readRangeOff readRangeLen : Nat) (activeProtectors : List Nat)
    (targetFrameDepth tag : Nat) (b : BorrowEntry)
    (hLu : lookupBorrow borrows tag = .some b) (hPerm : b.perm = .frozen) :
    lookupBorrow (freezeTreeBorrowsOnReadAtProj allBorrows borrows targetLocal readerTag
      readProj readRangeOff readRangeLen activeProtectors targetFrameDepth) tag = .some b := by
  have hTagEq : ∀ e : BorrowEntry,
      (updateBorrowPermOnReadAtProj allBorrows e targetLocal readerTag readProj readRangeOff readRangeLen
        activeProtectors targetFrameDepth).tag = e.tag := by
    intro e
    unfold updateBorrowPermOnReadAtProj
    split
    · rfl
    · split
      · rfl
      · dsimp only; split
        · rfl
        · exact (applyTreeBorrowTransition_fields e _).1
  have hFrozenEq : updateBorrowPermOnReadAtProj allBorrows b targetLocal readerTag readProj
      readRangeOff readRangeLen activeProtectors targetFrameDepth = b := by
    unfold updateBorrowPermOnReadAtProj
    split
    · rfl
    · split
      · rfl
      · dsimp only; split
        · rfl
        · cases b; dsimp only at hPerm; subst hPerm
          cases isBorrowProtected activeProtectors _ <;> rfl
  induction borrows with
  | nil => cases hLu
  | cons e rest ih =>
    unfold freezeTreeBorrowsOnReadAtProj lookupBorrow
    unfold lookupBorrow at hLu
    rw [hTagEq e]
    cases hEq : Nat.beq e.tag tag with
    | true =>
      simp only [hEq] at hLu
      injection hLu with hEB; subst hEB
      rw [hFrozenEq]
    | false =>
      simp only [hEq] at hLu
      exact ih hLu

private theorem commitRootAbstractBytes_preserves_borrows_and_protectors
    (mem : Memory) (locals : List LocalSlot) (ep : ResolvedMemEndpoint) (bs : List AbstractByte)
    (locals' : List LocalSlot) (mem' : Memory)
    (hC : commitRootAbstractBytes mem locals ep bs = .ok (locals', mem')) :
    mem'.borrows = mem.borrows ∧ mem'.activeProtectors = mem.activeProtectors := by
  unfold commitRootAbstractBytes at hC
  split at hC
  · cases hC
  · split at hC
    · split at hC
      · cases hC
      · dsimp only at hC
        split at hC
        · cases hC
        · split at hC
          · cases hC
          · split at hC
            · injection hC with hPair
              have hM : mem' = { mem with globals := _ } := (congrArg Prod.snd hPair).symm
              rw [hM]; exact ⟨rfl, rfl⟩
            · cases hC
    · split at hC
      · cases hC
      · split at hC
        · split at hC
          · injection hC with hPair
            have hM : mem' = { mem with callStack := _, callerLocals := _ } := (congrArg Prod.snd hPair).symm
            rw [hM]; exact ⟨rfl, rfl⟩
          · cases hC
        · split at hC
          · cases hC
          · split at hC
            · cases hC
            · split at hC
              · cases hC
              · split at hC
                · injection hC with hPair
                  have hM : mem' = { mem with callStack := _, callerLocals := _ } := (congrArg Prod.snd hPair).symm
                  rw [hM]; exact ⟨rfl, rfl⟩
                · cases hC

theorem rawPtr_tb_access_ub_correspondence
    (s : MachineState) (locals : List LocalSlot)
    (bodyLocalDecls : List LocalDecl) (bodyLayouts : LayoutTable)
    (tag off : Nat) (ep : ResolvedMemEndpoint) (b : BorrowEntry)
    (hRes : resolveLiveMemEndpoint s locals bodyLocalDecls bodyLayouts ⟨tag, off⟩ = .ok ep)
    (hBor : ep.borrow? = .some (tag, b)) :
    (∀ (len : Nat) (loc : Miri.TreeBorrows.Tree.LocationState) (isProt : Bool),
      endpointAccessCheck ep len = .ok () →
      RelBorrowNode b s.memory.activeProtectors loc isProt →
      b.perm = .disabled →
      readRawPtrEndpointBytes s locals bodyLocalDecls bodyLayouts ⟨tag, off⟩ len = .ub ∧
      ∃ st' err, Miri.TreeBorrows.Tree.LocationState.performAccess loc .Read .LocalAccess isProt = .Error st' err) ∧
    (∀ (newBytes : List AbstractByte) (loc : Miri.TreeBorrows.Tree.LocationState) (isProt : Bool),
      endpointAccessCheck ep (length newBytes) = .ok () →
      rawPtrEndpointWritable ep = true →
      RelBorrowNode b s.memory.activeProtectors loc isProt →
      b.perm = .frozen →
      writeRawPtrEndpointBytes s locals bodyLocalDecls bodyLayouts ⟨tag, off⟩ newBytes = .ub ∧
      ∃ st' err, Miri.TreeBorrows.Tree.LocationState.performAccess loc .Write .LocalAccess isProt = .Error st' err) ∧
    (∀ (newBytes : List AbstractByte) (b1 b2 : BorrowEntry) (rest : List BorrowEntry)
       (locB : Miri.TreeBorrows.Tree.LocationState) (isProtB : Bool)
       (bProt : BorrowEntry) (locProt : Miri.TreeBorrows.Tree.LocationState),
      endpointAccessCheck ep (length newBytes) = .ok () →
      rawPtrEndpointWritable ep = true →
      s.memory.borrows = b1 :: b2 :: rest →
      s.memory.activeProtectors ≠ [] →
      b.perm = .unique →
      RelBorrowNode b s.memory.activeProtectors locB isProtB →
      bProt ∈ s.memory.borrows →
      treeBorrowWriterRelatedness bProt
        (resolveTreeBorrowWriterTag s.memory.borrows bProt (.some tag)) = .foreignAccess →
      bProt.perm = .frozen →
      RelBorrowNode bProt s.memory.activeProtectors locProt true →
      bProt.targetFrameDepth = b.targetFrameDepth →
      bProt.targetLocal = b.targetLocal →
      borrowEntryOverlapsWrite bProt
        (normalizeAccessBorrowProj ep.targetDecls ep.targetLayouts b.targetLocal b.targetProjection)
        ep.effOff (length newBytes) = true →
      writeRawPtrEndpointBytes s locals bodyLocalDecls bodyLayouts ⟨tag, off⟩ newBytes = .ub ∧
      (∃ trB, Miri.TreeBorrows.Tree.LocationState.performAccess locB .Write .LocalAccess isProtB =
        .Success locB trB) ∧
      ∃ st' err, Miri.TreeBorrows.Tree.LocationState.performAccess locProt .Write
        (annealRelatednessToMiri (v08RelToV06 (treeBorrowWriterRelatedness bProt
          (resolveTreeBorrowWriterTag s.memory.borrows bProt (.some tag))))) true = .Error st' err) ∧
    (∀ (len : Nat) (loc : Miri.TreeBorrows.Tree.LocationState) (isProt : Bool)
       (rootBytes slice : List AbstractByte),
      endpointAccessCheck ep len = .ok () →
      RelBorrowNode b s.memory.activeProtectors loc isProt →
      b.perm = .frozen →
      hasTreeReadUB s.memory.borrows s.memory.borrows s.memory.activeProtectors
        b.targetLocal (.some tag)
        (normalizeAccessBorrowProj ep.targetDecls ep.targetLayouts b.targetLocal b.targetProjection)
        ep.effOff len b.targetFrameDepth = false →
      readRootAbstractBytes s.memory ep = .some rootBytes →
      sliceAbstractBytes rootBytes ep.effOff len = .some slice →
      ∃ borrows' b' loc' tr,
        readRawPtrEndpointBytes s locals bodyLocalDecls bodyLayouts ⟨tag, off⟩ len = .ok (borrows', slice) ∧
        lookupBorrow borrows' tag = .some b' ∧
        Miri.TreeBorrows.Tree.LocationState.performAccess loc .Read .LocalAccess isProt = .Success loc' tr ∧
        RelBorrowNode b' s.memory.activeProtectors loc' isProt) ∧
    (∀ (newBytes : List AbstractByte) (loc : Miri.TreeBorrows.Tree.LocationState) (isProt : Bool)
       (rootBytes writtenBytes : List AbstractByte) (locals' : List LocalSlot) (mem' : Memory),
      endpointAccessCheck ep (length newBytes) = .ok () →
      rawPtrEndpointWritable ep = true →
      RelBorrowNode b s.memory.activeProtectors loc isProt →
      b.perm = .unique →
      s.memory.borrows = [b] →
      s.memory.activeProtectors = [] →
      let borrows₁ := invalidateConflictingBorrowsAtProj [b] b.targetLocal (.some tag)
        (normalizeAccessBorrowProj ep.targetDecls ep.targetLayouts b.targetLocal b.targetProjection)
        ep.effOff (length newBytes) b.targetFrameDepth
      readRootAbstractBytes { s.memory with borrows := borrows₁ } ep = .some rootBytes →
      writeAbstractBytesAt rootBytes ep.effOff newBytes = .some writtenBytes →
      commitRootAbstractBytes { s.memory with borrows := borrows₁ } locals ep writtenBytes =
        .ok (locals', mem') →
      writeRawPtrEndpointBytes s locals bodyLocalDecls bodyLayouts ⟨tag, off⟩ newBytes =
        .ok (locals', mem') ∧
      ∃ b' loc' tr,
        lookupBorrow mem'.borrows tag = .some b' ∧
        Miri.TreeBorrows.Tree.LocationState.performAccess loc .Write .LocalAccess isProt = .Success loc' tr ∧
        RelBorrowNode b' mem'.activeProtectors loc' isProt) := by
  obtain ⟨hLuPre, hTagEq⟩ := resolveLiveMemEndpoint_borrow_lookup s locals bodyLocalDecls bodyLayouts tag off ep b hRes hBor
  refine ⟨?cDis, ?cFrz, ?cProt, ?cFrzRdOk, ?cUniqWrOk⟩
  · intro len loc isProt hChk hRelB hPerm
    rcases loc with ⟨p, acc, sifa⟩
    obtain ⟨hP, hAcc, _⟩ := hRelB
    dsimp only at hP hAcc; subst hAcc; rw [hPerm] at hP; subst hP
    refine ⟨?_, nodeAccess_locationState_simulation .read .localAccess .disabled isProt sifa (fun h => by cases h)⟩
    unfold readRawPtrEndpointBytes endpointBorrowsAfterRead borrowsAfterReadAccess
    simp only [hRes, hChk, hBor, hPerm]
  · intro newBytes loc isProt hChk hWr hRelB hPerm
    rcases loc with ⟨p, acc, sifa⟩
    obtain ⟨hP, hAcc, _⟩ := hRelB
    dsimp only at hP hAcc; subst hAcc; rw [hPerm] at hP; subst hP
    refine ⟨?_, nodeAccess_locationState_simulation .write .localAccess .frozen isProt sifa (fun h => by cases h)⟩
    unfold writeRawPtrEndpointBytes endpointBorrowsAfterWrite borrowsAfterWriteAccess
    simp only [hRes, hChk, hWr, hBor, hPerm]
  · intro newBytes b1 b2 rest locB isProtB bProt locProt hChk hWr hBsEq hApNe hPermB hRelB hMem hRelKind hPerm hRelP hDepth hLoc hOv
    rcases locB with ⟨pB, accB, sifaB⟩
    obtain ⟨hPB, hAccB, _⟩ := hRelB
    dsimp only at hPB hAccB; subst hAccB; rw [hPermB] at hPB; subst hPB
    rcases locProt with ⟨p, acc, sifa⟩
    obtain ⟨hP, hAcc, hProtEq⟩ := hRelP
    dsimp only at hP hAcc; subst hAcc; rw [hPerm] at hP; subst hP
    have hProtTrue : isBorrowProtected s.memory.activeProtectors bProt = true := hProtEq.symm
    have hMiriB := nodeAccess_locationState_simulation .write .localAccess .unique isProtB sifaB (fun h => by cases h)
    have hMiriP := nodeAccess_locationState_simulation .write .foreignAccess .frozen true sifa (fun _ h => by cases h)
    refine ⟨?_, hMiriB, by rw [hRelKind]; exact hMiriP⟩
    have hConf : hasProtectedTreeWriteConflict s.memory.borrows s.memory.borrows
        s.memory.activeProtectors b.targetLocal (.some tag)
        (normalizeAccessBorrowProj ep.targetDecls ep.targetLayouts b.targetLocal b.targetProjection)
        ep.effOff (length newBytes) b.targetFrameDepth = true :=
      hasProtectedTreeWriteConflict_of_mem_frozen s.memory.borrows s.memory.borrows
        s.memory.activeProtectors b.targetLocal (.some tag)
        (normalizeAccessBorrowProj ep.targetDecls ep.targetLayouts b.targetLocal b.targetProjection)
        ep.effOff (length newBytes) b.targetFrameDepth bProt hMem hDepth hLoc hOv hProtTrue hPerm
    have hBorNone : endpointBorrowsAfterWrite s.memory ep (length newBytes) = .none := by
      unfold endpointBorrowsAfterWrite borrowsAfterWriteAccess
      rw [hBor]
      dsimp only
      split
      · rfl
      · split
        · rfl
        · cases hAp : s.memory.activeProtectors with
          | nil => exact absurd hAp hApNe
          | cons apHead apTail =>
            rw [hBsEq] at hConf ⊢
            rw [hAp] at hConf
            simp only [hConf]
    unfold writeRawPtrEndpointBytes
    simp only [hRes, hChk, hWr, hBorNone]
  · intro len loc isProt rootBytes slice hChk hRelB hPerm hNoUb hRoot hSlice
    rcases loc with ⟨p, acc, sifa⟩
    obtain ⟨hP, hAcc, hProtEq⟩ := hRelB
    dsimp only at hP hAcc; subst hAcc; rw [hPerm] at hP; subst hP
    obtain ⟨tr, hMiri⟩ := nodeAccess_locationState_simulation .read .localAccess .frozen isProt sifa (fun h => by cases h)
    have hLuPost := lookupBorrow_freezeTreeBorrowsOnReadAtProj_frozen s.memory.borrows s.memory.borrows
      b.targetLocal (.some tag)
      (normalizeAccessBorrowProj ep.targetDecls ep.targetLayouts b.targetLocal b.targetProjection)
      ep.effOff len s.memory.activeProtectors b.targetFrameDepth tag b hLuPre hPerm
    refine ⟨_, b, ⟨.Frozen, true, sifa⟩, tr, ?_, hLuPost, hMiri, ⟨by rw [hPerm]; rfl, rfl, hProtEq⟩⟩
    unfold readRawPtrEndpointBytes endpointBorrowsAfterRead borrowsAfterReadAccess
    simp only [hRes, hChk, hBor, hPerm, hNoUb, hRoot, hSlice]
  · intro newBytes loc isProt rootBytes writtenBytes locals' mem' hChk hWr hRelB hPerm hBs1 hAp0 borrows₁ hRoot hWrAt hCommit
    rcases loc with ⟨p, acc, sifa⟩
    obtain ⟨hP, hAcc, hProtEq⟩ := hRelB
    dsimp only at hP hAcc; subst hAcc; rw [hPerm] at hP; subst hP
    obtain ⟨tr, hMiri⟩ := nodeAccess_locationState_simulation .write .localAccess .unique isProt sifa (fun h => by cases h)
    have hBorOk : endpointBorrowsAfterWrite s.memory ep (length newBytes) = .some borrows₁ := by
      unfold endpointBorrowsAfterWrite borrowsAfterWriteAccess
      simp only [hBor, hPerm, hBs1, hAp0]
      rfl
    have hUpdB : updateBorrowPermAtProj b b.targetLocal (.some tag)
        (normalizeAccessBorrowProj ep.targetDecls ep.targetLayouts b.targetLocal b.targetProjection)
        ep.effOff (length newBytes) b.targetFrameDepth = b := by
      unfold updateBorrowPermAtProj
      split
      · rfl
      · have hRelLoc : treeBorrowWriterRelatedness b (.some tag) = .localAccess := by
          unfold treeBorrowWriterRelatedness
          simp only [hTagEq, Nat.beq_refl]
        rw [hRelLoc]
        cases b; dsimp only at hPerm; subst hPerm; rfl
    have hBor1Eq : borrows₁ = [b] := by
      dsimp only [borrows₁]
      unfold invalidateConflictingBorrowsAtProj
      rw [hUpdB]; rfl
    obtain ⟨hMemB, hMemP⟩ := commitRootAbstractBytes_preserves_borrows_and_protectors
      { s.memory with borrows := borrows₁ } locals ep writtenBytes locals' mem' hCommit
    have hLuPost : lookupBorrow mem'.borrows tag = .some b := by
      rw [hMemB, hBor1Eq]
      unfold lookupBorrow
      simp only [hTagEq, Nat.beq_refl]
    refine ⟨?_, b, ⟨.Unique, true, sifa⟩, tr, hLuPost, hMiri, ⟨by rw [hPerm]; rfl, rfl, by rw [hMemP]; exact hProtEq⟩⟩
    unfold writeRawPtrEndpointBytes
    simp only [hRes, hChk, hWr, hBorOk, hRoot, hWrAt, hCommit]

/-! ### 2.3 End-to-End `RelGlobalAlloc`-Linked 2-Way Witnesses (`Trusted V08 evalTerminator` ↔ Unmodified `Miri`) -/

private def wAid100 : Miri.Memory.AllocId := ⟨100, by decide⟩
private def wAid101 : Miri.Memory.AllocId := ⟨101, by decide⟩
private def wAid102 : Miri.Memory.AllocId := ⟨102, by decide⟩
private def wAid109 : Miri.Memory.AllocId := ⟨109, by decide⟩

private def wGa100 : CapturedAllocation :=
  { allocId := 100, bytes := [some 0, some 0, some 0, some 0], relocations := [], align := ⟨4⟩, mutability := .mut }
private def wGa101 : CapturedAllocation :=
  { allocId := 101, bytes := [some 1, some 0, some 0, some 0], relocations := [], align := ⟨4⟩, mutability := .not }
private def wGa102 : CapturedAllocation :=
  { allocId := 102, bytes := [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8],
    relocations := [], align := ⟨4⟩, mutability := .mut }
private def wGa109 : CapturedAllocation :=
  { allocId := 109, bytes := [some 0x42, none, none, none], relocations := [], align := ⟨4⟩, mutability := .mut }

private theorem rel_wGa100 :
    ∃ a0 : Allocation AnnealProv Unit,
      Allocation.fromBytes #[0, 0, 0, 0] lmAlign4 .Mut = .ok a0 ∧
      a0.initializationMask = InitMask.new a0.byteSize true ∧
      RelGlobalAlloc wGa100 0x1000 wAid100 a0 := by
  refine ⟨?a0, ?h0, ?hm, ?hrel⟩
  case h0 => rfl
  case hm => rfl
  case hrel =>
    exact RelGlobalAlloc.of_raw_init (raw := [0, 0, 0, 0]) rfl rfl (by simp [wGa100]) rfl
      rfl rfl (by decide) (by decide) (by decide) rfl rfl rfl rfl

private theorem rel_wGa101 :
    ∃ aRO : Allocation AnnealProv Unit,
      Allocation.fromBytes #[1, 0, 0, 0] lmAlign4 .Not = .ok aRO ∧
      aRO.initializationMask = InitMask.new aRO.byteSize true ∧
      RelGlobalAlloc wGa101 0x1000 wAid101 aRO := by
  refine ⟨?a0, ?h0, ?hm, ?hrel⟩
  case h0 => rfl
  case hm => rfl
  case hrel =>
    exact RelGlobalAlloc.of_raw_init (raw := [1, 0, 0, 0]) rfl rfl (by simp [wGa101]) rfl
      rfl rfl (by decide) (by decide) (by decide) rfl rfl rfl rfl

private theorem rel_wGa102 :
    ∃ a0 : Allocation AnnealProv Unit,
      Allocation.fromBytes #[1, 2, 3, 4, 5, 6, 7, 8] lmAlign4 .Mut = .ok a0 ∧
      a0.initializationMask = InitMask.new a0.byteSize true ∧
      RelGlobalAlloc wGa102 0x1000 wAid102 a0 := by
  refine ⟨?a0, ?h0, ?hm, ?hrel⟩
  case h0 => rfl
  case hm => rfl
  case hrel =>
    exact RelGlobalAlloc.of_raw_init (raw := [1, 2, 3, 4, 5, 6, 7, 8]) rfl rfl (by simp [wGa102]) rfl
      rfl rfl (by decide) (by decide) (by decide) rfl rfl rfl rfl

theorem w_unaligned_load_store_u32 :
    let hUc := unalignedCopyHooks annealTargetDataLayout lmIsizeMax64
    let tmpId : Miri.Memory.AllocId := ⟨200, by decide⟩
    let aid120 : Miri.Memory.AllocId := ⟨120, by decide⟩
    let gA1 : CapturedAllocation :=
      { allocId := 120, bytes := [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8],
        relocations := [], align := ⟨1⟩, mutability := .mut }
    let sA1 : MachineState := { wState with memory := { wState.memory with globals := wState.memory.globals ++ [gA1] } }
    ∃ (a0 tmpSt tmpLd aA1 : Allocation AnnealProv Unit)
      (s1 s2 s1v s2v sA1' : MachineState) (ga1 : CapturedAllocation)
      (st1 st2 stA1 : UnalignedCopyState) (msc mscA1 : Miri.Memory.ScalarInt),
      Allocation.fromBytes #[1, 2, 3, 4, 5, 6, 7, 8] lmAlign4 .Mut = .ok a0 ∧
      Allocation.fromBytes #[0x44, 0x33, 0x22, 0x11] lmAlign1 .Mut = .ok tmpSt ∧
      Allocation.fromBytes #[0, 0, 0, 0] lmAlign1 .Mut = .ok tmpLd ∧
      Allocation.fromBytes #[1, 2, 3, 4, 5, 6, 7, 8] lmAlign1 .Mut = .ok aA1 ∧
      lookupGlobalAlloc wState.memory.globals 102 = .some wGa102 ∧
      RelGlobalAlloc wGa102 0x1000 wAid102 a0 ∧
      RelGlobalAlloc gA1 0x1001 aid120 aA1 ∧
      evalTerminator wState
        (callTerm "core::ptr::write_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      lookupGlobalAlloc s1.memory.globals 102 = .some ga1 ∧
      Intrinsics.copyWith hUc ()
        (vgPtrOp annealTargetDataLayout .u8 tmpId 0x2000)
        (vgPtrOp annealTargetDataLayout .u8 wAid102 (0x1000 + UInt64.ofNat 1))
        (vgUsizeOp annealTargetDataLayout 4) true ⟨a0, wAid102, 0x1000, tmpSt, tmpId, 0x2000⟩ = .ok () st1 ∧
      RelGlobalAlloc ga1 st1.baseAddr st1.allocId st1.alloc ∧
      evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x11223344, 4⟩)) ∧
      Intrinsics.copyWith hUc ()
        (vgPtrOp annealTargetDataLayout .u8 wAid102 (0x1000 + UInt64.ofNat 1))
        (vgPtrOp annealTargetDataLayout .u8 tmpId 0x2000)
        (vgUsizeOp annealTargetDataLayout 4) true ⟨st1.alloc, wAid102, 0x1000, tmpLd, tmpId, 0x2000⟩ = .ok () st2 ∧
      st2.tmp.readScalar annealTargetDataLayout (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 4)) false =
        .ok (Scalar.fromScalarInt msc) ∧
      LMUintScalarRel 0x11223344 4 msc ∧
      evalTerminator wState
        (callTerm "core::intrinsics::unaligned_volatile_store" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1v ∧
      evalTerminator s1v
        (callTerm "core::intrinsics::unaligned_volatile_load" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2v ∧
      get? s2v.frame.locals 0 = .some (.init (.scalar ⟨0x11223344, 4⟩)) ∧
      -- Align-1 global at odd base 0x1001, odd offset 1 via sim_unaligned_load_copyWith!
      evalTerminator sA1
        (callTerm "core::ptr::read_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨120, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step sA1' ∧
      get? sA1'.frame.locals 0 = .some (.init (.scalar ⟨0x05040302, 4⟩)) ∧
      Intrinsics.copyWith hUc ()
        (vgPtrOp annealTargetDataLayout .u8 aid120 (0x1001 + UInt64.ofNat 1))
        (vgPtrOp annealTargetDataLayout .u8 tmpId 0x2000)
        (vgUsizeOp annealTargetDataLayout 4) true ⟨aA1, aid120, 0x1001, tmpLd, tmpId, 0x2000⟩ = .ok () stA1 ∧
      stA1.tmp.readScalar annealTargetDataLayout (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 4)) false =
        .ok (Scalar.fromScalarInt mscA1) ∧
      LMUintScalarRel 0x05040302 4 mscA1 := by
  dsimp only
  let tmpId : Miri.Memory.AllocId := ⟨200, by decide⟩
  let aid120 : Miri.Memory.AllocId := ⟨120, by decide⟩
  let gA1 : CapturedAllocation :=
    { allocId := 120, bytes := [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8],
      relocations := [], align := ⟨1⟩, mutability := .mut }
  let sA1 : MachineState := { wState with memory := { wState.memory with globals := wState.memory.globals ++ [gA1] } }
  obtain ⟨a0, hFrom, hMask0, hRel0⟩ := rel_wGa102
  have hTmpStC : ∃ tmpSt : Allocation AnnealProv Unit,
      Allocation.fromBytes #[0x44, 0x33, 0x22, 0x11] lmAlign1 .Mut = .ok tmpSt ∧
      tmpSt.byteSize.bytes.toNat = 4 ∧ tmpSt.len = 4 ∧ tmpSt.provenanceMap = ProvenanceMap.new ∧
      tmpSt.initializationMask = InitMask.new tmpSt.byteSize true ∧
      (vgAllocRaw tmpSt).toList = lmLeBytes 0x11223344 4 :=
    ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨tmpSt, hTmpSt, hTmpStSz, hTmpStLen, hTmpStProv, hTmpStMask, hTmpStRaw⟩ := hTmpStC
  have hTmpLdC : ∃ tmpLd : Allocation AnnealProv Unit,
      Allocation.fromBytes #[0, 0, 0, 0] lmAlign1 .Mut = .ok tmpLd ∧
      tmpLd.byteSize.bytes.toNat = 4 ∧ tmpLd.len = 4 ∧ tmpLd.mutability = .Mut ∧
      tmpLd.provenanceMap = ProvenanceMap.new ∧
      tmpLd.initializationMask = InitMask.new tmpLd.byteSize true :=
    ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨tmpLd, hTmpLd, hTmpLdSz, hTmpLdLen, hTmpLdMut, hTmpLdProv, hTmpLdMask⟩ := hTmpLdC
  have hA1C : ∃ aA1 : Allocation AnnealProv Unit,
      Allocation.fromBytes #[1, 2, 3, 4, 5, 6, 7, 8] lmAlign1 .Mut = .ok aA1 ∧
      aA1.initializationMask = InitMask.new aA1.byteSize true ∧
      RelGlobalAlloc gA1 0x1001 aid120 aA1 :=
    ⟨_, rfl, rfl,
      RelGlobalAlloc.of_raw_init (raw := [1, 2, 3, 4, 5, 6, 7, 8]) rfl rfl (by simp [gA1]) rfl
        rfl rfl (by decide) (by decide) (by decide) rfl rfl rfl rfl⟩
  obtain ⟨aA1, hA1From, hA1Mask, hRelA1⟩ := hA1C
  let st0 : UnalignedCopyState := ⟨a0, wAid102, 0x1000, tmpSt, tmpId, 0x2000⟩
  have hSimSt := (sim_unaligned_store_copyWith .u32 false wState wGa102 1 0x11223344
    { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u32] }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
    1 1 st0 [1, 2, 3, 4, 5, 6, 7, 8]
    (by decide) (by dsimp only [st0]; decide) (by dsimp only [st0]; decide) (by decide)
    rfl rfl rfl hRel0 hMask0 hTmpStSz hTmpStLen hTmpStProv hTmpStMask hTmpStRaw
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.2 (by decide) rfl
  obtain ⟨s1, ga1, st1, hStT, hLu1, hGa1B, hStM, hRel1⟩ := hSimSt
  have hDispSt := (evalUnlinkedPtrAccessCall?_dispatch wState
    { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u32] }
    wBody.localDecls wLayouts
    [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
    [.ptr ⟨102, 1⟩ 8, .scalar ⟨0x11223344, 4⟩] wState.frame.locals { local_ := 1, projection := [] } (.some 1)).2.1 rfl
  have hTerm1 : evalTerminator wState
      (callTerm "core::ptr::write_unaligned" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.step s1 := by
    have hEq : evalTerminator wState
        (callTerm "core::ptr::write_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) =
      match evalUnlinkedPtrAccessCall? wState
        { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u32] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
        [.ptr ⟨102, 1⟩ 8, .scalar ⟨0x11223344, 4⟩] wState.frame.locals { local_ := 1, projection := [] } (.some 1) with
      | .some node => node
      | .none => MirStepNode.unsupported := rfl
    rw [hEq, hDispSt]; exact hStT
  have hSt1Info : st1.baseAddr = 0x1000 ∧ st1.allocId = wAid102 ∧
      st1.alloc.initializationMask = InitMask.new st1.alloc.byteSize true := by
    obtain ⟨a', hCopyOk, hSz', _, _, _, hM', _⟩ :=
      (vg_copy_cross_spec tmpSt a0 true true 0 1 4 (by rw [hTmpStSz, hTmpStLen])
        (by rw [hRel0.2.2.2.1, hRel0.2.2.2.2.1]) hTmpStProv hRel0.2.2.2.2.2.2.2.2.1 hTmpStMask hMask0
        (by decide) (by decide) (by decide)).2.2.2 (by rw [hTmpStSz]; decide) (by rw [hRel0.2.2.2.1]; decide)
        (hRel0.mut_iff.1 rfl) rfl (Or.inl rfl)
    have hEval : Intrinsics.copyWith (unalignedCopyHooks annealTargetDataLayout lmIsizeMax64) ()
        (vgPtrOp annealTargetDataLayout .u8 tmpId 0x2000)
        (vgPtrOp annealTargetDataLayout .u8 wAid102 (0x1000 + UInt64.ofNat 1))
        (vgUsizeOp annealTargetDataLayout 4) true st0 = .ok () { st0 with alloc := a' } := by
      unfold Intrinsics.copyWith
      delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.liftResult,
        Miri.Interpreter.Intrinsics.ub]
      simp only [vgPtrOp, LMUintTy.ptrLayout, LMUintTy.ptrTyId,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure,
        uc_pointeeType_11, uc_layoutOf_1]
      simp only [unalignedCopyHooks, ucCheckAlign, vgUsizeOp, vgPtrSizedScalarInt, ucResolveOffset,
        LMUintTy.miriLayout, scalarLayoutData,
        translateSizeBytes, show translateAlignBytes 1 = { pow2 := 0 } by decide,
        vg_scalar_fromPointer_toPointer, vgUsizeLayout,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, 
        Except.bind, Except.pure, Except.mapError,
        Miri.Interpreter.Immediate.toScalar, Miri.Memory.Scalar.fromScalarInt,
        Miri.Memory.Scalar.toTargetUsize, Miri.Memory.Scalar.toUInt,
        Miri.Memory.Scalar.toBits, Miri.Memory.Scalar.toScalarInt, Miri.Memory.Scalar.tryToScalarInt,
        Miri.Memory.ScalarInt.toBits, Miri.Memory.ScalarInt.ofUInt64, Miri.Memory.ScalarInt.size,
        show annealTargetDataLayout.pointerWidth = Miri.ABI.PointerWidth.w64 from rfl, st0,
        show Miri.ABI.Size.fromBits Miri.ABI.PointerWidth.w64.bits = Miri.ABI.Size.ofBytes 8 from rfl,
        show ((Miri.ABI.Size.ofBytes 8).bytes == 0) = false from rfl,
        show ((Miri.ABI.Size.ofBytes (UInt64.ofNat 4)).bytes == 0) = false from rfl,
        show Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes 0x2000) ⟨0⟩ = .ok true by decide,
        show Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes (0x1000 + UInt64.ofNat 1)) ⟨0⟩ = .ok true by decide,
        show IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat 1)) (UInt64.ofNat 4) lmIsizeMax64 =
          some (Miri.ABI.Size.ofBytes (UInt64.ofNat 4)) by decide,
        show (BitVec.ofNat 128 (UInt64.toNat 4)).toNat = 4 by decide,
        show ¬ (4 > 18446744073709551615) by decide,
        show (Miri.ABI.Size.ofBytes 0x2000).bytes = 0x2000 from rfl,
        show (Miri.ABI.Size.ofBytes (0x1000 + UInt64.ofNat 1)).bytes = 0x1000 + UInt64.ofNat 1 from rfl,
        show ((0x1000 + UInt64.ofNat 1 : UInt64) < 0x1000) ↔ False by decide,
        show (0x1000 + UInt64.ofNat 1 : UInt64) - 0x1000 = UInt64.ofNat 1 by decide,
        show ((0x2000 : UInt64) < 0x2000) ↔ False by decide,
        show (0x2000 : UInt64) - 0x2000 = UInt64.ofNat 0 by decide,
        show (wAid102 == tmpId) = false by decide,
        show (tmpId == wAid102) = false by decide,
        bne_self_eq_false, beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte, hCopyOk]
    have hInj := hStM.symm.trans hEval
    injection hInj with _ hSt1Eq
    rw [hSt1Eq]; dsimp only [st0]; exact ⟨rfl, rfl, by rw [hSz']; exact hM'⟩
  have hS1C : ∃ s1' ga1',
      evalTerminator wState
        (callTerm "core::ptr::write_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1' ∧
      lookupGlobalAlloc s1'.memory.globals 102 = .some ga1' ∧
      lookupBorrow s1'.memory.borrows 102 = .none ∧
      get? s1'.frame.locals 0 = .some .uninit ∧
      hasProtectedWriteConflict s1'.memory.borrows s1'.memory.activeProtectors 0 .none .nil 0 0
        (length s1'.memory.callStack) = false ∧
      ga1'.allocId = 102 ∧
      evalTerminator s1'
        (callTerm "core::ptr::read_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) =
      evalRawPtrLoadCall false false s1'
        { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u32] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
        [.ptr ⟨102, 1⟩ 8] s1'.frame.locals { local_ := 0, projection := [] } (.some 2) ∧
      evalTerminator wState
        (callTerm "core::intrinsics::unaligned_volatile_store" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1' ∧
      evalTerminator s1'
        (callTerm "core::intrinsics::unaligned_volatile_load" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) =
      evalRawPtrLoadCall true false s1'
        { defPath := "core::intrinsics::unaligned_volatile_load", typeArgs := [.uint .u32] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
        [.ptr ⟨102, 1⟩ 8] s1'.frame.locals { local_ := 0, projection := [] } (.some 2) :=
    ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s1', ga1', hE', hLu', hB1, hL01, hP1, hId1, hT2Eq, hV1Eq, hV2Eq⟩ := hS1C
  have hEqS1 := hTerm1.symm.trans hE'
  injection hEqS1 with hEq1; injection hEq1 with hEq2; subst hEq2
  have hLu1' : lookupGlobalAlloc s1.memory.globals 102 = .some ga1 := hLu1
  rw [hLu1'] at hLu'; injection hLu' with hG; subst hG
  let stLd0 : UnalignedCopyState := ⟨st1.alloc, wAid102, 0x1000, tmpLd, tmpId, 0x2000⟩
  have hRelLd0 : RelGlobalAlloc ga1 stLd0.baseAddr stLd0.allocId stLd0.alloc := by
    simpa [stLd0, hSt1Info.1, hSt1Info.2.1] using hRel1
  have hSimLd := (sim_unaligned_load_copyWith .u32 false s1 ga1 1
    { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u32] }
    [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
    0 2 stLd0 true true
    (by rw [hId1]; decide) (by dsimp only [stLd0]; decide) (by dsimp only [stLd0]; decide)
    (by rw [hId1]; exact hB1) (by rw [hId1]; exact hLu1) hRelLd0 hSt1Info.2.2
    ⟨fun _ => ⟨_, hGa1B⟩, fun h => by cases h⟩ hTmpLdSz hTmpLdLen hTmpLdMut hTmpLdProv hTmpLdMask
    rfl rfl rfl ⟨.uninit, hL01, fun h => by cases h⟩ hP1).2.2 (by rw [hGa1B]; decide) rfl
  obtain ⟨s2, st2, msc, ds, hDs, hLdT, hLoc2, hLdM, hRd2, hSc2, _⟩ := hSimLd
  have hDsEq : ds = [0x44, 0x33, 0x22, 0x11] := by
    rw [hGa1B] at hDs
    have hL : ds.map some = [some (0x44 : UInt8), some 0x33, some 0x22, some 0x11] := by
      rw [← hDs]; decide
    rcases ds with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hL
    rcases hL with ⟨rfl, rfl, rfl, rfl⟩; rfl
  have hValEq : lmLeValue ds = 0x11223344 := by rw [hDsEq]; rfl
  rw [hValEq] at hLoc2 hSc2
  have hTerm2 : evalTerminator s1
      (callTerm "core::ptr::read_unaligned" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
        { local_ := 0, projection := [] } (.some 2))
      (.some wBody) = MirStepNode.step s2 := by
    rw [hT2Eq]; simpa [hId1] using hLdT
  -- unaligned_volatile_{store,load} via sim_unaligned_{store,load}_copyWith (isVolatile = true)
  have hSimLdV := (sim_unaligned_load_copyWith .u32 true s1 ga1 1
    { defPath := "core::intrinsics::unaligned_volatile_load", typeArgs := [.uint .u32] }
    [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
    0 2 stLd0 true true
    (by rw [hId1]; decide) (by dsimp only [stLd0]; decide) (by dsimp only [stLd0]; decide)
    (by rw [hId1]; exact hB1) (by rw [hId1]; exact hLu1) hRelLd0 hSt1Info.2.2
    ⟨fun _ => ⟨_, hGa1B⟩, fun h => by cases h⟩ hTmpLdSz hTmpLdLen hTmpLdMut hTmpLdProv hTmpLdMask
    rfl rfl rfl ⟨.uninit, hL01, fun h => by cases h⟩ hP1).2.2 (by rw [hGa1B]; decide) rfl
  obtain ⟨s2v, _, _, dsV, hDsV, hLdTV, hLoc2V, _, _, _, _⟩ := hSimLdV
  have hDsVEq : dsV = [0x44, 0x33, 0x22, 0x11] := by
    rw [hGa1B] at hDsV
    have hL : dsV.map some = [some (0x44 : UInt8), some 0x33, some 0x22, some 0x11] := by
      rw [← hDsV]; decide
    rcases dsV with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hL
    rcases hL with ⟨rfl, rfl, rfl, rfl⟩; rfl
  have hValVEq : lmLeValue dsV = 0x11223344 := by rw [hDsVEq]; rfl
  rw [hValVEq] at hLoc2V
  have hTermV2 : evalTerminator s1
      (callTerm "core::intrinsics::unaligned_volatile_load" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
        { local_ := 0, projection := [] } (.some 2))
      (.some wBody) = MirStepNode.step s2v := by
    rw [hV2Eq]; simpa [hId1] using hLdTV
  -- Align-1 global gA1 at odd base 0x1001, odd offset 1
  let stA1_0 : UnalignedCopyState := ⟨aA1, aid120, 0x1001, tmpLd, tmpId, 0x2000⟩
  have hSimA1 := (sim_unaligned_load_copyWith .u32 false sA1 gA1 1
    { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u32] }
    [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨120, 1⟩ 8) }]
    0 2 stA1_0 true true
    (by decide) (by dsimp only [stA1_0]; decide) (by dsimp only [stA1_0]; decide)
    rfl rfl hRelA1 hA1Mask ⟨fun _ => ⟨[1, 2, 3, 4, 5, 6, 7, 8], rfl⟩, fun h => by cases h⟩
    hTmpLdSz hTmpLdLen hTmpLdMut hTmpLdProv hTmpLdMask
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.2 (by decide) rfl
  obtain ⟨sA1', stA1, mscA1, dsA1, hDsA1, hA1T, hLocA1, hA1M, hRdA1, hScA1, _⟩ := hSimA1
  have hDsA1Eq : dsA1 = [2, 3, 4, 5] := by
    have hL : dsA1.map some = [some (2 : UInt8), some 3, some 4, some 5] := by
      rw [← hDsA1]; decide
    rcases dsA1 with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hL
    rcases hL with ⟨rfl, rfl, rfl, rfl⟩; rfl
  have hValA1 : lmLeValue dsA1 = 0x05040302 := by rw [hDsA1Eq]; rfl
  rw [hValA1] at hLocA1 hScA1
  have hTermA1 : evalTerminator sA1
      (callTerm "core::ptr::read_unaligned" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨120, 1⟩ 8) }]
        { local_ := 0, projection := [] } (.some 2))
      (.some wBody) = MirStepNode.step sA1' := hA1T
  exact ⟨a0, tmpSt, tmpLd, aA1, s1, s2, s1, s2v, sA1', ga1, st1, st2, stA1, msc, mscA1,
    hFrom, hTmpSt, hTmpLd, hA1From, rfl, hRel0, hRelA1, hTerm1, hLu1,
    by simpa [st0, tmpId, LMUintTy.width] using hStM, hRel1, hTerm2, hLoc2,
    by simpa [stLd0, tmpId, LMUintTy.width] using hLdM, hRd2, hSc2, hV1Eq, hTermV2, hLoc2V,
    hTermA1, hLocA1, by simpa [stA1_0, tmpId, aid120, LMUintTy.width] using hA1M, hRdA1, hScA1⟩

/-- Non-vacuity instantiations of EVERY remaining arm and regime of `sim_unaligned_load_copyWith` and
`sim_unaligned_store_copyWith` (OOB load & store on `wGa102` offset 6, uninit load on all-uninit
global `gUninit`, read-only store on `wGa101`, `.u8` load & store, volatile store with `isVolatile = true`,
and align-1 store on `gA1` at odd base `0x1001`, odd offset `1`). -/
theorem w_unaligned_sim_arms_non_vacuity :
    let hUc := unalignedCopyHooks annealTargetDataLayout lmIsizeMax64
    let tmpId : Miri.Memory.AllocId := ⟨200, by decide⟩
    let aid120 : Miri.Memory.AllocId := ⟨120, by decide⟩
    let aid121 : Miri.Memory.AllocId := ⟨121, by decide⟩
    let gA1 : CapturedAllocation :=
      { allocId := 120, bytes := [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8],
        relocations := [], align := ⟨1⟩, mutability := .mut }
    let gUninit : CapturedAllocation :=
      { allocId := 121, bytes := [none, none, none, none],
        relocations := [], align := ⟨4⟩, mutability := .mut }
    let sA1 : MachineState := { wState with memory := { wState.memory with globals := wState.memory.globals ++ [gA1] } }
    let sUninit : MachineState := { wState with memory := { wState.memory with globals := wState.memory.globals ++ [gUninit] } }
    -- 1. OOB u32 load & store on wGa102 at offset 6 (8 < 6 + 4) -> BOTH Trusted UB and Miri copyWith OOB UB
    (∃ a102 tmpLd tmpSt,
      Allocation.fromBytes #[1, 2, 3, 4, 5, 6, 7, 8] lmAlign4 .Mut = .ok a102 ∧
      Allocation.fromBytes #[0, 0, 0, 0] lmAlign1 .Mut = .ok tmpLd ∧
      Allocation.fromBytes #[0x44, 0x33, 0x22, 0x11] lmAlign1 .Mut = .ok tmpSt ∧
      RelGlobalAlloc wGa102 0x1000 wAid102 a102 ∧
      evalRawPtrLoadCall false false wState { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u32] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 6⟩ 8) }]
        [.ptr ⟨102, 6⟩ 8] wState.frame.locals { local_ := 0, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
      Intrinsics.copyWith hUc ()
        (vgPtrOp annealTargetDataLayout .u8 wAid102 (0x1000 + UInt64.ofNat 6))
        (vgPtrOp annealTargetDataLayout .u8 tmpId 0x2000)
        (vgUsizeOp annealTargetDataLayout 4) true ⟨a102, wAid102, 0x1000, tmpLd, tmpId, 0x2000⟩ =
        .error (.undefinedBehavior "memory access out of bounds") ⟨a102, wAid102, 0x1000, tmpLd, tmpId, 0x2000⟩ ∧
      evalRawPtrStoreCall false false wState { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u32] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 6⟩ 8) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
        [.ptr ⟨102, 6⟩ 8, .scalar ⟨0x11223344, 4⟩] wState.frame.locals { local_ := 1, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
      Intrinsics.copyWith hUc ()
        (vgPtrOp annealTargetDataLayout .u8 tmpId 0x2000)
        (vgPtrOp annealTargetDataLayout .u8 wAid102 (0x1000 + UInt64.ofNat 6))
        (vgUsizeOp annealTargetDataLayout 4) true ⟨a102, wAid102, 0x1000, tmpSt, tmpId, 0x2000⟩ =
        .error (.undefinedBehavior "memory access out of bounds") ⟨a102, wAid102, 0x1000, tmpSt, tmpId, 0x2000⟩) ∧
    -- 2. Uninit u32 load on all-uninit gUninit -> Trusted UB ∧ Miri copyWith ok + tmp'.readScalar .invalidUninitBytes
    (∃ aU0 aU tmpLd stU bad,
      Allocation.fromBytes #[0, 0, 0, 0] lmAlign4 .Mut = .ok aU0 ∧
      Allocation.writeUninit (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 4))
        (Miri.ABI.Size.ofBytes 8) aU0 = .ok () aU ∧
      Allocation.fromBytes #[0, 0, 0, 0] lmAlign1 .Mut = .ok tmpLd ∧
      RelGlobalAlloc gUninit 0x1000 aid121 aU ∧
      evalRawPtrLoadCall false false sUninit { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u32] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨121, 0⟩ 8) }]
        [.ptr ⟨121, 0⟩ 8] sUninit.frame.locals { local_ := 0, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
      Intrinsics.copyWith hUc ()
        (vgPtrOp annealTargetDataLayout .u8 aid121 (0x1000 + UInt64.ofNat 0))
        (vgPtrOp annealTargetDataLayout .u8 tmpId 0x2000)
        (vgUsizeOp annealTargetDataLayout 4) true ⟨aU, aid121, 0x1000, tmpLd, tmpId, 0x2000⟩ = .ok () stU ∧
      stU.tmp.readScalar annealTargetDataLayout
        (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 4)) false = .error (.invalidUninitBytes bad)) ∧
    -- 3. Read-only u32 store on immutable static wGa101 -> BOTH Trusted UB and Miri readOnlyAllocation UB
    (∃ aRO tmpSt,
      Allocation.fromBytes #[1, 0, 0, 0] lmAlign4 .Not = .ok aRO ∧
      Allocation.fromBytes #[0x44, 0x33, 0x22, 0x11] lmAlign1 .Mut = .ok tmpSt ∧
      RelGlobalAlloc wGa101 0x1000 wAid101 aRO ∧
      evalRawPtrStoreCall false false wState { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u32] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨101, 0⟩ 8) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
        [.ptr ⟨101, 0⟩ 8, .scalar ⟨0x11223344, 4⟩] wState.frame.locals { local_ := 1, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
      Intrinsics.copyWith hUc ()
        (vgPtrOp annealTargetDataLayout .u8 tmpId 0x2000)
        (vgPtrOp annealTargetDataLayout .u8 wAid101 (0x1000 + UInt64.ofNat 0))
        (vgUsizeOp annealTargetDataLayout 4) true ⟨aRO, wAid101, 0x1000, tmpSt, tmpId, 0x2000⟩ =
        .error (.undefinedBehavior "write to read-only allocation") ⟨aRO, wAid101, 0x1000, tmpSt, tmpId, 0x2000⟩) ∧
    -- 4. .u8 load & store on wGa102 at offset 1 (instantiating LMUintTy.u8 on BOTH unaligned sims with concrete copyWith & post-bytes)
    (∃ (a102 tmpLd1 tmpSt1 : Allocation AnnealProv Unit) (sLd8 sSt8 : MachineState) (ga8 : CapturedAllocation)
       (stLd8 stSt8 : UnalignedCopyState) (msc8 : Miri.Memory.ScalarInt),
      Allocation.fromBytes #[1, 2, 3, 4, 5, 6, 7, 8] lmAlign4 .Mut = .ok a102 ∧
      Allocation.fromBytes #[0] lmAlign1 .Mut = .ok tmpLd1 ∧
      Allocation.fromBytes #[0x77] lmAlign1 .Mut = .ok tmpSt1 ∧
      RelGlobalAlloc wGa102 0x1000 wAid102 a102 ∧
      evalRawPtrLoadCall false false wState { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u8] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
        [.ptr ⟨102, 1⟩ 8] wState.frame.locals { local_ := 13, projection := [] } (.some 1) = MirStepNode.step sLd8 ∧
      get? sLd8.frame.locals 13 = .some (.init (.scalar ⟨2, 1⟩)) ∧
      Intrinsics.copyWith hUc ()
        (vgPtrOp annealTargetDataLayout .u8 wAid102 (0x1000 + UInt64.ofNat 1))
        (vgPtrOp annealTargetDataLayout .u8 tmpId 0x2000)
        (vgUsizeOp annealTargetDataLayout 1) true ⟨a102, wAid102, 0x1000, tmpLd1, tmpId, 0x2000⟩ = .ok () stLd8 ∧
      stLd8.tmp.readScalar annealTargetDataLayout (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 1)) false =
        .ok (Scalar.fromScalarInt msc8) ∧ LMUintScalarRel 2 1 msc8 ∧
      evalRawPtrStoreCall false false wState { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u8] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0x77, 1⟩) }]
        [.ptr ⟨102, 1⟩ 8, .scalar ⟨0x77, 1⟩] wState.frame.locals { local_ := 1, projection := [] } (.some 1) = MirStepNode.step sSt8 ∧
      lookupGlobalAlloc sSt8.memory.globals 102 = .some ga8 ∧
      ga8.bytes = ([1, 0x77, 3, 4, 5, 6, 7, 8] : List UInt8).map some ∧
      Intrinsics.copyWith hUc ()
        (vgPtrOp annealTargetDataLayout .u8 tmpId 0x2000)
        (vgPtrOp annealTargetDataLayout .u8 wAid102 (0x1000 + UInt64.ofNat 1))
        (vgUsizeOp annealTargetDataLayout 1) true ⟨a102, wAid102, 0x1000, tmpSt1, tmpId, 0x2000⟩ = .ok () stSt8 ∧
      RelGlobalAlloc ga8 stSt8.baseAddr stSt8.allocId stSt8.alloc) ∧
    -- 5. Volatile store (isVolatile = true) on wGa102 at offset 1 via sim_unaligned_store_copyWith
    (∃ (a102 tmpSt4 : Allocation AnnealProv Unit) (sVol : MachineState) (gaVol : CapturedAllocation) (stVol : UnalignedCopyState),
      Allocation.fromBytes #[1, 2, 3, 4, 5, 6, 7, 8] lmAlign4 .Mut = .ok a102 ∧
      Allocation.fromBytes #[0x44, 0x33, 0x22, 0x11] lmAlign1 .Mut = .ok tmpSt4 ∧
      RelGlobalAlloc wGa102 0x1000 wAid102 a102 ∧
      evalRawPtrStoreCall true false wState { defPath := "core::intrinsics::unaligned_volatile_store", typeArgs := [.uint .u32] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
        [.ptr ⟨102, 1⟩ 8, .scalar ⟨0x11223344, 4⟩] wState.frame.locals { local_ := 1, projection := [] } (.some 1) = MirStepNode.step sVol ∧
      lookupGlobalAlloc sVol.memory.globals 102 = .some gaVol ∧
      gaVol.bytes = ([1, 0x44, 0x33, 0x22, 0x11, 6, 7, 8] : List UInt8).map some ∧
      Intrinsics.copyWith hUc ()
        (vgPtrOp annealTargetDataLayout .u8 tmpId 0x2000)
        (vgPtrOp annealTargetDataLayout .u8 wAid102 (0x1000 + UInt64.ofNat 1))
        (vgUsizeOp annealTargetDataLayout 4) true ⟨a102, wAid102, 0x1000, tmpSt4, tmpId, 0x2000⟩ = .ok () stVol ∧
      RelGlobalAlloc gaVol stVol.baseAddr stVol.allocId stVol.alloc) ∧
    -- 6. Align-1 store on gA1 at odd base 0x1001, odd offset 1 via sim_unaligned_store_copyWith
    (∃ (aA1 tmpSt4 : Allocation AnnealProv Unit) (sA1' : MachineState) (gaA1' : CapturedAllocation) (stA1' : UnalignedCopyState),
      Allocation.fromBytes #[1, 2, 3, 4, 5, 6, 7, 8] lmAlign1 .Mut = .ok aA1 ∧
      Allocation.fromBytes #[0x44, 0x33, 0x22, 0x11] lmAlign1 .Mut = .ok tmpSt4 ∧
      RelGlobalAlloc gA1 0x1001 aid120 aA1 ∧
      evalRawPtrStoreCall false false sA1 { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u32] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨120, 1⟩ 8) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
        [.ptr ⟨120, 1⟩ 8, .scalar ⟨0x11223344, 4⟩] sA1.frame.locals { local_ := 1, projection := [] } (.some 1) = MirStepNode.step sA1' ∧
      lookupGlobalAlloc sA1'.memory.globals 120 = .some gaA1' ∧
      gaA1'.bytes = ([1, 0x44, 0x33, 0x22, 0x11, 6, 7, 8] : List UInt8).map some ∧
      Intrinsics.copyWith hUc ()
        (vgPtrOp annealTargetDataLayout .u8 tmpId 0x2000)
        (vgPtrOp annealTargetDataLayout .u8 aid120 (0x1001 + UInt64.ofNat 1))
        (vgUsizeOp annealTargetDataLayout 4) true ⟨aA1, aid120, 0x1001, tmpSt4, tmpId, 0x2000⟩ = .ok () stA1' ∧
      RelGlobalAlloc gaA1' stA1'.baseAddr stA1'.allocId stA1'.alloc) := by
  dsimp only
  let tmpId : Miri.Memory.AllocId := ⟨200, by decide⟩
  let aid120 : Miri.Memory.AllocId := ⟨120, by decide⟩
  let aid121 : Miri.Memory.AllocId := ⟨121, by decide⟩
  let gA1 : CapturedAllocation :=
    { allocId := 120, bytes := [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8],
      relocations := [], align := ⟨1⟩, mutability := .mut }
  let gUninit : CapturedAllocation :=
    { allocId := 121, bytes := [none, none, none, none],
      relocations := [], align := ⟨4⟩, mutability := .mut }
  let sA1 : MachineState := { wState with memory := { wState.memory with globals := wState.memory.globals ++ [gA1] } }
  let sUninit : MachineState := { wState with memory := { wState.memory with globals := wState.memory.globals ++ [gUninit] } }
  obtain ⟨a102, hFrom102, hMask102, hRel102⟩ := rel_wGa102
  obtain ⟨aRO, hFromRO, hMaskRO, hRelRO⟩ := rel_wGa101
  have hTmpSt4C : ∃ tmpSt : Allocation AnnealProv Unit,
      Allocation.fromBytes #[0x44, 0x33, 0x22, 0x11] lmAlign1 .Mut = .ok tmpSt ∧
      tmpSt.byteSize.bytes.toNat = 4 ∧ tmpSt.len = 4 ∧ tmpSt.provenanceMap = ProvenanceMap.new ∧
      tmpSt.initializationMask = InitMask.new tmpSt.byteSize true ∧
      (vgAllocRaw tmpSt).toList = lmLeBytes 0x11223344 4 := ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨tmpSt4, hFromTmpSt4, hTmpSt4Sz, hTmpSt4Len, hTmpSt4Prov, hTmpSt4Mask, hTmpSt4Raw⟩ := hTmpSt4C
  have hTmpLd4C : ∃ tmpLd : Allocation AnnealProv Unit,
      Allocation.fromBytes #[0, 0, 0, 0] lmAlign1 .Mut = .ok tmpLd ∧
      tmpLd.byteSize.bytes.toNat = 4 ∧ tmpLd.len = 4 ∧ tmpLd.mutability = .Mut ∧
      tmpLd.provenanceMap = ProvenanceMap.new ∧
      tmpLd.initializationMask = InitMask.new tmpLd.byteSize true := ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨tmpLd4, hFromTmpLd4, hTmpLd4Sz, hTmpLd4Len, hTmpLd4Mut, hTmpLd4Prov, hTmpLd4Mask⟩ := hTmpLd4C
  have hTmpLd1C : ∃ tmpLd : Allocation AnnealProv Unit,
      Allocation.fromBytes #[0] lmAlign1 .Mut = .ok tmpLd ∧
      tmpLd.byteSize.bytes.toNat = 1 ∧ tmpLd.len = 1 ∧ tmpLd.mutability = .Mut ∧
      tmpLd.provenanceMap = ProvenanceMap.new ∧
      tmpLd.initializationMask = InitMask.new tmpLd.byteSize true := ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨tmpLd1, hFromTmpLd1, hTmpLd1Sz, hTmpLd1Len, hTmpLd1Mut, hTmpLd1Prov, hTmpLd1Mask⟩ := hTmpLd1C
  have hTmpSt1C : ∃ tmpSt : Allocation AnnealProv Unit,
      Allocation.fromBytes #[0x77] lmAlign1 .Mut = .ok tmpSt ∧
      tmpSt.byteSize.bytes.toNat = 1 ∧ tmpSt.len = 1 ∧ tmpSt.provenanceMap = ProvenanceMap.new ∧
      tmpSt.initializationMask = InitMask.new tmpSt.byteSize true ∧
      (vgAllocRaw tmpSt).toList = lmLeBytes 0x77 1 := ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨tmpSt1, hFromTmpSt1, hTmpSt1Sz, hTmpSt1Len, hTmpSt1Prov, hTmpSt1Mask, hTmpSt1Raw⟩ := hTmpSt1C
  have hA1C : ∃ aA1 : Allocation AnnealProv Unit,
      Allocation.fromBytes #[1, 2, 3, 4, 5, 6, 7, 8] lmAlign1 .Mut = .ok aA1 ∧
      aA1.initializationMask = InitMask.new aA1.byteSize true ∧
      RelGlobalAlloc gA1 0x1001 aid120 aA1 :=
    ⟨_, rfl, rfl,
      RelGlobalAlloc.of_raw_init (raw := [1, 2, 3, 4, 5, 6, 7, 8]) rfl rfl (by simp [gA1]) rfl
        rfl rfl (by decide) (by decide) (by decide) rfl rfl rfl rfl⟩
  obtain ⟨aA1, hFromA1, hA1Mask, hRelA1⟩ := hA1C
  have hAUC : ∃ a0 aU : Allocation AnnealProv Unit,
      Allocation.fromBytes #[0, 0, 0, 0] lmAlign4 .Mut = .ok a0 ∧
      Allocation.writeUninit (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 4))
        (Miri.ABI.Size.ofBytes 8) a0 = .ok () aU ∧
      aU.byteSize.bytes.toNat = 4 ∧ aU.len = 4 ∧ aU.mutability = .Mut ∧
      aU.provenanceMap = ProvenanceMap.new ∧
      aU.initializationMask = InitMask.new aU.byteSize false ∧
      aU.initializationMask.get (Miri.ABI.Size.ofBytes 0) = .ok false ∧
      aU.initializationMask.get (Miri.ABI.Size.ofBytes 1) = .ok false ∧
      aU.initializationMask.get (Miri.ABI.Size.ofBytes 2) = .ok false ∧
      aU.initializationMask.get (Miri.ABI.Size.ofBytes 3) = .ok false :=
    ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨aU0, aU, hFromAU0, hWrAU, hAUSz, hAULen, hAUMut, hAUProv, hAUMask, hmU0, hmU1, hmU2, hmU3⟩ := hAUC
  have hRelAU : RelGlobalAlloc gUninit 0x1000 aid121 aU := by
    refine ⟨rfl, by decide, by simp [gUninit, hAUMut], hAUSz, hAULen, by decide, by decide, by decide, hAUProv, ?_, ?_, rfl⟩
    · intro i hi
      match i, hi with
      | 0, _ => exact hmU0
      | 1, _ => exact hmU1
      | 2, _ => exact hmU2
      | 3, _ => exact hmU3
    · intro i hi b hG
      match i, hi with
      | 0, _ => simp [gUninit] at hG
      | 1, _ => simp [gUninit] at hG
      | 2, _ => simp [gUninit] at hG
      | 3, _ => simp [gUninit] at hG
  -- 1. OOB load & store on wGa102 at off = 6
  let stOobLd : UnalignedCopyState := ⟨a102, wAid102, 0x1000, tmpLd4, tmpId, 0x2000⟩
  have hOobLd := (sim_unaligned_load_copyWith .u32 false wState wGa102 6
    { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u32] }
    [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 6⟩ 8) }]
    0 1 stOobLd true true
    (by decide) (by dsimp only [stOobLd]; decide) (by dsimp only [stOobLd]; decide)
    rfl rfl hRel102 hMask102 ⟨fun _ => ⟨[1, 2, 3, 4, 5, 6, 7, 8], rfl⟩, fun h => by cases h⟩
    hTmpLd4Sz hTmpLd4Len hTmpLd4Mut hTmpLd4Prov hTmpLd4Mask
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).1 (by decide)
  let stOobSt : UnalignedCopyState := ⟨a102, wAid102, 0x1000, tmpSt4, tmpId, 0x2000⟩
  have hOobSt := (sim_unaligned_store_copyWith .u32 false wState wGa102 6 0x11223344
    { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u32] }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 6⟩ 8) },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
    1 1 stOobSt [1, 2, 3, 4, 5, 6, 7, 8]
    (by decide) (by dsimp only [stOobSt]; decide) (by dsimp only [stOobSt]; decide) (by decide)
    rfl rfl rfl hRel102 hMask102 hTmpSt4Sz hTmpSt4Len hTmpSt4Prov hTmpSt4Mask hTmpSt4Raw
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).1 (by decide)
  -- 2. Uninit load on gUninit
  let stUnLd : UnalignedCopyState := ⟨aU, aid121, 0x1000, tmpLd4, tmpId, 0x2000⟩
  have hUnLd := (sim_unaligned_load_copyWith .u32 false sUninit gUninit 0
    { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u32] }
    [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨121, 0⟩ 8) }]
    0 1 stUnLd false true
    (by decide) (by dsimp only [stUnLd]; decide) (by dsimp only [stUnLd]; decide)
    rfl rfl hRelAU hAUMask ⟨(fun h => by cases h), fun _ => rfl⟩
    hTmpLd4Sz hTmpLd4Len hTmpLd4Mut hTmpLd4Prov hTmpLd4Mask
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.1 (by decide) rfl
  obtain ⟨hUnT, stU, hUnM, bad, hUnBad⟩ := hUnLd
  -- 3. Read-only store on wGa101
  let stRoSt : UnalignedCopyState := ⟨aRO, wAid101, 0x1000, tmpSt4, tmpId, 0x2000⟩
  have hRoSt := (sim_unaligned_store_copyWith .u32 false wState wGa101 0 0x11223344
    { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u32] }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨101, 0⟩ 8) },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
    1 1 stRoSt [1, 0, 0, 0]
    (by decide) (by dsimp only [stRoSt]; decide) (by dsimp only [stRoSt]; decide) (by decide)
    rfl rfl rfl hRelRO hMaskRO hTmpSt4Sz hTmpSt4Len hTmpSt4Prov hTmpSt4Mask hTmpSt4Raw
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.1 (by decide) rfl
  -- 4. .u8 load & store on wGa102 at offset 1
  let stLd8_0 : UnalignedCopyState := ⟨a102, wAid102, 0x1000, tmpLd1, tmpId, 0x2000⟩
  have hLd8 := (sim_unaligned_load_copyWith .u8 false wState wGa102 1
    { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u8] }
    [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
    13 1 stLd8_0 true true
    (by decide) (by dsimp only [stLd8_0]; decide) (by dsimp only [stLd8_0]; decide)
    rfl rfl hRel102 hMask102 ⟨fun _ => ⟨[1, 2, 3, 4, 5, 6, 7, 8], rfl⟩, fun h => by cases h⟩
    hTmpLd1Sz hTmpLd1Len hTmpLd1Mut hTmpLd1Prov hTmpLd1Mask
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.2 (by decide) rfl
  obtain ⟨sLd8, stLd8, msc8, ds8, hDs8, hLd8T, hLoc8, hLd8M, hRd8, hSc8, _⟩ := hLd8
  have hDs8Eq : ds8 = [2] := by
    have hL : ds8.map some = [some (2 : UInt8)] := by rw [← hDs8]; decide
    rcases ds8 with _ | ⟨x0, _ | _⟩ <;> simp at hL
    subst hL; rfl
  have hVal8 : lmLeValue ds8 = 2 := by rw [hDs8Eq]; rfl
  rw [hVal8] at hLoc8 hSc8
  let stSt8_0 : UnalignedCopyState := ⟨a102, wAid102, 0x1000, tmpSt1, tmpId, 0x2000⟩
  have hSt8 := (sim_unaligned_store_copyWith .u8 false wState wGa102 1 0x77
    { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u8] }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
     .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0x77, 1⟩) }]
    1 1 stSt8_0 [1, 2, 3, 4, 5, 6, 7, 8]
    (by decide) (by dsimp only [stSt8_0]; decide) (by dsimp only [stSt8_0]; decide) (by decide)
    rfl rfl rfl hRel102 hMask102 hTmpSt1Sz hTmpSt1Len hTmpSt1Prov hTmpSt1Mask hTmpSt1Raw
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.2 (by decide) rfl
  obtain ⟨sSt8, ga8, stSt8, hSt8T, hLu8, hGa8B, hSt8M, hRel8⟩ := hSt8
  -- 5. Volatile store (isVolatile = true) on wGa102 at offset 1
  let stVol0 : UnalignedCopyState := ⟨a102, wAid102, 0x1000, tmpSt4, tmpId, 0x2000⟩
  have hStVol := (sim_unaligned_store_copyWith .u32 true wState wGa102 1 0x11223344
    { defPath := "core::intrinsics::unaligned_volatile_store", typeArgs := [.uint .u32] }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
    1 1 stVol0 [1, 2, 3, 4, 5, 6, 7, 8]
    (by decide) (by dsimp only [stVol0]; decide) (by dsimp only [stVol0]; decide) (by decide)
    rfl rfl rfl hRel102 hMask102 hTmpSt4Sz hTmpSt4Len hTmpSt4Prov hTmpSt4Mask hTmpSt4Raw
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.2 (by decide) rfl
  obtain ⟨sVol, gaVol, stVol, hVolT, hLuVol, hGaVolB, hVolM, hRelVol⟩ := hStVol
  -- 6. Align-1 store on gA1 at odd base 0x1001, odd offset 1
  let stA1_0 : UnalignedCopyState := ⟨aA1, aid120, 0x1001, tmpSt4, tmpId, 0x2000⟩
  have hStA1 := (sim_unaligned_store_copyWith .u32 false sA1 gA1 1 0x11223344
    { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u32] }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨120, 1⟩ 8) },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
    1 1 stA1_0 [1, 2, 3, 4, 5, 6, 7, 8]
    (by decide) (by dsimp only [stA1_0]; decide) (by dsimp only [stA1_0]; decide) (by decide)
    rfl rfl rfl hRelA1 hA1Mask hTmpSt4Sz hTmpSt4Len hTmpSt4Prov hTmpSt4Mask hTmpSt4Raw
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.2 (by decide) rfl
  obtain ⟨sA1', gaA1', stA1', hA1T, hLuA1, hGaA1B, hA1M, hRelA1'⟩ := hStA1
  exact ⟨⟨a102, tmpLd4, tmpSt4, hFrom102, hFromTmpLd4, hFromTmpSt4, hRel102,
          hOobLd.1, by simpa [stOobLd, tmpId, LMUintTy.width] using hOobLd.2,
          hOobSt.1, by simpa [stOobSt, tmpId, LMUintTy.width] using hOobSt.2⟩,
         ⟨aU0, aU, tmpLd4, stU, bad, hFromAU0, hWrAU, hFromTmpLd4, hRelAU,
          hUnT, by simpa [stUnLd, tmpId, aid121, LMUintTy.width] using hUnM, hUnBad⟩,
         ⟨aRO, tmpSt4, hFromRO, hFromTmpSt4, hRelRO,
          hRoSt.1, by simpa [stRoSt, tmpId, LMUintTy.width] using hRoSt.2⟩,
         ⟨a102, tmpLd1, tmpSt1, sLd8, sSt8, ga8, stLd8, stSt8, msc8,
          hFrom102, hFromTmpLd1, hFromTmpSt1, hRel102,
          hLd8T, hLoc8, by simpa [stLd8_0, tmpId, LMUintTy.width] using hLd8M, hRd8, hSc8,
          hSt8T, hLu8, by rw [hGa8B]; rfl, by simpa [stSt8_0, tmpId, LMUintTy.width] using hSt8M, hRel8⟩,
         ⟨a102, tmpSt4, sVol, gaVol, stVol, hFrom102, hFromTmpSt4, hRel102,
          hVolT, hLuVol, by rw [hGaVolB]; rfl, by simpa [stVol0, tmpId, LMUintTy.width] using hVolM, hRelVol⟩,
         ⟨aA1, tmpSt4, sA1', gaA1', stA1', hFromA1, hFromTmpSt4, hRelA1,
          hA1T, hLuA1, by rw [hGaA1B]; rfl, by simpa [stA1_0, tmpId, aid120, LMUintTy.width] using hA1M, hRelA1'⟩⟩


theorem w_static_mut_volatile_store_then_load :
    let h := volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64
    let ptrOp := vgPtrOp annealTargetDataLayout .u32 wAid100 0x1000
    ∃ (a0 : Allocation AnnealProv Unit) (s1 s2 : MachineState) (ga1 : CapturedAllocation)
      (st1 st2 : VolatileGlobalState) (msc : Miri.Memory.ScalarInt),
      Allocation.fromBytes #[0, 0, 0, 0] lmAlign4 .Mut = .ok a0 ∧
      RelGlobalAlloc wGa100 0x1000 wAid100 a0 ∧
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_store" [.uint .u32]
          [.copy { local_ := 7, projection := [] },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      lookupGlobalAlloc s1.memory.globals 100 = .some ga1 ∧
      evalTerminator s1
        (callTerm "core::intrinsics::volatile_load" [.uint .u32]
          [.copy { local_ := 7, projection := [] }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x42, 4⟩)) ∧
      Intrinsics.eval h () "volatile_store" #[] #[ptrOp, vgUintOp .u32 0x42]
        (.ret vgUnitLayout) (some 1) ⟨a0, wAid100, 0x1000, none, none⟩ = .ok true st1 ∧
      RelGlobalAlloc ga1 st1.baseAddr st1.allocId st1.alloc ∧
      Intrinsics.eval h () "volatile_load" #[] #[ptrOp]
        (.ret LMUintTy.u32.miriLayout) (some 2) st1 = .ok true st2 ∧
      st2.retVal? = some (Scalar.fromScalarInt msc) ∧
      LMUintScalarRel 0x42 4 msc ∧
      RelGlobalAlloc ga1 st2.baseAddr st2.allocId st2.alloc := by
  dsimp only
  obtain ⟨a0, hFrom, hMask0, hRel0⟩ := rel_wGa100
  let st0 : VolatileGlobalState := ⟨a0, wAid100, 0x1000, none, none⟩
  have hSimStore := (sim_volatile_store_intrinsics_eval .u32 wState wGa100 0 0x42
    { defPath := "core::intrinsics::volatile_store", typeArgs := [.uint .u32] }
    [.copy { local_ := 7, projection := [] },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
    1 1 st0 [0, 0, 0, 0] (by decide) (by decide) (by dsimp only [st0]; decide) (by dsimp only [st0]; decide) (by decide)
    rfl rfl rfl hRel0 hMask0 rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.2.2 rfl rfl (by decide)
  obtain ⟨s1, ga1, st1, hStoreT, hLu1, hGa1Bytes, hStoreM, _, hRel1⟩ := hSimStore
  have hTerm1 : evalTerminator wState
      (callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 7, projection := [] },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.step s1 := hStoreT
  obtain ⟨a1, hW, hSz1, _, _, _, hM1, _⟩ :=
    (vg_writeScalar_u8_u32_spec a0 .u32 0 0x42 (by rw [hRel0.2.2.2.1, hRel0.2.2.2.2.1])
      hRel0.2.2.2.2.2.2.2.2.1 hMask0 (by decide) (by decide)).2.2 (hRel0.mut_iff.1 rfl) (by rw [hRel0.2.2.2.1]; decide)
  have hSt1Eq : st1 = { st0 with alloc := a1, nextBlock? := some 1 } := by
    have hEval : Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) ()
        "volatile_store" #[] #[vgPtrOp annealTargetDataLayout .u32 wAid100 0x1000, vgUintOp .u32 0x42]
        (.ret vgUnitLayout) (some 1) st0 = .ok true { st0 with alloc := a1, nextBlock? := some 1 } := by
      dsimp only [LMUintTy.width] at hW
      rw [miri_intrinsics_eval_volatile_store]
      simp only [volatileGlobalIntrinsicHooks, vgPtrOp, vgUintOp, vgCheckAlign_eq, vgResolveOffset,
        vg_scalar_fromPointer_toPointer, Miri.Interpreter.Immediate.toScalar,
        LMUintTy.ptrLayout, LMUintTy.ptrTyId, LMUintTy.miriLayout, 
        scalarLayoutData, translateSizeBytes, show translateAlignBytes 4 = { pow2 := 2 } by decide,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, throw, throwThe,
        MonadExceptOf.throw, 
        show (Miri.ABI.Size.ofBytes 0x1000).bytes = 0x1000 from rfl,
        show Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes 0x1000) { pow2 := 2 } = .ok true by decide,
        show ((0x1000 : UInt64) == 0) = false from rfl,
        show ((0x1000 : UInt64) < 0x1000) ↔ False by decide,
        show (0x1000 : UInt64) - 0x1000 = UInt64.ofNat 0 from rfl,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, st0, hW]
    have hInj := hStoreM.symm.trans hEval
    injection hInj with _ hEq
  have hMask1 : st1.alloc.initializationMask = InitMask.new st1.alloc.byteSize true := by
    rw [hSt1Eq, hSz1]; exact hM1
  have hC : ∃ s1' ga1',
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_store" [.uint .u32]
          [.copy { local_ := 7, projection := [] },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1' ∧
      lookupGlobalAlloc s1'.memory.globals 100 = .some ga1' ∧
      lookupBorrow s1'.memory.borrows 100 = .none ∧
      get? s1'.frame.locals 0 = .some .uninit ∧
      hasProtectedWriteConflict s1'.memory.borrows s1'.memory.activeProtectors 0 .none .nil 0 0
        (length s1'.memory.callStack) = false ∧
      ga1'.allocId = 100 ∧ ga1'.align.bytes = 4 ∧
      evalTerminator s1'
        (callTerm "core::intrinsics::volatile_load" [.uint .u32]
          [.copy { local_ := 7, projection := [] }] { local_ := 0, projection := [] } (.some 2))
        (.some wBody) =
      evalRawPtrLoadCall true true s1'
        { defPath := "core::intrinsics::volatile_load", typeArgs := [.uint .u32] }
        wBody.localDecls wLayouts [.copy { local_ := 7, projection := [] }]
        [.ptr ⟨100, 0⟩ 8] s1'.frame.locals { local_ := 0, projection := [] } (.some 2) := by
    refine ⟨?s1', ?ga1', ?hE, ?hLu, ?hB, ?hL0, ?hP, ?hId, ?hAl, ?hT2⟩
    case hE => rfl
    case hLu => rfl
    case hB => rfl
    case hL0 => rfl
    case hP => rfl
    case hId => rfl
    case hAl => rfl
    case hT2 => rfl
  obtain ⟨s1', ga1', hE', hLu', hB1, hL01, hP1, hId1, hAl1, hT2Eq⟩ := hC
  have hEqS1 := hTerm1.symm.trans hE'
  injection hEqS1 with hEq1; injection hEq1 with hEq2; subst hEq2
  have hLu1' : lookupGlobalAlloc s1.memory.globals 100 = .some ga1 := hLu1
  rw [hLu1'] at hLu'; injection hLu' with hG; subst hG
  have hSt1Base : st1.baseAddr = 0x1000 ∧ st1.allocId = wAid100 := by
    rw [hSt1Eq]; exact ⟨rfl, rfl⟩
  have hSimLoad := (sim_volatile_load_intrinsics_eval .u32 s1 ga1 0
    { defPath := "core::intrinsics::volatile_load", typeArgs := [.uint .u32] }
    [.copy { local_ := 7, projection := [] }] 0 2 st1 true
    (by rw [hId1]; decide) (by simp [LMUintTy.width, hAl1]) (by rw [hSt1Base.1]; decide)
    (by rw [hSt1Base.1]; decide) (by rw [hId1]; exact hB1) (by rw [hId1]; exact hLu1)
    hRel1 hMask1 ⟨fun _ => ⟨_, hGa1Bytes⟩, fun h => by cases h⟩
    rfl rfl rfl ⟨.uninit, hL01, fun h => by cases h⟩ hP1).2.2.2 rfl
    (by rw [hGa1Bytes]; decide) rfl
  obtain ⟨s2, st2, msc, ds, hDs, hLoadT, hLoc2, hLoadM, hRet2, _, hScRel, hRel2⟩ := hSimLoad
  have hDsEq : ds = [0x42, 0, 0, 0] := by
    rw [hGa1Bytes] at hDs
    have hL : ds.map some = [some (0x42 : UInt8), some 0, some 0, some 0] := by
      rw [← hDs]; decide
    rcases ds with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hL
    rcases hL with ⟨rfl, rfl, rfl, rfl⟩; rfl
  have hVal42 : lmLeValue ds = 0x42 := by rw [hDsEq]; rfl
  rw [hVal42] at hLoc2 hScRel
  have hTerm2 : evalTerminator s1
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [.copy { local_ := 7, projection := [] }] { local_ := 0, projection := [] } (.some 2))
      (.some wBody) = MirStepNode.step s2 := by
    rw [hT2Eq]; simpa [hId1] using hLoadT
  exact ⟨a0, s1, s2, ga1, st1, st2, msc, hFrom, hRel0, hTerm1, hLu1, hTerm2, hLoc2,
    by simpa [st0] using hStoreM, hRel1, by simpa [hSt1Base.1, hSt1Base.2] using hLoadM,
    hRet2, hScRel, hRel2⟩

theorem w_immutable_static_write_ub :
    let h := volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64
    ∃ aRO : Allocation AnnealProv Unit,
      Allocation.fromBytes #[1, 0, 0, 0] lmAlign4 .Not = .ok aRO ∧
      RelGlobalAlloc wGa101 0x1000 wAid101 aRO ∧
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_store" [.uint .u32]
          [.copy { local_ := 11, projection := [] },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨7, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.fail .ub ∧
      Intrinsics.eval h () "volatile_store" #[]
        #[vgPtrOp annealTargetDataLayout .u32 wAid101 0x1000, vgUintOp .u32 7]
        (.ret vgUnitLayout) (some 1) ⟨aRO, wAid101, 0x1000, none, none⟩ =
        .error (.undefinedBehavior "write to read-only allocation") ⟨aRO, wAid101, 0x1000, none, none⟩ ∧
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨101, 0⟩ 8) },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0xAB, 1⟩) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.fail .ub ∧
      Intrinsics.eval h () "volatile_set_memory" #[]
        #[vgPtrOp annealTargetDataLayout .u8 wAid101 0x1000, vgU8Op 0xAB, vgUsizeOp annealTargetDataLayout 4]
        (.ret vgUnitLayout) (some 1) ⟨aRO, wAid101, 0x1000, none, none⟩ =
        .error (.undefinedBehavior "write to read-only allocation") ⟨aRO, wAid101, 0x1000, none, none⟩ := by
  dsimp only
  obtain ⟨aRO, hFrom, hMask0, hRel0⟩ := rel_wGa101
  let st0 : VolatileGlobalState := ⟨aRO, wAid101, 0x1000, none, none⟩
  have hSt := (sim_volatile_store_intrinsics_eval .u32 wState wGa101 0 7
    { defPath := "core::intrinsics::volatile_store", typeArgs := [.uint .u32] }
    [.copy { local_ := 11, projection := [] },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨7, 4⟩) }]
    1 1 st0 [1, 0, 0, 0] (by decide) (by decide) (by dsimp only [st0]; decide) (by dsimp only [st0]; decide) (by decide)
    rfl rfl rfl hRel0 hMask0 rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.1 rfl rfl
  have hSet := (sim_volatile_set_memory_intrinsics_eval .u8 wState wGa101 0 0xAB 4
    { defPath := "core::intrinsics::volatile_set_memory", typeArgs := [.uint .u8] }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨101, 0⟩ 8) },
     .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0xAB, 1⟩) },
     .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
    1 1 st0 [1, 0, 0, 0] (by decide) (by decide) rfl (by dsimp only [st0]; decide) rfl rfl rfl hRel0 hMask0
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.2.1 (by decide) (by decide) (by decide) rfl
  exact ⟨aRO, hFrom, hRel0, hSt.1, by simpa [st0] using hSt.2, hSet.1, by simpa [st0] using hSet.2⟩

theorem w_volatile_copy_overlap_and_nonoverlapping_ub :
    let h := volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64
    let srcOp := vgPtrOp annealTargetDataLayout .u8 wAid102 0x1000
    let dstOp := vgPtrOp annealTargetDataLayout .u8 wAid102 0x1002
    let cntOp := vgUsizeOp annealTargetDataLayout 4
    ∃ (a0 : Allocation AnnealProv Unit) (s1 : MachineState) (ga1 : CapturedAllocation)
      (st1 : VolatileGlobalState),
      Allocation.fromBytes #[1, 2, 3, 4, 5, 6, 7, 8] lmAlign4 .Mut = .ok a0 ∧
      RelGlobalAlloc wGa102 0x1000 wAid102 a0 ∧
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
           .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      lookupGlobalAlloc s1.memory.globals 102 = .some ga1 ∧
      ga1.bytes = [some 1, some 2, some 1, some 2, some 3, some 4, some 7, some 8] ∧
      Intrinsics.copyWith h.memory () srcOp dstOp cntOp false ⟨a0, wAid102, 0x1000, none, none⟩ = .ok () st1 ∧
      RelGlobalAlloc ga1 st1.baseAddr st1.allocId st1.alloc ∧
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
           .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.fail .ub ∧
      Intrinsics.copyWith h.memory () srcOp dstOp cntOp true ⟨a0, wAid102, 0x1000, none, none⟩ =
        .error (.undefinedBehavior "copy_nonoverlapping ranges overlap") ⟨a0, wAid102, 0x1000, none, none⟩ := by
  dsimp only
  obtain ⟨a0, hFrom, hMask0, hRel0⟩ := rel_wGa102
  let st0 : VolatileGlobalState := ⟨a0, wAid102, 0x1000, none, none⟩
  have hSimFalse := (sim_volatile_copy_copyWith .u8 false wState wGa102 0 2 4
    { defPath := "core::intrinsics::volatile_copy_memory", typeArgs := [.uint .u8] }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
     .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
     .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
    1 1 st0 [1, 2, 3, 4, 5, 6, 7, 8] (by decide) (by decide) (by dsimp only [st0]; decide) (by dsimp only [st0]; decide) (by dsimp only [st0]; decide)
    rfl rfl rfl hRel0 hMask0 rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.2.2.2.2.2
    rfl rfl (by decide) (by decide) (by decide) (by decide) rfl (Or.inl rfl)
  obtain ⟨s1, ga1, st1, hCopyT, hLu1, hGa1B, hCopyM, hRel1⟩ := hSimFalse
  have hSimTrue := (sim_volatile_copy_copyWith .u8 true wState wGa102 0 2 4
    { defPath := "core::intrinsics::volatile_copy_nonoverlapping_memory", typeArgs := [.uint .u8] }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
     .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
     .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
    1 1 st0 [1, 2, 3, 4, 5, 6, 7, 8] (by decide) (by decide) (by dsimp only [st0]; decide) (by dsimp only [st0]; decide) (by dsimp only [st0]; decide)
    rfl rfl rfl hRel0 hMask0 rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.2.2.2.2.1
    rfl rfl (by decide) (by decide) (by decide) (by decide) rfl rfl ⟨by decide, by decide⟩
  exact ⟨a0, s1, ga1, st1, hFrom, hRel0, hCopyT, hLu1, by rw [hGa1B]; decide,
    by simpa [st0] using hCopyM, hRel1, hSimTrue.1, by simpa [st0] using hSimTrue.2⟩

theorem w_volatile_set_and_isize_overflow_ub :
    let h := volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64
    ∃ (a0 : Allocation AnnealProv Unit) (s1 : MachineState) (ga1 : CapturedAllocation)
      (st1 : VolatileGlobalState),
      Allocation.fromBytes #[0, 0, 0, 0] lmAlign4 .Mut = .ok a0 ∧
      RelGlobalAlloc wGa100 0x1000 wAid100 a0 ∧
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨100, 0⟩ 8) },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0xAB, 1⟩) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      lookupGlobalAlloc s1.memory.globals 100 = .some ga1 ∧
      ga1.bytes = [some 0xAB, some 0xAB, some 0xAB, some 0xAB] ∧
      Intrinsics.eval h () "volatile_set_memory" #[]
        #[vgPtrOp annealTargetDataLayout .u8 wAid100 0x1000, vgU8Op 0xAB, vgUsizeOp annealTargetDataLayout 4]
        (.ret vgUnitLayout) (some 1) ⟨a0, wAid100, 0x1000, none, none⟩ = .ok true st1 ∧
      RelGlobalAlloc ga1 st1.baseAddr st1.allocId st1.alloc ∧
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
          [.copy { local_ := 7, projection := [] },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨2 ^ 62, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.fail .ub ∧
      Intrinsics.eval h () "volatile_set_memory" #[]
        #[vgPtrOp annealTargetDataLayout .u32 wAid100 0x1000, vgU8Op 0,
          vgUsizeOp annealTargetDataLayout (UInt64.ofNat (2 ^ 62))]
        (.ret vgUnitLayout) (some 1) ⟨a0, wAid100, 0x1000, none, none⟩ =
        .error (.undefinedBehavior "overflow computing total size of write_bytes") ⟨a0, wAid100, 0x1000, none, none⟩ ∧
      evalTerminator wState32
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
          [.copy { local_ := 1, projection := [] },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 4 }, val := .scalar (.int ⟨2 ^ 30, 4⟩) }]
          { local_ := 0, projection := [] } (.some 1))
        (.some wBody32) = MirStepNode.fail .ub ∧
      IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes 4) (UInt64.ofNat (2 ^ 30)) lmIsizeMax32 = none ∧
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.fail .ub ∧
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.fail .ub ∧
      Intrinsics.copyWith h.memory ()
        (vgPtrOp annealTargetDataLayout .u32 wAid100 0x1001)
        (vgPtrOp annealTargetDataLayout .u32 wAid100 0x1000)
        (vgUsizeOp annealTargetDataLayout 0) false ⟨a0, wAid100, 0x1000, none, none⟩ =
        .error (.undefinedBehavior "misaligned pointer") ⟨a0, wAid100, 0x1000, none, none⟩ ∧
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨1, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.fail .ub ∧
      Intrinsics.eval h () "volatile_set_memory" #[]
        #[vgRawAddrOp annealTargetDataLayout .u32 0, vgU8Op 0, vgUsizeOp annealTargetDataLayout 1]
        (.ret vgUnitLayout) (some 1) ⟨a0, wAid100, 0x1000, none, none⟩ =
        .error (.undefinedBehavior "null pointer in write_bytes") ⟨a0, wAid100, 0x1000, none, none⟩ ∧
      Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout32 lmIsizeMax32) () "volatile_set_memory" #[]
        #[vgPtrOp annealTargetDataLayout32 .u32 wAid100 0x1000, vgU8Op 0,
          vgUsizeOp annealTargetDataLayout32 (UInt64.ofNat (2 ^ 30))]
        (.ret vgUnitLayout) (some 1) ⟨a0, wAid100, 0x1000, none, none⟩ =
        .error (.undefinedBehavior "overflow computing total size of write_bytes") ⟨a0, wAid100, 0x1000, none, none⟩ := by
  dsimp only
  obtain ⟨a0, hFrom, hMask0, hRel0⟩ := rel_wGa100
  let st0 : VolatileGlobalState := ⟨a0, wAid100, 0x1000, none, none⟩
  have hSimFill := (sim_volatile_set_memory_intrinsics_eval .u8 wState wGa100 0 0xAB 4
    { defPath := "core::intrinsics::volatile_set_memory", typeArgs := [.uint .u8] }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨100, 0⟩ 8) },
     .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0xAB, 1⟩) },
     .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
    1 1 st0 [0, 0, 0, 0] (by decide) (by decide) rfl (by dsimp only [st0]; decide) rfl rfl rfl hRel0 hMask0
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).2.2.2.2 (by decide) (by decide) (by decide) rfl
  obtain ⟨s1, ga1, st1, hFillT, hLu1, hGa1B, hFillM, _, hRel1⟩ := hSimFill
  have hSimOv64 := (sim_volatile_set_memory_intrinsics_eval .u32 wState wGa100 0 0 (UInt64.ofNat (2 ^ 62))
    { defPath := "core::intrinsics::volatile_set_memory", typeArgs := [.uint .u32] }
    [.copy { local_ := 7, projection := [] },
     .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
     .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨2 ^ 62, 8⟩) }]
    1 1 st0 [0, 0, 0, 0] (by decide) (by decide) rfl (by dsimp only [st0]; decide) rfl rfl rfl hRel0 hMask0
    rfl rfl rfl ⟨.uninit, rfl, fun h => by cases h⟩ rfl).1 (by decide)
  have hSimOv32 := sim_volatile_set_memory_isize_overflow_32 .u32 wState32 100 0 0 (UInt64.ofNat (2 ^ 30))
    { defPath := "core::intrinsics::volatile_set_memory", typeArgs := [.uint .u32] }
    [.copy { local_ := 1, projection := [] },
     .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
     .constant { ty := { kind := .uint .usize, layoutIdx := 4 }, val := .scalar (.int ⟨2 ^ 30, 4⟩) }]
    0 1 st0 (by decide) (by decide) (by decide) rfl rfl
  have hZeroM := miri_copyWith_zero_count_misaligned_and_null_ub st0 false 0x1001 0x1000
  exact ⟨a0, s1, ga1, st1, hFrom, hRel0, hFillT, hLu1, by rw [hGa1B]; decide,
    by simpa [st0] using hFillM, hRel1, hSimOv64.1, by simpa [st0] using hSimOv64.2,
    hSimOv32.1, rfl, rfl, rfl, hZeroM.1 (by decide), rfl, hZeroM.2.2.2.2,
    by simpa [st0] using hSimOv32.2⟩

/-- End-to-end Tree Borrows UB witness explicitly linking the 3 borrow entries in `wState.memory.borrows`
(tag 1 `.disabled`, tag 2 `.frozen` protected, tag 3 `.unique`) to unmodified `Miri.TreeBorrows`
through `RelBorrowNode` and `rawPtr_tb_access_ub_correspondence` (which instantiates
`TreeBorrowsRel.nodeAccess_locationState_simulation`), deriving BOTH `readRawPtrEndpointBytes` /
`writeRawPtrEndpointBytes` UB AND `evalTerminator` UB alongside Miri `LocationState.performAccess = .Error`! -/
theorem w_tb_disabled_frozen_protector_ub :
    (∃ b1 b2 b3,
      lookupBorrow wState.memory.borrows 1 = .some b1 ∧ b1.perm = .disabled ∧
      lookupBorrow wState.memory.borrows 2 = .some b2 ∧ b2.perm = .frozen ∧ b2.protector = .some 9 ∧
      lookupBorrow wState.memory.borrows 3 = .some b3 ∧ b3.perm = .unique ∧
      RelBorrowNode b1 wState.memory.activeProtectors ⟨.Disabled, true, .None⟩ false ∧
      RelBorrowNode b2 wState.memory.activeProtectors ⟨.Frozen, true, .None⟩ true ∧
      RelBorrowNode b3 wState.memory.activeProtectors ⟨.Unique, true, .None⟩ false ∧
      readRawPtrEndpointBytes wState wState.frame.locals wBody.localDecls wLayouts ⟨1, 0⟩ 1 = .ub ∧
      (∃ st err, Miri.TreeBorrows.Tree.LocationState.performAccess ⟨.Disabled, true, .None⟩ .Read .LocalAccess false = .Error st err) ∧
      writeRawPtrEndpointBytes wState wState.frame.locals wBody.localDecls wLayouts ⟨2, 0⟩ [.init 9 none] = .ub ∧
      (∃ st err, Miri.TreeBorrows.Tree.LocationState.performAccess ⟨.Frozen, true, .None⟩ .Write .LocalAccess true = .Error st err) ∧
      writeRawPtrEndpointBytes wState wState.frame.locals wBody.localDecls wLayouts ⟨3, 0⟩ [.init 9 none] = .ub ∧
      (∃ trB, Miri.TreeBorrows.Tree.LocationState.performAccess ⟨.Unique, true, .None⟩ .Write .LocalAccess false =
        .Success ⟨.Unique, true, .None⟩ trB) ∧
      (∃ st err, Miri.TreeBorrows.Tree.LocationState.performAccess ⟨.Frozen, true, .None⟩ .Write .ForeignAccess true = .Error st err) ∧
      -- Arm 4 (Frozen local read -> SUCCESS on BOTH Trusted and Miri preserving post-state RelBorrowNode)
      (∃ bs' b2' loc' tr,
        readRawPtrEndpointBytes wState wState.frame.locals wBody.localDecls wLayouts ⟨2, 0⟩ 1 =
          .ok (bs', [.init 1 none]) ∧
        lookupBorrow bs' 2 = .some b2' ∧
        Miri.TreeBorrows.Tree.LocationState.performAccess ⟨.Frozen, true, .None⟩ .Read .LocalAccess true =
          .Success loc' tr ∧
        RelBorrowNode b2' wState.memory.activeProtectors loc' true)) ∧
    evalTerminator wState
      (callTerm "core::ptr::read_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨1, 0⟩ 8) }]
        { local_ := 13, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      (callTerm "core::ptr::write_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨2, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      (callTerm "core::ptr::write_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ sRd bs4 b2' loc' tr,
      readRawPtrEndpointBytes wState wState.frame.locals wBody.localDecls wLayouts ⟨2, 0⟩ 1 =
        .ok (bs4, [.init 1 none]) ∧
      lookupBorrow bs4 2 = .some b2' ∧
      evalTerminator wState
        (callTerm "core::ptr::read_unaligned" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨2, 0⟩ 8) }]
          { local_ := 13, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step sRd ∧
      sRd.memory.borrows = bs4 ∧
      get? sRd.frame.locals 13 = .some (.init (.scalar ⟨1, 1⟩)) ∧
      Miri.TreeBorrows.Tree.LocationState.performAccess ⟨.Frozen, true, .None⟩ .Read .LocalAccess true =
        .Success loc' tr ∧
      RelBorrowNode b2' sRd.memory.activeProtectors loc' true) ∧
    -- Arm 5 (Unique local write on synthetic single-borrow unprotected state `sUniq` -> SUCCESS on BOTH Trusted and Miri,
    -- lifting `h5` to `evalTerminator` with `sWr.memory = mem5`, byte 0 = 9 in local 6, and post-state `RelBorrowNode`)
    (let b3 : BorrowEntry :=
       { tag := 3, targetLocal := 6, targetProjection := [], perm := .unique,
         rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false }
     let sUniq : MachineState := { wState with memory := { wState.memory with borrows := [b3], activeProtectors := [] } }
     ∃ sWr locs5 mem5 b3' loc' tr,
       writeRawPtrEndpointBytes sUniq sUniq.frame.locals wBody.localDecls wLayouts ⟨3, 0⟩ [.init 9 none] =
         .ok (locs5, mem5) ∧
       lookupBorrow mem5.borrows 3 = .some b3' ∧
       evalTerminator sUniq
         (callTerm "core::ptr::write_unaligned" [.uint .u8]
           [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
            .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
           { local_ := 1, projection := [] } (.some 1))
         (.some wBody) = MirStepNode.step sWr ∧
       sWr.memory = mem5 ∧
       get? sWr.frame.locals 6 = .some (.init (.aggregate 0
         [.scalar ⟨9, 1⟩, .scalar ⟨2, 1⟩, .scalar ⟨3, 1⟩, .scalar ⟨4, 1⟩,
          .scalar ⟨5, 1⟩, .scalar ⟨6, 1⟩, .scalar ⟨7, 1⟩, .scalar ⟨8, 1⟩])) ∧
       Miri.TreeBorrows.Tree.LocationState.performAccess ⟨.Unique, true, .None⟩ .Write .LocalAccess false =
         .Success loc' tr ∧
       RelBorrowNode b3' mem5.activeProtectors loc' false) := by
  let b1 : BorrowEntry :=
    { tag := 1, targetLocal := 6, targetProjection := [], perm := .disabled,
      rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false }
  let b2 : BorrowEntry :=
    { tag := 2, targetLocal := 6, targetProjection := [], perm := .frozen,
      rangeOffset := 0, rangeLen := 8, protector := .some 9,
      targetFrameDepth := 0, allocDead := false }
  let b3 : BorrowEntry :=
    { tag := 3, targetLocal := 6, targetProjection := [], perm := .unique,
      rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false }
  have hEp1 : ∃ ep, resolveLiveMemEndpoint wState wState.frame.locals wBody.localDecls wLayouts ⟨1, 0⟩ = .ok ep ∧
      ep.borrow? = .some (1, b1) ∧ endpointAccessCheck ep 1 = .ok () := ⟨_, rfl, rfl, rfl⟩
  obtain ⟨ep1, hRes1, hBor1, hChk1⟩ := hEp1
  have hEp2 : ∃ ep, resolveLiveMemEndpoint wState wState.frame.locals wBody.localDecls wLayouts ⟨2, 0⟩ = .ok ep ∧
      ep.borrow? = .some (2, b2) ∧ endpointAccessCheck ep 1 = .ok () ∧ rawPtrEndpointWritable ep = true ∧
      hasTreeReadUB wState.memory.borrows wState.memory.borrows wState.memory.activeProtectors
        b2.targetLocal (.some 2)
        (normalizeAccessBorrowProj ep.targetDecls ep.targetLayouts b2.targetLocal b2.targetProjection)
        ep.effOff 1 b2.targetFrameDepth = false ∧
      readRootAbstractBytes wState.memory ep =
        .some [.init 1 none, .init 2 none, .init 3 none, .init 4 none, .init 5 none, .init 6 none, .init 7 none, .init 8 none] ∧
      sliceAbstractBytes
        [.init 1 none, .init 2 none, .init 3 none, .init 4 none, .init 5 none, .init 6 none, .init 7 none, .init 8 none]
        ep.effOff 1 = .some [.init 1 none] := ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨ep2, hRes2, hBor2, hChk2, hWr2, hNoUb2, hRoot2, hSlice2⟩ := hEp2
  have hEp3 : ∃ ep, resolveLiveMemEndpoint wState wState.frame.locals wBody.localDecls wLayouts ⟨3, 0⟩ = .ok ep ∧
      ep.borrow? = .some (3, b3) ∧ endpointAccessCheck ep 1 = .ok () ∧ rawPtrEndpointWritable ep = true ∧
      borrowEntryOverlapsWrite b2
        (normalizeAccessBorrowProj ep.targetDecls ep.targetLayouts b3.targetLocal b3.targetProjection)
        ep.effOff 1 = true := ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨ep3, hRes3, hBor3, hChk3, hWr3, hOv3⟩ := hEp3
  have hRel1 : RelBorrowNode b1 wState.memory.activeProtectors ⟨.Disabled, true, .None⟩ false := ⟨rfl, rfl, rfl⟩
  have hRel2 : RelBorrowNode b2 wState.memory.activeProtectors ⟨.Frozen, true, .None⟩ true := ⟨rfl, rfl, rfl⟩
  have hRel3 : RelBorrowNode b3 wState.memory.activeProtectors ⟨.Unique, true, .None⟩ false := ⟨rfl, rfl, rfl⟩
  have h1 := (rawPtr_tb_access_ub_correspondence wState wState.frame.locals wBody.localDecls wLayouts 1 0 ep1 b1 hRes1 hBor1).1
    1 ⟨.Disabled, true, .None⟩ false hChk1 hRel1 rfl
  have h2 := (rawPtr_tb_access_ub_correspondence wState wState.frame.locals wBody.localDecls wLayouts 2 0 ep2 b2 hRes2 hBor2).2.1
    [.init 9 none] ⟨.Frozen, true, .None⟩ true hChk2 hWr2 hRel2 rfl
  have h3 := (rawPtr_tb_access_ub_correspondence wState wState.frame.locals wBody.localDecls wLayouts 3 0 ep3 b3 hRes3 hBor3).2.2.1
    [.init 9 none] b1 b2 [b3] ⟨.Unique, true, .None⟩ false b2 ⟨.Frozen, true, .None⟩
    hChk3 hWr3 rfl (by decide) rfl hRel3 (by simp [wState, b2]) rfl rfl hRel2 rfl rfl hOv3
  have h4 := (rawPtr_tb_access_ub_correspondence wState wState.frame.locals wBody.localDecls wLayouts 2 0 ep2 b2 hRes2 hBor2).2.2.2.1
    1 ⟨.Frozen, true, .None⟩ true
    [.init 1 none, .init 2 none, .init 3 none, .init 4 none, .init 5 none, .init 6 none, .init 7 none, .init 8 none]
    [.init 1 none] hChk2 hRel2 rfl hNoUb2 hRoot2 hSlice2
  obtain ⟨bs4, b2', loc4', tr4, hRd4, hLu4, hMiri4, hRel4'⟩ := h4
  let sUniq : MachineState := { wState with memory := { wState.memory with borrows := [b3], activeProtectors := [] } }
  have hEp5 : ∃ ep locs' mem', resolveLiveMemEndpoint sUniq sUniq.frame.locals wBody.localDecls wLayouts ⟨3, 0⟩ = .ok ep ∧
      ep.borrow? = .some (3, b3) ∧ endpointAccessCheck ep 1 = .ok () ∧ rawPtrEndpointWritable ep = true ∧
      readRootAbstractBytes
        { sUniq.memory with borrows := (invalidateConflictingBorrowsAtProj [b3] b3.targetLocal (.some 3)
            (normalizeAccessBorrowProj ep.targetDecls ep.targetLayouts b3.targetLocal b3.targetProjection)
            ep.effOff 1 b3.targetFrameDepth) } ep =
        .some [.init 1 none, .init 2 none, .init 3 none, .init 4 none, .init 5 none, .init 6 none, .init 7 none, .init 8 none] ∧
      writeAbstractBytesAt
        [.init 1 none, .init 2 none, .init 3 none, .init 4 none, .init 5 none, .init 6 none, .init 7 none, .init 8 none]
        ep.effOff [.init 9 none] =
        .some [.init 9 none, .init 2 none, .init 3 none, .init 4 none, .init 5 none, .init 6 none, .init 7 none, .init 8 none] ∧
      commitRootAbstractBytes
        { sUniq.memory with borrows := (invalidateConflictingBorrowsAtProj [b3] b3.targetLocal (.some 3)
            (normalizeAccessBorrowProj ep.targetDecls ep.targetLayouts b3.targetLocal b3.targetProjection)
            ep.effOff 1 b3.targetFrameDepth) }
        sUniq.frame.locals ep
        [.init 9 none, .init 2 none, .init 3 none, .init 4 none, .init 5 none, .init 6 none, .init 7 none, .init 8 none] =
        .ok (locs', mem') :=
    ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨ep5, locs5, mem5, hRes5, hBor5, hChk5, hWr5, hRoot5, hWrAt5, hCommit5⟩ := hEp5
  have hRel5 : RelBorrowNode b3 sUniq.memory.activeProtectors ⟨.Unique, true, .None⟩ false := ⟨rfl, rfl, rfl⟩
  have h5 := (rawPtr_tb_access_ub_correspondence sUniq sUniq.frame.locals wBody.localDecls wLayouts 3 0 ep5 b3 hRes5 hBor5).2.2.2.2
    [.init 9 none] ⟨.Unique, true, .None⟩ false
    [.init 1 none, .init 2 none, .init 3 none, .init 4 none, .init 5 none, .init 6 none, .init 7 none, .init 8 none]
    [.init 9 none, .init 2 none, .init 3 none, .init 4 none, .init 5 none, .init 6 none, .init 7 none, .init 8 none]
    locs5 mem5 hChk5 hWr5 hRel5 rfl rfl rfl hRoot5 hWrAt5 hCommit5
  obtain ⟨hWr5T, b3', loc5', tr5, hLu5, hMiri5, hRel5'⟩ := h5
  have hLift1 : evalTerminator wState
      (callTerm "core::ptr::read_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨1, 0⟩ 8) }]
        { local_ := 13, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub := by
    have hD : evalTerminator wState
        (callTerm "core::ptr::read_unaligned" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨1, 0⟩ 8) }]
          { local_ := 13, projection := [] } (.some 1))
        (.some wBody) =
      evalRawPtrLoadCall false false wState
        { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u8] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨1, 0⟩ 8) }]
        [.ptr ⟨1, 0⟩ 8] wState.frame.locals { local_ := 13, projection := [] } (.some 1) := rfl
    rw [hD]; unfold evalRawPtrLoadCall
    simp only [show isNullThinPtr wState.memory (layoutPointerBytes wLayouts) (.ptr ⟨1, 0⟩ 8) = .some false from rfl,
      show resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨1, 0⟩ 8) }]
        (.uint .u8) = { kind := .uint .u8, layoutIdx := 1 } from rfl,
      show isUninhabitedTy wBody.localDecls wLayouts 8
        { kind := .uint .u8, layoutIdx := 1 } = false from rfl,
      show resolveRawPtrElemLayout? wBody.localDecls wLayouts (.uint .u8)
        { kind := .uint .u8, layoutIdx := 1 } = .some (1, 1) from rfl,
      show Nat.ble 1 (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1) = true from rfl,
      show Nat.beq 1 0 = false from rfl, Bool.not_false,
      show checkRawPtrAccessAligned wState wState.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨1, 0⟩ 8) 1 true = .ok () from rfl,
      show rawPtrIntAddrAccessStep? false wState.memory (layoutPointerBytes wLayouts) (.ptr ⟨1, 0⟩ 8) = .none from rfl,
      h1.1]
  have hLift2 : evalTerminator wState
      (callTerm "core::ptr::write_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨2, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub := by
    have hD : evalTerminator wState
        (callTerm "core::ptr::write_unaligned" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨2, 0⟩ 8) },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) =
      evalRawPtrStoreCall false false wState
        { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u8] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨2, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        [.ptr ⟨2, 0⟩ 8, .scalar ⟨9, 1⟩] wState.frame.locals { local_ := 1, projection := [] } (.some 1) := rfl
    rw [hD]; unfold evalRawPtrStoreCall
    simp only [show isNullThinPtr wState.memory (layoutPointerBytes wLayouts) (.ptr ⟨2, 0⟩ 8) = .some false from rfl,
      show resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨2, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        (.uint .u8) = { kind := .uint .u8, layoutIdx := 1 } from rfl,
      show isUninhabitedTy wBody.localDecls wLayouts 8
        { kind := .uint .u8, layoutIdx := 1 } = false from rfl,
      show resolveRawPtrElemLayout? wBody.localDecls wLayouts (.uint .u8)
        { kind := .uint .u8, layoutIdx := 1 } = .some (1, 1) from rfl,
      show Nat.ble 1 (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1) = true from rfl,
      show Nat.beq 1 0 = false from rfl, Bool.not_false,
      show encodeRawPtrStoreValue wState.memory wBody.localDecls wLayouts
        { kind := .uint .u8, layoutIdx := 1 } 1 (.scalar ⟨9, 1⟩) = .ok [.init 9 none] from rfl,
      show checkRawPtrAccessAligned wState wState.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨2, 0⟩ 8) 1 true = .ok () from rfl,
      show rawPtrIntAddrAccessStep? false wState.memory (layoutPointerBytes wLayouts) (.ptr ⟨2, 0⟩ 8) = .none from rfl,
      h2.1]
  have hLift3 : evalTerminator wState
      (callTerm "core::ptr::write_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub := by
    have hD : evalTerminator wState
        (callTerm "core::ptr::write_unaligned" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) =
      evalRawPtrStoreCall false false wState
        { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u8] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        [.ptr ⟨3, 0⟩ 8, .scalar ⟨9, 1⟩] wState.frame.locals { local_ := 1, projection := [] } (.some 1) := rfl
    rw [hD]; unfold evalRawPtrStoreCall
    simp only [show isNullThinPtr wState.memory (layoutPointerBytes wLayouts) (.ptr ⟨3, 0⟩ 8) = .some false from rfl,
      show resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        (.uint .u8) = { kind := .uint .u8, layoutIdx := 1 } from rfl,
      show isUninhabitedTy wBody.localDecls wLayouts 8
        { kind := .uint .u8, layoutIdx := 1 } = false from rfl,
      show resolveRawPtrElemLayout? wBody.localDecls wLayouts (.uint .u8)
        { kind := .uint .u8, layoutIdx := 1 } = .some (1, 1) from rfl,
      show Nat.ble 1 (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1) = true from rfl,
      show Nat.beq 1 0 = false from rfl, Bool.not_false,
      show encodeRawPtrStoreValue wState.memory wBody.localDecls wLayouts
        { kind := .uint .u8, layoutIdx := 1 } 1 (.scalar ⟨9, 1⟩) = .ok [.init 9 none] from rfl,
      show checkRawPtrAccessAligned wState wState.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨3, 0⟩ 8) 1 true = .ok () from rfl,
      show rawPtrIntAddrAccessStep? false wState.memory (layoutPointerBytes wLayouts) (.ptr ⟨3, 0⟩ 8) = .none from rfl,
      h3.1]
  have hLift4 : ∃ sRd,
      evalTerminator wState
        (callTerm "core::ptr::read_unaligned" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨2, 0⟩ 8) }]
          { local_ := 13, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step sRd ∧
      sRd.memory.borrows = bs4 ∧
      sRd.memory.activeProtectors = wState.memory.activeProtectors ∧
      get? sRd.frame.locals 13 = .some (.init (.scalar ⟨1, 1⟩)) := by
    have hD : evalTerminator wState
        (callTerm "core::ptr::read_unaligned" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨2, 0⟩ 8) }]
          { local_ := 13, projection := [] } (.some 1))
        (.some wBody) =
      evalRawPtrLoadCall false false wState
        { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u8] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨2, 0⟩ 8) }]
        [.ptr ⟨2, 0⟩ 8] wState.frame.locals { local_ := 13, projection := [] } (.some 1) := rfl
    have hRd4C : ∃ bs4c sRd,
        readRawPtrEndpointBytes wState wState.frame.locals wBody.localDecls wLayouts ⟨2, 0⟩ 1 =
          .ok (bs4c, [.init 1 none]) ∧
        let memAfterRead := { wState.memory with borrows := bs4c }
        decodeRawPtrLoadValue wState.memory wBody.localDecls wLayouts { kind := .uint .u8, layoutIdx := 1 }
          [.init 1 none] = .ok (.scalar ⟨1, 1⟩) ∧
        writeRawPtrIntrinsicReturn { wState with memory := memAfterRead } wBody.localDecls wLayouts
          wState.frame.locals { local_ := 13, projection := [] } (.some 1) (.scalar ⟨1, 1⟩) =
          MirStepNode.step sRd ∧
        sRd.memory.borrows = bs4c ∧
        sRd.memory.activeProtectors = wState.memory.activeProtectors ∧
        get? sRd.frame.locals 13 = .some (.init (.scalar ⟨1, 1⟩)) :=
      ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨bs4c, sRd, hRd4cEq, hDec4c, hRet4c, hBor4c, hProt4c, hLoc13c⟩ := hRd4C
    have hPair := hRd4.symm.trans hRd4cEq
    injection hPair with hPairEq
    have hBsEq : bs4 = bs4c := congrArg Prod.fst hPairEq
    refine ⟨sRd, ?_, by rw [hBsEq]; exact hBor4c, hProt4c, hLoc13c⟩
    rw [hD]; unfold evalRawPtrLoadCall
    simp only [show isNullThinPtr wState.memory (layoutPointerBytes wLayouts) (.ptr ⟨2, 0⟩ 8) = .some false from rfl,
      show resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨2, 0⟩ 8) }]
        (.uint .u8) = { kind := .uint .u8, layoutIdx := 1 } from rfl,
      show isUninhabitedTy wBody.localDecls wLayouts 8
        { kind := .uint .u8, layoutIdx := 1 } = false from rfl,
      show resolveRawPtrElemLayout? wBody.localDecls wLayouts (.uint .u8)
        { kind := .uint .u8, layoutIdx := 1 } = .some (1, 1) from rfl,
      show Nat.ble 1 (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1) = true from rfl,
      show Nat.beq 1 0 = false from rfl, Bool.not_false,
      show checkRawPtrAccessAligned wState wState.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨2, 0⟩ 8) 1 true = .ok () from rfl,
      show rawPtrIntAddrAccessStep? false wState.memory (layoutPointerBytes wLayouts) (.ptr ⟨2, 0⟩ 8) = .none from rfl,
      hRd4, hBsEq, hDec4c, hRet4c]
  obtain ⟨sRd, hTerm4, hRdBor4, hRdProt4, hRdLoc4⟩ := hLift4
  have hLift5 : ∃ sWr,
      evalTerminator sUniq
        (callTerm "core::ptr::write_unaligned" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step sWr ∧
      sWr.memory = mem5 ∧
      get? sWr.frame.locals 6 = .some (.init (.aggregate 0
        [.scalar ⟨9, 1⟩, .scalar ⟨2, 1⟩, .scalar ⟨3, 1⟩, .scalar ⟨4, 1⟩,
         .scalar ⟨5, 1⟩, .scalar ⟨6, 1⟩, .scalar ⟨7, 1⟩, .scalar ⟨8, 1⟩])) := by
    have hD : evalTerminator sUniq
        (callTerm "core::ptr::write_unaligned" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) =
      evalRawPtrStoreCall false false sUniq
        { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u8] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        [.ptr ⟨3, 0⟩ 8, .scalar ⟨9, 1⟩] sUniq.frame.locals { local_ := 1, projection := [] } (.some 1) := rfl
    have hWr5C : ∃ locs5c mem5c sWr,
        writeRawPtrEndpointBytes sUniq sUniq.frame.locals wBody.localDecls wLayouts ⟨3, 0⟩ [.init 9 none] =
          .ok (locs5c, mem5c) ∧
        writeRawPtrIntrinsicReturn { sUniq with memory := mem5c } wBody.localDecls wLayouts locs5c
          { local_ := 1, projection := [] } (.some 1) .unit = MirStepNode.step sWr ∧
        sWr.memory = mem5c ∧
        get? sWr.frame.locals 6 = .some (.init (.aggregate 0
          [.scalar ⟨9, 1⟩, .scalar ⟨2, 1⟩, .scalar ⟨3, 1⟩, .scalar ⟨4, 1⟩,
           .scalar ⟨5, 1⟩, .scalar ⟨6, 1⟩, .scalar ⟨7, 1⟩, .scalar ⟨8, 1⟩])) :=
      ⟨_, _, _, rfl, rfl, rfl, rfl⟩
    obtain ⟨locs5c, mem5c, sWr, hWr5cEq, hRet5c, hMem5c, hLoc6c⟩ := hWr5C
    have hPair := hWr5T.symm.trans hWr5cEq
    injection hPair with hPairEq
    have hLocsEq : locs5 = locs5c := congrArg Prod.fst hPairEq
    have hMemEq : mem5 = mem5c := congrArg Prod.snd hPairEq
    refine ⟨sWr, ?_, by rw [hMemEq]; exact hMem5c, hLoc6c⟩
    rw [hD]; unfold evalRawPtrStoreCall
    simp only [show isNullThinPtr sUniq.memory (layoutPointerBytes wLayouts) (.ptr ⟨3, 0⟩ 8) = .some false from rfl,
      show resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        (.uint .u8) = { kind := .uint .u8, layoutIdx := 1 } from rfl,
      show isUninhabitedTy wBody.localDecls wLayouts 8
        { kind := .uint .u8, layoutIdx := 1 } = false from rfl,
      show resolveRawPtrElemLayout? wBody.localDecls wLayouts (.uint .u8)
        { kind := .uint .u8, layoutIdx := 1 } = .some (1, 1) from rfl,
      show Nat.ble 1 (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1) = true from rfl,
      show Nat.beq 1 0 = false from rfl, Bool.not_false,
      show encodeRawPtrStoreValue sUniq.memory wBody.localDecls wLayouts
        { kind := .uint .u8, layoutIdx := 1 } 1 (.scalar ⟨9, 1⟩) = .ok [.init 9 none] from rfl,
      show checkRawPtrAccessAligned sUniq sUniq.frame.locals wBody.localDecls wLayouts
        (.ptr ⟨3, 0⟩ 8) 1 true = .ok () from rfl,
      show rawPtrIntAddrAccessStep? false sUniq.memory (layoutPointerBytes wLayouts) (.ptr ⟨3, 0⟩ 8) = .none from rfl,
      hWr5T, hLocsEq, hMemEq, hRet5c]
  obtain ⟨sWr, hTerm5, hWrMem5, hWrLoc5⟩ := hLift5
  exact ⟨⟨b1, b2, b3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hRel1, hRel2, hRel3,
    h1.1, h1.2, h2.1, h2.2, h3.1, h3.2.1, h3.2.2, ⟨bs4, b2', loc4', tr4, hRd4, hLu4, hMiri4, hRel4'⟩⟩,
    hLift1, hLift2, hLift3,
    ⟨sRd, bs4, b2', loc4', tr4, hRd4, hLu4, hTerm4, hRdBor4, hRdLoc4, hMiri4, by rw [hRdProt4]; exact hRel4'⟩,
    ⟨sWr, locs5, mem5, b3', loc5', tr5, hWr5T, hLu5, hTerm5, hWrMem5, hWrLoc5, hMiri5, hRel5'⟩⟩

theorem w_maybeuninit_partial_init_union :
    ∃ (a0 a1 : Allocation AnnealProv Unit) (s1 : MachineState),
      Allocation.fromBytes #[0x42, 0, 0, 0] lmAlign4 .Mut = .ok a0 ∧
      Allocation.writeUninit (allocRange (Miri.ABI.Size.ofBytes 1) (Miri.ABI.Size.ofBytes 3))
        (Miri.ABI.Size.ofBytes 8) a0 = .ok () a1 ∧
      lookupGlobalAlloc wState.memory.globals 109 = .some wGa109 ∧
      RelGlobalAlloc wGa109 0x1000 wAid109 a1 ∧
      evalTerminator wState
        (callTerm "core::ptr::read_unaligned" [.adt "lm::MaybeUninitU32" []]
          [.copy { local_ := 12, projection := [] }]
          { local_ := 4, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_load" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨109, 0⟩ 8) }]
          { local_ := 0, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.fail .ub ∧
      a1.readScalar annealTargetDataLayout (allocRange (Miri.ABI.Size.ofBytes 0) (Miri.ABI.Size.ofBytes 1)) false =
        .ok (Scalar.fromScalarInt (ScalarInt.ofUInt8 0x42)) ∧
      (∃ bad, a1.readScalar annealTargetDataLayout (allocRange (Miri.ABI.Size.ofBytes 0) (Miri.ABI.Size.ofBytes 4)) false =
        .error (.invalidUninitBytes bad)) ∧
      Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) () "volatile_load" #[]
        #[vgPtrOp annealTargetDataLayout .u8 wAid109 0x1000] (.ret LMUintTy.u8.miriLayout) (some 1)
        ⟨a1, wAid109, 0x1000, none, none⟩ =
        .ok true ⟨a1, wAid109, 0x1000, some (Scalar.fromScalarInt (ScalarInt.ofUInt8 0x42)), some 1⟩ ∧
      Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) () "volatile_load" #[]
        #[vgPtrOp annealTargetDataLayout .u32 wAid109 0x1000] (.ret LMUintTy.u32.miriLayout) (some 1)
        ⟨a1, wAid109, 0x1000, none, none⟩ =
        .error (.undefinedBehavior "reading uninitialized bytes") ⟨a1, wAid109, 0x1000, none, none⟩ := by
  obtain ⟨a0, a1, hFrom, hUninit, hSz, hLen, hMut, hProv, hm0, hm1, hm2, hm3, hb0, hr1, hr4⟩ :=
    miri_partial_init_maybeuninit_u32_alloc
  have hRel109 : RelGlobalAlloc wGa109 0x1000 wAid109 a1 := by
    refine ⟨rfl, rfl, by simp [wGa109, hMut], by rw [hSz]; rfl, by rw [hLen]; rfl,
      by decide, by decide, by decide, hProv, ?_, ?_, rfl⟩
    · intro i hi
      match i, hi with
      | 0, _ => exact hm0
      | 1, _ => exact hm1
      | 2, _ => exact hm2
      | 3, _ => exact hm3
    · intro i hi b hG
      match i, hi with
      | 0, _ =>
        have hEq : b = 0x42 := by simp [wGa109] at hG; exact hG.symm
        subst hEq; exact hb0
      | 1, _ => simp [wGa109] at hG
      | 2, _ => simp [wGa109] at hG
      | 3, _ => simp [wGa109] at hG
  have hStep : ∃ s1,
      evalTerminator wState
        (callTerm "core::ptr::read_unaligned" [.adt "lm::MaybeUninitU32" []]
          [.copy { local_ := 12, projection := [] }]
          { local_ := 4, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 := by
    refine ⟨?s1, ?h1⟩
    case h1 => rfl
  obtain ⟨s1, hs1⟩ := hStep
  have hEvalU8 : Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) ()
      "volatile_load" #[] #[vgPtrOp annealTargetDataLayout .u8 wAid109 0x1000] (.ret LMUintTy.u8.miriLayout) (some 1)
      ⟨a1, wAid109, 0x1000, none, none⟩ =
      .ok true ⟨a1, wAid109, 0x1000, some (Scalar.fromScalarInt (ScalarInt.ofUInt8 0x42)), some 1⟩ := by
    rw [miri_intrinsics_eval_volatile_load]
    simp only [volatileGlobalIntrinsicHooks, vgPtrOp, vgCheckAlign_eq, vgResolveOffset,
      vg_scalar_fromPointer_toPointer, Miri.Interpreter.Immediate.toScalar,
      LMUintTy.ptrLayout, LMUintTy.ptrTyId, LMUintTy.miriLayout, scalarLayoutData,
      translateSizeBytes, show translateAlignBytes 1 = ⟨0⟩ by decide,
      bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, throw, throwThe,
      MonadExceptOf.throw, 
      show (Miri.ABI.Size.ofBytes 0x1000).bytes = 0x1000 from rfl,
      show Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes 0x1000) ⟨0⟩ = .ok true by decide,
      show ((0x1000 : UInt64) == 0) = false from rfl,
      show ((0x1000 : UInt64) < 0x1000) ↔ False by decide,
      show (0x1000 : UInt64) - 0x1000 = UInt64.ofNat 0 from rfl,
      show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hr1]
  have hEvalU32 : Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) ()
      "volatile_load" #[] #[vgPtrOp annealTargetDataLayout .u32 wAid109 0x1000] (.ret LMUintTy.u32.miriLayout) (some 1)
      ⟨a1, wAid109, 0x1000, none, none⟩ =
      .error (.undefinedBehavior "reading uninitialized bytes") ⟨a1, wAid109, 0x1000, none, none⟩ := by
    obtain ⟨bad, hBad⟩ := hr4
    rw [miri_intrinsics_eval_volatile_load]
    simp only [volatileGlobalIntrinsicHooks, vgPtrOp, vgCheckAlign_eq, vgResolveOffset,
      vg_scalar_fromPointer_toPointer, Miri.Interpreter.Immediate.toScalar,
      LMUintTy.ptrLayout, LMUintTy.ptrTyId, LMUintTy.miriLayout, scalarLayoutData,
      translateSizeBytes, show translateAlignBytes 4 = ⟨2⟩ by decide,
      bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, throw, throwThe,
      MonadExceptOf.throw, 
      show (Miri.ABI.Size.ofBytes 0x1000).bytes = 0x1000 from rfl,
      show Miri.ABI.Size.isAligned (Miri.ABI.Size.ofBytes 0x1000) ⟨2⟩ = .ok true by decide,
      show ((0x1000 : UInt64) == 0) = false from rfl,
      show ((0x1000 : UInt64) < 0x1000) ↔ False by decide,
      show (0x1000 : UInt64) - 0x1000 = UInt64.ofNat 0 from rfl,
      show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 4 = 4 from rfl,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hBad, vgAllocErrToStepError]
  exact ⟨a0, a1, s1, hFrom, hUninit, rfl, hRel109, hs1, rfl, hr1, hr4, hEvalU8, hEvalU32⟩

theorem w_ptr_byte_unaligned_static_mut :
    (∃ s1 s2,
      evalTerminator wState
        (callTerm "core::ptr::write_unaligned" [.rawPtr .not (.uint .u32)]
          [.copy { local_ := 10, projection := [] },
           .constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 },
                       val := .scalar (.ptr ⟨100, 4⟩ 8) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [.rawPtr .not (.uint .u32)]
          [.copy { local_ := 10, projection := [] }]
          { local_ := 5, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 5 = .some (.init (.ptr ⟨100, 4⟩ 8))) ∧
    trRead (PtrByteCoherenceLM.V08.trEntriesAt pvRt 1 (encodePtrBytes 4 8 100 0)) 1 8 =
      .ok (some (pvRt 100 0)) ∧
    trRead (PtrByteCoherenceLM.V08.trEntriesAt pvCt 1 (encodePtrBytes 4 8 100 0)) 1 8 =
      .ok (some (pvCt 100 0)) := by
  refine ⟨?c1,
    (ptr_byte_unaligned_coherence_correspondence 1 4 100 0 (by decide) (by decide) (by decide)).2.1,
    (ptr_byte_unaligned_coherence_correspondence 1 4 100 0 (by decide) (by decide) (by decide)).2.2⟩
  case c1 =>
    refine ⟨?s1, ?s2, ?h1, ?h2, ?h3⟩
    case h1 => rfl
    case h2 => rfl
    case h3 => rfl

theorem w_uninhabited_and_invalid_niche_and_non_vacuity :
    evalTerminator wState
      (callTerm "core::ptr::read_unaligned" [.adt "lm::OptionBool" []]
        [.copy { local_ := 8, projection := [] }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      (callTerm "core::ptr::read_unaligned" [.adt "lm::Sparse" []]
        [.copy { local_ := 9, projection := [] }]
        { local_ := 3, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.unsupported ∧
    Discriminant.readDiscriminant (sparseDiscriminantHooks [0, 2]) ()
      ⟨.immediate (.scalar (Scalar.fromScalarInt (ScalarInt.ofUInt8 1))), vgSparseEnumLayout⟩ () =
      .error (.undefinedBehavior "InvalidTag(no declared discriminant)") () ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.never]
        [.constant { ty := { kind := .rawPtr .not .never, layoutIdx := 14 }, val := .scalar (.ptr ⟨100, 0⟩ 8) }]
        { local_ := 2, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (evalRawPtrLoadCall true true wState { defPath := "core::intrinsics::volatile_load", typeArgs := [.never] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not .never, layoutIdx := 14 }, val := .scalar (.ptr ⟨100, 0⟩ 8) }]
        [.ptr ⟨100, 0⟩ 8] wState.frame.locals { local_ := 2, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
     evalRawPtrStoreCall true true wState { defPath := "core::intrinsics::volatile_store", typeArgs := [.never] }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut .never, layoutIdx := 14 }, val := .scalar (.ptr ⟨100, 0⟩ 8) }]
        [.ptr ⟨100, 0⟩ 8, .unit] wState.frame.locals { local_ := 1, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
     Validity.checkPrimitive (Prov := Provenance) (MachineError := Unit) (HookState := Unit)
        .never ⟨Miri.ABI.Size.ZERO, ⟨0, 0⟩⟩ (Scalar.fromScalarInt (ScalarInt.ofUInt8 0))
        (fun _ s => .ok false s) () = .error (.failure .neverValue) ()) ∧
    (∃ aRO : Allocation AnnealProv Unit,
      writeRawPtrEndpointBytes
        { frame := { blockIdx := 0, stmtIdx := 0, locals := [] },
          memory := { emptyMemory with globals := [wGa101] } }
        [] [] wLayouts ⟨101, 0⟩ [.init 7 none] = .ub ∧
      Allocation.writeScalar annealTargetDataLayout
        (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 1))
        (Scalar.fromScalarInt (ScalarInt.ofUInt8 7)) aRO = .error .readOnlyAllocation aRO) ∧
    (wrappingRangeContains ⟨0, 2⟩ 3 = false ∧
     Miri.ABI.WrappingRange.contains ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 2⟩ (BitVec.ofNat 128 3) = false) ∧
    (Validity.checkScalar (Prov := Provenance) (MachineError := Unit) (HookState := Unit)
        ⟨Miri.ABI.Size.ofBytes 1, ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 2⟩⟩
        (Scalar.fromScalarInt (ScalarInt.ofUInt8 3))
        (fun _ s => .ok false s) () =
      .error (.failure (.invalidScalarBits (BitVec.ofNat 128 3)
        ⟨Miri.ABI.Size.ofBytes 1, ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 2⟩⟩)) ()) ∧
    Discriminant.readDiscriminant (sparseDiscriminantHooks [0, 1]) ()
      ⟨.immediate (.scalar (Scalar.fromScalarInt (ScalarInt.ofUInt8 3))), vgOptionBoolNicheLayout⟩ () =
      .error (.undefinedBehavior "InvalidTag(outside valid range)") () := by
  obtain ⟨aRO, _, _, hRelRO⟩ := rel_wGa101
  have hUninh := uninhabited_never_correspondence (Prov := Provenance) (MachineError := Unit) (HookState := Unit)
    true true wState { defPath := "core::intrinsics::volatile_load", typeArgs := [.never] } wBody.localDecls wLayouts
    [.constant { ty := { kind := .rawPtr .not .never, layoutIdx := 14 }, val := .scalar (.ptr ⟨100, 0⟩ 8) }]
    (.ptr ⟨100, 0⟩ 8) .unit wState.frame.locals { local_ := 2, projection := [] } (.some 1)
    ⟨Miri.ABI.Size.ZERO, ⟨0, 0⟩⟩ rfl (Scalar.fromScalarInt (ScalarInt.ofUInt8 0))
    (fun _ s => .ok false s) () rfl rfl
  have hUninhStore := (uninhabited_never_correspondence (Prov := Provenance) (MachineError := Unit) (HookState := Unit)
    true true wState { defPath := "core::intrinsics::volatile_store", typeArgs := [.never] } wBody.localDecls wLayouts
    [.constant { ty := { kind := .rawPtr .mut .never, layoutIdx := 14 }, val := .scalar (.ptr ⟨100, 0⟩ 8) }]
    (.ptr ⟨100, 0⟩ 8) .unit wState.frame.locals { local_ := 1, projection := [] } (.some 1)
    ⟨Miri.ABI.Size.ZERO, ⟨0, 0⟩⟩ rfl (Scalar.fromScalarInt (ScalarInt.ofUInt8 0))
    (fun _ s => .ok false s) () rfl rfl).2.1
  have hRO := immutable_static_write_correspondence wGa101 0x1000 wAid101 aRO hRelRO rfl
    [.init 7 none] (by decide) (by decide) 7 (Scalar.fromScalarInt (ScalarInt.ofUInt8 7))
  have hOpt := option_bool_invalid_niche_correspondence (Prov := Provenance) (MachineError := Unit)
    (HookState := Unit) 3 (by decide) (fun _ s => .ok false s) ()
  exact ⟨rfl, rfl, miri_readDiscriminant_sparse_enum.2.2.1, rfl,
    ⟨hUninh.1, hUninhStore, hUninh.2.2⟩,
    ⟨aRO, hRO.1, hRO.2.1⟩,
    ⟨rfl, rfl⟩, hOpt.2.1, hOpt.2.2⟩

/-- Documented scoped divergences (`DIV-LM-VOLATILE-MMIO`, `DIV-LM-GLOBAL-DEREF-RETURN`,
`DIV-LM-PAYLOAD-MULTI-VARIANT`, `DIV-LM-VOLATILE-SET-ZERO-NULL`, and `DIV-LM-VOLATILE-SET-ALIGN`
for BOTH `count = 0` AND `count = 1`). -/
theorem w_divergences :
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0x1000, 8⟩) }]
        { local_ := 0, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.unsupported ∧
    evalTerminator wState
      (callTerm "core::ptr::read_unaligned" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0x1000, 8⟩) }]
        { local_ := 0, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [.copy { local_ := 7, projection := [] }]
        { local_ := 7, projection := [.deref] } (.some 1))
      (.some wBody) = MirStepNode.unsupported ∧
    evalTerminator wState
      (callTerm "core::ptr::read_unaligned" [.adt "lm::OptionBool" []]
        [.constant { ty := { kind := .rawPtr .not (.adt "lm::OptionBool" []), layoutIdx := 10 },
                     val := .scalar (.ptr ⟨108, 0⟩ 8) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.unsupported ∧
    -- DIV-LM-VOLATILE-SET-ZERO-NULL: Trusted .fail .ub vs Miri size-0 no-op .ok true on null
    (evalTerminator wState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0, 8⟩) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
     ∃ a0 : Allocation AnnealProv Unit,
       RelGlobalAlloc wGa100 0x1000 wAid100 a0 ∧
       Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) () "volatile_set_memory" #[]
         #[vgRawAddrOp annealTargetDataLayout .u32 0, vgU8Op 0, vgUsizeOp annealTargetDataLayout 0]
         (.ret vgUnitLayout) (some 1) ⟨a0, wAid100, 0x1000, none, none⟩ =
         .ok true ⟨a0, wAid100, 0x1000, none, some 1⟩) ∧
    -- DIV-LM-VOLATILE-SET-ALIGN (count = 0 AND count = 1): Trusted .fail .ub vs Miri .ok true (writeBytes does not checkAlign)
    (evalTerminator wState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0x55, 1⟩) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨1, 8⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
     ∃ (a0 : Allocation AnnealProv Unit) (st1 st0_ : VolatileGlobalState),
       RelGlobalAlloc wGa102 0x1000 wAid102 a0 ∧
       Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) () "volatile_set_memory" #[]
         #[vgPtrOp annealTargetDataLayout .u32 wAid102 0x1001, vgU8Op 0x55, vgUsizeOp annealTargetDataLayout 0]
         (.ret vgUnitLayout) (some 1) ⟨a0, wAid102, 0x1000, none, none⟩ = .ok true st0_ ∧
       Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) () "volatile_set_memory" #[]
         #[vgPtrOp annealTargetDataLayout .u32 wAid102 0x1001, vgU8Op 0x55, vgUsizeOp annealTargetDataLayout 1]
         (.ret vgUnitLayout) (some 1) ⟨a0, wAid102, 0x1000, none, none⟩ = .ok true st1) := by
  obtain ⟨a100, _, _, hRel100⟩ := rel_wGa100
  obtain ⟨a102, _, hMask102, hRel102⟩ := rel_wGa102
  have hNull0 := (miri_copyWith_zero_count_misaligned_and_null_ub ⟨a100, wAid100, 0x1000, none, none⟩ false 0x1000 0x1000).2.2.2.1
  have hMis0 : Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) () "volatile_set_memory" #[]
      #[vgPtrOp annealTargetDataLayout .u32 wAid102 0x1001, vgU8Op 0x55, vgUsizeOp annealTargetDataLayout 0]
      (.ret vgUnitLayout) (some 1) ⟨a102, wAid102, 0x1000, none, none⟩ =
      .ok true ⟨a102, wAid102, 0x1000, none, some 1⟩ := by
    rw [miri_intrinsics_eval_volatile_set_memory]
    unfold Intrinsics.writeBytes
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.pointer,
      Miri.Interpreter.Intrinsics.scalar, Miri.Interpreter.Intrinsics.usize]
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.scalar]
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.liftResult,
      Miri.Interpreter.Intrinsics.ub]
    simp only [volatileGlobalIntrinsicHooks, vgPtrOp, vgU8Op, vgUsizeOp, vgPtrSizedScalarInt,
      LMUintTy.ptrLayout, LMUintTy.ptrTyId, LMUintTy.miriLayout, scalarLayoutData,
      translateSizeBytes, translateAlignBytes, vgUsizeLayout,
      bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, Except.bind, Except.pure, Except.mapError,
      Miri.Interpreter.Immediate.toScalar, Miri.Memory.Scalar.toTargetUsize,
      Miri.Memory.Scalar.toUInt8, Miri.Memory.Scalar.toUInt, Miri.Memory.Scalar.toBits,
      Miri.Memory.Scalar.toScalarInt, Miri.Memory.Scalar.tryToScalarInt,
      Miri.Memory.ScalarInt.toBits, Miri.Memory.ScalarInt.ofUInt8, Miri.Memory.ScalarInt.ofUInt64,
      Miri.Memory.Scalar.toPointer, Miri.Memory.Scalar.toBitsOrPtrInternal,
      Miri.Memory.Pointer.withOptionalProvenance, Miri.Memory.Scalar.fromPointer, Miri.Memory.Scalar.fromScalarInt,
      Miri.Memory.ScalarInt.size,
      show Miri.ABI.Size.fromBits Miri.ABI.PointerWidth.w64.bits = Miri.ABI.Size.ofBytes 8 from rfl,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Miri.Interpreter.IntegerOps.computeSizeInBytes, annealTargetDataLayout, lmIsizeMax64]
    rfl
  obtain ⟨a102', hWr102, _⟩ := (vg_writeRepeatedByte_spec a102 1 0x55 4
    (by rw [hRel102.2.2.2.1, hRel102.2.2.2.2.1]) hRel102.2.2.2.2.2.2.2.2.1 hMask102 (by decide)).2.2.2
    (by rw [hRel102.2.2.2.1]; decide) (by decide) (hRel102.mut_iff.1 rfl)
  have hMis1 : Intrinsics.eval (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64) () "volatile_set_memory" #[]
      #[vgPtrOp annealTargetDataLayout .u32 wAid102 0x1001, vgU8Op 0x55, vgUsizeOp annealTargetDataLayout 1]
      (.ret vgUnitLayout) (some 1) ⟨a102, wAid102, 0x1000, none, none⟩ =
      .ok true ⟨a102', wAid102, 0x1000, none, some 1⟩ := by
    rw [miri_intrinsics_eval_volatile_set_memory]
    unfold Intrinsics.writeBytes
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.pointer,
      Miri.Interpreter.Intrinsics.scalar, Miri.Interpreter.Intrinsics.usize]
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.scalar]
    delta_miri_private Miri.Interpreter.Intrinsics [Miri.Interpreter.Intrinsics.liftResult,
      Miri.Interpreter.Intrinsics.ub]
    simp only [volatileGlobalIntrinsicHooks, vgPtrOp, vgU8Op, vgUsizeOp, vgPtrSizedScalarInt, vgResolveOffset,
      LMUintTy.ptrLayout, LMUintTy.ptrTyId, LMUintTy.miriLayout, scalarLayoutData,
      translateSizeBytes, show translateAlignBytes 4 = { pow2 := 2 } by decide, vgUsizeLayout,
      vg_scalar_fromPointer_toPointer, Miri.Memory.Scalar.fromScalarInt,
      bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure, throw, throwThe,
      MonadExceptOf.throw, Except.bind, Except.pure, Except.mapError,
      Miri.Interpreter.Immediate.toScalar, Miri.Memory.Scalar.toTargetUsize,
      Miri.Memory.Scalar.toUInt8, Miri.Memory.Scalar.toUInt, Miri.Memory.Scalar.toBits,
      Miri.Memory.Scalar.toScalarInt, Miri.Memory.Scalar.tryToScalarInt,
      Miri.Memory.ScalarInt.toBits, Miri.Memory.ScalarInt.ofUInt8, Miri.Memory.ScalarInt.ofUInt64,
      Miri.Memory.ScalarInt.size,
      show Miri.ABI.Size.fromBits Miri.ABI.PointerWidth.w64.bits = Miri.ABI.Size.ofBytes 8 from rfl,
      show ((Miri.ABI.Size.ofBytes 8).bytes == 0) = false from rfl,
      show ((Miri.ABI.Size.ofBytes 1).bytes == 0) = false from rfl,
      show (BitVec.ofNat 128 (UInt8.toNat 0x55)).toNat = 0x55 by decide,
      show (BitVec.ofNat 128 (UInt64.toNat 1)).toNat = 1 by decide,
      show ¬ ((1 : Nat) > 18446744073709551615) by decide,
      show IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes (UInt64.ofNat 4)) (UInt64.ofNat 1) lmIsizeMax64 =
        some (Miri.ABI.Size.ofBytes (UInt64.ofNat 4)) by decide,
      show (Miri.ABI.Size.ofBytes 0x1001).bytes = 0x1001 from rfl,
      show (Miri.ABI.Size.ofBytes (UInt64.ofNat 4)).bytes = UInt64.ofNat 4 from rfl,
      show ((UInt64.ofNat 4 : UInt64) == 0) = false from rfl,
      show ((0x1001 : UInt64) == 0) = false from rfl,
      show ((0x1001 : UInt64) < 0x1000) ↔ False by decide,
      show (0x1001 : UInt64) - 0x1000 = UInt64.ofNat 1 from rfl,
      show UInt8.ofNat 0x55 = 0x55 from rfl,
      show annealTargetDataLayout.pointerWidth = Miri.ABI.PointerWidth.w64 from rfl,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hWr102]
  exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, a100, hRel100, hNull0⟩, ⟨rfl, a102, _, _, hRel102, hMis0, hMis1⟩⟩

end V08

/-! ## Part 3. Theorem-Backed Postmortem Witnesses (`mir-correspondence-postmortem.md`) -/

section PostmortemWitnesses

open Miri.ABI Miri.MIR

/-- Postmortem Witness 0: exhibits the exact `Miri.Interpreter.Intrinsics.eval` vendor-surface gap
(`unaligned_volatile_*` and `volatile_copy*` are body-less `#[rustc_intrinsic]` declarations with
no arm in vendored `Intrinsics.eval` — Miri unsupported, Trusted extends). -/
theorem pm_vendor_intrinsics_unmatched_arms {P S C V : Type} [PointerProvenance P]
    (h : IntrinsicHooks P S C V) (hNoMath : h.mathHooks = none) (choice : C)
    (types : Array TyId) (args : Array (OpTy P)) (dest : V) (ret : Option BasicBlockId) (st : S) :
    Intrinsics.eval h choice "unaligned_volatile_load" types args dest ret st = .ok false st ∧
    Intrinsics.eval h choice "unaligned_volatile_store" types args dest ret st = .ok false st ∧
    Intrinsics.eval h choice "volatile_copy_memory" types args dest ret st = .ok false st ∧
    Intrinsics.eval h choice "volatile_copy_nonoverlapping_memory" types args dest ret st = .ok false st :=
  ⟨miri_intrinsics_eval_vendor_unmatched_names h hNoMath choice types args dest ret st
      "unaligned_volatile_load" (by decide),
   miri_intrinsics_eval_vendor_unmatched_names h hNoMath choice types args dest ret st
      "unaligned_volatile_store" (by decide),
   miri_intrinsics_eval_vendor_unmatched_names h hNoMath choice types args dest ret st
      "volatile_copy_memory" (by decide),
   miri_intrinsics_eval_vendor_unmatched_names h hNoMath choice types args dest ret st
      "volatile_copy_nonoverlapping_memory" (by decide)⟩

/-- Postmortem Witness 1 (Gap 1 — P0-1): pairs Trusted V06 & V08 `evalTerminator` against BOTH
unmodified Miri `Validity.checkScalar` (`Option<bool>` out-of-range niche `3u8`) AND unmodified
Miri `Discriminant.readDiscriminant` (sparse gap `1u8` rejected with
`"InvalidTag(no declared discriminant)"`, whereas `checkScalar [0, 2]` accepts `1u8`!). -/
theorem pm_gap1_multi_variant_niche_and_sparse :
    (Validity.checkScalar (Prov := Provenance) (MachineError := Unit) (HookState := Unit)
        ⟨Size.ofBytes 1, ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 2⟩⟩
        (Scalar.fromScalarInt (ScalarInt.ofUInt8 3))
        (fun _ s => .ok false s) () =
      .error (.failure (.invalidScalarBits (BitVec.ofNat 128 3)
        ⟨Size.ofBytes 1, ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 2⟩⟩)) ()) ∧
    Discriminant.readDiscriminant (sparseDiscriminantHooks [0, 2]) ()
      ⟨.immediate (.scalar (Scalar.fromScalarInt (ScalarInt.ofUInt8 1))), vgSparseEnumLayout⟩ () =
      .error (.undefinedBehavior "InvalidTag(no declared discriminant)") () ∧
    (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      (V06.callTerm "core::ptr::read_unaligned" [.adt "lm::OptionBool" []]
        [.copy { local_ := 8, projection := [] }] { local_ := 1, projection := [] } (.some 1))
      (.some V06.wBody) = .fail .ub) ∧
    (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      (V08.callTerm "core::ptr::read_unaligned" [.adt "lm::OptionBool" []]
        [.copy { local_ := 8, projection := [] }] { local_ := 1, projection := [] } (.some 1))
      (.some V08.wBody) = .fail .ub) ∧
    (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      (V06.callTerm "core::ptr::read_unaligned" [.adt "lm::Sparse" []]
        [.copy { local_ := 9, projection := [] }] { local_ := 3, projection := [] } (.some 1))
      (.some V06.wBody) = .fail .ub) ∧
    (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      (V08.callTerm "core::ptr::read_unaligned" [.adt "lm::Sparse" []]
        [.copy { local_ := 9, projection := [] }] { local_ := 3, projection := [] } (.some 1))
      (.some V08.wBody) = .unsupported) :=
  ⟨V06.w_uninhabited_and_invalid_niche_and_non_vacuity.2.2.2.2.2.2.2.1,
   miri_readDiscriminant_sparse_enum.2.2.1,
   V06.w_uninhabited_and_invalid_niche_and_non_vacuity.1,
   V08.w_uninhabited_and_invalid_niche_and_non_vacuity.1,
   V06.w_uninhabited_and_invalid_niche_and_non_vacuity.2.1,
   V08.w_uninhabited_and_invalid_niche_and_non_vacuity.2.1⟩

/-- Postmortem Witness 2 (Gap 2 — P0-2): pairs live `static mut` read-after-write AND immutable
`static` write-UB across BOTH Trusted V06 & V08 AND unmodified Miri `Intrinsics.eval` under `RelGlobalAlloc`. -/
theorem pm_gap2_static_mut_live_and_readonly :
    (∃ s1 s2,
      Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
        (V06.callTerm "core::intrinsics::volatile_store" [.uint .u32]
          [.copy { local_ := 7, projection := [] },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some V06.wBody) = .step s1 ∧
      Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator s1
        (V06.callTerm "core::intrinsics::volatile_load" [.uint .u32]
          [.copy { local_ := 7, projection := [] }] { local_ := 0, projection := [] } (.some 2))
        (.some V06.wBody) = .step s2 ∧
      Trusted.Sequence.get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x42, 4⟩))) ∧
    (∃ s1 s2,
      Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
        (V08.callTerm "core::intrinsics::volatile_store" [.uint .u32]
          [.copy { local_ := 7, projection := [] },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some V08.wBody) = .step s1 ∧
      Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator s1
        (V08.callTerm "core::intrinsics::volatile_load" [.uint .u32]
          [.copy { local_ := 7, projection := [] }] { local_ := 0, projection := [] } (.some 2))
        (.some V08.wBody) = .step s2 ∧
      Trusted.Sequence.get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x42, 4⟩))) ∧
    (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      (V06.callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 11, projection := [] },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨7, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some V06.wBody) = .fail .ub) ∧
    (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      (V08.callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 11, projection := [] },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨7, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some V08.wBody) = .fail .ub) ∧
    (∃ aRO : Allocation AnnealProv Unit,
      V06.RelGlobalAlloc V06.wGa101 0x1000 V06.wAid101 aRO ∧
      Allocation.writeScalar annealTargetDataLayout (allocRange Size.ZERO (Size.ofBytes 4))
        (Scalar.fromScalarInt (ScalarInt.ofUInt32 7)) aRO =
        .error .readOnlyAllocation aRO) := by
  obtain ⟨_, s1_6, s2_6, _, _, _, _, _, _, h6a, _, h6b, h6c, _⟩ := V06.w_static_mut_volatile_store_then_load
  obtain ⟨_, s1_8, s2_8, _, _, _, _, _, _, h8a, _, h8b, h8c, _⟩ := V08.w_static_mut_volatile_store_then_load
  obtain ⟨aRO6, _, hRelRO6, hRoT6, _, _, _⟩ := V06.w_immutable_static_write_ub
  obtain ⟨_, _, _, hRoT8, _, _, _⟩ := V08.w_immutable_static_write_ub
  exact ⟨⟨s1_6, s2_6, h6a, h6b, h6c⟩, ⟨s1_8, s2_8, h8a, h8b, h8c⟩, hRoT6, hRoT8,
    ⟨aRO6, hRelRO6, miri_alloc_writeScalar_readOnly_err _ _ _ aRO6 (hRelRO6.mut_iff.2 rfl)⟩⟩

/-- Postmortem Witness 3 (Gap 3 — P1-1 & B2): covers ALL THREE parts named in its title across
Trusted V06 & V08 AND unmodified Miri:
1. Zero-count misaligned UB (`volatile_copy_memory` / `volatile_set_memory` + Miri `Intrinsics.copyWith`),
2. 64-bit & 32-bit `isize::MAX` overflow (`Trusted.isizeMax` ↔ `IntegerOps.computeSizeInBytes`),
3. Uninhabited `!` load/store UB (`evalTerminator` / `evalRawPtrStoreCall` ↔ `Validity.checkPrimitive .never`). -/
theorem pm_gap3_zero_count_isize_and_uninhabited :
    IntegerOps.computeSizeInBytes (Size.ofBytes 4) (UInt64.ofNat (2 ^ 62)) lmIsizeMax64 = none ∧
    IntegerOps.computeSizeInBytes (Size.ofBytes 4) (UInt64.ofNat (2 ^ 30)) lmIsizeMax32 = none ∧
    Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState32
      (V06.callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
        [.copy { local_ := 1, projection := [] },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 4 }, val := .scalar (.int ⟨2 ^ 30, 4⟩) }]
        { local_ := 0, projection := [] } (.some 1))
      (.some V06.wBody32) = .fail .ub ∧
    Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState32
      (V08.callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
        [.copy { local_ := 1, projection := [] },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 4 }, val := .scalar (.int ⟨2 ^ 30, 4⟩) }]
        { local_ := 0, projection := [] } (.some 1))
      (.some V08.wBody32) = .fail .ub ∧
    -- Zero-count misaligned UB (Trusted V06 & V08 + Miri Intrinsics.copyWith)
    Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      (V06.callTerm "core::intrinsics::volatile_copy_memory" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
         .constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some V06.wBody) = .fail .ub ∧
    Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      (V08.callTerm "core::intrinsics::volatile_copy_memory" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
         .constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨0, 8⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some V08.wBody) = .fail .ub ∧
    (∃ a0 : Allocation AnnealProv Unit,
      Intrinsics.copyWith (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64).memory ()
        (vgPtrOp annealTargetDataLayout .u32 V06.wAid100 0x1001)
        (vgPtrOp annealTargetDataLayout .u32 V06.wAid100 0x1000)
        (vgUsizeOp annealTargetDataLayout 0) false ⟨a0, V06.wAid100, 0x1000, none, none⟩ =
        .error (.undefinedBehavior "misaligned pointer") ⟨a0, V06.wAid100, 0x1000, none, none⟩) ∧
    -- Uninhabited `!` UB (Trusted V06 & V08 + Miri Validity.checkPrimitive .never)
    Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      (V06.callTerm "core::intrinsics::volatile_load" [.never]
        [.constant { ty := { kind := .rawPtr .not .never, layoutIdx := 14 }, val := .scalar (.ptr ⟨100, 0⟩ 8) }]
        { local_ := 2, projection := [] } (.some 1))
      (.some V06.wBody) = .fail .ub ∧
    Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      (V08.callTerm "core::intrinsics::volatile_load" [.never]
        [.constant { ty := { kind := .rawPtr .not .never, layoutIdx := 14 }, val := .scalar (.ptr ⟨100, 0⟩ 8) }]
        { local_ := 2, projection := [] } (.some 1))
      (.some V08.wBody) = .fail .ub ∧
    Validity.checkPrimitive (Prov := Provenance) (MachineError := Unit) (HookState := Unit)
      .never ⟨Size.ZERO, ⟨0, 0⟩⟩ (Scalar.fromScalarInt (ScalarInt.ofUInt8 0))
      (fun _ s => .ok false s) () = .error (.failure .neverValue) () := by
  obtain ⟨a0, _, _, _, _, _, _, _, _, _, _, _, _, h32_6, _, hZeroT6, _, hZeroM6, _⟩ :=
    V06.w_volatile_set_and_isize_overflow_ub
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h32_8, _, hZeroT8, _⟩ :=
    V08.w_volatile_set_and_isize_overflow_ub
  exact ⟨rfl, rfl, h32_6, h32_8, hZeroT6, hZeroT8, ⟨a0, hZeroM6⟩,
    V06.w_uninhabited_and_invalid_niche_and_non_vacuity.2.2.2.1,
    V08.w_uninhabited_and_invalid_niche_and_non_vacuity.2.2.2.1,
    V06.w_uninhabited_and_invalid_niche_and_non_vacuity.2.2.2.2.1.2.2⟩

/-- Postmortem Witness 4 (Gap 4 — P1-2, P1-3, P1-4, B3/B4): covers BOTH Trusted V06 & V08 AND
unmodified Miri on Tree Borrows (`TreeBorrowsRel`), overlap-safe `memmove` vs `copyRangesOverlap`,
`MaybeUninit<u32>` partial-init, and two-regime MMIO `.unsupported`. -/
theorem pm_gap4_tb_overlap_and_two_regime :
    -- Tree Borrows UB (Trusted V06 & V08 + Miri TreeBorrowsRel)
    (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      (V06.callTerm "core::ptr::write_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some V06.wBody) = .fail .ub ∧
     Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      (V08.callTerm "core::ptr::write_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some V08.wBody) = .fail .ub ∧
     Miri.TreeBorrows.Tree.LocationState.performAccess
       (Miri.TreeBorrows.Tree.LocationState.newAccessed .Frozen .None)
       .Write .ForeignAccess true =
       .Error (Miri.TreeBorrows.Tree.LocationState.newAccessed .Disabled .None)
         (.ProtectedDisabled .Frozen)) ∧
    -- Overlap-safe memmove & nonoverlapping UB (Trusted V06 & V08 + Miri Intrinsics.copyWith)
    (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      (V06.callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
         .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some V06.wBody) = .fail .ub ∧
     Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      (V08.callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
         .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some V08.wBody) = .fail .ub ∧
     ∃ a0 : Allocation AnnealProv Unit,
       Intrinsics.copyWith (volatileGlobalIntrinsicHooks annealTargetDataLayout lmIsizeMax64).memory ()
         (vgPtrOp annealTargetDataLayout .u8 V06.wAid102 0x1000)
         (vgPtrOp annealTargetDataLayout .u8 V06.wAid102 0x1002)
         (vgUsizeOp annealTargetDataLayout 4) true ⟨a0, V06.wAid102, 0x1000, none, none⟩ =
         .error (.undefinedBehavior "copy_nonoverlapping ranges overlap") ⟨a0, V06.wAid102, 0x1000, none, none⟩) ∧
    -- Two-regime MMIO .unsupported (Trusted V06 & V08)
    (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      (V06.callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0x1000, 8⟩) }]
        { local_ := 0, projection := [] } (.some 1))
      (.some V06.wBody) = .unsupported ∧
     Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      (V08.callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0x1000, 8⟩) }]
        { local_ := 0, projection := [] } (.some 1))
      (.some V08.wBody) = .unsupported) := by
  obtain ⟨a0, _, _, _, _, _, _, _, _, _, _, hOvT6, hOvM6⟩ := V06.w_volatile_copy_overlap_and_nonoverlapping_ub
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hOvT8, _⟩ := V08.w_volatile_copy_overlap_and_nonoverlapping_ub
  exact ⟨⟨V06.w_tb_disabled_frozen_protector_ub.2.2.2.1,
          V08.w_tb_disabled_frozen_protector_ub.2.2.2.1, rfl⟩,
         ⟨hOvT6, hOvT8, ⟨a0, hOvM6⟩⟩,
         ⟨V06.w_divergences.1, V08.w_divergences.1⟩⟩

/-- Postmortem Witness 5 (Gap 5 — Episode 2 B1 P0-TCB `emptyDiscriminantTableDense` & the STILL-PRESENT
`RefLM3_2.lean:1174-1185` identity-map hook):
Run on the **SAME** sparse `[0, 2]` `TypeLayout` (`lSparseEmptyV06` with `variantDiscriminants := []`,
`lSparsePopV06` with `[0, 2]`, and `lSparseV08`):
1. `LeanMiriSpec.Correspondence.annealValidityHooks` (`RefLM3_2.lean:1174-1185`) **STILL** returns
   `some 1` on gap discriminant `1` and `none` on valid discriminant `2` on BOTH `lSparseEmptyV06`
   (`variantDiscriminants := []`) AND `lSparsePopV06` (`variantDiscriminants := [0, 2]`), proving it
   never consults `variantDiscriminants` and is sound ONLY when the enum's *actual* discriminants are dense `0..k-1`;
2. Hardened V06 `validateMultiVariantTagBytes` on `lSparseEmptyV06` fails closed `.unsupported` on
   both `1` and `2`, and on `lSparsePopV06` (`[0, 2]`) rejects gap `1` with `.ub` and accepts `2` with `.valid`;
3. V08 `validateMultiVariantTagBytes` on `lSparseV08` fails closed `.unsupported` on `1` and `2`;
4. Unmodified Miri `Discriminant.readDiscriminant (sparseDiscriminantHooks [0, 2])` rejects gap `1`
   with `"InvalidTag(no declared discriminant)"` and decodes `2` as variant `1`! -/
theorem pm_gap5_b1_empty_discriminant_table :
    let lSparseEmptyV06 : Trusted.Rustc.V2026_06_01.Layout.TypeLayout :=
      V06.lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩)) (.arbitrary [⟨0⟩] [0])
        (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [] []])
        false [] []
    let lSparsePopV06 : Trusted.Rustc.V2026_06_01.Layout.TypeLayout :=
      V06.lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩)) (.arbitrary [⟨0⟩] [0])
        (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [] []])
        false [] [0, 2]
    let sparseTableV06 : Trusted.Rustc.V2026_06_01.Layout.LayoutTable :=
      { pointerBits := 64, isLittleEndian := true, entries := [lSparseEmptyV06] }
    let sparseTablePopV06 : Trusted.Rustc.V2026_06_01.Layout.LayoutTable :=
      { pointerBits := 64, isLittleEndian := true, entries := [lSparsePopV06] }
    let lSparseV08 : Trusted.Rustc.V2026_08_01.Layout.TypeLayout :=
      V08.lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩)) (.arbitrary [⟨0⟩] [0])
        (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [] []])
        false []
    let sparseTyV06 : Trusted.Rustc.V2026_06_01.MirAst.Ty := { kind := .adt "lm::Sparse" [], layoutIdx := 0 }
    let emptyMiriSt : LeanMiriSpec.Correspondence.AnnealStepState :=
      { stack := ⟨#[]⟩, machine := LeanMiriSpec.Correspondence.AnnealMachine.empty }
    -- (1) RefLM3_2.annealValidityHooks STILL exhibits the identity-map blind spot on BOTH empty AND populated [0, 2] tables:
    (LeanMiriSpec.Correspondence.annealValidityHooks sparseTableV06).discriminant.variantForDiscriminant
      sparseTyV06 100 (BitVec.ofNat 128 1) emptyMiriSt = .ok (some 1) emptyMiriSt ∧
    (LeanMiriSpec.Correspondence.annealValidityHooks sparseTableV06).discriminant.variantForDiscriminant
      sparseTyV06 100 (BitVec.ofNat 128 2) emptyMiriSt = .ok none emptyMiriSt ∧
    (LeanMiriSpec.Correspondence.annealValidityHooks sparseTablePopV06).discriminant.variantForDiscriminant
      sparseTyV06 100 (BitVec.ofNat 128 1) emptyMiriSt = .ok (some 1) emptyMiriSt ∧
    (LeanMiriSpec.Correspondence.annealValidityHooks sparseTablePopV06).discriminant.variantForDiscriminant
      sparseTyV06 100 (BitVec.ofNat 128 2) emptyMiriSt = .ok none emptyMiriSt ∧
    -- (2) Hardened V06 fails closed on empty table, and validates [0, 2] accurately when populated:
    Trusted.Rustc.V2026_06_01.MirSemantics.validateMultiVariantTagBytes
      V06.wState.memory sparseTableV06 lSparseEmptyV06 (.initialized (.int 8 false) ⟨0, 2⟩) 0
      [.arbitrary [] [], .arbitrary [] []] [.init 1 none] = .unsupported ∧
    Trusted.Rustc.V2026_06_01.MirSemantics.validateMultiVariantTagBytes
      V06.wState.memory sparseTableV06 lSparseEmptyV06 (.initialized (.int 8 false) ⟨0, 2⟩) 0
      [.arbitrary [] [], .arbitrary [] []] [.init 2 none] = .unsupported ∧
    Trusted.Rustc.V2026_06_01.MirSemantics.validateMultiVariantTagBytes
      V06.wState.memory sparseTableV06 lSparsePopV06 (.initialized (.int 8 false) ⟨0, 2⟩) 0
      [.arbitrary [] [], .arbitrary [] []] [.init 1 none] = .ub ∧
    Trusted.Rustc.V2026_06_01.MirSemantics.validateMultiVariantTagBytes
      V06.wState.memory sparseTableV06 lSparsePopV06 (.initialized (.int 8 false) ⟨0, 2⟩) 0
      [.arbitrary [] [], .arbitrary [] []] [.init 2 none] = .valid ∧
    -- (3) V08 fails closed on sparse enum:
    Trusted.Rustc.V2026_08_01.MirSemantics.validateMultiVariantTagBytes
      V08.wState.memory V08.wLayouts lSparseV08 (.initialized (.int 8 false) ⟨0, 2⟩) 0
      [.arbitrary [] [], .arbitrary [] []] [.init 1 none] = .unsupported ∧
    Trusted.Rustc.V2026_08_01.MirSemantics.validateMultiVariantTagBytes
      V08.wState.memory V08.wLayouts lSparseV08 (.initialized (.int 8 false) ⟨0, 2⟩) 0
      [.arbitrary [] [], .arbitrary [] []] [.init 2 none] = .unsupported ∧
    -- (4) Standalone Miri Discriminant.readDiscriminant with sparseDiscriminantHooks [0, 2]:
    Discriminant.readDiscriminant (sparseDiscriminantHooks [0, 2]) ()
      ⟨.immediate (.scalar (Scalar.fromScalarInt (ScalarInt.ofUInt8 1))), vgSparseEnumLayout⟩ () =
      .error (.undefinedBehavior "InvalidTag(no declared discriminant)") () ∧
    Discriminant.readDiscriminant (sparseDiscriminantHooks [0, 2]) ()
      ⟨.immediate (.scalar (Scalar.fromScalarInt (ScalarInt.ofUInt8 2))), vgSparseEnumLayout⟩ () =
      .ok 1 () :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   miri_readDiscriminant_sparse_enum.2.2.1, miri_readDiscriminant_sparse_enum.2.1⟩

end PostmortemWitnesses

/-! ## Part 4. `V2026_06_01 ↔ V2026_08_01` Lockstep Parity -/

section Parity

open Miri.ABI

inductive LMStepClass where
  | step
  | ub
  | unsupported
  | other
  deriving DecidableEq, Repr

def classifyV06 : Trusted.Rustc.V2026_06_01.MirSemantics.MirStepNode → LMStepClass
  | .tau (.running _) => .step
  | .vis (.inl (.fail .ub)) _ => .ub
  | .vis (.inl (.fail .unsupported)) _ => .unsupported
  | _ => .other

def classifyV08 : Trusted.Rustc.V2026_08_01.MirSemantics.MirStepNode → LMStepClass
  | .tau (.running _) => .step
  | .vis (.inl (.fail .ub)) _ => .ub
  | .vis (.inl (.fail .unsupported)) _ => .unsupported
  | _ => .other

theorem wrappingRange_and_isize_lockstep_parity (start end_ v : Nat)
    (hs : start < 2 ^ 128) (he : end_ < 2 ^ 128) (hv : v < 2 ^ 128)
    (elemSize : Size) (count : UInt64) :
    Trusted.Rustc.V2026_08_01.MirSemantics.wrappingRangeContains ⟨start, end_⟩ v =
      Trusted.Rustc.V2026_06_01.MirSemantics.wrappingRangeContains ⟨start, end_⟩ v ∧
    (IntegerOps.computeSizeInBytes elemSize count lmIsizeMax64 = none ↔
      Nat.ble (Nat.mul count.toNat elemSize.bytes.toNat)
        (Trusted.Rustc.V2026_06_01.MirSemantics.isizeMaxBytes
          (Trusted.Rustc.V2026_06_01.MirSemantics.layoutPointerBytes V06.wLayouts)) = false) ∧
    (IntegerOps.computeSizeInBytes elemSize count lmIsizeMax32 = none ↔
      Nat.ble (Nat.mul count.toNat elemSize.bytes.toNat)
        (Trusted.Rustc.V2026_08_01.MirSemantics.isizeMaxBytes
          (Trusted.Rustc.V2026_08_01.MirSemantics.layoutPointerBytes V08.wLayouts32)) = false) := by
  refine ⟨?_, (V06.isizeMax_overflow_iff_miri_64 elemSize count).2.symm,
              (V08.isizeMax_overflow_iff_miri_32 elemSize count).2.symm⟩
  rw [V08.wrappingRangeContains_iff_miri start end_ v hs he hv,
      V06.wrappingRangeContains_iff_miri start end_ v hs he hv]

theorem option_bool_invalid_niche_lm_parity {Prov MachineError HookState : Type}
    [PointerProvenance Prov]
    (b : UInt8) (hge : 3 ≤ b.toNat)
    (mayBeNull : Scalar Prov → HookState → EStateM.Result MachineError HookState Bool) (st : HookState) :
    let l6 : Trusted.Rustc.V2026_06_01.Layout.TypeLayout :=
      V06.lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩))
        (.arbitrary [⟨0⟩] [0])
        (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]])
        false [] [0, 1]
    let l8 : Trusted.Rustc.V2026_08_01.Layout.TypeLayout :=
      V08.lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩))
        (.arbitrary [⟨0⟩] [0])
        (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]])
        false []
    let mLay : ScalarValidityLayout := ⟨Size.ofBytes 1, ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 2⟩⟩
    let sc : Scalar Prov := Scalar.fromScalarInt (ScalarInt.ofUInt8 b)
    Trusted.Rustc.V2026_06_01.MirSemantics.validateMultiVariantTagBytes
        V06.wState.memory V06.wLayouts l6 (.initialized (.int 8 false) ⟨0, 2⟩) 0
        [.arbitrary [] [], .arbitrary [⟨0⟩] [0]] [.init b none] = .ub ∧
    Trusted.Rustc.V2026_08_01.MirSemantics.validateMultiVariantTagBytes
        V08.wState.memory V08.wLayouts l8 (.initialized (.int 8 false) ⟨0, 2⟩) 0
        [.arbitrary [] [], .arbitrary [⟨0⟩] [0]] [.init b none] = .ub ∧
    Validity.checkScalar mLay sc mayBeNull st =
      .error (.failure (.invalidScalarBits (BitVec.ofNat 128 b.toNat) mLay)) st :=
  ⟨(V06.option_bool_invalid_niche_correspondence b hge mayBeNull st).1,
   (V08.option_bool_invalid_niche_correspondence b hge mayBeNull st).1,
   (V06.option_bool_invalid_niche_correspondence b hge mayBeNull st).2.1⟩

/-- Outcome-class `evalTerminator` lockstep parity between `V2026_06_01` and `V2026_08_01` across
all shared volatile/unaligned fixtures, plus the documented `DIV-LM-V08-FIELDLESS-DECODE` divergence
on sparse enum gap `1u8` (`V06 = .ub` vs `V08 = .unsupported`). -/
theorem evalTerminator_outcome_class_lockstep_parity_lm :
    -- 1. volatile_store to static mut G100: both .step
    classifyV08 (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      (V08.callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 7, projection := [] },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1)) (.some V08.wBody)) =
    classifyV06 (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      (V06.callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 7, projection := [] },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1)) (.some V06.wBody)) ∧
    -- 2. volatile_store to immutable static G101: both .ub
    classifyV08 (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      (V08.callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 11, projection := [] },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨7, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1)) (.some V08.wBody)) =
    classifyV06 (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      (V06.callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 11, projection := [] },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨7, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1)) (.some V06.wBody)) ∧
    -- 3. volatile_copy_memory overlap: both .step
    classifyV08 (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      (V08.callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
         .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
        { local_ := 1, projection := [] } (.some 1)) (.some V08.wBody)) =
    classifyV06 (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      (V06.callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
         .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 16 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
        { local_ := 1, projection := [] } (.some 1)) (.some V06.wBody)) ∧
    -- 4. MaybeUninit<u32> partial-init load: both .step
    classifyV08 (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      (V08.callTerm "core::ptr::read_unaligned" [.adt "lm::MaybeUninitU32" []]
        [.copy { local_ := 12, projection := [] }]
        { local_ := 4, projection := [] } (.some 1)) (.some V08.wBody)) =
    classifyV06 (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      (V06.callTerm "core::ptr::read_unaligned" [.adt "lm::MaybeUninitU32" []]
        [.copy { local_ := 12, projection := [] }]
        { local_ := 4, projection := [] } (.some 1)) (.some V06.wBody)) ∧
    -- 5. Documented Sparse gap divergence (DIV-LM-V08-FIELDLESS-DECODE): V06 = .ub vs V08 = .unsupported
    (classifyV06 (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      (V06.callTerm "core::ptr::read_unaligned" [.adt "lm::Sparse" []]
        [.copy { local_ := 9, projection := [] }]
        { local_ := 3, projection := [] } (.some 1)) (.some V06.wBody)) = .ub ∧
     classifyV08 (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      (V08.callTerm "core::ptr::read_unaligned" [.adt "lm::Sparse" []]
        [.copy { local_ := 9, projection := [] }]
        { local_ := 3, projection := [] } (.some 1)) (.some V08.wBody)) = .unsupported) := by
  refine ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩

theorem w_lm_lockstep_parity :
    Trusted.Rustc.V2026_08_01.MirSemantics.wrappingRangeContains ⟨0, 2⟩ 3 =
      Trusted.Rustc.V2026_06_01.MirSemantics.wrappingRangeContains ⟨0, 2⟩ 3 ∧
    (IntegerOps.computeSizeInBytes (Size.ofBytes 4) (UInt64.ofNat (2 ^ 62)) lmIsizeMax64 = none ↔
      Nat.ble (Nat.mul (UInt64.ofNat (2 ^ 62)).toNat (Size.ofBytes 4).bytes.toNat)
        (Trusted.Rustc.V2026_06_01.MirSemantics.isizeMaxBytes
          (Trusted.Rustc.V2026_06_01.MirSemantics.layoutPointerBytes V06.wLayouts)) = false) :=
  ⟨(wrappingRange_and_isize_lockstep_parity 0 2 3 (by decide) (by decide) (by decide)
      (Size.ofBytes 4) (UInt64.ofNat (2 ^ 62))).1,
   (wrappingRange_and_isize_lockstep_parity 0 2 3 (by decide) (by decide) (by decide)
      (Size.ofBytes 4) (UInt64.ofNat (2 ^ 62))).2.1⟩

end Parity

/-! ## Part 5. Axiom & Import-Isolation Audit -/

section AxiomAudit

open Lean Elab Command

elab "#assert_unaligned_volatile_lm_audit" : command => do
  let env ← getEnv
  for modName in env.header.moduleNames do
    if (`MiniRustSpec).isPrefixOf modName || (`Anneal).isPrefixOf modName then
      throwError "LeanMiriSpec.UnalignedVolatileLM must not import {modName}"
  let rec isTrivialProp (e : Expr) : Bool :=
    match e with
    | .forallE _ _ body _ => isTrivialProp body
    | .const ``True _ => true
    | _ =>
      if e.isAppOfArity ``Eq 3 then
        e.getAppArgs[1]! == e.getAppArgs[2]!
      else false
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  for (c, ci) in env.constants.map₂.toList do
    if let .thmInfo v := ci then
      let u := (Lean.privateToUserName? c).getD c
      if !u.isInternal then
        if isTrivialProp v.type then
          throwError "{c} is a trivial theorem"
        theorems := theorems + 1
    let axs ← liftCoreM <| Lean.collectAxioms c
    for a in axs do
      if a == ``sorryAx then throwError "{c} depends on sorryAx"
      if a == ``Lean.ofReduceBool then throwError "{c} depends on Lean.ofReduceBool"
      unless a == ``propext || a == ``Quot.sound || a == ``Classical.choice do
        throwError "{c} depends on non-standard axiom {a}"
    checked := checked + 1
  if checked == 0 then
    throwError "LeanMiriSpec.UnalignedVolatileLM: 0 declarations found"
  let perDialect : List String := [
    "wrappingRangeContains_iff_miri", "isizeMax_overflow_iff_miri_64",
    "isizeMax_overflow_iff_miri_32",
    "sim_volatile_load_intrinsics_eval", "sim_volatile_store_intrinsics_eval",
    "sim_volatile_set_memory_intrinsics_eval", "sim_volatile_set_memory_isize_overflow_32",
    "sim_volatile_copy_copyWith", "evalUnlinkedPtrAccessCall?_dispatch",
    "sim_unaligned_load_copyWith", "sim_unaligned_store_copyWith",
    "rawPtr_tb_access_ub_correspondence",
    "uninhabited_never_correspondence",
    "option_bool_invalid_niche_correspondence", "immutable_static_write_correspondence",
    "ptr_byte_unaligned_coherence_correspondence",
    "w_unaligned_load_store_u32", "w_unaligned_sim_arms_non_vacuity", "w_static_mut_volatile_store_then_load",
    "w_immutable_static_write_ub", "w_volatile_copy_overlap_and_nonoverlapping_ub",
    "w_volatile_set_and_isize_overflow_ub", "w_tb_disabled_frozen_protector_ub",
    "w_maybeuninit_partial_init_union",
    "w_ptr_byte_unaligned_static_mut", "w_uninhabited_and_invalid_niche_and_non_vacuity",
    "w_divergences" ]
  let shared : List Lean.Name := [
    ``miri_intrinsics_eval_volatile_load, ``miri_intrinsics_eval_volatile_store,
    ``miri_intrinsics_eval_volatile_set_memory, ``miri_intrinsics_eval_copy_and_nonoverlapping,
    ``miri_intrinsics_eval_vendor_unmatched_names, ``miri_copyWith_zero_count_misaligned_and_null_ub,
    ``miri_readDiscriminant_sparse_enum, ``miri_readDiscriminant_option_bool_niche,
    ``miri_computeSizeInBytes_iff,
    ``miri_alloc_writeScalar_readOnly_err, ``miri_alloc_writeRepeatedByte_readOnly_err,
    ``miri_validity_checkPrimitive_never_err, ``miri_validity_checkScalar_u8_range_iff,
    ``miri_tb_disabled_frozen_protector_ub, ``miri_alloc_copy_overlap_eq_distinct,
    ``miri_partial_init_maybeuninit_u32_alloc,
    ``part0_miri_non_vacuity_and_e2e_alloc_witnesses,
    ``pm_vendor_intrinsics_unmatched_arms, ``pm_gap1_multi_variant_niche_and_sparse,
    ``pm_gap2_static_mut_live_and_readonly, ``pm_gap3_zero_count_isize_and_uninhabited,
    ``pm_gap4_tb_overlap_and_two_regime, ``pm_gap5_b1_empty_discriminant_table,
    ``wrappingRange_and_isize_lockstep_parity, ``option_bool_invalid_niche_lm_parity,
    ``evalTerminator_outcome_class_lockstep_parity_lm, ``w_lm_lockstep_parity ]
  let mut headline : Nat := 0
  for dialect in ["V06", "V08"] do
    for name in perDialect do
      let c := (`LeanMiriSpec.UnalignedVolatileLM).str dialect |>.str name
      match env.find? c with
      | some (.thmInfo _) => headline := headline + 1
      | _ => throwError "headline theorem {c} is missing"
  for c in shared do
    match env.find? c with
    | some (.thmInfo _) => headline := headline + 1
    | _ => throwError "headline theorem {c} is missing"
  logInfo m!"[UNALIGNED-VOLATILE-LM-AUDIT] declarations={checked} theorems={theorems} headline={headline} ok=true"

#assert_unaligned_volatile_lm_audit

end AxiomAudit

end LeanMiriSpec.UnalignedVolatileLM
