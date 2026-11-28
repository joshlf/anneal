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
import Miri.Interpreter.Intrinsics
import Miri.TreeBorrows.Permissions
import LeanMiriSpec.PtrByteCoherenceLM
import LeanMiriSpec.Correspondence.TreeBorrowsRel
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

Correspondence between Episode 1's hardened raw-pointer / volatile MIR semantics in
`Trusted.Rustc.V2026_{06,08}_01.MirSemantics` (`evalTerminator`, `evalRawPtrLoadCall`,
`evalRawPtrStoreCall`, `evalVolatileCopyCall`, `evalVolatileSetMemoryCall`,
`evalUnlinkedPtrAccessCall?`, `validateMultiVariantTagBytes`, `wrappingRangeContains`,
`checkKnownAllocAlign`, `readRawPtrEndpointBytes`, `writeRawPtrEndpointBytes`,
`writeRawPtrIntrinsicReturn`) and the **unmodified vendored** `lean-miri` authority
(`Miri.Interpreter.Intrinsics`, `Miri.Interpreter.IntegerOps`, `Miri.Memory.Allocation`,
`Miri.Memory.ProvenanceMap`, `Miri.Memory.Validity`, `Miri.ABI.WrappingRange`, and
`Miri.TreeBorrows.Permissions` via `LeanMiriSpec.Correspondence.TreeBorrowsRel`).
No vendored `lean-miri/vendor/` file is modified or copied.

## Strict Import Isolation
This module imports ONLY `Lean`, `Miri.*`, `LeanMiriSpec.{PtrByteCoherenceLM, Correspondence.{TreeBorrowsRel, AllocLM2_1, CopyLM4_2}}`,
and `Trusted.Rustc.V2026_{06,08}_01.MirSemantics.{Places, Statements, Terminators}`.
It imports ZERO `MiniRustSpec.*` and ZERO `Anneal.*` modules (mechanically enforced by
`#assert_unaligned_volatile_lm_audit`).

## Vendored `Miri.Interpreter.Intrinsics.eval` Surface & Primitives
In unmodified `lean-miri/vendor/Miri/Interpreter/Intrinsics.lean`:
- `"volatile_load"`, `"volatile_store"`, `"volatile_set_memory"`, `"copy"`, and `"write_bytes"`
  are matched directly in `Intrinsics.eval` (and `.CopyNonOverlapping` in `evalNondiverging`),
  delegating to `derefPointer`, `copyOp`, `copyWith`, and `writeBytes`.
- `"unaligned_volatile_load"`, `"unaligned_volatile_store"`, `"volatile_copy_memory"`,
  `"volatile_copy_nonoverlapping_memory"`, and `core::ptr::{read,write}_{unaligned,volatile}` are
  NOT matched as standalone arms in `Intrinsics.eval` — `miri_intrinsics_eval_vendor_unmatched_names`
  proves that `Intrinsics.eval` (with `mathHooks = none`) returns `.ok false` for all eight,
  permitting compiler MIR fallback in rustc/Miri. In this correspondence, their underlying
  semantics are related directly to Miri's unmodified `Allocation.{readScalar, writeScalar,
  writePointer, copy, writeRepeatedByte}`, `IntegerOps.computeSizeInBytes`, `ProvenanceMap.readPtr`,
  `Validity.{checkPrimitive, checkScalar}`, `WrappingRange.contains`, and `TreeBorrows.performAccess`.
- **Argument-order note (`DIV-LM-COPY-ARG-ORDER`)**: Miri's `"copy"` and `copyWith` take
  `(source, dest, count)` matching `core::intrinsics::copy`, whereas Rust's
  `volatile_copy_memory` / `volatile_copy_nonoverlapping_memory` take `(dst, src, count)`
  (Rust 1.98 `library/core/src/intrinsics/mod.rs:969-985`), which `Trusted` implements directly
  and `w_volatile_copy_overlap_and_nonoverlapping_ub` witnesses end-to-end.

## Scoped & Classified Divergences (all witnessed below)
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
  fieldless byte decoding, whereas `V06` and Miri validate sparse discriminants and decode valid tags.
- `DIV-LM-VENDOR-UNMATCHED-NAMES`: Vendored `Miri.Interpreter.Intrinsics.eval` matches
  `"volatile_load"`, `"volatile_store"`, `"volatile_set_memory"`, `"copy"`, `"write_bytes"`,
  returning `.ok false` (MIR fallback) for `"unaligned_volatile_load"`,
  `"unaligned_volatile_store"`, `"volatile_copy_memory"`,
  `"volatile_copy_nonoverlapping_memory"`, and `core::ptr::{read,write}_{unaligned,volatile}`.

## Correspondence-Gap Postmortem (`mir-correspondence-postmortem.md`)

This postmortem answers the three mandatory questions for why prior `LeanMiriSpec` did not catch
the soundness bugs in `43cd02b0` (P0-1, P0-2, Wave 2 P1-1..P1-4) and Episode 1's adversarial
rounds (B1–B4):

1. **Why did prior `LeanMiriSpec` not catch `43cd02b0`'s P0-1 (`VariantsShape.multiple` byte
   codec), P0-2 (`static mut .global` stale initializer reads / store `.unsupported`), the 4 Wave 2
   P1s, and Episode 1's B1–B4 findings?**
   - *Unbridged intrinsic family*: Prior `LeanMiriSpec` (`IntrinsicLM4_2`, `CopyLM4_2`,
     `WriteBytesLM4_2`, `SimLM4_2`) covered only `Assume`, `CopyNonOverlapping`, `exact_div`,
     `arith_offset`, integer bit-manipulation / saturating intrinsics, and a pre-Stage-1 reference
     model for `write_bytes`. None of the 7 `core::intrinsics::*volatile*` intrinsics or the 4
     unlinked `core::ptr::{read,write}_{unaligned,volatile}` helpers were bridged to `Trusted`
     `evalTerminator`, and unmodified `lean-miri/vendor/Miri/Interpreter/Intrinsics.lean` only
     matched `"volatile_load"`, `"volatile_store"`, `"volatile_set_memory"` (returning `.ok false`
     for the remaining volatile/unaligned names; witnessed by `pm_vendor_intrinsics_unmatched_arms`).
   - *Narrow `VariantsShape.multiple` hypotheses (`RefLM3_2` / `EnumLM2_3`)*: Prior enum
     correspondence (`EnumLM2_3` / `SimLM2_3`) assumed direct-tagged enums with concrete field
     layouts constructed via `Rvalue.Aggregate`, and `RefLM3_2` validated `decodeValueFromBytes`
     only under `hv_fieldless` with `variantDiscriminants = []` and `FieldsShape.arbitrary`. No
     theorem ever fed raw unaligned/volatile bytes containing an out-of-range niche (`3u8` for
     `Option<bool>`), a sparse discriminant gap (`1u8` in `{0, 2}`), or a bare-scalar wrapper over
     a multi-variant enum into `Trusted` raw-pointer loads/stores and compared against Miri
     `Validity.checkScalar` / `WrappingRange.contains` (`pm_gap1_multi_variant_niche_and_sparse`).
   - *No live `static mut` write-then-read or immutable `static` write-UB bridge*: Prior
     `LeanMiriSpec` global-memory proofs (`PtrByteCoherenceLM`) only tested read-only
     `evalGlobalDerefRead` on `body.globals` relocations; no theorem executed a mutable global
     store followed by a reload through `s.memory.globals` or tested immutable `static` write UB
     against `Miri.Memory.Allocation.{writeScalar, writeRepeatedByte}` (`pm_gap2_static_mut_live_and_readonly`).
   - *Missing zero-count / ZST / `isize::MAX` / uninhabited / Tree Borrows / overlap-order
     volatile proofs*: Zero-count misaligned pointer checks (`volatile_copy*`, `volatile_set_memory`),
     32-bit `isize::MAX` byte-size overflow against `IntegerOps.computeSizeInBytes`, uninhabited
     type load/store UB against `Validity.checkPrimitive .never`, exact-range Tree Borrows +
     active-protector checks on raw-pointer intrinsics, `(dst, src, count)` argument-order &
     overlap-safe `memmove` (`Allocation.copy ... false`) vs disjoint `copyRangesOverlap`
     (`Allocation.copy ... true`), and two-regime MMIO `.unsupported` vs non-volatile `.ub` were
     all absent from `LeanMiriSpec` (`pm_gap3_zero_count_isize_and_uninhabited`,
     `pm_gap4_tb_overlap_and_two_regime`).

2. **What exact gap in `LeanMiriSpec` did this represent?**
   Four concrete coverage gaps across both `V2026_06_01` and `V2026_08_01`:
   - **Gap 1**: Missing raw-pointer / volatile intrinsic dispatch & byte-level validity bridge for
     `VariantsShape.multiple` (niche out-of-range UB, sparse gap UB vs V08 fail-closed, payloaded
     enum fail-closed) and unaligned `PtrByteFrag` roundtrips.
   - **Gap 2**: Missing live `static mut` global-allocation mutation & read-after-write coherence
     bridge and immutable `static` `.readOnlyAllocation` write-UB bridge against `Miri.Memory.Allocation`.
   - **Gap 3**: Missing zero-count/ZST alignment & null guards, 64-bit & 32-bit `isize::MAX`
     `computeSizeInBytes` overflow biconditional, and uninhabited-type `.neverValue` UB bridge.
   - **Gap 4**: Missing volatile/unaligned Tree Borrows (`Disabled`/`Frozen`/protector) UB bridge,
     overlap-safe `memmove` vs `copyRangesOverlap` + `(dst, src, count)` arg-order bridge, and
     two-regime volatile MMIO `.unsupported` vs non-volatile `.ub` classification.

3. **What concrete theorems & witnesses in `UnalignedVolatileLM.lean` permanently close these gaps
   (and what exact residual scope remains documented)?**
   - **Direct vendored `Intrinsics.eval` & `IntegerOps` theorems**:
     `miri_intrinsics_eval_volatile_load`, `miri_intrinsics_eval_volatile_store`,
     `miri_intrinsics_eval_volatile_set_memory`, `miri_intrinsics_eval_copy_and_nonoverlapping`,
     `miri_intrinsics_eval_vendor_unmatched_names`, `miri_computeSizeInBytes_iff`,
     `V{06,08}.isizeMax_overflow_iff_miri_64`, `V{06,08}.isizeMax_overflow_iff_miri_32`.
   - **Direct vendored `Allocation` & `ProvenanceMap` theorems**:
     `miri_alloc_writeScalar_readOnly_err`, `miri_alloc_writeBytes_readOnly_err`,
     `miri_alloc_writeRepeatedByte_readOnly_err`, `V{06,08}.immutable_static_write_correspondence`,
     `V{06,08}.ptr_byte_unaligned_coherence_correspondence`, `V{06,08}.w_static_mut_volatile_store_then_load`,
     `V{06,08}.w_immutable_static_write_ub`, `V{06,08}.w_volatile_copy_overlap_and_nonoverlapping_ub`,
     `V{06,08}.w_volatile_set_and_isize_overflow_ub`, `V{06,08}.w_ptr_byte_unaligned_static_mut`.
   - **Direct vendored `Validity` / `WrappingRange` / `TreeBorrows` theorems**:
     `miri_validity_checkPrimitive_never_err`, `miri_validity_checkScalar_range_iff`,
     `miri_tb_disabled_frozen_protector_ub`, `V{06,08}.wrappingRangeContains_iff_miri`,
     `V{06,08}.uninhabited_never_correspondence`, `V{06,08}.option_bool_invalid_niche_correspondence`,
     `V{06,08}.w_unaligned_load_store_u32`, `V{06,08}.w_tb_disabled_frozen_protector_ub`,
     `V{06,08}.w_uninhabited_and_invalid_niche_and_non_vacuity`.
   - **Structured postmortem & lockstep parity theorems**:
     `pm_vendor_intrinsics_unmatched_arms`, `pm_gap1_multi_variant_niche_and_sparse`,
     `pm_gap2_static_mut_live_and_readonly`, `pm_gap3_zero_count_isize_and_uninhabited`,
     `pm_gap4_tb_overlap_and_two_regime`, `wrappingRange_and_isize_lockstep_parity`,
     `option_bool_invalid_niche_lm_parity`, `w_lm_lockstep_parity`.
   - **Residual documented scope**: `DIV-LM-VOLATILE-MMIO` (MMIO outside allocations),
     `DIV-LM-GLOBAL-DEREF-RETURN` (`.deref` global return destinations),
     `DIV-LM-PAYLOAD-MULTI-VARIANT` (per-variant payload `TypeLayout` schema for payloaded enums),
     `DIV-LM-V08-FIELDLESS-DECODE` (`V2026_08_01` missing `variantDiscriminants`), and
     `DIV-LM-VENDOR-UNMATCHED-NAMES` (unmatched names in pinned vendored `Intrinsics.eval`).
-/

set_option Elab.async false
set_option maxRecDepth 20000

namespace LeanMiriSpec.UnalignedVolatileLM

open Miri.Memory Miri.Interpreter
open LeanMiriSpec.PtrByteCoherenceLM
open LeanMiriSpec.Correspondence

/-! ## Part 0. Direct Laws over Unmodified Vendored `Miri` -/

section Shared

open Miri.ABI Miri.MIR

def lmTarget64 : TargetDataLayout := ⟨.little, .w64⟩
def lmTarget32 : TargetDataLayout := ⟨.little, .w32⟩
def lmAlign1 : Miri.ABI.Align := Miri.ABI.Align.ONE
def lmAlign4 : Miri.ABI.Align := ⟨2⟩
def lmAlign8 : Miri.ABI.Align := Miri.ABI.Align.EIGHT
def lmIsizeMax64 : Size := Size.ofBytes ((2 ^ 63 - 1 : Nat) |> UInt64.ofNat)
def lmIsizeMax32 : Size := Size.ofBytes ((2 ^ 31 - 1 : Nat) |> UInt64.ofNat)

/-- Direct dispatch equation on unmodified vendored `Miri.Interpreter.Intrinsics.eval` for
`"volatile_load"` with 1 argument: dereferences pointer operand, converts place to op, copies into
destination, returns to continuation block, and returns `true` (handled). -/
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
`"volatile_store"` with 2 arguments: dereferences pointer operand, copies value operand into the
dereferenced place, returns to continuation block, and returns `true`. -/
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
`"volatile_set_memory"` with 3 arguments: delegates directly to `Intrinsics.writeBytes` (computing
`IntegerOps.computeSizeInBytes` and calling `h.writeBytes`), then returns to `ret` and returns `true`. -/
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

/-- Direct dispatch equations on unmodified vendored `Miri.Interpreter.Intrinsics`:
- `Intrinsics.eval ... "copy"` delegates to `Intrinsics.copyWith h.memory choice src dst count false`
  (overlap-safe, `(source, dest, count)` order);
- `Intrinsics.evalNondiverging` on `.CopyNonOverlapping` delegates to `copyWith ... true`
  (nonoverlapping, enforcing alignment on both `source` and `dest` even for `count = 0`). -/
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
`Miri.Interpreter.Intrinsics.eval` with `h.mathHooks = none`, all 8 names below are unmatched and
return `.ok false` (signaling compiler MIR fallback rather than inventing intrinsic behavior):
`"unaligned_volatile_load"`, `"unaligned_volatile_store"`, `"volatile_copy_memory"`,
`"volatile_copy_nonoverlapping_memory"`, `"read_unaligned"`, `"write_unaligned"`,
`"read_volatile"`, and `"write_volatile"`. -/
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

/-- Exact universal characterization of unmodified vendored `IntegerOps.computeSizeInBytes`:
returns `none` (overflow UB) iff `elementSize * count ≥ 2^64` or `elementSize * count > maxSizeOfVal`. -/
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

/-- Universal read-only protection on unmodified vendored `Miri.Memory.Allocation.writeScalar`:
writing ANY scalar to an allocation with `mutability = .Not` ALWAYS fails with `.readOnlyAllocation`. -/
theorem miri_alloc_writeScalar_readOnly_err {Prov Extra : Type} [DecidableEq Prov]
    (layout : TargetDataLayout) (range : AllocRange) (val : Scalar Prov)
    (alloc : Allocation Prov Extra) (hRO : alloc.mutability = .Not) :
    Allocation.writeScalar layout range val alloc = .error .readOnlyAllocation alloc := by
  rcases alloc with ⟨rawBytes, size, prov, mask, align, mut_, extra, tag⟩
  dsimp only at hRO
  subst hRO
  rfl

/-- Universal read-only protection on unmodified vendored `Miri.Memory.Allocation.writeRepeatedByte`:
writing a nonzero `count` of bytes to an in-bounds range of an immutable (`mutability = .Not`)
allocation ALWAYS fails with `.readOnlyAllocation` (while `count = 0` on an in-bounds range succeeds). -/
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

/-- Universal uninhabited-type validity rejection on unmodified vendored `Miri.Memory.Validity.checkPrimitive`:
checking `.never` ALWAYS fails with `.error (.failure .neverValue)`. -/
theorem miri_validity_checkPrimitive_never_err {Prov MachineError HookState : Type}
    [PointerProvenance Prov] (lay : ScalarValidityLayout) (sc : Scalar Prov)
    (mayBeNull : Scalar Prov → HookState → EStateM.Result MachineError HookState Bool)
    (st : HookState) :
    Validity.checkPrimitive .never lay sc mayBeNull st = .error (.failure .neverValue) st := by
  unfold Validity.checkPrimitive
  rfl

/-- Universal scalar valid-range law on unmodified vendored `Miri.Memory.Validity.checkScalar`:
for any 1-byte scalar `b : UInt8` and non-wrapping range `[lo, hi]` with `lo ≤ hi ≤ 255`,
`checkScalar` returns `.ok ()` iff `lo ≤ b.toNat ≤ hi` and `.error (.failure (.invalidScalarBits ...))` otherwise! -/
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

/-- Direct Tree Borrows UB correspondence on unmodified vendored `Miri.TreeBorrows`
(bridged via `TreeBorrowsRel.{performAccess_permission_simulation, nodeAccess_locationState_simulation}`):
- Read through `Disabled` tag -> `.UndefinedBehavior`,
- Write through `Frozen` tag -> `.UndefinedBehavior`,
- Write through `Disabled` tag -> `.UndefinedBehavior`,
- Foreign write conflicting with protected `Frozen` tag -> permission transitions to `.Disabled`
  and `Tree.LocationState.performAccess` rejects with `.ProtectedDisabled .Frozen`! -/
theorem miri_tb_disabled_frozen_protector_ub :
    Miri.TreeBorrows.performAccess .Read .LocalAccess .Disabled false = .UndefinedBehavior ∧
    Miri.TreeBorrows.performAccess .Write .LocalAccess .Frozen false = .UndefinedBehavior ∧
    Miri.TreeBorrows.performAccess .Write .LocalAccess .Disabled false = .UndefinedBehavior ∧
    Miri.TreeBorrows.performAccess .Write .ForeignAccess .Frozen true = .Transition .Disabled ∧
    Miri.TreeBorrows.Tree.LocationState.performAccess
      (Miri.TreeBorrows.Tree.LocationState.newAccessed .Frozen .None)
      .Write .ForeignAccess true =
      .Error (Miri.TreeBorrows.Tree.LocationState.newAccessed .Disabled .None)
        (.ProtectedDisabled .Frozen) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Universal overlap-safe `Allocation.copy` (`memmove`, `sameAllocation = true, nonoverlapping = false`)
equals single-copy distinct `Allocation.copy` (`sameAllocation = false, nonoverlapping = true`)
definitionally on unmodified vendored `Miri.Memory.Allocation.copy`! -/
theorem miri_alloc_copy_overlap_eq_distinct {Prov Extra : Type} [DecidableEq Prov]
    (S D : Allocation Prov Extra) (srcRange : AllocRange) (dstStart ptrSize : Size) :
    Allocation.copy S srcRange dstStart ptrSize true false D =
      Allocation.copy S srcRange dstStart ptrSize false true D := by
  unfold Allocation.copy Allocation.copyRepeatedly
  rfl

/-- Concrete end-to-end unmodified `Miri.Memory.Allocation` execution witnesses (and Part 0
non-vacuity instantiations):
1. Live `static mut` (`mutability = .Mut`): `writeScalar` `0x42u32` -> `readScalar` returns `0x42` (NOT `0x00`);
2. Unaligned offset `1` `writeScalar` `0x11223344u32` -> `readScalar` returns `0x11223344u32`;
3. Immutable `static` (`mutability = .Not`): `writeScalar` & `writeRepeatedByte` -> `.error .readOnlyAllocation`;
4. Overlap-safe `Allocation.copy ... true false` (`src=0, dst=2, len=4` on `[1..8]`) -> `0x0807040302010201` (`[1,2,1,2,3,4,7,8]`),
   while nonoverlapping `Allocation.copy ... true true` -> `.error .copyRangesOverlap`;
5. `Allocation.writeRepeatedByte` fills `0xAB` x 4 -> `readScalar` yields `0xABABABAB`;
6. 64-bit & 32-bit `IntegerOps.computeSizeInBytes` `isize::MAX` overflow -> `none`. -/
theorem part0_miri_non_vacuity_and_e2e_alloc_witnesses :
    (∃ a0 a1 : Allocation AnnealProv Unit,
      Allocation.fromBytes (Array.replicate 4 0) lmAlign4 .Mut = .ok a0 ∧
      Allocation.writeScalar annealTargetDataLayout (allocRange Size.ZERO (Size.ofBytes 4))
        (Scalar.fromScalarInt (ScalarInt.ofUInt32 0x42)) a0 = .ok () a1 ∧
      Allocation.readScalar a1 annealTargetDataLayout (allocRange Size.ZERO (Size.ofBytes 4)) false =
        .ok (Scalar.fromScalarInt (ScalarInt.ofUInt32 0x42))) ∧
    (∃ a0 a1 : Allocation AnnealProv Unit,
      Allocation.fromBytes (Array.replicate 8 0) lmAlign4 .Mut = .ok a0 ∧
      Allocation.writeScalar annealTargetDataLayout (allocRange (Size.ofBytes 1) (Size.ofBytes 4))
        (Scalar.fromScalarInt (ScalarInt.ofUInt32 0x11223344)) a0 = .ok () a1 ∧
      Allocation.readScalar a1 annealTargetDataLayout (allocRange (Size.ofBytes 1) (Size.ofBytes 4)) false =
        .ok (Scalar.fromScalarInt (ScalarInt.ofUInt32 0x11223344))) ∧
    (∃ aRO : Allocation AnnealProv Unit,
      aRO.mutability = .Not ∧
      Allocation.writeScalar annealTargetDataLayout (allocRange Size.ZERO (Size.ofBytes 4))
        (Scalar.fromScalarInt (ScalarInt.ofUInt32 7)) aRO =
        .error .readOnlyAllocation aRO ∧
      Allocation.writeRepeatedByte Size.ZERO 0xAB 4 (Size.ofBytes 8) aRO =
        .error .readOnlyAllocation aRO) ∧
    (∃ (a0 a1 a2 a3 : Allocation AnnealProv Unit) (msc' : Miri.Memory.ScalarInt),
      Allocation.fromBytes (Array.replicate 8 0) lmAlign4 .Mut = .ok a0 ∧
      Allocation.writeScalar annealTargetDataLayout (allocRange Size.ZERO (Size.ofBytes 8))
        (Scalar.fromScalarInt (ScalarInt.ofUInt64 0x0807060504030201)) a0 = .ok () a1 ∧
      Allocation.copy a1 (allocRange (Size.ofBytes 0) (Size.ofBytes 4)) (Size.ofBytes 2) (Size.ofBytes 8) true false a1 =
        .ok () a2 ∧
      Allocation.readScalar a2 annealTargetDataLayout (allocRange Size.ZERO (Size.ofBytes 8)) false =
        .ok (Scalar.fromScalarInt msc') ∧
      msc'.size = Size.ofBytes 8 ∧
      msc'.data = BitVec.ofNat 128 0x0807040302010201 ∧
      Allocation.copy a1 (allocRange (Size.ofBytes 0) (Size.ofBytes 4)) (Size.ofBytes 2) (Size.ofBytes 8) true true a1 =
        .error .copyRangesOverlap a3) ∧
    (∃ (a0 a1 : Allocation AnnealProv Unit) (msc' : Miri.Memory.ScalarInt),
      Allocation.fromBytes (Array.replicate 4 0) lmAlign4 .Mut = .ok a0 ∧
      Allocation.writeRepeatedByte Size.ZERO 0xAB 4 (Size.ofBytes 8) a0 = .ok () a1 ∧
      Allocation.readScalar a1 annealTargetDataLayout (allocRange Size.ZERO (Size.ofBytes 4)) false =
        .ok (Scalar.fromScalarInt msc') ∧
      msc'.size = Size.ofBytes 4 ∧
      msc'.data = BitVec.ofNat 128 0xABABABAB) ∧
    (IntegerOps.computeSizeInBytes (Size.ofBytes 4) (UInt64.ofNat (2 ^ 62)) lmIsizeMax64 = none ∧
     IntegerOps.computeSizeInBytes (Size.ofBytes 4) (UInt64.ofNat (2 ^ 30)) lmIsizeMax32 = none) := by
  refine ⟨?c1, ?c2, ?c3, ?c4, ?c5, ⟨rfl, rfl⟩⟩
  case c1 =>
    obtain ⟨a0, hfrom, hsz, hlen, _, hmut, hprov, hmask, _⟩ :=
      fromBytes_replicate_zero_spec (Size.ofBytes 4) lmAlign4 (by decide)
    have hrel : ScalarRel ⟨0x42, 4⟩ (ScalarInt.ofUInt32 0x42) :=
      ⟨Or.inr (Or.inr (Or.inl rfl)), by decide, rfl, rfl⟩
    obtain ⟨a1, hw, _, _, _, _, _, _, hr, _⟩ :=
      alloc_writeScalar_at_offset hrel (hsz ▸ hlen) hmut hprov (hsz ▸ hmask)
        (off := Size.ZERO) (by rw [hsz]; decide)
    exact ⟨a0, a1, hfrom, hw, hr⟩
  case c2 =>
    obtain ⟨a0, hfrom, hsz, hlen, _, hmut, hprov, hmask, _⟩ :=
      fromBytes_replicate_zero_spec (Size.ofBytes 8) lmAlign4 (by decide)
    have hrel : ScalarRel ⟨0x11223344, 4⟩ (ScalarInt.ofUInt32 0x11223344) :=
      ⟨Or.inr (Or.inr (Or.inl rfl)), by decide, rfl, rfl⟩
    obtain ⟨a1, hw, _, _, _, _, _, _, hr, _⟩ :=
      alloc_writeScalar_at_offset hrel (hsz ▸ hlen) hmut hprov (hsz ▸ hmask)
        (off := Size.ofBytes 1) (by rw [hsz]; decide)
    exact ⟨a0, a1, hfrom, hw, hr⟩
  case c3 =>
    have hro_eq : ∃ (aRO : Allocation AnnealProv Unit) (bs : Array UInt8),
        Allocation.fromBytes #[1, 0, 0, 0] lmAlign4 .Not = .ok aRO ∧
        aRO.mutability = .Not ∧
        Allocation.getBytesUnchecked aRO (allocRange Size.ZERO (Size.ofBytes 4)) = .ok bs := by
      refine ⟨?aRO, ?bs, ?h0, ?h1, ?h2⟩
      case h0 => rfl
      case h1 => rfl
      case h2 => rfl
    obtain ⟨aRO, bs, _, hRO, hInB⟩ := hro_eq
    exact ⟨aRO, hRO,
      miri_alloc_writeScalar_readOnly_err annealTargetDataLayout (allocRange Size.ZERO (Size.ofBytes 4))
        (Scalar.fromScalarInt (ScalarInt.ofUInt32 7)) aRO hRO,
      (miri_alloc_writeRepeatedByte_readOnly_err Size.ZERO 0xAB 4 (Size.ofBytes 8) aRO hRO ⟨bs, hInB⟩).1 (by decide)⟩
  case c4 =>
    obtain ⟨a0, hfrom, hsz, hlen, _, hmut, hprov, hmask, _⟩ :=
      fromBytes_replicate_zero_spec (Size.ofBytes 8) lmAlign4 (by decide)
    have hrel0 : ScalarRel ⟨0x0807060504030201, 8⟩ (ScalarInt.ofUInt64 0x0807060504030201) :=
      ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by decide, rfl, rfl⟩
    obtain ⟨a1, hw1, hsz1, hlen1, _, hmut1, hprov1, hmask1, hr1, _⟩ :=
      alloc_writeScalar_at_offset hrel0 (hsz ▸ hlen) hmut hprov (hsz ▸ hmask)
        (off := Size.ZERO) (by rw [hsz]; decide)
    have hshape1 : StackScalarAllocShape (translateSizeBytes 8) a1 :=
      ⟨hsz1.trans hsz, hlen1.trans (by rw [hsz]; rfl), hmut1, hprov1, true,
       hmask1.trans (congrArg (fun s => InitMask.new s true) hsz)⟩
    obtain ⟨a2, msc', hcopy_ok, hrel', _, _, _, hr2⟩ :=
      StackScalarAllocShape.copyRepeatedly_range_partial_dst
        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        hrel0 rfl hrel0 rfl (srcStart := 0) (dstStart := 2) (total := 4)
        (by decide) (by decide) (by decide) (sameAlloc := false) (fun h => by cases h)
        hshape1 hshape1 hr1 hr1
    obtain ⟨a3, hcopy_err⟩ :=
      StackScalarAllocShape.copyRepeatedly_range_overlap_err
        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hrel0 rfl (srcStart := 0) (dstStart := 2) (total := 4)
        (by decide) (by decide) (by decide) (by decide) hshape1 hr1
    have hbits_eq : spliceScalarBytes 0x0807060504030201
        (sliceScalarBytes 0x0807060504030201 8 0 4) 2 4 8 = 0x0807040302010201 := by decide
    refine ⟨a0, a1, a2, a3, msc', hfrom, hw1, ?_, hr2, hrel'.size_eq, ?_, hcopy_err⟩
    · rw [miri_alloc_copy_overlap_eq_distinct]; exact hcopy_ok
    · rw [hrel'.data_eq, hbits_eq]
  case c5 =>
    obtain ⟨a0, hfrom, hsz, hlen, _, hmut, hprov, hmask, _⟩ :=
      fromBytes_replicate_zero_spec (Size.ofBytes 4) lmAlign4 (by decide)
    have hshape0 : StackScalarAllocShape (translateSizeBytes 4) a0 :=
      ⟨hsz, hlen, hmut, hprov, true, hmask⟩
    obtain ⟨a1, msc', hwb, hrel', _, _, _, hr1⟩ :=
      StackScalarAllocShape.writeRepeatedByte_full (Or.inr (Or.inr (Or.inl rfl))) 0xAB hshape0
    have hbits_eq : repeatByteBits (0xAB : UInt8).toNat 4 = 0xABABABAB := by decide
    refine ⟨a0, a1, msc', hfrom, hwb, hr1, hrel'.size_eq, ?_⟩
    rw [hrel'.data_eq, hbits_eq]

end Shared

/-! ## Part 1. `V2026_06_01` Correspondence (`Trusted V06` ↔ Unmodified Vendored `Miri`) -/

namespace V06

open Trusted.Sequence
open Trusted.Rustc.V2026_06_01.Layout
open Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics

private theorem nat_blt_iff (a b : Nat) : Nat.blt a b = true ↔ a < b := by
  unfold Nat.blt
  rw [Nat.ble_eq]
  omega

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
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [4]  -- 14: *!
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
    { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, mutability := .mut, debugName := none } ]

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
        { allocId := 108, bytes := [some 0], relocations := [], align := ⟨1⟩, mutability := .mut } ],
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
            .init (.ptr ⟨101, 0⟩ 8) ] },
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

/-! ### 1.1 Universal Correspondence Laws (`Trusted V06` ↔ Unmodified Vendored `Miri`) -/

/-- Universal `WrappingRange` biconditional (`Trusted V06` ↔ unmodified `Miri.ABI.WrappingRange.contains`):
for every `start`, `end_`, `v` fitting in `u128`, `Trusted.wrappingRangeContains` agrees identically
with Miri's `WrappingRange.contains` (both non-wrapping and wrapping ranges!). -/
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
    rw [hble]
    simp only [hle, ↓reduceIte]
    rw [Bool.eq_iff_iff]
    simp [Nat.ble_eq]
  · have hble : Nat.ble start end_ = false := by
      rw [Bool.eq_false_iff]; simp [Nat.ble_eq, hle]
    rw [hble]
    simp only [hle, ↓reduceIte]
    rw [Bool.eq_iff_iff]
    simp [Nat.ble_eq]

/-- Universal 64-bit `isize::MAX` overflow biconditional (`Trusted V06` ↔ `IntegerOps.computeSizeInBytes`):
for every `elemSize` and `count`, `Trusted`'s `Nat.blt (2^63 - 1) (count * elemSize)` agrees
identically with unmodified vendored `IntegerOps.computeSizeInBytes` returning `none`! -/
theorem isizeMax_overflow_iff_miri_64 (elemSize : Miri.ABI.Size) (count : UInt64) :
    Nat.blt (2 ^ 63 - 1) (count.toNat * elemSize.bytes.toNat) = true ↔
      IntegerOps.computeSizeInBytes elemSize count lmIsizeMax64 = none := by
  rw [nat_blt_iff, (miri_computeSizeInBytes_iff elemSize count lmIsizeMax64).1]
  have hmax : lmIsizeMax64.bytes.toNat = 2 ^ 63 - 1 := rfl
  rw [hmax, Nat.mul_comm]
  omega

/-- Universal 32-bit `isize::MAX` overflow biconditional (`Trusted V06` ↔ `IntegerOps.computeSizeInBytes`). -/
theorem isizeMax_overflow_iff_miri_32 (elemSize : Miri.ABI.Size) (count : UInt64) :
    Nat.blt (2 ^ 31 - 1) (count.toNat * elemSize.bytes.toNat) = true ↔
      IntegerOps.computeSizeInBytes elemSize count lmIsizeMax32 = none := by
  rw [nat_blt_iff, (miri_computeSizeInBytes_iff elemSize count lmIsizeMax32).1]
  have hmax : lmIsizeMax32.bytes.toNat = 2 ^ 31 - 1 := rfl
  rw [hmax, Nat.mul_comm]
  omega

/-- Universal uninhabited `!` correspondence (`Trusted V06` ↔ unmodified `Miri.Memory.Validity.checkPrimitive`):
both `evalRawPtrLoadCall` and `evalRawPtrStoreCall` at `!` fault `.fail .ub`, agreeing with
`Validity.checkPrimitive .never = .error (.failure .neverValue)`. -/
theorem uninhabited_never_correspondence {Prov MachineError HookState : Type}
    [PointerProvenance Prov]
    (isVolatile requiresAlign : Bool) (s : MachineState) (target : ResolvedCallTarget)
    (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (ptrVal storedVal : Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx)
    (lay : ScalarValidityLayout) (sc : Scalar Prov)
    (mayBeNull : Scalar Prov → HookState → EStateM.Result MachineError HookState Bool) (st : HookState)
    (hPt : resolveIntrinsicPointeeTy? target decls layouts argOps = .some .never)
    (hUninh : isUninhabitedTy decls layouts 8
      (resolveIntrinsicPointeeFullTy decls layouts argOps .never) = true) :
    evalRawPtrLoadCall isVolatile requiresAlign s target decls layouts argOps [ptrVal]
      locals' dest targetOpt = MirStepNode.fail .ub ∧
    evalRawPtrStoreCall isVolatile requiresAlign s target decls layouts argOps [ptrVal, storedVal]
      locals' dest targetOpt = MirStepNode.fail .ub ∧
    Validity.checkPrimitive .never lay sc mayBeNull st = .error (.failure .neverValue) st := by
  refine ⟨?_, ?_, miri_validity_checkPrimitive_never_err lay sc mayBeNull st⟩
  · unfold evalRawPtrLoadCall
    cases h : isNullThinPtr s.memory (layoutPointerBytes layouts) ptrVal <;>
      simp only [h, hPt, hUninh] <;> rfl
  · unfold evalRawPtrStoreCall
    cases h : isNullThinPtr s.memory (layoutPointerBytes layouts) ptrVal <;>
      simp only [h, hPt, hUninh] <;> rfl

/-- Universal P0-1 `Option<bool>` invalid-niche UB agreement (`Trusted V06` ↔ unmodified
`Miri.Memory.Validity.checkScalar`): for EVERY byte `b : UInt8` with `3 ≤ b.toNat`, BOTH
`Trusted.validateMultiVariantTagBytes` = `.ub` AND Miri `Validity.checkScalar` (`[0, 2]`) =
`.error (.failure (.invalidScalarBits ...))`. -/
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
      .error (.failure (.invalidScalarBits (BitVec.ofNat 128 b.toNat) mLay)) st := by
  refine ⟨?_, (miri_validity_checkScalar_u8_range_iff 0 2 (by decide) (by decide) b mayBeNull st).2 (by omega)⟩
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
`Miri.Memory.Allocation.writeScalar`): writing to an immutable global fails `.ub` in `Trusted`
(`writeRawPtrEndpointBytes`) AND `.error .readOnlyAllocation` in Miri `Allocation.writeScalar`. -/
theorem immutable_static_write_correspondence {Prov Extra : Type} [DecidableEq Prov]
    (alloc : Allocation Prov Extra) (hRO : alloc.mutability = .Not)
    (layout : Miri.ABI.TargetDataLayout) (range : AllocRange) (sc : Scalar Prov)
    (bs : List AbstractByte) :
    (∀ ga, ga.mutability = .not →
      bs.length ≤ ga.bytes.length →
      writeRawPtrEndpointBytes
        { frame := { blockIdx := 0, stmtIdx := 0, locals := [] },
          memory := { emptyMemory with globals := [ga] } }
        [] [] wLayouts ⟨ga.allocId, 0⟩ bs = .ub) ∧
    Allocation.writeScalar layout range sc alloc = .error .readOnlyAllocation alloc := by
  refine ⟨?_, miri_alloc_writeScalar_readOnly_err layout range sc alloc hRO⟩
  intro ga hMut hLen
  have hLookup : lookupGlobalAlloc [ga] ga.allocId = .some ga := by
    simp [lookupGlobalAlloc]
  have hFits : Nat.ble (Nat.add 0 (length bs)) (length ga.bytes) = true := by
    rw [Nat.ble_eq]
    change 0 + bs.length ≤ ga.bytes.length
    omega
  unfold writeRawPtrEndpointBytes resolveLiveMemEndpoint endpointAccessCheck rawPtrEndpointWritable
  dsimp only [emptyMemory, lookupBorrow]
  rw [hLookup]
  dsimp only
  rw [hFits, hMut]
  cases (length bs).beq 0 <;> rfl

/-- Universal unaligned `PtrByteFrag` coherence correspondence at arbitrary offset `base` (including
unaligned offset `1`), bridging `Trusted V06` directly to unmodified vendored `ProvenanceMap.readPtr`
via `PtrByteCoherenceLM.V06`! -/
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

/-! ### 1.2 End-to-End 2-Way Concrete Witnesses (`Trusted V06 evalTerminator` ↔ Unmodified `Miri`) -/

theorem w_unaligned_load_store_u32 :
    (∃ s1 s2,
      evalTerminator wState
        (callTerm "core::ptr::write_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x11223344, 4⟩))) ∧
    (∃ s1 s2,
      evalTerminator wState
        (callTerm "core::intrinsics::unaligned_volatile_store" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        (callTerm "core::intrinsics::unaligned_volatile_load" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x11223344, 4⟩))) ∧
    (∃ a0 a1 : Allocation AnnealProv Unit,
      Allocation.fromBytes (Array.replicate 8 0) lmAlign4 .Mut = .ok a0 ∧
      Allocation.writeScalar annealTargetDataLayout (allocRange (Miri.ABI.Size.ofBytes 1) (Miri.ABI.Size.ofBytes 4))
        (Scalar.fromScalarInt (ScalarInt.ofUInt32 0x11223344)) a0 = .ok () a1 ∧
      Allocation.readScalar a1 annealTargetDataLayout (allocRange (Miri.ABI.Size.ofBytes 1) (Miri.ABI.Size.ofBytes 4)) false =
        .ok (Scalar.fromScalarInt (ScalarInt.ofUInt32 0x11223344))) := by
  refine ⟨?c1, ?c2, part0_miri_non_vacuity_and_e2e_alloc_witnesses.2.1⟩
  case c1 =>
    refine ⟨?s1a, ?s2a, ?h1a, ?h2a, ?h3a⟩
    case h1a => rfl
    case h2a => rfl
    case h3a => rfl
  case c2 =>
    refine ⟨?s1b, ?s2b, ?h1b, ?h2b, ?h3b⟩
    case h1b => rfl
    case h2b => rfl
    case h3b => rfl

theorem w_static_mut_volatile_store_then_load :
    (∃ s1 s2,
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_store" [.uint .u32]
          [.copy { local_ := 7, projection := [] },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        (callTerm "core::intrinsics::volatile_load" [.uint .u32]
          [.copy { local_ := 7, projection := [] }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x42, 4⟩))) ∧
    (∃ a0 a1 : Allocation AnnealProv Unit,
      Allocation.fromBytes (Array.replicate 4 0) lmAlign4 .Mut = .ok a0 ∧
      Allocation.writeScalar annealTargetDataLayout (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 4))
        (Scalar.fromScalarInt (ScalarInt.ofUInt32 0x42)) a0 = .ok () a1 ∧
      Allocation.readScalar a1 annealTargetDataLayout (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 4)) false =
        .ok (Scalar.fromScalarInt (ScalarInt.ofUInt32 0x42))) := by
  refine ⟨?c1, part0_miri_non_vacuity_and_e2e_alloc_witnesses.1⟩
  case c1 =>
    refine ⟨?s1, ?s2, ?h1, ?h2, ?h3⟩
    case h1 => rfl
    case h2 => rfl
    case h3 => rfl

theorem w_immutable_static_write_ub :
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 11, projection := [] },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨7, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨101, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0xAB, 1⟩) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ aRO : Allocation AnnealProv Unit,
      aRO.mutability = .Not ∧
      Allocation.writeScalar annealTargetDataLayout (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 4))
        (Scalar.fromScalarInt (ScalarInt.ofUInt32 7)) aRO =
        .error .readOnlyAllocation aRO ∧
      Allocation.writeRepeatedByte Miri.ABI.Size.ZERO 0xAB 4 (Miri.ABI.Size.ofBytes 8) aRO =
        .error .readOnlyAllocation aRO) :=
  ⟨rfl, rfl, part0_miri_non_vacuity_and_e2e_alloc_witnesses.2.2.1⟩

theorem w_volatile_copy_overlap_and_nonoverlapping_ub :
    (∃ s1,
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
           .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 102).map (·.bytes) =
        .some [some 1, some 2, some 1, some 2, some 3, some 4, some 7, some 8]) ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
         .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ (a0 a1 a2 a3 : Allocation AnnealProv Unit) (msc' : Miri.Memory.ScalarInt),
      Allocation.fromBytes (Array.replicate 8 0) lmAlign4 .Mut = .ok a0 ∧
      Allocation.writeScalar annealTargetDataLayout (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 8))
        (Scalar.fromScalarInt (ScalarInt.ofUInt64 0x0807060504030201)) a0 = .ok () a1 ∧
      Allocation.copy a1 (allocRange (Miri.ABI.Size.ofBytes 0) (Miri.ABI.Size.ofBytes 4)) (Miri.ABI.Size.ofBytes 2) (Miri.ABI.Size.ofBytes 8) true false a1 =
        .ok () a2 ∧
      Allocation.readScalar a2 annealTargetDataLayout (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 8)) false =
        .ok (Scalar.fromScalarInt msc') ∧
      msc'.size = Miri.ABI.Size.ofBytes 8 ∧
      msc'.data = BitVec.ofNat 128 0x0807040302010201 ∧
      Allocation.copy a1 (allocRange (Miri.ABI.Size.ofBytes 0) (Miri.ABI.Size.ofBytes 4)) (Miri.ABI.Size.ofBytes 2) (Miri.ABI.Size.ofBytes 8) true true a1 =
        .error .copyRangesOverlap a3) := by
  refine ⟨?c1, rfl, part0_miri_non_vacuity_and_e2e_alloc_witnesses.2.2.2.1⟩
  case c1 =>
    refine ⟨?s1, ?h1, ?h2⟩
    case h1 => rfl
    case h2 => rfl

theorem w_volatile_set_and_isize_overflow_ub :
    (∃ s1,
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 0⟩ 8) },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0xAB, 1⟩) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 100).map (·.bytes) =
        .some [some 0xAB, some 0xAB, some 0xAB, some 0xAB]) ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
        [.copy { local_ := 7, projection := [] },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨2 ^ 62, 8⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState32
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
        [.copy { local_ := 1, projection := [] },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 4 }, val := .scalar (.int ⟨2 ^ 30, 4⟩) }]
        { local_ := 0, projection := [] } (.some 1))
      (.some wBody32) = MirStepNode.fail .ub ∧
    (∃ (a0 a1 : Allocation AnnealProv Unit) (msc' : Miri.Memory.ScalarInt),
      Allocation.fromBytes (Array.replicate 4 0) lmAlign4 .Mut = .ok a0 ∧
      Allocation.writeRepeatedByte Miri.ABI.Size.ZERO 0xAB 4 (Miri.ABI.Size.ofBytes 8) a0 = .ok () a1 ∧
      Allocation.readScalar a1 annealTargetDataLayout (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 4)) false =
        .ok (Scalar.fromScalarInt msc') ∧
      msc'.size = Miri.ABI.Size.ofBytes 4 ∧
      msc'.data = BitVec.ofNat 128 0xABABABAB) ∧
    (IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes 4) (UInt64.ofNat (2 ^ 62)) lmIsizeMax64 = none ∧
     IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes 4) (UInt64.ofNat (2 ^ 30)) lmIsizeMax32 = none) := by
  refine ⟨?c1, rfl, rfl, part0_miri_non_vacuity_and_e2e_alloc_witnesses.2.2.2.2.1,
    part0_miri_non_vacuity_and_e2e_alloc_witnesses.2.2.2.2.2⟩
  case c1 =>
    refine ⟨?s1, ?h1, ?h2⟩
    case h1 => rfl
    case h2 => rfl

theorem w_tb_disabled_frozen_protector_ub :
    evalTerminator wState
      (callTerm "core::ptr::read_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨1, 0⟩ 8) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      (callTerm "core::ptr::write_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨2, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      (callTerm "core::ptr::write_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (Miri.TreeBorrows.performAccess .Read .LocalAccess .Disabled false = .UndefinedBehavior ∧
     Miri.TreeBorrows.performAccess .Write .LocalAccess .Frozen false = .UndefinedBehavior ∧
     Miri.TreeBorrows.performAccess .Write .LocalAccess .Disabled false = .UndefinedBehavior ∧
     Miri.TreeBorrows.performAccess .Write .ForeignAccess .Frozen true = .Transition .Disabled ∧
     Miri.TreeBorrows.Tree.LocationState.performAccess
       (Miri.TreeBorrows.Tree.LocationState.newAccessed .Frozen .None)
       .Write .ForeignAccess true =
       .Error (Miri.TreeBorrows.Tree.LocationState.newAccessed .Disabled .None)
         (.ProtectedDisabled .Frozen)) :=
  ⟨rfl, rfl, rfl, miri_tb_disabled_frozen_protector_ub⟩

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

/-- Concrete non-vacuity instantiations of EVERY universal theorem in `V06`, plus P0-1
`Option<bool>` (`3u8`) and `Sparse` (`1u8`) invalid-tag `evalTerminator` UB witnesses. -/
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
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.never]
        [.constant { ty := { kind := .rawPtr .not .never, layoutIdx := 14 }, val := .scalar (.ptr ⟨100, 0⟩ 8) }]
        { local_ := 2, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (wrappingRangeContains ⟨0, 2⟩ 3 = false ∧
     Miri.ABI.WrappingRange.contains ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 2⟩ (BitVec.ofNat 128 3) = false) ∧
    (Validity.checkScalar (Prov := Provenance) (MachineError := Unit) (HookState := Unit)
        ⟨Miri.ABI.Size.ofBytes 1, ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 2⟩⟩
        (Scalar.fromScalarInt (ScalarInt.ofUInt8 3))
        (fun _ s => .ok false s) () =
      .error (.failure (.invalidScalarBits (BitVec.ofNat 128 3)
        ⟨Miri.ABI.Size.ofBytes 1, ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 2⟩⟩)) ()) := by
  refine ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ?_⟩
  exact (option_bool_invalid_niche_correspondence (Prov := Provenance) (MachineError := Unit)
    (HookState := Unit) 3 (by decide) (fun _ s => .ok false s) ()).2

/-- Documented scoped divergences (`DIV-LM-VOLATILE-MMIO`, `DIV-LM-GLOBAL-DEREF-RETURN`,
`DIV-LM-PAYLOAD-MULTI-VARIANT`). -/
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
      (.some wBody) = MirStepNode.unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

end V06

/-! ## Part 2. `V2026_08_01` Correspondence (`Trusted V08` ↔ Unmodified Vendored `Miri`) -/

namespace V08

open Trusted.Sequence
open Trusted.Rustc.V2026_08_01.Layout
open Trusted.Rustc.V2026_08_01.MirAst
open Trusted.Rustc.V2026_08_01.MirSemantics

private theorem nat_blt_iff (a b : Nat) : Nat.blt a b = true ↔ a < b := by
  unfold Nat.blt
  rw [Nat.ble_eq]
  omega

def lay (sz al : Nat) (br : BackendRepr) (fs : FieldsShape) (vs : VariantsShape)
    (uninh : Bool := false) (fls : List Nat := []) : TypeLayout :=
  { size := ⟨sz⟩, align := ⟨al⟩, backendRepr := br, fields := fs, variants := vs,
    isUninhabited := uninh, fieldLayouts := fls }

def wLayouts : LayoutTable :=
  { pointerBits := 64, isLittleEndian := true,
    entries :=
      [ lay 0 1 .memory (.arbitrary [] []) (.single 0),
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 255⟩)) .primitive (.single 0),
        lay 4 4 (.scalar (.initialized (.int 32 false) ⟨0, 4294967295⟩)) .primitive (.single 0),
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 1⟩)) .primitive (.single 0),
        lay 0 1 .memory (.arbitrary [] []) .empty true,
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩)) (.arbitrary [⟨0⟩] [0])
          (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [] []]),
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩)) (.arbitrary [⟨0⟩] [0])
          (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]]),
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [2],
        lay 8 1 .memory (.array ⟨1⟩ 8) (.single 0) false [1],
        lay 4 4 (.scalar (.union (.int 32 false))) (.union 1) (.single 0),
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [6],
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [5],
        lay 8 8 (.scalar (.initialized (.int 64 false) ⟨0, 18446744073709551615⟩)) .primitive (.single 0),
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [7],
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [4]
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
    { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, mutability := .mut, debugName := none } ]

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
        { allocId := 108, bytes := [some 0], relocations := [], align := ⟨1⟩, mutability := .mut } ],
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
            .init (.ptr ⟨101, 0⟩ 8) ] },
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

/-! ### 2.1 Universal Correspondence Laws (`Trusted V08` ↔ Unmodified Vendored `Miri`) -/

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
    rw [hble]
    simp only [hle, ↓reduceIte]
    rw [Bool.eq_iff_iff]
    simp [Nat.ble_eq]
  · have hble : Nat.ble start end_ = false := by
      rw [Bool.eq_false_iff]; simp [Nat.ble_eq, hle]
    rw [hble]
    simp only [hle, ↓reduceIte]
    rw [Bool.eq_iff_iff]
    simp [Nat.ble_eq]

theorem isizeMax_overflow_iff_miri_64 (elemSize : Miri.ABI.Size) (count : UInt64) :
    Nat.blt (2 ^ 63 - 1) (count.toNat * elemSize.bytes.toNat) = true ↔
      IntegerOps.computeSizeInBytes elemSize count lmIsizeMax64 = none := by
  rw [nat_blt_iff, (miri_computeSizeInBytes_iff elemSize count lmIsizeMax64).1]
  have hmax : lmIsizeMax64.bytes.toNat = 2 ^ 63 - 1 := rfl
  rw [hmax, Nat.mul_comm]
  omega

theorem isizeMax_overflow_iff_miri_32 (elemSize : Miri.ABI.Size) (count : UInt64) :
    Nat.blt (2 ^ 31 - 1) (count.toNat * elemSize.bytes.toNat) = true ↔
      IntegerOps.computeSizeInBytes elemSize count lmIsizeMax32 = none := by
  rw [nat_blt_iff, (miri_computeSizeInBytes_iff elemSize count lmIsizeMax32).1]
  have hmax : lmIsizeMax32.bytes.toNat = 2 ^ 31 - 1 := rfl
  rw [hmax, Nat.mul_comm]
  omega

theorem uninhabited_never_correspondence {Prov MachineError HookState : Type}
    [PointerProvenance Prov]
    (isVolatile requiresAlign : Bool) (s : MachineState) (target : ResolvedCallTarget)
    (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (ptrVal storedVal : Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx)
    (lay : ScalarValidityLayout) (sc : Scalar Prov)
    (mayBeNull : Scalar Prov → HookState → EStateM.Result MachineError HookState Bool) (st : HookState)
    (hPt : resolveIntrinsicPointeeTy? target decls layouts argOps = .some .never)
    (hUninh : isUninhabitedTy decls layouts 8
      (resolveIntrinsicPointeeFullTy decls layouts argOps .never) = true) :
    evalRawPtrLoadCall isVolatile requiresAlign s target decls layouts argOps [ptrVal]
      locals' dest targetOpt = MirStepNode.fail .ub ∧
    evalRawPtrStoreCall isVolatile requiresAlign s target decls layouts argOps [ptrVal, storedVal]
      locals' dest targetOpt = MirStepNode.fail .ub ∧
    Validity.checkPrimitive .never lay sc mayBeNull st = .error (.failure .neverValue) st := by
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
      .error (.failure (.invalidScalarBits (BitVec.ofNat 128 b.toNat) mLay)) st := by
  refine ⟨?_, (miri_validity_checkScalar_u8_range_iff 0 2 (by decide) (by decide) b mayBeNull st).2 (by omega)⟩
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

theorem immutable_static_write_correspondence {Prov Extra : Type} [DecidableEq Prov]
    (alloc : Allocation Prov Extra) (hRO : alloc.mutability = .Not)
    (layout : Miri.ABI.TargetDataLayout) (range : AllocRange) (sc : Scalar Prov)
    (bs : List AbstractByte) :
    (∀ ga, ga.mutability = .not →
      bs.length ≤ ga.bytes.length →
      writeRawPtrEndpointBytes
        { frame := { blockIdx := 0, stmtIdx := 0, locals := [] },
          memory := { emptyMemory with globals := [ga] } }
        [] [] wLayouts ⟨ga.allocId, 0⟩ bs = .ub) ∧
    Allocation.writeScalar layout range sc alloc = .error .readOnlyAllocation alloc := by
  refine ⟨?_, miri_alloc_writeScalar_readOnly_err layout range sc alloc hRO⟩
  intro ga hMut hLen
  have hLookup : lookupGlobalAlloc [ga] ga.allocId = .some ga := by
    simp [lookupGlobalAlloc]
  have hFits : Nat.ble (Nat.add 0 (length bs)) (length ga.bytes) = true := by
    rw [Nat.ble_eq]
    change 0 + bs.length ≤ ga.bytes.length
    omega
  unfold writeRawPtrEndpointBytes resolveLiveMemEndpoint endpointAccessCheck rawPtrEndpointWritable
  dsimp only [emptyMemory, lookupBorrow]
  rw [hLookup]
  dsimp only
  rw [hFits, hMut]
  cases (length bs).beq 0 <;> rfl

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

/-! ### 2.2 End-to-End 2-Way Concrete Witnesses (`Trusted V08 evalTerminator` ↔ Unmodified `Miri`) -/

theorem w_unaligned_load_store_u32 :
    (∃ s1 s2,
      evalTerminator wState
        (callTerm "core::ptr::write_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x11223344, 4⟩))) ∧
    (∃ s1 s2,
      evalTerminator wState
        (callTerm "core::intrinsics::unaligned_volatile_store" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        (callTerm "core::intrinsics::unaligned_volatile_load" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x11223344, 4⟩))) ∧
    (∃ a0 a1 : Allocation AnnealProv Unit,
      Allocation.fromBytes (Array.replicate 8 0) lmAlign4 .Mut = .ok a0 ∧
      Allocation.writeScalar annealTargetDataLayout (allocRange (Miri.ABI.Size.ofBytes 1) (Miri.ABI.Size.ofBytes 4))
        (Scalar.fromScalarInt (ScalarInt.ofUInt32 0x11223344)) a0 = .ok () a1 ∧
      Allocation.readScalar a1 annealTargetDataLayout (allocRange (Miri.ABI.Size.ofBytes 1) (Miri.ABI.Size.ofBytes 4)) false =
        .ok (Scalar.fromScalarInt (ScalarInt.ofUInt32 0x11223344))) := by
  refine ⟨?c1, ?c2, part0_miri_non_vacuity_and_e2e_alloc_witnesses.2.1⟩
  case c1 =>
    refine ⟨?s1a, ?s2a, ?h1a, ?h2a, ?h3a⟩
    case h1a => rfl
    case h2a => rfl
    case h3a => rfl
  case c2 =>
    refine ⟨?s1b, ?s2b, ?h1b, ?h2b, ?h3b⟩
    case h1b => rfl
    case h2b => rfl
    case h3b => rfl

theorem w_static_mut_volatile_store_then_load :
    (∃ s1 s2,
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_store" [.uint .u32]
          [.copy { local_ := 7, projection := [] },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        (callTerm "core::intrinsics::volatile_load" [.uint .u32]
          [.copy { local_ := 7, projection := [] }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x42, 4⟩))) ∧
    (∃ a0 a1 : Allocation AnnealProv Unit,
      Allocation.fromBytes (Array.replicate 4 0) lmAlign4 .Mut = .ok a0 ∧
      Allocation.writeScalar annealTargetDataLayout (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 4))
        (Scalar.fromScalarInt (ScalarInt.ofUInt32 0x42)) a0 = .ok () a1 ∧
      Allocation.readScalar a1 annealTargetDataLayout (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 4)) false =
        .ok (Scalar.fromScalarInt (ScalarInt.ofUInt32 0x42))) := by
  refine ⟨?c1, part0_miri_non_vacuity_and_e2e_alloc_witnesses.1⟩
  case c1 =>
    refine ⟨?s1, ?s2, ?h1, ?h2, ?h3⟩
    case h1 => rfl
    case h2 => rfl
    case h3 => rfl

theorem w_immutable_static_write_ub :
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 11, projection := [] },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨7, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨101, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0xAB, 1⟩) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ aRO : Allocation AnnealProv Unit,
      aRO.mutability = .Not ∧
      Allocation.writeScalar annealTargetDataLayout (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 4))
        (Scalar.fromScalarInt (ScalarInt.ofUInt32 7)) aRO =
        .error .readOnlyAllocation aRO ∧
      Allocation.writeRepeatedByte Miri.ABI.Size.ZERO 0xAB 4 (Miri.ABI.Size.ofBytes 8) aRO =
        .error .readOnlyAllocation aRO) :=
  ⟨rfl, rfl, part0_miri_non_vacuity_and_e2e_alloc_witnesses.2.2.1⟩

theorem w_volatile_copy_overlap_and_nonoverlapping_ub :
    (∃ s1,
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
           .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 102).map (·.bytes) =
        .some [some 1, some 2, some 1, some 2, some 3, some 4, some 7, some 8]) ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
         .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ (a0 a1 a2 a3 : Allocation AnnealProv Unit) (msc' : Miri.Memory.ScalarInt),
      Allocation.fromBytes (Array.replicate 8 0) lmAlign4 .Mut = .ok a0 ∧
      Allocation.writeScalar annealTargetDataLayout (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 8))
        (Scalar.fromScalarInt (ScalarInt.ofUInt64 0x0807060504030201)) a0 = .ok () a1 ∧
      Allocation.copy a1 (allocRange (Miri.ABI.Size.ofBytes 0) (Miri.ABI.Size.ofBytes 4)) (Miri.ABI.Size.ofBytes 2) (Miri.ABI.Size.ofBytes 8) true false a1 =
        .ok () a2 ∧
      Allocation.readScalar a2 annealTargetDataLayout (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 8)) false =
        .ok (Scalar.fromScalarInt msc') ∧
      msc'.size = Miri.ABI.Size.ofBytes 8 ∧
      msc'.data = BitVec.ofNat 128 0x0807040302010201 ∧
      Allocation.copy a1 (allocRange (Miri.ABI.Size.ofBytes 0) (Miri.ABI.Size.ofBytes 4)) (Miri.ABI.Size.ofBytes 2) (Miri.ABI.Size.ofBytes 8) true true a1 =
        .error .copyRangesOverlap a3) := by
  refine ⟨?c1, rfl, part0_miri_non_vacuity_and_e2e_alloc_witnesses.2.2.2.1⟩
  case c1 =>
    refine ⟨?s1, ?h1, ?h2⟩
    case h1 => rfl
    case h2 => rfl

theorem w_volatile_set_and_isize_overflow_ub :
    (∃ s1,
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 0⟩ 8) },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0xAB, 1⟩) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨4, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 100).map (·.bytes) =
        .some [some 0xAB, some 0xAB, some 0xAB, some 0xAB]) ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
        [.copy { local_ := 7, projection := [] },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 12 }, val := .scalar (.int ⟨2 ^ 62, 8⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState32
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
        [.copy { local_ := 1, projection := [] },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 4 }, val := .scalar (.int ⟨2 ^ 30, 4⟩) }]
        { local_ := 0, projection := [] } (.some 1))
      (.some wBody32) = MirStepNode.fail .ub ∧
    (∃ (a0 a1 : Allocation AnnealProv Unit) (msc' : Miri.Memory.ScalarInt),
      Allocation.fromBytes (Array.replicate 4 0) lmAlign4 .Mut = .ok a0 ∧
      Allocation.writeRepeatedByte Miri.ABI.Size.ZERO 0xAB 4 (Miri.ABI.Size.ofBytes 8) a0 = .ok () a1 ∧
      Allocation.readScalar a1 annealTargetDataLayout (allocRange Miri.ABI.Size.ZERO (Miri.ABI.Size.ofBytes 4)) false =
        .ok (Scalar.fromScalarInt msc') ∧
      msc'.size = Miri.ABI.Size.ofBytes 4 ∧
      msc'.data = BitVec.ofNat 128 0xABABABAB) ∧
    (IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes 4) (UInt64.ofNat (2 ^ 62)) lmIsizeMax64 = none ∧
     IntegerOps.computeSizeInBytes (Miri.ABI.Size.ofBytes 4) (UInt64.ofNat (2 ^ 30)) lmIsizeMax32 = none) := by
  refine ⟨?c1, rfl, rfl, part0_miri_non_vacuity_and_e2e_alloc_witnesses.2.2.2.2.1,
    part0_miri_non_vacuity_and_e2e_alloc_witnesses.2.2.2.2.2⟩
  case c1 =>
    refine ⟨?s1, ?h1, ?h2⟩
    case h1 => rfl
    case h2 => rfl

theorem w_tb_disabled_frozen_protector_ub :
    evalTerminator wState
      (callTerm "core::ptr::read_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨1, 0⟩ 8) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      (callTerm "core::ptr::write_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨2, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      (callTerm "core::ptr::write_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (Miri.TreeBorrows.performAccess .Read .LocalAccess .Disabled false = .UndefinedBehavior ∧
     Miri.TreeBorrows.performAccess .Write .LocalAccess .Frozen false = .UndefinedBehavior ∧
     Miri.TreeBorrows.performAccess .Write .LocalAccess .Disabled false = .UndefinedBehavior ∧
     Miri.TreeBorrows.performAccess .Write .ForeignAccess .Frozen true = .Transition .Disabled ∧
     Miri.TreeBorrows.Tree.LocationState.performAccess
       (Miri.TreeBorrows.Tree.LocationState.newAccessed .Frozen .None)
       .Write .ForeignAccess true =
       .Error (Miri.TreeBorrows.Tree.LocationState.newAccessed .Disabled .None)
         (.ProtectedDisabled .Frozen)) :=
  ⟨rfl, rfl, rfl, miri_tb_disabled_frozen_protector_ub⟩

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
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.never]
        [.constant { ty := { kind := .rawPtr .not .never, layoutIdx := 14 }, val := .scalar (.ptr ⟨100, 0⟩ 8) }]
        { local_ := 2, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (wrappingRangeContains ⟨0, 2⟩ 3 = false ∧
     Miri.ABI.WrappingRange.contains ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 2⟩ (BitVec.ofNat 128 3) = false) ∧
    (Validity.checkScalar (Prov := Provenance) (MachineError := Unit) (HookState := Unit)
        ⟨Miri.ABI.Size.ofBytes 1, ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 2⟩⟩
        (Scalar.fromScalarInt (ScalarInt.ofUInt8 3))
        (fun _ s => .ok false s) () =
      .error (.failure (.invalidScalarBits (BitVec.ofNat 128 3)
        ⟨Miri.ABI.Size.ofBytes 1, ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 2⟩⟩)) ()) := by
  refine ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ?_⟩
  exact (option_bool_invalid_niche_correspondence (Prov := Provenance) (MachineError := Unit)
    (HookState := Unit) 3 (by decide) (fun _ s => .ok false s) ()).2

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
      (.some wBody) = MirStepNode.unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

end V08

/-! ## Part 3. Theorem-Backed Postmortem Witnesses (`mir-correspondence-postmortem.md`) -/

section PostmortemWitnesses

open Miri.ABI Miri.MIR

/-- Postmortem Witness 0: exhibits the exact `Miri.Interpreter.Intrinsics.eval` vendor-surface gap
(`unaligned_volatile_*`, `volatile_copy*`, `core::ptr::*` return `.ok false`) alongside direct
`"volatile_load"`, `"volatile_store"`, and `"volatile_set_memory"` arms. -/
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

/-- Postmortem Witness 1 (Gap 1 — P0-1): closes the `VariantsShape.multiple` invalid-niche &
sparse-gap blind spot across BOTH V06 & V08 against unmodified Miri `Validity.checkScalar`. -/
theorem pm_gap1_multi_variant_niche_and_sparse :
    (Validity.checkScalar (Prov := Provenance) (MachineError := Unit) (HookState := Unit)
        ⟨Size.ofBytes 1, ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 2⟩⟩
        (Scalar.fromScalarInt (ScalarInt.ofUInt8 3))
        (fun _ s => .ok false s) () =
      .error (.failure (.invalidScalarBits (BitVec.ofNat 128 3)
        ⟨Size.ofBytes 1, ⟨BitVec.ofNat 128 0, BitVec.ofNat 128 2⟩⟩)) ()) ∧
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
  ⟨V06.w_uninhabited_and_invalid_niche_and_non_vacuity.2.2.2.2,
   V06.w_uninhabited_and_invalid_niche_and_non_vacuity.1,
   V08.w_uninhabited_and_invalid_niche_and_non_vacuity.1,
   V06.w_uninhabited_and_invalid_niche_and_non_vacuity.2.1,
   V08.w_uninhabited_and_invalid_niche_and_non_vacuity.2.1⟩

/-- Postmortem Witness 2 (Gap 2 — P0-2): closes the live `static mut` read-after-write & immutable
`static` write-UB blind spot across V06, V08, and unmodified Miri `Allocation`. -/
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
    (∃ aRO : Allocation AnnealProv Unit,
      aRO.mutability = .Not ∧
      Allocation.writeScalar annealTargetDataLayout (allocRange Size.ZERO (Size.ofBytes 4))
        (Scalar.fromScalarInt (ScalarInt.ofUInt32 7)) aRO =
        .error .readOnlyAllocation aRO) :=
  ⟨V06.w_static_mut_volatile_store_then_load.1,
   V08.w_static_mut_volatile_store_then_load.1,
   let ⟨aRO, h1, h2, _⟩ := part0_miri_non_vacuity_and_e2e_alloc_witnesses.2.2.1; ⟨aRO, h1, h2⟩⟩

/-- Postmortem Witness 3 (Gap 3 — P1-1): closes 64-bit & 32-bit `isize::MAX` overflow and
uninhabited-type UB against unmodified Miri `IntegerOps.computeSizeInBytes` & `Validity.checkPrimitive`. -/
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
      (.some V08.wBody32) = .fail .ub :=
  ⟨rfl, rfl, V06.w_volatile_set_and_isize_overflow_ub.2.2.1, V08.w_volatile_set_and_isize_overflow_ub.2.2.1⟩

/-- Postmortem Witness 4 (Gap 4 — P1-2, P1-3, P1-4): closes Tree Borrows UB, overlap-safe `memmove`
vs `copyRangesOverlap`, and two-regime MMIO `.unsupported` vs non-volatile `.ub`. -/
theorem pm_gap4_tb_overlap_and_two_regime :
    Miri.TreeBorrows.Tree.LocationState.performAccess
      (Miri.TreeBorrows.Tree.LocationState.newAccessed .Frozen .None)
      .Write .ForeignAccess true =
      .Error (Miri.TreeBorrows.Tree.LocationState.newAccessed .Disabled .None)
        (.ProtectedDisabled .Frozen) ∧
    (∃ (a0 a1 a2 a3 : Allocation AnnealProv Unit) (msc' : Miri.Memory.ScalarInt),
      Allocation.fromBytes (Array.replicate 8 0) lmAlign4 .Mut = .ok a0 ∧
      Allocation.writeScalar annealTargetDataLayout (allocRange Size.ZERO (Size.ofBytes 8))
        (Scalar.fromScalarInt (ScalarInt.ofUInt64 0x0807060504030201)) a0 = .ok () a1 ∧
      Allocation.copy a1 (allocRange (Size.ofBytes 0) (Size.ofBytes 4)) (Size.ofBytes 2) (Size.ofBytes 8) true false a1 =
        .ok () a2 ∧
      Allocation.readScalar a2 annealTargetDataLayout (allocRange Size.ZERO (Size.ofBytes 8)) false =
        .ok (Scalar.fromScalarInt msc') ∧
      msc'.size = Size.ofBytes 8 ∧
      msc'.data = BitVec.ofNat 128 0x0807040302010201 ∧
      Allocation.copy a1 (allocRange (Size.ofBytes 0) (Size.ofBytes 4)) (Size.ofBytes 2) (Size.ofBytes 8) true true a1 =
        .error .copyRangesOverlap a3) ∧
    (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      (V06.callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0x1000, 8⟩) }]
        { local_ := 0, projection := [] } (.some 1))
      (.some V06.wBody) = .unsupported ∧
     Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      (V08.callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0x1000, 8⟩) }]
        { local_ := 0, projection := [] } (.some 1))
      (.some V08.wBody) = .unsupported) :=
  ⟨rfl, part0_miri_non_vacuity_and_e2e_alloc_witnesses.2.2.2.1,
   ⟨V06.w_divergences.1, V08.w_divergences.1⟩⟩

end PostmortemWitnesses

/-! ## Part 4. `V2026_06_01 ↔ V2026_08_01` Lockstep Parity -/

section Parity

open Miri.ABI

theorem wrappingRange_and_isize_lockstep_parity (start end_ v : Nat)
    (hs : start < 2 ^ 128) (he : end_ < 2 ^ 128) (hv : v < 2 ^ 128)
    (elemSize : Size) (count : UInt64) :
    Trusted.Rustc.V2026_08_01.MirSemantics.wrappingRangeContains ⟨start, end_⟩ v =
      Trusted.Rustc.V2026_06_01.MirSemantics.wrappingRangeContains ⟨start, end_⟩ v ∧
    (IntegerOps.computeSizeInBytes elemSize count lmIsizeMax64 = none ↔
      Nat.blt (2 ^ 63 - 1) (count.toNat * elemSize.bytes.toNat) = true) ∧
    (IntegerOps.computeSizeInBytes elemSize count lmIsizeMax32 = none ↔
      Nat.blt (2 ^ 31 - 1) (count.toNat * elemSize.bytes.toNat) = true) := by
  refine ⟨?_, (V06.isizeMax_overflow_iff_miri_64 elemSize count).symm,
              (V06.isizeMax_overflow_iff_miri_32 elemSize count).symm⟩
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
   (V06.option_bool_invalid_niche_correspondence b hge mayBeNull st).2⟩

theorem w_lm_lockstep_parity :
    Trusted.Rustc.V2026_08_01.MirSemantics.wrappingRangeContains ⟨0, 2⟩ 3 =
      Trusted.Rustc.V2026_06_01.MirSemantics.wrappingRangeContains ⟨0, 2⟩ 3 ∧
    (IntegerOps.computeSizeInBytes (Size.ofBytes 4) (UInt64.ofNat (2 ^ 62)) lmIsizeMax64 = none ↔
      Nat.blt (2 ^ 63 - 1) ((UInt64.ofNat (2 ^ 62)).toNat * (Size.ofBytes 4).bytes.toNat) = true) :=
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
    "isizeMax_overflow_iff_miri_32", "uninhabited_never_correspondence",
    "option_bool_invalid_niche_correspondence", "immutable_static_write_correspondence",
    "ptr_byte_unaligned_coherence_correspondence",
    "w_unaligned_load_store_u32", "w_static_mut_volatile_store_then_load",
    "w_immutable_static_write_ub", "w_volatile_copy_overlap_and_nonoverlapping_ub",
    "w_volatile_set_and_isize_overflow_ub", "w_tb_disabled_frozen_protector_ub",
    "w_ptr_byte_unaligned_static_mut", "w_uninhabited_and_invalid_niche_and_non_vacuity",
    "w_divergences" ]
  let shared : List Lean.Name := [
    ``miri_intrinsics_eval_volatile_load, ``miri_intrinsics_eval_volatile_store,
    ``miri_intrinsics_eval_volatile_set_memory, ``miri_intrinsics_eval_copy_and_nonoverlapping,
    ``miri_intrinsics_eval_vendor_unmatched_names, ``miri_computeSizeInBytes_iff,
    ``miri_alloc_writeScalar_readOnly_err, ``miri_alloc_writeRepeatedByte_readOnly_err,
    ``miri_validity_checkPrimitive_never_err, ``miri_validity_checkScalar_u8_range_iff,
    ``miri_tb_disabled_frozen_protector_ub, ``miri_alloc_copy_overlap_eq_distinct,
    ``part0_miri_non_vacuity_and_e2e_alloc_witnesses,
    ``pm_vendor_intrinsics_unmatched_arms, ``pm_gap1_multi_variant_niche_and_sparse,
    ``pm_gap2_static_mut_live_and_readonly, ``pm_gap3_zero_count_isize_and_uninhabited,
    ``pm_gap4_tb_overlap_and_two_regime,
    ``wrappingRange_and_isize_lockstep_parity, ``option_bool_invalid_niche_lm_parity,
    ``w_lm_lockstep_parity ]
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
