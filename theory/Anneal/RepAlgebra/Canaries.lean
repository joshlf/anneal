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
import Init.Data.Nat.Basic
import Init.Data.Nat.Div.Basic
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.SimpLemmas
import Trusted.Rustc.V2026_06_01.Layout
import Trusted.Rustc.V2026_06_01.MirAst.Types
import Trusted.Rustc.V2026_06_01.MirAst.Body
import Trusted.Rustc.V2026_06_01.MirSemantics.State
import Trusted.Rustc.V2026_06_01.MirSemantics.Bytes
import Anneal.ParametricCore.ByteSubLens
import Anneal.PureLift.SpatialMemV2026
import Anneal.SepAC.RangeSpanV2026
import Anneal.RepAlgebra
import Anneal.RepAlgebra.MemoryBridgeV2026

set_option autoImplicit false

/-!
# Positive and Negative Oracle Canaries (`Anneal.RepAlgebra.Canaries`)

Decoupled `V2026_06_01` canary suite exercising all five layout, alignment,
subobject-bounds, partial-overlap, zero-sized-type, and pointer-cast failure
modes alongside first-customer `zerocopy::DstLayout` and `zerocopy::SplitAt`
witnesses:

1. **`canary_stack_bump16_alignment_oracle`:**
   Refutes concrete bump-16 address checks (`4096 % 8 == 0`) on an under-aligned
   `1`-byte `V2026ByteAlloc` (`alignBytes = 1`, `declAlignLog2 = 0`) accessed
   at `8`-byte alignment (`accessAlignLog2 = 3`), pairing the failure with an
   explicit ABI-legal counterexample (`misalignedBaseWitness 0 0 3 = 1`) and
   positive `8`-byte-aligned `V2026ByteAlloc` alignment across all
   `8`-byte-aligned base addresses.
2. **`canary_projected_subobject_bounds_oracle`:**
   Rejects projected place accesses crossing subobject bounds (`[0, 16)` read
   through `[0, 8)` field subobject or `[4, 12)` underflowing `[8, 16)`), while
   accepting contained disjoint `mkFieldSubLensV2026` field lenses.
3. **`canary_packed_scalar_partial_overlap_oracle`:**
   Detects partial byte overlap (`[0, 8)` vs. `[4, 12)` sharing byte `4` and
   differing on byte `0`) on packed-struct scalar assignments while accepting
   exact self-assignment (`[0, 8)` vs. `[0, 8)`), disjoint spans, distinct
   allocations, and `0`-byte ZST spans.
4. **`canary_zst_one_past_end_and_arith_oracle`:**
   Distinguishes valid one-past-the-end pointer range
   (`subobjectContainsRange` returns `true`) from illegal one-past-the-end ZST
   dereference (`strictDerefInSubobject` returns `false`), rejects out-of-bounds
   ZST element offsets (`arrayOffsetInBounds 4 0 0 100 = none`), enforces
   `ValidGeometry` `off = 0` at `extent = 0`, and accepts live ZST reads via
   `byteSubGetterReadV2026`.
5. **`canary_ptrCast_alignment_oracle`:**
   Rejects misaligned pointer casts (`(int32_t *)(c + 1)` and `(int32_t *)&c[0]`
   on a `1`-byte-aligned local at bump address `4096`) and provenance-free
   non-null casts, while admitting aligned provenance casts, `char *`
   (`targetAlignLog2 = 0`) casts, and `NULL` casts.
6. **`canary_zerocopy_dstLayout_and_splitAt`:**
   Verifies `zerocopy/src/layout.rs` (`Foo` and nested packed `Outer`) and
   `zerocopy/src/split_at.rs` (`Packet<[u8]>` at `l_len = 4` vs. `l_len = 3`
   and `U32TailU32`) end to end, including disjoint mutable
   `ParametricCore.ByteSubLens Nat` & `SepAC.RangeSpanV2026.ByteRange` halves,
   real `V2026ByteMem` disjoint `writeV2026Bytes` + `byteSubGetterReadV2026`
   commutation, and packed-field unaligned-vs-aligned separation.
7. **`canary_frame_necessity_shared_and_zst_oracle`:**
   Exercises the Part IV frame hypotheses: shared `.not` reads succeed via
   `byteSubGetterReadV2026` yet are rejected by writes and by
   `v2026ByteStoreOps` lens reads, cross-allocation writes frame them, an
   overlapping write really changes the read, and an in-range ZST read is
   invariant.
8. **`canary_captured_memory_and_stack_alloc_oracle`:**
   Exercises unmodified `V2026_06_01.MirSemantics.Memory` &
   `CapturedAllocation` (with `.none` padding and a pointer relocation),
   `capturedAllocToSparseAlloc`, `AllocBytesAtV2026` `SplitAt` ownership
   splitting, bidirectional + fail-closed `memGlobalsToByteMem` getter reads,
   sub-slice projection, `allocV2026Stack` total symbolic bounds/alignment
   checking, and `lensSetIf_eq_writeV2026Bytes` /
   `lensGetIf_eq_byteSubGetterReadV2026` guarded-lens equivalence.
9. **`canary_read_after_write_and_use_after_free_oracle`:**
   Instantiates the general read-after-write laws (exact footprint and aligned
   sub-window) and the `deallocateV2026Stack` lifecycle, use-after-free,
   write-after-free, double-free, `.not`-free, interior-pointer-free, and frame
   laws on real `V2026ByteMem`.
10. **`canary_lens_laws_zoom_uninit_typed_and_sparse_oracle`:**
    Exercises `SparseAllocV2026` splitting and subrange monotonicity across a
    hole-bearing allocation, `ValidStructFieldSpans` +
    `structField_v2026Aligned_of_valid` on a `#[repr(C)]` `{ a: u16, b: u32 }`
    layout, `V2026ByteMem` `set_get`/`set_set`/`zoom` lens laws, typed
    `storeV2026Typed`/`loadV2026Typed` round-trip and disjoint framing,
    `writeV2026Uninit` UB rejection, and live vs. freed ZST `()` loads.
11. **`canary_splitAt_mut_exact_and_aliasing_oracle`:**
    Proves the `.mut` and `!Immutable` `.shared` `split_at` contracts exact on
    `zerocopy::Packet` and on a pure `[u32]` slice at `l_len = 0` (`[]` zero
    axioms), links nonzero padding to `allocSpansOverlapPartial = true`, shows
    overlapping `.shared` + `Immutable` reads succeed while a real `.mut`
    left-half write mutates the right half's read on `V2026ByteMem`.
    `canary_splitAt_padded_alias_general` re-derives aliasing from the general
    `dstSplitAt_padded_halves_alias_v2026`, aligned-slice
    `dstSplitAt_padded_halves_alias_elemAlign_v2026`, and write-write
    non-commutation `dstSplitAt_padded_halves_writes_noncomm_v2026` laws.

All definitions are computable (`0` `noncomputable`, `0` `._unsafe_rec`), and
every theorem compiles using at most `[propext]`.
-/

namespace Anneal.RepAlgebra.Canaries

open Trusted.Rustc.V2026_06_01.Layout
open Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics
open Anneal.ParametricCore
open Anneal.PureLift.SpatialMemV2026
open Anneal.SepAC.RangeSpanV2026
open Anneal.RepAlgebra

/-! ## Canary 1: Under-Aligned Stack Local vs. Concrete Bump-16 Base Address -/

/-- `1`-byte-aligned `16`-byte stack `V2026ByteAlloc` (`uint8_t buf[16]`). -/
def underAlignedStackAllocV2026 : V2026ByteAlloc :=
  { allocId := 10
    alignBytes := 1
    mutability := .mut
    bytes := List.replicate 16 (.init (UInt8.ofNat 0) none)
    live := true }

/-- `8`-byte-aligned `16`-byte stack `V2026ByteAlloc`
(`alignas(8) uint8_t buf[16]`). -/
def aligned8StackAllocV2026 : V2026ByteAlloc :=
  { allocId := 11
    alignBytes := 8
    mutability := .mut
    bytes := List.replicate 16 (.init (UInt8.ofNat 0) none)
    live := true }

/-- Sample `V2026ByteMem` holding both stack locals. -/
def stackAlignOracleMemV2026 : V2026ByteMem :=
  { nextAllocId := 12
    allocs := [underAlignedStackAllocV2026, aligned8StackAllocV2026] }

/-- Oracle 1 (`[]` zero axioms): concrete bump-16 placement at `4096` hides an
over-aligned `8`-byte access to a `1`-byte-aligned local
(`concreteAddrAligned 4096 3 = true`), whereas
`symbolicOffsetAlignOk 0 0 3 = false`,
`v2026Aligned underAlignedStackAllocV2026 0 8 = false`, and
`readV2026Bytes` reject it, backed by explicit ABI-legal counterexample
`misalignedBaseWitness 0 0 3 = 1`. Conversely, an `8`-byte-aligned local
(`declAlignLog2 = 3`, `alignBytes = 8`) satisfies alignment across all
`8`-byte-aligned base addresses and succeeds in `readV2026Bytes`. Both
locals agree with `symbolicOffsetAlignOk` at EVERY offset and access
alignment via `symbolicOffsetAlignOk_eq_v2026Aligned`, so the concrete
verdicts above are instances of the bridge rather than coincidences. -/
theorem canary_stack_bump16_alignment_oracle :
    concreteAddrAligned (4096 + 0) 3 = true ∧
    symbolicOffsetAlignOk 0 0 3 = false ∧
    v2026Aligned underAlignedStackAllocV2026 0 (Nat.pow 2 3) = false ∧
    readV2026Bytes stackAlignOracleMemV2026 ⟨10, 0⟩ 8 (Nat.pow 2 3) = none ∧
    misalignedBaseWitness 0 0 3 = 1 ∧
    IsDvd (Nat.pow 2 0) (misalignedBaseWitness 0 0 3) ∧
    concreteAddrAligned (misalignedBaseWitness 0 0 3 + 0) 3 = false ∧
    symbolicOffsetAlignOk 0 5 0 = true ∧
    v2026Aligned underAlignedStackAllocV2026 5 (Nat.pow 2 0) = true ∧
    symbolicOffsetAlignOk 3 0 3 = true ∧
    symbolicOffsetAlignOk 3 8 3 = true ∧
    v2026Aligned aligned8StackAllocV2026 8 (Nat.pow 2 3) = true ∧
    readV2026Bytes stackAlignOracleMemV2026 ⟨11, 8⟩ 8 (Nat.pow 2 3) =
      some (List.replicate 8 (.init (UInt8.ofNat 0) none)) ∧
    (∀ baseAddr : Nat,
      IsDvd (Nat.pow 2 3) baseAddr →
      IsDvd (Nat.pow 2 3) (baseAddr + 8)) ∧
    (∀ off accessAlignLog2 : Nat,
      symbolicOffsetAlignOk 0 off accessAlignLog2 =
        v2026Aligned underAlignedStackAllocV2026 off
          (Nat.pow 2 accessAlignLog2)) ∧
    (∀ off accessAlignLog2 : Nat,
      symbolicOffsetAlignOk 3 off accessAlignLog2 =
        v2026Aligned aligned8StackAllocV2026 off
          (Nat.pow 2 accessAlignLog2)) := by
  have hRefute := misalignedBaseWitness_refutes (declAlignLog2 := 0)
    (relOff := 0) (accessAlignLog2 := 3) rfl
  have hAllBases :=
    (symbolicOffsetAlignOk_iff_all_aligned_bases 3 8 3).mp rfl
  exact ⟨rfl, rfl, rfl, rfl, rfl, hRefute.1, hRefute.2, rfl, rfl, rfl, rfl,
    rfl, rfl, hAllBases,
    fun off al =>
      symbolicOffsetAlignOk_eq_v2026Aligned underAlignedStackAllocV2026
        0 off al rfl,
    fun off al =>
      symbolicOffsetAlignOk_eq_v2026Aligned aligned8StackAllocV2026
        3 off al rfl⟩

/-! ## Canary 2: Projected Place Crossing Subobject Bounds -/

/-- Oracle 2 (`[]` zero axioms): models `struct TA` with two `int32_t[2]`
fields (`extent = 16`, field `a` at `[0, 8)`, field `b` at `[8, 16)`):
- Negative: reading/writing `16` bytes at `0` fits the whole allocation
  (`subobjectContainsRange 0 16 0 16 = true`) yet crosses `a`'s subobject
  bounds (`subobjectContainsRange 0 8 0 16 = false`,
  `resolvedPlaceMatchesAccess 4 2 16 2 = false`,
  `subLensContainedBool = false`), and `[4, 12)` underflows `b`'s start
  (`subobjectContainsRange 8 8 4 8 = false`).
- Positive: `a[0]` (`[0, 4)`) and `a[1]` (`[4, 8)`) stay inside `[0, 8)` and
  form contained, separated `mkFieldSubLensV2026` lenses (`ContainedIn`,
  `Separated`, and `RangeDisjoint`). -/
theorem canary_projected_subobject_bounds_oracle :
    subobjectContainsRange 0 16 0 16 = true ∧
    subobjectContainsRange 0 8 0 16 = false ∧
    resolvedPlaceMatchesAccess 4 2 16 2 = false ∧
    subobjectContainsRange 8 8 4 8 = false ∧
    ByteSubLens.subLensContainedBool Nat.beq
      (mkFieldSubLensV2026 1 0 0 16) ⟨1, 0, 8⟩ = false ∧
    subobjectContainsRange 0 8 0 4 = true ∧
    subobjectContainsRange 0 8 4 4 = true ∧
    resolvedPlaceMatchesAccess 4 2 4 2 = true ∧
    ByteSubLens.subLensContainedBool Nat.beq
      (mkFieldSubLensV2026 1 0 0 4) ⟨1, 0, 8⟩ = true ∧
    ByteSubLens.subLensContainedBool Nat.beq
      (mkFieldSubLensV2026 1 0 4 4) ⟨1, 0, 8⟩ = true ∧
    ByteSubLens.ContainedIn (mkFieldSubLensV2026 1 0 0 4) ⟨1, 0, 8⟩ ∧
    ByteSubLens.ContainedIn (mkFieldSubLensV2026 1 0 4 4) ⟨1, 0, 8⟩ ∧
    ByteSubLens.natLensSeparatedBool
      (mkFieldSubLensV2026 1 0 0 4) (mkFieldSubLensV2026 1 0 4 4) = true ∧
    ByteSubLens.Separated
      (mkFieldSubLensV2026 1 0 0 4) (mkFieldSubLensV2026 1 0 4 4) ∧
    RangeDisjoint
      (byteSubLensToSepByteRangeV2026 (mkFieldSubLensV2026 1 0 0 4))
      (byteSubLensToSepByteRangeV2026 (mkFieldSubLensV2026 1 0 4 4)) := by
  have hC0 :=
    mkFieldSubLensV2026_contained 1 0 8 0 4 ((natBle_iff_le 4 8).mp rfl)
  have hC1 :=
    mkFieldSubLensV2026_contained 1 0 8 4 4 ((natBle_iff_le 8 8).mp rfl)
  have hSep :
      ByteSubLens.Separated
        (mkFieldSubLensV2026 1 0 0 4) (mkFieldSubLensV2026 1 0 4 4) :=
    (natLensSeparatedBool_iff_separated _ _).mp rfl
  have hRng :
      RangeDisjoint
        (byteSubLensToSepByteRangeV2026 (mkFieldSubLensV2026 1 0 0 4))
        (byteSubLensToSepByteRangeV2026 (mkFieldSubLensV2026 1 0 4 4)) :=
    (natLensSeparatedBool_iff_rangeDisjoint _ _).mp rfl
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hC0.1, hC1.1, hC0.2, hC1.2,
    rfl, hSep, hRng⟩

/-! ## Canary 3: Packed-Struct Scalar Partial Overlap vs. Exact/Disjoint -/

/-- Oracle 3 (`[]` zero axioms): models `uint8_t buf[12]` reinterpreted via
packed `Q { uint64_t x; uint32_t tail; }` (`x` at `[0, 8)`) and packed
`R { uint32_t head; uint64_t y; }` (`y` at `[4, 12)`):
- Negative: scalar `uint64_t` assignment `[0, 8) := [4, 12)` flags
  `spansOverlapPartial 0 8 4 8 = true`,
  `allocSpansOverlapPartial 1 0 8 1 4 8 = true`, and
  `natLensSeparatedBool = false` (sharing byte `4` while differing on byte `0`).
- Positive: exact self-assignment `[0, 8) := [0, 8)`, disjoint `[0, 4)` vs.
  `[4, 12)`, distinct allocations, and `0`-byte ZST spans all evaluate to
  `false` for partial overlap. -/
theorem canary_packed_scalar_partial_overlap_oracle :
    spansOverlapPartial 0 8 4 8 = true ∧
    allocSpansOverlapPartial 1 0 8 1 4 8 = true ∧
    ByteSubLens.natLensSeparatedBool
      (mkFieldSubLensV2026 1 0 0 8) (mkFieldSubLensV2026 1 0 4 8) = false ∧
    rangeDisjointBool ⟨1, 0, 8⟩ ⟨1, 4, 8⟩ = false ∧
    rangeDisjointBool ⟨1, 0, 4⟩ ⟨1, 4, 8⟩ = true ∧
    rangeDisjointBool ⟨1, 0, 8⟩ ⟨2, 4, 8⟩ = true ∧
    (inByteSpan 0 8 4 ∧ inByteSpan 4 8 4) ∧
    (inByteSpan 0 8 0 ∧ ¬ inByteSpan 4 8 0) ∧
    spansExactMatch 0 8 0 8 = true ∧
    spansOverlapPartial 0 8 0 8 = false ∧
    spansOverlapPartial 0 4 4 8 = false ∧
    allocSpansOverlapPartial 1 0 8 2 4 8 = false ∧
    spansOverlapPartial 4 0 0 8 = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨(natBle_iff_le 0 4).mp rfl, (natBlt_iff_lt 4 8).mp rfl⟩,
           ⟨(natBle_iff_le 4 4).mp rfl, (natBlt_iff_lt 4 12).mp rfl⟩⟩
  · refine ⟨⟨Nat.zero_le 0, (natBlt_iff_lt 0 8).mp rfl⟩, fun ⟨hGe4, _⟩ => ?_⟩
    exact Nat.not_succ_le_zero 3 hGe4

/-! ## Canary 4: Zero-Sized One-Past-The-End Deref and Pointer Arithmetic -/

/-- Invalid ZST geometry placing a field at offset `1` inside `extent = 0`. -/
def invalidZstGeom : Geometry Unit :=
  { extent := 0, alignLog2 := 0, offsetOf := fun _ => some 1 }

/-- Valid ZST geometry placing a field at offset `0` inside `extent = 0`. -/
def validZstGeom : Geometry Unit :=
  { extent := 0, alignLog2 := 0, offsetOf := fun _ => some 0 }

/-- Oracle 4 (`[]` zero axioms):
- Negative: at one-past-the-end offset `4` of `[0, 4)` (or offset `0` of empty
  `[0, 0)`), `subobjectContainsRange` allows forming the pointer (`true`),
  while `strictDerefInSubobject` rejects dereferencing it (`false`);
  out-of-bounds offset `5` fails `subobjectContainsRange` and
  `allocCoversRangeV2026`, `arrayOffsetInBounds 4 0 0 100 = none` and
  `arrayOffsetInBounds 4 0 0 (Int.negSucc 0) = none` block out-of-bounds
  element steps despite `elemSize = 0`, `byteSubGetterReadV2026` rejects OOB
  ZST offset `10` on `9`-byte `packedOuterMemV2026`, and
  `¬ ValidGeometry invalidZstGeom` rejects positive offsets in `extent = 0`.
- Positive: ZST field at offset `0` inside `[0, 4)` passes
  `strictDerefInSubobject`, live ZST read via `byteSubGetterReadV2026` returns
  `some []`, `arrayOffsetInBounds 4 0 0 4 = some 0` allows one-past-the-end
  pointer formation while `elemDerefIndexInBounds 4 4 = false` and
  `elemDerefIndexInBounds 4 3 = true` guard dereference, and
  `ValidGeometry validZstGeom` holds. -/
theorem canary_zst_one_past_end_and_arith_oracle :
    subobjectContainsRange 0 4 4 0 = true ∧
    strictDerefInSubobject 0 4 4 0 = false ∧
    subobjectContainsRange 0 0 0 0 = true ∧
    strictDerefInSubobject 0 0 0 0 = false ∧
    subobjectContainsRange 0 4 5 0 = false ∧
    allocCoversRangeV2026 denseSampleAllocV2026 5 0 = false ∧
    arrayOffsetInBounds 4 0 0 100 = none ∧
    arrayOffsetInBounds 4 0 0 (Int.negSucc 0) = none ∧
    ¬ ValidGeometry invalidZstGeom ∧
    strictDerefInSubobject 0 4 0 0 = true ∧
    byteSubGetterReadV2026 ⟨1, 0, 0, 0⟩ packedOuterMemV2026 = some [] ∧
    byteSubGetterReadV2026 ⟨1, 9, 0, 0⟩ packedOuterMemV2026 = some [] ∧
    strictDerefInSubobject 0 9 9 0 = false ∧
    byteSubGetterReadV2026 ⟨1, 10, 0, 0⟩ packedOuterMemV2026 = none ∧
    arrayOffsetInBounds 4 0 0 4 = some 0 ∧
    elemDerefIndexInBounds 4 4 = false ∧
    elemDerefIndexInBounds 4 3 = true ∧
    ValidGeometry validZstGeom := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨fun _ off h => ?_⟩⟩
  · exact not_validGeometry_zst_pos_offset (d := ()) rfl rfl
  · injection h with hEq
    subst hEq
    exact Nat.zero_le 0

/-! ## Canary 5: Symbolic `ptrCast` Target Alignment Oracle -/

/-- Oracle 5 (`[]` zero axioms):
- Negative: casting `c + 1` (`declAlignLog2 = 2, relOff = 1`) to `int32_t *`
  (`targetAlignLog2 = 2`) fails (`ptrCastValid = false`); casting `&c[0]` on a
  `1`-byte-aligned stack local (`declAlignLog2 = 0, relOff = 0`) at concrete
  bump address `4096` to `int32_t *` also fails (`concreteAddrAligned 4096 2`
  is `true` yet `ptrCastValid (some (0, 0)) 4096 2 = false`); and casting an
  unverified provenance-free non-null address to `int32_t *` fails closed.
- Positive: aligned provenance cast `(some (2, 4)) -> targetAlignLog2 = 2`,
  `char *` casts (`targetAlignLog2 = 0`), and `NULL` casts (`none, 0`) all
  succeed. -/
theorem canary_ptrCast_alignment_oracle :
    ptrCastOffsetAligned 2 1 2 = false ∧
    ptrCastValid (some (2, 1)) 4097 2 = false ∧
    concreteAddrAligned 4096 2 = true ∧
    ptrCastOffsetAligned 0 0 2 = false ∧
    ptrCastValid (some (0, 0)) 4096 2 = false ∧
    ptrCastValid none 4096 2 = false ∧
    ptrCastValid (some (2, 4)) 4100 2 = true ∧
    ptrCastValid (some (0, 3)) 4099 0 = true ∧
    ptrCastValid none 4099 0 = true ∧
    ptrCastValid none 0 2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Canary 6: First-Customer `zerocopy` `DstLayout` and `SplitAt` -/

/-- `#[repr(C, align(2))] struct Foo { header: u16, tag: u8, tail: [u8] }`
from `zerocopy/src/layout.rs:159-168`: `offset = 3`, `sizeBase = 2`,
`sizeAlign = 2`, `sizePhase = 1`. -/
def zerocopyFooSpec : TrailingSliceSpec :=
  { outerAlignLog2 := 1
    offset := 3
    elemSize := 1
    sizeBase := 2
    sizeAlignLog2 := 1
    sizePhase := 1 }

/-- `#[repr(C, align(2))] struct Packet { length: u16, body: [u8] }` from
`zerocopy/src/split_at.rs:599-629`: `offset = 2`, `sizeBase = 2`,
`sizeAlign = 2`, `sizePhase = 0`. -/
def zerocopyPacketSpec : TrailingSliceSpec :=
  { outerAlignLog2 := 1
    offset := 2
    elemSize := 1
    sizeBase := 2
    sizeAlignLog2 := 1
    sizePhase := 0 }

/-- `#[repr(C)] struct U32TailU32 { hdr: u32, tail: [u32] }`: statically zero
dynamic padding across all element counts `n`. -/
def u32TailU32Spec : TrailingSliceSpec :=
  { outerAlignLog2 := 2
    offset := 4
    elemSize := 4
    sizeBase := 4
    sizeAlignLog2 := 2
    sizePhase := 0 }

theorem zerocopyFooSpec_valid : ValidTrailingSliceSpec zerocopyFooSpec :=
  ⟨Nat.zero_lt_succ 0, Nat.le_refl 1, Nat.succ_lt_succ (Nat.zero_lt_succ 0),
   isDvd_refl 2, Nat.le_refl 3⟩

theorem zerocopyPacketSpec_valid : ValidTrailingSliceSpec zerocopyPacketSpec :=
  ⟨Nat.zero_lt_succ 0, Nat.le_refl 1, Nat.zero_lt_succ 1,
   isDvd_refl 2, Nat.le_refl 2⟩

theorem u32TailU32Spec_valid : ValidTrailingSliceSpec u32TailU32Spec :=
  ⟨Nat.zero_lt_succ 3, Nat.le_refl 2, Nat.zero_lt_succ 3,
   isDvd_refl 4, Nat.le_refl 4⟩

theorem u32TailU32Spec_zero_padding (n : Nat) :
    paddingForElems u32TailU32Spec n = 0 := by
  unfold paddingForElems evalTrailingSliceSize u32TailU32Spec
    TrailingSliceSpec.sizeAlign
  dsimp only
  rw [Nat.zero_add]
  have hDvd : IsDvd 4 (n * 4) := ⟨n, Nat.mul_comm n 4⟩
  rw [alignUp_eq_self_of_dvd (Nat.zero_lt_succ 3) hDvd, Nat.sub_self]

/-- Sample `12`-byte `2`-aligned mutable `V2026ByteAlloc` backing a
`9`-byte-body `Packet<[u8]>`
(`evalTrailingSliceSize zerocopyPacketSpec 9 = 12`). -/
def zerocopyPacketAllocV2026 : V2026ByteAlloc :=
  { allocId := 1
    alignBytes := 2
    mutability := .mut
    bytes := List.replicate 12 (.init (UInt8.ofNat 5) none)
    live := true }

/-- Sample `12`-byte `2`-aligned mutable `V2026ByteMem` backing a `9`-byte-body
`Packet<[u8]>` (`evalTrailingSliceSize zerocopyPacketSpec 9 = 12`). -/
def zerocopyPacketMemV2026 : V2026ByteMem :=
  { nextAllocId := 2
    allocs := [zerocopyPacketAllocV2026] }

/-- First-customer `zerocopy` `DstLayout` & `SplitAt` canary (`[propext]`
only):
- `Foo` (`zerocopy/src/layout.rs:159-168`): `evalTrailingSliceSize = 4` at `0`
  elements (`1` trailing padding byte), `0` padding at `1` element, and
  cancelled `padding_for_elems` agreement across all `elems : Nat`.
- `Packet<[u8]>` (`zerocopy/src/split_at.rs:599-629`, `totalElems = 9`):
  - `l_len = 4` passes `via_runtime_check` for `.mut`, lifting via
    `dstSplitAt_mut_disjoint_v2026` to separated `ByteSubLens Nat` halves
    `[0, 6)` and `[6, 11)` and disjoint `SepAC.RangeSpanV2026.ByteRange`
    halves;
  - every real `V2026ByteMem` `writeV2026Bytes` through the split's left
    lens is a `v2026ByteStoreOps` `ByteSubLens.set` that frames both
    `ByteSubLens.get` and `byteSubGetterReadV2026` on the split's right lens
    (derived from the `Separated` halves of `dstSplitAt_mut_disjoint_v2026`,
    not from a hand-written range), and such a write exists, updates
    `[0, 6)`, and leaves `[6, 11)` intact;
  - `l_len = 3` has `paddingForElems = 1`, partially overlaps `[0, 6)` and
    `[5, 11)` (`spansOverlapPartial 0 6 5 6 = true`), refutes `.mut`
    `DstSplitAtValid`, and succeeds on `.shared` via `via_immutable`.
- `U32TailU32` (`via_no_dynamic_padding`), nested `#[repr(C, packed)] Outer`
  (`nested_packed_dst_eq_trailing_slice_layout`), and packed-field
  unaligned-vs-aligned separation on real `V2026ByteMem`. -/
theorem canary_zerocopy_dstLayout_and_splitAt :
    let leftLens :=
      mkFieldSubLensV2026 1 0 0 (splitAtPrefixExtent zerocopyPacketSpec 4)
    let rightLens :=
      mkFieldSubLensV2026 1 0
        (splitAtSuffixOffset zerocopyPacketSpec 4)
        (splitAtSuffixExtent zerocopyPacketSpec 9 4)
    let leftRange := byteSubLensToSepByteRangeV2026 leftLens
    let rightRange := byteSubLensToSepByteRangeV2026 rightLens
    let newPrefixBytes := List.replicate 6 (.init (UInt8.ofNat 9) none)
    let newSuffixBytes := List.replicate 5 (.init (UInt8.ofNat 3) none)
    evalTrailingSliceSize zerocopyFooSpec 0 = 4 ∧
    paddingForElems zerocopyFooSpec 0 = 1 ∧
    paddingForElems zerocopyFooSpec 1 = 0 ∧
    (∀ elems : Nat,
      paddingForElems zerocopyFooSpec elems =
        zerocopyPaddingForElems zerocopyFooSpec elems) ∧
    DstSplitAtValid zerocopyPacketSpec 0 true .mut 9 4 ∧
    ByteSubLens.Separated leftLens rightLens ∧
    RangeDisjoint leftRange rightRange ∧
    ByteSubLens.ContainedIn leftLens ⟨1, 0, 12⟩ ∧
    ByteSubLens.ContainedIn rightLens ⟨1, 0, 12⟩ ∧
    v2026Aligned zerocopyPacketAllocV2026 rightLens.offset (Nat.pow 2 0) =
      true ∧
    paddingForElems zerocopyPacketSpec 3 = 1 ∧
    spansOverlapPartial
      0 (splitAtPrefixExtent zerocopyPacketSpec 3)
      (splitAtSuffixOffset zerocopyPacketSpec 3)
      (splitAtSuffixExtent zerocopyPacketSpec 9 3) = true ∧
    ¬ DstSplitAtValid zerocopyPacketSpec 0 true .mut 9 3 ∧
    DstSplitAtValid zerocopyPacketSpec 0 true .shared 9 3 ∧
    (∀ totalElems l_len : Nat, l_len ≤ totalElems →
      DstSplitAtValid u32TailU32Spec 2 true .mut totalElems l_len) ∧
    (∀ elems : Nat,
      evalOuterPackedRecursive elems =
        evalTrailingSliceSize outerPackedTrailingSpec elems) ∧
    leftLens = ⟨1, 0, 6⟩ ∧ rightLens = ⟨1, 6, 5⟩ ∧
    (AllocBytesAtByteMem zerocopyPacketMemV2026 leftRange
        (List.replicate 6 (.init (UInt8.ofNat 5) none)) ∧
     AllocBytesAtByteMem zerocopyPacketMemV2026 rightRange
        (List.replicate 5 (.init (UInt8.ofNat 5) none)) ∧
     AllocBytesAtByteMem zerocopyPacketMemV2026 ⟨1, 11, 1⟩
        (List.replicate 1 (.init (UInt8.ofNat 5) none))) ∧
    (∀ bm' : V2026ByteMem,
      writeV2026Bytes zerocopyPacketMemV2026
          ⟨leftLens.addr, leftLens.offset⟩ 2 newPrefixBytes = some bm' →
      @ByteSubLens.set V2026ByteMem Nat AbstractByte v2026ByteStoreOps
          leftLens zerocopyPacketMemV2026 newPrefixBytes = some bm' ∧
      @ByteSubLens.get V2026ByteMem Nat AbstractByte v2026ByteStoreOps
          rightLens bm' =
        @ByteSubLens.get V2026ByteMem Nat AbstractByte v2026ByteStoreOps
          rightLens zerocopyPacketMemV2026 ∧
      byteSubGetterReadV2026 (ByteSubGetterV2026.ofSubLens rightLens 0) bm' =
        byteSubGetterReadV2026 (ByteSubGetterV2026.ofSubLens rightLens 0)
          zerocopyPacketMemV2026) ∧
    (∃ bm' : V2026ByteMem,
      writeV2026Bytes zerocopyPacketMemV2026 ⟨1, 0⟩ 2 newPrefixBytes =
        some bm' ∧
      byteSubGetterReadV2026 ⟨1, 0, 6, 1⟩ bm' = some newPrefixBytes ∧
      byteSubGetterReadV2026 ⟨1, 6, 5, 0⟩ bm' =
        some (List.replicate 5 (.init (UInt8.ofNat 5) none))) ∧
    (∃ bm1 bm2 bm3 : V2026ByteMem,
      writeV2026Bytes zerocopyPacketMemV2026 ⟨1, 0⟩ 2 newPrefixBytes =
        some bm1 ∧
      writeV2026Bytes zerocopyPacketMemV2026 ⟨1, 6⟩ 1 newSuffixBytes =
        some bm2 ∧
      writeV2026Bytes bm1 ⟨1, 6⟩ 1 newSuffixBytes = some bm3 ∧
      writeV2026Bytes bm2 ⟨1, 0⟩ 2 newPrefixBytes = some bm3) ∧
    (readV2026Bytes packedOuterMemV2026 ⟨1, 1⟩ 4 (Nat.pow 2 2) = none ∧
     readV2026Bytes packedOuterMemV2026 ⟨1, 1⟩ 4 (Nat.pow 2 0) =
       some (List.replicate 4 (.init (UInt8.ofNat 0) none))) := by
  have hSplit4 : DstSplitAtValid zerocopyPacketSpec 0 true .mut 9 4 :=
    dstSplitAt_via_runtime_check zerocopyPacketSpec 0 true .mut 9 4
      zerocopyPacketSpec_valid ((natBle_iff_le 4 9).mp rfl)
      (isDvd_one_left 2) (isDvd_one_left 1) (Nat.zero_le 1) rfl
  have hDisj4 := dstSplitAt_mut_disjoint_v2026 hSplit4 1 0
  have hBndAl4 := dstSplitAt_bounds_and_align_v2026 hSplit4 1 0
  have hAlPair4 := hBndAl4.2.2.2.2 zerocopyPacketAllocV2026 rfl
  have hFullAt :
      AllocBytesAtByteMem zerocopyPacketMemV2026
        ⟨1, 0, evalTrailingSliceSize zerocopyPacketSpec 9⟩
        (List.replicate 12 (.init (UInt8.ofNat 5) none)) :=
    ⟨zerocopyPacketAllocV2026, rfl, rfl, Nat.le_refl 12, rfl, rfl⟩
  have hTri4 :=
    dstSplitAt_mut_fullRange_split_v2026 hSplit4 1 0 zerocopyPacketMemV2026
      (List.replicate 12 (.init (UInt8.ofNat 5) none)) hFullAt
  have hNoMut3 : ¬ DstSplitAtValid zerocopyPacketSpec 0 true .mut 9 3 := by
    intro hBad
    have hDisj := dstSplitAt_mut_disjoint hBad
    have hPad0 :=
      (splitAt_disjoint_iff_padding_zero zerocopyPacketSpec
        zerocopyPacketSpec_valid 3).mp hDisj
    change (1 : Nat) = 0 at hPad0
    exact Nat.noConfusion hPad0
  have hImm3 : DstSplitAtValid zerocopyPacketSpec 0 true .shared 9 3 :=
    dstSplitAt_via_immutable zerocopyPacketSpec 0 true 9 3
      zerocopyPacketSpec_valid ((natBle_iff_le 3 9).mp rfl)
      (isDvd_one_left 2) (isDvd_one_left 1) (Nat.zero_le 1) rfl
  have hNoDyn :
      ∀ totalElems l_len : Nat, l_len ≤ totalElems →
        DstSplitAtValid u32TailU32Spec 2 true .mut totalElems l_len :=
    fun totalElems l_len hLen =>
      dstSplitAt_via_no_dynamic_padding u32TailU32Spec 2 true .mut
        totalElems l_len u32TailU32Spec_valid hLen
        (isDvd_refl 4) (isDvd_refl 4) (Nat.le_refl 2)
        u32TailU32Spec_zero_padding
  have hPacked := packed_field_forbids_aligned_ref_yet_allows_unaligned_v2026
  have hFrame4 :
      ∀ bm' : V2026ByteMem,
        writeV2026Bytes zerocopyPacketMemV2026 ⟨1, 0⟩ 2
            (List.replicate 6 (.init (UInt8.ofNat 9) none)) = some bm' →
        @ByteSubLens.set V2026ByteMem Nat AbstractByte v2026ByteStoreOps
            ⟨1, 0, 6⟩ zerocopyPacketMemV2026
            (List.replicate 6 (.init (UInt8.ofNat 9) none)) = some bm' ∧
        @ByteSubLens.get V2026ByteMem Nat AbstractByte v2026ByteStoreOps
            ⟨1, 6, 5⟩ bm' =
          @ByteSubLens.get V2026ByteMem Nat AbstractByte v2026ByteStoreOps
            ⟨1, 6, 5⟩ zerocopyPacketMemV2026 ∧
        byteSubGetterReadV2026 ⟨1, 6, 5, 0⟩ bm' =
          byteSubGetterReadV2026 ⟨1, 6, 5, 0⟩ zerocopyPacketMemV2026 :=
    fun bm' hW =>
      let hFr := byteStoreOps_v2026_disjoint_frame hDisj4.2.1
        (newBytes := List.replicate 6 (.init (UInt8.ofNat 9) none))
        (bm := zerocopyPacketMemV2026) (bm' := bm') (wAlign := 2) rfl hW
      ⟨hFr.1, hFr.2.1, hFr.2.2 0⟩
  let bm1 : V2026ByteMem :=
    { nextAllocId := 2
      allocs :=
        [ { allocId := 1
            alignBytes := 2
            mutability := .mut
            bytes :=
              List.replicate 6 (.init (UInt8.ofNat 9) none) ++
                List.replicate 6 (.init (UInt8.ofNat 5) none)
            live := true } ] }
  let bm2 : V2026ByteMem :=
    { nextAllocId := 2
      allocs :=
        [ { allocId := 1
            alignBytes := 2
            mutability := .mut
            bytes :=
              List.replicate 6 (.init (UInt8.ofNat 5) none) ++
                List.replicate 5 (.init (UInt8.ofNat 3) none) ++
                List.replicate 1 (.init (UInt8.ofNat 5) none)
            live := true } ] }
  have hW1 :
      writeV2026Bytes zerocopyPacketMemV2026 ⟨1, 0⟩ 2
        (List.replicate 6 (.init (UInt8.ofNat 9) none)) = some bm1 := rfl
  have hW2 :
      writeV2026Bytes zerocopyPacketMemV2026 ⟨1, 6⟩ 1
        (List.replicate 5 (.init (UInt8.ofNat 3) none)) = some bm2 := rfl
  have hComm4 :=
    byteStoreOps_v2026_disjoint_comm hDisj4.2.1 (al1 := 2) (al2 := 1)
      (b1 := List.replicate 6 (.init (UInt8.ofNat 9) none))
      (b2 := List.replicate 5 (.init (UInt8.ofNat 3) none)) rfl rfl hW1 hW2
  have hWitness4 :
      ∃ bm' : V2026ByteMem,
        writeV2026Bytes zerocopyPacketMemV2026 ⟨1, 0⟩ 2
          (List.replicate 6 (.init (UInt8.ofNat 9) none)) = some bm' ∧
        byteSubGetterReadV2026 ⟨1, 0, 6, 1⟩ bm' =
          some (List.replicate 6 (.init (UInt8.ofNat 9) none)) ∧
        byteSubGetterReadV2026 ⟨1, 6, 5, 0⟩ bm' =
          some (List.replicate 5 (.init (UInt8.ofNat 5) none)) :=
    ⟨bm1, hW1, rfl, rfl⟩
  have hCommWitness :
      ∃ bmA bmB bm3 : V2026ByteMem,
        writeV2026Bytes zerocopyPacketMemV2026 ⟨1, 0⟩ 2
          (List.replicate 6 (.init (UInt8.ofNat 9) none)) = some bmA ∧
        writeV2026Bytes zerocopyPacketMemV2026 ⟨1, 6⟩ 1
          (List.replicate 5 (.init (UInt8.ofNat 3) none)) = some bmB ∧
        writeV2026Bytes bmA ⟨1, 6⟩ 1
          (List.replicate 5 (.init (UInt8.ofNat 3) none)) = some bm3 ∧
        writeV2026Bytes bmB ⟨1, 0⟩ 2
          (List.replicate 6 (.init (UInt8.ofNat 9) none)) = some bm3 :=
    let ⟨bm3, hA, hB⟩ := hComm4
    ⟨bm1, bm2, bm3, hW1, hW2, hA, hB⟩
  refine ⟨rfl, rfl, rfl,
    paddingForElems_eq_zerocopyPaddingForElems zerocopyFooSpec
      zerocopyFooSpec_valid,
    hSplit4, hDisj4.2.1, hDisj4.2.2.2.1, hBndAl4.2.1, hBndAl4.2.2.2.1,
    hAlPair4.2, rfl, rfl, hNoMut3, hImm3, hNoDyn,
    nested_packed_dst_eq_trailing_slice_layout, rfl, rfl,
    ⟨hTri4.1, hTri4.2.1, hTri4.2.2⟩, hFrame4, hWitness4, hCommWitness,
    ⟨hPacked.2.2.2.2.1, hPacked.2.2.2.2.2.2.1⟩⟩

/-! ## Canary 7: Frame Necessity, Shared Reads, and ZST Invariance -/

/-- Two-allocation `V2026ByteMem`: a `2`-aligned `12`-byte `.mut` buffer
(`allocId = 1`) and a `4`-aligned `8`-byte `.not` (shared, `&T`) buffer
(`allocId = 2`). -/
def frameOracleMemV2026 : V2026ByteMem :=
  { nextAllocId := 3
    allocs :=
      [ { allocId := 1
          alignBytes := 2
          mutability := .mut
          bytes := List.replicate 12 (.init (UInt8.ofNat 5) none)
          live := true },
        { allocId := 2
          alignBytes := 4
          mutability := .not
          bytes := List.replicate 8 (.init (UInt8.ofNat 7) none)
          live := true } ] }

/-- State of `frameOracleMemV2026` after uninitializing `[0, 6)` of
`allocId = 1`. -/
def frameOracleMemAfterV2026 : V2026ByteMem :=
  { nextAllocId := 3
    allocs :=
      [ { allocId := 1
          alignBytes := 2
          mutability := .mut
          bytes :=
            List.replicate 6 .uninit ++
              List.replicate 6 (.init (UInt8.ofNat 5) none)
          live := true },
        { allocId := 2
          alignBytes := 4
          mutability := .not
          bytes := List.replicate 8 (.init (UInt8.ofNat 7) none)
          live := true } ] }

/-- Oracle 7 (`[propext]` only), exercising the hypotheses of the Part IV
frame laws rather than only their conclusions:
- Shared reads: `byteSubGetterReadV2026` reads the live `.not` buffer at
  `4`-byte alignment, while `writeV2026Bytes` into it fails closed and
  `v2026ByteStoreOps` `ByteSubLens.get` rejects it (so the getter is strictly
  more permissive than `byteSubGetterReadV2026_of_lensGet`'s source).
- A write of `6` `.uninit` bytes into `[0, 6)` of the `.mut` buffer succeeds
  and frames the `.not` buffer's shared read through
  `byteSubGetterReadV2026_writeV2026_disjoint` (distinct allocations).
- Necessity: the overlapping footprint `[4, 8)` is NOT `RangeDisjoint` from
  `[0, 6)`, and its read really changes (`.init 5` becomes `.uninit`).
- ZST invariance: the zero-sized getter at offset `2`, inside the written
  range and NOT `RangeDisjoint` from it, is nonetheless unchanged via
  `byteSubGetterReadV2026_zst_writeV2026_inv`. -/
theorem canary_frame_necessity_shared_and_zst_oracle :
    let wBytes : List AbstractByte := List.replicate 6 .uninit
    byteSubGetterReadV2026 ⟨2, 4, 4, 2⟩ frameOracleMemV2026 =
      some (List.replicate 4 (.init (UInt8.ofNat 7) none)) ∧
    writeV2026Bytes frameOracleMemV2026 ⟨2, 0⟩ 1
      (List.replicate 4 (.init (UInt8.ofNat 1) none)) = none ∧
    @ByteSubLens.get V2026ByteMem Nat AbstractByte v2026ByteStoreOps
      ⟨2, 4, 4⟩ frameOracleMemV2026 = none ∧
    writeV2026Bytes frameOracleMemV2026 ⟨1, 0⟩ 2 wBytes =
      some frameOracleMemAfterV2026 ∧
    byteSubGetterReadV2026 ⟨2, 4, 4, 2⟩ frameOracleMemAfterV2026 =
      byteSubGetterReadV2026 ⟨2, 4, 4, 2⟩ frameOracleMemV2026 ∧
    ¬ RangeDisjoint ⟨1, 0, wBytes.length⟩ ⟨1, 4, 4⟩ ∧
    byteSubGetterReadV2026 ⟨1, 4, 4, 0⟩ frameOracleMemV2026 =
      some (List.replicate 4 (.init (UInt8.ofNat 5) none)) ∧
    byteSubGetterReadV2026 ⟨1, 4, 4, 0⟩ frameOracleMemAfterV2026 =
      some (List.replicate 2 .uninit ++
        List.replicate 2 (.init (UInt8.ofNat 5) none)) ∧
    byteSubGetterReadV2026 ⟨1, 4, 4, 0⟩ frameOracleMemAfterV2026 ≠
      byteSubGetterReadV2026 ⟨1, 4, 4, 0⟩ frameOracleMemV2026 ∧
    ¬ RangeDisjoint ⟨1, 0, wBytes.length⟩ ⟨1, 2, 0⟩ ∧
    byteSubGetterReadV2026 ⟨1, 2, 0, 1⟩ frameOracleMemAfterV2026 = some [] ∧
    byteSubGetterReadV2026 ⟨1, 2, 0, 1⟩ frameOracleMemAfterV2026 =
      byteSubGetterReadV2026 ⟨1, 2, 0, 1⟩ frameOracleMemV2026 := by
  have hW :
      writeV2026Bytes frameOracleMemV2026 ⟨1, 0⟩ 2
        (List.replicate 6 .uninit) = some frameOracleMemAfterV2026 := rfl
  have hShared :=
    byteSubGetterReadV2026_writeV2026_disjoint ⟨2, 4, 4, 2⟩
      frameOracleMemV2026 frameOracleMemAfterV2026 ⟨1, 0⟩ 2
      (List.replicate 6 .uninit)
      (Or.inl (Nat.ne_of_lt (Nat.lt_succ_self 1))) hW
  have hZst :=
    byteSubGetterReadV2026_zst_writeV2026_inv 1 2 1 frameOracleMemV2026
      frameOracleMemAfterV2026 ⟨1, 0⟩ 2 (List.replicate 6 .uninit) hW
  have hNotDisj4 :
      ¬ RangeDisjoint ⟨1, 0, (List.replicate 6 AbstractByte.uninit).length⟩
        ⟨1, 4, 4⟩ := fun h =>
    match h with
    | Or.inl hNe => hNe rfl
    | Or.inr (Or.inl hLe) => Nat.not_le_of_gt (natLt_of_ble_false rfl) hLe
    | Or.inr (Or.inr hLe) => Nat.not_le_of_gt (natLt_of_ble_false rfl) hLe
  have hNotDisj0 :
      ¬ RangeDisjoint ⟨1, 0, (List.replicate 6 AbstractByte.uninit).length⟩
        ⟨1, 2, 0⟩ := fun h =>
    match h with
    | Or.inl hNe => hNe rfl
    | Or.inr (Or.inl hLe) => Nat.not_le_of_gt (natLt_of_ble_false rfl) hLe
    | Or.inr (Or.inr hLe) => Nat.not_le_of_gt (natLt_of_ble_false rfl) hLe
  have hBefore :
      byteSubGetterReadV2026 ⟨1, 4, 4, 0⟩ frameOracleMemV2026 =
        some (List.replicate 4 (.init (UInt8.ofNat 5) none)) := rfl
  have hAfter :
      byteSubGetterReadV2026 ⟨1, 4, 4, 0⟩ frameOracleMemAfterV2026 =
        some (List.replicate 2 .uninit ++
          List.replicate 2 (.init (UInt8.ofNat 5) none)) := rfl
  have hChanged :
      byteSubGetterReadV2026 ⟨1, 4, 4, 0⟩ frameOracleMemAfterV2026 ≠
        byteSubGetterReadV2026 ⟨1, 4, 4, 0⟩ frameOracleMemV2026 := by
    intro hEq
    rw [hBefore, hAfter] at hEq
    injection hEq with hList
    injection hList with hHead
    injection hHead
  exact ⟨rfl, rfl, rfl, hW, hShared, hNotDisj4, hBefore, hAfter, hChanged,
    hNotDisj0, rfl, hZst⟩

/-! ## Canary 8: Unmodified `Memory`, Relocations, Stack Alloc, & `setIf` -/

/-- Captured `12`-byte `2`-aligned `Packet<[u8]>` global in unmodified
`V2026_06_01.MirSemantics` carrying initialized bytes (`[0, 11)`), a `.none`
trailing padding byte at offset `11`, and an `8`-byte pointer relocation
`(2, ProvenancePtr.mk 99 0)` spanning offsets `[2, 10)`. -/
def capturedPacketGlobalV2026 : CapturedAllocation :=
  { allocId := 1
    bytes := List.replicate 11 (some (UInt8.ofNat 7)) ++ [none]
    relocations := [(2, ⟨99, 0⟩)]
    align := ⟨2⟩
    mutability := .not }

/-- Unmodified `V2026_06_01.MirSemantics.Memory` holding
`capturedPacketGlobalV2026`. -/
def capturedPacketMirMemV2026 : Memory :=
  { nextAllocId := 2
    globals := [capturedPacketGlobalV2026] }

/-- Expected `11`-byte active payload of `capturedPacketGlobalV2026`:
2 plain header bytes `[0, 2)`, 8 relocated bytes `[2, 10)` tagged with
`some (99, 99)`, and 1 plain trailing body byte at offset `10`. -/
def capturedPacketActiveBytes : List AbstractByte :=
  List.replicate 2 (.init (UInt8.ofNat 7) none) ++
    List.replicate 8 (.init (UInt8.ofNat 7) (some (99, 99))) ++
    List.replicate 1 (.init (UInt8.ofNat 7) none)

/-- Oracle 8 (`[propext]` only): exercises unmodified `V2026_06_01.MirSemantics`
`Memory` & `CapturedAllocation`, `AllocBytesAtV2026` `SplitAt` splitting,
bidirectional + fail-closed `memGlobalsToByteMem` getter reads, sub-slice
projection, `allocV2026Stack` total symbolic bounds/alignment checking, and
`lensSetIf_eq_writeV2026Bytes` guarded-lens equivalence. -/
theorem canary_captured_memory_and_stack_alloc_oracle :
    let bmGlob := memGlobalsToByteMem capturedPacketMirMemV2026
    let stackRes := allocV2026Stack bmGlob 8 (Nat.pow 2 2)
    let leftRange : ByteRange := ⟨1, 0, 6⟩
    let rightRange : ByteRange := ⟨1, 6, 5⟩
    allocCoversRangeV2026
      (capturedAllocToSparseAlloc capturedPacketGlobalV2026) 0 12 = true ∧
    allocCoversRangeV2026
      (capturedAllocToSparseAlloc capturedPacketGlobalV2026) 0 13 = false ∧
    AllocBytesAtV2026 capturedPacketMirMemV2026 leftRange
      (capturedPacketActiveBytes.take 6) ∧
    AllocBytesAtV2026 capturedPacketMirMemV2026 rightRange
      (capturedPacketActiveBytes.drop 6) ∧
    byteSubGetterReadV2026 ⟨1, 0, 11, 1⟩ bmGlob =
      some capturedPacketActiveBytes ∧
    byteSubGetterReadV2026 ⟨1, 0, 11, 2⟩ bmGlob = none ∧
    AllocBytesAtV2026 capturedPacketMirMemV2026 ⟨1, 0, 11⟩
      capturedPacketActiveBytes ∧
    byteSubGetterReadV2026 ⟨1, 2, 4, 1⟩ bmGlob =
      some (List.replicate 4 (.init (UInt8.ofNat 7) (some (99, 99)))) ∧
    readV2026Bytes bmGlob ⟨1, 3⟩ 4 1 =
      some (List.replicate 4 (.init (UInt8.ofNat 7) (some (99, 99)))) ∧
    byteSubGetterReadV2026 ⟨1, 0, 11, 1⟩ stackRes.2 =
      byteSubGetterReadV2026 ⟨1, 0, 11, 1⟩ bmGlob ∧
    byteSubGetterReadV2026 ⟨stackRes.1.allocId, 4, 4, 2⟩ stackRes.2 =
      some (List.replicate 4 .uninit) ∧
    byteSubGetterReadV2026 ⟨stackRes.1.allocId, 1, 4, 2⟩ stackRes.2 = none ∧
    byteSubGetterReadV2026 ⟨stackRes.1.allocId, 8, 1, 0⟩ stackRes.2 = none ∧
    @ByteSubLens.setIf V2026ByteMem Nat AbstractByte v2026ByteStoreOps
      (fun m => v2026MemAlignedAt m 1 1 (Nat.pow 2 2))
      ⟨1, 1, 4⟩ packedOuterMemV2026 (List.replicate 4 .uninit) = none ∧
    @ByteSubLens.setIf V2026ByteMem Nat AbstractByte v2026ByteStoreOps
      (fun m => v2026MemAlignedAt m 1 0 2)
      ⟨1, 0, 6⟩ zerocopyPacketMemV2026
      (List.replicate 6 (.init (UInt8.ofNat 9) none)) =
        writeV2026Bytes zerocopyPacketMemV2026 ⟨1, 0⟩ 2
          (List.replicate 6 (.init (UInt8.ofNat 9) none)) ∧
    @ByteSubLens.getIf V2026ByteMem Nat AbstractByte v2026ByteStoreOps
      (fun m => v2026MemAlignedAt m 1 1 (Nat.pow 2 2))
      ⟨1, 1, 4⟩ packedOuterMemV2026 = none ∧
    @ByteSubLens.getIf V2026ByteMem Nat AbstractByte v2026ByteStoreOps
      (fun m => v2026MemAlignedAt m 1 0 (Nat.pow 2 1))
      ⟨1, 0, 6⟩ zerocopyPacketMemV2026 =
        byteSubGetterReadV2026 ⟨1, 0, 6, 1⟩ zerocopyPacketMemV2026 := by
  have hCov12 :
      allocCoversRangeV2026
        (capturedAllocToSparseAlloc capturedPacketGlobalV2026) 0 12 = true := by
    rw [allocCoversRangeV2026_captured_eq_subobject]
    rfl
  have hCov13 :
      allocCoversRangeV2026
        (capturedAllocToSparseAlloc capturedPacketGlobalV2026) 0 13 =
        false := by
    rw [allocCoversRangeV2026_captured_eq_subobject]
    rfl
  have hSplit4 : DstSplitAtValid zerocopyPacketSpec 0 true .mut 9 4 :=
    dstSplitAt_via_runtime_check zerocopyPacketSpec 0 true .mut 9 4
      zerocopyPacketSpec_valid ((natBle_iff_le 4 9).mp rfl)
      (isDvd_one_left 2) (isDvd_one_left 1) (Nat.zero_le 1) rfl
  have hDisj4 := dstSplitAt_mut_disjoint_v2026 hSplit4 1 0
  have hAtFull :
      AllocBytesAtV2026 capturedPacketMirMemV2026 ⟨1, 0, 11⟩
        capturedPacketActiveBytes :=
    ⟨capturedPacketGlobalV2026, rfl, (natBle_iff_le 11 12).mp rfl, rfl, rfl⟩
  have hMirSplit :=
    (hDisj4.2.2.2.2.2.2.2 capturedPacketMirMemV2026
      capturedPacketActiveBytes).mp hAtFull
  have hGlobRead :
      byteSubGetterReadV2026 ⟨1, 0, 11, 1⟩
        (memGlobalsToByteMem capturedPacketMirMemV2026) =
        some capturedPacketActiveBytes :=
    byteSubGetterReadV2026_memGlobals_of_allocBytesAtV2026 1 1 hAtFull
      (fun a hLk => by
        injection hLk with hEq
        rw [← hEq]
        rfl)
      rfl
  have hGlobMisalign :
      byteSubGetterReadV2026 ⟨1, 0, 11, 2⟩
        (memGlobalsToByteMem capturedPacketMirMemV2026) = none :=
    byteSubGetterReadV2026_memGlobals_none_of_misaligned
      (a := capturedPacketGlobalV2026) (declAlignLog2 := 1) rfl rfl rfl
  have hRoundTrip :
      AllocBytesAtV2026 capturedPacketMirMemV2026 ⟨1, 0, 11⟩
        capturedPacketActiveBytes :=
    allocBytesAtV2026_of_byteSubGetterReadV2026_memGlobals hGlobRead
  have hSubAligned :=
    byteSubGetterReadV2026_subslice_of_read
      (memGlobalsToByteMem capturedPacketMirMemV2026) ⟨1, 0, 11, 1⟩ 2 4 1
      capturedPacketActiveBytes hGlobRead ((natBle_iff_le 6 11).mp rfl) rfl
  have hSubUnaligned :=
    readV2026Bytes_subslice_of_read_v26
      (memGlobalsToByteMem capturedPacketMirMemV2026) 1 11 2 3 4
      capturedPacketActiveBytes hGlobRead ((natBle_iff_le 7 11).mp rfl)
  have hFresh :
      v2026AllocIdsLt
        (memGlobalsToByteMem capturedPacketMirMemV2026).allocs
        (memGlobalsToByteMem capturedPacketMirMemV2026).nextAllocId = true :=
    rfl
  have hStackFrame :=
    (allocV2026Stack_frame_and_symbolic_spec
      (memGlobalsToByteMem capturedPacketMirMemV2026) 8 2 hFresh).1
      ⟨1, 0, 11, 1⟩ (Nat.ne_of_lt (Nat.lt_succ_self 1))
  have hStackOk :=
    allocV2026Stack_read_eq_symbolic
      (memGlobalsToByteMem capturedPacketMirMemV2026) 8 2 hFresh 4 4 2
  have hStackMis :=
    allocV2026Stack_read_eq_symbolic
      (memGlobalsToByteMem capturedPacketMirMemV2026) 8 2 hFresh 1 4 2
  have hStackOob :=
    allocV2026Stack_read_eq_symbolic
      (memGlobalsToByteMem capturedPacketMirMemV2026) 8 2 hFresh 8 1 0
  have hSetIfMis :
      @ByteSubLens.setIf V2026ByteMem Nat AbstractByte v2026ByteStoreOps
        (fun m => v2026MemAlignedAt m 1 1 (Nat.pow 2 2))
        ⟨1, 1, 4⟩ packedOuterMemV2026 (List.replicate 4 .uninit) = none := by
    rw [lensSetIf_eq_writeV2026Bytes (L := ⟨1, 1, 4⟩) packedOuterMemV2026
      (Nat.pow 2 2) (List.replicate 4 .uninit) rfl]
    rfl
  have hSetIfOk :=
    lensSetIf_eq_writeV2026Bytes (L := ⟨1, 0, 6⟩) zerocopyPacketMemV2026 2
      (List.replicate 6 (.init (UInt8.ofNat 9) none)) rfl
  have hGetIfMis :
      @ByteSubLens.getIf V2026ByteMem Nat AbstractByte v2026ByteStoreOps
        (fun m => v2026MemAlignedAt m 1 1 (Nat.pow 2 2))
        ⟨1, 1, 4⟩ packedOuterMemV2026 = none := by
    rw [lensGetIf_eq_byteSubGetterReadV2026 (L := ⟨1, 1, 4⟩)
      packedOuterMemV2026 2 (Nat.zero_lt_succ 3)
      (fun a hF => by injection hF with hEq; rw [← hEq]; rfl)]
    rfl
  have hGetIfOk :=
    lensGetIf_eq_byteSubGetterReadV2026 (L := ⟨1, 0, 6⟩)
      zerocopyPacketMemV2026 1 (Nat.zero_lt_succ 5)
      (fun a hF => by injection hF with hEq; rw [← hEq]; rfl)
  exact ⟨hCov12, hCov13, hMirSplit.1, hMirSplit.2, hGlobRead, hGlobMisalign,
    hRoundTrip, hSubAligned, hSubUnaligned, hStackFrame, hStackOk, hStackMis,
    hStackOob, hSetIfMis, hSetIfOk, hGetIfMis, hGetIfOk⟩

/-! ## Canary 9: Read-After-Write and Use-After-Free on Real Memory -/

/-- `frameOracleMemV2026` after `allocV2026Stack _ 8 (Nat.pow 2 2)` (fresh
`allocId = 3`) followed by `deallocateV2026Stack` of that buffer. -/
def frameOracleFreedMemV2026 : V2026ByteMem :=
  { nextAllocId := 4
    allocs :=
      frameOracleMemV2026.allocs ++
        [ { allocId := 3
            alignBytes := Nat.pow 2 2
            mutability := .mut
            bytes := List.replicate 8 .uninit
            live := false } ] }

/-- Oracle 9 (`[propext]` only), instantiating the general Part IV laws
(not `rfl` evaluation) on real `V2026ByteMem`:
- Read-after-write: every write of a `4`-byte payload at `[4, 8)` of the
  `.mut` buffer is read back exactly through the `2`-aligned getter
  (`byteSubGetterReadV2026_writeV2026_self`), any byte-aligned sub-window
  returns the matching slice (`byteSubGetterReadV2026_writeV2026_sub`), and
  the shared `.not` buffer is framed; such a write exists.
- Use-after-free: a fresh `allocV2026Stack` buffer (`allocId = 3`) is readable
  until `deallocateV2026Stack` (`deallocateV2026Stack_allocV2026Stack_fresh`);
  afterwards EVERY getter (`byteSubGetterReadV2026_deallocateV2026Stack_self`),
  write (`writeV2026Bytes_deallocateV2026Stack_self`), and double free
  (`deallocateV2026Stack_double_free_none`) fails closed, and reads of the
  shared buffer are framed across both allocation and free. Freeing a `.not`
  global (`deallocateV2026Stack_none_of_not_mut`) or an interior pointer
  (`deallocateV2026Stack_none_of_nonzero_offset`) also fails closed. -/
theorem canary_read_after_write_and_use_after_free_oracle :
    let payload : List AbstractByte :=
      [.init (UInt8.ofNat 1) none, .init (UInt8.ofNat 2) none,
        .init (UInt8.ofNat 3) none, .init (UInt8.ofNat 4) none]
    let stackRes := allocV2026Stack frameOracleMemV2026 8 (Nat.pow 2 2)
    (writeV2026Bytes frameOracleMemV2026 ⟨1, 4⟩ 2 payload).isSome = true ∧
    (∀ bm' : V2026ByteMem,
      writeV2026Bytes frameOracleMemV2026 ⟨1, 4⟩ 2 payload = some bm' →
      byteSubGetterReadV2026 ⟨1, 4, 4, 1⟩ bm' = some payload ∧
      byteSubGetterReadV2026 ⟨1, 5, 2, 0⟩ bm' =
        some [.init (UInt8.ofNat 2) none, .init (UInt8.ofNat 3) none] ∧
      byteSubGetterReadV2026 ⟨2, 4, 4, 2⟩ bm' =
        byteSubGetterReadV2026 ⟨2, 4, 4, 2⟩ frameOracleMemV2026) ∧
    stackRes.1 = ⟨3, 0⟩ ∧
    byteSubGetterReadV2026 ⟨3, 0, 8, 2⟩ stackRes.2 =
      some (List.replicate 8 .uninit) ∧
    deallocateV2026Stack stackRes.2 stackRes.1 =
      some frameOracleFreedMemV2026 ∧
    (∀ off size alignLog2 : Nat,
      byteSubGetterReadV2026 ⟨3, off, size, alignLog2⟩
        frameOracleFreedMemV2026 = none) ∧
    byteSubGetterReadV2026 ⟨2, 4, 4, 2⟩ frameOracleFreedMemV2026 =
      byteSubGetterReadV2026 ⟨2, 4, 4, 2⟩ frameOracleMemV2026 ∧
    (∀ (off wAlign : Nat) (bs : List AbstractByte),
      writeV2026Bytes frameOracleFreedMemV2026 ⟨3, off⟩ wAlign bs = none) ∧
    (∀ off : Nat,
      deallocateV2026Stack frameOracleFreedMemV2026 ⟨3, off⟩ = none) ∧
    deallocateV2026Stack frameOracleMemV2026 ⟨2, 0⟩ = none ∧
    deallocateV2026Stack stackRes.2 ⟨3, 4⟩ = none := by
  intro payload stackRes
  have hAl1 : ∀ a, findV2026Alloc 1 frameOracleMemV2026.allocs = some a →
      v2026Aligned a 4 (Nat.pow 2 1) = true := fun a hF => by
    injection hF with hEq
    rw [← hEq]
    rfl
  have hRaw :
      ∀ bm' : V2026ByteMem,
        writeV2026Bytes frameOracleMemV2026 ⟨1, 4⟩ 2 payload = some bm' →
        byteSubGetterReadV2026 ⟨1, 4, 4, 1⟩ bm' = some payload ∧
        byteSubGetterReadV2026 ⟨1, 5, 2, 0⟩ bm' =
          some [.init (UInt8.ofNat 2) none, .init (UInt8.ofNat 3) none] ∧
        byteSubGetterReadV2026 ⟨2, 4, 4, 2⟩ bm' =
          byteSubGetterReadV2026 ⟨2, 4, 4, 2⟩ frameOracleMemV2026 :=
    fun bm' hW =>
      ⟨byteSubGetterReadV2026_writeV2026_self_of_le
          (writeAlignLog2 := 1) hW (Nat.le_refl 1),
        byteSubGetterReadV2026_writeV2026_sub hW hAl1 1 2 0
          ((natBle_iff_le 3 4).mp rfl) rfl,
        byteSubGetterReadV2026_writeV2026_disjoint ⟨2, 4, 4, 2⟩
          frameOracleMemV2026 bm' ⟨1, 4⟩ 2 payload
          (Or.inl (Nat.ne_of_lt (Nat.lt_succ_self 1))) hW⟩
  have hDealloc :
      deallocateV2026Stack stackRes.2 stackRes.1 =
        some frameOracleFreedMemV2026 :=
    deallocateV2026Stack_allocV2026Stack_fresh frameOracleMemV2026 8
      (Nat.pow 2 2) rfl
  have hUaf :
      ∀ off size alignLog2 : Nat,
        byteSubGetterReadV2026 ⟨3, off, size, alignLog2⟩
          frameOracleFreedMemV2026 = none :=
    fun off size alignLog2 =>
      byteSubGetterReadV2026_deallocateV2026Stack_self hDealloc off size
        alignLog2
  have hWaf :
      ∀ (off wAlign : Nat) (bs : List AbstractByte),
        writeV2026Bytes frameOracleFreedMemV2026 ⟨3, off⟩ wAlign bs = none :=
    fun off wAlign bs =>
      writeV2026Bytes_deallocateV2026Stack_self hDealloc off wAlign bs
  have hDblFree :
      ∀ off : Nat,
        deallocateV2026Stack frameOracleFreedMemV2026 ⟨3, off⟩ = none :=
    fun off => deallocateV2026Stack_double_free_none hDealloc off
  have hNotMutFree :
      deallocateV2026Stack frameOracleMemV2026 ⟨2, 0⟩ = none :=
    deallocateV2026Stack_none_of_not_mut
      (a :=
        { allocId := 2
          alignBytes := 4
          mutability := .not
          bytes := List.replicate 8 (.init (UInt8.ofNat 7) none)
          live := true })
      rfl rfl
  have hInteriorFree :
      deallocateV2026Stack stackRes.2 ⟨3, 4⟩ = none :=
    deallocateV2026Stack_none_of_nonzero_offset stackRes.2 ⟨3, 4⟩
      (Nat.succ_ne_zero 3)
  have hFrameFree :
      byteSubGetterReadV2026 ⟨2, 4, 4, 2⟩ frameOracleFreedMemV2026 =
        byteSubGetterReadV2026 ⟨2, 4, 4, 2⟩ frameOracleMemV2026 :=
    Eq.trans
      (byteSubGetterReadV2026_deallocateV2026Stack_other hDealloc
        ⟨2, 4, 4, 2⟩ (Nat.ne_of_lt (Nat.lt_succ_self 2)))
      ((allocV2026Stack_frame_and_symbolic_spec frameOracleMemV2026 8 2
        rfl).1 ⟨2, 4, 4, 2⟩ (Nat.ne_of_lt (Nat.lt_succ_self 2)))
  exact ⟨rfl, hRaw, rfl, rfl, hDealloc, hUaf, hFrameFree, hWaf, hDblFree,
    hNotMutFree, hInteriorFree⟩

/-! ## Canary 10: Lens Laws, Zoom, `writeV2026Uninit`, Typed Ops, & Sparse -/

/-- Empty 64-bit little-endian `LayoutTable` for primitive typed codecs. -/
def emptyLayoutsV2026 : LayoutTable :=
  { pointerBits := 64, isLittleEndian := true, entries := [] }

/-- Primitive `u16` `Ty` descriptor. -/
def tyU16V2026 : Ty :=
  { kind := .uint .u16, layoutIdx := 0 }

/-- Primitive `u32` `Ty` descriptor. -/
def tyU32V2026 : Ty :=
  { kind := .uint .u32, layoutIdx := 0 }

/-- Primitive zero-sized unit `()` `Ty` descriptor. -/
def tyUnitV2026 : Ty :=
  { kind := .tuple [], layoutIdx := 0 }

/-- `#[repr(C)]` two-field struct `{ a: u16, b: u32 }` spans: field `0` at
`[0, 2)` (`align = 2`), padding `[2, 4)`, field `1` at `[4, 8)` (`align = 4`),
total `extent = 8`, `alignLog2 = 2`. -/
def reprCTwoFieldSpansV2026 : List StructFieldSpan :=
  [⟨0, 2, 1⟩, ⟨4, 4, 2⟩]

/-- Constructive `ValidStructFieldSpans` witness for `reprCTwoFieldSpansV2026`
(`[]` zero axioms). -/
theorem reprCTwoFieldSpansV2026_valid :
    ValidStructFieldSpans 8 2 reprCTwoFieldSpansV2026 := by
  refine ⟨fun i sp hGet => ?_, rfl⟩
  cases i with
  | zero =>
    injection hGet with hEq
    subst hEq
    exact ⟨(natBle_iff_le 0 8).mp rfl, (natBle_iff_le 2 8).mp rfl,
      (natBle_iff_le 1 2).mp rfl, ⟨0, rfl⟩⟩
  | succ i' =>
    cases i' with
    | zero =>
      injection hGet with hEq
      subst hEq
      exact ⟨(natBle_iff_le 4 8).mp rfl, (natBle_iff_le 8 8).mp rfl,
        (natBle_iff_le 2 2).mp rfl, ⟨1, rfl⟩⟩
    | succ _ => nomatch hGet

/-- Mutable `8`-byte, `8`-aligned buffer initialized to `a = 0x0201u16`,
`2` `.uninit` padding bytes, and `b = 0x00000000u32`. -/
def typedStructAllocV2026 : V2026ByteAlloc :=
  { allocId := 1
    alignBytes := 8
    mutability := .mut
    bytes :=
      [ .init (UInt8.ofNat 1) none, .init (UInt8.ofNat 2) none,
        .uninit, .uninit,
        .init (UInt8.ofNat 0) none, .init (UInt8.ofNat 0) none,
        .init (UInt8.ofNat 0) none, .init (UInt8.ofNat 0) none ]
    live := true }

/-- `V2026ByteMem` holding `typedStructAllocV2026`. -/
def typedStructMemV2026 : V2026ByteMem :=
  { nextAllocId := 2, allocs := [typedStructAllocV2026] }

/-- Oracle 10 (`[propext]` only), instantiating the remaining structural and
typed bridges end to end:
- `SparseAllocV2026` splitting (`allocCoversRangeV2026_split_iff`) and subrange
  monotonicity (`allocCoversRangeV2026_mono_subrange`) across
  `sparseHoleAllocV2026` (covering `[0, 2)` and ZST `[2, 2)`, rejecting hole
  ranges `[0, 4)` and `[2, 4)`).
- `ValidStructFieldSpans` + `structField_v2026Aligned_of_valid` on
  `#[repr(C)] { a: u16, b: u32 }` inside `typedStructAllocV2026`.
- `V2026ByteMem` `set_get` (`writeV2026Bytes_read_self`), `set_set`
  (`writeV2026Bytes_write_same`), and `get_zoom_set`
  (`byteSubGetterReadV2026_zoom_writeV2026`).
- Typed `storeV2026Typed` (`u32` `0x12345678` at `[4, 8)`), disjoint framing of
  field `a` (raw and typed `u16` via `storeV2026Typed_disjoint_frame`), typed
  `loadV2026Typed` readback, `writeV2026Uninit` framing + UB rejection
  (`loadV2026Typed_uint_writeV2026Uninit_none`), and live vs. freed ZST `()`
  typed loads (`loadV2026Typed_deallocateV2026Stack_self`). -/
theorem canary_lens_laws_zoom_uninit_typed_and_sparse_oracle :
    let u32Val : Value := .scalar ⟨0x12345678, 4⟩
    let u16Val : Value := .scalar ⟨0x0201, 2⟩
    let b1 : List AbstractByte :=
      [.init (UInt8.ofNat 9) none, .init (UInt8.ofNat 8) none]
    let b2 : List AbstractByte :=
      [.init (UInt8.ofNat 7) none, .init (UInt8.ofNat 6) none]
    -- 1. SparseAllocV2026 splitting & monotonicity across hole at offset 2
    allocCoversRangeV2026 sparseHoleAllocV2026 0 1 = true ∧
    allocCoversRangeV2026 sparseHoleAllocV2026 1 1 = true ∧
    allocCoversRangeV2026 sparseHoleAllocV2026 2 0 = true ∧
    allocCoversRangeV2026 sparseHoleAllocV2026 2 2 = false ∧
    -- 2. ValidStructFieldSpans -> v2026Aligned for both fields
    v2026Aligned typedStructAllocV2026 0 (Nat.pow 2 1) = true ∧
    v2026Aligned typedStructAllocV2026 4 (Nat.pow 2 2) = true ∧
    -- 3. Lens set_get, set_set, and get_zoom_set on real V2026ByteMem
    writeV2026Bytes typedStructMemV2026 ⟨1, 0⟩ (Nat.pow 2 1)
      [.init (UInt8.ofNat 1) none, .init (UInt8.ofNat 2) none] =
      some typedStructMemV2026 ∧
    (writeV2026Bytes typedStructMemV2026 ⟨1, 0⟩ (Nat.pow 2 1) b1).isSome =
      true ∧
    (∀ bm1 : V2026ByteMem,
      writeV2026Bytes typedStructMemV2026 ⟨1, 0⟩ (Nat.pow 2 1) b1 = some bm1 →
      writeV2026Bytes bm1 ⟨1, 0⟩ (Nat.pow 2 1) b2 =
        writeV2026Bytes typedStructMemV2026 ⟨1, 0⟩ (Nat.pow 2 1) b2 ∧
      byteSubGetterReadV2026 ⟨1, 0, 8, 2⟩ bm1 =
        some (listSplice typedStructAllocV2026.bytes 0 b1)) ∧
    -- 4. storeV2026Typed + disjoint frame + loadV2026Typed + writeV2026Uninit
    (storeV2026Typed emptyLayoutsV2026 tyU32V2026 typedStructMemV2026 ⟨1, 4⟩
      (Nat.pow 2 2) u32Val).isSome = true ∧
    (∀ bmS : V2026ByteMem,
      storeV2026Typed emptyLayoutsV2026 tyU32V2026 typedStructMemV2026 ⟨1, 4⟩
        (Nat.pow 2 2) u32Val = some bmS →
      byteSubGetterReadV2026 ⟨1, 0, 2, 1⟩ bmS =
        byteSubGetterReadV2026 ⟨1, 0, 2, 1⟩ typedStructMemV2026 ∧
      loadV2026Typed emptyLayoutsV2026 tyU16V2026 bmS ⟨1, 0⟩ 2 (Nat.pow 2 1) =
        some u16Val ∧
      loadV2026Typed emptyLayoutsV2026 tyU32V2026 bmS ⟨1, 4⟩ 4 (Nat.pow 2 2) =
        some u32Val ∧
      (writeV2026Uninit bmS ⟨1, 4⟩ 4 (Nat.pow 2 2)).isSome = true ∧
      ∀ bmU : V2026ByteMem,
        writeV2026Uninit bmS ⟨1, 4⟩ 4 (Nat.pow 2 2) = some bmU →
        byteSubGetterReadV2026 ⟨1, 4, 4, 2⟩ bmU =
          some (List.replicate 4 .uninit) ∧
        byteSubGetterReadV2026 ⟨1, 0, 2, 1⟩ bmU =
          byteSubGetterReadV2026 ⟨1, 0, 2, 1⟩ typedStructMemV2026 ∧
        loadV2026Typed emptyLayoutsV2026 tyU32V2026 bmU ⟨1, 4⟩ 4
          (Nat.pow 2 2) = none) ∧
    -- 5. ZST () typed load: succeeds on live alloc, fails closed after free
    loadV2026Typed emptyLayoutsV2026 tyUnitV2026 typedStructMemV2026 ⟨1, 8⟩ 0
      (Nat.pow 2 0) = some .unit ∧
    (deallocateV2026Stack typedStructMemV2026 ⟨1, 0⟩).isSome = true ∧
    (∀ bmF : V2026ByteMem,
      deallocateV2026Stack typedStructMemV2026 ⟨1, 0⟩ = some bmF →
      loadV2026Typed emptyLayoutsV2026 tyUnitV2026 bmF ⟨1, 8⟩ 0
        (Nat.pow 2 0) = none) := by
  intro u32Val u16Val b1 b2
  -- 1. SparseAllocV2026 splitting & monotonicity
  have hCov02 : allocCoversRangeV2026 sparseHoleAllocV2026 0 2 = true := rfl
  have hSp02 :=
    (allocCoversRangeV2026_split_iff sparseHoleAllocV2026
      (off := 0) (len := 2) (k := 1) ((natBle_iff_le 1 2).mp rfl)).mp hCov02
  have hZst2 : allocCoversRangeV2026 sparseHoleAllocV2026 2 0 = true :=
    allocCoversRangeV2026_mono_subrange sparseHoleAllocV2026 hCov02 rfl
  -- 2. ValidStructFieldSpans -> v2026Aligned
  have hAlF0 :=
    structField_v2026Aligned_of_valid typedStructAllocV2026 0 8 2
      reprCTwoFieldSpansV2026 0 ⟨0, 2, 1⟩ rfl reprCTwoFieldSpansV2026_valid rfl
  have hAlF1 :=
    structField_v2026Aligned_of_valid typedStructAllocV2026 0 8 2
      reprCTwoFieldSpansV2026 1 ⟨4, 4, 2⟩ rfl reprCTwoFieldSpansV2026_valid rfl
  -- 3. set_get, set_set, get_zoom_set
  have hSetGet :
      writeV2026Bytes typedStructMemV2026 ⟨1, 0⟩ (Nat.pow 2 1)
        [.init (UInt8.ofNat 1) none, .init (UInt8.ofNat 2) none] =
        some typedStructMemV2026 :=
    writeV2026Bytes_read_self (G := ⟨1, 0, 2, 1⟩) rfl (Nat.zero_lt_succ 1)
      (fun a hF => by injection hF with hEq; rw [← hEq]; rfl)
  have hSetSetZoom :
      ∀ bm1 : V2026ByteMem,
        writeV2026Bytes typedStructMemV2026 ⟨1, 0⟩ (Nat.pow 2 1) b1 = some bm1 →
        writeV2026Bytes bm1 ⟨1, 0⟩ (Nat.pow 2 1) b2 =
          writeV2026Bytes typedStructMemV2026 ⟨1, 0⟩ (Nat.pow 2 1) b2 ∧
        byteSubGetterReadV2026 ⟨1, 0, 8, 2⟩ bm1 =
          some (listSplice typedStructAllocV2026.bytes 0 b1) :=
    fun bm1 hW1 =>
      ⟨writeV2026Bytes_write_same hW1 rfl,
        byteSubGetterReadV2026_zoom_writeV2026 (P := ⟨1, 0, 8, 2⟩) rfl
          ((natBle_iff_le 2 8).mp rfl) hW1⟩
  -- 4. storeV2026Typed + frame + readback + writeV2026Uninit
  have hStoreProp :
      ∀ bmS : V2026ByteMem,
        storeV2026Typed emptyLayoutsV2026 tyU32V2026 typedStructMemV2026 ⟨1, 4⟩
          (Nat.pow 2 2) u32Val = some bmS →
        byteSubGetterReadV2026 ⟨1, 0, 2, 1⟩ bmS =
          byteSubGetterReadV2026 ⟨1, 0, 2, 1⟩ typedStructMemV2026 ∧
        loadV2026Typed emptyLayoutsV2026 tyU16V2026 bmS ⟨1, 0⟩ 2
          (Nat.pow 2 1) = some u16Val ∧
        loadV2026Typed emptyLayoutsV2026 tyU32V2026 bmS ⟨1, 4⟩ 4
          (Nat.pow 2 2) = some u32Val ∧
        (writeV2026Uninit bmS ⟨1, 4⟩ 4 (Nat.pow 2 2)).isSome = true ∧
        ∀ bmU : V2026ByteMem,
          writeV2026Uninit bmS ⟨1, 4⟩ 4 (Nat.pow 2 2) = some bmU →
          byteSubGetterReadV2026 ⟨1, 4, 4, 2⟩ bmU =
            some (List.replicate 4 .uninit) ∧
          byteSubGetterReadV2026 ⟨1, 0, 2, 1⟩ bmU =
            byteSubGetterReadV2026 ⟨1, 0, 2, 1⟩ typedStructMemV2026 ∧
          loadV2026Typed emptyLayoutsV2026 tyU32V2026 bmU ⟨1, 4⟩ 4
            (Nat.pow 2 2) = none := by
    intro bmS hStore
    have hDisj40 :
        RangeDisjoint ⟨1, 4, 4⟩
          (⟨1, 0, 2, 1⟩ : ByteSubGetterV2026).toByteRange :=
      Or.inr (Or.inr ((natBle_iff_le 2 4).mp rfl))
    have hFrame :=
      storeV2026Typed_disjoint_frame hStore
        (fun bs hEnc => by
          injection hEnc with hEq
          rw [← hEq]
          rfl)
        ⟨1, 0, 2, 1⟩ hDisj40
    have hU16 :
        loadV2026Typed emptyLayoutsV2026 tyU16V2026 bmS ⟨1, 0⟩ 2
          (Nat.pow 2 1) = some u16Val :=
      Eq.trans (hFrame.2 tyU16V2026) rfl
    let ⟨bsEnc, hEnc, hWriteEnc⟩ := storeV2026Typed_inv_v26 hStore
    have hBsLen : bsEnc.length = 4 := by
      injection hEnc with hEq
      rw [← hEq]
      rfl
    have hReadU32Raw :
        byteSubGetterReadV2026 ⟨1, 4, 4, 2⟩ bmS = some bsEnc := by
      have hSelf :=
        byteSubGetterReadV2026_writeV2026_self_of_le
          (writeAlignLog2 := 2) hWriteEnc (Nat.le_refl 2)
      rw [hBsLen] at hSelf
      exact hSelf
    have hU32 :
        loadV2026Typed emptyLayoutsV2026 tyU32V2026 bmS ⟨1, 4⟩ 4
          (Nat.pow 2 2) = some u32Val := by
      rw [loadV2026Typed_eq_getter (G := ⟨1, 4, 4, 2⟩), hReadU32Raw]
      injection hEnc with hEq
      rw [← hEq]
      rfl
    have hUninitSome :
        (writeV2026Uninit bmS ⟨1, 4⟩ 4 (Nat.pow 2 2)).isSome = true := by
      have hSame :=
        writeV2026Bytes_write_same hWriteEnc
          (bs2 := List.replicate 4 .uninit) (by rw [hBsLen]; rfl)
      unfold writeV2026Uninit
      rw [hSame]
      rfl
    refine ⟨hFrame.1, hU16, hU32, hUninitSome, fun bmU hUninit => ?_⟩
    exact ⟨byteSubGetterReadV2026_writeV2026Uninit_self hUninit (Nat.le_refl 2),
      Eq.trans
        (byteSubGetterReadV2026_writeV2026Uninit_disjoint ⟨1, 0, 2, 1⟩ bmS bmU
          ⟨1, 4⟩ 4 (Nat.pow 2 2) hDisj40 hUninit)
        hFrame.1,
      loadV2026Typed_uint_writeV2026Uninit_none emptyLayoutsV2026 tyU32V2026
        .u32 rfl hUninit 2⟩
  -- 5. ZST () typed load live vs. freed
  have hZstFreed :
      ∀ bmF : V2026ByteMem,
        deallocateV2026Stack typedStructMemV2026 ⟨1, 0⟩ = some bmF →
        loadV2026Typed emptyLayoutsV2026 tyUnitV2026 bmF ⟨1, 8⟩ 0
          (Nat.pow 2 0) = none :=
    fun bmF hF =>
      loadV2026Typed_deallocateV2026Stack_self emptyLayoutsV2026 tyUnitV2026
        hF 8 0 0
  exact ⟨hSp02.1, hSp02.2, hZst2, rfl, hAlF0, hAlF1, hSetGet, rfl,
    hSetSetZoom, rfl, hStoreProp, rfl, rfl, hZstFreed⟩

/-! ## Canary 11: Exact `.mut` `SplitAt` Contract and Real Aliasing -/

/-- `zerocopyPacketMemV2026` after uninitializing the `l_len = 3` left half
`[0, 6)` (which includes the left prefix's trailing padding byte `5`). -/
def zerocopyPacketAliasedMemV2026 : V2026ByteMem :=
  { nextAllocId := 2
    allocs :=
      [ { allocId := 1
          alignBytes := 2
          mutability := .mut
          bytes :=
            List.replicate 6 .uninit ++
              List.replicate 6 (.init (UInt8.ofNat 5) none)
          live := true } ] }

/-- Pure trailing slice `[u32]` (`offset = 0`, `elemSize = 4`, `sizeBase = 0`,
`sizeAlign = 4`, `sizePhase = 0`), exercising `l_len = 0` where
`splitAtSuffixOffset = 0`. -/
def pureU32SliceSpecV2026 : TrailingSliceSpec :=
  { outerAlignLog2 := 2
    offset := 0
    elemSize := 4
    sizeBase := 0
    sizeAlignLog2 := 2
    sizePhase := 0 }

/-- Constructive `ValidTrailingSliceSpec` witness for `pureU32SliceSpecV2026`
(`[]` zero axioms). -/
theorem pureU32SliceSpecV2026_valid :
    ValidTrailingSliceSpec pureU32SliceSpecV2026 :=
  ⟨Nat.zero_lt_succ 3, Nat.le_refl 2, Nat.zero_lt_succ 3,
   isDvd_zero 4, Nat.le_refl 0⟩

/-- Oracle 11 (`[]` zero axioms): the `split_at.rs` contract is exact across
`.mut`, `!Immutable` `.shared`, and pure `[u32]` slices at `l_len = 0`, and
violating it really aliases on real `V2026ByteMem`.
- On `zerocopyPacketSpec` (`0 < offset`): for EVERY `l_len ≤ 9`, both `.mut`
  (`dstSplitAt_mut_valid_iff_lenses_separated`) and `!Immutable` `.shared`
  (`dstSplitAt_interior_mut_shared_valid_iff_lenses_separated`) hold iff the
  `mkFieldSubLensV2026` halves are `Separated` iff `paddingForElems = 0`.
- On `pureU32SliceSpecV2026` (`offset = 0`, `totalElems = 4`): even at
  `l_len = 0` (`splitAtSuffixOffset = 0`), `.mut` validity holds iff the halves
  `⟨1, 0, 0⟩` and `⟨1, 0, 16⟩` are `Separated`.
- At `l_len = 3` on `Packet`, the halves `[0, 6)` and `[5, 11)` trigger
  `allocSpansOverlapPartial = true` via
  `dstSplitAt_partial_overlap_of_pos_padding`, refuting both `.mut` and
  `!Immutable` `.shared`, while `.shared` + `Immutable` allows simultaneous
  reads of both overlapping halves and a real `.mut` write through the left
  half mutates the right half's getter read at byte `5`. -/
theorem canary_splitAt_mut_exact_and_aliasing_oracle :
    let left3 :=
      mkFieldSubLensV2026 1 0 0 (splitAtPrefixExtent zerocopyPacketSpec 3)
    let right3 :=
      mkFieldSubLensV2026 1 0 (splitAtSuffixOffset zerocopyPacketSpec 3)
        (splitAtSuffixExtent zerocopyPacketSpec 9 3)
    (∀ l_len : Nat, l_len ≤ 9 →
      (DstSplitAtValid zerocopyPacketSpec 0 true .mut 9 l_len ↔
        ByteSubLens.Separated
          (mkFieldSubLensV2026 1 0 0
            (splitAtPrefixExtent zerocopyPacketSpec l_len))
          (mkFieldSubLensV2026 1 0
            (splitAtSuffixOffset zerocopyPacketSpec l_len)
            (splitAtSuffixExtent zerocopyPacketSpec 9 l_len)))) ∧
    (∀ l_len : Nat, l_len ≤ 9 →
      (DstSplitAtValid zerocopyPacketSpec 0 false .shared 9 l_len ↔
        ByteSubLens.Separated
          (mkFieldSubLensV2026 1 0 0
            (splitAtPrefixExtent zerocopyPacketSpec l_len))
          (mkFieldSubLensV2026 1 0
            (splitAtSuffixOffset zerocopyPacketSpec l_len)
            (splitAtSuffixExtent zerocopyPacketSpec 9 l_len)))) ∧
    (∀ l_len : Nat,
      ByteSubLens.Separated
          (mkFieldSubLensV2026 1 0 0
            (splitAtPrefixExtent zerocopyPacketSpec l_len))
          (mkFieldSubLensV2026 1 0
            (splitAtSuffixOffset zerocopyPacketSpec l_len)
            (splitAtSuffixExtent zerocopyPacketSpec 9 l_len)) ↔
        paddingForElems zerocopyPacketSpec l_len = 0) ∧
    (DstSplitAtValid pureU32SliceSpecV2026 2 true .mut 4 0 ↔
      ByteSubLens.Separated
        (mkFieldSubLensV2026 1 0 0
          (splitAtPrefixExtent pureU32SliceSpecV2026 0))
        (mkFieldSubLensV2026 1 0
          (splitAtSuffixOffset pureU32SliceSpecV2026 0)
          (splitAtSuffixExtent pureU32SliceSpecV2026 4 0))) ∧
    left3 = ⟨1, 0, 6⟩ ∧ right3 = ⟨1, 5, 6⟩ ∧
    allocSpansOverlapPartial
      left3.addr left3.offset left3.len
      right3.addr right3.offset right3.len = true ∧
    ¬ ByteSubLens.Separated left3 right3 ∧
    ¬ DstSplitAtValid zerocopyPacketSpec 0 true .mut 9 3 ∧
    ¬ DstSplitAtValid zerocopyPacketSpec 0 false .shared 9 3 ∧
    byteSubGetterReadV2026 (ByteSubGetterV2026.ofSubLens left3 1)
        zerocopyPacketMemV2026 =
      some (List.replicate 6 (.init (UInt8.ofNat 5) none)) ∧
    writeV2026Bytes zerocopyPacketMemV2026 ⟨left3.addr, left3.offset⟩ 2
        (List.replicate 6 .uninit) = some zerocopyPacketAliasedMemV2026 ∧
    byteSubGetterReadV2026 (ByteSubGetterV2026.ofSubLens right3 0)
        zerocopyPacketMemV2026 =
      some (List.replicate 6 (.init (UInt8.ofNat 5) none)) ∧
    byteSubGetterReadV2026 (ByteSubGetterV2026.ofSubLens right3 0)
        zerocopyPacketAliasedMemV2026 =
      some (.uninit :: List.replicate 5 (.init (UInt8.ofNat 5) none)) ∧
    byteSubGetterReadV2026 (ByteSubGetterV2026.ofSubLens right3 0)
        zerocopyPacketAliasedMemV2026 ≠
      byteSubGetterReadV2026 (ByteSubGetterV2026.ofSubLens right3 0)
        zerocopyPacketMemV2026 ∧
    ByteSubLens.Separated
      (mkFieldSubLensV2026 1 0 0 (splitAtPrefixExtent zerocopyPacketSpec 4))
      (mkFieldSubLensV2026 1 0 (splitAtSuffixOffset zerocopyPacketSpec 4)
        (splitAtSuffixExtent zerocopyPacketSpec 9 4)) := by
  have hExact :
      ∀ l_len : Nat, l_len ≤ 9 →
        (DstSplitAtValid zerocopyPacketSpec 0 true .mut 9 l_len ↔
          ByteSubLens.Separated
            (mkFieldSubLensV2026 1 0 0
              (splitAtPrefixExtent zerocopyPacketSpec l_len))
            (mkFieldSubLensV2026 1 0
              (splitAtSuffixOffset zerocopyPacketSpec l_len)
              (splitAtSuffixExtent zerocopyPacketSpec 9 l_len))) :=
    fun l_len hLen =>
      dstSplitAt_mut_valid_iff_lenses_separated zerocopyPacketSpec 0 true 9
        l_len zerocopyPacketSpec_valid hLen (isDvd_one_left 2)
        (isDvd_one_left 1) (Nat.zero_le 1) 1 0 (Or.inl (Nat.zero_lt_succ 1))
  have hExactIntMut :
      ∀ l_len : Nat, l_len ≤ 9 →
        (DstSplitAtValid zerocopyPacketSpec 0 false .shared 9 l_len ↔
          ByteSubLens.Separated
            (mkFieldSubLensV2026 1 0 0
              (splitAtPrefixExtent zerocopyPacketSpec l_len))
            (mkFieldSubLensV2026 1 0
              (splitAtSuffixOffset zerocopyPacketSpec l_len)
              (splitAtSuffixExtent zerocopyPacketSpec 9 l_len))) :=
    fun l_len hLen =>
      dstSplitAt_interior_mut_shared_valid_iff_lenses_separated
        zerocopyPacketSpec 0 9 l_len zerocopyPacketSpec_valid hLen
        (isDvd_one_left 2) (isDvd_one_left 1) (Nat.zero_le 1) 1 0
        (Or.inl (Nat.zero_lt_succ 1))
  have hPad :
      ∀ l_len : Nat,
        ByteSubLens.Separated
            (mkFieldSubLensV2026 1 0 0
              (splitAtPrefixExtent zerocopyPacketSpec l_len))
            (mkFieldSubLensV2026 1 0
              (splitAtSuffixOffset zerocopyPacketSpec l_len)
              (splitAtSuffixExtent zerocopyPacketSpec 9 l_len)) ↔
          paddingForElems zerocopyPacketSpec l_len = 0 :=
    fun l_len =>
      dstSplitAt_lenses_separated_iff_padding_zero zerocopyPacketSpec
        zerocopyPacketSpec_valid 9 l_len 1 0
        (Or.inl
          (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1)
            (Nat.le_add_right 2 (l_len * 1))))
  have hPure0 :=
    dstSplitAt_mut_valid_iff_lenses_separated pureU32SliceSpecV2026 2 true 4 0
      pureU32SliceSpecV2026_valid (Nat.zero_le 4) (isDvd_zero 4)
      (isDvd_refl 4) (Nat.le_refl 2) 1 0 (Or.inr (Nat.zero_lt_succ 3))
  have hPart3 :=
    dstSplitAt_partial_overlap_of_pos_padding zerocopyPacketSpec
      zerocopyPacketSpec_valid 9 3 1 0
      (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 5) (Nat.zero_lt_succ 0)
  have hNotSep3 :
      ¬ ByteSubLens.Separated
        (mkFieldSubLensV2026 1 0 0 (splitAtPrefixExtent zerocopyPacketSpec 3))
        (mkFieldSubLensV2026 1 0 (splitAtSuffixOffset zerocopyPacketSpec 3)
          (splitAtSuffixExtent zerocopyPacketSpec 9 3)) := fun hSep =>
    Nat.noConfusion ((hPad 3).mp hSep)
  have hNoMut3 : ¬ DstSplitAtValid zerocopyPacketSpec 0 true .mut 9 3 :=
    fun hSplit => hNotSep3 ((hExact 3 ((natBle_iff_le 3 9).mp rfl)).mp hSplit)
  have hNoIntMut3 : ¬ DstSplitAtValid zerocopyPacketSpec 0 false .shared 9 3 :=
    fun hSplit =>
      hNotSep3 ((hExactIntMut 3 ((natBle_iff_le 3 9).mp rfl)).mp hSplit)
  have hBefore :
      byteSubGetterReadV2026 (ByteSubGetterV2026.ofSubLens
          (mkFieldSubLensV2026 1 0 (splitAtSuffixOffset zerocopyPacketSpec 3)
            (splitAtSuffixExtent zerocopyPacketSpec 9 3)) 0)
          zerocopyPacketMemV2026 =
        some (List.replicate 6 (.init (UInt8.ofNat 5) none)) := rfl
  have hAfter :
      byteSubGetterReadV2026 (ByteSubGetterV2026.ofSubLens
          (mkFieldSubLensV2026 1 0 (splitAtSuffixOffset zerocopyPacketSpec 3)
            (splitAtSuffixExtent zerocopyPacketSpec 9 3)) 0)
          zerocopyPacketAliasedMemV2026 =
        some (.uninit :: List.replicate 5 (.init (UInt8.ofNat 5) none)) := rfl
  have hChanged :
      byteSubGetterReadV2026 (ByteSubGetterV2026.ofSubLens
          (mkFieldSubLensV2026 1 0 (splitAtSuffixOffset zerocopyPacketSpec 3)
            (splitAtSuffixExtent zerocopyPacketSpec 9 3)) 0)
          zerocopyPacketAliasedMemV2026 ≠
        byteSubGetterReadV2026 (ByteSubGetterV2026.ofSubLens
          (mkFieldSubLensV2026 1 0 (splitAtSuffixOffset zerocopyPacketSpec 3)
            (splitAtSuffixExtent zerocopyPacketSpec 9 3)) 0)
          zerocopyPacketMemV2026 := by
    intro hEq
    rw [hBefore, hAfter] at hEq
    injection hEq with hList
    injection hList with hHead
    injection hHead
  have hSep4 :=
    (hPad 4).mpr rfl
  exact ⟨hExact, hExactIntMut, hPad, hPure0, rfl, rfl, hPart3, hNotSep3,
    hNoMut3, hNoIntMut3, rfl, rfl, hBefore, hAfter, hChanged, hSep4⟩

/-- `#[repr(C, align(4))] struct U16Padded { hdr: u16, tail: [u16] }`:
`2`-byte-aligned trailing `[u16]` slice (`elemAlignLog2 = 1`) with dynamic
padding at even element counts (`paddingForElems 2 = 2`). -/
def u16PaddedDstSpecV2026 : TrailingSliceSpec :=
  { outerAlignLog2 := 2
    offset := 2
    elemSize := 2
    sizeBase := 0
    sizeAlignLog2 := 2
    sizePhase := 2 }

/-- Constructive `ValidTrailingSliceSpec` witness for `u16PaddedDstSpecV2026`
(`[]` zero axioms). -/
theorem u16PaddedDstSpecV2026_valid :
    ValidTrailingSliceSpec u16PaddedDstSpecV2026 :=
  ⟨Nat.zero_lt_succ 1, Nat.le_refl 2,
   Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)),
   isDvd_zero 4, Nat.le_refl 2⟩

/-- `8`-byte, `4`-aligned mutable `V2026ByteAlloc` backing `U16Padded` at
`totalElems = 3` (`evalTrailingSliceSize = 8`). -/
def u16PaddedDstAllocV2026 : V2026ByteAlloc :=
  { allocId := 1
    alignBytes := 4
    mutability := .mut
    bytes := List.replicate 8 (.init (UInt8.ofNat 3) none)
    live := true }

/-- `V2026ByteMem` holding `u16PaddedDstAllocV2026`. -/
def u16PaddedDstMemV2026 : V2026ByteMem :=
  { nextAllocId := 2, allocs := [u16PaddedDstAllocV2026] }

/-- Oracle 11b (`[propext]` only): instantiates all three general real-memory
interference laws on padded `DstSplitAt` halves without hand-picked payloads:
1. Byte-aligned aliasing (`dstSplitAt_padded_halves_alias_v2026`) on
   `zerocopyPacketMemV2026` at `l_len = 3`;
2. `2`-byte element-aligned aliasing
   (`dstSplitAt_padded_halves_alias_elemAlign_v2026`) on
   `u16PaddedDstMemV2026` at `totalElems = 3, l_len = 2` (`elemAlignLog2 = 1`);
3. Write-write non-commutation (`dstSplitAt_padded_halves_writes_noncomm_v2026`)
   on `zerocopyPacketMemV2026` at `l_len = 3` (`bmLR ≠ bmRL`). -/
theorem canary_splitAt_padded_alias_general :
    (∃ (newBytes : List AbstractByte) (bm' : V2026ByteMem),
      newBytes.length = 6 ∧
      writeV2026Bytes zerocopyPacketMemV2026 ⟨1, 0⟩ 2 newBytes = some bm' ∧
      byteSubGetterReadV2026 ⟨1, 5, 6, 0⟩ bm' ≠
        byteSubGetterReadV2026 ⟨1, 5, 6, 0⟩ zerocopyPacketMemV2026) ∧
    (∃ (newBytes : List AbstractByte) (bm' : V2026ByteMem),
      newBytes.length = 8 ∧
      writeV2026Bytes u16PaddedDstMemV2026 ⟨1, 0⟩ 4 newBytes = some bm' ∧
      byteSubGetterReadV2026 ⟨1, 6, 2, 1⟩ bm' ≠
        byteSubGetterReadV2026 ⟨1, 6, 2, 1⟩ u16PaddedDstMemV2026) ∧
    (∃ (bL bR : List AbstractByte) (bmL bmR bmLR bmRL : V2026ByteMem),
      bL.length = 6 ∧ bR.length = 6 ∧
      writeV2026Bytes zerocopyPacketMemV2026 ⟨1, 0⟩ 2 bL = some bmL ∧
      writeV2026Bytes bmL ⟨1, 5⟩ 1 bR = some bmLR ∧
      writeV2026Bytes zerocopyPacketMemV2026 ⟨1, 5⟩ 1 bR = some bmR ∧
      writeV2026Bytes bmR ⟨1, 0⟩ 2 bL = some bmRL ∧
      bmLR ≠ bmRL) :=
  ⟨dstSplitAt_padded_halves_alias_v2026 zerocopyPacketSpec_valid
     (totalElems := 9) (l_len := 3) ((natBle_iff_le 3 9).mp rfl)
     zerocopyPacketMemV2026 zerocopyPacketAllocV2026 1 0 2 rfl rfl rfl
     ((natBle_iff_le 12 12).mp rfl) rfl ((natBlt_iff_lt 0 6).mp rfl)
     ((natBlt_iff_lt 0 1).mp rfl),
   dstSplitAt_padded_halves_alias_elemAlign_v2026 u16PaddedDstSpecV2026_valid
     (elemAlignLog2 := 1) (totalElems := 3) (l_len := 2)
     ((natBle_iff_le 2 3).mp rfl) (isDvd_refl 2) (isDvd_refl 2)
     ((natBle_iff_le 1 2).mp rfl) u16PaddedDstMemV2026 u16PaddedDstAllocV2026
     1 0 rfl rfl rfl ((natBle_iff_le 8 8).mp rfl) rfl
     ((natBlt_iff_lt 0 2).mp rfl) ((natBlt_iff_lt 0 2).mp rfl),
   dstSplitAt_padded_halves_writes_noncomm_v2026 zerocopyPacketSpec_valid
     (totalElems := 9) (l_len := 3) ((natBle_iff_le 3 9).mp rfl)
     zerocopyPacketMemV2026 zerocopyPacketAllocV2026 1 0 2 1 rfl rfl rfl
     ((natBle_iff_le 12 12).mp rfl) rfl rfl ((natBlt_iff_lt 0 6).mp rfl)
     ((natBlt_iff_lt 0 1).mp rfl)⟩

end Anneal.RepAlgebra.Canaries
